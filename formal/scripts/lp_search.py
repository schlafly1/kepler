#!/usr/bin/env python3
"""Search for the case trees of the linear programs of the archive graphs.

For each graph the driver looks for a tree of cases (KeplerTame/LpTree.lean) whose leaves are
infeasible linear programs, and writes the tree with the certificates of the leaves, in the text
form of KeplerTame/LpTreeText.lean.  The linear programs come from the Lean server
(`lake exe lp_serve`, LpServe.lean), so that the driver and the checker use the same rows.  The
certificates come from realfp (lp/realfp_lp.py).

A case is first solved as it is: the linear program maximizes the sum of the variables `ln`
without the row `12 <= sum ln`; the case is impossible when the maximum is less than 12.  When
it is not, the driver tries every split that applies (a hypothesis on a node, an edge or a
triangle, or the cases of a face with 4, 5 or 6 darts), and takes the split with the smallest
maximum over its cases.

    python3 lp_search.py --serve .lake/build/bin/lp_serve --realfp DIR/lp --out OUT 0-99
    python3 lp_search.py --serve ... --out OUT --check 0-99      # check the trees with Lean

Not part of the proof: the trees are checked by `Tame.treeCheck`.
"""
import argparse
import math
import os
import subprocess
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

TARGET = 12.0
MARGIN = 1e-6          # a case is closed when its maximum is below TARGET - MARGIN
NOGAIN = 1e-7          # a split is useless when it does not lower the maximum by this
R = None               # the module realfp_lp


class GiveUp(Exception):
    pass


class Server:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1 << 20)

    def ask(self, req, body=None):
        self.p.stdin.write(req + "\n")
        if body is not None:
            self.p.stdin.write(body)
            self.p.stdin.write("\nend\n")
        self.p.stdin.flush()
        out = []
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError("the server stopped")
            line = line.rstrip("\n")
            if line == "end":
                return out
            out.append(line)

    def close(self):
        try:
            self.p.stdin.write("quit\n")
            self.p.stdin.flush()
            self.p.wait(timeout=10)
        except Exception:
            self.p.kill()


def fnum(t):
    if t[0] == "[":
        a, b = t[1:-1].split(",")
        return 0.5 * (fnum(a) + fnum(b))
    if "/" in t:
        a, b = t.split("/")
        return int(a) / int(b)
    return float(t)


def qnum(t):
    """A rational `p/q` or a decimal, as a float (the numbers of the hypotheses)."""
    return fnum(t)


class Case:
    """A case: its faces, hypotheses, variables and linear program (midpoints, as floats)."""

    def __init__(self, lines):
        if lines and lines[0] == "error":
            raise RuntimeError("the server does not know the case")
        self.faces = []
        self.hyps = []
        self.names = []
        k = 0
        while lines[k] != "realfp-lp-data 1":
            ws = lines[k].split()
            if ws[0] == "face":
                self.faces.append((int(ws[1]), ws[2] == "1", [int(t) for t in ws[3:]]))
            elif ws[0] == "std":
                self.std = ws[1] == "1"
            elif ws[0] == "hyp":
                self.hyps.append(ws[1:])
            elif ws[0] == "var":
                self.names.append(ws[2])
            k += 1
        self.text = "\n".join(lines[k:]) + "\n"
        self.index = {nm: j for j, nm in enumerate(self.names)}
        n = len(self.names)
        self.n = n
        lo = np.zeros(n)
        hi = np.zeros(n)
        rr, cc, vv, rhs, iseq = [], [], [], [], []
        m = 0
        for line in lines[k + 1:]:
            ws = line.split()
            if ws[0] == "row":
                iseq.append(ws[1] == "eq")
                rhs.append(fnum(ws[2]))
                for t in ws[3:]:
                    j, a = t.split(":", 1)
                    rr.append(m)
                    cc.append(int(j))
                    vv.append(fnum(a))
                m += 1
            elif ws[0] == "box":
                j = int(ws[1])
                lo[j] = fnum(ws[2])
                hi[j] = fnum(ws[3])
            elif ws[0] == "vars":
                assert int(ws[1]) == n
        self.m = m
        self.A = csr_matrix((vv, (rr, cc)), shape=(m, n))
        self.b = np.array(rhs)
        self.iseq = np.array(iseq, dtype=bool)
        self.lo, self.hi = lo, hi
        ln = sorted(j for j, nm in enumerate(self.names) if nm.startswith("ln."))
        self.ln = ln
        # the row  -sum ln <= -12
        self.main = None
        for i in range(m):
            if not iseq[i] and rhs[i] == -TARGET:
                r = self.A.getrow(i)
                if sorted(r.indices.tolist()) == ln and np.all(r.data == -1.0):
                    self.main = i
                    break
        if self.main is None:
            raise RuntimeError("no main row")
        self.res = None

    def solve(self):
        """(value, x, y): the maximum of the sum of `ln` without the main row (-inf: infeasible;
        +inf: the solver failed), a maximizer, and the multipliers of all the rows with 1 on the
        main row (None when there is none)."""
        if self.res is not None:
            return self.res
        ub = np.array([i for i in range(self.m) if not self.iseq[i] and i != self.main])
        eq = np.array([i for i in range(self.m) if self.iseq[i]])
        c = np.zeros(self.n)
        c[self.ln] = -1.0
        kw = {}
        if len(eq):
            kw = dict(A_eq=self.A[eq], b_eq=self.b[eq])
        r = linprog(c, A_ub=self.A[ub], b_ub=self.b[ub], bounds=np.column_stack([self.lo, self.hi]),
                    method="highs", **kw)
        if r.status == 0:
            y = np.zeros(self.m)
            y[ub] = -r.ineqlin.marginals
            if len(eq):
                y[eq] = -r.eqlin.marginals
            y[self.main] = 1.0
            self.res = (-r.fun, r.x, y)
        elif r.status == 2:
            self.res = (-math.inf, None, None)
        else:
            self.res = (math.inf, None, None)
        return self.res

    def holds(self, x, tol=1e-9):
        """`x` satisfies all the rows and boxes (the main row included)."""
        if len(x) != self.n:
            return False
        if np.any(x < self.lo - tol) or np.any(x > self.hi + tol):
            return False
        d = self.A @ x - self.b
        if np.any(d[~self.iseq] > tol) or np.any(np.abs(d[self.iseq]) > tol):
            return False
        return True

    def certificate(self):
        """A certificate line of the case, or None."""
        v, _, y = self.solve()
        if not v < TARGET - MARGIN:
            return None
        d = R.parse_data(self.text)
        try:
            yc, bound = R.certify_inf(d, y=None if y is None else [float(t) for t in y])
        except R.NoCertificate:
            return None
        if not bound < 0:
            return None
        return R.sparse_line(yc)


NEG = {"ynLe": "ynGe", "ynGe": "ynLe", "yeLe": "yeGe", "yeGe": "yeLe", "perLe": "perGe",
       "perGe": "perLe"}


def neg(h):
    return [NEG[h[0]]] + h[1:]


def candidates(case):
    """The splits that apply to the case: (command, [step of each case], hypothesis or None)."""
    out = []
    # the pairs of nodes with a hypothesis on their distance: a face with such a diagonal is
    # already in a case of its split
    pairs = set()
    for h in case.hyps:
        if h[0] in ("yeLe", "yeGe", "yeLeS8", "yeGeS8"):
            pairs.add(frozenset((int(h[1]), int(h[2]))))
    for i, alle, nodes in case.faces:
        k = len(nodes)
        if alle and k in (4, 5, 6) and not any(
                frozenset((nodes[a], nodes[b])) in pairs
                for a in range(k) for b in range(a + 2, k) if (a, b) != (0, k - 1)):
            num = {4: 5, 5: 11, 6: 7}[k]
            out.append((f"s{k} {i}", [f"s{k} {i} {j}" for j in range(num)], None))
    ynle, ynge, yele, yege, per = {}, {}, {}, {}, set()
    for h in case.hyps:
        if h[0] == "ynLe":
            ynle[int(h[1])] = min(ynle.get(int(h[1]), 9.0), qnum(h[2]))
        elif h[0] == "ynGe":
            ynge[int(h[1])] = max(ynge.get(int(h[1]), 0.0), qnum(h[2]))
        elif h[0] in ("yeLe", "yeGe"):
            e = frozenset((int(h[1]), int(h[2])))
            if h[0] == "yeLe":
                yele[e] = min(yele.get(e, 9.0), qnum(h[3]))
            else:
                yege[e] = max(yege.get(e, 0.0), qnum(h[3]))
        elif h[0] in ("perLe", "perGe"):
            per.add(frozenset(int(t) for t in h[1:4]))
    nodes = sorted(int(nm[3:]) for nm in case.names if nm.startswith("yn."))
    for i in nodes:
        if ynle.get(i, 9.0) <= 2.18:
            continue
        if ynge.get(i, 0.0) < 2.18:
            out.append((f"hyp ynLe {i} 218/100", None, ["ynLe", str(i), "218/100"]))
        elif ynle.get(i, 9.0) > 2.36 and ynge.get(i, 0.0) < 2.36:
            out.append((f"hyp ynLe {i} 236/100", None, ["ynLe", str(i), "236/100"]))
    seen = set()
    for _, _, f in case.faces:
        if len(f) != 3:
            continue
        if frozenset(f) not in per and all(
                yege.get(frozenset((f[j], f[(j + 1) % 3])), 0.0) < 2.52 for j in range(3)) and not all(
                yele.get(frozenset((f[j], f[(j + 1) % 3])), 9.0) <= 2.25 for j in range(3)):
            out.append((f"hyp perLe {f[0]} {f[1]} {f[2]} 625/100", None,
                        ["perLe", str(f[0]), str(f[1]), str(f[2]), "625/100"]))
        for j in range(3):
            a, b = f[j], f[(j + 1) % 3]
            e = frozenset((a, b))
            if e in seen:
                continue
            seen.add(e)
            if yele.get(e, 9.0) <= 2.25 or yege.get(e, 0.0) >= 2.25:
                continue
            out.append((f"hyp yeLe {a} {b} 225/100", None, ["yeLe", str(a), str(b), "225/100"]))
    return out


def hyp_value(case, x, h):
    """The value at `x` of the left side of the hypothesis `h` (`... <= q`)."""
    def ye(a, b):
        j = case.index.get(f"ye.{a}.{b}")
        if j is None:
            j = case.index[f"ye.{b}.{a}"]
        return x[j]
    if h[0] == "ynLe":
        return x[case.index[f"yn.{h[1]}"]]
    if h[0] == "yeLe":
        return ye(h[1], h[2])
    return ye(h[1], h[2]) + ye(h[2], h[3]) + ye(h[3], h[1])


def dih_y(y1, y2, y3, y4, y5, y6):
    """The dihedral angle along the first edge of a simplex with the edges `y1 .. y6`."""
    x1, x2, x3, x4, x5, x6 = (t * t for t in (y1, y2, y3, y4, y5, y6))
    delta = (x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) + x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6)
             + x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x1 * x3 * x5
             - x1 * x2 * x6 - x4 * x5 * x6)
    d4 = (-x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6
          + x1 * (-x1 + x2 + x3 - x4 + x5 + x6))
    return math.pi / 2 + math.atan2(-d4, math.sqrt(max(4 * x1 * delta, 0.0)))


def hint(case, x):
    """The split of the triangle where the angle of the linear program is farthest from the
    angle of its edges (the heuristic of Flyspeck's `hard_lp.ml`): first the perimeter of the
    triangle, then the heights of its nodes, then its edges.  None when nothing is left."""
    ynle, ynge, yele, yege, per = {}, {}, {}, {}, set()
    for h in case.hyps:
        if h[0] == "ynLe":
            ynle[int(h[1])] = min(ynle.get(int(h[1]), 9.0), qnum(h[2]))
        elif h[0] == "ynGe":
            ynge[int(h[1])] = max(ynge.get(int(h[1]), 0.0), qnum(h[2]))
        elif h[0] in ("yeLe", "yeGe"):
            e = frozenset((int(h[1]), int(h[2])))
            if h[0] == "yeLe":
                yele[e] = min(yele.get(e, 9.0), qnum(h[3]))
            else:
                yege[e] = max(yege.get(e, 0.0), qnum(h[3]))
        elif h[0] in ("perLe", "perGe"):
            per.add(frozenset(int(t) for t in h[1:4]))

    def ye(a, b):
        j = case.index.get(f"ye.{a}.{b}")
        if j is None:
            j = case.index[f"ye.{b}.{a}"]
        return x[j]

    def node_new(i):        # neither low nor high
        return ynle.get(i, 9.0) > 2.18 and ynge.get(i, 0.0) < 2.18

    def node_highish(i):    # high, not yet below or above 2.36
        return ynge.get(i, 0.0) >= 2.18 and ynle.get(i, 9.0) > 2.36 and ynge.get(i, 0.0) < 2.36

    def edge_new(a, b):
        e = frozenset((a, b))
        return yele.get(e, 9.0) > 2.25 and yege.get(e, 0.0) < 2.25

    best = None
    for _, _, f in case.faces:
        if len(f) != 3:
            continue
        flat = any(yege.get(frozenset((f[j], f[(j + 1) % 3])), 0.0) >= 2.52 for j in range(3))
        if not flat and frozenset(f) not in per:
            w, cmd = 1.0, ["perLe", str(f[0]), str(f[1]), str(f[2]), "625/100"]
        else:
            new = [i for i in f if node_new(i)]
            high = [i for i in f if node_highish(i)]
            edges = [] if flat else [(f[j], f[(j + 1) % 3]) for j in range(3)
                                     if edge_new(f[j], f[(j + 1) % 3])]
            if new:
                w, cmd = 0.7, ["ynLe", str(new[0]), "218/100"]
            elif high:
                w, cmd = 0.49, ["ynLe", str(high[0]), "236/100"]
            elif edges:
                w, cmd = 0.3, ["yeLe", str(edges[0][0]), str(edges[0][1]), "225/100"]
            else:
                continue
        for j in range(3):
            a, b, c = f[j], f[(j + 1) % 3], f[(j + 2) % 3]
            k = case.index.get(f"azim.{a}.{b}")
            if k is None:
                continue
            d = abs(x[k] - dih_y(x[case.index[f"yn.{a}"]], x[case.index[f"yn.{b}"]],
                                 x[case.index[f"yn.{c}"]], ye(b, c), ye(a, c), ye(a, b)))
            if best is None or w * d > best[0]:
                best = (w * d, cmd)
    return None if best is None else best[1]


class Search:
    def __init__(self, srv, g, max_cases, max_depth, log, mode):
        self.srv, self.g, self.mode = srv, g, mode
        self.max_cases, self.max_depth = max_cases, max_depth
        self.cache = {}
        self.lines = []
        self.cases = 0       # cases of the tree
        self.leaves = 0
        self.lps = 0         # linear programs solved
        self.log = log

    def case(self, steps):
        key = tuple(steps)
        c = self.cache.get(key)
        if c is None:
            c = Case(self.srv.ask(f"lp {self.g} " + " ; ".join(steps)))
            self.cache[key] = c
        return c

    def value(self, steps):
        c = self.case(steps)
        if c.res is None:
            self.lps += 1
        return c.solve()[0]

    def choose_hint(self, steps, case):
        """Flyspeck's rule: the cases of the first face with more than three darts; then the
        hint."""
        v, x, _ = case.solve()
        for cmd, kids, h in candidates(case):
            if h is None:
                return ((math.nan, len(kids), len(kids)), cmd, kids)
        if x is None:
            return None
        h = hint(case, x)
        if h is None:
            return None
        return ((math.nan, 2, 2), "hyp " + " ".join(h), ["hyp " + " ".join(h), "hyp " + " ".join(neg(h))])

    def choose(self, steps, case):
        if self.mode == "hint":
            return self.choose_hint(steps, case)
        v, x, _ = case.solve()
        best = None
        for cmd, kids, h in candidates(case):
            if h is not None:
                kids = ["hyp " + " ".join(h), "hyp " + " ".join(neg(h))]
                if x is not None:
                    # the case that contains the maximizer first
                    first = 0 if hyp_value(case, x, h) <= qnum(h[-1]) else 1
                    c1 = self.case(steps + [kids[first]])
                    if c1.holds(x):
                        self.cache.pop(tuple(steps + [kids[first]]), None)
                        continue
                    v1 = self.value(steps + [kids[first]])
                    if v1 > v - NOGAIN:
                        self.cache.pop(tuple(steps + [kids[first]]), None)
                        continue
            vals = [self.value(steps + [k]) for k in kids]
            nopen = sum(1 for t in vals if not t < TARGET - MARGIN)
            score = (max(vals), nopen, len(kids))
            if best is None or score < best[0]:
                if best is not None:
                    for k in best[2]:
                        self.cache.pop(tuple(steps + [k]), None)
                best = (score, cmd, kids)
            else:
                for k in kids:
                    self.cache.pop(tuple(steps + [k]), None)
        if best is None or not best[0][0] < math.inf:
            return self.choose_hint(steps, case)
        return best

    def run(self, steps, depth):
        self.cases += 1
        if self.cases > self.max_cases:
            raise GiveUp(f"more than {self.max_cases} cases")
        case = self.case(steps)
        v = self.value(steps)
        if v < TARGET - MARGIN:
            y = case.certificate()
            if y is not None:
                self.lines.append("leaf " + y)
                self.leaves += 1
                self.cache.pop(tuple(steps), None)
                return
        if depth >= self.max_depth:
            raise GiveUp(f"depth {depth} at {' ; '.join(steps)}")
        best = self.choose(steps, case)
        if best is None:
            raise GiveUp(f"no split helps (value {v:.6f}) at {' ; '.join(steps)}")
        self.cache.pop(tuple(steps), None)
        score, cmd, kids = best
        if self.log:
            print(f"  {self.g} depth {depth} value {v:.5f}: {cmd} -> {score[0]:.5f}, "
                  f"{score[1]} of {score[2]} open", flush=True)
        self.lines.append(cmd)
        for k in kids:
            self.run(steps + [k], depth + 1)


def parse_graphs(specs, count):
    out = []
    for s in specs:
        if s == "all":
            out += range(count)
        elif "-" in s:
            a, b = s.split("-")
            out += range(int(a), int(b) + 1)
        else:
            out.append(int(s))
    return out


def work(args, graphs, wid):
    global R
    sys.path.insert(0, args.realfp)
    import realfp_lp
    R = realfp_lp
    srv = Server(args.serve)
    os.makedirs(os.path.join(args.out, "trees"), exist_ok=True)
    logf = open(os.path.join(args.out, f"log{wid}.txt"), "a")
    for g in graphs:
        path = os.path.join(args.out, "trees", f"{g}.tree")
        if os.path.exists(path):
            continue
        t0 = time.time()
        s = Search(srv, g, args.max_cases, args.max_depth, args.verbose, args.mode)
        try:
            s.run([], 0)
            with open(path + ".tmp", "w") as f:
                f.write("\n".join(s.lines) + "\n")
            os.replace(path + ".tmp", path)
            msg = f"{g} ok cases {s.cases} leaves {s.leaves} lps {s.lps} time {time.time() - t0:.1f}"
        except GiveUp as e:
            msg = f"{g} FAIL cases {s.cases} leaves {s.leaves} lps {s.lps} time {time.time() - t0:.1f}: {e}"
        logf.write(msg + "\n")
        logf.flush()
        if args.verbose or wid == 0:
            print(msg, flush=True)
    srv.close()


def check(args, graphs):
    srv = Server(args.serve)
    ok = bad = missing = 0
    for g in graphs:
        path = os.path.join(args.out, "trees", f"{g}.tree")
        if not os.path.exists(path):
            missing += 1
            continue
        r = srv.ask(f"check {g}", open(path).read().rstrip("\n"))
        if r == ["ok"]:
            ok += 1
        else:
            bad += 1
            print(f"{g}: {r}", flush=True)
    srv.close()
    print(f"checked: {ok} ok, {bad} bad, {missing} without a tree")
    return bad == 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("graphs", nargs="+", help="indices of archive graphs: N, A-B or all")
    ap.add_argument("--serve", required=True, help="the executable lp_serve")
    ap.add_argument("--realfp", help="the directory lp of realfp (with realfp_lp.py)")
    ap.add_argument("--out", required=True, help="output directory (trees/G.tree, logs)")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--max-cases", type=int, default=2000)
    ap.add_argument("--max-depth", type=int, default=40)
    ap.add_argument("--mode", choices=["strong", "hint"], default="strong",
                    help="strong: try every split and take the best one (the hint when none "
                         "helps); hint: split the faces first, then follow the hint")
    ap.add_argument("--check", action="store_true", help="check the trees with the server")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    srv = Server(args.serve)
    count = int(srv.ask("count")[0])
    srv.close()
    graphs = parse_graphs(args.graphs, count)
    if args.check:
        sys.exit(0 if check(args, graphs) else 1)
    if not args.realfp:
        ap.error("--realfp is required for the search")
    if args.jobs <= 1:
        work(args, graphs, 0)
    else:
        import multiprocessing as mp
        ps = [mp.Process(target=work, args=(args, graphs[w::args.jobs], w)) for w in range(args.jobs)]
        for p in ps:
            p.start()
        for p in ps:
            p.join()


if __name__ == "__main__":
    main()
