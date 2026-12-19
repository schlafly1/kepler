"""Pack the case trees of the linear programs into batches, for the proof.

  python scripts/lp_pack.py TREES

`TREES` is the directory of the files `G.tree` that `scripts/lp_search.py` and
`scripts/lp_shrink.py` write.  The batches are the files `data/lp_trees/bNNN.txt`: the trees of
consecutive graphs of the archive, with a line `#` between two trees.  For each batch the script
writes the module `KeplerTame/Computation/LpTrees/BNNN.lean`, which checks it by `native_decide`,
and it writes `KeplerSample/LpTreesAll.lean`, which puts the batches together.

`data/lp_trees.tar.xz` holds the batches:
  tar -cJf data/lp_trees.tar.xz -C data lp_trees      (to pack)
  tar -xJf data/lp_trees.tar.xz -C data               (to unpack, before the build)
"""
import os
import sys

CAP = 3_000_000   # a batch is closed when it reaches this size


def main():
    src = sys.argv[1]
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    n = len([f for f in os.listdir(src) if f.endswith('.tree')])
    out = os.path.join(root, 'data', 'lp_trees')
    mods = os.path.join(root, 'KeplerTame', 'Computation', 'LpTrees')
    os.makedirs(out, exist_ok=True)
    os.makedirs(mods, exist_ok=True)
    for d in (out, mods):
        for f in os.listdir(d):
            if f.startswith(('b', 'B')) and f[1:4].isdigit():
                os.remove(os.path.join(d, f))
    batches = []          # (first graph, number of graphs)
    cur, size, first = [], 0, 0
    for g in range(n):
        t = open(os.path.join(src, f'{g}.tree')).read().strip('\n') + '\n'
        assert '#' not in t
        cur.append(t)
        size += len(t)
        if size >= CAP or g == n - 1:
            k = len(batches)
            with open(os.path.join(out, f'b{k:03d}.txt'), 'w', newline='\n') as f:
                f.write('#\n'.join(cur))
            batches.append((first, len(cur)))
            cur, size, first = [], 0, g + 1
    for k, (a, m) in enumerate(batches):
        with open(os.path.join(mods, f'B{k:03d}.lean'), 'w', newline='\n') as f:
            f.write(f'''/-
The case trees of the graphs {a} to {a + m - 1} of the archive pass the check.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerTame.LpTreeText

namespace Tame

theorem lpTrees{k:03d} :
    batchCheck {a} {m} (include_str "../../../data/lp_trees/b{k:03d}.txt") = true := by
  native_decide

end Tame
''')
    with open(os.path.join(mods, 'Length.lean'), 'w', newline='\n') as f:
        f.write(f'''/-
The number of graphs of the archive.  Written by `scripts/lp_pack.py`.
-/
import KeplerTame.Archive

namespace Tame

theorem archive_length : Archive.length = {n} := by native_decide

end Tame
''')
    with open(os.path.join(root, 'KeplerSample', 'LpTreesAll.lean'), 'w', newline='\n') as f:
        f.write('''/-
Every graph of the archive has a case tree that passes the check, and so
`linear_programming_results` holds for the archive.
Written by `scripts/lp_pack.py`; the trees are in `data/lp_trees.tar.xz`.
-/
import KeplerSample.LpTree
import KeplerTame.Computation.LpTrees.Length
''')
        for k in range(len(batches)):
            f.write(f'import KeplerTame.Computation.LpTrees.B{k:03d}\n')
        f.write('''
namespace Kepler.Sample

/-- The graph `j` of the archive has a case tree that passes the check. -/
def HasTree (j : Nat) : Prop :=
  ∀ L, Tame.Archive[j]? = some L → ∃ cmds, Tame.treeCheck L cmds = true

theorem hasTree_of_batch {a n : Nat} {s : String} (h : Tame.batchCheck a n s = true)
    {j : Nat} (h1 : a ≤ j) (h2 : j < a + n) : HasTree j := by
  intro L hL
  have hi : j - a < n := by omega
  have h' := List.all_eq_true.1 h (j - a) (List.mem_range.2 hi)
  have hj : a + (j - a) = j := by omega
  rw [hj, hL] at h'
  split at h'
  · rename_i L' t e1 e2
    cases e1
    unfold Tame.treeCheckText at h'
    split at h'
    · exact ⟨_, h'⟩
    · exact absurd h' Bool.false_ne_true
  · exact absurd h' Bool.false_ne_true

''')
        f.write('theorem hasTree_lt_0 : ∀ j, j < 0 → HasTree j := fun j h => absurd h (Nat.not_lt_zero j)\n\n')
        for k, (a, m) in enumerate(batches):
            f.write(f'''theorem hasTree_lt_{a + m} : ∀ j, j < {a + m} → HasTree j := fun j h =>
  if h' : j < {a} then hasTree_lt_{a} j h'
  else hasTree_of_batch Tame.lpTrees{k:03d} (Nat.le_of_not_lt h') h

''')
        f.write(f'''/-- Every graph of the archive has a case tree that passes the check. -/
theorem archive_trees : ∀ L ∈ Tame.Archive, ∃ cmds, Tame.treeCheck L cmds = true := by
  intro L hL
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hL
  have hj' := hj
  rw [Tame.archive_length] at hj'
  exact hasTree_lt_{n} j hj' L (by rw [List.getElem?_eq_getElem hj, e])

/-- `linear_programming_results` for the archive. -/
theorem linearProgrammingResults_archive (K : Flyspeck.P_kcblrqc_ineq_def) :
    LinearProgrammingResults Tame.Archive :=
  lp_results_of_trees K archive_trees

end Kepler.Sample
''')
    print(len(batches), 'batches;', n, 'graphs')


if __name__ == '__main__':
    main()
