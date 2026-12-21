import os, re, sys
FORMAL=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')   # the folder `formal`
from fractions import Fraction as F
src=open(os.path.join(FORMAL,'KeplerIneq','Records.lean'),encoding='utf-8').read()
HM=1.2317544220903216
ATOM={'&2':(F(2),F(0)),'&2 * hminus':(F(0),F(2)),'&2 * h0':(F(63,25),F(0)),'&2 * hplus':(F(6627,2500),F(0))}
def mid(a,b): return ((a[0]+b[0])/2,(a[1]+b[1])/2)
def top_split(s,ch):
    out=[];d=0;cur=''
    for c in s:
        if c in '([': d+=1
        if c in ')]': d-=1
        if c==ch and d==0: out.append(cur);cur=''
        else: cur+=c
    out.append(cur);return [x.strip() for x in out]
def parse(s):
    s=s.strip()
    if s.startswith('pathL'):
        a,b=parse(s[5:]);return (a,mid(a,b))
    if s.startswith('pathR'):
        a,b=parse(s[5:]);return (mid(a,b),b)
    assert s[0]=='(' and s[-1]==')',s
    inner=s[1:-1]
    parts=top_split(inner,',')
    if len(parts)==2: return (ATOM[parts[0]],ATOM[parts[1]])
    return parse(inner)
def val(p): return float(p[0])+float(p[1])*HM
def lean(p):
    c,k=p
    def fr(x): return f"({x.numerator}/{x.denominator} : ℝ)"
    if k==0: return fr(c)
    if c==0: return f"{fr(k)} * Flyspeck.hminus"
    return f"({fr(c)} + {fr(k)} * Flyspeck.hminus)"
cases=[]
n=0
while True:
    ok=True;boxes=[]
    for i in range(1,5):
        m=re.search(r"Flyspeck record `OXLZLEZ 6346351218 %d %d`\. -/\n/- HOL Light:\n\s*mk_tplate template \[(.*?)\] -/"%(i,n),src,re.S)
        if not m: ok=False;break
        el=top_split(m.group(1).replace('\n',' '),';')
        boxes.append((parse(el[0]),parse(el[3])))
    if not ok: break
    ys=set(b[0] for b in boxes); assert len(ys)==1,(n,ys)
    cases.append([boxes[0][0]]+[b[1] for b in boxes])
    n+=1
print(len(cases),file=sys.stderr)
VARS=['y','c1','c2','c3','c4']
A2=ATOM['&2'];AM=ATOM['&2 * hminus'];AP=ATOM['&2 * hplus']
root=[(AM,AP),(AM,AP),(A2,AM),(A2,AM),(A2,AM)]
EPS=1e-12
def contains(box,cell): return all(val(b[0])<=val(c[0])+EPS and val(c[1])<=val(b[1])+EPS for b,c in zip(box,cell))
def meets(box,cell): return all(val(b[0])<val(c[1])-EPS and val(c[0])<val(b[1])-EPS for b,c in zip(box,cell))
leaves=0
LEAFARGS="⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩\n{ind}  ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩\n{ind}  ha12 ha23 ha34 ha14 hb12 hb23 hb34 hb14 hs\n"
def build(cell):
    global leaves
    for k,box in enumerate(cases):
        if contains(box,cell):
            leaves+=1
            return ('leaf',k,1)
    cand={}
    for box in cases:
        if not meets(box,cell): continue
        for j in range(5):
            for e in box[j]:
                if val(cell[j][0])+EPS<val(e)<val(cell[j][1])-EPS:
                    cand[(j,e)]=cand.get((j,e),0)+1
    assert cand,("uncovered",cell)
    (j,e),_=max(cand.items(),key=lambda t:(t[1],-t[0][0]))
    lo=list(cell);lo[j]=(cell[j][0],e)
    hi=list(cell);hi[j]=(e,cell[j][1])
    a=build(lo);b=build(hi)
    cn=lambda t: t[2] if t[0]=='leaf' else t[5]
    return ('split',j,e,a,b,cn(a)+cn(b),lo,hi)
LIMIT=6
lemmas=[]
def render(node,cell,ind,top=False):
    if node[0]=='leaf':
        return ind+f"exact ox_case_{node[1]} Hox "+LEAFARGS.format(ind=ind)
    _,j,e,a,b,cnt,lo,hi=node
    if cnt>LIMIT and not top:
        name=emit(node,cell)
        return ind+f"exact {name} Hox "+LEAFARGS.format(ind=ind)
    s=ind+f"rcases le_total {VARS[j]} {lean(e)} with h | h\n"
    s+=ind+"·\n"+render(a,lo,ind+"  ")
    s+=ind+"·\n"+render(b,hi,ind+"  ")
    return s
def emit(node,cell):
    body=render(node,cell,"  ",top=True)
    name=f"ox_cell_{len(lemmas)}"
    hy=''.join(f"    (h{v} : {lean(b[0])} ≤ {v} ∧ {v} ≤ {lean(b[1])})\n" for v,b in zip(VARS,cell))
    lemmas.append(f"""theorem {name} (Hox : Flyspeck.P_ox3q1h)
    {{y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}}
{hy}{ab}{hs}{concl} := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
{body}
""")
    return name
S1="y a12 a14 c1 b14 b12";S2="y a23 a12 c2 b12 b23";S3="y a34 a23 c3 b23 b34";S4="y a14 a34 c4 b34 b14"
concl=f'''    0 < Flyspeck.gamma4fgcy {S1} Flyspeck.lmfun / 2 +
      Flyspeck.beta_bump_force_y {S1} +
      Flyspeck.gamma4fgcy {S2} Flyspeck.lmfun +
      Flyspeck.gamma4fgcy {S3} Flyspeck.lmfun +
      Flyspeck.gamma4fgcy {S4} Flyspeck.lmfun'''
ab=''.join(f"    (h{v} : 2 ≤ {v} ∧ {v} ≤ 2 * Flyspeck.hminus)\n" for v in "a12 a23 a34 a14 b12 b23 b34 b14".split())
hs=f'''    (hs : Flyspeck.dih_y {S1} + Flyspeck.dih_y {S2} + Flyspeck.dih_y {S3} +
      Flyspeck.dih_y {S4} = 2 * π) :
'''
out='''/-
The first half of the main statement, stage 52: the inequality for three quarters and a
4-cell around a critical edge (for `OXLZLEZ`; Flyspeck `combinator_lemma`, `mk13ner`,
`ox3q1h_merge` in `nonlinear/merge_ineq.hl`).

The hypothesis `ox3q1h` is 46 cases of 5 records: one for each of the four cells, and a
linear one that makes the four add up.  `ox_case_n` is the inequality on the domain of the
case `n`; `ox3q1h_merge` is the inequality on the whole domain, the 46 domains covering it.

This file is written by a script (`gen_ox.py`), from the domains of the records.
-/
import KeplerSample.FourZtg

namespace Kepler.Sample
open Real

set_option maxHeartbeats 1600000

'''
MAXN=int(sys.argv[1]) if len(sys.argv)>1 else len(cases)
for k,box in enumerate(cases[:MAXN]):
    hy=''.join(f"    (h{v} : {lean(b[0])} ≤ {v} ∧ {v} ≤ {lean(b[1])})\n" for v,b in zip(VARS,box))
    out+=f'''theorem ox_case_{k} (Hox : Flyspeck.P_ox3q1h)
    {{y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}}
{hy}{ab}{hs}{concl} := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  have h0 : Flyspeck.h0 = 63 / 50 := rfl
  have r0 := Hox.OXLZLEZ_6346351218_0_{k} y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2)
    ((a14 + b14) / 2)
  have r1 := Hox.OXLZLEZ_6346351218_1_{k} {S1}
  have r2 := Hox.OXLZLEZ_6346351218_2_{k} {S2}
  have r3 := Hox.OXLZLEZ_6346351218_3_{k} {S3}
  have r4 := Hox.OXLZLEZ_6346351218_4_{k} {S4}
  simp only [Flyspeck.ineq, Flyspeck.pathL, Flyspeck.pathR] at r0 r1 r2 r3 r4
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  have q0 := r0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have q1 := r1 ⟨by linarith, by linarith⟩ ha12 ha14 ⟨by linarith, by linarith⟩ hb14 hb12
  have q2 := r2 ⟨by linarith, by linarith⟩ ha23 ha12 ⟨by linarith, by linarith⟩ hb12 hb23
  have q3 := r3 ⟨by linarith, by linarith⟩ ha34 ha23 ⟨by linarith, by linarith⟩ hb23 hb34
  have q4 := r4 ⟨by linarith, by linarith⟩ ha14 ha34 ⟨by linarith, by linarith⟩ hb34 hb14
  linarith

'''
if MAXN==len(cases):
    T=build(root)
    print("leaves",leaves,file=sys.stderr)
    top=emit(T,root)
    out+=''.join(lemmas)
    out+=f"""/-- `ox3q1h_merge`. -/
theorem ox3q1h_merge (Hox : Flyspeck.P_ox3q1h)
    {{y c1 c2 c3 c4 a12 a23 a34 a14 b12 b23 b34 b14 : ℝ}}
    (hy : 2 * Flyspeck.hminus ≤ y ∧ y ≤ 2 * Flyspeck.hplus)
    (hc1 : 2 * Flyspeck.hminus ≤ c1 ∧ c1 ≤ 2 * Flyspeck.hplus)
    (hc2 : 2 ≤ c2 ∧ c2 ≤ 2 * Flyspeck.hminus) (hc3 : 2 ≤ c3 ∧ c3 ≤ 2 * Flyspeck.hminus)
    (hc4 : 2 ≤ c4 ∧ c4 ≤ 2 * Flyspeck.hminus)
{ab}{hs}{concl} := by
  have hp : Flyspeck.hplus = 6627 / 5000 := rfl
  obtain ⟨y1, y2⟩ := hy
  obtain ⟨d1, d1'⟩ := hc1
  obtain ⟨d2, d2'⟩ := hc2
  obtain ⟨d3, d3'⟩ := hc3
  obtain ⟨d4, d4'⟩ := hc4
  exact {top} Hox """+LEAFARGS.format(ind="  ")+"""
"""
out+="end Kepler.Sample\n"
open(os.path.join(FORMAL,'KeplerSample','Ox3q1h.lean'),'w',encoding='utf-8',newline='\n').write(out)
