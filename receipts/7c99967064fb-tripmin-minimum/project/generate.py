"""Generate kernel-checked Lean data from the exact fractions in minima.py."""
from minima import *
def name(s):return '.e' if s=='e' else '.p'+s
def rule(a,b):return '('+name(a)+', '+name(b)+')'
def flag(h):return 'true' if h else 'false'
def define(key,typ,items):
    return 'def '+key+' : '+typ+'\n'+''.join('  | '+a+' => '+str(b)+'\n' for a,b in items)
s="""import Counts
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open GF
namespace Trip.Low
"""
s+='inductive Tag | '+' | '.join(families)+' deriving DecidableEq\n'
for k in 'PQ':
    s+=define('poly'+k,'Tag → P',[('.'+tag,r[k]) for tag,r in families.items()])
s+=define('label','Rule → Bool → Tag',[(rule(a,b)+', '+flag(h),'.'+r[t]) for (a,b),r in pairs.items() for h,t in enumerate('CH')])
s+=define('tailD','Rule → P',[(rule(a,b),r['D'][1:]) for (a,b),r in pairs.items()])
s+=define('numerators','Rule → Bool → List P',[(rule(a,b)+', '+flag(h),r['N'+t]) for (a,b),r in pairs.items() for h,t in enumerate('CH')])
s+="""
theorem tables (f : Rule) (h : Bool) :
    checkGF f h (tailD f) (numerators f h) (polyP (label f h)) (polyQ (label f h)) = true := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> cases h <;> decide +kernel
theorem reduced (t : Tag) (f : S) (e : act (polyQ t) f = cf (polyP t)) :
    Minimal f ((polyQ t).length-1) := by
  cases t
"""
for tag,r in families.items():
    p,q=r['P'],r['Q']
    s+=f"""  · exact byCert (polyP .{tag}) (polyQ .{tag}) {r['A']} {r['B']} {r['V']} {q[:-1]} ({q[-1]})
      (by decide) rfl (bezout _ _ _ _ _ (by decide +kernel)) f e
"""
s+="""
theorem sizes (t : Tag) :
    cf (polyP t) ((polyP t).length-1) ≠ 0 ∧ cf (polyQ t) 0 = 1 ∧
    cf (polyQ t) ((polyQ t).length-1) ≠ 0 := by
  cases t <;> decide +kernel
theorem classification (t : Triple) (h : Bool) :
    Sharp (polyP (label (norm t) h)) (polyQ (label (norm t) h)) (count t h) := by
  rw [normalized]
  have e := rational _ _ _ _ _ _ (tables (norm t) h)
  exact sharpOf _ _ _ e (reduced _ _ e) (sizes _).1
theorem firstOutput (t : Triple) (h : Bool) (b : Nat) :
    let i := label (norm t) h
    ((polyQ i).length-1 ≤ b ∧ Ends (act (polyQ i) (count t h)) b) ↔
      max ((polyQ i).length-1) (polyP i).length ≤ b := by
  dsimp only
  rw [(classification t h).2.2,Nat.max_le]
def rules := perms.flatMap fun a => perms.map fun b => (a,b)
def triples := perms.flatMap fun a => rules.map fun r => (a,r)
theorem coverage : triples.length = 216 ∧ triples.Nodup := by decide +kernel
theorem exhaustive (t : Triple) : t ∈ triples := by
  rcases t with ⟨a,b,c⟩
  exact List.mem_flatMap.mpr ⟨a,by cases a <;> decide,
    List.mem_map.mpr ⟨(b,c),by cases b <;> cases c <;> decide +kernel,rfl⟩⟩
"""
for h,k in enumerate('CH'):
    tags=[t for t in families if t[0]==k]
    ns=[6*sum(x[k]==t for x in pairs.values()) for t in tags]
    s+=f"""def tags{k} : List Tag := [{', '.join('.'+t for t in tags)}]
theorem histogram{k} : (tags{k}.map fun t =>
    (triples.filter fun u => decide (label (norm u) {flag(h)} = t)).length) = {ns} := by
  decide +kernel
"""
s+="""
theorem separation (i j : Tag) (h : i ≠ j) :
    cf (times (polyP i) (polyQ j)) ≠ cf (times (polyP j) (polyQ i)) := by
  let test (a b : Tag) := (List.range 8).any fun n =>
    decide (cf (times (polyP a) (polyQ b)) n ≠ cf (times (polyP b) (polyQ a)) n)
  have hc : test i j = true := by
    cases i <;> cases j <;> first | exact (h rfl).elim | decide +kernel
  obtain ⟨n,_,hn⟩ := List.any_eq_true.mp hc
  intro e
  exact of_decide_eq_true hn (congrFun e n)
theorem distinct (i j : Tag) (f g : S) (a : Sharp (polyP i) (polyQ i) f)
    (b : Sharp (polyP j) (polyQ j) g) : f = g ↔ i = j := by
  constructor
  · intro e; subst g
    apply Classical.byContradiction; intro h; apply separation _ _ h
    rw [cfTimes,cfTimes,comm,comm (polyP j),← a.1,← b.1,actComm]
  · intro e; subst j
    have eq := a.1.trans b.1.symm
    have one := (sizes i).2.1
    cases hq : polyQ i with
    | nil => rw [hq] at one; contradiction
    | cons x q =>
      rw [hq] at eq one
      exact GF.inject x q one _ _ eq
#print axioms classification
#print axioms histogramC
#print axioms histogramH
#print axioms distinct
end Trip.Low
"""
(base/'Catalogue.lean').write_text(s,encoding='utf-8')

