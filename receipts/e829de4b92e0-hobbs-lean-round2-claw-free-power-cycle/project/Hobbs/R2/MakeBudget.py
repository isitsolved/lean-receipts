"""Specialize the twelve symbolic inequalities to measured row costs."""
from MakeDiagrams import base,templates,l,header,tail,circles
def generate():
    code='import Hobbs.R2.TBound\n'+header
    for h,(t,S) in enumerate(templates):
        F=circles(tuple(map(tuple,t)))
        L=[i for i,r in enumerate(t) if all(i in c or
           not any(set(r)&set(t[j]) for j in c) for c in S)]
        n=len(t)
        r=n//3+1
        k=f'{h:02d}'
        code+=f'''
theorem safe{k} : Safe d{k} {r} := by
  intro T A fit nd hm
  have chk : Known d{k} := verified_cycles cert{k}
  have marks := marks_ok fit chk {l(L)} (by decide +kernel) nd hm
  change A.length ≤ {len(L)} at marks
'''
        for i,c in enumerate(F):
            a=9 if list(c) in S else 17
            code+=f'''  have h{i} := target_ok fit chk {l(c)} {i} rfl
  change {a} ≤ lowerAt T {l(c)} at h{i}
'''
        vals=' '.join(f'(unitCost T {i})' for i in range(n))
        lo=' '.join(f'(unit_pos fit {i} (by decide +kernel))' for i in range(n))
        hyps=' '.join(f'h{i}' for i in range(len(F)))
        tot=' + '.join(f'unitCost T {i}' for i in range(n))
        code+=f'''  have gen := HobbsExact.Template.case{k} {vals}
    {lo}
  have sum : lowerEdges T = {tot} := by
    rw [units_total fit]
    change lowerAt T {l(list(range(n)))} = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*{r} + 6*{len(L)} ≤ 3*(lowerEdges T + 1 - {r}) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen {hyps} ⊢
    exact gen {hyps}
  clear sum gen {hyps}
  omega
'''
    code+='''
theorem recognized_safe {r : Nat} {T : Table} (h : Recognized (2*r-2) T)
    (A : List Nat) (nd : A.Nodup) (hm : ∀ i ∈ A, Eligible T i) :
    17*r + 6*A.length + 3*r ≤ 3*(lowerEdges T+1) := by
  obtain ⟨D,hD,n,U,fit,⟨rel⟩⟩ := h
  have safe : Safe D r := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with '''+'|'.join(['rfl']*len(templates))+'\n'
    for h,(t,S) in enumerate(templates):
        code+=f'''    · change {len(t)*2} = _ at n
      rw [show r = {len(t)//3+1} by omega]
      exact safe{h:02d}
'''
    code+='''
  have distinct := Renaming.nodup rel.inverse.eperm nd (fun i hi => (hm _ hi).1)
  have h := safe fit distinct (by
    intro i hi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
    exact rel.inverse.eligible (hm _ m))
  rw [List.length_map] at h
  rw [rel.lower_edges]
  exact h

#print axioms recognized_safe
'''
    (base/'TSafe.lean').write_text(code+tail,encoding='utf8')
if __name__=='__main__':
    generate()
