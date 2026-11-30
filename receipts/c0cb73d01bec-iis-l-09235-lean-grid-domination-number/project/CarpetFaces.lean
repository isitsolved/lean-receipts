import CarpetBasic

namespace Carpet

def EndHits (N : ℕ) (p : Port) (s : Dir) : Prop :=
  (∃ i : Fin N, p = (edge N s i.val,s)) ∨ p = (edge N s 0,s+3) ∨
    p = (edge N s ((N:ℤ)-1),s+1)

def DupHits (N : ℕ) (p : Port) (s : Dir) : Prop :=
  ∃ i : Fin N, p.1 = edge N s i.val ∧
    (p.2 = s ∨ (p.2 = s+1 ∧ i.val+1 < N) ∨ (p.2 = s+3 ∧ 0 < i.val))

end Carpet
