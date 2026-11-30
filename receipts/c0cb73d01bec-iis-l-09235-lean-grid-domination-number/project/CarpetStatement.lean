import CarpetLower
import CarpetUpper

namespace Carpet

/-- The minimum of the cardinalities of all dominating sets on the level-n board. -/
theorem sierpinski_carpet_domination (n : ℕ) (hn : 2≤n) :
    IsLeast {m : ℕ | ∃ D : Finset Vertex, Dominates (blocks (n-1)) D ∧ D.card=m}
      (2^(3*n-2)+2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have idn : k+2-1=k+1 := by omega
  rw [idn]
  have val : 2*(blocks (k+1)).card+2=2^(3*(k+2)-2)+2 := by
    rw [blocks_card]
    change 2*((2^3)^(k+1))+2=_
    rw [←pow_mul,show 3*(k+2)-2=3*(k+1)+1 by omega,pow_succ]
    ring
  obtain ⟨D,hD,hc⟩ := upper (k+1)
  have he := lower hD
  constructor
  · exact ⟨D,hD,(le_antisymm hc he).trans val⟩
  · rintro m ⟨E,hE,rfl⟩
    rw [←val]
    exact lower hE

#print axioms sierpinski_carpet_domination

end Carpet
