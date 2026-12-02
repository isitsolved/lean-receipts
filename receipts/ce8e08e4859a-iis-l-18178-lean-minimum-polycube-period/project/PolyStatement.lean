import PolyAffine
import PolyPeriod

namespace CubeCells

noncomputable def offset (n : ℕ) : ℚ := minimumClasses n - (n:ℚ)/48

def IsTailPeriod (p : ℕ) : Prop := ∃ N, ∀ n ≥ N, offset (n+p)=offset n

theorem divides_period {p : ℕ} (h : IsTailPeriod p) : 48 ∣ p := by
  obtain ⟨n,hn⟩ := h
  have he := hn n (Nat.le_refl _)
  unfold offset at he
  push_cast at he
  have e : (p:ℚ)=48*((minimumClasses (n+p):ℚ)-minimumClasses n) := by linarith
  have ez : (p:ℤ)=48*((minimumClasses (n+p):ℤ)-minimumClasses n) := by exact_mod_cast e
  exact_mod_cast (show (48:ℤ) ∣ (p:ℤ) from ⟨_,ez⟩)

theorem period_from_seeds
    (hs : ∀ r : Fin 48, ∃ S : Finset Pt, Polycube S ∧ Full S ∧
      (∃x∈S,Free x) ∧ S.card%48=r.val) : IsTailPeriod 48 := by
  obtain ⟨N,hn⟩ := period_arith minimumClasses growingShape minimum_size
    (fun _ _ => growing_min) optimal_growing (fun _ _ => growing_step)
    (fun r => by
      obtain ⟨S,hp,hf,hfr,hr⟩ := hs r
      exact ⟨_,_,hr,S,hp,hf,hfr,rfl,rfl⟩)
  refine ⟨N,fun n h => ?_⟩
  rw [offset,offset,hn n h]
  push_cast
  ring

end CubeCells
