import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GlasbyPeak

/-- The original sum in (1.4), with x=a^l. -/
def row (m l x : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => row m l x i + (m.choose (i+1))^l * x^(i+1)

theorem source_term (m i l a : ℕ) :
    (m.choose i * a^i)^l = (m.choose i)^l * (a^l)^i := by
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i l]

private theorem expansion (m l x r : ℕ) :
    ∃ u : ℕ, row m l x (r+1) = 1+x*m^l+(x*x)*u := by
  induction r with
  | zero => exact ⟨0,by simp [row,Nat.mul_comm]⟩
  | succ k ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u+(m.choose (k+2))^l*x^k,?_⟩
    rw [row,h,pow_succ x (k+1),pow_succ x k]
    ring

private theorem product_congruence (m s l x r t : ℕ) :
    row m l x (r+1) * row s l x (t+1) ≡ 1+x*(m^l+s^l) [MOD x*x] := by
  obtain ⟨u,hu⟩ := expansion m l x r
  obtain ⟨v,hv⟩ := expansion s l x t
  let z := u+v+m^l*s^l+x*(m^l*v+s^l*u)+x*x*u*v
  have eq : row m l x (r+1) * row s l x (t+1) =
      (1+x*(m^l+s^l)) + (x*x)*z := by rw [hu,hv]; dsimp [z]; ring
  rw [eq]
  have h : (x*x)*z ≡ 0 [MOD x*x] := Nat.modEq_zero_iff_dvd.mpr ⟨z,rfl⟩
  simpa using h.add_left (1+x*(m^l+s^l))

/-- A tie between positions r+1 and r+2 requires this congruence. -/
theorem necessary_tie_congruence (m l x r : ℕ) (hx : x≠0)
    (tie : row m l x (r+1)*row (r+2) l x (r+2) =
           row m l x (r+2)*row (r+1) l x (r+1)) :
    (r+2)^l ≡ (r+1)^l [MOD x] := by
  have left := product_congruence m (r+2) l x r (r+1)
  have right := product_congruence m (r+1) l x (r+1) r
  have h := left.symm.trans (tie ▸ right)
  exact Nat.ModEq.add_left_cancel' (m^l)
    (Nat.ModEq.mul_left_cancel' hx (Nat.ModEq.add_left_cancel' 1 h))

private theorem parity_power (v l : ℕ) : v^(l+1) ≡ v [MOD 2] := by
  have h := Nat.mod_modEq v 2
  apply (h.symm.pow (l+1)).trans
  apply Nat.ModEq.trans _ h
  rcases Nat.mod_two_eq_zero_or_one v with e|e <;> rw [e] <;> simp <;> rfl

theorem even_weight_no_tie (m l a r : ℕ) (ha : a≠0) (even : 2∣a) :
    row m (l+1) (a^(l+1)) (r+1)*row (r+2) (l+1) (a^(l+1)) (r+2) ≠
    row m (l+1) (a^(l+1)) (r+2)*row (r+1) (l+1) (a^(l+1)) (r+1) := by
  intro h
  have c := necessary_tie_congruence _ _ _ _ (pow_ne_zero _ ha) h
  have dv : 2 ∣ a^(l+1) := by rw [pow_succ]; exact dvd_mul_of_dvd_right even _
  have bad := ((parity_power (r+2) l).symm.trans (c.of_dvd dv)).trans (parity_power (r+1) l)
  unfold Nat.ModEq at bad
  omega

end GlasbyPeak
#print axioms GlasbyPeak.even_weight_no_tie

