import RieszOrder8Bound
import SupportGroup8Order

/-! §7. Passing from the anchored determinant to the order of the
subgroup of differences. In the cyclic case the annihilator controls
the order directly, so no Smith form for a torsion group is needed. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset Real
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G] [IsAddCyclic G]
  {g : I → G} {x : I → ℂ} {w Q : ℕ} {m : I → ℕ}

lemma order_log_bound {D r : ℕ} {W : ℝ}
    (hp : 0 < D) (hw : 1 ≤ W) (hs : (r:ℝ) ≤ W)
    (hr : (r:ℝ) ≤ 6 * exp 1 * √W * log (2*W)) (hd : D ≤ (4*r)^r) :
    log (D:ℝ) ≤ 12 * exp 1 * √W * log (2*W)^2 := by
  have h0 : 0 < W := by linarith
  have h1 : (D:ℝ) ≤ (4*(r:ℝ))^r := by exact_mod_cast hd
  have h2 : (D:ℝ) ≤ ((2*W)^2)^r := by
    apply h1.trans
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hl := log_le_log (by positivity) h2
  rw [log_pow,log_pow] at hl
  apply hl.trans
  have h3 : 0 ≤ log (2*W) := log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (↑(2:ℕ):ℝ)*log (2*W))).trans_eq
    (by push_cast; ring)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma unit_of_mass (hx : ∀ i, ‖x i‖^2 = (m i:ℝ)) (hm : ∀ i, 0 < m i) :
    ∀ i, 1 ≤ ‖x i‖ := by
  intro i
  have h1 : (1:ℝ) ≤ m i := by exact_mod_cast (show 1 ≤ m i from hm i)
  nlinarith [hx i,norm_nonneg (x i)]

/-- The logarithmic support estimate for cyclic groups, arbitrary
positive integral squared masses, and coprime weight. -/
theorem support_log_order (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (hm : ∀ i, 0 < m i) (hc : Nat.Coprime w (Fintype.card G)) :
    log (Nat.card (differences g):ℝ) ≤
      12 * exp 1 * √(w:ℝ) * log (2*(w:ℝ))^2 := by
  have hf' : flat g (autocorr x) ((w:ℝ):ℂ) := by simpa using hf
  have hu := unit_of_mass hx hm
  obtain ⟨S,v,_,hr,hv,_⟩ := bounded_presentation hg hf' hu
  have hi : (S.card:ℝ) ≤ (Fintype.card I:ℝ) := by exact_mod_cast card_le_univ S
  obtain ⟨h1,h2⟩ := support_bounds hg hf' hu
  exact order_log_bound Nat.card_pos (weight_one hg hf' hu) (hi.trans (h1.trans h2)) hr
    (support_group_bound hg hf hx hm hc hv)

/-- The paper's case is w=Q². -/
theorem support_log_square (hg : Function.Injective g)
    (hf : flat g (autocorr x) ((Q^2:ℕ):ℂ)) (hx : ∀ i, ‖x i‖^2 = (m i:ℝ))
    (hm : ∀ i, 0 < m i) (hc : Nat.Coprime (Q^2) (Fintype.card G)) :
    log (Nat.card (differences g):ℝ) ≤
      48 * exp 1 * (Q:ℝ) * log (2*(Q:ℝ))^2 := by
  have h := support_log_order hg hf hx hm hc
  have hf' : flat g (autocorr x) (((Q:ℝ)^2 : ℝ):ℂ) := by simpa using hf
  have hw := weight_one hg hf' (unit_of_mass hx hm)
  have hp : 0 < (Q:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) Q]
  rw [Nat.cast_pow,Real.sqrt_sq hp.le] at h
  have hlog : log (2*(Q:ℝ)^2) ≤ 2 * log (2*(Q:ℝ)) := by
    have h' := log_le_log (by positivity : 0 < 2*(Q:ℝ)^2)
      (show 2*(Q:ℝ)^2 ≤ (2*(Q:ℝ))^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using h'
  apply h.trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (log_nonneg (by linarith : 1 ≤ 2*(Q:ℝ)^2)) hlog 2)
    (by positivity : 0 ≤ 12 * exp 1 * (Q:ℝ))).trans_eq (by ring)

#print axioms support_log_order
#print axioms support_log_square
end Trinomial.LabelSupport

