import SupportGroup8Application
import WildBlock
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! §7. The support gcd forces rotation covariance. The two possible
residue formulas on a middle-valuation fiber leave room for at most
two points, so a rotation of order at least three preserves the labels. -/
noncomputable section
namespace Trinomial.LabelSupport
open Polynomial Finset
variable {F k : Type*} [Field F] [Field k] {U : ℤ[X]} {L r : ℕ} {ω : F}

/-- One support index congruent to 1 suffices to locate the entire support. -/
theorem support_rotation (hr : r = coeffPeriod L U)
    (ha : ∃ i : U.support, (r:ℤ) ∣ ((i.val:ℤ) - 1))
    (hr0 : 0 < r) (hw : IsPrimitiveRoot ω r) (t : F) :
    U.eval₂ (Int.castRingHom F) (ω*t) = ω * U.eval₂ (Int.castRingHom F) t := by
  obtain ⟨a,ha⟩ := ha
  have he (i : ℕ) (hi : i ∈ U.support) : ω ^ i = ω := by
    have h : (r:ℤ) ∣ (i:ℤ) - (a.val:ℤ) := by
      rw [hr]
      exact period_dvd_sub L (fun j : U.support => j.val) ⟨i,hi⟩ a
    have hd : (r:ℤ) ∣ (i:ℤ) - 1 := by simpa using dvd_add h ha
    have hv := (hw.zpow_eq_one_iff_dvd _).mpr hd
    rw [zpow_sub₀ (hw.ne_zero hr0.ne'),zpow_natCast,zpow_one,
      div_eq_one_iff_eq (hw.ne_zero hr0.ne')] at hv
    exact hv
  simp only [eval₂_eq_sum,Polynomial.sum_def,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow,he i hi]
  ring

lemma residue_collision {a b c u v w : k} (hv : v ≠ 0) (hw : w ≠ 0)
    (ha : u*a = v ∨ u = w*a) (hb : u*b = v ∨ u = w*b)
    (hc : u*c = v ∨ u = w*c) : a=b ∨ a=c ∨ b=c := by
  have first {x y : k} (hx : u*x = v) (hy : u*y = v) : x = y :=
    mul_left_cancel₀ (left_ne_zero_of_mul (hx.symm ▸ hv)) (hx.trans hy.symm)
  have second {x y : k} (hx : u = w*x) (hy : u = w*y) : x = y :=
    mul_left_cancel₀ hw (hx.symm.trans hy)
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    first | exact Or.inl (first ha hb) | exact Or.inl (second ha hb)
          | exact Or.inr (Or.inl (first ha hc)) | exact Or.inr (Or.inl (second ha hc))
          | exact Or.inr (Or.inr (first hb hc)) | exact Or.inr (Or.inr (second hb hc))

variable (v : AddValuation F (WithTop ℚ)) {H : ℕ} {s : F}

/-- Both branches have nonzero constants on a fiber. In the paper these
are εK₀^E and (-1)^E εK₀^E; ρ denotes reduction of the displayed units. -/
def MiddleResidues (U : ℤ[X]) (L r H : ℕ) (s Q : F) (ρ : F → k)
    (K J : F → k) : Prop :=
  Set.InjOn ρ {t | t^L = s} ∧
  ∀ t, t^L = s → v (U.eval₂ (Int.castRingHom F) t) = ↑(H:ℚ) →
    K (t^r) ≠ 0 ∧ J (t^r) ≠ 0 ∧
      (ρ (U.eval₂ (Int.castRingHom F) t / (Q*t)) * ρ t = K (t^r) ∨
       ρ (U.eval₂ (Int.castRingHom F) t / (Q*t)) = J (t^r) * ρ t)

lemma root_unit_value (hr : 0 < r) (hw : IsPrimitiveRoot ω r) : v ω = 0 := by
  have hv : v (ω^r) = ↑(0:ℚ) := by rw [hw.pow_eq_one,v.map_one,WithTop.coe_zero]
  simpa using Trinomial.WildBlock.divide_value v hr hv

theorem no_middle {Q : F} {ρ : F → k} {K J : F → k}
    (hr : r = coeffPeriod L U) (hr3 : 3 ≤ r) (hw : IsPrimitiveRoot ω r)
    (ha : ∃ i : U.support, (r:ℤ) ∣ ((i.val:ℤ) - 1))
    (hres : MiddleResidues v U L r H s Q ρ K J) (hs : s ≠ 0) (hl : 0 < L)
    {t : F} (ht : t^L = s) : v (U.eval₂ (Int.castRingHom F) t) ≠ ↑(H:ℚ) := by
  intro hm
  let f := U.eval₂ (Int.castRingHom F)
  have hr0 : 0 < r := by omega
  have hω := hw.ne_zero hr0.ne'
  have hwL : ω^L = 1 := (hw.pow_eq_one_iff_dvd L).mpr (by
    rw [hr]; exact period_dvd_length L _)
  have orbit (n : ℕ) : (ω^n*t)^L = s := by
    rw [mul_pow,pow_right_comm,hwL,one_pow,one_mul,ht]
  have he (n : ℕ) : f (ω^n*t) = ω^n * f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep (a : F) : f (ω*a) = ω * f a := support_rotation hr ha hr0 hw a
      rw [pow_succ',mul_assoc,hstep,ih,mul_assoc]
  have hv (n : ℕ) : v (f (ω^n*t)) = ↑(H:ℚ) := by
    rw [he,v.map_mul,v.map_pow,root_unit_value v hr0 hw,smul_zero,zero_add]
    exact hm
  have side (n : ℕ) :
      ρ (f t / (Q*t)) * ρ (ω^n*t) = K (t^r) ∨
      ρ (f t / (Q*t)) = J (t^r) * ρ (ω^n*t) := by
    have hn := (hres.2 _ (orbit n) (hv n)).2.2
    have hp : (ω^n*t)^r = t^r := by rw [mul_pow,pow_right_comm,hw.pow_eq_one,one_pow,one_mul]
    have hq : f (ω^n*t) / (Q * (ω^n*t)) = f t / (Q*t) := by
      rw [he,mul_left_comm Q, mul_div_mul_left _ _ (pow_ne_zero n hω)]
    rw [hp,hq] at hn
    exact hn
  have hu := hres.2 _ ht hm
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne'] at ht
    exact hs ht.symm
  have inj (i j : ℕ) (hi : i < r) (hj : j < r)
      (h : ρ (ω^i*t) = ρ (ω^j*t)) : i = j :=
    hw.pow_inj hi hj (mul_right_cancel₀ ht0 (hres.1 (orbit i) (orbit j) h))
  rcases residue_collision hu.1 hu.2.1 (side 0) (side 1) (side 2) with h|h|h
  · have := inj 0 1 (by omega) (by omega) h
    omega
  · have := inj 0 2 (by omega) (by omega) h
    omega
  · have := inj 1 2 (by omega) (by omega) h
    omega


/-- The label convention here is ζ = η⁻¹, so (12) gives the plus
indicator at t and the minus indicator at its inverse. -/
def LabelValues [DecidableEq F] (U : ℤ[X]) (L H : ℕ) (s : F) (I : Finset F) : Prop :=
  ∀ t, t^L = s → v (U.eval₂ (Int.castRingHom F) t) =
    ↑((H:ℚ) * (1 + (if t ∈ I then 1 else 0) - (if t⁻¹ ∈ I then 1 else 0)))

theorem full_fibers [DecidableEq F] {I : Finset F} {Q : F} {ρ : F → k} {K J : F → k}
    (hr : r = coeffPeriod L U) (hw : IsPrimitiveRoot ω r)
    (ha : ∃ i : U.support, (r:ℤ) ∣ ((i.val:ℤ) - 1))
    (hres : MiddleResidues v U L r H s Q ρ K J) (hs : s ≠ 0) (hl : 0 < L) (hh : 0 < H)
    (hval : LabelValues v U L H s I) (hz : ∀ ζ ∈ I, ζ^L = s)
    (hr3 : 3 ≤ r) : ∀ ζ ∈ I, ω*ζ ∈ I := by
  intro ζ hζ
  have ht := hz ζ hζ
  have hr0 : 0 < r := by omega
  have hwL : ω^L = 1 := (hw.pow_eq_one_iff_dvd L).mpr (by
    rw [hr]; exact period_dvd_length L _)
  have ht' : (ω*ζ)^L = s := by rw [mul_pow,hwL,one_mul,ht]
  have hn : ζ⁻¹ ∉ I := by
    intro h
    apply no_middle v hr hr3 hw ha hres hs hl ht
    rw [hval ζ ht]
    simp [hζ,h]
  have he := hval (ω*ζ) ht'
  rw [support_rotation hr ha hr0 hw,v.map_mul,root_unit_value v hr0 hw,
    zero_add,hval ζ ht,WithTop.coe_eq_coe] at he
  by_contra h
  have hpos : 0 < (H:ℚ) := by exact_mod_cast hh
  simp only [if_pos hζ,if_neg hn,if_neg h] at he
  split at he <;> linarith

#print axioms full_fibers
#print axioms support_rotation
#print axioms no_middle
end Trinomial.LabelSupport
