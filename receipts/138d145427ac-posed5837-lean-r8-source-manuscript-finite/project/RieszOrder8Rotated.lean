import RieszOrder8Rotation

/-! §7. Full rotation of the zero set of the first reduced row implies
the quantitative Q bound. Only the action on the reduced labels enters,
and no p-adic trace expansion or convergence condition is assumed. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p E H L u v r N k : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {F K : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field K]
  {ω : F} {w : K} {ρ : F → K}

theorem RowPair.rotated_row (h : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (φ : ZMod (p^H) →+* K)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K)) (hr : 0 < r) (hw : IsPrimitiveRoot w r)
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hω : ∀ ζ ∈ rowLabels L E u s A φ ρ, ω*ζ ∈ rowLabels L E u s A φ ρ) :
    ∀ i, ((row (p^H) E u 0 A).map φ).coeff i ≠ 0 → r ∣ i := by
  have hL : 0 < L := by rw [f.count]; exact Nat.add_pos_left f.first _
  have hpq : (row (p^H) E u 0 A).map φ * (row (p^H) E v 0 B).map φ =
      -X^L - C (s:K) := by
    have ht := (product_pair (zero_lt_one.trans (f.Q_gt h)) f.above
      (Nat.add_pos_left f.first _) f.regA f.regB f.product_eq).1
    rw [← Polynomial.map_mul,ht,Polynomial.map_sub,Polynomial.map_neg,Polynomial.map_pow,
      map_X,map_C,map_intCast,f.count]
  apply rotation_support h.2.1 hL hinj hρ hpq hr hw
  intro t ht hz
  rw [eval_map] at hz
  have he := hω t ((mem_rowLabels φ ρ hL).mpr ⟨ht,hz⟩)
  rw [← hrot t ht,eval_map]
  exact ((mem_rowLabels φ ρ hL).mp he).2

lemma first_row_descend [CharP K p] (hp : p.Prime) (hh : 0 < H)
    (φ : ZMod (p^H) →+* K) (P : (ZMod (p^H))[X])
    (hrow : ∀ i, (P.map φ).coeff i ≠ 0 → r ∣ i) :
    ∀ i, (P.map (ZMod.castHom (dvd_pow_self p hh.ne') (ZMod p))).coeff i ≠ 0 → r ∣ i := by
  let ψ := ZMod.castHom (dvd_pow_self p hh.ne') (ZMod p)
  let ι := ZMod.castHom (dvd_refl p) K
  have he : ι.comp ψ = φ := by
    apply RingHom.ext
    intro a
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast,map_intCast]
  intro i hi
  rw [coeff_map] at hi
  apply hrow i
  rw [coeff_map,← he,RingHom.comp_apply]
  let _ : Fact p.Prime := ⟨hp⟩
  exact fun hz => hi (ι.injective (hz.trans (map_zero ι).symm))

theorem RowPair.rowLabel_Q_lower [CharP K p] (h : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u v) (g : TransformedFactors A s L E (p^H) A₁ B₁)
    (hm : 100000000 ≤ Mlog N) (hl : ¬ p ∣ L) (φ : ZMod (p^H) →+* K)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hρ : ∀ t, t^L = -(s:F) → (ρ t)^L = -(s:K))
    (hw : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hω : 3 ≤ coeffPeriod L (signedU L s A₁ B₁) →
      ∀ ζ ∈ rowLabels L E u s A φ ρ, ω*ζ ∈ rowLabels L E u s A φ ρ) :
    (1/(1920*exp 1)) * Mlog N / (log (Mlog N))^2 ≤ ((p^H:ℕ):ℝ) := by
  have hp : p.Prime := h.1
  have he : 0 < E := by have := f.above; omega
  have hL : 0 < L := by rw [f.count]; exact Nat.add_pos_left f.first _
  let _ : NeZero L := ⟨hL.ne'⟩
  have hbl := (f.selected_size h hm).1
  let r := coeffPeriod L (signedU L s A₁ B₁)
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hL
  have hrL : r ∣ L := period_dvd_length L _
  have hrb : (r:ℝ) ≤ 2*Mlog N := by
    by_cases hr3 : 3 ≤ r
    · have hrow := f.rotated_row h φ hinj hρ hr hw hrot (hω hr3)
      exact f.row_period_bound h hm _ hl hr hrL (first_row_descend hp f.positive φ _ hrow)
    · have hr2 : (r:ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
      linarith
  have ht := signedU_Q_lower h.2.1 he (pow_pos hp.pos H) g.product g.constant
    ((hp.coprime_iff_not_dvd.mpr hl).pow_left H) (by linarith : 0 < Mlog N)
    (log_scale_ge hm) (by norm_num : (0:ℝ) < 1/5) hbl hrb (by linarith)
  have hu1 : (1:ℝ) ≤ exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hconst : min 1 ((1/5)/(384*exp 1)) = 1/(1920*exp 1) := by
    rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    ring
  rw [hconst] at ht
  exact ht

#print axioms RowPair.rotated_row
#print axioms RowPair.rowLabel_Q_lower
end Trinomial.FiniteApplication
