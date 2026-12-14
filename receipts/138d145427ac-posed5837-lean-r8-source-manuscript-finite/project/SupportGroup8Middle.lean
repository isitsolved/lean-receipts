import SupportGroup8Symmetry
import FourierInverse8Fraction

/-! §7. A rational function that is unchanged by rotation has the
same regular value throughout a fiber. Use this on the two alternative
presentations furnished by the unit calculations. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.LocalBlock8
namespace Trinomial.FiniteApplication
variable {p H E L N k u b : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] [CharP K p]
  [CharZero F] {ρ : F → K} {ω : F} {w : K}

theorem RowPair.middle_residues (v : AddValuation F (WithTop ℚ))
    (hr : (p,s,N,k) ∈ remaining) (f : RowPair p s N k A B L E H u b)
    (g : TransformedFactors A s L E (p^H) A₁ B₁) (φ : ZMod (p^H) →+* K)
    (hv : v p = 1) (hρ : RootReduction v L s ρ) (hq : QuotientReduction L s ρ)
    (hinj : Set.InjOn ρ {t | t^L = -(s:F)})
    (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hw' : IsPrimitiveRoot w (coeffPeriod L (signedU L s A₁ B₁)))
    (hrot : ∀ t, t^L = -(s:F) → ρ (ω*t) = w*ρ t)
    (hp : (reciprocalY K A₁ B₁).comp (C w*X) = C w * reciprocalY K A₁ B₁) :
    ∃ R T, MiddleResidues v (signedU L s A₁ B₁) L (coeffPeriod L (signedU L s A₁ B₁))
      H (-(s:F)) ((p:F)^H) ρ R T := by
  classical
  let P := reciprocalY K A₁ B₁
  let D := reduceY K A₁ * reduceY K B₁
  let U := signedU L s A₁ B₁
  let r := coeffPeriod L U
  let M := fun t : F => t^L = -(s:F) ∧
    v (U.eval₂ (Int.castRingHom F) t) = ↑(H:ℚ)
  let q := fun t : F => ρ (U.eval₂ (Int.castRingHom F) t / ((p:F)^H*t))
  have hL : 0 < L := f.count.symm ▸ Nat.add_pos_left f.first b
  have hpos : 0 < r := Nat.gcd_pos_of_pos_left _ hL
  let _ : NeZero (coeffPeriod L (signedU L s A₁ B₁)) := ⟨hpos.ne'⟩
  have hω : ω^L = 1 := (hw.pow_eq_one_iff_dvd L).mpr (period_dvd_length L _)
  have hwL : w^L = 1 := (hw'.pow_eq_one_iff_dvd L).mpr (period_dvd_length L _)
  have hD : D = X * (1+C (s:K)*X^L)^E := g.reduced_product f.positive
  have hD0 : D ≠ 0 := by
    rw [hD]
    refine mul_ne_zero X_ne_zero (pow_ne_zero _ ?_)
    intro h
    have h' := congrArg (eval (0:K)) h
    simp [zero_pow hL.ne'] at h'
  have hd : D.comp (C w*X) = C w*D := by
    rw [hD,mul_comp,X_comp,pow_comp,add_comp,one_comp,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← map_pow,hwL,map_one,one_mul,mul_assoc]
  have value (t : F) : ∃ c : K, M t → c ≠ 0 ∧ FractionAt P D (ρ t) c ∧
      (q t*ρ t = (A₁.coeff 0:K)*c ∨ q t = ((-1:K)^E*(A₁.coeff 0:K)*c)*ρ t) := by
    by_cases h : M t
    · obtain ⟨c,hc⟩ := f.middle_fraction v hr g φ hv hρ hq h.1 h.2
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun ht => (h ht).elim⟩
  choose c hc using value
  have same (x y : F) (hx : M x) (hy : M y) (he : x^r = y^r) : c x = c y := by
    obtain ⟨n,hn⟩ := equal_fiber_scale hw (signed_point_ne_zero hr.2.1 hL hx.1) he
    have hstep (i : ℕ) : FractionAt P D (ρ (ω^i*x)) (c y) → FractionAt P D (ρ x) (c y) := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro h
        have ht : (ω^i*x)^L = -(s:F) := by
          rw [mul_pow,pow_right_comm,hω,one_pow,one_mul,hx.1]
        rw [pow_succ',mul_assoc,hrot _ ht] at h
        exact ih (FractionAt.rotate (hw'.ne_zero hpos.ne') hp hd h)
    exact FractionAt.unique hD0 (hc x hx).2.1 (hstep n (by rw [← hn]; exact (hc y hy).2.1))
  obtain ⟨V,hV⟩ := descend_power r M c same
  refine ⟨fun x => (A₁.coeff 0:K)*V x,fun x => (-1:K)^E*(A₁.coeff 0:K)*V x,hinj,?_⟩
  intro t ht hm
  have h : M t := ⟨ht,hm⟩
  have hn := (hc t h).1
  have hval := hV t h
  dsimp only [r,U] at hval
  dsimp only
  rw [← hval]
  exact ⟨mul_ne_zero (g.constant_ne K) hn,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (g.constant_ne K)) hn,
    (hc t h).2.2⟩

#print axioms RowPair.middle_residues
end Trinomial.FiniteApplication
