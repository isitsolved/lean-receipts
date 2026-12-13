import M0Primitive104
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# M0: extraction of a true simple real sample from field-valued germs
Private draft. No assumption that a general germ ring is a domain.
-/

open Filter Polynomial

noncomputable section
namespace Erdos104M0.RealLift

abbrev Params (ι : Type) := MvPolynomial ι ℚ
abbrev Box (ι : Type) := (ι → ℝ) × ℝ

variable {ι : Type} {J : Type*} {L : Filter J} {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Algebra (Params ι) K] [IsFractionRing (Params ι) K]

def value (t : ι → ℝ) : Params ι →+* ℝ :=
  (MvPolynomial.aeval t : Params ι →ₐ[ℚ] ℝ).toRingHom

def run (p : (Params ι)[X]) (z : Box ι) : ℝ := p.eval₂ (value z.1) z.2

def readAt {b : PowerBasis K E} {a : E} (c : Coordinate (Params ι) b a) (z : Box ι) :
    ℝ := run c.num z / value z.1 c.den

theorem representative (x : Germ L ℝ) : ∃ f : J → ℝ, (f : Germ L ℝ) = x :=
  Germ.inductionOn x (fun f => ⟨f, rfl⟩)

/-- Invertibility in the germ ring implies eventual non-vanishing even without
an ultrafilter. Mere inequality from zero would not be enough. -/
theorem eventual_nz (φ : E →+* Germ L ℝ) {a : E} (ha : a ≠ 0)
    (f : J → ℝ) (hf : (f : Germ L ℝ) = φ a) : ∀ᶠ j in L, f j ≠ 0 := by
  obtain ⟨g, hg⟩ := representative (φ a⁻¹)
  have h : ((f * g : J → ℝ) : Germ L ℝ) = ((1 : J → ℝ) : Germ L ℝ) := by
    rw [Germ.coe_mul, hf, hg, ← map_mul, mul_inv_cancel₀ ha, map_one, Germ.coe_one]
  filter_upwards [Germ.coe_eq.mp h] with j hj
  change f j * g j = 1 at hj
  intro h0
  rw [h0, zero_mul] at hj
  exact zero_ne_one hj

theorem coe_run (z : J → Box ι) (p : (Params ι)[X]) :
    ((fun j => run p (z j)) : Germ L ℝ) =
      p.eval₂ ((Germ.coeRingHom L).comp
        (RingHom.pi (f := fun _ : J => ℝ) fun j => value (z j).1))
        ((fun j => (z j).2) : Germ L ℝ) := by
  let g : Params ι →+* (J → ℝ) := RingHom.pi fun j => value (z j).1
  let v : J → ℝ := fun j => (z j).2
  have h : (fun j => run p (z j)) = p.eval₂ g v := by
    funext j
    exact (Polynomial.hom_eval₂ (p := p) (f := g)
      (g := Pi.evalRingHom (fun _ : J => ℝ) j) v).symm
  rw [h]
  exact Polynomial.hom_eval₂ (p := p) (f := g) (g := Germ.coeRingHom L) v

omit [IsFractionRing (Params ι) K] in
/-- A single family of representatives works for every polynomial, with
equalities interpreted as germs, not as simultaneous pointwise assertions. -/
theorem representatives (b : PowerBasis K E) (φ : E →+* Germ L ℝ) :
    ∃ z : J → Box ι,
      (∀ p : Params ι, ((fun j => value (z j).1 p) : Germ L ℝ) =
        φ (ground (Params ι) K E p)) ∧
      ∀ p : (Params ι)[X], ((fun j => run p (z j)) : Germ L ℝ) =
        φ (p.eval₂ (ground (Params ι) K E) b.gen) := by
  let r := ground (Params ι) K E
  choose t ht using fun i : ι => representative (φ (r (MvPolynomial.X i)))
  obtain ⟨v, hv⟩ := representative (φ b.gen)
  let z : J → Box ι := fun j => (fun i => t i j, v j)
  let g : Params ι →+* (J → ℝ) := RingHom.pi fun j => value (z j).1
  have eg : (Germ.coeRingHom L).comp g = φ.comp r := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    have he : g (MvPolynomial.X i) = t i := by
      funext j
      exact MvPolynomial.aeval_X (z j).1 i
    rw [RingHom.comp_apply, he]
    exact ht i
  refine ⟨z, fun p => RingHom.congr_fun eg p, ?_⟩
  intro p
  rw [coe_run]
  change p.eval₂ ((Germ.coeRingHom L).comp g) (v : Germ L ℝ) =
    φ (p.eval₂ r b.gen)
  rw [eg, hv, Polynomial.hom_eval₂]

/-- The same old sample realizes all given coordinates, without evaluating
E at that index: only finitely many representatives and unit tests are used. -/
theorem samples [Algebra.IsSeparable K E] (b : PowerBasis K E) (φ : E →+* Germ L ℝ)
    {A : Type*} [Finite A] {a : A → E}
    (c : ∀ i, Coordinate (Params ι) b (a i)) (f : J → A → ℝ)
    (hf : ∀ i, ((fun j => f j i) : Germ L ℝ) = φ (a i)) :
    ∀ᶠ j in L, ∃ z : Box ι,
      run (primitive (Params ι) b).num z = 0 ∧
      run (primitive (Params ι) b).num.derivative z ≠ 0 ∧
      ∀ i, value z.1 (c i).den ≠ 0 ∧ readAt (c i) z = f j i := by
  obtain ⟨z, hz, hu⟩ := representatives (ι := ι) b φ
  let P := (primitive (Params ι) b).num
  obtain ⟨hzero, hs⟩ := simple (Params ι) b
  have hz' : ∀ᶠ j in L, run P (z j) = 0 := by
    have h : ((fun j => run P (z j)) : Germ L ℝ) = ((0 : J → ℝ) : Germ L ℝ) := by
      rw [hu, hzero, map_zero, Germ.coe_zero]
    exact Germ.coe_eq.mp h
  have hd := eventual_nz φ hs _ (hu P.derivative)
  have he : ∀ᶠ j in L, ∀ i, value (z j).1 (c i).den ≠ 0 ∧ readAt (c i) (z j) = f j i := by
    refine Filter.eventually_all.mpr fun i => ?_
    let d : J → ℝ := fun j => value (z j).1 (c i).den
    let n : J → ℝ := fun j => run (c i).num (z j)
    have hnum : (n : Germ L ℝ) = ((d * (fun j => f j i) : J → ℝ) : Germ L ℝ) := by
      rw [Germ.coe_mul, hf]
      refine (hu (c i).num).trans ?_
      rw [(c i).spec, map_mul]
      exact congrArg (fun q => q * φ (a i)) (hz (c i).den).symm
    filter_upwards [eventual_nz φ (c i).denom_ne d (hz (c i).den), Germ.coe_eq.mp hnum]
      with j hden hn
    change n j = d j * f j i at hn
    exact ⟨hden, (div_eq_iff hden).2 (hn.trans (mul_comm _ _))⟩
  filter_upwards [hz', hd, he] with j h1 h2 h3 using ⟨z j, h1, h2, h3⟩

end Erdos104M0.RealLift
