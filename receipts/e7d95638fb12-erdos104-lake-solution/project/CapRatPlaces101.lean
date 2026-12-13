import CapPrincipal101
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace CapScaleVal101
open CapVal101 WithZero Polynomial
open scoped nonZeroDivisors
noncomputable section
open Classical
variable {k : Type} [Field k]
/-- Every finite chart is a translate of inversion. Thus all projective
line valuations use one Mathlib valuation, the one at infinity. -/
def translate (a : k) : RatFunc k →+* RatFunc k :=
  RatFunc.liftRingHom
    (aeval ((RatFunc.X : RatFunc k)⁻¹ + RatFunc.C a)).toRingHom (by
      intro p h
      rw [Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero]
      intro hz
      have alg : IsAlgebraic k ((RatFunc.X : RatFunc k)⁻¹ + RatFunc.C a) :=
        ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp h, hz⟩
      have h' := (alg.sub (isAlgebraic_algebraMap (A:=RatFunc k) a)).inv
      rw [RatFunc.algebraMap_eq_C, add_sub_cancel_right, inv_inv] at h'
      exact RatFunc.transcendental_X h')

theorem translate_C (a b : k) : translate a (RatFunc.C b) = RatFunc.C b := by
  unfold translate
  rw [RatFunc.liftRingHom_C]
  exact (aeval_C _ b).trans (congrArg (fun f : k →+* RatFunc k => f b)
    RatFunc.algebraMap_eq_C)

theorem translate_X (a : k) :
    translate a RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ + RatFunc.C a := by
  unfold translate
  rw [RatFunc.liftRingHom_X]
  exact aeval_X _

def rational (k : Type) [Field k] : Option k → Valuation (RatFunc k) ℤᵐ⁰
  | none => RatFunc.inftyValuation k
  | some a => (RatFunc.inftyValuation k).comap (translate a)

theorem rational_const {a : k} (ha : a ≠ 0) (p : Option k) :
    rational k p (RatFunc.C a) = 1 := by
  cases p with
  | none => exact RatFunc.inftyValuation.C k ha
  | some b =>
    change RatFunc.inftyValuation k (translate b (RatFunc.C a)) = 1
    rw [translate_C,RatFunc.inftyValuation.C k ha]
theorem rational_linear_inf (b : k) :
    rational k none (RatFunc.X-RatFunc.C b) = exp 1 := by
  change RatFunc.inftyValuation k _ = _
  have hb : RatFunc.inftyValuation k (RatFunc.C b) ≤ 1 := by
    by_cases hz : b=0
    · rw [hz,map_zero,map_zero];exact zero_le
    · exact (RatFunc.inftyValuation.C k hz).le
  have ht : 1 < RatFunc.inftyValuation k RatFunc.X :=
    by
      rw [RatFunc.inftyValuation.X,←exp_zero,exp_lt_exp]
      omega
  rw [Valuation.map_sub_eq_of_lt_left _ (hb.trans_lt ht), RatFunc.inftyValuation.X]

theorem rational_linear_same (b : k) :
    rational k (some b) (RatFunc.X-RatFunc.C b) = exp (-1) := by
  change RatFunc.inftyValuation k (translate b _) = _
  rw [map_sub,translate_X,translate_C,add_sub_cancel_right,←one_div,
    RatFunc.inftyValuation.X_inv]

theorem rational_linear_other {a b : k} (hab : a ≠ b) :
    rational k (some a) (RatFunc.X-RatFunc.C b) = 1 := by
  change RatFunc.inftyValuation k (translate a _) = _
  rw [map_sub,translate_X,translate_C,add_sub_assoc,←map_sub]
  have h : RatFunc.inftyValuation k ((RatFunc.X : RatFunc k)⁻¹) <
      RatFunc.inftyValuation k (RatFunc.C (a-b)) := by
    rw [← one_div,RatFunc.inftyValuation.X_inv,RatFunc.inftyValuation.C k (sub_ne_zero.mpr hab),
      ← exp_zero,exp_lt_exp]
    omega
  rw [Valuation.map_add_eq_of_lt_right _ h,RatFunc.inftyValuation.C k (sub_ne_zero.mpr hab)]

theorem good_linear (b : k) : Good (rational k) (RatFunc.X-RatFunc.C b) := by
  refine ⟨{none,some b},?_,?_⟩
  · rintro (_|a) h
    · simp at h
    · exact rational_linear_other (by simpa using h)
  · simp [rational_linear_inf,rational_linear_same]
/-- Common factorization argument for the product formula and the
constant-residue calculation. No hypotheses are imposed on zero factors. -/
theorem poly_induct [IsAlgClosed k] {F : Type} [Field F]
    (φ : k[X] →+* F) (P : F → Prop)
    (hc : ∀ c : k, c ≠ 0 → P (φ (C c)))
    (hl : ∀ b : k, φ (X-C b) ≠ 0 → P (φ (X-C b)))
    (hm : ∀ {x y}, P x → P y → x ≠ 0 → y ≠ 0 → P (x*y))
    (p : k[X]) (hp : φ p ≠ 0) : P (φ p) := by
  have aux (s : Multiset k) : φ (s.map (fun b => X-C b)).prod ≠ 0 →
      P (φ (s.map (fun b => X-C b)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simpa using hc 1 one_ne_zero
    | cons b s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul]
      intro hn
      have n := mul_ne_zero_iff.mp hn
      exact hm (hl b n.1) (ih n.2) n.1 n.2
  have ff := (IsAlgClosed.splits p).eq_prod_roots
  rw [ff,map_mul] at hp ⊢
  have n := mul_ne_zero_iff.mp hp
  exact hm (hc p.leadingCoeff (fun h => n.1 (by rw [h,map_zero,map_zero])))
    (aux _ n.2) n.1 n.2

theorem rational_poly [IsAlgClosed k] (p : k[X])
    (h : algebraMap k[X] (RatFunc k) p ≠ 0) :
    Good (rational k) (algebraMap k[X] (RatFunc k) p) := by
  refine poly_induct (algebraMap k[X] (RatFunc k)) (Good (rational k)) ?_ ?_
    (fun gx gy hx hy => gx.mul gy hx hy) p h
  · intro c hc
    rw [RatFunc.algebraMap_C]
    exact good_const (rational_const hc)
  · intro b _
    rw [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    exact good_linear b

theorem rational_principal (k : Type) [Field k] [IsAlgClosed k] : Principal (rational k) := by
  intro x
  induction x using RatFunc.induction_on with
  | f p q _ =>
    intro h
    obtain ⟨hx,hy⟩ := div_ne_zero_iff.mp h
    exact (rational_poly p hx).div (rational_poly q hy) hx hy
theorem rational_nontrivial (p : Option k) :
    ∃ x : RatFunc k, x ≠ 0 ∧ (place (rational k p)).ord x ≠ 0 := by
  cases p with
  | none =>
    refine ⟨RatFunc.X,RatFunc.X_ne_zero,?_⟩
    rw [ord_place,rational,RatFunc.inftyValuation.X,log_exp]
    omega
  | some a =>
    refine ⟨RatFunc.X-RatFunc.C a,?_,?_⟩
    · apply (rational k (some a)).ne_zero_iff.mp
      rw [rational_linear_same]
      exact exp_ne_zero
    · rw [ord_place,rational_linear_same,log_exp]
      omega
end
end CapScaleVal101
#print axioms CapScaleVal101.rational_const
#print axioms CapScaleVal101.good_linear
#print axioms CapScaleVal101.poly_induct
#print axioms CapScaleVal101.rational_principal
#print axioms CapScaleVal101.rational_nontrivial
