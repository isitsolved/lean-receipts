import A1Witness104
import B2Laws104
import Erdos104Sweep
import ExtensionCore
import JetBill104
import JetFinish104
import M2Bridge104
import Mathlib
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Occ104
import PacketBoard104
import PacketCut104
import PacketPrice104
import Rank104
import RankTable104
import Transit104


/- Start of Chord7BalancedLift -/
section



/-! Bisection in arbitrary positive dimension via the monomial box.
This extends the lift of Planar7BisectLift. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

abbrev Room (k : ℕ) := Fin k → ℝ
abbrev Cut (k : ℕ) := MvPolynomial (Fin k) ℝ

private def expand {I : Type} [Fintype I] (expo : I → Fin k →₀ ℕ) :
    (I → ℝ) →ₗ[ℝ] Cut k :=
  ∑ i, (LinearMap.proj i).smulRight (monomial (expo i) (1 : ℝ))

private theorem expand_apply {I : Type} [Fintype I] (expo : I → Fin k →₀ ℕ)
    (v : I → ℝ) :
    expand expo v = ∑ i, monomial (expo i) (v i) := by
  simp [expand, LinearMap.sum_apply, smul_monomial, smul_eq_mul, mul_one]

private theorem expand_coeff {I : Type} [Fintype I] {expo : I → Fin k →₀ ℕ}
    (distinct : Function.Injective expo) (v : I → ℝ) (i : I) :
    coeff (expo i) (expand expo v) = v i := by
  simp [expand_apply, coeff_sum, coeff_monomial, distinct.eq_iff]

theorem weak (linear : Fan7.LinearBisect) (hk : 1 ≤ k) (x : A → Room k)
    (s : Finset (Finset A)) (count : s.card ≤ n^k) :
    ∃ F : Cut k, F ≠ 0 ∧ F.totalDegree ≤ k*n ∧ ∀ t ∈ s,
      2 * (t.filter fun a => 0 < aeval (x a) F).card ≤ t.card ∧
      2 * (t.filter fun a => aeval (x a) F < 0).card ≤ t.card := by
  have fits : s.card + 1 ≤ Fintype.card (Fin k → Fin (n+1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.succ_le_of_lt (count.trans_lt (Nat.pow_lt_pow_left (by omega) (by omega)))
  let pos : Fin (s.card+1) → Fin k → Fin (n+1) :=
    (Fintype.equivFin (Fin k → Fin (n+1))).symm ∘ Fin.castLE fits
  have inj : Function.Injective pos :=
    (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective fits)
  let e (i : Fin (s.card+1)) : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (pos i j).val)
  have co (i : Fin (s.card+1)) (j : Fin k) : e i j = (pos i j).val := by simp [e]
  have distinct : Function.Injective e := by
    intro i l eq
    apply inj
    funext j
    apply Fin.ext
    rw [← co, ← co, eq]
  let L (a : A) := (aeval (x a)).toLinearMap.comp (expand e)
  obtain ⟨v, hv, split⟩ := linear s L
  refine ⟨expand e v, ?_, ?_, split⟩
  · intro vanishes
    apply hv
    funext i
    have z := expand_coeff distinct v i
    simpa [vanishes] using z.symm
  rw [expand_apply]
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  apply (Finset.sum_le_card_nsmul _ _ n _).trans
  · simp
  intro j _
  rw [co]
  exact Nat.le_of_lt_succ (pos i j).isLt

#print axioms weak
end Chord7.Flexible

end
end
/- End of Chord7BalancedLift -/

/- Start of Extract7Specification -/
section

/- Quantitative inverse target for exact place data on the public rescaled system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} [Fintype β] {P : Finset (Spot F)}

def poleAt (p : Spot F) (x:F) := debt (ordAt p) x
def mass (P:Finset (Spot F)) (x:P→F) := ∑p:P,poleAt p.val (x p)

/-- A row output dominated at each place by at least 1/256 of a finite family
of global coefficients. Only the local test in question fixes the family. -/
def Covered (P:Finset (Spot F)) (x:P→F) (B:ℕ) :=
  ∃ (J:Type) (_:Fintype J) (y:J→F), 0<Fintype.card J ∧
    (∀j,height (y j) ≤ B) ∧ ∀p:P,Fintype.card J ≤
      256*(univ.filter fun j=>poleAt p.val (x p) ≤ poleAt p.val (y j)).card

def edge (s:ι→Finset α) (c:ι→α→Fin 2→F) (g:ι→β→F)
    (x:α→Fin 2→F) (z:β→F) (e:ι) :=
  (∑i∈s e,A1.row x c e i) + ∑a,g e a * z a

def lock (G:(α × Fin 2)→β→F) (x:α→Fin 2→F) (z:β→F) (u:α × Fin 2) :=
  x u.1 u.2 + ∑a,G u a * z a

structure FixedMatrix [DecidableEq α] (V:Finset α) (H:Finset ι) (s:ι→Finset α)
    (c:ι→α→Fin 2→F) (g:ι→β→F) (W:Finset (α × Fin 2)) (G:(α × Fin 2)→β→F)
    (D B:ℕ) : Prop where
  design : A1.Data V H s D
  tri : ∀e∈H,3≤(s e).card
  big : 8*D≤V.card
  pins : ∀u∈W,u.1∈V
  low : ∀ e∈H,∀ i∈s e,∀ j,height (c e i j) ≤ B
  aux : ∀ e∈H,∀ j,height (g e j) ≤ B
  pinAux : ∀u∈W,∀ j,height (G u j) ≤ B
  spread : ∀ i∈V, ∀ U⊆A1.starAt H s i, 3 ≤ U.card →
    ∃ e∈U,∃ r∈U,c e i 0*c r i 1-c e i 1*c r i 0 ≠ 0
  unique : ∀x:α→Fin 2→F,∀z:β→F,
    (∀e∈H,edge s c g x z e=0) → (∀u∈W,lock G x z u=0) →
    (∀i∈V,∀j,x i j=0) ∧ z=0

def LocalInverse :=
  ∀{F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
    {α ι β : Type} [Fintype β] [DecidableEq α]
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D B:ℕ},FixedMatrix V H s c g W G D B →
    (∃u:F,0<height u ∧ height u≤B) →
    ∀ (P:Finset (Spot F)) (x:P→α→Fin 2→F) (z:P→β→F),
    (∀e∈H,Covered P (fun p=>edge s c g (x p) (z p) e) B) →
    (∀u∈W,Covered P (fun p=>lock G (x p) (z p) u) B) →
    (∀i∈V,∀j,mass P (fun p=>x p i j)≤(D+Fintype.card β+2)^100*B) ∧
      ∀j,mass P (fun p=>z p j)≤(D+Fintype.card β+2)^100*B

#print axioms LocalInverse
end Places7
end Panel5.Block7

end
end
/- End of Extract7Specification -/

/- Start of Chord7JetModel -/
section

/-! Displacements around a quadratic system, with free chart coordinates among named sites. -/
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

structure Quad (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  J : V →ₗ[K] W
  B : V →ₗ[K] V →ₗ[K] W

variable (Q : Quad K V W) (p : V →ₗ[K] U → K) (D : Finset U)

def Separates : Prop :=
  ∀ x, Q.J x = 0 → (∀ i ∈ D, p x i = 0) → x = 0

structure Chart : Prop where
  sep : Separates Q p D
  fill : ∀ a : U → K, ∃ x, Q.J x = 0 ∧ ∀ i ∈ D, p x i = a i

def convolution (x y : ℕ → V) (n : ℕ) : W :=
  ∑ i ∈ range (n+1), Q.B (x i) (y (n-i))

def error (x : ℕ → V) (n : ℕ) : W :=
  Q.J (x n) + convolution Q x x n

def linearPart (x y : ℕ → V) (n : ℕ) : W :=
  Q.J (y n) + (convolution Q y x n + convolution Q x y n)

def tangent (x : ℕ → V) (n : ℕ) := (n+1) • x (n+1)

def rational (K : Type) [Field K] [CharZero K] (a : U → ℚ) : U → K :=
  fun i => a i

variable [CharZero K]

structure Lift (a : U → ℚ) (x : ℕ → V) (s : ℕ) : Prop where
  zero : x 0 = 0
  valid : ∀ n < s, error Q x n = 0
  pin : ∀ n < s, ∀ i ∈ D, p (x n) i = if n = 1 then (a i : K) else 0

def Full (k : ℕ) : Prop :=
  ∀ a : U → ℚ, ∃ x, Lift Q p D a x k

structure Stall (a : U → ℚ) (x : ℕ → V) (s : ℕ) : Prop extends Lift Q p D a x s where
  two : 2 ≤ s
  fail : ¬ ∃ y, Lift Q p D a y (s+1)

theorem derivative (x : ℕ → V) (n : ℕ) :
    linearPart Q x (tangent x) n = (n+1) • error Q x (n+1) := by
  let r := fun i => Q.B (x i) (x (n+1-i))
  have eq : (n+1) • convolution Q x x (n+1) =
      (∑ i ∈ range (n+2), i • r i) + (∑ i ∈ range (n+2), (n+1-i) • r i) := by
    rw [← sum_add_distrib, convolution, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_smul, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold linearPart error
  rw [smul_add, eq, sum_range_succ' (fun i => i • r i),
    sum_range_succ (fun i => (n+1-i) • r i)]
  simp only [tangent, map_nsmul, zero_smul, add_zero, Nat.sub_self]
  congr 1
  unfold convolution
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have e : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [r, tangent, map_nsmul, LinearMap.smul_apply,
    Nat.add_sub_add_right, show n+1-i=n-i+1 by omega]

#print axioms derivative
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetModel -/

/- Start of QE7MorseMatrices -/
section

/-! Represent a finite incidence matrix by a Boolean combination of polynomial equations. Classes are measured on the given indices so that repeated parameters are allowed. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open MvPolynomial
variable {J A B K : Type}

def names [Fintype A] (c : A → K) := univ.image c

def changes [Fintype A] (c : A → K) (p : A → Prop) :=
  (names c).filter fun t => (∃ a, c a = t ∧ ¬p a) ∧ ∃ a, c a = t ∧ p a

lemma changing [Fintype A] {c : A → K} {p : A → Prop} {t : K} :
    t ∈ changes c p ↔ (∃ a, c a = t ∧ ¬p a) ∧ ∃ a, c a = t ∧ p a := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨a,e,_⟩ := h.1
  exact mem_image.mpr ⟨a,mem_univ _,e⟩

def agreesOn (c : A → K) (P Q : A → Prop) : Prop :=
  ∀ a b, c a = c b → (P a ↔ P b) → (Q a ↔ Q b)

structure Display (x : A → Room J) (P : A → B → Prop) (d : ℕ) where
  tests : B → Finset (Poly J)
  size : ∀ b, (tests b).card ≤ d
  deg : ∀ b, ∀ f ∈ tests b, f.totalDegree ≤ d
  decide : ∀ b a a', (∀ f ∈ tests b, aeval (x a) f = 0 ↔ aeval (x a') f = 0) →
    (P a b ↔ P a' b)

structure Split [Fintype A] (P : A → B → Prop) (k R T : ℕ) (c : A → K) : Prop where
  cells : (names c).card ≤ T*R^k
  balance : ∀ u, R^k * (univ.filter fun a => c a = u).card ≤ Fintype.card A + R^k
  mixed : ∀ b, (changes c (fun a => P a b)).card * R ≤ T*R^k

theorem changes_union [Fintype A] (c : A → K) (p : A → Prop) {I : Type} (s : Finset I)
    (q : I → A → Prop)
    (test : ∀ a b, (∀ i ∈ s, q i a ↔ q i b) → (p a ↔ p b)) :
    changes c p ⊆ s.biUnion (fun i => changes c (q i)) := by
  intro u m
  obtain ⟨⟨a,ea,na⟩,b,eb,pb⟩ := changing.mp m
  by_contra no
  apply na
  apply (test a b ?_).mpr pb
  intro i hi
  have h : u ∉ changes c (q i) := fun x => no (mem_biUnion.mpr ⟨i,hi,x⟩)
  constructor
  · intro a₁
    by_contra b₁
    exact h (changing.mpr ⟨⟨b,eb,b₁⟩,a,ea,a₁⟩)
  · intro b₁
    by_contra a₁
    exact h (changing.mpr ⟨⟨a,ea,a₁⟩,b,eb,b₁⟩)
#print axioms changes_union
end Morse7
end

end
/- End of QE7MorseMatrices -/

/- Start of Extract7Trim -/
section

/-! Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open MeasureTheory Metric
variable {F ρ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A B : Finset ρ} {y:ρ→F} {δ r Y:ℝ} {u:F→ₗ[ℝ]ℂ}


set_option linter.unusedSectionVars false
def Test (u:F→ₗ[ℝ]ℂ) := ∀x, ‖u x‖≤‖x‖

def body (δ:ℝ) (y:ρ→F) (A:Finset ρ): Set F :=
  {x|‖x‖≤1 ∧ ∀u:F→ₗ[ℝ]ℂ, Test u → ∀R:ℝ, δ≤R →
      (∀i∈A, ‖u (y i)‖≤R) → ‖u x‖≤R}

theorem closed : IsClosed (body δ y A) := by
  unfold body
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
  repeat' apply isClosed_iInter (fun _=>?_)
  exact isClosed_le (LinearMap.continuous_of_finiteDimensional _).norm continuous_const

theorem outer : body δ y A ⊆ closedBall 0 1 :=
  fun _ h=>by simpa [mem_closedBall] using h.1

theorem inner_disk (l:δ≤1) : closedBall 0 δ ⊆ body δ y A := by
  intro x m
  have t:‖x‖≤δ:=by simpa [mem_closedBall] using m
  exact ⟨t.trans l,fun u h _ p _=> (h x).trans (t.trans p)⟩

theorem monotone (h:B⊆A) : body δ y B ⊆ body δ y A :=
  fun _ m=>⟨m.1,fun u g R s l=>m.2 u g R s (fun _ a=>l _ (h a))⟩

theorem row {i:ρ} (h:i∈A) (q:‖y i‖≤1) : y i∈body δ y A :=
  ⟨q,fun _ _ _ _ t=>t i h⟩

theorem mix (x z:F) (t R:ℝ) (p:0≤t) (l:t≤1) (a:‖x‖≤R) (b:‖z‖≤R) :
    ‖(1-t) • x + t • z‖ ≤ R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg p]
  nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr l),mul_le_mul_of_nonneg_left b p]

theorem scaled {x:F} (m:x∈body δ y A) (p:0≤r) (l:r≤1) :
    (AffineMap.homothety x r '' body δ y A) ⊆ body δ y A := by
  rintro _ ⟨z,h,rfl⟩
  rw [AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module]
  refine ⟨mix _ _ _ _ p l m.1 h.1,?_⟩
  intro v g R s a
  rw [map_add,map_smul,map_smul]
  exact mix _ _ _ _ p l (m.2 v g R s a) (h.2 v g R s a)

#print axioms scaled
end Trim7
end Panel5.Block7

/- Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open MeasureTheory Metric
variable {F ρ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A B : Finset ρ} {y:ρ→F} {δ r Y:ℝ} {u:F→ₗ[ℝ]ℂ}
set_option linter.unusedSectionVars false


theorem separate (k:Test u) (p:0<r) (l:r≤1) (pos:0<Y)
    (a:∀i∈A,‖u (y i)‖≤Y)
    (b:∀i∈B,‖u (y i)‖≤(1-3*r)*Y)
    (lo:δ ≤ (1-3*r)*Y) {x:F} (hx:‖u x‖=Y) :
    Disjoint (AffineMap.homothety x r '' body δ y A) (body δ y B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,h,rfl⟩ j
  have zl:=h.2 u k Y (lo.trans (by nlinarith)) a
  have uo:=j.2 u k _ lo b
  rw [AffineMap.homothety_eq_lineMap,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul] at uo
  have lb:=norm_sub_le ((1-r) • u x + r • u z) (r • u z)
  rw [add_sub_cancel_right,norm_smul,hx,norm_smul r,Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr l),abs_of_pos p] at lb
  nlinarith only [lb,uo,mul_le_mul_of_nonneg_left zl p.le,mul_pos p pos]

variable [MeasurableSpace F] [BorelSpace F] (μ:Measure F) [μ.IsAddHaarMeasure]

theorem finite_body : μ (body δ y A)≠⊤ :=
  ne_of_lt ((measure_mono outer).trans_lt measure_closedBall_lt_top)

theorem volume_drop (sub:B⊆A) (k:Test u) (p:0<r) (l:r≤1) (pos:0<Y)
    (a:∀i∈A,‖u (y i)‖≤Y)
    (b:∀i∈B,‖u (y i)‖≤(1-3*r)*Y)
    (lo:δ ≤ (1-3*r)*Y) {x:F} (hx:‖u x‖=Y) (m:x∈body δ y A) :
    r ^ Module.finrank ℝ F * μ.real (body δ y A) + μ.real (body δ y B) ≤ μ.real (body δ y A) := by
  have s:=scaled m p.le l
  have bound:=measureReal_mono (Set.union_subset s (monotone sub)) (finite_body μ)
  have e:μ (AffineMap.homothety x r '' body δ y A)≠⊤ :=
    ne_of_lt ((measure_mono s).trans_lt (lt_top_iff_ne_top.mpr (finite_body μ)))
  rw [measureReal_union (separate k p l pos a b lo hx) closed.measurableSet e (finite_body μ)] at bound
  have rr:μ.real (AffineMap.homothety x r '' body δ y A)=r ^ Module.finrank ℝ F * μ.real (body δ y A):=by
    rw [Measure.real,Measure.addHaar_image_homothety,ENNReal.toReal_mul,abs_of_pos (pow_pos p _),
      ENNReal.toReal_ofReal (pow_pos p _).le]
    rfl
  rwa [rr] at bound

#print axioms volume_drop
end Trim7
end Panel5.Block7

/- Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open MeasureTheory Metric
variable {F ρ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A B : Finset ρ} {y:ρ→F} {δ r Y:ℝ} {u:F→ₗ[ℝ]ℂ}
set_option linter.unusedSectionVars false


theorem penalty (y:ρ→F) (h:Module.finrank ℝ F ≤ 4) (p:0<δ) (l:δ≤1)
    (pr:0<r) (lr:r≤1) :
    ∃ P:Finset ρ→ℝ, (∀A,4 * Real.log δ ≤ P A ∧ P A ≤ 0) ∧
      (∀B A, B⊆A→P B ≤ P A) ∧
      ∀B A, B⊆A→∀u:F→ₗ[ℝ]ℂ, Test u → ∀ Y:ℝ,0<Y →
        δ ≤ (1-3*r)*Y →
        (∀i∈A,‖u (y i)‖≤Y) → (∀i∈B,‖u (y i)‖≤(1-3*r)*Y) →
        (∃i∈A,‖u (y i)‖=Y ∧ ‖y i‖≤1) → P B + r^4 ≤ P A := by
  let : MeasurableSpace F:=borel F
  let : BorelSpace F:=⟨rfl⟩
  let μ:Measure F:=Measure.addHaar
  let V:=μ.real (closedBall (0:F) 1)
  have pv:0<V:=ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  let v (A:Finset ρ):=μ.real (body δ y A)
  have v0 (A):δ^4*V ≤ v A:=by
    have m:=measureReal_mono (inner_disk (y:=y) (A:=A) l) (finite_body μ)
    rw [Measure.addHaar_real_closedBall' μ _ p.le] at m
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le l h) pv.le).trans m
  have vp (A):0<v A:=(mul_pos (pow_pos p _) pv).trans_le (v0 A)
  refine ⟨fun A=>Real.log (v A) - Real.log V,?_,?_,?_⟩
  · intro A
    constructor
    · have q:=Real.log_le_log (mul_pos (pow_pos p _) pv) (v0 A)
      rw [Real.log_mul (pow_pos p _).ne' pv.ne',Real.log_pow] at q
      push_cast at q
      linarith
    rw [sub_nonpos]
    exact Real.log_le_log (vp A) (measureReal_mono outer measure_closedBall_lt_top.ne)
  · intro B A sub
    apply sub_le_sub_right
    exact Real.log_le_log (vp B) (measureReal_mono (monotone sub) (finite_body μ))
  rintro B A sub u k Y t lo a b ⟨i,w,q,j⟩
  have z:=volume_drop μ sub k pr lr t a b lo q (row w j)
  have ss:r^4*v A + v B ≤ v A:=
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one pr.le lr h) (vp A).le) _).trans z
  have a0:v B/v A≤1-r^4:=(div_le_iff₀ (vp A)).mpr (by linarith)
  have d:=Real.log_le_sub_one_of_pos (div_pos (vp B) (vp A))
  rw [Real.log_div (vp B).ne' (vp A).ne'] at d
  linarith only [d,a0]

#print axioms penalty
end Trim7
end Panel5.Block7

/- Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open scoped InnerProductSpace
variable {E F ρ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A B : Finset ρ} {y:ρ→E} {δ r Y:ℝ} {u:E}
local notation "⟪" x ", " y "⟫" => inner ℂ x y
set_option linter.unusedSectionVars false


def Monitor (δ r:ℝ) (y:ρ→E) (P:Finset ρ→ℝ) :=
  (∀A,4 * Real.log δ ≤ P A ∧ P A ≤ 0) ∧
      (∀B A, B⊆A→P B ≤ P A) ∧
      ∀B A, B⊆A→∀u:E, ‖u‖=1 → ∀ Y:ℝ,0<Y →
        δ ≤ (1-3*r)*Y →
        (∀i∈A,‖⟪u,y i⟫‖≤Y) → (∀i∈B,‖⟪u,y i⟫‖≤(1-3*r)*Y) →
        (∃i∈A,‖⟪u,y i⟫‖=Y ∧ ‖y i‖≤1) → P B + r^4 ≤ P A

theorem monitor (X:F→ₗ[ℂ]E) (h:Module.finrank ℂ F≤2)
    (q:∀i,y i∈LinearMap.range X) (p:0<δ) (l:δ≤1)
    (pr:0<r) (lr:r≤1) : ∃P, Monitor δ r y P := by
  let R:=LinearMap.range X
  let z (i:ρ):R:=⟨y i,q i⟩
  have re:Module.finrank ℝ R≤4:=by
    rw [←Module.finrank_mul_finrank ℝ ℂ R,Complex.finrank_real_complex]
    have hr:Module.finrank ℂ R≤2:=(LinearMap.finrank_range_le X).trans h
    omega
  obtain ⟨P,b,m,d⟩:=penalty z re p l pr lr
  refine ⟨P,b,m,?_⟩
  intro B A s u hu
  let U:R→ₗ[ℝ]ℂ:=((innerₛₗ ℂ u).comp R.subtype).restrictScalars ℝ
  have c:Test U:=by
    intro x
    have a:=norm_inner_le_norm (𝕜:=ℂ) u (x:E)
    rw [hu,one_mul] at a
    exact a
  exact d B A s U c

#print axioms monitor
end Trim7
end Panel5.Block7

/- Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open scoped InnerProductSpace
variable {E F ρ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A B : Finset ρ} {y:ρ→E} {δ r Y:ℝ} {u:E}
local notation "⟪" x ", " y "⟫" => inner ℂ x y
set_option linter.unusedSectionVars false

variable {ι:Type} {V:Finset ι} {w:ι→ℝ} {t:ι→ρ→E} {P:ι→Finset ρ→ℝ}

def sign (δ:ℝ):ℝ:=1-12*Real.log δ

theorem choose_trim (ne:A.Nonempty) (nw:∀i∈V,0 ≤ w i) (sw:∑i∈V,w i=3)
    (M:∀i∈V,Monitor δ r (t i) (P i)) :
    ∃B⊆A,B.Nonempty ∧ ∀i∈V,∀C⊆B,P i C + r^4 ≤ P i B →
      count A * (w i * r^4) ≤ sign δ * (count B - count C) := by
  let g (B:Finset ρ):=∑i∈V,w i*P i B
  let f (B:Finset ρ):=count A*g B - sign δ*count B
  obtain ⟨B,s,m⟩:=A.powerset.exists_min_image f ⟨A,mem_powerset.mpr (Subset.refl _)⟩
  have sub:=mem_powerset.mp s
  refine ⟨B,sub,?_,?_⟩
  · have a:=m A (mem_powerset.mpr (Subset.refl _))
    have b:3*(4*Real.log δ) ≤ g B := by
      rw [←sw,sum_mul]
      apply sum_le_sum
      exact fun i h=>mul_le_mul_of_nonneg_left ((M _ h).1 B).1 (nw _ h)
    have c:g A ≤ 0:=sum_nonpos (fun i h=>mul_nonpos_of_nonneg_of_nonpos (nw _ h) ((M _ h).1 A).2)
    by_contra! e
    have cb:count B=0:=by simp [count,e]
    unfold f sign at a
    rw [cb] at a
    have ca:=count_pos ne
    linarith only [ca,a,mul_le_mul_of_nonneg_left b ca.le,
      mul_nonpos_of_nonneg_of_nonpos ca.le c]
  intro i hi C ss k
  have d:=m C (mem_powerset.mpr (ss.trans sub))
  have e:w i*r^4 ≤ g B-g C := by
    unfold g
    rw [←sum_sub_distrib]
    apply le_trans _ (single_le_sum (f:=fun j=>w j*P j B-w j*P j C) ?_ hi)
    · linarith only [mul_le_mul_of_nonneg_left k (nw i hi)]
    intro j hj
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((M _ hj).2.1 C B ss) (nw _ hj))
  unfold f at d
  linarith only [d,mul_le_mul_of_nonneg_left e (count_nn A)]

#print axioms choose_trim
end Trim7
end Panel5.Block7

/- Quantitative pruning of extreme rows. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Trim7
open scoped InnerProductSpace
variable {E F ρ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A B : Finset ρ} {y:ρ→E} {δ r Y:ℝ} {u:E}
local notation "⟪" x ", " y "⟫" => inner ℂ x y
set_option linter.unusedSectionVars false

variable {ι:Type} {V:Finset ι} {w:ι→ℝ} {t:ι→ρ→E} {P:ι→Finset ρ→ℝ}

def price (δ r:ℝ):ℝ:=r^4/sign δ

theorem signpos (p:0<δ) (l:δ≤1) : 0<sign δ := by
  unfold sign
  linarith only [Real.log_nonpos p.le l]

theorem near (X:ι→F→ₗ[ℂ]E) (h:Module.finrank ℂ F≤2)
    (q:∀i j,t i j∈LinearMap.range (X i)) (p:0<δ) (l:δ≤1)
    (pr:0<r) (lr:0≤1-3*r)
    (ne:A.Nonempty) (nw:∀i∈V,0 ≤ w i) (sw:∑i∈V,w i=3)
    (norms:∀i,∀j∈A,‖t i j‖≤1) :
    ∃B⊆A,B.Nonempty ∧ ∀i∈V,∀u:E,‖u‖=1 → ∀z:ℝ,0<z→δ≤(1-3*r)*z →
      (∃j∈B,z≤‖⟪u,t i j⟫‖) →
      price δ r*count A*w i ≤ count (B.filter fun j=>(1-3*r)*z≤‖⟪u,t i j⟫‖) := by
  choose P m using fun i=>monitor (X i) h (q i) p l pr (by linarith)
  obtain ⟨B,sub,e,a⟩:=choose_trim ne nw sw (fun i _=>m i)
  refine ⟨B,sub,e,?_⟩
  rintro i hi u hu z pz lo ⟨j,hj,zj⟩
  obtain ⟨v,hv,mx⟩:=B.exists_max_image (fun k=>‖⟪u,t i k⟫‖) e
  let Y:=‖⟪u,t i v⟫‖
  let D:=B.filter fun k=>(1-3*r)*z≤‖⟪u,t i k⟫‖
  have ma:z ≤ Y:=zj.trans (mx j hj)
  have mb:=(mul_le_mul_of_nonneg_left ma lr)
  have d:P i (B \ D) + r^4 ≤ P i B:=by
    refine (m i).2.2 _ _ sdiff_subset u hu Y (pz.trans_le ma) (lo.trans mb) mx ?_
      ⟨v,hv,rfl,norms i v (sub hv)⟩
    intro k hk
    obtain ⟨h₁,h₂⟩:=mem_sdiff.mp hk
    exact (not_le.mp (fun u=>h₂ (mem_filter.mpr ⟨h₁,u⟩))).le.trans mb
  have bd:=a i hi _ sdiff_subset d
  have c:count B-count (B \ D)=count D:=by
    rw [sub_eq_iff_eq_add]
    have s:D⊆B:=filter_subset _ _
    unfold count
    rw [←Nat.cast_add,add_comm,card_sdiff_add_card_eq_card s]
  rw [c] at bd
  unfold price
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (signpos p l)]
  linarith only [bd]

#print axioms near
end Trim7
end Panel5.Block7

end
end
end
end
end
end
end
/- End of Extract7Trim -/

/- Start of Local7Percentile -/
section


/-! A finite ninetieth percentile with a positive upper-side witness mass,
and robustness under deletion of a tenth of the rows. -/
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7

variable {α : Type}

def overCost (s : Finset α) (cost : α → Nat) (n : Nat) : Finset α :=
  s.filter (fun i => n < cost i)

private theorem percentile_exists (s : Finset α) (cost : α → Nat) :
    ∃ n, 10*(overCost s cost n).card ≤ s.card := by
  refine ⟨∑ i ∈ s, cost i,?_⟩
  have zero : overCost s cost (∑ i ∈ s, cost i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    obtain ⟨hi,lt⟩ := mem_filter.mp h
    exact lt.not_ge (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  simp [zero]

def percentile (s : Finset α) (cost : α → Nat) : Nat := Nat.find (percentile_exists s cost)

theorem percentile_above (s : Finset α) (cost : α → Nat) :
    10*(overCost s cost (percentile s cost)).card ≤ s.card :=
  Nat.find_spec (percentile_exists s cost)

theorem percentile_at_least (s : Finset α) (cost : α → Nat) :
    s.card ≤ 10*(s.filter (fun i => percentile s cost ≤ cost i)).card := by
  by_cases zero : percentile s cost = 0
  · simp [zero]; omega
  · have prev : percentile s cost - 1 < percentile s cost := by omega
    have first := Nat.find_min (percentile_exists s cost) prev
    have eq : overCost s cost (percentile s cost-1) =
        s.filter (fun i => percentile s cost ≤ cost i) := by
      ext i
      simp only [overCost,mem_filter]
      exact and_congr_right (fun _ => by omega)
    rw [eq] at first
    omega

theorem percentile_attained (s : Finset α) (cost : α → Nat) (pos : 0 < percentile s cost) :
    ∃ i ∈ s, cost i = percentile s cost := by
  by_contra none
  have prev : percentile s cost - 1 < percentile s cost := by omega
  have first := Nat.find_min (percentile_exists s cost) prev
  have last := percentile_above s cost
  have eq : overCost s cost (percentile s cost-1) = overCost s cost (percentile s cost) := by
    ext i
    simp only [overCost,mem_filter]
    have h : ∀ hi : i ∈ s, cost i ≠ percentile s cost := fun hi t => none ⟨i,hi,t⟩
    exact and_congr_right (fun hi => by have := h hi; omega)
  exact first (eq.symm ▸ last)

theorem percentile_sum (s : Finset α) (cost : α → Nat) :
    s.card*percentile s cost ≤ 10*∑ i ∈ s, cost i := by
  let t := s.filter fun i => percentile s cost ≤ cost i
  have low : t.card*percentile s cost ≤ ∑ i ∈ t, cost i := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun i h => (mem_filter.mp h).2)
  have high : ∑ i ∈ t, cost i ≤ ∑ i ∈ s, cost i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  exact (Nat.mul_le_mul_right _ (percentile_at_least s cost)).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (low.trans high))

def invertiblePairs (s : Finset α) (good : α → α → Prop) : Finset (α × α) :=
  (s ×ˢ s).filter (fun p => good p.1 p.2)

theorem mem_invertiblePairs {s : Finset α} {good : α → α → Prop} {u : α × α} :
    u ∈ invertiblePairs s good ↔ u.1 ∈ s ∧ u.2 ∈ s ∧ good u.1 u.2 := by
  simp only [invertiblePairs,mem_filter,mem_product,and_assoc]

private theorem separated_pairs_bound (s : Finset α) (good : α → α → Prop)
    (pos : 0 < s.card)
    (row3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      a ≠ b → a ≠ c → b ≠ c → good a b ∨ good a c ∨ good b c) :
    (s.card-1)*(s.card-2) ≤ 3*(invertiblePairs s good).card := by
  let embed : (Σ _ : α × α, α) ↪ (α × α) × α :=
    ⟨fun z => (z.1,z.2),by rintro ⟨a,b⟩ ⟨c,d⟩ h; simp_all⟩
  let T := (s.offDiag.sigma (fun p => (s.erase p.1).erase p.2)).map embed
  let G := invertiblePairs s good ×ˢ s
  let B := G.image (fun p => ((p.1.1,p.2),p.1.2))
  let C := G.image (fun p => ((p.2,p.1.1),p.1.2))
  have incl : T ⊆ (G ∪ B) ∪ C := by
    intro z hz
    obtain ⟨⟨⟨a,b⟩,c⟩,hm,rfl⟩ := mem_map.mp hz
    obtain ⟨hd,hc⟩ := mem_sigma.mp hm
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp hd
    obtain ⟨cb,ca,hc⟩ := by simpa only [mem_erase] using hc
    rcases row3 a ha b hb c hc ab ca.symm cb.symm with g | g | g
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,g⟩,hc⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨((a,c),b),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,g⟩,hb⟩,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨((b,c),a),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,g⟩,ha⟩,rfl⟩)
  have lower : T.card = ((s.card-1)*(s.card-2))*s.card := by
    dsimp [T]
    rw [card_map,card_sigma]
    have sizes (p : α × α) (hm : p ∈ s.offDiag) :
        ((s.erase p.1).erase p.2).card = s.card-2 := by
      obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp hm
      rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha]
      omega
    rw [sum_congr rfl sizes,sum_const,Nat.nsmul_eq_mul,offDiag_card,
      show s.card*s.card-s.card = s.card*(s.card-1) by
        simpa only [Nat.mul_one] using (Nat.mul_sub_left_distrib s.card s.card 1).symm]
    ac_rfl
  have upper : T.card ≤ (3*(invertiblePairs s good).card)*s.card := by
    calc
      _ ≤ (G ∪ B ∪ C).card := card_le_card incl
      _ ≤ G.card+B.card+C.card := (card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _)
      _ ≤ 3*G.card := by
        have u : B.card ≤ G.card := card_image_le
        have v : C.card ≤ G.card := card_image_le
        omega
      _ = _ := by simp only [G,card_product,Nat.mul_assoc]
  rw [lower] at upper
  exact Nat.le_of_mul_le_mul_right upper pos

theorem percentile_survives (s U : Finset α) (good : α → α → Prop)
    (size : 3 ≤ s.card) (loss : 10*(s \ U).card ≤ s.card)
    (row3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      a ≠ b → a ≠ c → b ≠ c → good a b ∨ good a c ∨ good b c)
    (cost : α × α → Nat) :
    ∃ a ∈ U, ∃ b ∈ U, (a,b) ∈ invertiblePairs s good ∧
      cost (a,b) ≤ percentile (invertiblePairs s good) cost := by
  let G := invertiblePairs s good
  let bad := overCost G cost (percentile G cost)
  let lost := s \ U
  have cm := separated_pairs_bound s good (by omega) row3
  have rare := percentile_above G cost
  by_contra none
  have incl : G ⊆ bad ∪ ((lost ×ˢ s) ∪ (s ×ˢ lost)) := by
    rintro ⟨a,b⟩ hm
    obtain ⟨⟨ha,hb⟩,g⟩ := by
      simpa only [G,invertiblePairs,mem_filter,mem_product] using hm
    by_cases au : a ∈ U
    · by_cases bu : b ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,lt_of_not_ge (fun c => none ⟨a,au,b,bu,hm,c⟩)⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨hb,bu⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,au⟩,hb⟩))
  have pay : G.card ≤ bad.card+2*(lost.card*s.card) := by
    have b := (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _))
    simpa only [card_product,Nat.mul_comm s.card lost.card,two_mul] using b
  change 10*bad.card ≤ G.card at rare
  have loss' : 10*lost.card ≤ s.card := loss
  change (s.card-1)*(s.card-2) ≤ 3*G.card at cm
  by_cases large : 10 ≤ s.card
  · have nine : 9*G.card ≤ 20*(lost.card*s.card) := by omega
    have square : 20*(lost.card*s.card) ≤ 2*(s.card*s.card) := by
      have h := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s.card loss')
      change (2*10)*(lost.card*s.card) ≤ 2*(s.card*s.card)
      simpa only [Nat.mul_assoc] using h
    have low : 3*((s.card-1)*(s.card-2)) ≤ 9*G.card := by
      change 3*((s.card-1)*(s.card-2)) ≤ (3*3)*G.card
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 cm
    have strict : 2*(s.card*s.card) < 3*((s.card-1)*(s.card-2)) := by
      zify [show 1 ≤ s.card by omega,show 2 ≤ s.card by omega]
      have h : (10:ℤ) ≤ (s.card:ℤ) := by exact_mod_cast large
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (s.card:ℤ)+1 by omega)]
    exact strict.not_ge (low.trans (nine.trans square))
  · have zero : lost.card = 0 := by omega
    simp only [zero,zero_mul] at pay
    have positive : 0 < (s.card-1)*(s.card-2) := Nat.mul_pos (by omega) (by omega)
    omega

#print axioms percentile_attained
#print axioms percentile_sum
#print axioms percentile_survives
end Panel5.Block7.Places7

end
end
/- End of Local7Percentile -/

/- Start of QE7Tame -/
section


/-! A finite system of generators for the degree filtration. The dimension index depends on how many parameters are in play. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
variable {A : Type} {B : Law A} {r d : ℕ}

def Tame (B : Law A) (r : ℕ) : Prop :=
  ∀ d, ∃ (I : Type) (_ : Fintype I) (v : I → A → ℂ), Fintype.card I ≤ (d+1)^r ∧
    ∀ f, B.ok d f → ∃ c : I → ℂ, ∀ a, f a = ∑ i, c i * v i a

lemma eval_bounded {p : ℂ[X]} (e : p.natDegree ≤ d) (z : ℂ) :
    p.eval z = ∑ i : Fin (d+1), p.coeff i.val * z^i.val := by
  rw [eval_eq_sum_range,Fin.sum_univ_eq_sum_range (fun i => p.coeff i * z^i)]
  exact sum_subset (range_mono (Nat.succ_le_succ e)) fun i _ h => by
    rw [coeff_eq_zero_of_natDegree_lt (by exact Nat.lt_of_succ_le (le_of_not_gt
      (fun u => h (mem_range.mpr u)))),zero_mul]

lemma Tame.more (h : Tame B r) : Tame B.more (r+1) := by
  intro d
  obtain ⟨I,w,v,m,b⟩ := h d
  refine ⟨Fin (d+1) × I,inferInstance,fun i a => v i.2 a.1 * a.2^i.1.val,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,pow_succ']
    exact Nat.mul_le_mul_left _ m
  intro f hf
  obtain ⟨p,dp,ap,ep⟩ := hf
  choose c g using fun i : Fin (d+1) => b _ (ap i.val)
  refine ⟨fun i => c i.1 i.2,?_⟩
  rintro ⟨a,z⟩
  rw [ep,eval_bounded (dp a),Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by rw [g i a,sum_mul];simp only [mul_assoc]

lemma Tame.pair (h : Tame B r) : Tame B.more.more (r+2) := h.more.more

lemma tame_unit : Tame trivialLaw 0 := by
  intro d
  exact ⟨Unit,inferInstance,fun _ _ => 1,by simp,fun f _ => ⟨f,fun a => by cases a;simp⟩⟩

lemma tame_plane : Tame planeLaw 2 := by
  intro d
  obtain ⟨I,w,v,m,b⟩ := tame_unit.pair d
  refine ⟨I,w,fun i a => v i (((),a.1),a.2),m,?_⟩
  intro f hf
  obtain ⟨c,e⟩ := b _ ((Plain.fresh trivialLaw).eval hf)
  exact ⟨c,fun a => e (((),a.1),a.2)⟩
#print axioms tame_plane
end QE7
end

end
/- End of QE7Tame -/

/- Start of Vel7Occupancy -/
section



/-! Actual occupancy in both physical roles. The degree and image fees at
each stage are fixed before applying the previous stage's occupancy. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.Occ.Velocity7
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber

variable {F X Y Z : Type} [Lean.Grind.Field F] {S : RealSlice F}
  {H : X → Y → Z → Prop} {R : Realization F H} {n h : Nat}

def packetFactor (fee : ℝ) : ℝ := (6*fee^2)^684

def packetBound (n : Nat) (fee : ℝ) (i : Nat) : Nat :=
  ⌊packetFactor fee*(n:ℝ)^occupancyExponent i⌋₊

private theorem factor_ge {fee : ℝ} (h : 1 ≤ fee) : 1 ≤ packetFactor fee :=
  one_le_pow₀ (by nlinarith)

theorem packetBound_le (n : Nat) (fee : ℝ) (i : Nat) :
    (packetBound n fee i : ℝ) ≤ packetFactor fee*(n:ℝ)^occupancyExponent i := by
  apply Nat.floor_le
  exact mul_nonneg (by unfold packetFactor; positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem packetBound_positive {n : Nat} {fee : ℝ} (hn : 0 < n) (hf : 1 ≤ fee) (i : Nat) :
    0 < packetBound n fee i := by
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hi : 0 ≤ occupancyExponent i :=
    (by norm_num [occupancyFloor,eta] : 0 ≤ occupancyFloor).trans (le_max_left _ _)
  have factor : (1:ℝ) ≤ packetFactor fee*(n:ℝ)^occupancyExponent i :=
    (factor_ge hf).trans
      (le_mul_of_one_le_right (zero_le_one.trans (factor_ge hf)) (Real.one_le_rpow hn' hi))
  exact Nat.le_floor (by simpa only [Nat.cast_one] using factor)

theorem packetBound_initial {n : Nat} {fee : ℝ} (hf : 1 ≤ fee) :
    n ≤ packetBound n fee 0 := by
  apply Nat.le_floor
  rw [exponent_zero,Real.rpow_one]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (factor_ge hf)

structure PhysicalStep (R : Realization F H) (n old next : Nat) (fee : ℝ) where
  e : Nat
  A : Nat
  B : Nat
  C : Nat
  source : next ≤ old
  target : 2*e+1 ≤ old
  forward : RealImage H R.q R.r n next e A B
  backward : RealImage (swapH H) R.r R.q n next e A B
  output : SupportPrice S old C 342
  e_price : (e:ℝ) ≤ fee
  A_price : (A:ℝ) ≤ fee*(n:ℝ)^(1/2-20*eta)
  B_price : (B:ℝ) ≤ fee*(n:ℝ)^(480*eta)
  C_price : (C:ℝ)^(1/2:ℝ) ≤ fee

private theorem occupy_next {old next e A B C i : Nat} {fee : ℝ}
    (table : Table R S n) (dense : Dense (rotH H) h)
    (one : 1 ≤ fee) (density : (n:ℝ)^(1-eta) ≤ (h:ℝ))
    (advance : next ≤ old) (image : 2*e+1 ≤ old)
    (move : RealImage H R.q R.r n next e A B)
    (output : SupportPrice S old C 342)
    (e_price : (e:ℝ) ≤ fee) (A_price : (A:ℝ) ≤ fee*(n:ℝ)^(1/2-20*eta))
    (B_price : (B:ℝ) ≤ fee*(n:ℝ)^(480*eta)) (C_price : (C:ℝ)^(1/2:ℝ) ≤ fee)
    (left : Occup R.q old (packetBound n fee i))
    (right : Occup R.r old (packetBound n fee i)) :
    Occup R.q next (packetBound n fee (i+1)) := by
  intro P support
  apply AtMost.of_list
  intro l nd adm
  let M := packetBound n fee i
  have Mpos : 0 < M := packetBound_positive table.pos one i
  obtain ⟨u,top⟩ := topAt 342 C M (by decide)
  have u_price : (u:ℝ) ≤ fee*(M:ℝ)^contraction :=
    (topAt342_bound Mpos top).trans (mul_le_mul_of_nonneg_right C_price
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have actual := moveCost_at table dense move advance image output
    Mpos top left right support nd adm
  have cost := price_to_occupancy_step fee table.pos one density actual e_price A_price B_price u_price
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt table.pos)
  have fee' : (1:ℝ) ≤ 3*fee^2 := by nlinarith
  have eq : (2*(3*fee^2):ℝ) = 6*fee^2 := by ring
  have prev : (M:ℝ) ≤ (2*(3*fee^2))^684*(n:ℝ)^occupancyExponent i := by
    rw [eq]
    exact packetBound_le n fee i
  have step := occupancy_step_bound (n:ℝ) (3*fee^2) (M:ℝ) l.length i
    hn fee' (Nat.cast_nonneg _) prev cost
  apply Nat.le_floor
  simpa only [eq,packetFactor] using step

theorem two_role_occupancy (table : Table R S n) (busy : Busy H h)
    (fee : ℝ) (one : 1 ≤ fee) (density : (n:ℝ)^(1-eta) ≤ (h:ℝ))
    (degree : ℕ → ℕ)
    (schedule : ∀ i < 1024, PhysicalStep (S:=S) R n (degree i) (degree (i+1)) fee) :
    ∃ U : Nat, 0 < U ∧ (U:ℝ) ≤ packetFactor fee*(n:ℝ)^occupancyFloor ∧
      Occup R.q (degree 1024) U ∧ Occup R.r (degree 1024) U := by
  have baseCap := packetBound_initial (n:=n) one
  have occupied : ∀ i ≤ 1024,
      Occup R.q (degree i) (packetBound n fee i) ∧
      Occup R.r (degree i) (packetBound n fee i) := by
    intro i
    induction i with
    | zero =>
        intro _
        obtain ⟨ys⟩ := table.ys
        obtain ⟨zs⟩ := table.zs
        exact ⟨fun P _ => (from_labels ys P).increase baseCap,
          fun Q _ => (from_labels zs Q).increase baseCap⟩
    | succ i ih =>
        intro hi
        have lt : i < 1024 := hi
        obtain ⟨left,right⟩ := ih lt.le
        obtain ⟨e,A,B,C,source,target,forward,backward,
          output,e_price,A_price,B_price,C_price⟩ := schedule i lt
        exact ⟨occupy_next table busy.2.1 one density source target forward
            output e_price A_price B_price C_price left right,
          occupy_next (R:=swapR R) (swapTable table) busy.2.2.swap one density source target
            backward output e_price A_price B_price C_price right left⟩
  refine ⟨packetBound n fee 1024,packetBound_positive table.pos one _,?_,occupied 1024 le_rfl⟩
  simpa only [exponent_final] using packetBound_le n fee 1024

theorem packetFactor_polynomial (d a : Nat) (fee : ℝ) (nonneg : 0 ≤ fee)
    (fee_le : fee ≤ ((d:ℝ)+2)^a) :
    packetFactor fee ≤ ((d:ℝ)+2)^((a*2+3)*684) := by
  let x := (d:ℝ)+2
  have two : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have six : (6:ℝ) ≤ x^3 :=
    (by norm_num : (6:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) two _)
  have sq : fee^2 ≤ (x^a)^2 := pow_le_pow_left₀ nonneg fee_le _
  have top : 6*fee^2 ≤ x^(a*2+3) := by
    calc
      _ ≤ x^3*(x^a)^2 := mul_le_mul six sq (by positivity) (by positivity)
      _ = _ := by rw [pow_add,pow_mul]; exact mul_comm _ _
  simpa only [packetFactor, ← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 6*fee^2) top 684

#print axioms two_role_occupancy
#print axioms packetFactor_polynomial
end UnitCircleNetwork.Occ.Velocity7

end
end
/- End of Vel7Occupancy -/

/- Start of Chord7BalancedBall -/
section







/-! A nonzero polynomial takes some nonzero value in every open ball.
Its image on the ball then reaches all intermediate values. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

def allowed (b : Bool) (u : ℝ) : Prop := if b then 0 ≤ u else u ≤ 0

def assigned (b : Bool) (u : ℝ) : Prop := if b then 0 < u else u < 0

def adjust (F : Cut k) (e : ℝ) : Cut k := F * (F^2 - C e)

lemma adjust_eval (F : Cut k) (e : ℝ) (x : Room k) :
    aeval x (adjust F e) = aeval x F * ((aeval x F)^2-e) := by
  simp [adjust, aeval_eq_eval]

lemma adjust_cap (F : Cut k) (e : ℝ) :
    (adjust F e).totalDegree ≤ 3 * F.totalDegree := by
  unfold adjust
  refine (totalDegree_mul _ _).trans ?_
  have v := totalDegree_sub (F^2) (C e)
  rw [totalDegree_C, max_eq_left (Nat.zero_le _)] at v
  have w := totalDegree_pow F 2
  omega

lemma continuous_at_cut (F : Cut k) : Continuous fun x : Room k => aeval x F := by
  simpa only [aeval_eq_eval] using F.continuous_eval

theorem ball_point (F : Cut k) (hf : F ≠ 0) (x : Room k) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Metric.ball x r, aeval y F ≠ 0 := by
  by_contra! h
  apply hf
  apply MvPolynomial.funext_set (fun i => Set.Ioo (x i - r) (x i + r))
    (fun i => Set.Ioo_infinite (by linarith))
  intro y hy
  have mem : y ∈ Metric.ball x r := by
    apply Metric.mem_ball.mpr
    apply (dist_pi_lt_iff hr).mpr
    intro i
    have ⟨a,b⟩ := hy i (Set.mem_univ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  simpa only [aeval_eq_eval, map_zero] using h y mem

theorem zero_ball (F : Cut k) (hf : F ≠ 0) (x : Room k) (hx : aeval x F = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ e, 0 < e → e < c → ∀ d : Bool,
      ∃ y ∈ Metric.ball x r, assigned d (aeval y (adjust F e)) := by
  obtain ⟨z,hz,nz⟩ := ball_point F hf x hr
  refine ⟨(aeval z F)^2, sq_pos_of_ne_zero nz, ?_⟩
  intro e he lt d
  let s := Real.sqrt (e/2)
  have ps : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have sq : s^2 = e/2 := Real.sq_sqrt (by positivity)
  have hi : 0 < (aeval z F)^2-e := by linarith
  have lo : s^2-e < 0 := by linarith
  have b := (convex_ball x r).isPreconnected
  have cont := (continuous_at_cut F).continuousOn (s := Metric.ball x r)
  have xmem := Metric.mem_ball_self (x:=x) hr
  rcases lt_or_gt_of_ne nz with neg | pos
  · have l : aeval z F ≤ -s := by nlinarith
    obtain ⟨y,hy,f⟩ := b.intermediate_value hz xmem cont
      (show -s ∈ Set.Icc (aeval z F) (aeval x F) from ⟨l,by linarith⟩)
    change aeval y F = -s at f
    have good : 0 < aeval y (adjust F e) := by
      rw [adjust_eval, f, neg_sq]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos ps) lo
    have bad : aeval z (adjust F e) < 0 := by
      rw [adjust_eval]
      exact mul_neg_of_neg_of_pos neg hi
    cases d
    · exact ⟨z,hz,bad⟩
    · exact ⟨y,hy,good⟩
  have l : s ≤ aeval z F := by nlinarith
  obtain ⟨y,hy,f⟩ := b.intermediate_value xmem hz cont
    (show s ∈ Set.Icc (aeval x F) (aeval z F) from ⟨by linarith,l⟩)
  change aeval y F = s at f
  have bad : aeval y (adjust F e) < 0 := by
    rw [adjust_eval, f]
    exact mul_neg_of_pos_of_neg ps lo
  have good : 0 < aeval z (adjust F e) := by
    rw [adjust_eval]
    exact mul_pos pos hi
  cases d
  · exact ⟨y,hy,bad⟩
  · exact ⟨z,hz,good⟩

#print axioms zero_ball
end Chord7.Flexible

end
end
/- End of Chord7BalancedBall -/

/- Start of Local7Charge -/
section

/-! Finite witnesses for the local site budget. Every admissible place is covered by a fixed fraction of a common family. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
def Dominated (P : Finset (Spot F)) (u : P → ℕ) (B C : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (y : J → F), 0 < Fintype.card J ∧
    (∀ j, height (y j) ≤ B) ∧ ∀ p : P, Fintype.card J ≤
      C * (univ.filter fun j => u p ≤ poleAt p.val (y j)).card

def Hit (p : Spot F) (n : ℕ) : Prop := ∃ x : F, poleAt p x = n

def FullAt (s : Finset α) (u : α → ℕ) (h : ℕ) := ∀ i ∈ s, u i ≤ h

def SolvesAt (p : Spot F) (c : ι → α → Fin 2 → F) (i : α) (U : Finset ι) (r : ℕ) :=
  ∀ (x : α → Fin 2 → F) (Z : ℕ), (∀ e ∈ U, poleAt p (row x c e i) ≤ Z) →
    ∀ j, poleAt p (x i j) ≤ Z + r
#print axioms Dominated
end Panel5.Block7.Places7
end

end
/- End of Local7Charge -/

/- Start of Chord7JetFail -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

theorem low (hx : x 0 = 0) :
    error Q x 1 = Q.J (x 1) := by
  simp [error, convolution, hx, sum_range_succ]

theorem Lift.first [CharZero K] (h : Lift Q p D a x k) (hk : 2 ≤ k) :
    Q.J (x 1) = 0 ∧ ∀ i ∈ D, p (x 1) i = a i := by
  refine ⟨(low h.zero).symm.trans (h.valid 1 hk), fun i hi => ?_⟩
  simpa using h.pin 1 hk i hi

theorem Chart.first [CharZero K] (h : Chart Q p D) (a : U → ℚ) :
    ∃ x, Lift Q p D a x 2 := by
  obtain ⟨v,r,u⟩ := h.fill (rational K a)
  refine ⟨fun n => if n=1 then v else 0, ?_⟩
  constructor <;> intros
  · simp
  · rename_i n hn
    interval_cases n
    · simp [error, convolution]
    · simpa using (low (Q:=Q) (x:=fun n => if n=1 then v else 0) (by simp)).trans
        (by simpa using r)
  · rename_i n hn i hi
    interval_cases n
    · simp
    · simpa [rational] using u i hi

theorem Chart.next [CharZero K] (h : Chart Q p D) (k : ℕ) :
    Full Q p D k ∨ ∃ a x s, s < k ∧ Stall Q p D a x s := by
  by_cases b : Full Q p D k
  · exact .inl b
  unfold Full at b
  push Not at b
  obtain ⟨a,f⟩ := b
  have ex : ∃ m, ¬ ∃ x, Lift Q p D a x m := ⟨k,not_exists.mpr f⟩
  have t := Nat.find_spec ex
  have ub : Nat.find ex ≤ k := Nat.find_min' ex (not_exists.mpr f)
  have lb : 2 < Nat.find ex := by
    by_contra hyp
    have le := le_of_not_gt hyp
    obtain ⟨v,e⟩ := h.first a
    exact t ⟨v,e.zero,fun n hn => e.valid n (hn.trans_le le),
      fun n hn => e.pin n (hn.trans_le le)⟩
  let m := Nat.find ex - 1
  have eq : Nat.find ex = m+1 := by unfold m; omega
  have r : ∃ x, Lift Q p D a x m := not_not.mp (Nat.find_min ex (show m < Nat.find ex by omega))
  obtain ⟨x,hx⟩ := r
  exact .inr ⟨a,x,m,by omega,hx,by omega,eq ▸ t⟩

theorem ShiftEq (h : x 0 = 0) (lt : ∀ i < n, y i = z i) :
    convolution Q x y n = convolution Q x z n ∧
    convolution Q y x n = convolution Q z x n := by
  constructor
  · apply sum_congr rfl
    intro i e
    have := mem_range.mp e
    by_cases hi : i = 0
    · simp [hi,h]
    rw [lt _ (by omega)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  by_cases e : i = n
  · simp [e,h]
  rw [lt _ (by omega)]

theorem sameAt (h : Chart Q p D) (hx : x 0 = 0) (lt : ∀ i < n, y i = z i)
    (e : linearPart Q x y n = linearPart Q x z n)
    (u : ∀ i ∈ D, p (y n) i = p (z n) i) : y n = z n := by
  obtain ⟨r,t⟩ := ShiftEq (Q:=Q) hx lt
  unfold linearPart at e
  rw [r,t] at e
  refine sub_eq_zero.mp (h.sep _ ?_ ?_)
  · rw [map_sub, sub_eq_zero, add_right_cancel e]
  intro i hi
  rw [map_sub, Pi.sub_apply,u i hi,sub_self]

#print axioms Chart.next
#print axioms sameAt
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetFail -/

/- Start of Chord7RichEnergy -/
section

/-! The squared column degrees separate into the actual diagonal
and the intersections of distinct rows. No algebra is used here. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}

variable [Fintype B]

def row (Q : A → B → Prop) (a : A) := (univ.filter fun b => Q a b).card
def hits (Q : A → B → Prop) (S : Finset A) := ∑ a ∈ S, row Q a
def col (Q : A → B → Prop) (S : Finset A) (b : B) := (S.filter fun a => Q a b).card
def shared (Q P : A → B → Prop) (a a' : A) := (univ.filter fun b => Q a b ∧ P a' b).card

lemma row_le (Q : A → B → Prop) (a : A) : row Q a ≤ Fintype.card B :=
  (card_filter_le _ _).trans_eq card_univ

lemma columns (Q : A → B → Prop) (S : Finset A) : (∑ b, col Q S b) = hits Q S := by
  unfold col hits row
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

omit [Fintype B] in
lemma square_col (Q : A → B → Prop) (S : Finset A) (b : B) :
    col Q S b ^ 2 = ∑ a ∈ S, ∑ z ∈ S, if Q a b ∧ Q z b then 1 else 0 := by
  rw [col,pow_two,← card_product,card_eq_sum_ones,sum_product]
  simp only [sum_filter,ite_and]
  apply sum_congr rfl
  intro a _
  by_cases h : Q a b <;> simp [h]

lemma square_sum (Q : A → B → Prop) (S : Finset A) :
    ∑ b, col Q S b ^ 2 = ∑ a ∈ S, ∑ z ∈ S, shared Q Q a z := by
  simp_rw [square_col]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [shared]

lemma energy (S : Finset A) (few : ∀ a z, a ≠ z → shared Q Q a z ≤ L) :
    ∑ b, col Q S b ^ 2 ≤ hits Q S + S.card^2 * L := by
  rw [square_sum]
  have step (a : A) (ha : a ∈ S) :
      ∑ z ∈ S, shared Q Q a z ≤ row Q a + S.card * L := by
    calc
      _ ≤ ∑ z ∈ S, ((if a = z then row Q a else 0) + L) := by
        apply sum_le_sum
        intro z _
        by_cases e : a = z
        · subst z
          simp [shared,row]
        simpa [e] using few a z e
      _ = _ := by simp [sum_add_distrib,ha]
  apply (sum_le_sum step).trans
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hits]
  rw [← mul_assoc,pow_two]

#print axioms energy
end Chord7.Rich

end
end
/- End of Chord7RichEnergy -/

/- Start of QE7MorseReal -/
section


/-! Complex polynomial tests on a real parameter space. The degree refers to the two real coordinates of the value. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Morse7
open QE7
variable {J A B : Type}

def realLaw (x : A → Room J) : Law A where
  ok d f := ∃ g h : Poly J, g.totalDegree ≤ d ∧ h.totalDegree ≤ d ∧
    ∀ a, (f a).re = aeval (x a) g ∧ (f a).im = aeval (x a) h
  const d c := ⟨C c.re,C c.im,by simp,by simp,fun _ => by simp⟩
  raise := by
    rintro d e f ⟨p,q,b,c,h⟩ w
    exact ⟨p,q,b.trans w,c.trans w,h⟩
  add := by
    rintro d f g ⟨p,q,b,c,h⟩ ⟨r,s,u,v,k⟩
    exact ⟨p+r,q+s,(totalDegree_add ..).trans (max_le b u),
      (totalDegree_add ..).trans (max_le c v),fun a =>
      by simp only [Complex.add_re,Complex.add_im,map_add,(h a).1,(h a).2,(k a).1,(k a).2,and_self]⟩
  neg := by
    rintro d f ⟨p,q,b,c,h⟩
    exact ⟨-p,-q,by rwa [totalDegree_neg],by rwa [totalDegree_neg],
      fun a => by simp only [Complex.neg_re,Complex.neg_im,map_neg,(h a).1,(h a).2,and_self]⟩
  mul := by
    rintro d e f g ⟨p,q,b,c,h⟩ ⟨r,s,u,v,k⟩
    exact ⟨p*r+ -(q*s),p*s+q*r,(totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add b u))
      (by rw [totalDegree_neg];exact (totalDegree_mul ..).trans (Nat.add_le_add c v))),
      (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add b v))
      ((totalDegree_mul ..).trans (Nat.add_le_add c u))),
      fun a => by simp only [Complex.mul_re,Complex.mul_im,sub_eq_add_neg,map_add,map_mul,map_neg,
                              (h a).1,(h a).2,(k a).1,(k a).2,and_self]⟩

def showCost (d : ℕ) := 2*d+decisionCost d

theorem real_eq {x : A → Room J} {d : ℕ} {f : A → ℂ} (p : (realLaw x).ok d f) :
    ∃ g : Poly J, g.totalDegree ≤ 2*d ∧ ∀ a, f a = 0 ↔ aeval (x a) g = 0 := by
  obtain ⟨g,h,b,c,z⟩ := p
  rw [two_mul]
  refine ⟨g*g+h*h,(totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add b b))
    ((totalDegree_mul ..).trans (Nat.add_le_add c c))),?_⟩
  intro a
  rw [map_add,map_mul,map_mul,←(z a).1,←(z a).2]
  constructor
  · intro eq
    simp [eq]
  intro e
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg (f a).im]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg (f a).re]

theorem display {x : A → Room J} {P : A → B → Prop} {d : ℕ}
    (h : ∀ b, Form (realLaw x) d (fun a => P a b)) :
    Nonempty (Display x P (showCost d)) := by
  have t := fun b => (h b).decision
  unfold Decision at t
  choose s n u z using t
  have q := fun b f m => real_eq (u b f m)
  choose! g w e using q
  refine ⟨⟨fun b => (s b).image (g b),fun b => card_image_le.trans ((n b).trans
    (Nat.le_add_left _ _)),?_,?_⟩⟩
  · intro b f m
    obtain ⟨i,v,rfl⟩ := mem_image.mp m
    exact (w b i v).trans (Nat.le_add_right _ _)
  intro b a a' v
  apply z b
  intro f m
  rw [e b f m a,e b f m a']
  exact v _ (mem_image_of_mem _ m)
#print axioms display
end Morse7
end

end
/- End of QE7MorseReal -/

/- Start of QE7MorseTruth -/
section

/-! For a finite set of rows replace a zero test by a strict sign test that has a margin at every representative. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open MvPolynomial Filter Topology
variable {J A B : Type} [Fintype A] [Fintype B] {x : A → Room J}
  {P : A → B → Prop} {d : ℕ}

theorem soften (x : A → Room J) (f : Poly J) :
    ∃ g : Poly J, g.totalDegree ≤ 2*f.totalDegree ∧
      ∀ a, (aeval (x a) f = 0 → 0 < aeval (x a) g) ∧
        (aeval (x a) f ≠ 0 → aeval (x a) g < 0) := by
  have u (a : A) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      aeval (x a) f ≠ 0 → ε < aeval (x a) f ^ 2 := by
    by_cases h : aeval (x a) f = 0
    · exact Eventually.of_forall fun _ n => (n h).elim
    · exact ((gt_mem_nhds (sq_pos_of_ne_zero h)).filter_mono nhdsWithin_le_nhds).mono
        (fun _ v _ => v)
  obtain ⟨ε,e,w⟩ := (eventually_mem_nhdsWithin.and (eventually_all.mpr u)).exists
  change 0 < ε at e
  refine ⟨C ε - f^2,?_,fun i => ?_⟩
  · exact (totalDegree_sub ..).trans (max_le (by simp) (totalDegree_pow ..))
  rw [map_sub,map_pow,aeval_C]
  exact ⟨fun h => by rw [h];change 0 < ε - (0:ℝ)^2;simpa using e,
    fun n => sub_neg.mpr (w i n)⟩

lemma neighborhoods (D : Display x P d) :
    ∃ (f : Poly J → Poly J) (U : A → Set (Room J)), (∀ q, (f q).totalDegree ≤ 2*q.totalDegree) ∧
      (∀ a, IsOpen (U a)) ∧ (∀ a, x a ∈ U a) ∧
      ∀ a z, z ∈ U a → ∀ b, ∀ q ∈ D.tests b, aeval (x a) q = 0 ↔ 0 < aeval z (f q) := by
  choose f deg eq using soften x
  let V (a : A) (q : Poly J) : Set (Room J) := if aeval (x a) q = 0 then
    {z | 0 < aeval z (f q)} else {z | aeval z (f q) < 0}
  have vo (a q) : IsOpen (V a q) := by
    have c : Continuous (fun z => aeval z (f q)) := (f q).continuous_eval
    unfold V
    split
    · exact isOpen_lt continuous_const c
    · exact isOpen_lt c continuous_const
  let U (a : A) := ⋂ b : B, ⋂ q : ↥(D.tests b), V a q
  refine ⟨f,U,deg,fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun q => vo _ _,?_,?_⟩
  · intro a
    apply Set.mem_iInter.mpr
    intro b
    apply Set.mem_iInter.mpr
    intro q
    unfold V
    split
    · exact (eq _ _).1 ‹_›
    · exact (eq _ _).2 ‹_›
  · intro a z h b q u
    have m : z ∈ V a q := Set.mem_iInter.mp (Set.mem_iInter.mp h b) ⟨q,u⟩
    unfold V at m
    split at m
    · exact iff_of_true ‹_› m
    · exact iff_of_false ‹_› (not_lt_of_gt m)
#print axioms neighborhoods
end Morse7
end

end
/- End of QE7MorseTruth -/

/- Start of Extract7Tails -/
section

/-! A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

def exponent:ℝ:=13/8
def power (H:ℝ) (k:ℕ) := H * (k:ℝ)^exponent
def tail (H:ℝ) (k:ℕ) := Real.exp (-power H k)

theorem exponent_low : 1 ≤ exponent:=by norm_num [exponent]
theorem exponent_hi : exponent ≤ 2:=by norm_num [exponent]

theorem gain : (51/160:ℝ) ≤ (99/200:ℝ)^exponent := by
  apply le_of_pow_le_pow_left₀ (show 8≠0 by decide) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num),
    show exponent*((8:ℕ):ℝ)=((13:ℕ):ℝ) by norm_num [exponent],Real.rpow_natCast]
  norm_num

theorem wedge {x y z:ℝ} (nx:0≤x) (ny:0≤y) (nz:0≤z) (j:99/100*z≤x+y) :
    51/10*z^exponent ≤ 8*(x^exponent+y^exponent) := by
  have c:=(convexOn_rpow exponent_low).2 (show x∈Set.Ici (0:ℝ) from nx)
    (show y∈Set.Ici (0:ℝ) from ny) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at c
  have a:=Real.rpow_le_rpow (by positivity : (0:ℝ)≤99/200*z)
    (show 99/200*z≤1/2*x+1/2*y by linarith) (zero_le_one.trans exponent_low)
  rw [Real.mul_rpow (by norm_num) nz] at a
  have b:=mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg nz exponent)
  linarith only [a,b,c]

theorem slack {a b:ℕ} (h:1000 ≤ H) (m:1000≤k)
    (j:99/100*(k:ℝ)≤(a:ℝ)+b) :
    5*power H k + 13*(H+k) < 8*(power H a + power H b) := by
  have b₁:(1000:ℝ)≤k:=by exact_mod_cast m
  have b₂:=Real.self_le_rpow_of_one_le (show (1:ℝ)≤k by linarith) exponent_low
  have q:=wedge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) j
  have p:0≤H:=by linarith
  unfold power
  linarith only [mul_le_mul_of_nonneg_left b₂ p,mul_le_mul_of_nonneg_left q p,
    mul_le_mul_of_nonneg_left b₁ p,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k),h]

#print axioms slack
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}
def nx (i:Fin 3) : Fin 3 := i+1
def sx (i:Fin 3) : Fin 3 := i+2

def ratio (C A:Finset (M2.Row α)) (i:Fin 3) := side C i/side A i

theorem multiply (f:Fin 3→ℝ) (i:Fin 3) : f 0*f 1*f 2 = f i*f (nx i)*f (sx i) := by
  fin_cases i
  · rfl
  · change _ = f 1*f 2*f 0
    ring
  change _ = f 2*f 0*f 1
  ring

theorem three {x y z:ℝ} (b:Balanced t A) (ht:4≤t) (s:C⊆A)
    (a₀:side C i≤x*side A i)
    (a₁:side C (nx i)≤y*side A (nx i))
    (a₂:side C (sx i)≤z*side A (sx i)) :
    (count C/count A)^13 ≤ (x*y*z)^8 := by
  let f:=ratio C A
  have p (j):0 ≤ f j := div_nonneg (side_nn _ _) (side_nn _ _)
  have g:=b.subsets s f p (fun j=>le_of_eq (div_mul_cancel₀ _ (side_pos b.rows j).ne').symm)
  rw [multiply f i] at g
  have h₀:f i≤x := (div_le_iff₀ (side_pos b.rows _)).mpr a₀
  have h₁:f (nx i)≤y := (div_le_iff₀ (side_pos b.rows _)).mpr a₁
  have h₂:f (sx i)≤z := (div_le_iff₀ (side_pos b.rows _)).mpr a₂
  have l:f i*f (nx i)*f (sx i) ≤ x*y*z :=
    mul_le_mul (mul_le_mul h₀ h₁ (p _) ((p _).trans h₀)) h₂ (p _)
      (mul_nonneg ((p _).trans h₀) ((p _).trans h₁))
  have m:=g.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (p _) (p _)) (p _)) l _)
  apply le_of_pow_le_pow_left₀ (show t≠0 by omega) (by positivity)
  rw [←pow_mul,←pow_mul]
  refine le_trans ?_ (show (count C/count A)^((3*t+1)*4) ≤ _ from ?_)
  · exact pow_le_pow_of_le_one (div_nonneg (count_nn _) b.positive.le)
      ((div_le_one b.positive).mpr (count_le s)) (by omega)
  rw [pow_mul,show 8*t=2*t*4 by omega,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (div_nonneg (count_nn _) b.positive.le) _) m _

#print axioms three
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

theorem iron {a b:ℕ} {f e:ℝ} (h:1000≤H) (m:1000≤k)
    (j:99/100*(k:ℝ)≤(a:ℝ)+b)
    (cost:Real.exp (-H)≤ξ)
    (cut:ξ*f ≤ ((k:ℝ)+1)*e)
    (bound:e^13 ≤ (f*tail H a*tail H b)^8) :
    f ≤ tail H k := by
  by_contra! bad
  have pf:0<f:=(Real.exp_pos _).trans bad
  have pe:0<e:= by
    by_contra! le
    exact (not_lt_of_ge ((cut.trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) le)))) (mul_pos ((Real.exp_pos _).trans_le cost) pf)
  have low:Real.exp (-(H+k))*f ≤ e := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (k:ℝ))
    rw [←mul_assoc,←Real.exp_add,show (k:ℝ)+ -(H+k)= -H by ring]
    exact (mul_le_mul_of_nonneg_right cost pf.le).trans
      (cut.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (k:ℝ)]) pe.le))
  have gap: (tail H a*tail H b)^8 < Real.exp (-(H+k))^13 * tail H k^5 := by
    unfold tail
    rw [←Real.exp_add,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,
      ←Real.exp_add,Real.exp_lt_exp]
    push_cast
    linarith only [slack h m j]
  have top:=gap.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le bad.le _) (by positivity))
  have t:=mul_lt_mul_of_pos_left top (pow_pos pf 8)
  have l:=(pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le pf.le) low 13).trans bound
  rw [mul_pow] at l
  rw [mul_pow,mul_pow] at l
  rw [mul_pow] at t
  linarith only [t,l]

#print axioms iron
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

def width (k:ℕ):ℕ:=⌊99/100*(k:ℝ)⌋₊+1

theorem width_bounds (m:1000≤k) : 99/100*(k:ℝ) ≤ width k ∧
    (width k:ℝ)+1 ≤ 997/1000*(k:ℝ) ∧ width k<k := by
  have x:(1000:ℝ)≤k:=by exact_mod_cast m
  have e:(width k:ℝ)=⌊99/100*(k:ℝ)⌋₊+ (1:ℝ):=by simp [width]
  have u:=Nat.lt_floor_add_one (99/100*(k:ℝ))
  have v:=Nat.floor_le (show 0≤99/100*(k:ℝ) by positivity)
  refine ⟨by linarith,by linarith,?_⟩
  exact_mod_cast (show (width k:ℝ)<k by linarith)

theorem wedge_pair {x y:ℝ} (p:0≤x) (q:0≤y) (m:1000≤k)
    (a:997/1000*(k:ℝ)≤x+y) :
    ∃i∈range (width k+1),(i:ℝ)≤x ∧ ((width k-i:ℕ):ℝ)≤y := by
  by_cases b:(width k:ℝ)≤x
  · exact ⟨width k,mem_range.mpr (by omega),b,by simpa using q⟩
  let i:=⌊x⌋₊
  have u:=Nat.floor_le p
  have v:=Nat.lt_floor_add_one x
  have l:i<width k:=by exact_mod_cast (u.trans_lt (not_le.mp b))
  refine ⟨i,mem_range.mpr (by omega),u,?_⟩
  rw [Nat.cast_sub l.le]
  unfold i
  linarith only [v,a,(width_bounds m).2.1]

theorem pigeon {ρ:Type} {C:Finset ρ} {I:Finset ℕ} (ne:I.Nonempty)
    (p:ℕ→ρ→Prop) [∀i,DecidablePred (p i)] (cover:∀x∈C,∃i∈I,p i x) :
    ∃i∈I,count C ≤ count I * count (C.filter (p i)) := by
  let f:=fun i=>C.filter (p i)
  obtain ⟨i,h,b⟩:=I.exists_max_image (fun i=>(f i).card) ne
  have sub:C⊆I.biUnion f:=by
    intro x hx
    obtain ⟨j,hj,y⟩:=cover x hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,y⟩⟩
  have l:=((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum b)
  rw [sum_const,smul_eq_mul] at l
  refine ⟨i,h,?_⟩
  change (C.card:ℝ)≤ (I.card:ℝ)*((f i).card:ℝ)
  exact_mod_cast l

#print axioms pigeon
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

def top (B:Finset (M2.Row α)) (v:Fin 3→M2.Row α→ℝ) (i:Fin 3) (k:ℕ) :=
  part (B.filter fun e=>(k:ℝ) ≤ v i e) i

def high (B:Finset (M2.Row α)) (v:Fin 3→M2.Row α→ℝ) (i:Fin 3) (k:ℕ) :=
  B.filter fun e=> M2.slot e i∈top B v i k ∧ 997/1000*(k:ℝ)≤v i e

theorem split_rows (m:1000≤k)
    (nn:∀e∈B,∀i,0 ≤ v i e)
    (tri:∀e∈B,∀i,v i e ≤ v (nx i) e + v (sx i) e) (i:Fin 3) :
    ∃a b:ℕ,a<k ∧ b<k ∧ 99/100*(k:ℝ) ≤ (a:ℝ)+b ∧
      ∃C⊆B,count (high B v i k) ≤ ((k:ℝ)+1)*count C ∧
      part C i ⊆ top B v i k ∧
      part C (nx i) ⊆ top B v (nx i) a ∧
      part C (sx i) ⊆ top B v (sx i) b := by
  let p (a:ℕ) (e:M2.Row α) := (a:ℝ)≤v (nx i) e ∧ ((width k-a:ℕ):ℝ)≤v (sx i) e
  have cv:∀e∈high B v i k,∃a∈range (width k+1),p a e:=by
    intro e he
    obtain ⟨s,_,q⟩:=mem_filter.mp he
    exact wedge_pair (nn e s _) (nn e s _) m (q.trans (tri e s i))
  obtain ⟨a,ha,bd⟩:=pigeon ⟨0,mem_range.mpr (by omega)⟩ p cv
  let C:=(high B v i k).filter (p a)
  have la:=mem_range.mp ha
  obtain ⟨x,y,z⟩:=width_bounds m
  have sub:C⊆B:= (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨a,width k-a,by omega,by omega,?_,C,sub,bd.trans ?_,?_,?_,?_⟩
  · rw [Nat.cast_sub (by omega)]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (count_nn C)
    rw [count,card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr z.le) _
  · intro w hw
    obtain ⟨e,s,rfl⟩:=mem_image.mp hw
    exact (mem_filter.mp (mem_filter.mp s).1).2.1
  · exact image_mono _ (fun e s=>mem_filter.mpr ⟨sub s,(mem_filter.mp s).2.1⟩)
  exact image_mono _ (fun e s=>mem_filter.mpr ⟨sub s,(mem_filter.mp s).2.2⟩)

#print axioms split_rows
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

theorem induction (bal:Balanced t A) (ht:4≤t) (sub:B⊆A)
    (h:1000 ≤ H) (cost: Real.exp (-H) ≤ ξ)
    (nn:∀e∈B,∀i,0 ≤ v i e)
    (tri:∀e∈B,∀i,v i e ≤ v (nx i) e + v (sx i) e)
    (base:∀k:ℕ,k<1000→∀i,count (top B v i k)≤tail H k*side A i)
    (many:∀k:ℕ,1000≤k→∀i,ξ*(count (top B v i k)/side A i) * count A ≤ count (high B v i k)) :
    ∀k:ℕ,∀i,count (top B v i k)≤tail H k*side A i := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro i
    by_cases m:k<1000
    · exact base k m i
    have mk:=le_of_not_gt m
    obtain ⟨a,b,u,z,j,C,s,q,c₀,c₁,c₂⟩:=split_rows mk nn tri i
    rw [←div_le_iff₀ (side_pos bal.rows i)]
    refine iron h mk j cost (e:=count C/count A) ?_ ?_
    · rw [←mul_div_assoc ((k:ℝ)+1),le_div_iff₀ bal.positive]
      exact (many k mk i).trans q
    refine three (i:=i) bal ht (s.trans sub) ?_
      ((count_le c₁).trans (ih a u _)) ((count_le c₂).trans (ih b z _))
    rw [div_mul_cancel₀ _ (side_pos bal.rows i).ne']
    exact count_le c₀

#print axioms induction
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

def rowsAbove (B:Finset (M2.Row α)) (v:Fin 3→M2.Row α→ℝ) (i:Fin 3) (k:ℕ) :=
  B.filter fun e=>997/1000*(k:ℝ)≤v i e

def fiber (C:Finset (M2.Row α)) (i:Fin 3) (x:α) :=
  C.filter fun e=>M2.slot e i=x

theorem total (C:Finset (M2.Row α)) (i:Fin 3) (U:Finset α) :
    ∑x∈U,count (fiber C i x) = count (C.filter fun e=>M2.slot e i∈U) := by
  simp only [fiber,count,←Nat.cast_sum]
  exact_mod_cast sum_card_fiberwise_eq_card_filter _ _ (fun e=>M2.slot e i)

def Many (A B:Finset (M2.Row α)) (v:Fin 3→M2.Row α→ℝ) (ξ:ℝ) :=
  ∀k:ℕ,0<k→∀i,∀x∈top B v i k,
    ξ*count A/side A i ≤ count (fiber (rowsAbove B v i k) i x)

theorem aggregate (p:Many A B v ξ) (k:ℕ) (hk:1000≤k) (i:Fin 3) :
    ξ*(count (top B v i k)/side A i) * count A ≤ count (high B v i k) := by
  have q:=sum_le_sum (p k (by omega) i)
  rw [sum_const,nsmul_eq_mul,total] at q
  have e:(rowsAbove B v i k).filter (fun e=>M2.slot e i∈top B v i k)=high B v i k:=by
    ext e
    simp only [rowsAbove,high,mem_filter]
    tauto
  rw [e] at q
  exact le_trans (le_of_eq (by unfold count;ring)) q

theorem other (p:Packed C) (d:i≠j) {x:α}
    (h:∀e∈C,M2.slot e i=x) : count C ≤ side C j := by
  have s:part C i⊆{x}:=by
    intro w hw
    obtain ⟨e,g,rfl⟩:=mem_image.mp hw
    exact mem_singleton.mpr (h e g)
  have l:side C i≤1:=(count_le s).trans_eq (by simp [count])
  exact (p.bound d).trans (mul_le_of_le_one_left (side_nn _ _) l)

#print axioms aggregate
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

theorem endpoint (r:Rated t X A) (sub:B⊆A) (p:Many A B v ξ)
    (tri:∀e∈B,∀i,v i e ≤ v (nx i) e + v (sx i) e)
    (l:∀i,count (top B v i k)≤tail H k*side A i)
    (pk:0<k) (w:∃e∈B,∃i, 4*(k:ℝ)≤v i e) :
    ξ ≤ 2*tail H k*X^4 := by
  obtain ⟨e,he,i,wi⟩:=w
  let x:=M2.slot e i
  have hx:x∈top B v i (4*k):=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,by simpa using wi⟩,rfl⟩
  let C:=fiber (rowsAbove B v i (4*k)) i x
  have s:C⊆B:=(filter_subset _ _).trans (filter_subset _ _)
  let f (j:Fin 3):=C.filter fun z=>(k:ℝ)≤v j z
  have a (j:Fin 3) (d:i≠j) : count (f j) ≤ tail H k * side A j := by
    have g:f j⊆C:=filter_subset _ _
    have q:=other (r.best.pack.sub (g.trans (s.trans sub))) d (x:=x)
      (fun z hz=>(mem_filter.mp (g hz)).2)
    apply q.trans
    refine le_trans (count_le (image_mono _ ?_)) (l j)
    intro z hz
    exact mem_filter.mpr ⟨s (g hz),(mem_filter.mp hz).2⟩
  have g:C⊆f (nx i) ∪ f (sx i):=by
    intro z hz
    have b:=(mem_filter.mp (mem_filter.mp hz).1).2
    push_cast at b
    by_cases m:(k:ℝ) ≤ v (nx i) z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,by linarith [tri z (s hz) i]⟩)
  have c:count C ≤ count (f (nx i)) + count (f (sx i)):=by
    unfold count
    exact_mod_cast (card_le_card g).trans (card_union_le ..)
  have b:=c.trans (add_le_add (a _ (show i≠nx i by fin_cases i <;> decide))
    (a _ (show i≠sx i by fin_cases i <;> decide)))
  have d:ξ*count A≤count C * side A i:=(div_le_iff₀ (side_pos r.best.rows i)).mp
    (p (4*k) (by omega) i x hx)
  have nn:0 ≤ tail H k := (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ r.best.positive
  linarith only [d,mul_le_mul_of_nonneg_right b (side_nn A i),
    mul_le_mul_of_nonneg_left (r.product_bound i (nx i)) nn,
    mul_le_mul_of_nonneg_left (r.product_bound i (sx i)) nn]

#print axioms endpoint
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}
variable {x:α}

theorem removed (h:x∈part A i) :
    side (A \ fiber A i x) i + 1 ≤ side A i := by
  have sub : part (A \ fiber A i x) i ⊆ (part A i).erase x := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hn⟩ := mem_sdiff.mp he
    exact mem_erase.mpr ⟨fun eq=>hn (mem_filter.mpr ⟨ha,eq⟩),mem_image.mpr ⟨e,ha,rfl⟩⟩
  have u := (Nat.add_le_add_right (card_le_card sub) 1).trans_eq (card_erase_add_one h)
  unfold side count
  exact_mod_cast u

theorem at_least (b:Balanced t A) (h:x∈part A i) :
    count A ≤ 2*count (fiber A i x)*side A i := by
  let T := fiber A i x
  let B := A \ T
  have sub : T⊆A := filter_subset _ _
  have z : count B + count T = count A := by
    unfold count B
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have proj := b.one_projection (show B⊆A from sdiff_subset) i
  have siz : side B i+1 ≤ side A i := removed h
  have proj' := mul_le_mul_of_nonneg_right siz (sq_nonneg (count A))
  have j : count A^2 ≤ (count A ^2 - count B^2)*side A i := by
    linarith only [proj,proj']
  change count A ≤ 2*count T*side A i
  apply le_of_mul_le_mul_left _ b.positive
  rw [←sq]
  rw [show count B=count A-count T by linarith only [z]] at j
  linarith only [j,mul_nonneg (sq_nonneg (count T)) (side_nn A i)]

theorem dense_fiber (r:Rated t X A) (big:24*X^4 ≤ count (sites A))
    (h:x∈part A i) (exc:count (fiber A i x) ≤ count (fiber B i x)+2) :
    count A/(4*side A i) ≤ count (fiber B i x) := by
  have q:=at_least r.best h
  have s:=side_pos r.best.rows i
  have l:8*side A i ≤ count A:=by
    apply le_of_mul_le_mul_left _ (show 0<X^4 from pow_pos (zero_lt_one.trans_le r.unit) _)
    linarith only [r.relative i,mul_le_mul_of_nonneg_right big s.le]
  rw [div_le_iff₀ (by positivity)]
  linarith only [q,l,mul_le_mul_of_nonneg_right exc s.le]

#print axioms dense_fiber
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

def density : ℝ := 1/2^60

theorem ratio_cost {z e:ℝ} (p:0<z) (l:z≤1) (h:z≤3*e)
    (g:e^13 ≤ (4*z*(4*z)*1)^8) : density ≤ z := by
  have a:=pow_le_pow_left₀ p.le h 13
  rw [mul_pow] at a
  have b:=a.trans (mul_le_mul_of_nonneg_left g (by norm_num))
  have b':(1:ℝ) ≤ (3^13*16^8)*z^3 := by
    apply le_of_mul_le_mul_left _ (pow_pos p 13)
    linarith only [b]
  have c:=b'.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one p.le l (by decide : 3≠0)) (by norm_num))
  unfold density
  linarith only [c]

theorem sparse_role (r:Rated t X A) (big:24*X^4 ≤ count (sites A))
    (s:C⊆A)
    (exc:∀x∈part C i,count (fiber A i x) ≤ count (fiber B i x)+2) :
    side C i ≤ (4*(count B/count A))*side A i := by
  have g:=sum_le_sum (s:=part C i) (fun x h=>dense_fiber r big (image_mono _ s h) (exc x h))
  rw [sum_const,nsmul_eq_mul,total] at g
  have a:side C i * (count A/(4*side A i)) ≤ count B := g.trans (count_le (filter_subset _ _))
  have p:=r.best.positive
  have m:=side_pos r.best.rows i
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at a
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [a]

theorem minority (r:Rated t X A) (ht:4≤t) (big:24*X^4 ≤ count (sites A))
    (ne:B.Nonempty) (s:B⊆A) (q:C⊆B) (h:count B≤3*count C)
    (exc:∀j,j=i ∨ j=nx i→∀x∈part C j,count (fiber A j x) ≤ count (fiber B j x)+2) :
    density * count A ≤ count B := by
  have p:=r.best.positive
  rw [←le_div_iff₀ p]
  apply ratio_cost (div_pos (count_pos ne) p) ((div_le_one p).mpr (count_le s)) (e:=count C/count A)
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right h p.le
  have z:=q.trans s
  refine three (i:=i) r.best ht z (sparse_role r big z (exc i (Or.inl rfl)))
    (sparse_role r big z (exc _ (Or.inr rfl))) ?_
  simpa using side_mono z (sx i)

#print axioms minority
end Tails7
end Panel5.Block7

/- A three-way projection tail on the single selected block. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Tails7
variable {H ξ β D:ℝ} {k N:ℕ}
set_option linter.unusedSectionVars false

variable {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j l:Fin 3} {t:ℕ} {X:ℝ}    {v:Fin 3→M2.Row α→ℝ}

def live (A:Finset (M2.Row α)) (nz:Fin 3→M2.Row α→Prop) :=
  A.filter fun e=>∃i,nz i e

def Selective (A:Finset (M2.Row α)) (nz:Fin 3→M2.Row α→Prop) :=
  ∀i x,(∃e∈A, M2.slot e i=x ∧ nz i e) →
    ∀C⊆A,(∀e∈C,M2.slot e i=x ∧ ¬ nz i e) → C.card≤2

theorem crowd {nz:Fin 3→M2.Row α→Prop} (r:Rated t X A)
    (ht:4≤t) (big:24*X^4 ≤ count (sites A))
    (ne:∃e∈A,∃i,nz i e)
    (twin:∀e∈A,(∃i,nz i e)→∃i,nz i e ∧ nz (nx i) e)
    (locality:Selective A nz) :
    density * count A ≤ count (live A nz) := by
  let B:=live A nz
  have s:B⊆A:=filter_subset _ _
  have p:B.Nonempty:=by
    obtain ⟨e,he,k⟩:=ne
    exact ⟨e,mem_filter.mpr ⟨he,k⟩⟩
  let P (i:Fin 3) (e:M2.Row α):=nz i e ∧ nz (nx i) e
  let C (i:Fin 3):=B.filter (P i)
  have cv:B⊆(C 0 ∪ C 1) ∪ C 2:=by
    intro e he
    obtain ⟨i,hs⟩:=twin e (s he) (mem_filter.mp he).2
    have a:e∈C i:=mem_filter.mpr ⟨he,hs⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ a)
    · exact mem_union_left _ (mem_union_right _ a)
    exact mem_union_right _ a
  obtain ⟨i,_,m⟩:=univ.exists_max_image (fun i=>(C i).card) (univ_nonempty)
  have h:count B ≤ 3*count (C i):=by
    have b:=((card_le_card cv).trans
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)))
    have a:B.card ≤ 3*(C i).card:=by
      have h0:=m 0 (mem_univ _)
      have h1:=m 1 (mem_univ _)
      have h2:=m 2 (mem_univ _)
      omega
    unfold count
    exact_mod_cast a
  refine minority (i:=i) r ht big p s (filter_subset _ _) h ?_
  intro j ij x hx
  obtain ⟨e,he,eq⟩:=mem_image.mp hx
  have nv:nz j e:=by
    obtain ⟨_,a,b⟩:=mem_filter.mp he
    rcases ij with rfl|rfl
    · exact a
    exact b
  let D:=fiber A j x \ fiber B j x
  have u:fiber B j x ⊆ fiber A j x:=filter_subset_filter _ s
  have q:D.card≤2:=by
    apply locality j x ⟨e,s (mem_filter.mp he).1,eq,nv⟩ D
      (sdiff_subset.trans (filter_subset _ _))
    intro f hf
    obtain ⟨a,b⟩:=mem_sdiff.mp hf
    obtain ⟨fa,fj⟩:=mem_filter.mp a
    exact ⟨fj,fun z=>b (mem_filter.mpr ⟨mem_filter.mpr ⟨fa,j,z⟩,fj⟩)⟩
  have y:(fiber A j x).card≤(fiber B j x).card+2:=by
    have z:D.card+(fiber B j x).card=(fiber A j x).card:=card_sdiff_add_card_eq_card u
    omega
  unfold count
  exact_mod_cast y

#print axioms crowd
end Tails7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
end
end
end
/- End of Extract7Tails -/

/- Start of QE7TameRank -/
section

/-! Distinct observed patterns provide linearly independent coefficient vectors, even when the parameter map has repeated rows. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
variable {A I J : Type} {B : Law A} {r d : ℕ} {s : Finset (A → ℂ)}

lemma tests_independent [Fintype I] [Fintype J] (c : I → J → ℂ) (f : I → J → ℂ) (w : I → ℕ)
    (nz : ∀ i, (∑ j, c i j * f i j) ≠ 0)
    (z : ∀ i l, i ≠ l → w i ≤ w l → (∑ j, c l j * f i j) = 0) :
    LinearIndependent ℂ c := by
  rw [Fintype.linearIndependent_iff]
  intro g h k
  by_contra nk
  let t := univ.filter fun i => g i ≠ 0
  obtain ⟨i,m,lo⟩ := exists_min_image t w ⟨k,mem_filter.mpr ⟨mem_univ _,nk⟩⟩
  have u := congrArg (fun q : J → ℂ => ∑ j, q j * f i j) h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,zero_mul,sum_const_zero,
    sum_mul,mul_assoc] at u
  rw [sum_comm] at u
  simp only [←mul_sum] at u
  rw [sum_eq_single i] at u
  · exact (mul_ne_zero (mem_filter.mp m).2 (nz _)) u
  · intro l ml ne
    by_cases e : g l = 0
    · rw [e,zero_mul]
    rw [z i l (Ne.symm ne) (lo l (mem_filter.mpr ⟨ml,e⟩)),mul_zero]
  · exact fun e => False.elim (e (mem_univ _))

theorem Tame.rank [Fintype I] (t : Tame B r) (tests : ∀ f ∈ s, B.ok d f)
    (x : I → A) (inj : Function.Injective (fun i => occur s (x i))) :
    Fintype.card I ≤ (s.card*d+1)^r := by
  obtain ⟨J,w,v,k,b⟩ := t (s.card*d)
  have prod (i : I) := B.raise (B.prod (occur s (x i)) id
    (fun f h => tests _ (mem_filter.mp h).1))
    (Nat.mul_le_mul_right _ (card_filter_le ..))
  choose c e using fun i => b _ (prod i)
  have eq (i l : I) : (∑ j, c l j * v j (x i)) ≠ 0 ↔ occur s (x l) ⊆ occur s (x i) := by
    rw [←e l (x i),prod_ne_zero_iff]
    exact ⟨fun g a m => mem_filter.mpr ⟨(mem_filter.mp m).1,g a m⟩,fun g a m => (mem_filter.mp (g m)).2⟩
  have ind : LinearIndependent ℂ c := by
    refine tests_independent c (fun i j => v j (x i)) (fun i => (occur s (x i)).card)
      (fun i => (eq i i).mpr (Finset.Subset.refl _)) ?_
    intro i l ne le
    by_contra nz
    exact ne (inj (eq_of_subset_of_card_le ((eq i l).mp nz) le).symm)
  exact ind.fintype_card_le_finrank.trans (by simpa using k)
#print axioms Tame.rank
end QE7
end

end
/- End of QE7TameRank -/

/- Start of Vel7Modes -/
section



/-! Install the two-role occupancy result on the sparse jet branch and on
the auxiliary labels of a coded packet. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.Occ.Velocity7
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber Packets
variable {F X Y Z : Type} [Lean.Grind.Field F] {S : RealSlice F}
  {H : X → Y → Z → Prop} {R : Realization F H} {n h d e k U : Nat}

private theorem sparse_row_cap (table : Table R S n) (dense : Dense H h)
    (occ : Occup R.q d U)
    {x : X}
    (cover : ∃ f, Plane d f ∧ (∃ z, f z ≠ 0) ∧ ∀ y z, H x y z → f (R.q y) = 0) :
    h ≤ U := by
  obtain ⟨f,fd,fn,hit⟩ := cover
  obtain ⟨code,injective⟩ := occ.tight f fd fn
  have row : AtMost (fun t : Y × Z => H x t.1 t.2) U := by
    refine ⟨fun t => code ⟨t.val.1,hit _ _ t.property⟩,?_⟩
    intro y z eq
    have ey : y.val.1 = z.val.1 := congrArg Subtype.val (injective eq)
    have ez : y.val.2 = z.val.2 := by
      apply table.lat.z y.property
      simpa only [ey] using z.property
    exact Subtype.ext (Prod.ext ey ez)
  obtain ⟨l,distinct,entries,count⟩ := dense x
  exact (by simpa only [Nat.mul_one] using count : h ≤ l.length).trans
    (row.list l distinct entries)

def velocityExponent : Nat := 2^20

theorem velocity_cost_of_real {v : Nat} (positive : 0 < n)
    (K : ℝ) (entries_cap : AtMost (entries H) v)
    (power : (v:ℝ) ≤ K*(n:ℝ)^(2-eta)) :
    Cost H n velocityExponent ⌈K⌉₊ := by
  let N := (n:ℝ)
  let C := (⌈K⌉₊:ℝ)
  let T := velocityExponent
  have hn : 0 < N := by
    change (0:ℝ) < (n:ℝ)
    exact_mod_cast positive
  have budget : (v:ℝ) ≤ C*N^(2-eta) :=
    power.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.rpow_nonneg hn.le _))
  have expEq : (2-eta)*(T:ℝ) = 2*(T:ℝ)-1 := by
    norm_num [T,velocityExponent,eta]
  have first : (N^(2-eta))^T = N^(2*(T:ℝ)-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, expEq]
  have last : N^(2*(T:ℝ)-1)*N = (N^2)^T := by
    calc
      _ = N^(2*(T:ℝ)-1)*N^(1:ℝ) := by rw [Real.rpow_one]
      _ = N^(2*(T:ℝ)) := by rw [← Real.rpow_add hn, sub_add_cancel]
      _ = _ := by
        rw [show (2:ℝ)*(T:ℝ) = ((2*T:Nat):ℝ) by norm_num, Real.rpow_natCast, pow_mul]
  refine ⟨v,entries_cap,?_⟩
  have real : (v:ℝ)^T*N ≤ C^T*(N^2)^T := by
    calc
      _ ≤ (C*N^(2-eta))^T*N :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) budget _) hn.le
      _ = C^T*(N^(2*(T:ℝ)-1)*N) := by rw [mul_pow,first,mul_assoc]
      _ = _ := by rw [last]
  exact (Nat.cast_le (α:=ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_pow] using real)

theorem sparse_mode_cost (table : Table R S n) (dense : Dense H h)
    (density : (n:ℝ)^(1-eta) ≤ (h:ℝ)) (K : ℝ) (nonneg : 0 ≤ K)
    (occ : Occup R.q d U) (cap : (U:ℝ) ≤ K*(n:ℝ)^occupancyFloor)
    (covered : ∀ x, (∃ y z, H x y z) →
      ∃ f, Plane d f ∧ (∃ z, f z ≠ 0) ∧ ∀ y z, H x y z → f (R.q y) = 0) :
    Cost H n velocityExponent ⌈K⌉₊ := by
  by_cases some : ∃ x y z, H x y z
  · obtain ⟨x,y,z,e⟩ := some
    have row_cap := sparse_row_cap table dense occ (covered x ⟨y,z,e⟩)
    let N := (n:ℝ)
    have hn : 0 < N := by
      change (0:ℝ) < (n:ℝ)
      exact_mod_cast table.pos
    have one : 1 ≤ N := by
      change (1:ℝ) ≤ (n:ℝ)
      exact_mod_cast Nat.succ_le_of_lt table.pos
    have below : N^(1-eta) ≤ K*N^occupancyFloor :=
      density.trans ((Nat.cast_le.mpr row_cap).trans cap)
    have dividing : N^(1-eta-occupancyFloor) ≤ K := by
      apply le_of_mul_le_mul_right (a := N^occupancyFloor) _ (Real.rpow_pos_of_pos hn _)
      rwa [← Real.rpow_add hn, sub_add_cancel]
    have exp_le : eta ≤ 1-eta-occupancyFloor := by norm_num [eta,occupancyFloor]
    have priced : N^eta ≤ K := (Real.rpow_le_rpow_of_exponent_le one exp_le).trans dividing
    have rate : ((n^2:Nat):ℝ) ≤ K*N^(2-eta) := by
      have equiv : N^eta*N^(2-eta) = N^2 := by
        rw [← Real.rpow_add hn, add_sub_cancel,
          show (2:ℝ) = (2:Nat) by norm_num, Real.rpow_natCast]
      calc
        _ = N^eta*N^(2-eta) := by rw [equiv]; norm_num [N]
        _ ≤ _ := mul_le_mul_of_nonneg_right priced (Real.rpow_nonneg hn.le _)
    exact velocity_cost_of_real table.pos K
      (latinAll table.xs.some table.ys.some table.lat) rate
  · have empty : AtMost (entries H) 0 := by
      refine ⟨fun p => False.elim (some ⟨p.val.1,p.val.2.1,p.val.2.2,p.property⟩),?_⟩
      intro p _ _
      exact False.elim (some ⟨p.val.1,p.val.2.1,p.val.2.2,p.property⟩)
    exact velocity_cost_of_real table.pos K empty
      (by simpa only [Nat.cast_zero] using
        mul_nonneg nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (2-eta)))

theorem coded_auxiliary_occupancy (table : Table R S n) (busy : Busy H h)
    (density : (n:ℝ)^(1-eta) ≤ (h:ℝ))
    {aux : X → Pt F} (move : Sends (swapH (rotH H)) aux R.r d e) (le : e ≤ k)
    (left : Occup R.q k U) (right : Occup R.r k U)
    (K : ℝ) (cap : (U:ℝ) ≤ K*(n:ℝ)^occupancyFloor) :
    ∃ W : Nat, (W:ℝ) ≤ 2*K*(n:ℝ)^(1/2-18*eta) ∧
      Occup aux d W ∧ Occup R.q k W ∧ Occup R.r k W := by
  let N := (n:ℝ)
  let p := ⌈N^eta⌉₊
  have hn : 0 < N := by
    change (0:ℝ) < (n:ℝ)
    exact_mod_cast table.pos
  have one : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast Nat.succ_le_of_lt table.pos
  have p_low : N^eta ≤ (p:ℝ) := Nat.le_ceil _
  have pow_ge : 1 ≤ N^eta := Real.one_le_rpow one (by norm_num [eta])
  have ppos : 1 ≤ p := by
    exact_mod_cast (pow_ge.trans p_low)
  have p_hi : (p:ℝ) ≤ 2*N^eta := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le eta)
    linarith
  have hn_mul : n ≤ h*p := by
    have scale : N^(1-eta)*N^eta = N := by
      rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
    have bd : (n:ℝ) ≤ (h:ℝ)*(p:ℝ) := by
      rw [show (n:ℝ) = N from rfl, ← scale]
      exact mul_le_mul density p_low (Real.rpow_nonneg hn.le _) (Nat.cast_nonneg _)
    exact_mod_cast bd
  have auxCap := oneHop (H:=swapH (rotH H)) table.lat.rot.swap
    (Classical.choice table.ys) busy.1.swap move (right.down le le_rfl) table.pos hn_mul
  have incl : U ≤ U*p := by simpa using Nat.mul_le_mul_left U ppos
  refine ⟨U*p,?_,auxCap,left.down le_rfl incl,right.down le_rfl incl⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (K*N^occupancyFloor)*(2*N^eta) := mul_le_mul cap p_hi (Nat.cast_nonneg _)
      ((Nat.cast_nonneg (α:=ℝ) U).trans cap)
    _ = 2*K*(N^occupancyFloor*N^eta) := by ring
    _ = _ := by
      rw [← Real.rpow_add hn, show occupancyFloor+eta = 1/2-18*eta by
        unfold occupancyFloor; ring]

#print axioms sparse_mode_cost
#print axioms coded_auxiliary_occupancy
end UnitCircleNetwork.Occ.Velocity7

end
end
/- End of Vel7Modes -/

/- Start of Chord7BalancedMove -/
section

/-! Every combinatorial assignment respecting the strict signs of F
is realizable by a degree-three adjustment within prescribed open sets. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

lemma assigned_ne {d : Bool} {x : ℝ} (h : assigned d x) : x ≠ 0 := by
  cases d
  · exact ne_of_lt h
  · exact ne_of_gt h

lemma level_point (F : Cut k) (hf : F ≠ 0) (x : Room k) (V : Set (Room k))
    (v : IsOpen V) (hx : x ∈ V) (d : Bool) (hd : allowed d (aeval x F)) :
    ∃ c : ℝ, 0 < c ∧ ∀ e, 0 < e → e < c →
      ∃ y ∈ V, assigned d (aeval y (adjust F e)) := by
  by_cases q : aeval x F = 0
  · obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp v x hx
    obtain ⟨c,hc,move⟩ := zero_ball F hf x q hr
    refine ⟨c,hc,?_⟩
    intro e he m
    obtain ⟨y,hy,b⟩ := move e he m d
    exact ⟨y,sub hy,b⟩
  refine ⟨(aeval x F)^2,sq_pos_of_ne_zero q,?_⟩
  intro e _ m
  refine ⟨x,hx,?_⟩
  rw [adjust_eval]
  cases d
  · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hd q) (sub_pos.mpr m)
  exact mul_pos (lt_of_le_of_ne hd (Ne.symm q)) (sub_pos.mpr m)

lemma common_level (s : Finset A) (c : A → ℝ) (h : ∀ a, 0 < c a)
    (b : ℝ) (hb : 0 < b) : ∃ e, 0 < e ∧ e < b ∧ ∀ a ∈ s, e < c a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b/2,by linarith,by linarith,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨e,p,eb,w⟩ := ih
    refine ⟨min e (c a/2),lt_min p (half_pos (h a)),
      (min_le_left _ _).trans_lt eb,?_⟩
    intro t u
    rcases mem_insert.mp u with rfl|m
    · exact (min_le_right _ _).trans_lt (half_lt_self (h t))
    exact (min_le_left _ _).trans_lt (w t m)

theorem realize [Fintype A] (F : Cut k) (hf : F ≠ 0) (x : A → Room k)
    (V : A → Set (Room k)) (v : ∀ a, IsOpen (V a)) (hx : ∀ a, x a ∈ V a)
    (d : A → Bool) (hd : ∀ a, allowed (d a) (aeval (x a) F)) :
    ∃ (G : Cut k) (y : A → Room k), G ≠ 0 ∧ G.totalDegree ≤ 3*F.totalDegree ∧
      ∀ a, y a ∈ V a ∧ assigned (d a) (aeval (y a) G) := by
  choose c hc level using fun a => level_point F hf (x a) (V a) (v a) (hx a) (d a) (hd a)
  obtain ⟨w,_,hw⟩ := ball_point F hf 0 one_pos
  obtain ⟨e,he,ew,m⟩ := common_level univ c hc _ (sq_pos_of_ne_zero hw)
  choose y mem which using fun a => level a e he (m a (mem_univ _))
  refine ⟨adjust F e,y,?_,adjust_cap F e,fun a => ⟨mem a,which a⟩⟩
  have nz : aeval w (adjust F e) ≠ 0 := by
    rw [adjust_eval]
    exact mul_ne_zero hw (sub_pos.mpr ew).ne'
  intro hzero
  exact nz (by rw [hzero,map_zero])

#print axioms realize
end Chord7.Flexible

end
end
/- End of Chord7BalancedMove -/

/- Start of Local7Frequency -/
section

/-! A dependent product puts several different finite witness families on one common sample space. Combining three vertices costs exactly a factor of three. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [Fintype α]
lemma marginal (J : α → Type) [∀ i, Fintype (J i)] (i : α) (s : J i → ℕ)
    (ratio : Fintype.card (J i) ≤ C * ∑ j, s j) :
    Fintype.card (∀ k, J k) ≤ C * ∑ y : (∀ k, J k), s (y i) := by
  let I := ∀ k : {k // k ≠ i}, J k
  let e : (∀ k, J k) ≃ J i × I := Equiv.piSplitAt i J
  rw [Fintype.card_congr e,Fintype.card_prod]
  rw [Fintype.sum_equiv e _ (fun v => s v.1) (by intro; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,smul_eq_mul,←mul_sum]
  exact (Nat.mul_le_mul_right (Fintype.card I) ratio).trans_eq (by ac_rfl)

lemma common_family [Nonempty α] {f : α → P → ℕ} (hf : ∀ i, Dominated P (f i) B C)
    {u : P → ℕ} (h : ∀ p, ∃ i, u p ≤ f i p) :
    Dominated P u B (Fintype.card α * C) := by
  unfold Dominated at hf
  choose J FJ y pos small cover using hf
  letI : ∀ i, Nonempty (J i) := fun i => Fintype.card_pos_iff.mp (pos i)
  let f₀ := fun z : α × ((i : α) → J i) => y z.1 (z.2 z.1)
  refine ⟨_,inferInstance,f₀,Fintype.card_pos,fun z => small _ _,?_⟩
  intro p
  obtain ⟨i,m⟩ := h p
  have v := cover i p
  rw [card_filter] at v
  have aux := marginal (C:=C) J i (fun j => if f i p ≤ poleAt p.val (y i j) then 1 else 0) v
  have aux' : Fintype.card (∀ k, J k) ≤ C * (univ.filter
      (fun z : (∀ k, J k) => f i p ≤ poleAt p.val (y i (z i)))).card := by
    rw [card_filter]
    exact aux
  rw [Fintype.card_prod,Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ (aux'.trans (Nat.mul_le_mul_left _ ?_))
  apply card_le_card_of_injOn (fun z => (i,z))
  · intro z l
    exact mem_filter.mpr ⟨mem_univ _,m.trans (mem_filter.mp l).2⟩
  exact fun _ _ _ _ e => congrArg Prod.snd e

lemma dominated_sup {s : Finset ι} (ne : s.Nonempty) {f : ι → P → ℕ}
    (hf : ∀ i ∈ s, Dominated P (f i) B C) :
    Dominated P (fun p => s.sup (fun i => f i p)) B (s.card * C) := by
  letI : Nonempty s := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  rw [←Fintype.card_coe]
  apply common_family (f:=fun i : s => f i.val) (fun i => hf _ i.property)
  intro p
  obtain ⟨i,m,e⟩ := exists_mem_eq_sup s ne (fun i => f i p)
  exact ⟨⟨i,m⟩,e.le⟩
#print axioms dominated_sup
end Panel5.Block7.Places7
end

end
/- End of Local7Frequency -/

/- Start of Local7Valuation -/
section

/-! Elementary estimates for the nonnegative pole cost. The integer order is never required to be onto. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable {p : Spot F} {x y : F} {a b : ℕ}

@[simp] lemma pole_zero (p : Spot F) : poleAt p 0 = 0 := by simp [poleAt,debt]
@[simp] lemma pole_one (p : Spot F) : poleAt p 1 = 0 := by simp [poleAt,debt,pole]

lemma at_le (p : Spot F) (x : F) (a : ℕ) :
    poleAt p x ≤ a ↔ At (ordAt p) x (-(a:ℤ)) := by
  refine ⟨?_,debt_of_at _ _⟩
  intro h
  rcases debt_at (ordAt p) x with e|e
  · exact .inl e
  change -(poleAt p x:ℤ) ≤ _ at e
  exact .inr (by omega)

lemma add_le (e : poleAt p x ≤ a) (f : poleAt p y ≤ a) : poleAt p (x+y) ≤ a :=
  (at_le ..).mpr (((at_le ..).mp e).add ((at_le ..).mp f))

lemma sub_le (e : poleAt p x ≤ a) (f : poleAt p y ≤ a) : poleAt p (x-y) ≤ a :=
  (at_le ..).mpr (((at_le ..).mp e).sub ((at_le ..).mp f))

lemma mul_le (e : poleAt p x ≤ a) (f : poleAt p y ≤ b) : poleAt p (x*y) ≤ a+b := by
  rw [at_le,Nat.cast_add,neg_add]
  exact ((at_le ..).mp e).mul ((at_le ..).mp f)

lemma total_le {f : α → F} (s : Finset α) (v : ∀ i ∈ s, poleAt p (f i) ≤ a) :
    poleAt p (∑ i ∈ s, f i) ≤ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h]
    exact add_le (v i (mem_insert_self ..)) (ih fun j u => v j (mem_insert_of_mem u))

lemma order_of_pos (e : 0 < poleAt p x) :
    x ≠ 0 ∧ (ordAt p).ord x = -(poleAt p x:ℤ) := by
  have n : x ≠ 0 := fun h => by simp [h] at e
  refine ⟨n,?_⟩
  simp only [poleAt,debt,if_neg n,pole] at e ⊢
  omega

lemma inverse_ord (p : Spot F) (h : x ≠ 0) : (ordAt p).ord x⁻¹ = -(ordAt p).ord x := by
  have u := (ordAt p).prod x x⁻¹ h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h,Place.one] at u
  omega

lemma pole_pow (p : Spot F) (x : F) (k : ℕ) : poleAt p (x^k) = k * poleAt p x := by
  by_cases m : x = 0
  · subst x
    cases k <;> simp
  have val : (ordAt p).ord (x^k) = k * (ordAt p).ord x := by
    induction k with
    | zero => simp [Place.one]
    | succ k ih => rw [pow_succ,Place.prod _ _ _ (pow_ne_zero _ m) m,ih,Nat.cast_succ,add_mul,one_mul]
  simp only [poleAt,debt,if_neg m,if_neg (pow_ne_zero k m),pole,val,← mul_neg]
  by_cases s : 0 ≤ -(ordAt p).ord x
  · apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) s),
      Nat.cast_mul,Int.toNat_of_nonneg s]
  rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (le_of_not_ge s)),
    Int.toNat_of_nonpos (le_of_not_ge s),mul_zero]
#print axioms pole_pow
end Panel5.Block7.Places7
end

end
/- End of Local7Valuation -/

/- Start of Chord7JetRecovery -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

variable [CharZero K]

theorem tangent_pin (l : Lift Q p D a x s) (hn : n+1 < s) (i : U) (hi : i ∈ D) :
    p (tangent x n) i = if n = 0 then (a i : K) else 0 := by
  simp only [tangent, map_nsmul, Pi.smul_apply, l.pin _ hn i hi]
  by_cases e : n = 0 <;> simp [e]

theorem compare (h : Chart Q p D) (l : Lift Q p D a x s)
    (e : ∀ n < s, linearPart Q x y n = 0)
    (u : ∀ n < s, ∀ i ∈ D, p (y n) i = if n = 0 then (a i : K) else 0) :
    ∀ n, n+1 < s → y n = tangent x n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lt
    refine sameAt h l.zero (fun i hi => ih i hi (by omega)) ?_ ?_
    · rw [e _ (by omega), derivative, l.valid _ lt, smul_zero]
    intro i hi
    rw [u n (by omega) i hi,tangent_pin l lt i hi]

theorem linear_congr (h : ∀ i ≤ n, x i = z i) :
    linearPart Q x y n = linearPart Q z y n := by
  unfold linearPart convolution
  congr 2
  · exact sum_congr rfl fun i _ => congrArg _ (h _ (Nat.sub_le _ _))
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem error_congr (h : ∀ i ≤ n, x i = z i) :
    error Q x n = error Q z n := by
  unfold error convolution
  rw [h n le_rfl]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),h _ (Nat.sub_le _ _)]

theorem recover (h : Chart Q p D) (l : Stall Q p D a x s)
    (e : ∀ n < s, linearPart Q x y n = 0)
    (u : ∀ n < s, ∀ i ∈ D, p (y n) i = if n = 0 then (a i : K) else 0) : False := by
  have two := l.two
  have nz : (s:K) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  let z : ℕ → V := fun n => if n=s then (s:K)⁻¹ • y (s-1) else x n
  have old : ∀ i < s, z i = x i := fun i hi => if_neg hi.ne
  have eq : ∀ i < s, tangent z i = y i := by
    intro i hi
    change i < s at hi
    by_cases e' : i+1 = s
    · simp only [tangent, z, e', if_true, show s-1=i by omega, ← Nat.cast_smul_eq_nsmul K,
        smul_inv_smul₀ nz]
    rw [compare h l.toLift e u i (by omega)]
    unfold tangent
    rw [old _ (by omega)]
  apply l.fail
  refine ⟨z,(old _ (by omega)).trans l.zero,?_,?_⟩
  · intro n hn
    by_cases a' : n < s
    · rw [error_congr (z:=x) (fun i hi => old i (hi.trans_lt a')),l.valid n a']
    have ena : n=s := by omega
    subst n
    have ef : linearPart Q z (tangent z) (s-1) = 0 := by
      rw [linear_congr (z:=x) (fun i hi => old i (by omega))]
      have lt : ∀ i ≤ s-1, tangent z i = y i := fun i hi =>
        eq i (by omega)
      obtain ⟨a₁,a₂⟩ := ShiftEq (Q:=Q) (y:=tangent z) (z:=y) (n:=s-1) l.zero
        (fun i hi => lt i hi.le)
      unfold linearPart
      rw [a₁,a₂,lt _ le_rfl]
      exact e _ (by omega)
    rw [derivative, show s-1+1=s by omega, ← Nat.cast_smul_eq_nsmul K] at ef
    exact (smul_eq_zero.mp ef).resolve_left nz
  intro n hn i hi
  by_cases a' : n < s
  · rw [old n a',l.pin _ a' i hi]
  have ena : n=s := by omega
  subst n
  simp only [z, if_true, map_smul, Pi.smul_apply, u (s-1) (by omega) i hi,
    if_neg (show s-1≠0 by omega), if_neg (show s≠1 by omega), smul_zero]

#print axioms recover
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRecovery -/

/- Start of Chord7RichFixed -/
section

/-! A constant-positive column is witnessed by a single parent in a class.
Rows that are components of this parent are charged separately. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}

variable [Fintype A] [Fintype B]

def bucket (c : A → K) (t : K) : Finset A := univ.filter fun a => c a = t

def varying (Q P : A → B → Prop) (c : A → K) (a : A) (b : B) :=
  Q a b ∧ c a ∈ changes c (fun u => P u b)

def fixed (Q P : A → B → Prop) (c : A → K) (a : A) (b : B) :=
  Q a b ∧ c a ∉ changes c (fun u => P u b)

def Exceptions (Q P : A → B → Prop) (L : ℕ) :=
  ∀ r, ∃ E : Finset A, E.card ≤ L ∧ ∀ a, a ∉ E → shared Q P a r ≤ L

lemma by_class (c : A → K) (f : A → ℕ) :
    (∑ t ∈ names c, ∑ a ∈ bucket c t, f a) = ∑ a, f a :=
  sum_fiberwise_of_maps_to (g:=c) (fun _ m => mem_image_of_mem _ m) _

lemma total_size (c : A → K) :
    (∑ t ∈ names c, (bucket c t).card) = Fintype.card A := by
  simpa using by_class c (fun _ => 1)

lemma split_hits (Q P : A → B → Prop) (c : A → K) :
    hits Q univ = hits (fixed Q P c) univ + hits (varying Q P c) univ := by
  unfold hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold row
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : c a ∈ changes c (fun u => P u b) <;> simp [h, fixed, varying]

lemma fixed_class (sub : ∀ a b, Q a b → P a b) (ef : Exceptions Q P L)
    (nb : Fintype.card B ≤ n) (t : K) (m : t ∈ names c) :
    hits (fixed Q P c) (bucket c t) ≤ (bucket c t).card * L + n*L := by
  obtain ⟨r,_,e⟩ := mem_image.mp m
  obtain ⟨E,card,few⟩ := ef r
  have charge (a : A) (u : a ∈ bucket c t) :
      row (fixed Q P c) a ≤ L + (if a ∈ E then n else 0) := by
    by_cases h : a ∈ E
    · rw [if_pos h]
      exact (row_le _ _).trans (nb.trans (Nat.le_add_left ..))
    rw [if_neg h,add_zero]
    apply le_trans _ (few a h)
    exact card_le_card (by
      intro b j
      obtain ⟨_,q,no⟩ := mem_filter.mp j
      refine mem_filter.mpr ⟨mem_univ _,q,?_⟩
      by_contra y
      exact no (changing.mpr ⟨⟨r,e.trans (mem_filter.mp u).2.symm,y⟩,a,rfl,sub a b q⟩))
  refine (sum_le_sum charge).trans ?_
  rw [sum_add_distrib,sum_const,←sum_filter,sum_const,smul_eq_mul,smul_eq_mul]
  apply Nat.add_le_add_left
  rw [mul_comm _ n]
  apply Nat.mul_le_mul_left
  exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans card

lemma fixed_hits (w : Split P k R T c) (sub : ∀ a b, Q a b → P a b)
    (ef : Exceptions Q P L) (nb : Fintype.card B ≤ n) :
    hits (fixed Q P c) univ ≤ Fintype.card A * L + n * (L*T*R^k) := by
  have h := sum_le_sum (fixed_class sub ef nb (c:=c))
  simp only [hits, by_class] at h
  refine h.trans ?_
  rw [sum_add_distrib,←sum_mul,total_size,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_right _ w.cells).trans_eq (by ring)

#print axioms fixed_hits
end Chord7.Rich

end
end
/- End of Chord7RichFixed -/

/- Start of QE7MorseClassBounds -/
section

/-! Translate the component bounds to the actual finite row labels and count the classes in which an atom changes value. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open MvPolynomial
variable {J A : Type} [Fintype A] [Fintype J] {y : A → Room J} {W : Poly J}
  {R b k d : ℕ}

lemma bill_bound (hk : k = Fintype.card J) (r : 1 ≤ R) (w : W.totalDegree ≤ b*R) :
    bill (Fintype.card J) W.totalDegree ≤ bill k b * R^k := by
  rw [hk,bill,bill,←mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith [Nat.mul_le_mul_left (Fintype.card J) r]

lemma cells_bound (v : ∀ a, y a ∈ domain W) :
    (names (fun a => chamber W (y a))).card ≤ bill (Fintype.card J) W.totalDegree := by
  let s := names (fun a => chamber W (y a))
  have e (i : s) : ∃ a, chamber W (y a) = i.val := by
    obtain ⟨a,_,h⟩ := mem_image.mp i.property
    exact ⟨a,h⟩
  choose a ha using e
  rw [←Fintype.card_coe]
  exact chambers W (fun i : s => y (a i)) (fun i => v _)
    (fun i j h => Subtype.ext ((ha i).symm.trans (h.trans (ha j))))

lemma change_bound (v : ∀ a, y a ∈ domain W) (f : Poly J) (R : ℕ) :
    (changes (fun a => chamber W (y a)) (fun a => 0 < aeval (y a) f)).card * R ≤
      bill (Fintype.card J) (W.totalDegree + R*f.totalDegree) := by
  let s := changes (fun a => chamber W (y a)) (fun a => 0 < aeval (y a) f)
  have e (i : s) := changing.mp i.property
  choose a ha na using (fun i : s => (e i).1)
  choose b hb nb using (fun i : s => (e i).2)
  have pair (i : s) : y (b i) ∈ chamber W (y (a i)) := by
    rw [ha i,←hb i];exact mem_connectedComponentIn (v _)
  rw [←Fintype.card_coe]
  exact mixed W f R (fun i : s => y (a i)) (fun i : s => y (b i)) (fun i => v _) pair
    (fun i => le_of_not_gt (na i)) nb
    (fun i j h => Subtype.ext ((ha i).symm.trans (h.trans (ha j))))
#print axioms change_bound
end Morse7
end

end
/- End of QE7MorseClassBounds -/

/- Start of Extract7Shadows -/
section

/-! Uniform constants for the discrete tail. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Depth7
open Trim7 Tails7
variable {n k L:ℕ}

def edge : ℝ:=1/1000
def beta (n:ℕ):ℝ:=1/(n:ℝ)^65
def rate (n:ℕ):ℝ:=Real.log n/10000000
def level (n:ℕ):ℕ:=n^32
def bump (n:ℕ):ℝ:=4*(level n:ℝ)
def cut (n:ℕ):ℝ:=1/(2*bump n)
def mass (n:ℕ):ℝ:=Trim7.price (cut n) edge * Tails7.density

structure Specs (L n:ℕ) : Prop where
  size : 2≤n
  mul : L ≤ n^52
  pace : 1000 ≤ rate n
  fee : Real.exp (-rate n) ≤ mass n
  initial : ∀k:ℕ,0<k→k<1000→4*beta n*(bump n)^2 ≤ tail (rate n) k
  final : 2*tail (rate n) (level n)*(inverseD (2^L))^4 < Real.exp (-rate n)

theorem pb (h:2≤n): 1 ≤ bump n := by
  have a:=Nat.one_le_pow 32 n (by omega)
  unfold bump level
  have b:(1:ℝ)≤(n^32:ℕ):=by exact_mod_cast a
  linarith

theorem cuts (h:2≤n): 0<cut n ∧ cut n≤1 := by
  have b:=pb h
  have p:0<2*bump n:=by linarith
  exact ⟨div_pos zero_lt_one p,(div_le_one p).mpr (by linarith)⟩

theorem hfee (h:2≤n) (p:1000 ≤ rate n) :
    Trim7.sign (cut n) ≤ 4000000000 * rate n := by
  have e : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have b:2*bump n=8*(n:ℝ)^32:=by unfold bump level;push_cast;ring
  rw [Trim7.sign,cut,b,Real.log_div (by norm_num) (by positivity),Real.log_one,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  unfold rate at *
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),p]

def ceiling : ℝ:=2^200

theorem fee (h:2≤n) (p:1000 ≤ rate n) (b:4*ceiling ≤ rate n) :
    Real.exp (-rate n) ≤ mass n := by
  have e:0 ≤ rate n := by linarith
  have a:ceiling*rate n ≤ Real.exp (rate n) := by
    have s:=Real.add_one_le_exp (rate n/2)
    have g:=pow_le_pow_left₀ (by linarith : 0 ≤ rate n/2+1) s 2
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(rate n/2)=rate n by push_cast;ring] at g
    linarith only [g,e,mul_le_mul_of_nonneg_right b e]
  have z:=signpos (cuts h).1 (cuts h).2
  rw [Real.exp_neg,mass,Trim7.price,div_mul_eq_mul_div,inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    div_mul_eq_mul_div,le_div_iff₀ z,one_mul]
  refine (hfee h p).trans ?_
  have j:0≤edge^4*Tails7.density:=by unfold edge Tails7.density;positivity
  have x:=mul_le_mul_of_nonneg_right a j
  unfold edge Tails7.density ceiling at *
  linarith only [x,e]

#print axioms fee
end Depth7
end Panel5.Block7

/- Uniform constants for the discrete tail. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Depth7
open Trim7 Tails7
variable {n k L:ℕ}

theorem initial (h:2≤n) (p:1000 ≤ rate n) (a:0<k) (b:k<1000) :
    4*beta n*(bump n)^2 ≤ tail (rate n) k := by
  have e:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have eq:4*beta n*(bump n)^2=64/(n:ℝ):=by
    unfold beta bump level
    push_cast
    field_simp
    <;> ring
  have l:(k:ℝ)^Tails7.exponent ≤ 1000^2:=by
    have x:(1:ℝ) ≤ k:=by exact_mod_cast a
    have y:(k:ℝ) ≤ 1000:=by exact_mod_cast b.le
    have r:=Real.rpow_le_rpow_of_exponent_le x exponent_hi
    rw [Real.rpow_two] at r
    exact r.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) y 2)
  rw [eq,tail,←Real.log_le_iff_le_exp (by positivity),
    Real.log_div (by norm_num) e.ne']
  have m:=mul_le_mul_of_nonneg_left l (show 0≤rate n by linarith)
  unfold power rate at *
  linarith only [m,p,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]

theorem final (h:2≤n) (p:1000 ≤ rate n) (d:L≤n^52) :
    2*tail (rate n) (level n)*(inverseD (2^L))^4 < Real.exp (-rate n) := by
  have a:(2:ℝ)≤n:=by exact_mod_cast h
  have b:(64:ℝ)≤(n:ℝ)^52:=
    le_trans (show (64:ℝ)≤(2:ℝ)^52 by norm_num) (pow_le_pow_left₀ (by norm_num) a _)
  have c:(L:ℝ)≤(n:ℝ)^52:=by exact_mod_cast d
  have e:power (rate n) (level n)=rate n*(n:ℝ)^52:=by
    unfold power level
    push_cast
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _) _ Tails7.exponent,
      show (↑(32:ℕ):ℝ)*Tails7.exponent=((52:ℕ):ℝ) by norm_num [Tails7.exponent],
      Real.rpow_natCast]
  rw [tail,e,inverseD]
  push_cast
  rw [←Real.log_lt_iff_lt_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_exp,
    Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have g:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [g,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg L),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),c,b,
    mul_le_mul_of_nonneg_right p (show 0≤(n:ℝ)^52 by positivity),
    mul_le_mul_of_nonneg_left b (show 0≤rate n by linarith)]

#print axioms initial
#print axioms final
end Depth7
end Panel5.Block7

/- Uniform constants for the discrete tail. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Depth7
open Trim7 Tails7
variable {n k L:ℕ}

def bill (n:ℕ) := 13*n^65

theorem near_root (h:1≤L) : ∃m:ℕ,L ≤ m^52 ∧ m^52≤2^52*L := by
  have r:∃m:ℕ,L ≤ m^52:=⟨L,Nat.le_self_pow (by decide) L⟩
  let m:=Nat.find r
  refine ⟨m,Nat.find_spec r,?_⟩
  by_cases b:2 ≤ m
  · have a:m-1 < Nat.find r:=by change m-1 < m;omega
    have e:(m-1)^52 ≤ L:=(lt_of_not_ge (Nat.find_min r a)).le
    exact (Nat.pow_le_pow_left (show m≤2*(m-1) by omega) 52).trans (by
      rw [mul_pow];exact Nat.mul_le_mul_left _ e)
  have j:=Nat.pow_le_pow_left (show m≤2 by omega) 52
  exact j.trans (Nat.le_mul_of_pos_right _ h)

theorem rated_root :
    ∃C:ℕ,∀L:ℕ,1≤L→∃n:ℕ, Specs L n ∧ bill n ^4 ≤ C*L^5 := by
  obtain ⟨U,s⟩:=exists_nat_gt (Real.exp (10000000*(1000+4*ceiling)))
  let M:=U+2
  let K:=M^52+2^52
  refine ⟨13^4*K^5,?_⟩
  intro L h
  obtain ⟨m,u,v⟩:=near_root h
  let n:=max m M
  have p:2≤n:=by unfold n M;omega
  have q:L≤n^52:=u.trans (Nat.pow_le_pow_left (le_max_left _ _) _)
  have e:n^52≤K*L:=by
    unfold n
    rcases le_total m M with a|a
    · rw [max_eq_right a]
      exact (Nat.le_add_right _ (2^52)).trans (Nat.le_mul_of_pos_right _ h)
    rw [max_eq_left a]
    exact v.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have t:(U:ℝ)≤n:=by
    exact_mod_cast (show U≤n by unfold n M;omega)
  have z:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have g:= (Real.lt_log_iff_exp_lt z).mpr (s.trans_le t)
  have cp:0≤ceiling:=by unfold ceiling;positivity
  have j:1000≤rate n:=by unfold rate;linarith
  have b:4*ceiling≤rate n:=by unfold rate;linarith
  refine ⟨n,⟨p,q,j,fee p j b,fun _ a k=>initial p j a k,final p j q⟩,?_⟩
  rw [bill,mul_pow,←pow_mul,show 65*4=52*5 by decide,pow_mul,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

#print axioms rated_root
end Depth7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

abbrev Addr (α:Type):Type:=Σ _:Fin 3, α

def positions (A:Finset (M2.Row α)) : Finset (Addr α):= univ.sigma (part A)
def weight (A:Finset (M2.Row α)) (p:Addr α) :=1/side A p.1

theorem weights (a:A.Nonempty) :
    (∀p∈positions A,0≤weight A p) ∧ ∑p∈positions A,weight A p=3 := by
  constructor
  · exact fun p _=> div_nonneg zero_le_one (side_pos a p.1).le
  rw [positions,sum_sigma]
  have q (i): ∑x∈part A i, weight A ⟨i,x⟩=1:=by
    change ∑_∈part A i, (1/side A i)=1
    rw [sum_const,nsmul_eq_mul]
    change side A i*(1/side A i)=1
    exact mul_one_div_cancel (side_pos a i).ne'
  simp only [q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]

def Spread (A:Finset (M2.Row α)) (X:α→F→ₗ[ℂ]E) (n:ℕ) :=
  ∀u:E,‖u‖=1→∀z:Addr α→E,(∀p,z p∈LinearMap.range (X p.2))→
    (∀p∈positions A, ‖z p‖≤1)→
    (∑p∈positions A,weight A p*‖⟪u,z p⟫‖^2) ≤ 4*Depth7.beta n

theorem project (X:α→F→ₗ[ℂ]E) (a:A.Nonempty) (w:Module.finrank ℂ F≤2)
    (h:Specs L n) (big:Depth7.bill n ≤ Module.finrank ℂ E) :
    ∃G:E→ₗ[ℂ]E,G≠0 ∧ Spread A (fun x=>G.comp (X x)) n := by
  obtain ⟨nw,sw⟩:=weights a
  have sn:=h.size
  have e:(1:ℝ)≤(n:ℝ)^65:=one_le_pow₀ (by exact_mod_cast (show 1≤n by omega))
  have pos:0<(n:ℝ)^65:=by linarith
  have b:0<Depth7.beta n:=div_pos zero_lt_one pos
  have t:Depth7.beta n+2*(Module.finrank ℂ F:ℝ)*(∑i∈positions A,weight A i) ≤
      Depth7.beta n*(Module.finrank ℂ E:ℝ):=by
    rw [sw,Depth7.beta]
    have a₁:(Module.finrank ℂ F:ℝ)≤2:=by exact_mod_cast w
    have a₂:13*(n:ℝ)^65≤Module.finrank ℂ E:=by unfold Depth7.bill at big;exact_mod_cast big
    have f:=mul_le_mul_of_nonneg_left a₂ (div_pos zero_lt_one pos).le
    have g:1/(n:ℝ)^65 * (13*(n:ℝ)^65)=13:=by
      have pp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      field_simp
    have u:1/(n:ℝ)^65 ≤ 1 := (div_le_one pos).mpr e
    linarith only [a₁,f,g,u]
  obtain ⟨G,q,s⟩:=Barthe7.spread b nw (fun i=>X i.2) t
  refine ⟨G,q,?_⟩
  intro u hu z sz nz
  choose j hj using (show ∀p:Addr α,∃j,(G.comp (X p.2)) j=z p from sz)
  simp only [LinearMap.comp_apply] at hj
  have d:=s u hu j (fun p hp=>by rw [hj];exact nz p hp)
  simpa only [hj] using d

#print axioms project
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

def value (n:ℕ) (y:Fin 3→M2.Row α→E) (u:E) (i:Fin 3) (e:M2.Row α) :=
  bump n * ‖⟪u,y i e⟫‖

structure Display (B:Finset (M2.Row α)) (X:α→F→ₗ[ℂ]E) (y:Fin 3→M2.Row α→E) : Prop where
  ready : ∀e i,y i e∈LinearMap.range (X (M2.slot e i))
  norm : ∀e∈B,∀i,‖y i e‖≤1
  hit : ∀e∈B,∃i,‖y i e‖=1
  zero : ∀e∈B,∀i,y i e+y (nx i) e+y (sx i) e=0

theorem energy (q:Spread A X n) (ne:A.Nonempty)
    (s:Display B X y) (sub:B⊆A) {u:E} (hu:‖u‖=1) (i:Fin 3) (k:ℕ) (hk:0<k) :
    count (top B (value n y u) i k) ≤ 4*Depth7.beta n * bump n ^2 * side A i := by
  let S:=top B (value n y u) i k
  have h:S⊆part A i:=image_mono _ ((filter_subset _ _).trans sub)
  have ex (p:Addr α):∃z:E,z∈LinearMap.range (X p.2) ∧ ‖z‖ ≤ 1 ∧
      (p.1=i→p.2∈S→1 ≤ bump n*‖⟪u,z⟫‖):=by
    by_cases a:p.1=i ∧ p.2∈S
    · obtain ⟨e,w,g⟩:=mem_image.mp a.2
      obtain ⟨j,t⟩:=mem_filter.mp w
      refine ⟨y i e,g ▸ s.ready e i,s.norm e j i,fun _ _=>?_⟩
      exact le_trans (show (1:ℝ)≤k by exact_mod_cast hk) t
    exact ⟨0,Submodule.zero_mem _,by simp,fun b c=>False.elim (a ⟨b,c⟩)⟩
  choose z hz nz lo using ex
  have a:=q u hu z hz (fun p _=>nz p)
  let f (j:Fin 3) (x:α):=weight A ⟨j,x⟩*‖⟪u,z ⟨j,x⟩⟫‖^2
  have p (j:Fin 3) (x:α): 0 ≤ f j x :=
    mul_nonneg (div_nonneg zero_le_one (side_pos ne j).le) (sq_nonneg _)
  rw [positions,sum_sigma] at a
  have d:(∑x∈S,f i x) ≤ 4*Depth7.beta n:=by
    apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun x _ _=>p _ x))
    apply le_trans _ a
    exact single_le_sum (f:=fun j=>∑x∈part A j,f j x)
      (fun j _=>sum_nonneg fun x _=>p _ _) (mem_univ i)
  have b:count S ≤ ∑x∈S, f i x * (bump n^2 * side A i):=by
    rw [show count S=∑ _∈S,(1:ℝ) by simp [count]]
    apply sum_le_sum
    intro x hx
    have g:=pow_le_pow_left₀ zero_le_one (lo ⟨i,x⟩ rfl hx) 2
    rw [one_pow,mul_pow] at g
    change 1 ≤ 1/side A i * ‖⟪u,z ⟨i,x⟩⟫‖^2 * _
    have e:=side_pos ne i
    exact g.trans_eq (by field_simp)
  rw [←sum_mul] at b
  rw [mul_assoc (4*Depth7.beta n)]
  exact b.trans (mul_le_mul_of_nonneg_right d (mul_nonneg (sq_nonneg _) (side_nn _ _)))

#print axioms energy
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

def localImage (y:Fin 3→M2.Row α→E) (p:Addr α) (e:M2.Row α) : E :=
  if M2.slot e p.1=p.2 then y p.1 e else 0

theorem visible (ne:A.Nonempty) (sb:B⊆A) (nb:B.Nonempty)
    (s:Display B X y) (w:Module.finrank ℂ F≤2)
    (v:Specs L n) (d:Tails7.density*count A≤count B) :
    ∃C⊆B,C.Nonempty ∧ ∀u:E,‖u‖=1→Many A C (value n y u) (mass n) := by
  have q:∀p:Addr α,∀e,localImage y p e∈LinearMap.range (X p.2):=by
    intro p e
    unfold localImage
    split
    · rename_i h
      rw [←h]
      exact s.ready e p.1
    exact Submodule.zero_mem _
  have z:∀p:Addr α,∀e∈B,‖localImage y p e‖≤1:=by
    intro p e he
    unfold localImage
    split
    · exact s.norm e he p.1
    simp
  obtain ⟨p,l⟩:=cuts v.size
  obtain ⟨nw,sw⟩:=weights ne
  obtain ⟨C,tc,nc,a⟩:=Trim7.near (fun i:Addr α=>X i.2) w q p l
    (show 0<edge by norm_num [edge]) (by norm_num [edge]) nb nw sw z
  refine ⟨C,tc,nc,?_⟩
  intro u hu k hk i x hx
  obtain ⟨e,ey,ex⟩:=mem_image.mp hx
  obtain ⟨he,ve⟩:=mem_filter.mp ey
  have xA:x∈part A i:=mem_image.mpr ⟨e,sb (tc he),ex⟩
  have addr:(⟨i,x⟩:Addr α)∈positions A:=mem_sigma.mpr ⟨mem_univ _,xA⟩
  have pe:0<bump n:=zero_lt_one.trans_le (pb v.size)
  have j:0<(k:ℝ)/bump n:=div_pos (Nat.cast_pos.mpr hk) pe
  have lo:cut n≤(1-3*edge)*((k:ℝ)/bump n):=by
    have kg:(1:ℝ)≤k:=by exact_mod_cast hk
    unfold cut edge
    field_simp
    linarith
  have et:(k:ℝ)/bump n≤ ‖⟪u,localImage y ⟨i,x⟩ e⟫‖:=by
    simp only [localImage,ex,if_true]
    rw [div_le_iff₀ pe,mul_comm]
    exact ve
  have h:=a _ addr u hu _ j lo ⟨e,he,et⟩
  refine le_trans ?_ (le_trans h (count_le ?_))
  · have pa:0≤Trim7.price (cut n) edge:=div_nonneg (by positivity) (Trim7.signpos p l).le
    have pu:=side_pos ne i
    change mass n * count A / side A i ≤ _ * (1/side A i)
    rw [mass]
    have g:=mul_le_mul_of_nonneg_left d pa
    rw [mul_one_div,div_le_div_iff_of_pos_right pu]
    linarith only [g]
  intro f hf
  obtain ⟨fc,fg⟩:=mem_filter.mp hf
  have eq:M2.slot f i=x:=by
    by_contra ng
    simp [localImage,ng] at fg
    linarith only [fg,lo,p]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨fc,?_⟩,eq⟩
  simp only [localImage,eq,if_true] at fg
  rw [←mul_div_assoc,div_le_iff₀ pe] at fg
  rw [value,mul_comm (bump n)]
  unfold edge at fg
  linarith only [fg]

#print axioms visible
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

theorem breach (v:Specs L n) (hl:1≤L)
    (r:Rated (time L) (inverseD (2^L)) A)
    (s:Display B X y) (w:Module.finrank ℂ F≤2)
    (d:Tails7.density*count A≤count B) (sub:B⊆A)
    (spread:Spread A X n) : False := by
  have p:0<Tails7.density:=by norm_num [Tails7.density]
  have g:0<count B:=(mul_pos p r.best.positive).trans_le d
  have nb:B.Nonempty:=card_pos.mp (Nat.cast_pos.mp g)
  obtain ⟨C,h,ne,m⟩:=visible r.best.rows sub nb s w v d
  obtain ⟨e,he⟩:=ne
  obtain ⟨j,hj⟩:=s.hit e (h he)
  let u:=y j e
  have hu:‖u‖=1:=hj
  let f:=value n y u
  have pe:0<bump n:=zero_lt_one.trans_le (pb v.size)
  have base:∀k:ℕ,k<1000→∀i,count (top C f i k)≤tail (Depth7.rate n) k*side A i:=by
    intro k a i
    by_cases hk:k=0
    · subst k
      have e:tail (Depth7.rate n) 0=1:=by norm_num [tail,power,Tails7.exponent]
      rw [e,one_mul]
      exact count_le (image_mono _ ((filter_subset _ _).trans (h.trans sub)))
    have r':Display C X y:=⟨s.ready,fun a b=>s.norm a (h b),
      fun a b=>s.hit a (h b),fun a b=>s.zero a (h b)⟩
    exact (energy spread r.best.rows r' (h.trans sub) hu i k (Nat.pos_of_ne_zero hk)).trans
      (mul_le_mul_of_nonneg_right (v.initial k (Nat.pos_of_ne_zero hk) a) (side_nn _ _))
  have t:∀e∈C,∀i,f i e ≤ f (nx i) e + f (sx i) e := by
    intro z hz i
    have a:=s.zero z (h hz) i
    have b:y i z= -(y (nx i) z+y (sx i) z):=eq_neg_of_add_eq_zero_left (by rwa [←add_assoc])
    unfold f value
    rw [b,inner_neg_right,inner_add_right,norm_neg,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) pe.le
  have z:=Tails7.induction r.best (show 4≤time L by unfold time;omega) (h.trans sub) v.pace v.fee
    (fun _ _ _=>mul_nonneg pe.le (norm_nonneg _)) t base (aggregate (m u hu))
  have p0:0<level n:=pow_pos (by have := v.size;omega) _
  have a:4*(level n:ℝ)≤f j e:=by
    change bump n ≤ bump n*‖⟪u,u⟫‖
    simp [inner_self_eq_norm_sq_to_K,hu]
  have b:=endpoint r (h.trans sub) (m u hu) t (z (level n)) p0 ⟨e,he,j,a⟩
  exact (not_lt_of_ge b) (v.final.trans_le v.fee)

#print axioms breach
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

def maxNorm (y:Fin 3→M2.Row α→E) (e:M2.Row α) :=
  univ.sup' univ_nonempty (fun i=>‖y i e‖)

def scale (y:Fin 3→M2.Row α→E) (i:Fin 3) (e:M2.Row α):E :=
  ((maxNorm y e:ℂ)⁻¹) • y i e

theorem order (i:Fin 3) (e:M2.Row α) : ‖y i e‖ ≤ maxNorm y e :=
  le_sup' (f:=fun i=>‖y i e‖) (mem_univ i)

theorem normalized {e:M2.Row α} (q:∃i,y i e≠0) :
    (∀i,‖scale y i e‖≤1) ∧ ∃i,‖scale y i e‖=1 := by
  obtain ⟨i,g⟩:=q
  have p:0 < maxNorm y e:=(norm_pos_iff.mpr g).trans_le (order _ _)
  have w (j): ‖scale y j e‖=‖y j e‖/maxNorm y e:=by
    rw [scale,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
      div_eq_mul_inv,mul_comm]
  refine ⟨fun j=>by rw [w,div_le_one p];exact order _ _,?_⟩
  obtain ⟨j,h,k⟩:=exists_mem_eq_sup' univ_nonempty (fun a=>‖y a e‖)
  have z:maxNorm y e=‖y j e‖:=k
  exact ⟨j,by rw [w,←z,div_self p.ne']⟩

theorem live_elim {nz:Fin 3→M2.Row α→Prop} {e:M2.Row α}
    (h:e∈live A nz):e∈A ∧ ∃i,nz i e:=mem_filter.mp h

theorem normalize (q:∀i e,y i e∈LinearMap.range (X (M2.slot e i)))
    (r:∀e∈A,y 0 e+y 1 e+y 2 e=0) :
    Display (live A fun i e=>y i e≠0) X (scale y) := by
  refine ⟨fun e i=>Submodule.smul_mem _ _ (q i e),
    fun e he=>(normalized (live_elim he).2).1,
    fun e he=>(normalized (live_elim he).2).2,?_⟩
  intro e he i
  have z:=r e (live_elim he).1
  unfold scale
  rw [←smul_add,←smul_add]
  have t:y i e + y (nx i) e + y (sx i) e = 0 := by
    fin_cases i
    · exact z
    · change y 1 e+y 2 e+y 0 e=0
      rw [add_comm,←add_assoc,z]
    change y 2 e+y 0 e+y 1 e=0
    rw [add_assoc,add_comm,z]
  rw [t,smul_zero]

#print axioms normalize
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

variable {d:Fin 3→M2.Row α→F}

def Stacks (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A:Finset (M2.Row α)) (d:Fin 3→M2.Row α→F) :=
  ∀i x,∀Z:F→ₗ[ℂ]E,Z ≠ 0→∀C⊆A,
    (∀e∈C,M2.slot e i=x ∧ Z (d i e)=0)→C.card ≤ 2

def localRow (X:α→F→ₗ[ℂ]E) (d:Fin 3→M2.Row α→F) (i:Fin 3) (e:M2.Row α) :=
  X (M2.slot e i) (d i e)

theorem selective (X:α→F→ₗ[ℂ]E) (h:Stacks E A d) :
    Selective A (fun i e=>localRow X d i e≠0) := by
  rintro i x ⟨e,he,eq,nz⟩ C s g
  have ne:X x≠0:=by
    intro a
    apply nz
    rw [localRow,eq,a,LinearMap.zero_apply]
  apply h i x _ ne C s
  intro f hf
  obtain ⟨u,w⟩:=g f hf
  refine ⟨u,?_⟩
  rw [←u]
  exact not_ne_iff.mp w

theorem nonzero (r:Rated (time L) (inverseD (2^L)) A)
    (big:24*(inverseD (2^L))^4 ≤ count (sites A))
    (h:Stacks E A d) (w:∃x∈sites A,X x≠0) :
    ∃e∈A,∃i,localRow X d i e≠0 := by
  obtain ⟨x,s,hx⟩:=w
  obtain ⟨i,hi⟩:=associated s
  by_contra! z
  have g:=(h i x _ hx (fiber A i x) (filter_subset _ _) (by
    intro e he
    obtain ⟨a,b⟩:=mem_filter.mp he
    refine ⟨b,?_⟩
    rw [←b]
    exact z e a i))
  have b:count (fiber A i x) ≤ 2:=by unfold count;exact_mod_cast g
  have a:=dense_fiber (B:=∅) r big hi (b.trans (le_add_of_nonneg_left (count_nn _)))
  have p:=div_pos r.best.positive (mul_pos (by norm_num : (0:ℝ)<4) (side_pos r.best.rows i))
  have c:0<count (fiber ∅ i x):=p.trans_le a
  simp [fiber,count] at c

theorem twin (y:Fin 3→M2.Row α→E) (e:M2.Row α)
    (z:y 0 e+y 1 e+y 2 e=0) (h:∃i,y i e≠0) :
    ∃i,y i e≠0 ∧ y (nx i) e≠0 := by
  by_cases a:y 0 e=0
  · rw [a,zero_add] at z
    have b:y 1 e≠0:=by
      intro q
      rw [q,zero_add] at z
      obtain ⟨i,k⟩:=h
      fin_cases i
      · exact k a
      · exact k q
      exact k z
    exact ⟨1,b,fun g=>b (by rw [show y 2 e=0 from g,add_zero] at z;exact z)⟩
  by_cases b:y 1 e=0
  · rw [b,add_zero] at z
    exact ⟨2,fun q=>a (by rw [q,add_zero] at z;exact z),a⟩
  exact ⟨0,a,b⟩

#print axioms nonzero
end Shadows7
end Panel5.Block7

/- The projection tail on site coordinates. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Shadows7
open Tails7 Depth7
open scoped InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {α:Type} [DecidableEq α] {A B C:Finset (M2.Row α)}
    {i j:Fin 3} {x:α} {k n L:ℕ} {X:α→F→ₗ[ℂ]E} {y:Fin 3→M2.Row α→E}
set_option linter.unusedSectionVars false

theorem dimension (hl:1≤L) (v:Specs L n)
    (r:Rated (time L) (inverseD (2^L)) A)
    (big:24*(inverseD (2^L))^4 ≤ count (sites A))
    (X:α→F→ₗ[ℂ]E) (d:Fin 3→M2.Row α→F)
    (w:Module.finrank ℂ F≤2) (h:Stacks E A d)
    (span:∀G:E→ₗ[ℂ]E,G≠0→∃x∈sites A,G.comp (X x)≠0)
    (sum:∀e∈A,localRow X d 0 e+localRow X d 1 e+localRow X d 2 e=0) :
    Module.finrank ℂ E < Depth7.bill n := by
  by_contra! m
  obtain ⟨G,a,b⟩:=project X r.best.rows w v m
  let Z (x):=G.comp (X x)
  let y:=localRow Z d
  have g:∀e∈A,y 0 e + y 1 e + y 2 e=0:=by
    intro e he
    simpa only [y,localRow,Z,LinearMap.comp_apply,map_add,map_zero] using congrArg G (sum e he)
  have q:∀i e,y i e∈LinearMap.range (Z (M2.slot e i)):=fun i e=>⟨d i e,rfl⟩
  have ne:=nonzero r big h (span G a)
  have density:=crowd r (show 4≤time L by unfold time;omega) big ne
    (fun e he=>twin y e (g e he)) (selective Z h)
  have sub:live A (fun i e=>y i e≠0) ⊆ A:=fun e he=>(live_elim he).1
  exact breach v hl r (normalize q g) w density sub b

#print axioms dimension
end Shadows7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
end
end
/- End of Extract7Shadows -/

/- Start of QE7Negative -/
section

/-! Complement a union of cells by listing only patterns that occur. This avoids exponentiation by the degree. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
variable {A : Type} {B : Law A} {r d : ℕ} {s : Finset (A → ℂ)} {p : A → Prop}

def negCost (r d : ℕ) := (decisionCost d*d+1)^r + (decisionCost d + d + decisionCost d*d)

lemma finite_piece (tests : ∀ f ∈ s, B.ok d f) (t : Finset (A → ℂ)) (sub : t ⊆ s) :
    Cell B (s.card + d + s.card*d) (fun a => occur s a = t) := by
  refine ⟨s \ t,(card_le_card sdiff_subset).trans (by omega),
    fun f v => B.raise (tests f (mem_sdiff.mp v).1) (by omega),_,
    B.raise (B.prod t id (fun f v => tests _ (sub v)))
      ((Nat.mul_le_mul_right _ (card_le_card sub)).trans (by omega)),?_⟩
  intro a
  rw [prod_ne_zero_iff]
  constructor
  · rintro eq
    subst t
    constructor
    · intro f m
      by_contra nz
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,nz⟩)
    exact fun _ m => (mem_filter.mp m).2
  rintro ⟨h,g⟩
  ext f
  constructor
  · intro m
    by_contra v
    exact (mem_filter.mp m).2 (h _ (mem_sdiff.mpr ⟨(mem_filter.mp m).1,v⟩))
  exact fun m => mem_filter.mpr ⟨sub m,g _ m⟩

theorem Form.neg (h : Form B d p) (t : Tame B r) :
    Form B (negCost r d) (fun a => ¬p a) := by
  obtain ⟨s,n,tests,e⟩ := h.decision
  let u := s.powerset.filter fun i => ∃ a, ¬p a ∧ occur s a = i
  have w (i : u) : ∃ a, ¬p a ∧ occur s a = i.val := (mem_filter.mp i.property).2
  choose x b c using w
  have g : Function.Injective (fun i => occur s (x i)) := by
    intro i j a
    exact Subtype.ext ((c i).symm.trans (a.trans (c j)))
  have m : u.card ≤ (decisionCost d*d+1)^r := by
    rw [← Fintype.card_coe]
    exact (t.rank tests x g).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ n) _) _)
  refine ⟨u.image (fun i a => occur s a = i),card_image_le.trans
    (m.trans (Nat.le_add_right ..)),?_,?_⟩
  · intro f l
    obtain ⟨i,mi,rfl⟩ := mem_image.mp l
    exact (finite_piece tests i (mem_powerset.mp (mem_filter.mp mi).1)).raise
      ((Nat.add_le_add (Nat.add_le_add_right n _) (Nat.mul_le_mul_right _ n)).trans
        (Nat.le_add_left ..))
  intro a
  constructor
  · intro na
    have us : occur s a ∈ u := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),a,na,rfl⟩
    exact ⟨_,mem_image.mpr ⟨_,us,rfl⟩,rfl⟩
  rintro ⟨f,l,q⟩
  obtain ⟨i,mi,rfl⟩ := mem_image.mp l
  obtain ⟨y,ny,ey⟩ := (mem_filter.mp mi).2
  apply mt (e a y ?_).mp ny
  intro f m
  have z := Iff.of_eq (congrArg (fun t => f ∈ t) (Eq.trans q ey.symm))
  simpa only [occur,mem_filter,m,true_and,Ne,not_iff_not] using z

lemma Growth.powerN {f : ℕ → ℕ} (g : Growth f) (r : ℕ) : Growth (fun d => f d ^ r) := by
  obtain ⟨a,u⟩ := g
  exact ⟨a*r,fun d => by rw [pow_mul];exact Nat.pow_le_pow_left (u _) _⟩

lemma Growth.neg {f : ℕ → ℕ} (r : ℕ) (g : Growth f) : Growth (fun d => negCost r (f d)) := by
  have v : Growth (fun d => decisionCost (f d)) := g.mul (g.add Growth.one)
  exact (((v.mul g).add Growth.one).powerN r).add ((v.add g).add (v.mul g))
#print axioms Form.neg
end QE7
end

end
/- End of QE7Negative -/

/- Start of Vel7Schedule -/
section


/-! A closed polynomial schedule for the 1024 physical occupancy steps.
Curve degrees and fees are fixed entirely from the two uniform input
exponents before seeing any occupancy bounds. -/
open scoped Classical Topology
noncomputable section
set_option exponentiation.threshold 1024
namespace UnitCircleNetwork.Occ.Velocity7
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber

def growDegree (d a j : Nat) : Nat := (d+j+2)^(a+2)

def degreeRun (d a start : Nat) : Nat → Nat
  | 0 => start
  | i+1 => growDegree d a (degreeRun d a start i)

def degreeExponent (a₀ a i : Nat) : Nat := (a₀+2)*(2*(a+4))^i

def feeExponent (a₀ a : Nat) : Nat := (degreeExponent a₀ a 1024+1)*a

def occupancyPriceExponent (a₀ a : Nat) : Nat := (feeExponent a₀ a * 2 + 3)*684

private theorem enlarge_pow {s a : Nat} (hs : 2 ≤ s) :
    s^a + 2 ≤ s^(a+2) := by
  have pos : 0 < s^a := Nat.pow_pos (by omega)
  calc
    _ ≤ 4*s^a := by omega
    _ ≤ s^2*s^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
    _ = _ := by rw [← pow_add, Nat.add_comm 2 a]

private theorem additive_le_product (d j : Nat) : d+j+2 ≤ (d+2)*(j+2) := by
  rw [Nat.add_mul, Nat.mul_add d, Nat.mul_add 2]
  omega

private theorem degree_grow (d a j : Nat) : growDegree d a j + 2 ≤ ((d+2)*(j+2))^(a+4) := by
  have h : 2 ≤ d+j+2 := by omega
  have p := enlarge_pow (a:=a+2) h
  exact p.trans (Nat.pow_le_pow_left (additive_le_product d j) _)

theorem degree_run_bound (d a₀ a start : Nat) (start_cap : start ≤ (d+2)^a₀) (i : Nat) :
    degreeRun d a start i + 2 ≤ (d+2)^degreeExponent a₀ a i := by
  induction i with
  | zero =>
    have base : 2 ≤ d+2 := by omega
    simpa only [degreeRun,degreeExponent,pow_zero,mul_one] using
      ((Nat.add_le_add_right start_cap 2).trans (enlarge_pow (a:=a₀) base))
  | succ i ih =>
    let j := degreeRun d a start i
    let b := degreeExponent a₀ a i
    have bpos : 0 < b := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    -- The previous degree enters only through its precomputed upper bound.
    have growth : (d+2)*(j+2) ≤ (d+2)^(b+1) := by
      rw [pow_succ, Nat.mul_comm ((d+2)^b)]
      exact Nat.mul_le_mul_left _ ih
    have exponent : (b+1)*(a+4) ≤ degreeExponent a₀ a (i+1) := by
      have q : b+1 ≤ 2*b := by omega
      calc
        _ ≤ (2*b)*(a+4) := Nat.mul_le_mul_right _ q
        _ = _ := by
          dsimp only [b, degreeExponent]
          rw [pow_succ]
          ac_rfl
    calc
      _ ≤ ((d+2)*(j+2))^(a+4) := degree_grow d a j
      _ ≤ ((d+2)^(b+1))^(a+4) := Nat.pow_le_pow_left growth _
      _ = (d+2)^((b+1)*(a+4)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) exponent

private theorem degree_run_final_bound (d a₀ a start i : Nat)
    (start_cap : start ≤ (d+2)^a₀) :
    degreeRun d a start (1024-i) + 2 ≤ (d+2)^degreeExponent a₀ a 1024 := by
  apply (degree_run_bound d a₀ a start start_cap _).trans
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)

private theorem support_fee_bound (d a j B : Nat) (degree_cap : j+2 ≤ (d+2)^B) :
    (d+j+2)^a ≤ (d+2)^((B+1)*a) := by
  apply (Nat.pow_le_pow_left (additive_le_product d j) a).trans
  rw [pow_mul, pow_succ, Nat.mul_comm ((d+2)^B)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ degree_cap) _

variable {F X Y Z : Type} [Lean.Grind.Field F] {S : RealSlice F}
  {H : X → Y → Z → Prop} {R : Realization F H} {n h : Nat}

structure ImageOffer (R : Realization F H) (n j fee : Nat) where
  e : Nat
  A : Nat
  B : Nat
  degree : e ≤ fee
  forward : RealImage H R.q R.r n j e A B
  backward : RealImage (swapH H) R.r R.q n j e A B
  A_price : (A:ℝ) ≤ (fee:ℝ)*(n:ℝ)^(1/2-20*eta)
  B_price : (B:ℝ) ≤ (fee:ℝ)*(n:ℝ)^(480*eta)

theorem polynomial_two_role_occupancy (table : Table R S n)
    (busy : Busy H h) (density : (n:ℝ)^(1-eta) ≤ (h:ℝ))
    (d start a₀ a : Nat) (start_cap : start ≤ (d+2)^a₀)
    (images : ∀ j, Nonempty (ImageOffer R n j ((d+j+2)^a)))
    (output : ∀ k, SupportPrice S k ((k+2)^a) 342) :
    ∃ U : Nat, 0 < U ∧
      (U:ℝ) ≤ ((d:ℝ)+2)^occupancyPriceExponent a₀ a*(n:ℝ)^occupancyFloor ∧
      Occup R.q start U ∧ Occup R.r start U := by
  let base := d+2
  let B := degreeExponent a₀ a 1024
  let degrees (i : Nat) := degreeRun d a start (1024-i)
  let F₀ := base^feeExponent a₀ a
  let fee := (F₀:ℝ)
  have one : 1 ≤ fee := by
    change (1:ℝ) ≤ (F₀:ℝ)
    exact_mod_cast Nat.one_le_pow _ _ (by dsimp [base]; omega)
  have schedule (i : Nat) (it : i < 1024) :
      PhysicalStep (S:=S) R n (degrees i) (degrees (i+1)) fee := by
    let j := degrees (i+1)
    let old := degrees i
    have inext : 1024-i = (1024-(i+1))+1 := by omega
    have old_eq : old = growDegree d a j := by
      change degreeRun d a start (1024-i) = _
      rw [inext]
      rfl
    let W := (images j).some
    have jp : j+2 ≤ base^B := degree_run_final_bound d a₀ a start (i+1) start_cap
    have op : old+2 ≤ base^B := degree_run_final_bound d a₀ a start i start_cap
    have cost_le : (d+j+2)^a ≤ F₀ := support_fee_bound d a j B jp
    have C_le : (old+2)^a ≤ F₀ := by
      have base_pos : 0 < base := by dsimp [base]; omega
      calc
        _ ≤ (base^B)^a := Nat.pow_le_pow_left op _
        _ = base^(B*a) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right base_pos (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have source : j ≤ old := by
      rw [old_eq]
      exact (by omega : j ≤ d+j+2).trans (Nat.le_pow (by omega))
    have target : 2*W.e+1 ≤ old := by
      rw [old_eq]
      let s := d+j+2
      have hs : 2 ≤ s := by dsimp [s]; omega
      have hp : 0 < s^a := Nat.pow_pos (by omega)
      calc
        _ ≤ 4*s^a := by have := W.degree; change W.e ≤ s^a at this; omega
        _ ≤ s^2*s^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
        _ = _ := by rw [← pow_add, Nat.add_comm 2 a]; rfl
    have coeff_ge : (1:ℝ) ≤ (((old+2)^a:Nat):ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (by omega : 0 < old+2)
    have coeff_half : (((old+2)^a:Nat):ℝ)^(1/2:ℝ) ≤ fee := by
      calc
        _ ≤ (((old+2)^a:Nat):ℝ)^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le coeff_ge (by norm_num)
        _ ≤ _ := by
          rw [Real.rpow_one]
          change (((old+2)^a:Nat):ℝ) ≤ (F₀:ℝ)
          exact_mod_cast C_le
    have cost_le_real : (((d+j+2)^a:Nat):ℝ) ≤ fee := by
      change (((d+j+2)^a:Nat):ℝ) ≤ (F₀:ℝ)
      exact_mod_cast cost_le
    refine ⟨W.e,W.A,W.B,(old+2)^a,source,target,W.forward,W.backward,
      output old,?_,?_,?_,coeff_half⟩
    · change (W.e:ℝ) ≤ (F₀:ℝ)
      exact_mod_cast W.degree.trans cost_le
    · exact W.A_price.trans (mul_le_mul_of_nonneg_right cost_le_real
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · exact W.B_price.trans (mul_le_mul_of_nonneg_right cost_le_real
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨U,Upos,cap,ql,rl⟩ := two_role_occupancy table busy fee one density degrees schedule
  have fee_real : fee ≤ ((d:ℝ)+2)^feeExponent a₀ a := by
    change ((F₀:Nat):ℝ) ≤ _
    have eq : ((F₀:Nat):ℝ) = ((d:ℝ)+2)^feeExponent a₀ a := by
      simp [F₀,base]
    exact eq.le
  exact ⟨U,Upos,cap.trans (mul_le_mul_of_nonneg_right
    (packetFactor_polynomial d _ fee (zero_le_one.trans one) fee_real)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)),ql,rl⟩

#print axioms degree_run_bound
#print axioms polynomial_two_role_occupancy
end UnitCircleNetwork.Occ.Velocity7

end
end
/- End of Vel7Schedule -/

/- Start of Chord7BalancedAssign -/
section

/-! Allocate boundary sites by completing the positive part to exactly
half the class rounded down. The other sign gets the rounded-up half. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

variable {B : Type}

theorem choose_part (t : Finset A) (f : A → ℝ)
    (pos : 2 * (t.filter fun a => 0 < f a).card ≤ t.card)
    (neg : 2 * (t.filter fun a => f a < 0).card ≤ t.card) :
    ∃ d : A → Bool, (∀ a ∈ t, allowed (d a) (f a)) ∧
      ∀ b, 2 * (t.filter fun a => d a = b).card ≤ t.card+1 := by
  let P := t.filter fun a => 0 < f a
  let U := t.filter fun a => 0 ≤ f a
  have sub : P ⊆ U := by
    intro a m
    obtain ⟨h,hp⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨h,hp.le⟩
  have count : (t.filter fun a => f a < 0).card + U.card = t.card := by
    simpa [U,not_lt] using t.card_filter_add_card_filter_not (fun a => f a < 0)
  have lo : P.card ≤ t.card/2 := by unfold P; omega
  have hi : t.card/2 ≤ U.card := by omega
  obtain ⟨T,hP,hU,hT⟩ := exists_subsuperset_card_eq sub lo hi
  let d (a : A) := decide (a ∈ T)
  refine ⟨d,?_,?_⟩
  · intro a m
    by_cases ht : a ∈ T
    · simpa [d,ht,allowed] using (mem_filter.mp (hU ht)).2
    have h : f a ≤ 0 := le_of_not_gt (fun g => ht (hP (mem_filter.mpr ⟨m,g⟩)))
    simpa [d,ht,allowed] using h
  have yes : (t.filter fun a => d a = true) = T := by
    ext a
    simpa [d] using (and_iff_right_of_imp (show a ∈ T → a ∈ t from fun z =>
      (mem_filter.mp (hU z)).1))
  have both : (t.filter fun a => d a = true).card +
      (t.filter fun a => d a = false).card = t.card := by
    simpa using t.card_filter_add_card_filter_not (fun a => d a = true)
  rw [yes] at both
  intro b
  cases b
  · omega
  rw [yes]
  omega

variable [Fintype A]

def piece (u : A → B) (b : B) : Finset A := univ.filter fun a => u a = b

lemma piece_refine (u : A → B) (d : A → Bool) (b : B) (l : Bool) :
    piece (fun a => (u a,d a)) (b,l) = (piece u b).filter (fun a => d a = l) := by
  ext a
  simp [piece]

theorem assign [Fintype B] (u : A → B) (f : A → ℝ)
    (sep : ∀ t ∈ univ.image (piece u),
      2 * (t.filter fun a => 0 < f a).card ≤ t.card ∧
      2 * (t.filter fun a => f a < 0).card ≤ t.card) :
    ∃ d : A → Bool, (∀ a, allowed (d a) (f a)) ∧
      ∀ b l, 2 * (piece (fun a => (u a,d a)) (b,l)).card ≤ (piece u b).card+1 := by
  have w (b : B) := sep (piece u b) (mem_image_of_mem _ (mem_univ b))
  choose parts allow half using fun b => choose_part (piece u b) f (w b).1 (w b).2
  let d (a : A) := parts (u a) a
  refine ⟨d,fun a => allow (u a) a (by simp [piece]),?_⟩
  intro b l
  rw [piece_refine]
  have eq : (piece u b).filter (fun a => d a = l) =
      (piece u b).filter (fun a => parts b a = l) := by
    apply filter_congr
    intro a ha
    have e : u a = b := (mem_filter.mp ha).2
    simp only [d,e]
  rw [eq]
  exact half b l

#print axioms assign
end Chord7.Flexible

end
end
/- End of Chord7BalancedAssign -/

/- Start of Local7InversePair -/
section



/-! Explicit inverse entries for the two Jacobian rows at one site. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α E : Type} {c : E → α → Fin 2 → F} {i : α} {s : Finset E}

def pairDet (c : E → α → Fin 2 → F) (i : α) (e r : E) : F :=
  c e i 0*c r i 1-c e i 1*c r i 0

def inverseEntry (c : E → α → Fin 2 → F) (i : α) (u : E × E) (jk : Fin 2 × Fin 2) : F :=
  (![![c u.2 i 1,-c u.1 i 1],![-c u.2 i 0,c u.1 i 0]] : Fin 2 → Fin 2 → F) jk.1 jk.2 /
    pairDet c i u.1 u.2

def inverseCost (p : Spot F) (c : E → α → Fin 2 → F) (i : α) (u : E × E) : Nat :=
  univ.sup (fun jk : Fin 2 × Fin 2 => poleAt p (inverseEntry c i u jk))

theorem inverseCost_attained (p : Spot F) (u : E × E) :
    ∃ j : Fin 2 × Fin 2, inverseCost p c i u = poleAt p (inverseEntry c i u j) := by
  obtain ⟨j,_,hit⟩ := exists_mem_eq_sup (univ : Finset (Fin 2 × Fin 2)) univ_nonempty
    (fun j => poleAt p (inverseEntry c i u j))
  exact ⟨j,hit⟩

theorem inverse_entry_pole (p : Spot F) (u : E × E) (j : Fin 2 × Fin 2) :
    poleAt p (inverseEntry c i u j) ≤ inverseCost p c i u :=
  le_sup (f:=fun k => poleAt p (inverseEntry c i u k)) (mem_univ j)

theorem inverse_entry_height {B : Nat} (u : E × E)
    (a : ∀ j, height (c u.1 i j) ≤ B) (b : ∀ j, height (c u.2 i j) ≤ B)
    (jk : Fin 2 × Fin 2) : height (inverseEntry c i u jk) ≤ 5*B := by
  have det : height (pairDet c i u.1 u.2) ≤ 4*B := by
    unfold pairDet
    have a₀ := (sizeH_mul (ffDiv F) _ _).trans (Nat.add_le_add (a 0) (b 1))
    have b₀ := (sizeH_mul (ffDiv F) _ _).trans (Nat.add_le_add (a 1) (b 0))
    exact ((sizeH_sub (ffDiv F) _ _).trans (Nat.add_le_add a₀ b₀)).trans (by omega)
  obtain ⟨j,k⟩ := jk
  have numerator : height
      ((![![c u.2 i 1,-c u.1 i 1],![-c u.2 i 0,c u.1 i 0]] : Fin 2 → Fin 2 → F) j k) ≤ B := by
    fin_cases j <;> fin_cases k
    · exact b 1
    · exact (neg_cost _).trans (a 1)
    · exact (neg_cost _).trans (b 0)
    · exact a 0
  exact ((div_cost _ _).trans (Nat.add_le_add numerator det)).trans (by omega)

private theorem solve_pair (u : E × E) (nonzero : pairDet c i u.1 u.2 ≠ 0)
    (x : α → Fin 2 → F) (j : Fin 2) :
    x i j = inverseEntry c i u (j,0)*row x c u.1 i+
      inverseEntry c i u (j,1)*row x c u.2 i := by
  fin_cases j
  · change x i 0 = (c u.2 i 1/pairDet c i u.1 u.2)*row x c u.1 i+
      (-c u.1 i 1/pairDet c i u.1 u.2)*row x c u.2 i
    unfold row
    field_simp [nonzero]
    unfold pairDet
    ring
  · change x i 1 = (-c u.2 i 0/pairDet c i u.1 u.2)*row x c u.1 i+
      (c u.1 i 0/pairDet c i u.1 u.2)*row x c u.2 i
    unfold row
    field_simp [nonzero]
    unfold pairDet
    ring

theorem inverse_solves (p : Spot F) (u : E × E) (nonzero : pairDet c i u.1 u.2 ≠ 0)
    {U : Finset E} (a : u.1 ∈ U) (b : u.2 ∈ U) :
    SolvesAt p c i U (inverseCost p c i u) := by
  intro x Z charge j
  rw [solve_pair u nonzero x j]
  have h₁ := Places7.mul_le (inverse_entry_pole (c:=c) (i:=i) p u (j,0)) (charge _ a)
  have h₂ := Places7.mul_le (inverse_entry_pole (c:=c) (i:=i) p u (j,1)) (charge _ b)
  exact (Places7.add_le h₁ h₂).trans_eq (Nat.add_comm ..)

theorem three_determinants (spread : ∀ U ⊆ s, 3 ≤ U.card →
      ∃ e ∈ U, ∃ r ∈ U, pairDet c i e r ≠ 0) :
    ∀ a ∈ s, ∀ b ∈ s, ∀ e ∈ s, a ≠ b → a ≠ e → b ≠ e →
      pairDet c i a b ≠ 0 ∨ pairDet c i a e ≠ 0 ∨ pairDet c i b e ≠ 0 := by
  intro a ha b hb e he ab ae be
  let t : Finset E := {a,b,e}
  have sub : t ⊆ s := by
    intro x hx
    simp only [t,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have large : 3 ≤ t.card := by simp [t,ab,ae,be]
  obtain ⟨p,hp,q,hq,ok⟩ := spread t sub large
  have symm (a b : E) (h : pairDet c i a b ≠ 0) : pairDet c i b a ≠ 0 := by
    have z : pairDet c i b a = -pairDet c i a b := by unfold pairDet; ring
    rwa [z,neg_ne_zero]
  simp only [t,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (ok (by unfold pairDet; ring)).elim
  · exact .inl ok
  · exact .inr (.inl ok)
  · exact .inl (symm _ _ ok)
  · exact (ok (by unfold pairDet; ring)).elim
  · exact .inr (.inr ok)
  · exact .inr (.inl (symm _ _ ok))
  · exact .inr (.inr (symm _ _ ok))
  · exact (ok (by unfold pairDet; ring)).elim

#print axioms inverse_entry_height
#print axioms inverse_solves
#print axioms three_determinants
end Panel5.Block7.Places7
end

end
/- End of Local7InversePair -/

/- Start of Local7Paid -/
section


/-! Uniform payment of a local right side by the three incident site budgets. The witness families may have unrelated sizes. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
lemma charge_paid {u : P → ℕ} {x : P → F} (pos : 0 < K)
    (cap : Dominated P u B C) (few : C ≤ 256)
    (a : ∀ p, poleAt p.val (x p) ≤ K * u p) : Covered P x (K * B) := by
  obtain ⟨J,w,y,n,low,cover⟩ := cap
  refine ⟨J,w,fun j => (y j)^K,n,?_,?_⟩
  · intro j
    change height ((y j)^K) ≤ K*B
    by_cases h : y j = 0
    · rw [h,zero_pow pos.ne']
      exact (h ▸ low j : height (0 : F) ≤ B).trans (Nat.le_mul_of_pos_left _ pos)
    rw [A1.height_pow h]
    exact Nat.mul_le_mul_left _ (low _)
  intro p
  refine (cover p).trans (Nat.mul_le_mul few (card_le_card ?_))
  intro j m
  apply mem_filter.mpr
  rw [pole_pow]
  exact ⟨mem_univ _,(a p).trans (Nat.mul_le_mul_left _ (mem_filter.mp m).2)⟩

def localMax (s : Finset α) (r : P → α → ℕ) (p : P) := s.sup (r p)
lemma row_paid {r : P → α → ℕ} {s : Finset α} {x : P → F} (ne : s.Nonempty)
    (few : s.card ≤ 3) (cap : ∀ i ∈ s, Dominated P (fun p => r p i) B 80) (pos : 0 < K)
    (a : ∀ p, poleAt p.val (x p) ≤ K * localMax s r p) : Covered P x (K * B) :=
  charge_paid pos (dominated_sup (f:=fun i p => r p i) ne cap) (by omega) a

lemma integral_paid {x : P → F} (a : ∀ p, poleAt p.val (x p) ≤ 0) {w : F}
    (b : height w ≤ B) : Covered P x B := by
  refine ⟨Unit,inferInstance,fun _ => w,by simp,fun _ => b,?_⟩
  intro p
  have z : ∀ j : Unit, poleAt p.val (x p) ≤ poleAt p.val w := fun _ => (a p).trans (Nat.zero_le _)
  simp [z ()]

lemma sum_pole (P : Finset (Spot F)) (x : F) : (∑ p : P, poleAt p.val x) ≤ height x := by
  rw [←deg_burden]
  change (∑ p : P, burden x p.val) ≤ (burden x).sum (fun _ a => a)
  rw [←sum_subtype P (fun _ => Iff.rfl)]
  let s := P ∪ (burden x).support
  have h : (burden x).support ⊆ s := subset_union_right
  rw [Finsupp.sum_of_support_subset _ h _ (by intros;rfl)]
  exact sum_le_sum_of_subset (subset_union_left (s₁:=P) (s₂:=(burden x).support))
#print axioms row_paid
#print axioms sum_pole
end Panel5.Block7.Places7
end

end
/- End of Local7Paid -/

/- Start of Local7Scale -/
section

/-! At each failure choose the least attained pole beyond the tested threshold. This handles a ramified place without assuming the existence of a global element of pole order one. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable {p : Spot F} {x y : F} {a b h : ℕ}

lemma scale_down (hp : 0 < a) (ha : Hit p a) (hx : a ≤ poleAt p x) :
    ∃ t : F, poleAt p t = 0 ∧ poleAt p (t*x) = a := by
  obtain ⟨y,rfl⟩ := ha
  obtain ⟨ny,v⟩ := order_of_pos hp
  obtain ⟨nx,w⟩ := order_of_pos (hp.trans_le hx)
  refine ⟨y*x⁻¹,?_,by rw [mul_assoc,inv_mul_cancel₀ nx,mul_one]⟩
  apply Nat.eq_zero_of_le_zero
  rw [at_le]
  right
  rw [Place.prod _ _ _ ny (inv_ne_zero nx),inverse_ord p nx,v,w]
  omega

lemma scale_bound (z : poleAt p y ≤ poleAt p x) (xpos : 0 < poleAt p x)
    (t : F) (b : poleAt p (t*x) ≤ a) : poleAt p (t*y) ≤ a := by
  obtain ⟨nx,u⟩ := order_of_pos xpos
  by_cases nt : t = 0
  · simp [nt]
  by_cases ny : y = 0
  · simp [ny]
  have l := ((at_le ..).mp b).resolve_left (mul_ne_zero nt nx)
  have k := ((at_le ..).mp z).resolve_left ny
  apply (at_le ..).mpr
  right
  rw [Place.prod _ _ _ nt nx,u] at l
  rw [Place.prod _ _ _ nt ny]
  omega

lemma scale_failure (e : C*h < poleAt p x) :
    ∃ t : F, poleAt p t = 0 ∧ C*h < poleAt p (t*x) ∧
      ∀ m, h < m → Hit p m → poleAt p (t*x) ≤ (C+1)*m := by
  have a : ∃ i, C*h < i ∧ Hit p i := ⟨_,e,x,rfl⟩
  have k := Nat.find_spec a
  obtain ⟨t,b,v⟩ := scale_down ((Nat.zero_le _).trans_lt k.1) k.2
    (Nat.find_min' a ⟨e,x,rfl⟩)
  refine ⟨t,b,k.1.trans_eq v.symm,?_⟩
  rintro _ m ⟨y,rfl⟩
  rw [v]
  refine Nat.find_min' a ⟨?_,y^(C+1),pole_pow ..⟩
  rw [Nat.succ_mul]
  exact (Nat.mul_le_mul_left C m.le).trans_lt (Nat.lt_add_of_pos_right (by omega))
#print axioms scale_failure
end Panel5.Block7.Places7
end

end
/- End of Local7Scale -/

/- Start of Chord7JetRepeat -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

def pad {X : Type} [Zero X] (b : Fin s → X) (n : ℕ) : X :=
  if hn : n < s then b ⟨n,hn⟩ else 0

@[simp] theorem pad_on {X : Type} [Zero X] (b : Fin s → X) (i : Fin s) :
    pad b i = b i := dif_pos i.isLt

theorem pad_add (b c : Fin s → V) : pad (b+c) = pad b + pad c := by
  funext n
  by_cases h : n < s <;> simp [pad,h]

theorem pad_mul (r : K) (b : Fin s → V) : pad (r • b) = r • pad b := by
  funext n
  by_cases h : n < s <;> simp [pad,h]

theorem conv_add (Q : Quad K V W) (x y z : ℕ → V) (n : ℕ) :
    convolution Q (x+y) z n = convolution Q x z n + convolution Q y z n ∧
    convolution Q x (y+z) n = convolution Q x y n + convolution Q x z n := by
  simp [convolution, sum_add_distrib]

theorem conv_mul (Q : Quad K V W) (r : K) (x y : ℕ → V) (n : ℕ) :
    convolution Q (r • x) y n = r • convolution Q x y n ∧
    convolution Q x (r • y) n = r • convolution Q x y n := by
  simp [convolution, smul_sum]

def repeatProjection (p : V →ₗ[K] U → K) (s : ℕ) : (Fin s → V) →ₗ[K] U → K where
  toFun b := p (pad b 0)
  map_add' b c := by simp [pad_add]
  map_smul' r b := by simp [pad_mul]

def repeated (Q : Quad K V W) (p : V →ₗ[K] U → K) (D : Finset U) (x : ℕ → V) (s : ℕ) :
    Quad K (Fin s → V) (Fin s → W × (U → K)) where
  J := {
    toFun := fun b n => (linearPart Q x (pad b) n, fun i =>
      if n.val ≠ 0 ∧ i ∈ D then p (b n) i else 0)
    map_add' := by
      intro b c
      funext n
      apply Prod.ext
      · simp only [Pi.add_apply, Prod.fst_add, linearPart, pad_add, map_add,
          (conv_add Q _ _ _ _).1, (conv_add Q _ _ _ _).2]
        abel
      funext i
      by_cases e : n.val ≠ 0 ∧ i ∈ D <;> simp [e]
    map_smul' := by
      intro r b
      funext n
      apply Prod.ext
      · simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, linearPart,
          pad_mul, map_smul, (conv_mul Q _ _ _ _).1, (conv_mul Q _ _ _ _).2, smul_add]
      funext i
      by_cases e : n.val ≠ 0 ∧ i ∈ D <;> simp [e]
  }
  B := {
    toFun := fun b => {
      toFun := fun c n => (convolution Q (pad b) (pad c) n, 0)
      map_add' := by
        intro c d
        funext n
        simp [pad_add,(conv_add Q _ _ _ _).2]
      map_smul' := by
        intro r c
        funext n
        simp [pad_mul,(conv_mul Q _ _ _ _).2]
    }
    map_add' := by
      intro b c
      apply LinearMap.ext
      intro d
      funext n
      simp [pad_add,(conv_add Q _ _ _ _).1]
    map_smul' := by
      intro r b
      apply LinearMap.ext
      intro c
      funext n
      simp [pad_mul,(conv_mul Q _ _ _ _).1]
  }

theorem RepeatKer {b : Fin s → V} :
    (repeated Q p D x s).J b = 0 ↔
      (∀ n < s, linearPart Q x (pad b) n = 0) ∧
      ∀ n < s, n ≠ 0 → ∀ i ∈ D, p (pad b n) i = 0 := by
  constructor
  · intro h
    constructor
    · exact fun n hn => congrArg Prod.fst (congrFun h ⟨n,hn⟩)
    intro n hn ne i hi
    have e := congrFun (congrArg Prod.snd (congrFun h ⟨n,hn⟩)) i
    change (if n ≠ 0 ∧ i ∈ D then p (b ⟨n,hn⟩) i else 0) = 0 at e
    simpa [ne,hi,pad,hn] using e
  rintro ⟨h,u⟩
  funext n
  refine Prod.ext (h n n.isLt) ?_
  funext i
  change (if n.val ≠ 0 ∧ i ∈ D then p (b n) i else 0) = 0
  split
  · rename_i e
    simpa using u n n.isLt e.1 i e.2
  rfl

#print axioms RepeatKer
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRepeat -/

/- Start of Chord7RichMoving -/
section

/-! Square the column degrees over varying label and site pairs. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}

variable [Fintype A] [Fintype B]

def varyingPairs (P : A → B → Prop) (c : A → K) : Finset (K × B) :=
  ((names c) ×ˢ univ).filter fun p => p.1 ∈ changes c (fun u => P u p.2)

def weight (Q : A → B → Prop) (c : A → K) (p : K × B) := col Q (bucket c p.1) p.2

def squares (c : A → K) : ℕ := ∑ t ∈ names c, (bucket c t).card^2

lemma pairs_le (w : Split P k R T c) (nb : Fintype.card B ≤ n) :
    (varyingPairs P c).card * R ≤ n*T*R^k := by
  rw [varyingPairs,card_eq_sum_ones,sum_filter,sum_product,sum_comm,sum_mul]
  have each (b : B) (_ : b ∈ univ) :
      (∑ t ∈ names c, if t ∈ changes c (fun u => P u b) then 1 else 0) * R ≤ T*R^k := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply le_trans _ (w.mixed b)
    exact Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)
  apply (sum_le_sum each).trans
  rw [sum_const,smul_eq_mul,card_univ,mul_assoc n]
  exact Nat.mul_le_mul_right _ nb

lemma weighted_hits (Q P : A → B → Prop) (c : A → K) :
    ∑ p ∈ varyingPairs P c, weight (varying Q P c) c p = hits (varying Q P c) univ := by
  have done : ∑ p ∈ (names c) ×ˢ (univ : Finset B), weight (varying Q P c) c p =
      hits (varying Q P c) univ := by
    rw [sum_product]
    simp only [weight,columns,hits,by_class]
  refine Eq.trans ?_ done
  apply sum_subset (filter_subset _ _)
  rintro ⟨t,b⟩ h out
  have u : t ∉ changes c (fun a => P a b) := fun m => out (mem_filter.mpr ⟨h,m⟩)
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro a i m
  have e : c a = t := (mem_filter.mp i).2
  apply u
  rw [← e]
  exact m.2

lemma weighted_energy (Q P : A → B → Prop) (c : A → K)
    (few : ∀ a z, a ≠ z → shared Q Q a z ≤ L) :
    ∑ p ∈ varyingPairs P c, weight (varying Q P c) c p ^ 2 ≤
      hits (varying Q P c) univ + squares c * L := by
  have l (a z : A) (e : a ≠ z) : shared (varying Q P c) (varying Q P c) a z ≤ L := by
    apply le_trans _ (few a z e)
    apply card_le_card
    intro b h
    obtain ⟨m,⟨x,_⟩,y,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,x,y⟩
  apply (sum_le_sum_of_subset (filter_subset _ _)).trans
  rw [sum_product]
  apply (sum_le_sum (fun t _ => energy (bucket c t) l)).trans
  rw [sum_add_distrib,←sum_mul]
  simp only [hits,by_class,squares,le_refl]

theorem mixed_square (few : ∀ a z, a ≠ z → shared Q Q a z ≤ L)
    (P : A → B → Prop) (c : A → K) :
    hits (varying Q P c) univ ^ 2 ≤
      (varyingPairs P c).card * (hits (varying Q P c) univ + squares c * L) := by
  have h := sum_mul_sq_le_sq_mul_sq (varyingPairs P c)
    (fun _ => 1) (weight (varying Q P c) c)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,weighted_hits] at h
  exact h.trans (Nat.mul_le_mul_left _ (weighted_energy Q P c few))

#print axioms mixed_square
end Chord7.Rich

end
end
/- End of Chord7RichMoving -/

/- Start of QE7MorseBill -/
section

/-! Add the mixed-chamber estimates for a bounded number of tests. The dependence on their degrees is polynomial for each fixed dimension. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open MvPolynomial
variable {J A I : Type} [Fintype A] [Fintype J] {y : A → Room J} {W : Poly J}
  {R b k d : ℕ}
def amount (k b d : ℕ) := bill k b + d * bill k (b+2*d)

lemma shifted_bill (r : 1 ≤ R) (u : W.totalDegree ≤ b*R) {f : Poly J}
    (h : f.totalDegree ≤ 2*d) :
    bill (Fintype.card J) (W.totalDegree + R*f.totalDegree) ≤
      bill (Fintype.card J) (b+2*d) * R^Fintype.card J := by
  rw [bill,bill,←mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith [Nat.mul_le_mul_left (Fintype.card J) r,Nat.mul_le_mul_left R h]

lemma count_union (r : 1 ≤ R) (u : W.totalDegree ≤ b*R) (v : ∀ a, y a ∈ domain W)
    (s : Finset I) (z : s.card ≤ d) (f : I → Poly J)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ 2*d) (P : A → Prop)
    (test : ∀ a a', (∀ i ∈ s, 0 < aeval (y a) (f i) ↔ 0 < aeval (y a') (f i)) →
      (P a ↔ P a')) :
    (changes (fun a => chamber W (y a)) P).card * R ≤
      amount (Fintype.card J) b d * R^Fintype.card J := by
  let c a := chamber W (y a)
  let q i a := 0 < aeval (y a) (f i)
  let K := Fintype.card J
  have m (i) (a : i ∈ s) : (changes c (q i)).card * R ≤ bill K (b+2*d)*R^K :=
    (change_bound v (f i) R).trans (shifted_bill r u (h i a))
  apply (Nat.mul_le_mul_right R ((card_le_card (changes_union c P s q test)).trans
    card_biUnion_le)).trans
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum m).trans
  rw [sum_const,smul_eq_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ z).trans (Nat.le_add_left ..))
#print axioms count_union
end Morse7
end

end
/- End of QE7MorseBill -/

/- Start of Extract7Jacobian -/
section

/-! Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

abbrev Vec (n:ℕ):=EuclideanSpace ℂ (Fin n)

def embed (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) : Module.Dual K V →ₛₗ[τ] Vec n where
  toFun f:=WithLp.toLp 2 (fun i=>τ (f (B i)))
  map_add' :=by intro f g;ext i;simp
  map_smul' :=by intro a f;ext i;simp

def blend (u v:Vec n): Vec 2→ₗ[ℂ] Vec n where
  toFun z:=z 0 • u + z 1 • v
  map_add' :=by intro f g;simp [add_smul];abel
  map_smul' :=by intro a f;simp [smul_add,mul_smul]

def lift (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) (q:α→Fin 2→Module.Dual K V)
    (x:α): Vec 2→ₗ[ℂ]Vec n :=
  blend (embed τ B (q x 0)) (embed τ B (q x 1))

theorem test (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) (q:α→Fin 2→Module.Dual K V)
    (x:α) (j:Fin 2) :
    lift τ B q x (EuclideanSpace.single j 1)=embed τ B (q x j) := by
  fin_cases j <;> simp [lift,blend ]

theorem pure (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) (j:Fin n) :
    embed τ B (B.coord j)=EuclideanSpace.single j 1 := by
  ext i
  simp [embed,Finsupp.single_apply,eq_comm]

theorem vector_sum (u:Vec n):
    ∑ j,u j • EuclideanSpace.single (𝕜:=ℂ) j 1 = u := by
  ext i
  change EuclideanSpace.proj i (∑ j,u j • EuclideanSpace.single (𝕜:=ℂ) j 1)=u i
  rw [map_sum]
  simp

#print axioms test
#print axioms vector_sum
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

def TestAll (A:Finset (M2.Row α)) (q:α→Fin 2→Module.Dual K V) :=
  ∀z:V,(∀x∈sites A,∀i,q x i z=0)→z=0

theorem jointly (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) {q:α→Fin 2→Module.Dual K V}
    (h:TestAll A q) (G:Vec n→ₗ[ℂ]Vec n) (g:G≠0) :
    ∃x∈sites A,G.comp (lift τ B q x)≠0 := by
  by_contra! a
  let U:=LinearMap.ker (G.comp (embed τ B))
  have co:U.dualCoannihilator=⊥:=by
    rw [eq_bot_iff]
    intro z hz
    exact (Submodule.mem_bot K).mpr (h z (by
      intro x hx i
      apply (Submodule.mem_dualCoannihilator z).mp hz
      change G (embed τ B (q x i))=0
      rw [←test]
      exact DFunLike.congr_fun (a x hx) (EuclideanSpace.single i 1)))
  have u:U=⊤:=by rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=U),co,
    Submodule.dualAnnihilator_bot]
  have k (i:Fin n):G (EuclideanSpace.single i 1)=0:=by
    rw [←pure τ B]
    have m:B.coord i∈U:=by rw [u];exact Submodule.mem_top
    exact m
  apply g
  ext1 z
  rw [←vector_sum z,map_sum,LinearMap.zero_apply]
  simp [k]

#print axioms jointly
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

abbrev Coeff (α K:Type):= M2.Row α→α→Fin 2→K
variable {c:Coeff α K}

def Strong (A:Finset (M2.Row α)) (c:Coeff α K) :=
  ∀x∈sites A,∀U⊆A1.starAt A M2.supp x,3≤U.card →
    ∃ e∈U,∃ r∈U,c e x 0*c r x 1-c e x 1*c r x 0 ≠ 0

def vector (τ:K→+*ℂ) (c:Coeff α K) (i:Fin 3) (e:M2.Row α) : Vec 2 :=
  WithLp.toLp 2 (fun j=>τ (c e (M2.slot e i) j))

theorem two {x y:Vec 2} (h:x 0*y 1-x 1*y 0≠0) {Z:Vec 2→ₗ[ℂ]Vec n}
    (a:Z x=0) (b:Z y=0) : Z=0 := by
  ext1 z
  rw [LinearMap.zero_apply]
  apply (smul_eq_zero.mp ?_).resolve_left h
  let d:=x 0*y 1-x 1*y 0
  have u:d • z=(z 0*y 1-z 1*y 0) • x+(x 0*z 1-x 1*z 0) • y:=by
    ext j
    fin_cases j <;> simp [d] <;> ring
  change d • Z z=0
  rw [←map_smul,u,map_add,map_smul,map_smul,a,b,smul_zero,smul_zero,add_zero]

theorem stack (τ:K→+*ℂ) (s:Strong A c) (n:ℕ) :
    Stacks (Vec n) A (vector τ c) := by
  intro i x Z ne C sub rows
  by_contra! b
  have t:C⊆A1.starAt A M2.supp x:=by
    intro e he
    exact mem_filter.mpr ⟨sub he,(rows e he).1 ▸ vertex _ i⟩
  have a:x∈sites A:=by
    obtain ⟨e,he⟩:=card_pos.mp (show 0<C.card by omega)
    exact support (sub he) (mem_filter.mp (t he)).2
  obtain ⟨e,he,f,hf,w⟩:=s x a C t (by omega)
  apply ne
  refine two ?_ (rows e he).2 (rows f hf).2
  change τ (c e (M2.slot e i) 0) * τ (c f (M2.slot f i) 1) -
    τ (c e (M2.slot e i) 1) * τ (c f (M2.slot f i) 0) ≠ 0
  rw [(rows e he).1,(rows f hf).1,←map_mul,←map_mul,←map_sub]
  exact fun h=>w (τ.injective (h.trans (map_zero τ).symm))

#print axioms stack
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

variable {c:Coeff α K} {q:α→Fin 2→Module.Dual K V}

def Solves (A:Finset (M2.Row α)) (c:Coeff α K) (q:α→Fin 2→Module.Dual K V) :=
  ∀z:V,∀e∈A,∑x∈M2.supp e,A1.row (fun x i=>q x i z) c e x = 0

theorem packed_sum (a:Packed A) {e:M2.Row α} (he:e∈A) (f:α→K) :
    ∑x∈M2.supp e,f x=f (M2.slot e 0)+f (M2.slot e 1)+f (M2.slot e 2) := by
  have h:e.1≠e.2.1:=a.apart e he 0 1 (by decide)
  have g:e.1≠e.2.2:=a.apart e he 0 2 (by decide)
  have l:e.2.1≠e.2.2:=a.apart e he 1 2 (by decide)
  rw [M2.supp,sum_insert (by simp [h,g]),sum_pair l,←add_assoc]
  rfl

theorem transferred (τ:K→+*ℂ) (B:Module.Basis (Fin n) K V) (a:Packed A) (r:Solves A c q)
    (e:M2.Row α) (he:e∈A) :
    localRow (lift τ B q) (vector τ c) 0 e + localRow (lift τ B q) (vector τ c) 1 e +
      localRow (lift τ B q) (vector τ c) 2 e=0 := by
  ext i
  have h:=r (B i) e he
  rw [packed_sum a he] at h
  have g:=congrArg τ h
  simp [A1.row] at g
  simp [localRow,lift,blend,embed,vector]
  convert g using 1
  ring

theorem field_rank (τ:K→+*ℂ) (v:Depth7.Specs L n) (hl:1≤L)
    (r:Rated (time L) (inverseD (2^L)) A)
    (big:24*(inverseD (2^L))^4 ≤ count (sites A))
    (stacked:Strong A c) (test:TestAll A q) (solves:Solves A c q) :
    Module.finrank K V < Depth7.bill n := by
  let B:=Module.finBasis K V
  have b:=dimension hl v r big (lift τ B q) (vector τ c)
    (by simp [Vec,finrank_euclideanSpace]) (stack τ stacked _)
    (jointly τ B test) (transferred τ B r.best.pack solves)
  simpa [Vec,finrank_euclideanSpace] using b

#print axioms field_rank
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

open A0 A1 A2 Anchor CapScaleVal101 CapVal101 Erdos104Valuation
variable {P:α→K×K} {C:M2.Row α→K×K} {B:ℕ}
variable [Algebra RF K] [FiniteDimensional RF K]

theorem sizes (p:Packed A) {e:M2.Row α} (h:e∈A) : (M2.supp e).card=3:=by
  have a:e.1≠e.2.1:=p.apart e h 0 1 (by decide)
  have b:e.1≠e.2.2:=p.apart e h 0 2 (by decide)
  have c:e.2.1≠e.2.2:=p.apart e h 1 2 (by decide)
  simp [M2.supp,a,b,c]

/-- The fixed wave of A2Scale104, lines 94–213, keeping the center cancellation
and the simultaneous height bound independent of all motions. -/
theorem wave_system (p:Packed A) (a:Chassis A M2.supp (sites A) P C B) :
    ∃ c:Coeff α K,Strong A c ∧
      (∀e∈A,∀i∈M2.supp e,∀j,height (c e i j)≤10*B) ∧
      ∃ d:M2.Row α→α→K,(∀e∈A,∀i∈M2.supp e,d e i≠0 ∧ height (d e i)≤8*B) ∧
      ∀e∈A,∀Q:α→K×K,∀Z:K×K,
        (∑i∈M2.supp e,A1.row (fun x=>split (Q x)) c e i)=
        ∑i∈M2.supp e,A2.value (P i-C e) (Q i-Z)*d e i := by
  choose d non vanish using fun e (he:e∈A)=>a.factor he (support he) (sizes p he)
  let c:Coeff α K:=wave (A:=A) P C d
  let D (e:M2.Row α) (i:α):=if he:e∈A then d e he i else 0
  have w (e) (he:e∈A) (i j) : c e i j=linear (P i) (C e) (d e he i) j := by
    simp only [c,wave,dif_pos he]
  refine ⟨c,?_,?_,D,?_,?_⟩
  · intro i _ U sub many
    obtain ⟨e,he,f,hf,x⟩:=many_lines a.phys i sub many
    obtain ⟨u,v⟩:=mem_filter.mp (sub he)
    obtain ⟨m,o⟩:=mem_filter.mp (sub hf)
    refine ⟨e,he,f,hf,?_⟩
    have nz:=mul_ne_zero x (mul_ne_zero (non e u i v).1 (non f m i o).1)
    convert nz using 1
    simp only [w e u,w f m,linear,A2.det,Prod.fst_sub,Prod.snd_sub,ite_true,
      show (1:Fin 2)≠0 by decide,ite_false]
    ring
  · intro e he i hi j
    have r := (a.points _ (support he hi)).minus (a.centers _ he)
    rw [w _ he]
    unfold linear
    split
    · exact ((sizeH_mul _ _ _).trans (Nat.add_le_add r.2 (non e he i hi).2)).trans (by omega)
    exact ((sizeH_mul _ _ _).trans (Nat.add_le_add r.1 (non e he i hi).2)).trans (by omega)
  · intro e he i hi;simpa only [D,dif_pos he] using non e he i hi
  intro e he Q Z
  rw [←sub_zero (∑i∈M2.supp e,A1.row (fun x=>split (Q x)) c e i),←vanish e he Z,
    ←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [A1.row,w _ he,linear,split,A2.value,Prod.fst_sub,Prod.snd_sub,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false,D,dif_pos he]
  ring

#print axioms wave_system
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

open A0 A1 A2 Anchor CapScaleVal101 CapVal101 Erdos104Valuation
variable {P:α→K×K} {C:M2.Row α→K×K} {B:ℕ}
variable [Algebra RF K] [FiniteDimensional RF K]

def Admits (A:Finset (M2.Row α)) (P:α→K×K) (C:M2.Row α→K×K)
    (q:α→Fin 2→Module.Dual K V) :=
  ∀z:V,∀e∈A,∃w:K×K,∀i∈M2.supp e,
    A2.value (P i-C e) ((q i 0 z,q i 1 z)-w)=0

theorem at_sites (τ:K→+*ℂ) (v:Depth7.Specs L n) (hl:1≤L)
    (r:Rated (time L) (inverseD (2^L)) A)
    (big:24*(inverseD (2^L))^4 ≤ count (sites A))
    (a:Chassis A M2.supp (sites A) P C B)
    {q:α→Fin 2→Module.Dual K V} (test:TestAll A q) (ad:Admits A P C q) :
    Module.finrank K V < Depth7.bill n := by
  obtain ⟨c,s,_,d,_,eq⟩:=wave_system r.best.pack a
  refine field_rank τ v hl r big s test ?_
  intro z e he
  obtain ⟨w,m⟩:=ad z e he
  have h:=eq e he (fun i=>(q i 0 z,q i 1 z)) w
  have x:(fun i=>split (q i 0 z,q i 1 z))=(fun i j=>q i j z):=by
    funext i j
    fin_cases j <;> rfl
  rw [x] at h
  rw [h]
  exact sum_eq_zero fun i hi=>by rw [m _ hi,zero_mul]

variable {X:α→ℂ × ℂ} {Y:M2.Row α→ℂ × ℂ} {k H:ℕ} {γ:ℝ}

theorem place_chassis (f:Frame (sites A) A M2.supp X Y k H γ)
    (sh:M1.sharp M2.supp A X) :
    Chassis A M2.supp (sites A) f.p f.c f.B := by
  refine ⟨f.phys,?_,fun i hi=>?_,fun e he=>?_⟩
  · intro e he i hi j hj ne eq
    obtain ⟨a,b,g,u,_⟩:=f.match_.move
    apply sh e he i hi j hj ne
    have h:=congrArg f.v eq
    have z:chord (mapVec f.v (f.p i)) (mapVec f.v (f.p j))=4:=by
      simpa [chord,mapVec,map_ofNat] using h
    rw [u i (support he hi),u j (support he hj)] at z
    convert z using 1
    simp only [pose,chord]
    field_simp
    <;> ring
  · exact ⟨(Nat.le_add_right _ _).trans (f.vp i hi),(Nat.le_add_left _ _).trans (f.vp i hi)⟩
  exact ⟨(Nat.le_add_right _ _).trans (f.vc e he),(Nat.le_add_left _ _).trans (f.vc e he)⟩

#print axioms place_chassis
#print axioms at_sites
end Jac7
end Panel5.Block7

/- Jacobian rank over the function field. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Jac7
open Shadows7
variable {K V α:Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq α] {A:Finset (M2.Row α)}
    {n L:ℕ}
set_option linter.unusedSectionVars false

open Anchor

def Bound (A:Finset (M2.Row α)) (P:α→K×K) (C:M2.Row α→K×K) (T:ℕ) :=
  ∀{V:Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {q:α→Fin 2→Module.Dual K V}, TestAll A q → Admits A P C q → Module.finrank K V ≤ T

theorem large (hl:1≤L) (big:2^(20*L^8)≤(sites A).card) :
    24*(inverseD (2^L))^4 ≤ count (sites A) := by
  have a:24*(6*(2:ℕ)^L)^4 ≤ 2^(20*L^8):=by
    rw [mul_pow,←mul_assoc,←pow_mul]
    have h: L≤L^8:=Nat.le_self_pow (by decide) L
    refine le_trans (Nat.mul_le_mul_right _ (show 24*6^4 ≤ 2^15 by decide)) ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold count inverseD
  exact_mod_cast a.trans big

def Control (L T:ℕ) :=
  ∀{α:Type} [DecidableEq α] {A:Finset (M2.Row α)} {X:α→ℂ × ℂ} {Y:M2.Row α→ℂ × ℂ}
    {k H:ℕ} {γ:ℝ},
    2^(20*L^8)≤(sites A).card → Rated (time L) (inverseD (2^L)) A →
    M1.sharp M2.supp A X → ∀f:Frame (sites A) A M2.supp X Y k H γ, Bound A f.p f.c T

theorem effective : ∃T:Cost7.Scale,Room7.Rapid T ∧ ∀L:ℕ,1≤L → Control L (T.t L) := by
  obtain ⟨C,r⟩:=Depth7.rated_root
  choose! N s b using r
  let f L:=Depth7.bill (N L)
  have p (L) (h:1≤L) : 1≤f L:=by
    have a:=Nat.one_le_pow 65 (N L) (by have := (s L h).size;omega)
    unfold f Depth7.bill
    omega
  have c (L) (h:1≤L) : f L^3 ≤ C*L^5:=
    (Nat.pow_le_pow_right (p L h) (by decide : 3≤4)).trans (b L h)
  refine ⟨⟨f,p,C,c⟩,⟨C,b⟩,?_⟩
  intro L hl α _ A X Y k H γ big rated sh g V _ _ _ q j u
  exact (at_sites g.v (s L hl) hl rated (large hl big) (place_chassis g sh) j u).le

#print axioms effective
end Jac7
end Panel5.Block7

end
end
end
end
end
end
end
end
/- End of Extract7Jacobian -/

/- Start of QE7LinkForm -/
section


/-! A uniform cost for the formula of an indexed ternary relation, fixed before the real table is seen. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets.Marked
def TameLink {I : Type} (V : I → Link ℂ) (g : ℕ → ℕ) : Prop :=
  ∀ (i : I) {A : Type} (B : Law A) {r : ℕ}, Tame B r →
    ∀ p q s, Plain B p → Plain B q → Plain B s →
    Form B (g r) (fun a => V i (p a) (q a) (s a))
end QE7
end

end
/- End of QE7LinkForm -/

/- Start of QE7TameReal -/
section


/-! Use the same real monomial basis for both coordinates. Each monomial carries one complex coefficient. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
open MvPolynomial Morse7
variable {A : Type} {k : ℕ}
theorem Tame.real (x : A → Room (Fin k)) : Tame (realLaw x) k := by
  intro d
  let S : Set (Fin k →₀ ℕ) := {f | ∀ j, f j ≤ d}
  let g : S → Fin k → Fin (d+1) := fun f i => ⟨f.val i,Nat.lt_succ_of_le (f.property i)⟩
  have gi : Function.Injective g := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let w := Fintype.ofInjective g gi
  let M := restrictDegree (Fin k) ℝ d
  let b : Module.Basis S ℝ M := basisRestrictSupport ℝ S
  let v : S → A → ℝ := fun i a => aeval (x a) (b i).val
  have repr (p : Morse7.Poly (Fin k)) (h : p.totalDegree ≤ d) :
      ∃ c : S → ℝ, ∀ a, MvPolynomial.aeval (x a) p = ∑ i, c i * v i a := by
    let y : M := ⟨p,restrictTotalDegree_le_restrictDegree _ _ _
      ((mem_restrictTotalDegree _ _ _).mpr h)⟩
    refine ⟨fun i => b.repr y i,fun a => ?_⟩
    have t := congrArg ((MvPolynomial.aeval (x a)).toLinearMap.comp M.subtype)
      (b.sum_repr y)
    simpa only [LinearMap.comp_apply,map_sum,map_smul,Submodule.subtype_apply,smul_eq_mul,
      AlgHom.toLinearMap_apply] using t.symm
  refine ⟨S,w,fun i a => ↑(v i a),(Fintype.card_le_of_injective g gi).trans (by simp),?_⟩
  rintro f ⟨p,q,de,dq,h⟩
  obtain ⟨c,l⟩ := repr p de
  obtain ⟨u,m⟩ := repr q dq
  refine ⟨fun i => ⟨c i,u i⟩,fun a => Complex.ext ?_ ?_⟩
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (h a).1.trans (l a)
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    exact (h a).2.trans (m a)
#print axioms Tame.real
end QE7
end

end
/- End of QE7TameReal -/

/- Start of Vel7Prune -/
section


/-! Same-exponent reinsertion of the original physical entries, after use
of the two-role bound at the density threshold. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.Occ.Velocity7
open Lean.Grind Chords Cutting T4 T4.QE Chords.T3Fiber Packets

variable {F X Y Z : Type} [Lean.Grind.Field F] {S : RealSlice F}
  {H : X → Y → Z → Prop} {R : Realization F H} {n h : Nat}

def rateExponent (s : Nat) : ℝ := 2-(s:ℝ)⁻¹

private theorem cost_rate {N : ℝ} (positive : 0 < N) {s : Nat} (pe : 0 < s) :
    (N^(rateExponent s))^s*N = (N^2)^s := by
  have ps : (s:ℝ) ≠ 0 := by exact_mod_cast pe.ne'
  have right : rateExponent s*(s:ℝ)+1 = ((2*s:Nat):ℝ) := by
    unfold rateExponent
    push_cast
    field_simp
    ring
  calc
    _ = N^(rateExponent s*(s:ℝ))*N^(1:ℝ) := by
      rw [Real.rpow_mul positive.le,Real.rpow_natCast,Real.rpow_one]
    _ = N^(rateExponent s*(s:ℝ)+1) := (Real.rpow_add positive _ _).symm
    _ = N^((2*s:Nat):ℝ) := by rw [right]
    _ = _ := by rw [Real.rpow_natCast,pow_mul]

theorem cost_numeric_iff {C v s : Nat} (positive : 0 < n) (pe : 0 < s) :
    v^s*n ≤ C^s*(n^2)^s ↔ (v:ℝ) ≤ (C:ℝ)*(n:ℝ)^rateExponent s := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast positive
  have cap : (0:ℝ) ≤ (C:ℝ)*(n:ℝ)^rateExponent s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn.le _)
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  rw [← cost_rate hn pe,← mul_assoc,← mul_pow]
  exact ⟨fun h => le_of_not_gt (fun lt =>
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt cap pe.ne') hn).not_ge h),
    fun h => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) hn.le⟩

theorem cost_at_power {C s t : Nat} (hn : 0 < n) (pos : 0 < s) (le : s ≤ t)
    (cost : Cost H n s C) : Cost H n t C := by
  obtain ⟨v,entries_cap,b⟩ := cost
  have pn : (0:ℝ) < (s:ℝ) := by exact_mod_cast pos
  have exp : rateExponent s ≤ rateExponent t := by
    unfold rateExponent
    exact sub_le_sub_left (inv_anti₀ pn (by exact_mod_cast le)) _
  have one : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  exact ⟨v,entries_cap,(cost_numeric_iff hn (pos.trans_le le)).2
    (((cost_numeric_iff hn pos).1 b).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one exp) (Nat.cast_nonneg _)))⟩

theorem cost_union_same_power {H₁ H₂ : X → Y → Z → Prop} {C D s : Nat}
    (hn : 0 < n) (pos : 0 < s)
    (covers : ∀ x y z, H x y z → H₁ x y z ∨ H₂ x y z)
    (left : Cost H₁ n s C) (right : Cost H₂ n s D) : Cost H n s (C+D) := by
  obtain ⟨v,f,b⟩ := left
  obtain ⟨w,g,c⟩ := right
  refine ⟨v+w,(f.union g).weaken (fun p => covers p.1 p.2.1 p.2.2),?_⟩
  apply (cost_numeric_iff hn pos).2
  push_cast
  rw [add_mul]
  exact add_le_add ((cost_numeric_iff hn pos).1 b) ((cost_numeric_iff hn pos).1 c)

theorem velocity_cost_increase {C D s : Nat} (h : Cost H n s C) (le : C ≤ D) :
    Cost H n s D := by
  obtain ⟨v,entries_cap,b⟩ := h
  exact ⟨v,entries_cap,b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))⟩

theorem velocity_prune (table : Table R S n) (C s : Nat) (ps : velocityExponent ≤ s)
    (solve : ∀ (L : X → Prop) (P : Y → Prop) (Q : Z → Prop)
        (_t : Table (subR R L P Q) S n) (h : Nat),
      Busy (subH H L P Q) h → (n:ℝ)^(1-eta) ≤ (h:ℝ) →
      Cost (subH H L P Q) n s C) :
    Cost H n s (C+3) := by
  let N := (n:ℝ)
  let h₀ := ⌊N^(1-eta)⌋₊
  have hn : 0 < N := by
    change (0:ℝ) < (n:ℝ)
    exact_mod_cast table.pos
  have floor_low : N^(1-eta) ≤ ((h₀+1:Nat):ℝ) := by
    exact (Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ h₀).symm
  have floor_hi : (h₀:ℝ) ≤ N^(1-eta) :=
    Nat.floor_le (Real.rpow_nonneg hn.le _)
  let sx := Classical.choice table.xs
  let sy := Classical.choice table.ys
  let sz := Classical.choice table.zs
  obtain ⟨L,P,Q,busy,transfer⟩ := Prune.prune H sx sy sz h₀
  let pruned := subtable table (from_labels sx L) (from_labels sy P) (from_labels sz Q) table.pos
  obtain ⟨v,cv,b⟩ := solve L P Q pruned (h₀+1) busy floor_low
  have ve : 0 < velocityExponent := by norm_num [velocityExponent]
  have pe := ve.trans_le ps
  have bv := (cost_numeric_iff table.pos pe).1 b
  have pow_mul : N*N^(1-eta) = N^(2-eta) := by
    calc
      _ = N^(1:ℝ)*N^(1-eta) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
  have lost : ((3*n*h₀:Nat):ℝ) ≤ 3*N^(2-eta) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    change 3*N*(h₀:ℝ) ≤ _
    calc
      _ ≤ 3*N*N^(1-eta) := mul_le_mul_of_nonneg_left floor_hi (by positivity)
      _ = _ := by rw [mul_assoc,pow_mul]
  have exp : 2-eta ≤ rateExponent s := by
    unfold rateExponent
    apply sub_le_sub_left
    have le : (velocityExponent:ℝ) ≤ (s:ℝ) := by exact_mod_cast ps
    have positive : (0:ℝ) < (velocityExponent:ℝ) := by exact_mod_cast ve
    have e : (velocityExponent:ℝ)⁻¹ = eta := by norm_num [velocityExponent,eta]
    exact (inv_anti₀ positive le).trans_eq e
  have one : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast Nat.succ_le_of_lt table.pos
  have cost := lost.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one exp) (by norm_num))
  refine ⟨_,transfer v cv,(cost_numeric_iff table.pos pe).2 ?_⟩
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_comm ((C:ℝ)*_) _]
  exact add_le_add cost bv

#print axioms cost_numeric_iff
#print axioms cost_union_same_power
#print axioms velocity_prune
end UnitCircleNetwork.Occ.Velocity7

end
end
/- End of Vel7Prune -/

/- Start of Chord7BalancedStage -/
section


/-! Every sample has an open set on which future motions are safe.
Any preconnected subset avoiding the wall meets at most one label. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

variable {B : Type} [Fintype A] {D : ℕ} {U : A → Set (Room k)}

def strict (G : Cut k) (d : Bool) : Set (Room k) := {p | assigned d (aeval p G)}

lemma strict_open (G : Cut k) (d : Bool) : IsOpen (strict G d) := by
  cases d
  · exact isOpen_lt (continuous_at_cut G) continuous_const
  exact isOpen_lt continuous_const (continuous_at_cut G)

lemma one_side (G : Cut k) {C : Set (Room k)} (conn : IsPreconnected C)
    (off : ∀ p ∈ C, aeval p G ≠ 0) {p q : Room k} (pc : p ∈ C) (qc : q ∈ C)
    {a b : Bool} (ha : p ∈ strict G a) (hb : q ∈ strict G b) : a = b := by
  have no (u v : Room k) (uc : u ∈ C) (vc : v ∈ C) (i : aeval u G < 0)
      (j : 0 < aeval v G) : False := by
    obtain ⟨z,zc,h⟩ := conn.intermediate_value uc vc (continuous_at_cut G).continuousOn
      (show (0:ℝ) ∈ Set.Icc (aeval u G) (aeval v G) from ⟨i.le,j.le⟩)
    exact off z zc h
  cases a <;> cases b
  · rfl
  · exact (no p q pc qc ha hb).elim
  · exact (no q p qc pc hb ha).elim
  rfl

def Separate (W : Cut k) (V : A → Set (Room k)) (u : A → B) : Prop :=
  ∀ C : Set (Room k), IsPreconnected C → (∀ p ∈ C, aeval p W ≠ 0) →
    ∀ a b, (V a ∩ C).Nonempty → (V b ∩ C).Nonempty → u a = u b

omit [Fintype A] in
theorem refine_separate {W : Cut k} {V : A → Set (Room k)} {u : A → B}
    (old : Separate W V u) (G : Cut k) (d : A → Bool) :
    Separate (W*G) (fun a => V a ∩ strict G (d a)) (fun a => (u a,d a)) := by
  intro C conn off a b ha hb
  have safe (z : Room k) (m : z ∈ C) : aeval z W ≠ 0 ∧ aeval z G ≠ 0 := by
    simpa only [map_mul,mul_ne_zero_iff] using off z m
  obtain ⟨p,⟨pa,pd⟩,pc⟩ := ha
  obtain ⟨q,⟨qb,qd⟩,qc⟩ := hb
  exact Prod.ext (old C conn (fun z m => (safe z m).1) a b ⟨p,pa,pc⟩ ⟨q,qb,qc⟩)
    (one_side G conn (fun z m => (safe z m).2) pc qc pd qd)

structure Stage (U : A → Set (Room k)) (j D : ℕ) where
  Label : Type
  finite : Fintype Label
  count : @Fintype.card Label finite ≤ 2^j
  u : A → Label
  mass : ∀ b, 2^j * (piece u b).card ≤ Fintype.card A + 2^j
  W : Cut k
  nz : W ≠ 0
  degree : W.totalDegree ≤ D
  x : A → Room k
  V : A → Set (Room k)
  opened : ∀ a, IsOpen (V a)
  sub : ∀ a, V a ⊆ U a
  inside : ∀ a, x a ∈ V a
  off : ∀ a p, p ∈ V a → aeval p W ≠ 0
  sep : Separate W V u

theorem initial (x : A → Room k) (opened : ∀ a, IsOpen (U a)) (inside : ∀ a, x a ∈ U a) :
    Nonempty (Stage U 0 D) := by
  refine ⟨{ Label := Unit, finite := inferInstance, count := by simp,
            u := fun _ => (), mass := ?_, W := 1, nz := one_ne_zero, degree := by simp,
            x := x, V := U, opened := opened, sub := fun _ => Set.Subset.rfl,
            inside := inside, off := ?_, sep := ?_ }⟩
  · intro b
    simp [piece]
  · intro a p _
    simp
  intro _ _ _ _ _ _ _
  rfl

#print axioms refine_separate
#print axioms initial
end Chord7.Flexible

end
end
/- End of Chord7BalancedStage -/

/- Start of Local7SiteBudget -/
section


/-! Every tested pair carries its two edge costs and four inverse
entries. Adding the two site coordinates gives exactly eight choices
per pair in the common family. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α E : Type} {c : E → α → Fin 2 → F} {i : α} {s : Finset E} {B C : Nat}

abbrev PairSlot := (Fin 2 × Fin 2) ⊕ Fin 2
abbrev SiteSlot := PairSlot ⊕ Fin 2

def edgeOfPair (u : E × E) (j : Fin 2) : E := ![u.1,u.2] j

def pairCharge (edgePrice : E → F) (c : E → α → Fin 2 → F) (i : α) (u : E × E) :
    PairSlot → F
  | .inl j => inverseEntry c i u j
  | .inr j => edgePrice (edgeOfPair u j)

def siteCharge (x : Fin 2 → F) (edgePrice : E → F) (c : E → α → Fin 2 → F)
    (i : α) (u : E × E) : SiteSlot → F
  | .inl j => pairCharge edgePrice c i u j
  | .inr j => x j

def pairPrice (p : Spot F) (edgePrice : E → F) (c : E → α → Fin 2 → F) (i : α)
    (u : E × E) : Nat :=
  univ.sup (fun j => poleAt p (pairCharge edgePrice c i u j))

def coordinateCost (p : Spot F) (x : Fin 2 → F) : Nat :=
  max (poleAt p (x 0)) (poleAt p (x 1))

def pairPercentile (p : Spot F) (edgePrice : E → F) (c : E → α → Fin 2 → F) (i : α)
    (s : Finset E) : Nat :=
  percentile (invertiblePairs s (fun a b => pairDet c i a b ≠ 0)) (pairPrice p edgePrice c i)

def siteBudget (p : Spot F) (x : Fin 2 → F) (edgePrice : E → F) (c : E → α → Fin 2 → F)
    (i : α) (s : Finset E) : Nat :=
  max (coordinateCost p x) (pairPercentile p edgePrice c i s)

theorem coordinate_le_site (p : Spot F) (x : Fin 2 → F) (edgePrice : E → F) (j : Fin 2) :
    poleAt p (x j) ≤ siteBudget p x edgePrice c i s := by
  apply le_trans _ (le_max_left ..)
  fin_cases j
  · exact le_max_left ..
  · exact le_max_right ..

private theorem coordinate_attained (p : Spot F) (x : Fin 2 → F) :
    ∃ j, coordinateCost p x = poleAt p (x j) := by
  unfold coordinateCost
  rcases max_cases (poleAt p (x 0)) (poleAt p (x 1)) with h | h
  · exact ⟨0,h.1⟩
  · exact ⟨1,h.1⟩

private theorem pair_price_hit (p : Spot F) (edgePrice : E → F) (u : E × E) :
    ∃ j, pairPrice p edgePrice c i u = poleAt p (pairCharge edgePrice c i u j) := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup (univ : Finset PairSlot) univ_nonempty
    (fun j => poleAt p (pairCharge edgePrice c i u j))
  exact ⟨j,e⟩

private theorem pair_price_le (p : Spot F) (edgePrice : E → F) (u : E × E) (j : PairSlot) :
    poleAt p (pairCharge edgePrice c i u j) ≤ pairPrice p edgePrice c i u :=
  le_sup (f:=fun j => poleAt p (pairCharge edgePrice c i u j)) (mem_univ j)

private theorem site_charge_height {x : Fin 2 → F} {edgePrice : E → F} (u : E × E)
    (hx : ∀ j, height (x j) ≤ B) (he : height (edgePrice u.1) ≤ C)
    (hr : height (edgePrice u.2) ≤ C)
    (a : ∀ j, height (c u.1 i j) ≤ B) (b : ∀ j, height (c u.2 i j) ≤ B) :
    ∀ j, height (siteCharge x edgePrice c i u j) ≤ max (5*B) C := by
  rintro ((jk | k) | k)
  · exact (inverse_entry_height u a b jk).trans (le_max_left ..)
  · have h : height (edgePrice (edgeOfPair u k)) ≤ C := by
      fin_cases k
      · exact he
      · exact hr
    exact h.trans (le_max_right ..)
  · exact (hx k).trans ((by omega : B ≤ 5*B).trans (le_max_left ..))

theorem site_budget_dominated (P : Finset (Spot F)) {x : Fin 2 → F} {edgePrice : E → F}
    (hx : ∀ j, height (x j) ≤ B)
    (positive : (invertiblePairs s (fun a b => pairDet c i a b ≠ 0)).Nonempty)
    (h : ∀ e ∈ s, ∀ j, height (c e i j) ≤ B) (edgeHeight : ∀ e ∈ s, height (edgePrice e) ≤ C) :
    Dominated P (fun p => siteBudget p.val x edgePrice c i s) (max (5*B) C) 80 := by
  let G := invertiblePairs s (fun a b => pairDet c i a b ≠ 0)
  let J := G × SiteSlot
  let y : J → F := fun u => siteCharge x edgePrice c i u.1.val u.2
  have card : Fintype.card J = G.card*8 := by simp [J,Fintype.card_prod,Fintype.card_sum]
  refine ⟨J,inferInstance,y,by rw [card]; exact Nat.mul_pos (card_pos.mpr positive) (by decide),?_,?_⟩
  · rintro ⟨⟨u,um⟩,jk⟩
    obtain ⟨⟨a,b⟩,_⟩ := by simpa only [G,invertiblePairs,mem_filter,mem_product] using um
    exact site_charge_height u hx (edgeHeight _ a) (edgeHeight _ b) (h _ a) (h _ b) jk
  · intro p
    let v := siteBudget p.val x edgePrice c i s
    let written := (univ : Finset J).filter (fun j => v ≤ poleAt p.val (y j))
    have compare (A : Finset (E × E)) (inc : A ⊆ G)
        (slot : ∀ u : A, ∃ k, v ≤ poleAt p.val (siteCharge x edgePrice c i u.val k)) :
        A.card ≤ written.card := by
      choose k hk using slot
      let zip (u : A) : written :=
        ⟨(⟨u.val,inc u.property⟩,k u),mem_filter.mpr ⟨mem_univ _,hk u⟩⟩
      have inj : Function.Injective zip := fun u w e =>
        Subtype.ext (congrArg (fun a : written => a.val.1.val) e)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective zip inj
    rw [card]
    change G.card*8 ≤ 80*written.card
    obtain base | rare := max_cases (coordinateCost p.val x) (pairPercentile p.val edgePrice c i s)
    · have count := compare G subset_rfl (fun u => by
        obtain ⟨j,h⟩ := coordinate_attained p.val x
        exact ⟨.inr j,(base.1.trans h).le⟩)
      omega
    · let W := G.filter (fun q => pairPercentile p.val edgePrice c i s ≤ pairPrice p.val edgePrice c i q)
      have ample : G.card ≤ 10*W.card := percentile_at_least G (pairPrice p.val edgePrice c i)
      have count := compare W (filter_subset ..) (fun u => by
        obtain ⟨j,e⟩ := pair_price_hit (c:=c) (i:=i) p.val edgePrice u.val
        exact ⟨.inl j,rare.1.le.trans (((mem_filter.mp u.property).2).trans_eq e)⟩)
      omega

theorem site_budget_hit (p : Spot F) (x : Fin 2 → F) (edgePrice : E → F) :
    Hit p (siteBudget p x edgePrice c i s) := by
  unfold siteBudget
  obtain h | h := max_cases (coordinateCost p x) (pairPercentile p edgePrice c i s)
  · rw [h.1]
    obtain ⟨j,e⟩ := coordinate_attained p x
    exact ⟨x j,e.symm⟩
  · rw [h.1]
    by_cases hq : pairPercentile p edgePrice c i s = 0
    · exact ⟨0,(pole_zero p).trans hq.symm⟩
    · obtain ⟨u,_,cost⟩ := percentile_attained _ (pairPrice p edgePrice c i)
        (show 0 < pairPercentile p edgePrice c i s by omega)
      obtain ⟨j,pole⟩ := pair_price_hit (c:=c) (i:=i) p edgePrice u
      exact ⟨pairCharge edgePrice c i u j,pole.symm.trans cost⟩

theorem site_budget_solves (p : Spot F) (x : Fin 2 → F) (edgePrice : E → F) (size : 3 ≤ s.card)
    (spread : ∀ U ⊆ s, 3 ≤ U.card → ∃ a ∈ U, ∃ b ∈ U, pairDet c i a b ≠ 0)
    {U : Finset E} (loss : 10*(s \ U).card ≤ s.card) :
    SolvesAt p c i (U.filter (fun e => poleAt p (edgePrice e) ≤ siteBudget p x edgePrice c i s))
      (siteBudget p x edgePrice c i s) := by
  obtain ⟨a,ha,b,hb,ok,small⟩ := percentile_survives s U (fun a b => pairDet c i a b ≠ 0)
    size loss (three_determinants spread) (pairPrice p edgePrice c i)
  have good : pairDet c i a b ≠ 0 := (mem_invertiblePairs.mp ok).2.2
  have cap : pairPrice p edgePrice c i (a,b) ≤ siteBudget p x edgePrice c i s :=
    small.trans (le_max_right ..)
  have ca : poleAt p (edgePrice a) ≤ siteBudget p x edgePrice c i s :=
    (pair_price_le (c:=c) (i:=i) p edgePrice (a,b) (.inr 0)).trans cap
  have cb : poleAt p (edgePrice b) ≤ siteBudget p x edgePrice c i s :=
    (pair_price_le (c:=c) (i:=i) p edgePrice (a,b) (.inr 1)).trans cap
  have ci : inverseCost p c i (a,b) ≤ siteBudget p x edgePrice c i s := by
    unfold inverseCost
    exact Finset.sup_le (fun j _ => (pair_price_le (c:=c) (i:=i) p edgePrice (a,b) (.inl j)).trans cap)
  intro y Z z j
  have tight := inverse_solves p (a,b) good (mem_filter.mpr ⟨ha,ca⟩)
    (mem_filter.mpr ⟨hb,cb⟩) y Z z j
  exact tight.trans (Nat.add_le_add_left ci _)

theorem fixed_site_budgets {β : Type} [Fintype β] [DecidableEq α]
    {V : Finset α} {H : Finset E} {supp : E → Finset α}
    {g : E → β → F} {pin : Finset (α × Fin 2)} {G : (α × Fin 2) → β → F} {D : Nat}
    (matrix : FixedMatrix V H supp c g pin G D B) (site : α → Fin 2 → F) (edgePrice : E → F)
    (height_at : ∀ i ∈ V, ∀ j, height (site i j) ≤ B)
    (edge_height : ∀ e ∈ H, height (edgePrice e) ≤ C) (P : Finset (Spot F)) :
    ∃ S : P → α → Nat,
      (∀ p i j, poleAt p.val (site i j) ≤ S p i) ∧
      (∀ p i, Hit p.val (S p i)) ∧
      ∀ i ∈ V, Dominated P (fun p => S p i) (max (5*B) C) 80 ∧
        ∀ (p : P) (U : Finset E), 10*((starAt H supp i) \ U).card ≤ (starAt H supp i).card →
          SolvesAt p.val c i (U.filter (fun e => poleAt p.val (edgePrice e) ≤ S p i)) (S p i) := by
  let S := fun p : P => fun i => siteBudget p.val (site i) edgePrice c i (starAt H supp i)
  refine ⟨S,fun p i j => coordinate_le_site p.val (site i) edgePrice j,
    fun p i => site_budget_hit p.val (site i) edgePrice,?_⟩
  intro i hi
  let s := starAt H supp i
  have hd : 0 < D := by
    by_contra! hn
    have h := matrix.design.full i hi
    rw [show D = 0 by omega,zero_mul] at h
    exact (card_pos.mpr ⟨i,hi⟩).not_ge h
  have hs : 8 ≤ s.card := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_comm D 8]
    exact matrix.big.trans (matrix.design.full i hi)) hd
  have spread : ∀ U ⊆ s, 3 ≤ U.card → ∃ a ∈ U, ∃ b ∈ U, pairDet c i a b ≠ 0 :=
    matrix.spread i hi
  obtain ⟨a,ha,b,hb,ab⟩ := spread s subset_rfl (by omega)
  have pos : (invertiblePairs s (fun a b => pairDet c i a b ≠ 0)).Nonempty :=
    ⟨(a,b),mem_invertiblePairs.mpr ⟨ha,hb,ab⟩⟩
  have entry (e : E) (he : e ∈ s) (j : Fin 2) : height (c e i j) ≤ B := by
    obtain ⟨eH,ie⟩ := mem_filter.mp he
    exact matrix.low e eH i ie j
  exact ⟨site_budget_dominated P (height_at i hi) pos entry
    (fun e he => edge_height e (mem_filter.mp he).1),
    fun p U loss => site_budget_solves p.val (site i) edgePrice (by omega : 3 ≤ s.card) spread loss⟩

#print axioms site_budget_dominated
#print axioms site_budget_solves
#print axioms fixed_site_budgets
end Panel5.Block7.Places7
end

end
/- End of Local7SiteBudget -/

/- Start of Local7Last -/
section

/-! From uniform payment for every choice of failing thresholds, recover a simultaneous last-failure bound without choosing a minor or fixing a uniformizer. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable {J : Type} [Fintype J]

lemma weight {u : J → ℕ} (j : J) : u j ≤ ∑ i, u i :=
  single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma paid_threshold (bad : J → ℕ → Prop) [∀ p k, Decidable (bad p k)]
    (pay : ∀ w : J → ℕ, (∑ p, if bad p (w p) then w p + 1 else 0) ≤ B) :
    ∃ a : J → ℕ, (∑ p, a p) ≤ B ∧ ∀ p h, a p ≤ h → ¬bad p h := by
  have bounded (p : J) (h : ℕ) (v : bad p h) : h+1 ≤ B := by
    have u := (weight (u:=fun i => if bad i h then h+1 else 0) p).trans (pay (fun _ => h))
    simpa only [if_pos v] using u
  let charge := fun (p : J) (h : ℕ) => if bad p h then h+1 else 0
  have chooseBest (p : J) : ∃ h, ∀ k, bad p k → k < charge p h := by
    obtain ⟨h,m,z⟩ := exists_max_image (range (B+1)) (charge p)
      (nonempty_range_iff.mpr (by omega))
    refine ⟨h,fun k b => ?_⟩
    have v := z k (mem_range.mpr (lt_trans (bounded p k b) (Nat.lt_succ_self _)))
    exact Nat.lt_of_succ_le (by simpa only [charge,if_pos b] using v)
  choose h best using chooseBest
  exact ⟨fun p => charge p (h p),pay h,fun p k u v => (best p k v).not_ge u⟩

lemma outside_threshold (bad : J → ℕ → Prop) [∀ p k, Decidable (bad p k)] (a : J → ℕ)
    (pay : ∀ w : J → ℕ, (∑ p, if a p ≤ w p ∧ bad p (w p) then w p + 1 else 0) ≤ B) :
    ∃ b : J → ℕ, (∀ p, a p ≤ b p) ∧ (∑ p, b p) ≤ (∑ p, a p) + B ∧
      ∀ p h, b p ≤ h → ¬bad p h := by
  obtain ⟨u,t,v⟩ := paid_threshold (fun p k => a p ≤ k ∧ bad p k) pay
  refine ⟨fun p => a p + u p, fun _ => Nat.le_add_right ..,?_,?_⟩
  · rw [sum_add_distrib]
    exact Nat.add_le_add_left t _
  intro p h m e
  exact v p h ((Nat.le_add_left ..).trans m) ⟨(Nat.le_add_right ..).trans m,e⟩
#print axioms outside_threshold
end Panel5.Block7.Places7
end

end
/- End of Local7Last -/

/- Start of Chord7JetProjection -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

theorem Separates.subchart (h : Separates Q p D) :
    ∃ E ⊆ D, Chart Q p E := by
  let A := D.powerset.filter (Separates Q p)
  have hd : D ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨E,e,min⟩ := exists_min_image A Finset.card ⟨_,hd⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp e
  refine ⟨E,mem_powerset.mp sub,sep,?_⟩
  intro a
  have each (i : E) : ∃ u, Q.J u = 0 ∧
      ∀ j : E, p u j.val = if j=i then a i.val else 0 := by
    have fail : ¬Separates Q p (E.erase i.val) := by
      intro hh
      exact (card_erase_lt_of_mem i.property).not_ge
        (min _ (mem_filter.mpr ⟨mem_powerset.mpr
          ((erase_subset _ _).trans (mem_powerset.mp sub)),hh⟩))
    unfold Separates at fail
    push Not at fail
    obtain ⟨x,l,k,t⟩ := fail
    have nz : p x i.val ≠ 0 := by
      intro z
      apply t (sep x l _)
      intro j hj
      by_cases u : j = i.val
      · rwa [u]
      exact k j (mem_erase.mpr ⟨u,hj⟩)
    refine ⟨(a i.val / p x i.val) • x,by rw [map_smul,l,smul_zero],?_⟩
    intro j
    rw [map_smul, Pi.smul_apply,smul_eq_mul]
    split
    · subst j
      exact div_mul_cancel₀ _ nz
    rename_i ne
    rw [k _ (mem_erase.mpr ⟨fun eq => ne (Subtype.ext eq),j.property⟩), mul_zero]
  choose g r u using each
  refine ⟨∑ i : E, g i, by simp [r],?_⟩
  intro j hj
  let t : E := ⟨j,hj⟩
  rw [map_sum, Finset.sum_apply]
  change ∑ i : E, p (g i) t.val = a t.val
  simp [u]

def selected (Q : Quad K V W) (p : V →ₗ[K] U → K) (D : Finset U) :
    LinearMap.ker Q.J →ₗ[K] (D → K) where
  toFun u i := p u.val i.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem Chart.rank (h : Chart Q p D) :
    D.card = Module.finrank K (LinearMap.ker Q.J) := by
  have bij : Function.Bijective (selected Q p D) := by
    constructor
    · intro u v eq
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply h.sep
      · rw [map_sub,LinearMap.mem_ker.mp u.property,LinearMap.mem_ker.mp v.property,sub_self]
      intro i hi
      rw [map_sub,Pi.sub_apply,sub_eq_zero]
      exact congrFun eq ⟨i,hi⟩
    intro b
    obtain ⟨w,m,n⟩ := h.fill (fun i => if hi : i∈D then b ⟨i,hi⟩ else 0)
    refine ⟨⟨w,m⟩,funext fun j => ?_⟩
    change p w j.val = b j
    simpa only [dif_pos j.property] using n j.val j.property
  simpa [Module.finrank_pi] using (LinearEquiv.ofBijective _ bij).finrank_eq.symm

theorem Chart.pin (h : Chart Q p D) (hx : x 0 = 0) :
    Separates (repeated Q p D x s) (repeatProjection p s) D := by
  intro b ker onD
  obtain ⟨e,r⟩ := RepeatKer.mp ker
  have kill : ∀ n < s, pad b n = (0 : ℕ → V) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro lt
      refine sameAt h hx (fun i hi => ih i hi (hi.trans lt)) ?_ ?_
      · rw [e n lt]
        simp [linearPart, convolution]
      intro i hi
      simp only [Pi.zero_apply, map_zero]
      by_cases en : n = 0
      · subst n
        exact onD i hi
      exact r n lt en i hi
  funext i
  simpa using kill i i.isLt

theorem Chart.release [CharZero K] (h : Chart Q p D) (l : Stall Q p D a x s) :
    ∃ E ⊆ D, E.card < D.card ∧
      Chart (repeated Q p D x s) (repeatProjection p s) E := by
  obtain ⟨E,sub,g⟩ := (h.pin (s:=s) l.zero).subchart
  refine ⟨E,sub,?_,g⟩
  by_contra! le
  have eq := eq_of_subset_of_card_le sub le
  subst E
  obtain ⟨b,j,k⟩ := g.fill (rational K a)
  obtain ⟨t,z⟩ := RepeatKer.mp j
  apply recover h l t
  intro n lt i hi
  split
  · subst n
    exact k i hi
  exact z n lt (by assumption) i hi

#print axioms Chart.rank
#print axioms Chart.release
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetProjection -/

/- Start of Chord7RichBill -/
section

/-! Incidence price with natural, rounded square root scale H.
No restriction on n relative to R is needed. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}

lemma absorb {i p v g : ℕ} (square : i^2 ≤ p*(i+v)) (cost : p*v ≤ g^2) :
    i ≤ p + g := by
  by_contra! q
  nlinarith [Nat.mul_lt_mul_of_pos_right q (show 0 < i by omega),
    Nat.mul_le_mul_left g (show g ≤ i by omega)]

lemma price_product {m p s r : ℕ} (rp : 1 ≤ R) (pr : 1 ≤ r)
    (sz : n ≤ R*H^2) (pairs : p * R ≤ n*T*r) (thin : r*s ≤ 2*m^2) :
    p*(s*L) ≤ (m*((L+T)*H))^2 := by
  apply Nat.le_of_mul_le_mul_right (c:=R*r) _ (Nat.mul_pos rp pr)
  calc
    _ = (p*R)*(r*s)*L := by ring
    _ ≤ (R*H^2*T*r)*(2*m^2)*L := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (pairs.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_right T sz))) thin)
    _ = (2*T*L) * (m^2*H^2*(R*r)) := by ring
    _ ≤ (L+T)^2 * (m^2*H^2*(R*r)) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

def coeffA (T L H : ℕ) := L + (L+T)*H
def coeffB (T L r : ℕ) := (L*T+T+1)*r

variable [Fintype A] [Fintype B]

omit [Fintype B] in
lemma squares_bound (w : Split P k R T c) (many : R^k ≤ Fintype.card A) :
    R^k * squares c ≤ 2 * (Fintype.card A)^2 := by
  unfold squares
  rw [mul_sum]
  have cost (t : K) (_ : t ∈ names c) :
      R^k * (bucket c t).card^2 ≤ (2*Fintype.card A)*(bucket c t).card := by
    rw [pow_two,←mul_assoc]
    apply Nat.mul_le_mul_right
    exact (w.balance t).trans (by omega)
  apply (sum_le_sum cost).trans
  rw [←mul_sum,total_size,pow_two,mul_assoc]

theorem varying_cost (w : Split P k R T c) (rp : 1 ≤ R) (sz : n ≤ R*H^2)
    (few : ∀ a z, a ≠ z → shared Q Q a z ≤ L) (nb : Fintype.card B ≤ n)
    (many : R^k ≤ Fintype.card A) :
    hits (varying Q P c) univ ≤ n*T*R^k + Fintype.card A*((L+T)*H) := by
  have pairs := pairs_le w nb
  have pr : 1 ≤ R^k := Nat.one_le_pow _ _ rp
  have cap := price_product (L:=L) rp pr sz pairs (squares_bound w many)
  refine (absorb (mixed_square few P c) cap).trans ?_
  apply Nat.add_le_add_right
  exact (Nat.le_mul_of_pos_right _ rp).trans pairs

theorem price (w : Split P k R T c) (rp : 1 ≤ R) (sz : n ≤ R*H^2)
    (few : ∀ a z, a ≠ z → shared Q Q a z ≤ L) (nb : Fintype.card B ≤ n)
    (sub : ∀ a b, Q a b → P a b) (ef : Exceptions Q P L) :
    hits Q univ ≤ Fintype.card A * coeffA T L H + n * coeffB T L (R^k) := by
  by_cases many : R^k ≤ Fintype.card A
  · rw [split_hits Q P c]
    refine (Nat.add_le_add (fixed_hits w sub ef nb) (varying_cost w rp sz few nb many)).trans ?_
    unfold coeffA coeffB
    exact (Nat.le_add_right _ (n*R^k)).trans_eq (by ring)
  have small := Nat.le_of_not_ge many
  calc
    _ ≤ ∑ _a : A, n := sum_le_sum (fun a _ => (row_le Q a).trans nb)
    _ = n*Fintype.card A := by rw [sum_const,smul_eq_mul,card_univ,mul_comm]
    _ ≤ n*coeffB T L (R^k) := Nat.mul_le_mul_left n
      (small.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    _ ≤ _ := Nat.le_add_left ..

#print axioms price
end Chord7.Rich

end
end
/- End of Chord7RichBill -/

/- Start of QE7MorseSplit -/
section

/-! Polynomial sign partition for an arbitrary finite matrix from a strictly balanced perturbation theorem. All counting takes place on the original sites. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open MvPolynomial
variable {A B : Type} [Fintype A] [Fintype B] {P : A → B → Prop}
  {k d : ℕ} {x : A → Room (Fin k)}

def StrictCuts (k h : ℕ) (A : Type) [Fintype A] :=
  ∀ (x : A → Room (Fin k)) (U : A → Set (Room (Fin k))),
    (∀ a, IsOpen (U a)) → (∀ a, x a ∈ U a) →
    ∃ (W : Poly (Fin k)) (y : A → Room (Fin k)),
      W ≠ 0 ∧ W.totalDegree ≤ 6*k^2*2^h ∧
      (∀ a, y a ∈ U a ∧ aeval (y a) W ≠ 0) ∧
      ∀ p, (2^h)^k * (univ.filter fun a => y a ∈ chamber W p).card ≤ Fintype.card A+(2^h)^k

def tariff (k d : ℕ) := amount k (6*k^2) d

theorem split {h : ℕ} (cut : StrictCuts k h A) (D : Display x P d) :
    ∃ c : A → Set (Room (Fin k)), Split P k (2^h) (tariff k d) c := by
  obtain ⟨f,U,deg,op,v,test⟩ := neighborhoods D
  obtain ⟨W,y,_,sz,u,bal⟩ := cut x U op v
  have inside (a : A) : y a ∈ domain W := (u a).2
  have r : 1 ≤ 2^h := Nat.one_le_two_pow
  have align : k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
  refine ⟨fun a => chamber W (y a),?_,?_,?_⟩
  · exact (cells_bound inside).trans ((bill_bound align r sz).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  · intro t
    by_cases e : ∃ a, chamber W (y a) = t
    · obtain ⟨a,rfl⟩ := e
      apply le_trans _ (bal (y a))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro b m
      have l := (mem_filter.mp m).2
      exact mem_filter.mpr ⟨mem_univ _,l ▸ mem_connectedComponentIn (inside b)⟩
    · simp [show ∀ a, chamber W (y a) ≠ t from fun _ q => e ⟨_,q⟩]
  · intro b
    have w := count_union r sz inside (D.tests b) (D.size b) f
      (fun i m => (deg _).trans (Nat.mul_le_mul_left _ (D.deg b _ m))) (fun i => P i b)
    rw [Fintype.card_fin] at w
    apply w
    intro a a' m
    apply D.decide
    intro q j
    exact (test _ _ (u a).1 _ _ j).trans ((m _ j).trans (test _ _ (u a').1 _ _ j).symm)
#print axioms split
end Morse7
end

end
/- End of QE7MorseSplit -/

/- Start of Extract7Quota -/
section

/-! Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

theorem mapped (A:Submodule ℝ E) (g:E→ₗ[ℝ] F) :
    finrank ℝ (A.map g) + finrank ℝ ↥(A ⊓ g.ker)=finrank ℝ A := by
  have a:=LinearMap.finrank_range_add_finrank_ker (g.domRestrict A)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at a
  have e:=(Submodule.equivMapOfInjective _ A.subtype_injective (g.ker.comap A.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rwa [e] at a

theorem collapsed (f:R→ₗ[ℝ]E) (g:E→ₗ[ℝ] F) :
    finrank ℝ (g.comp f).ker=finrank ℝ f.ker+finrank ℝ ↥(f.range ⊓ g.ker) := by
  have a:=mapped f.range g
  rw [←LinearMap.range_comp] at a
  have r:=LinearMap.finrank_range_add_finrank_ker f
  have u:=LinearMap.finrank_range_add_finrank_ker (g.comp f)
  omega

abbrev Seq (E:Type) [AddCommGroup E] [Module ℝ E] := Fin (finrank ℝ E)→ℝ

def worth (p:ℕ) (V:Finset α) (T:α→R→ₗ[ℝ]E) (g:E→ₗ[ℝ]Seq E) :=
  V.card * finrank ℝ g.range + p * ∑i∈V,finrank ℝ (g.comp (T i)).ker

theorem maximize (T:α→R→ₗ[ℝ]E) (V:Finset α) (p:ℕ) :
    ∃g:E→ₗ[ℝ]Seq E,∀h:E→ₗ[ℝ]Seq E,worth p V T h ≤ worth p V T g := by
  let a:=V.card * finrank ℝ E + p*(V.card * finrank ℝ R)
  let P (k:ℕ):=∃g:E→ₗ[ℝ]Seq E,worth p V T g = k
  have cap (g:E→ₗ[ℝ]Seq E) : worth p V T g≤a:=by
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (LinearMap.finrank_range_le g))
    apply Nat.mul_le_mul_left
    simpa using sum_le_sum (s:=V) (fun i _=>Submodule.finrank_le (g.comp (T i)).ker)
  obtain ⟨g,b⟩:=Nat.findGreatest_spec (cap 0) (show P (worth p V T 0) from ⟨0,rfl⟩)
  refine ⟨g,fun h=>?_⟩
  rw [b]
  exact le_of_not_gt fun x=>Nat.findGreatest_is_greatest x (cap h) ⟨h,rfl⟩

#print axioms maximize
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

theorem stable (T:α→R→ₗ[ℝ]E) (h:V.Nonempty) (p:ℕ) :
    ∃g:E→ₗ[ℝ]Seq E,finrank ℝ g.ker≤p*finrank ℝ R ∧
      Frames.Stable V (fun i=>(g.comp (T i)).range) p := by
  obtain ⟨g,m⟩:=maximize T V p
  refine ⟨g,?_,?_⟩
  · let b: E ≃ₗ[ℝ] Seq E:=(finBasis ℝ E).equivFun
    have a:=m b.toLinearMap
    unfold worth at a
    rw [LinearMap.finrank_range_of_inj (show Function.Injective b.toLinearMap from b.injective)] at a
    have y:(∑i∈V,finrank ℝ (g.comp (T i)).ker) ≤ V.card*finrank ℝ R := by
      simpa using sum_le_sum (s:=V) (fun i _=>Submodule.finrank_le (g.comp (T i)).ker)
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
    have b:=congrArg (V.card*·) (LinearMap.finrank_range_add_finrank_ker g)
    linarith only [b,(Nat.le_add_right _ _).trans a,Nat.mul_le_mul_left p y]
  intro W
  obtain ⟨U,k⟩:=Submodule.exists_isCompl W
  let H:=U.projection W k.symm
  have e:H.ker=W:=Submodule.ker_projection k.symm
  have v:=m (H.comp g)
  unfold worth at v
  have q (i):finrank ℝ ((H.comp g).comp (T i)).ker =
      finrank ℝ (g.comp (T i)).ker+finrank ℝ ↥((g.comp (T i)).range ⊓ W):=by
    rw [←e]
    exact collapsed (g.comp (T i)) H
  simp only [q,sum_add_distrib] at v
  have w:=collapsed g H
  rw [e] at w
  have l:finrank ℝ g.range ≤ finrank ℝ (H.comp g).range + finrank ℝ W:=by
    have a:=LinearMap.finrank_range_add_finrank_ker g
    have b:=LinearMap.finrank_range_add_finrank_ker (H.comp g)
    have c:=Submodule.finrank_mono (show g.range ⊓ W ≤ W from inf_le_right)
    omega
  linarith only [v,Nat.mul_le_mul_left V.card l]

#print axioms stable
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

def owe (W:α→Submodule ℝ E) (S:Finset α) :=
  (∑i∈S,finrank ℝ (W i))-finrank ℝ (Frames.total S W)

/-- Real version of A1Many104 lines 505–555; only a single image rank is needed. -/
def addUp (S:Finset α) (W:α→Submodule ℝ E) : ((i:S)→W i.val)→ₗ[ℝ]E:=
  ∑i:S,(W i.val).subtype.comp (LinearMap.proj i)

theorem addUp_apply (S:Finset α) (W:α→Submodule ℝ E) (x:(i:S)→W i.val) :
    addUp S W x=∑i:S,(x i).val:=by rw [addUp,LinearMap.sum_apply];rfl

theorem addUp_spans (S:Finset α) (W:α→Submodule ℝ E) :
    Frames.total S W ≤ (addUp S W).range := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi x hx
  let j : S := ⟨i,hi⟩
  refine ⟨Pi.single j (⟨x,hx⟩:W j.val),?_⟩
  rw [addUp_apply,sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ ne
    rw [Pi.single_eq_of_ne ne]
    rfl
  intro m;exact (m (mem_univ _)).elim

theorem loss_le {W:α→Submodule ℝ E} {S:Finset α} (f:α→R→ₗ[ℝ]E)
    (inside:∀i∈S,∀x,f i x∈W i)
    (zero:∀x,∑i∈S,f i x=0) {j:α} (hj:j∈S) :
    finrank ℝ (f j).range ≤ owe W S := by
  let A:=addUp S W
  let G:R→ₗ[ℝ]((i:S)→W i.val):=
    LinearMap.pi fun i=>(f i).codRestrict _ (inside _ i.property)
  have c:G.range≤A.ker:=by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,addUp_apply]
    exact (sum_coe_sort S (fun i=>f i x)).trans (zero x)
  let z:S:=⟨j,hj⟩
  let e:((i:S)→W i.val)→ₗ[ℝ]E:=(W j).subtype.comp (LinearMap.proj z)
  have u:finrank ℝ (f j).range ≤ finrank ℝ A.ker:=by
    have eq:(f j).range=G.range.map e:=(LinearMap.range_comp G e)
    rw [eq]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono c)
  have a:=Submodule.finrank_mono (addUp_spans S W)
  have m:=LinearMap.finrank_range_add_finrank_ker A
  rw [finrank_pi_fintype ℝ (M:=fun i:S=> ↥(W i.val)),sum_coe_sort S (fun i=>finrank ℝ (W i))] at m
  unfold owe
  change finrank ℝ (Frames.total S W) ≤ finrank ℝ A.range at a
  omega

#print axioms loss_le
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι:Type} {H:Finset ι} {s:ι→Finset α} {W:α→Submodule ℝ E}
    {d:α→ℕ} {r:Finset α→ℕ} {b:α→α→ℝ}

theorem read (h:Ledger V p d r b) {S:Finset α} (hs:S⊆V) :
    (((∑i∈S,d i)-r S:ℕ):ℝ) ≤ ∑ x∈S.offDiag,b x.1 x.2:=by
  by_cases a: r S ≤ ∑i∈S,d i
  · have l:=h.slice (m:=2*((∑i∈S,d i)-r S)) hs (by omega)
    push_cast [a] at l ⊢
    linarith
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge a),Nat.cast_zero]
  exact sum_nonneg (fun x _=>h.nn _ _)

/-- Charge every edge separately; compare A1Many104, lines 397–434. -/
theorem charge (h:Ledger V p (fun i=>finrank ℝ (W i))
    (fun S=>finrank ℝ (Frames.total S W)) b)
    (uq:Frames.Unique H s) (inc:∀e∈H,s e⊆V) :
    p*(∑e∈H,owe W (s e)) ≤ 2*V.card*(∑i∈V,finrank ℝ (W i)) := by
  let f:= fun x:α×α=>b x.1 x.2
  have dis:(H:Set ι).PairwiseDisjoint (fun e=>(s e).offDiag):=by
    intro e he k hk ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,c,u⟩:=mem_offDiag.mp hx
    obtain ⟨z,w,_⟩:=mem_offDiag.mp hy
    exact ne (uq e he k hk _ _ u a c z w)
  have i:H.biUnion (fun e=>(s e).offDiag)⊆V×ˢV:=by
    intro x hx
    obtain ⟨e,he,r⟩:=mem_biUnion.mp hx
    obtain ⟨a,c,_⟩:=mem_offDiag.mp r
    exact mem_product.mpr ⟨inc e he a,inc e he c⟩
  have l:=sum_le_sum_of_subset_of_nonneg (f:=f) i (fun _ _ _=>h.nn _ _)
  rw [sum_biUnion dis,sum_product] at l
  have t: (∑e∈H,(owe W (s e):ℝ)) ≤ ∑i∈V,∑j∈V,b i j :=
    (sum_le_sum (fun e he=>read h (inc _ he))).trans l
  exact_mod_cast (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg p)).trans h.bound

theorem owed_other [DecidableEq α] {S:Finset α} {i:α} (hi:i∈S) :
    owe W S ≤ ∑j∈ S.erase i,finrank ℝ (W j) := by
  have h:=Submodule.finrank_mono (Frames.into_total W hi)
  have a:=add_sum_erase S (fun j=>finrank ℝ (W j)) hi
  unfold owe
  omega

#print axioms charge
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι:Type} {H:Finset ι} {s:ι→Finset α} {W:α→Submodule ℝ E}
    {d:α→ℕ} {r:Finset α→ℕ} {b:α→α→ℝ}
variable [DecidableEq α] {D h:ℕ}

def few (W:α→Submodule ℝ E) (A:Finset ι) (s:ι→Finset α) (h:ℕ) (i:α) :=
  ((A1.starAt A s i).filter fun e=>2*owe W (s e)+h<finrank ℝ (W i)).card ≤ 2

theorem fiberwise (a:A1.Data V H s D) (i:α) (tri:∀e∈H,3≤(s e).card) :
    (A1.starAt H s i).card ≤ V.card ∧
    ∑e∈A1.starAt H s i,owe W (s e) ≤ ∑j∈V,finrank ℝ (W j) := by
  let T:=A1.starAt H s i
  let F:=fun e=>(s e).erase i
  have e (x) (hx:x∈T):x∈H ∧ i∈s x:=mem_filter.mp hx
  have dis:(T:Set ι).PairwiseDisjoint F:=by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro j jx jy
    obtain ⟨t,w⟩:=mem_erase.mp jx
    exact ne (a.unique x (e _ hx).1 y (e _ hy).1 _ _ t w (e _ hx).2
      (mem_erase.mp jy).2 (e _ hy).2)
  have z:T.biUnion F⊆V:=by
    intro j hj
    obtain ⟨x,hx,u⟩:=mem_biUnion.mp hj
    exact a.inc x (e _ hx).1 (mem_erase.mp u).2
  refine ⟨?_,?_⟩
  · have x:=card_le_card z
    rw [card_biUnion dis] at x
    refine le_trans ?_ x
    rw [show T.card=∑_∈T,(1:ℕ) by simp]
    apply sum_le_sum
    intro k hk
    have d:=(e k hk)
    have c:=tri k d.1
    unfold F
    rw [card_erase_of_mem d.2]
    omega
  have b:=sum_le_sum_of_subset_of_nonneg (f:=fun j=>finrank ℝ (W j)) z (fun _ _ _=>Nat.zero_le _)
  rw [sum_biUnion dis] at b
  exact (sum_le_sum (s:=T) (fun x hx=>owed_other (W:=W) (e x hx).2)).trans b

theorem sum_stars (a:A1.Data V H s D) (w:ι→ℕ) :
    (∑i∈V,∑e∈A1.starAt H s i,w e) ≤ 3*∑e∈H,w e := by
  simp only [A1.starAt,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e he
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (a.inc _ he),sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (a.triple e he)

#print axioms fiberwise
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι:Type} {H:Finset ι} {s:ι→Finset α} {W:α→Submodule ℝ E}
    {d:α→ℕ} {r:Finset α→ℕ} {b:α→α→ℝ}
variable [DecidableEq α] {D h:ℕ}

theorem trimmed {T:Finset ι} (f:ι→ℕ) {d:ℕ}
    (b:(T.filter fun e=>2*f e+h<d).card≤2) :
    T.card*d ≤ 2*(∑e∈T,f e)+T.card*h + 2*d := by
  have x:=(sum_le_sum (s:=T) (f:=fun _=>d)
    (g:=fun e=>2*f e+h+(if 2*f e+h<d then d else 0))
    (fun e _=>by split <;> omega))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,
    smul_eq_mul,←sum_filter,sum_const,smul_eq_mul] at x
  exact x.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d b) _)

theorem degree (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (q:∀i∈V,few W H s h i) (i:α) (hi:i∈V) :
    V.card*finrank ℝ (W i) ≤
      D*(2*(∑e∈A1.starAt H s i,owe W (s e))+V.card*h+2*finrank ℝ (W i)) := by
  have u:=Nat.mul_le_mul_right (finrank ℝ (W i)) (a.full i hi)
  rw [mul_assoc] at u
  apply u.trans
  apply Nat.mul_le_mul_left
  have z:=trimmed (T:=A1.starAt H s i) (fun e=>owe W (s e)) (d:=finrank ℝ (W i)) (h:=h) (q i hi)
  exact z.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (fiberwise (W:=W) a i tri).1) _) _)

theorem total_bound (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (q:∀i∈V,few W H s h i)
    (price:64*D*(∑e∈H,owe W (s e)) ≤ 2*V.card*(∑i∈V,finrank ℝ (W i))) :
    (∑i∈V,finrank ℝ (W i)) ≤ 2*D*V.card*h := by
  have u:=sum_le_sum (degree a tri q)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at u
  have z:=Nat.mul_le_mul_left D (sum_stars a (fun e=>owe W (s e)))
  have m:=Nat.mul_le_mul_right (∑i∈V,finrank ℝ (W i)) big
  have dp:=a.pos
  apply Nat.le_of_mul_le_mul_left _ (show 0<V.card by omega)
  linarith only [u,z,m,price,Nat.zero_le (V.card * ∑i∈V,finrank ℝ (W i))]

#print axioms total_bound
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι:Type} {H:Finset ι} {s:ι→Finset α} {W:α→Submodule ℝ E}
    {d:α→ℕ} {r:Finset α→ℕ} {b:α→α→ℝ}
variable [DecidableEq α] {D h:ℕ}

theorem point_bound (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (q:∀i∈V,few W H s h i)
    (price:64*D*(∑e∈H,owe W (s e)) ≤ 2*V.card*(∑i∈V,finrank ℝ (W i)))
    (i:α) (hi:i∈V) : finrank ℝ (W i) ≤ 8*D^2*h := by
  have t:=total_bound a tri big q price
  have u:=degree a tri q i hi
  have e:=Nat.mul_le_mul_left D ((fiberwise (W:=W) a i tri).2.trans t)
  have z:=Nat.mul_le_mul_right (finrank ℝ (W i)) big
  have dp:=a.pos
  have y:=Nat.mul_le_mul_right (D*V.card*h) (show 1≤D from dp)
  apply Nat.le_of_mul_le_mul_left _ (show 0<V.card by omega)
  linarith only [u,e,z,y,Nat.zero_le (D^2*V.card*h)]

theorem quota (T:α→R→ₗ[ℝ] E)
    (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (q:∀g:E→ₗ[ℝ]Seq E,∀i∈V,few (fun j=>(g.comp (T j)).range) H s h i) :
    ∃g:E→ₗ[ℝ]Seq E,finrank ℝ g.ker ≤ 64*D*finrank ℝ R ∧
      ∀i∈V,finrank ℝ (g.comp (T i)).range ≤ 8*D^2*h := by
  have dp:=a.pos
  obtain ⟨g,u,m⟩:=stable T (card_pos.mp (show 0<V.card by omega)) (64*D)
  obtain ⟨b,t⟩:=Frames.place m (by omega)
  exact ⟨g,u,point_bound a tri big (q g) (charge t a.unique a.inc)⟩

#print axioms quota
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι:Type} {H:Finset ι} {s:ι→Finset α} {W:α→Submodule ℝ E}
    {d:α→ℕ} {r:Finset α→ℕ} {b:α→α→ℝ}
variable [DecidableEq α] {D h:ℕ}

theorem cover_bound {W:α→Submodule ℝ E} {S:Finset α} (cap:∀i∈S,finrank ℝ (W i) ≤ h) :
    finrank ℝ (Frames.total S W) ≤ S.card*h := by
  have a:=(Submodule.finrank_mono (addUp_spans S W)).trans (LinearMap.finrank_range_le _)
  rw [finrank_pi_fintype ℝ (M:=fun i:S=> ↥(W i.val)),sum_coe_sort S (fun i=>finrank ℝ (W i))] at a
  exact a.trans (by simpa using sum_le_sum cap)

theorem mapped_total {Y:Type} [AddCommGroup Y] [Module ℝ Y]
    (S:Finset α) (W:α→Submodule ℝ E) (g:E→ₗ[ℝ]Y) :
    (Frames.total S W).map g=Frames.total S (fun i=>(W i).map g) := by
  unfold Frames.total
  rw [Submodule.map_iSup]
  congr 1
  funext i
  rw [Submodule.map_iSup]

theorem union_bound (T:α→R→ₗ[ℝ]E)
    (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (q:∀g:E→ₗ[ℝ]Seq E,∀i∈V,few (fun j=>(g.comp (T j)).range) H s h i)
    {S:Finset α} (sm:S⊆V) :
    finrank ℝ (Frames.total S (fun i=>(T i).range)) ≤
      64*D*finrank ℝ R + S.card*(8*D^2*h) := by
  obtain ⟨g,b,c⟩:=quota T a tri big q
  let U:=Frames.total S (fun i=>(T i).range)
  have v:finrank ℝ (U.map g) ≤ S.card*(8*D^2*h):=by
    unfold U
    rw [mapped_total]
    exact cover_bound (fun i e=>by rw [←LinearMap.range_comp];exact c i (sm e))
  have e:=mapped U g
  have y:finrank ℝ ↥(U ⊓ g.ker) ≤ 64*D*finrank ℝ R :=
    (Submodule.finrank_mono inf_le_right).trans b
  change finrank ℝ U ≤ _
  omega

#print axioms union_bound
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {ι Y:Type} [AddCommGroup Y] [Module ℝ Y]
    {H:Finset ι} {s:ι→Finset α} [DecidableEq α] {D h:ℕ}

theorem finite_span (S:Finset α) (T:α→R→ₗ[ℝ]Y) :
    FiniteDimensional ℝ (Frames.total S (fun i=>(T i).range)) := by
  have e:Frames.total S (fun i=>(T i).range) = ⨆i:S,(T i.val).range:=by
    ext x;rw [Frames.total,iSup_subtype]
  rw [e]
  exact Submodule.finiteDimensional_iSup _

theorem estimate (T:α→R→ₗ[ℝ]Y)
    (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (q:∀m:ℕ,∀g:Y→ₗ[ℝ](Fin m→ℝ),∀i∈V,few (fun j=>(g.comp (T j)).range) H s h i)
    {S:Finset α} (sm:S⊆V) :
    finrank ℝ (Frames.total S (fun i=>(T i).range)) ≤
      64*D*finrank ℝ R + S.card*(8*D^2*h) := by
  let U:=Frames.total V (fun i=>(T i).range)
  let : FiniteDimensional ℝ U:=finite_span V T
  obtain ⟨W,hW⟩:=Submodule.exists_isCompl U
  let P:=U.projectionOnto W hW
  let Z:=fun i=>P.comp (T i)
  have l:=union_bound Z a tri big (h:=h) (fun g=>q _ (g.comp P)) sm
  refine le_trans ?_ l
  have e:Frames.total S (fun i=>(T i).range) ≤
      (Frames.total S (fun i=>(Z i).range)).map U.subtype:=by
    rw [mapped_total]
    refine iSup_le (fun i=>iSup_le (fun hi=>?_))
    apply le_trans _ (Frames.into_total _ hi)
    rintro _ ⟨x,rfl⟩
    have m:T i x∈U:=Frames.into_total (fun j=>(T j).range) (sm hi) ⟨x,rfl⟩
    refine ⟨P (T i x),⟨x,rfl⟩,?_⟩
    exact Submodule.projection_apply_left hW (⟨T i x,m⟩:U)
  exact (Submodule.finrank_mono e).trans (Submodule.finrank_map_le _ _)

#print axioms estimate
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false

variable {C:Type} [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]

theorem rank_pair {h:ℕ} (f:R→ₗ[ℝ]E) (J:F→ₗ[ℝ]R) (K:C→ₗ[ℝ]R)
    (j:Function.Injective (J.coprod K)) (dim:finrank ℝ R ≤ finrank ℝ F + finrank ℝ C+h) :
    finrank ℝ f.range ≤ finrank ℝ (f.comp J).range+finrank ℝ (f.comp K).range+h := by
  have a:=mapped (J.coprod K).range f
  rw [LinearMap.finrank_range_of_inj j, finrank_prod] at a
  have b:=Submodule.finrank_mono (show (J.coprod K).range ⊓ f.ker ≤ f.ker from inf_le_right)
  have c:=LinearMap.finrank_range_add_finrank_ker f
  have d:=Submodule.finrank_sup_add_finrank_inf_eq (f.comp J).range (f.comp K).range
  have e:(J.coprod K).range.map f ≤ (f.comp J).range ⊔ (f.comp K).range := by
    rintro _ ⟨_,⟨⟨x,y⟩,rfl⟩,rfl⟩
    change f (J x+K y) ∈ _
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  have u:=Submodule.finrank_mono e
  omega

#print axioms rank_pair
end Quota7
end Panel5.Block7

/- Subspace quotient estimates for multiplier packets. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Quota7
open Frames Module
variable {E F R α : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    {V:Finset α} {p:ℕ}
set_option linter.unusedSectionVars false
variable {ι Y:Type} [AddCommGroup Y] [Module ℝ Y]
    {H:Finset ι} {s:ι→Finset α} [DecidableEq α] {D h:ℕ}

theorem stack (T:α→R→ₗ[ℝ]Y) (U:ι→Submodule ℝ F)
    (J:(e:ι)→α→(U e→ₗ[ℝ]R))
    (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (z:∀e∈H,∀x,∑i∈s e,T i (J e i x)=0)
    (q:∀i∈V,∀A⊆A1.starAt H s i,3≤A.card→∃e∈A,∃f∈A,
      Function.Injective ((J e i).coprod (J f i)) ∧
      finrank ℝ R ≤ finrank ℝ (U e) + finrank ℝ (U f) + h)
    {S:Finset α} (sm:S⊆V) :
    finrank ℝ (Frames.total S (fun i=>(T i).range)) ≤
      64*D*finrank ℝ R + S.card*(8*D^2*h) := by
  apply estimate T a tri big _ sm
  intro m g i hi
  let W:=fun j=>(g.comp (T j)).range
  let A:=(A1.starAt H s i).filter fun e=>2*owe W (s e)+h<finrank ℝ (W i)
  have l (e) (he:e∈A):
      2*finrank ℝ ((g.comp (T i)).comp (J e i)).range+h<finrank ℝ (W i):=by
    obtain ⟨u,v⟩:=mem_filter.mp he
    obtain ⟨w,r⟩:=mem_filter.mp u
    have k:=loss_le (W:=W) (S:=s e) (fun j=>(g.comp (T j)).comp (J e j))
        (fun j _ x=>⟨J e j x,rfl⟩)
        (fun x=>by simp only [LinearMap.comp_apply,←map_sum,z e w,map_zero]) r
    omega
  change A.card≤2
  by_contra! high
  obtain ⟨e,he,f,hf,c,d⟩:=q i hi A (filter_subset _ _) high
  have b:finrank ℝ (W i) ≤ finrank ℝ ((g.comp (T i)).comp (J e i)).range+
      finrank ℝ ((g.comp (T i)).comp (J f i)).range+h:=rank_pair _ _ _ c d
  have x:=l e he
  have y:=l f hf
  omega

#print axioms stack
end Quota7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
end
end
end
/- End of Extract7Quota -/

/- Start of QE7JetScalar -/
section



/-! Synthetic division in the spirit of uniformEval in Fixed104, keeping the separate costs of each parameter. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
lemma eval_uniform {f : A → ℂ → ℂ} (deg : ∀ a, Deg d (f a))
    {s : Finset ℂ} (samples : ∀ t ∉ s, B.ok k (fun a => f a t))
    {z : A → ℂ} (clear : B.ok 1 z) :
    B.ok (d+k) (fun a => f a (z a)) := by
  induction d generalizing f s with
  | zero =>
    obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset s
    rw [show (fun a => f a (z a)) = fun a => f a t from
      funext (fun a => (deg a : ∀ x y, f a x = f a y) _ _),Nat.zero_add]
    exact samples t nt
  | succ d ih =>
    obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset s
    have w (a : A) := deg a
    simp only [Deg] at w
    choose g low eq using fun a => w a t
    have q : B.ok (d+k) (fun a => g a (z a)) := by
      apply ih low (s:=insert t s)
      intro x nx
      have ne : x - t ≠ 0 := sub_ne_zero.mpr (fun e => nx (mem_insert.mpr (.inl e)))
      have b := B.mul (B.const 0 ((x-t)⁻¹))
        (B.sub (samples x (fun u => nx (mem_insert_of_mem u))) (samples t nt))
      simpa only [eq,inv_mul_cancel_left₀ ne,zero_add] using b
    have m := B.mul (B.sub clear (B.const 1 t)) q
    rw [show d+1+k=1+(d+k) by omega]
    rw [show (fun a => f a (z a)) = fun a => f a t+(z a-t)*g a (z a) by
      funext a;rw [←eq];ring]
    exact B.add (B.raise (samples t nt) (by omega)) m

def scalarCost (d : ℕ) := times (d+d+1) (projectCost (d+d+1))
def acceptsCost (d : ℕ) := times (scalarCost d) (scalarCost d)
lemma scalar (s : Scalar ℂ d) {p : A → Pt ℂ} {z : A → ℂ}
    (a : Plain B p) (b : B.ok 1 z) :
    Form B (scalarCost d) (fun j => s.fits (p j) (z j)) := by
  have u := eval_uniform (f:=fun j => s.ev (p j)) (fun _ => s.vertical _)
    (s:=∅) (fun t _ => a.eval (s.plane t)) b
  have v := eval_uniform (f:=fun j : A × ℂ => s.ev (p j.1)) (fun _ => s.vertical _)
    (s:=∅) (fun t _ => B.old (a.eval (s.plane t))) B.last
  exact (B.eq_zero u).inter (B.more.ne_zero v).project

lemma signal (s : Signals ℂ d) {p v : A → Pt ℂ} (hp : Plain B p) (hv : Plain B v) :
    Form B (acceptsCost d) (fun j => accepts s (p j) (v j)) :=
  (scalar s.1 hp hv.1).inter (scalar s.2 hp hv.2)

lemma acceptsGrowth : Growth acceptsCost := by
  have k := (Growth.self.add Growth.self).add Growth.one
  have u : Growth scalarCost := k.timesG k.project
  exact u.timesG u
#print axioms signal
end Charges
end QE7
end

end
/- End of QE7JetScalar -/

/- Start of Vel7Bills -/
section



/-! Quantitative graph bill. The coded sparse-board supplier is an input at
the dense-table stage. All branches share an exponent and add their fees. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  E104Plane E104Plane.Paired Cutting Packets T4.Atoms Occ.Velocity7

variable {F I : Type} [Lean.Grind.Field F] {sl : RealSlice F}
  {L R' : Laws I F} {W V : Script I F} {s C D : Nat}

def BillAt (sl : RealSlice F) (W : Script I F) (s C : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
    (P : X → Jet F) {n : Nat}, Table R sl n → (∀ x, (P x).x=R.p x) →
    (∀ x y z, H x y z → W i (P x) (R.q y) (R.r z)) → Cost H n s C

/-- The input for the coded track count is the actual auxiliary assignment,
with physical coordinates unchanged in the other two roles. -/
def BusyCodedAt (sl : RealSlice F) (V : I → Link F) (s C : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
    {aux : X → Pt F} {n h : Nat}, Table R sl n → Occ.Busy H h →
    (n:ℝ)^(1-eta) ≤ (h:ℝ) → Function.Injective aux →
    (∀ x y z, H x y z → V i (aux x) (R.q y) (R.r z)) → Cost H n s C

def GraphOffers (sl : RealSlice F) (L R' : Laws I F) (d a : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
    (P : X → Jet F) {n : Nat}, Table R sl n → (∀ x, (P x).x=R.p x) →
    (∀ x y z, H x y z → graph L R' i (P x) (R.q y) (R.r z)) →
    ∀ j, Nonempty (ImageOffer R n j ((d+j+2)^a))

def RareCaps (L R' : Laws I F) (C : Nat) : Prop :=
  ∀ i, ∃ a b c : Nat, a+(b+c) ≤ C ∧ AtMost (vert (useful L R') i) a ∧
    AtMost (horiz (useful L R') i) b ∧ AtMost (extra (useful L R') i) c

theorem BillAt.union (a : BillAt sl W s C) (b : BillAt sl V s D) (ps : 0 < s) :
    BillAt sl (fun i P q r => W i P q r ∨ V i P q r) s (C+D) := by
  intro i X Y Z H R P n table same hit
  let A := fun x y z => H x y z ∧ W i (P x) (R.q y) (R.r z)
  let B := fun x y z => H x y z ∧ V i (P x) (R.q y) (R.r z)
  apply cost_union_same_power (H₁:=A) (H₂:=B) table.pos ps
  · exact fun x y z h => (hit x y z h).imp (And.intro h) (And.intro h)
  · exact a i P (table.sub fun _ _ _ h => h.1) same (fun _ _ _ h => h.2)
  · exact b i P (table.sub fun _ _ _ h => h.1) same (fun _ _ _ h => h.2)

theorem BillAt.weaken (h : BillAt sl W s C)
    (includes : ∀ i P q r, V i P q r → W i P q r) : BillAt sl V s C := by
  intro i X Y Z G R P n table same hit
  exact h i P table same (fun x y z e => includes _ _ _ _ (hit x y z e))

theorem graph_sparse_at (d k a₀ a : Nat) (ks : k ≤ (d+2)^a₀)
    (cover : ∀ i P, ¬useful L R' i P → Within (fun q => ∃ r, graph L R' i P q r) k)
    (images : GraphOffers sl L R' d a) (output : ∀ j, SupportPrice sl j ((j+2)^a) 342)
    (ps : velocityExponent ≤ s) :
    BillAt sl (fun i P q r => graph L R' i P q r ∧ ¬useful L R' i P) s
      ((d+2)^occupancyPriceExponent a₀ a+3) := by
  intro i X Y Z H R P n table same hit
  apply velocity_prune table _ s ps
  intro A B D tab h busy density
  let G := Occ.subH H A B D
  let J := Occ.subR R A B D
  let PP := fun x : {x // A x} => P x.val
  have holds : ∀ x y z, G x y z → graph L R' i (PP x) (J.q y) (J.r z) :=
    fun x y z e => (hit x.val y.val z.val e).1
  obtain ⟨U,_,cap,left,_⟩ := polynomial_two_role_occupancy tab busy density d k a₀ a ks
    (images i PP tab (fun x => same x.val) holds) output
  have scalar : 0 ≤ ((d:ℝ)+2)^occupancyPriceExponent a₀ a := by positivity
  have raw := sparse_mode_cost tab busy.1 density _ scalar left cap (by
    rintro x ⟨y,z,e⟩
    obtain ⟨f,degree,nonzero,on⟩ := cover i (PP x) (hit x.val y.val z.val e).2
    exact ⟨f,degree,nonzero,fun y z e => on _ ⟨J.r z,holds x y z e⟩⟩)
  have up := cost_at_power tab.pos (by norm_num [velocityExponent]) ps raw
  have round : ⌈((d:ℝ)+2)^occupancyPriceExponent a₀ a⌉₊ =
      (d+2)^occupancyPriceExponent a₀ a := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_add,← Nat.cast_pow,Nat.ceil_natCast]
  exact round ▸ up

theorem graph_mode_at (m : Mode) (ps : velocityExponent ≤ s)
    (bill : BusyCodedAt sl (coded (useful L R') (graph L R') m) s C) :
    BillAt sl (fun i P q r => graph L R' i P q r ∧ select (useful L R') i m P) s (C+3) := by
  intro i X Y Z H R P n table same hit
  apply velocity_prune table C s ps
  intro A B D tab h busy density
  let aux := fun x : {x // A x} => code m (P x.val)
  apply bill i (aux:=aux) tab busy density
  · intro x y e
    apply Subtype.ext
    apply table.sep.p true
    have eq := congrArg Prod.fst e
    change (code m (P x.val)).1 = (code m (P y.val)).1 at eq
    change (R.p x.val).1 = (R.p y.val).1
    simpa only [code.fst,same] using eq
  · exact fun x y z e => ⟨P x.val,(hit x.val y.val z.val e).2,rfl,(hit x.val y.val z.val e).1⟩

theorem graph_rare_at (ps : 0 < s) (bounds : RareCaps L R' C) :
    BillAt sl (fun i P _ _ => ¬clear (useful L R') i P.x) s C := by
  intro i X Y Z H R P n t same hit
  obtain ⟨a,b,c,abc,u,v,w⟩ := bounds i
  have x : AtMost (fun p => vert (useful L R') i (R.p p).1) a :=
    AtMost.pull _ (t.sep.p true) (fun _ s => s) u
  have y : AtMost (fun p => horiz (useful L R') i (R.p p).2) b :=
    AtMost.pull _ (t.sep.p false) (fun _ s => s) v
  have z : AtMost (fun p => extra (useful L R') i (R.p p).1) c :=
    AtMost.pull _ (t.sep.p true) (fun _ s => s) w
  have low : Cost H n 1 (a+(b+c)) := by
    apply linear
    apply thinRows t.lat (Classical.choice t.ys) (x.union (y.union z))
    intro x y z e
    apply Classical.byContradiction
    intro j
    apply hit _ _ _ e
    rw [same x]
    exact ⟨fun h => j (.inl h),fun h => j (.inr (.inl h)),fun h => j (.inr (.inr h))⟩
  exact velocity_cost_increase (cost_at_power t.pos (by decide) ps low) abc

theorem graph_at {Cs Cr Cc : Nat} (ps : 0 < s)
    (sparse : BillAt sl (fun i P q r => graph L R' i P q r ∧ ¬useful L R' i P) s Cs)
    (rare : RareCaps L R' Cr)
    (coded : ∀ m, BillAt sl (fun i P q r => graph L R' i P q r ∧ select (useful L R') i m P) s Cc) :
    BillAt sl (graph L R') s (Cs+(Cr+(Cc+(Cc+Cc)))) := by
  apply (sparse.union ((graph_rare_at (sl:=sl) ps rare).union
    ((coded .base).union ((coded .one).union (coded .two) ps) ps) ps) ps).weaken
  intro i P q r h
  by_cases a : useful L R' i P
  · right
    by_cases b : clear (useful L R') i P.x
    · right
      rcases split a b with z|z|z
      · exact .inl ⟨h,z⟩
      · exact .inr (.inl ⟨h,z⟩)
      · exact .inr (.inr ⟨h,z⟩)
    · exact .inl b
  · exact .inl ⟨h,a⟩

#print axioms graph_sparse_at
#print axioms graph_mode_at
#print axioms graph_at
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Bills -/

/- Start of Chord7BalancedRounds -/
section

/-! k successive binary rounds at each dyadic scale.
The kth round is still within the capacity of the same monomial box. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

lemma half_step {n m l : ℕ} (old : 2^j*m ≤ n + 2^j) (half : 2*l ≤ m+1) :
    2^(j+1)*l ≤ n + 2^(j+1) := by
  have next := Nat.mul_le_mul_left (2^j) half
  rw [pow_succ, mul_assoc]
  rw [mul_add,mul_one] at next
  omega

variable [Fintype A] {D : ℕ} {U : A → Set (Room k)}

theorem step (linear : Fan7.LinearBisect) (hk : 1 ≤ k) (s : Stage U j D)
    (capacity : 2^j ≤ n^k) : Nonempty (Stage U (j+1) (D+3*k*n)) := by
  let _ := s.finite
  have count : (univ.image (piece s.u)).card ≤ n^k :=
    card_image_le.trans (card_univ.trans_le (s.count.trans capacity))
  obtain ⟨F,hF,cap,sep⟩ := weak linear hk s.x _ count
  obtain ⟨d,allow,half⟩ := assign s.u (fun a => aeval (s.x a) F) sep
  obtain ⟨G,y,nz,dg,good⟩ := realize F hF s.x s.V s.opened s.inside d allow
  refine ⟨{ Label := s.Label × Bool, finite := inferInstance, count := ?_,
            u := fun a => (s.u a,d a), mass := ?_,
            W := s.W*G, nz := mul_ne_zero s.nz nz, degree := ?_,
            x := y, V := fun a => s.V a ∩ strict G (d a),
            opened := fun a => (s.opened a).inter (strict_open _ _),
            sub := fun a _ m => s.sub a m.1, inside := good, off := ?_,
            sep := refine_separate s.sep G d }⟩
  · rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right 2 s.count
  · rintro ⟨b,l⟩
    exact half_step (s.mass b) (half b l)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add s.degree ?_)
    rw [mul_assoc]
    exact dg.trans (Nat.mul_le_mul_left 3 cap)
  intro a p m
  rw [map_mul]
  exact mul_ne_zero (s.off a p m.1) (assigned_ne m.2)

theorem block (linear : Fan7.LinearBisect) (hk : 1 ≤ k)
    (start : Nonempty (Stage U (k*h) D)) {t : ℕ} (ht : t ≤ k) :
    Nonempty (Stage U (k*h+t) (D+t*(3*k*2^(h+1)))) := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    obtain ⟨s⟩ := ih (by omega)
    have room : 2^(k*h+t) ≤ (2^(h+1))^k := by
      rw [← pow_mul,mul_comm (h+1),mul_add,mul_one]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.succ_mul,← add_assoc,← add_assoc]
    exact step linear hk s room

theorem rounds (linear : Fan7.LinearBisect) (hk : 1 ≤ k)
    (x : A → Room k) (opened : ∀ a, IsOpen (U a)) (inside : ∀ a, x a ∈ U a) (h : ℕ) :
    Nonempty (Stage U (k*h) (6*k^2*2^h)) := by
  induction h with
  | zero =>
    rw [mul_zero]
    exact initial x opened inside
  | succ h ih =>
    have result := block linear hk ih (le_refl k)
    rw [Nat.mul_succ,show 6*k^2*2^(h+1) = 6*k^2*2^h+k*(3*k*2^(h+1)) by ring]
    exact result

#print axioms rounds
end Chord7.Flexible

end
end
/- End of Chord7BalancedRounds -/

/- Start of Local7Core -/
section


/-! Local inversion at one threshold, stated using the actual site and pin coordinates. The additional global columns are retained on every restricted subsystem. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [Fintype β]
def baseRow (s : ι → Finset α) (c : ι → α → Fin 2 → F) (x : α → Fin 2 → F) (e : ι) :=
  ∑ i ∈ s e, A1.row x c e i

def Inside (s : ι → Finset α) (u : α → ℕ) (v : ι → ℕ) (h : ℕ) (e : ι) :=
  FullAt (s e) u h ∧ v e ≤ h

def CoreBound (p : Spot F) (V : Finset α) (H : Finset ι) (s : ι → Finset α)
    (c : ι → α → Fin 2 → F) (W : Finset (α × Fin 2)) (u : α → ℕ) (v : ι → ℕ) (h M : ℕ) : Prop :=
  ∀ (x : α → Fin 2 → F) (Z : ℕ),
    (∀ e ∈ H, Inside s u v h e → poleAt p (baseRow s c x e) ≤ Z) →
    (∀ w ∈ W, poleAt p (x w.1 w.2) ≤ Z) →
    ∀ i ∈ V, u i ≤ h → ∀ j, poleAt p (x i j) ≤ Z + M*h

def ExtraBound (p : Spot F) (H : Finset ι) (s : ι → Finset α)
    (c : ι → α → Fin 2 → F) (g : ι → β → F)
    (W : Finset (α × Fin 2)) (G : (α × Fin 2) → β → F) (u : α → ℕ) (v : ι → ℕ) (h : ℕ) : Prop :=
  ∀ (x : α → Fin 2 → F) (z : β → F) (Z : ℕ),
    (∀ e ∈ H, Inside s u v h e → poleAt p (edge s c g x z e) ≤ Z) →
    (∀ w ∈ W, poleAt p (lock G x z w) ≤ Z) →
    ∀ j, poleAt p (z j) ≤ Z + h

structure Prices [DecidableEq α] (P : Finset (Spot F)) (V : Finset α) (H : Finset ι)
    (s : ι → Finset α) (c : ι → α → Fin 2 → F) (W : Finset (α × Fin 2))
    (u : P → α → ℕ) (v : P → ι → ℕ) (D B K : ℕ) : Prop where
  pos : 0 < K
  mem : ∀ w ∈ W, w.1 ∈ V
  hit : ∀ p i, i ∈ V → Hit p.val (u p i)
  low : ∀ i ∈ V, Dominated P (fun p => u p i) B 80
  edge_hit : ∀ p e, e ∈ H → Hit p.val (v p e)
  edge_low : ∀ e ∈ H, Dominated P (fun p => v p e) B 16
  cost : ∀ p e, e ∈ H → ∀ i ∈ s e, ∀ j, poleAt p.val (c e i j) ≤ K * max (v p e) (localMax (s e) u p)

def FloorAt (V : Finset α) (W : Finset (α × Fin 2)) (u : α → ℕ) (D h : ℕ) : Prop :=
  (∀ w ∈ W, u w.1 ≤ h) ∧ 100*D*(V.filter (fun i => h < u i)).card ≤ V.card
#print CoreBound
#print ExtraBound
end Panel5.Block7.Places7
end

end
/- End of Local7Core -/

/- Start of Chord7JetAlong -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

def coeffs {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (s : ℕ) :
    (Fin s → A) →+ (Fin s → B) where
  toFun x i := f (x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem pad_coeffs {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (b : Fin s → A) :
    pad (coeffs f s b) = fun n => f (pad b n) := by
  funext n
  by_cases h : n < s <;> simp [pad,coeffs,h]

def rowDer (d : K →+ K) (f : W →+ W) (U : Type) :
    (W × (U → K)) →+ (W × (U → K)) where
  toFun w := (f w.1, fun i => d (w.2 i))
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

structure Along (Q : Quad K V W) (p : V →ₗ[K] U → K)
    (d : K →+ K) (r : V →+ V) (t : W →+ W) (b : V) : Prop where
  base : Q.J b = 0
  first : ∀ v, t (Q.J v) = Q.J (r v) + (Q.B b v + Q.B v b)
  second : ∀ v w, t (Q.B v w) = Q.B (r v) w + Q.B v (r w)
  place : ∀ v i, p (r v) i = d (p v i)

def shift (r : V →+ V) (b : V) (x : ℕ → V) : ℕ → V :=
  fun n => r (x n) + if n=0 then b else 0

variable {d : K →+ K} {r : V →+ V} {t : W →+ W} {b : V}

theorem shift_left (Q : Quad K V W) (r : V →+ V) (b : V) (x y : ℕ → V) (n : ℕ) :
    convolution Q (shift r b x) y n =
      convolution Q (fun i => r (x i)) y n + Q.B b (y n) := by
  change convolution Q ((fun i => r (x i)) + fun i => if i=0 then b else 0) y n = _
  rw [(conv_add Q _ _ _ _).1]
  congr 1
  unfold convolution
  rw [sum_eq_single 0]
  · simp
  · intro i _ ne
    simp [ne]
  simp

theorem shift_right (Q : Quad K V W) (r : V →+ V) (b : V) (x y : ℕ → V) (n : ℕ) :
    convolution Q y (shift r b x) n =
      convolution Q y (fun i => r (x i)) n + Q.B (y n) b := by
  change convolution Q y ((fun i => r (x i)) + fun i => if i=0 then b else 0) n = _
  rw [(conv_add Q _ _ _ _).2]
  congr 1
  unfold convolution
  rw [sum_eq_single n]
  · simp
  · intro i hi ne
    have := mem_range.mp hi
    simp [show n-i≠0 by omega]
  simp

theorem Along.conv (h : Along Q p d r t b) (x y : ℕ → V) (n : ℕ) :
    t (convolution Q x y n) =
      convolution Q (fun i => r (x i)) y n + convolution Q x (fun i => r (y i)) n := by
  simp [convolution,map_sum,h.second,sum_add_distrib]

theorem Along.atBase (h : Along Q p d r t b) (x : ℕ → V) (n : ℕ) :
    linearPart Q x (shift r b x) n = t (error Q x n) := by
  rw [linearPart,shift_left,shift_right,error,map_add,h.first,h.conv]
  unfold shift
  rw [map_add,apply_ite Q.J,h.base,map_zero]
  simp only [ite_self]
  abel

theorem Along.linear (h : Along Q p d r t b) (x y : ℕ → V) (n : ℕ) :
    t (linearPart Q x y n) = linearPart Q x (fun i => r (y i)) n +
      (convolution Q (shift r b x) y n + convolution Q y (shift r b x) n) := by
  rw [linearPart,map_add,h.first,map_add,h.conv,h.conv,linearPart,shift_left,shift_right]
  abel

#print axioms Along.linear
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetAlong -/

/- Start of Chord7RichOverlap -/
section



/-! Effective overlap for two support traces and for a support not
contained in a proposed parent. First coordinates separate the sites. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

def sharePrice (e : ℕ) := projectCost (times (2*e+1+1) (2*e+1+1))
def loss (e : ℕ) := sharePrice e * sharePrice e
def enlarged (e : ℕ) := e + e*loss e
def allowance (e : ℕ) := enlarged e + loss e

theorem effective {f g : Pt ℂ → ℂ} (p : Plane (2*e+1) f) (q : Plane (2*e+1) g)
    (h : ¬ unlimited (T4.QE.shared f g)) : AtMost (T4.QE.shared f g) (loss e) := by
  have v := Plain.fresh trivialLaw
  have i := trivialLaw.more.more.eq_zero (v.eval p)
  have j := trivialLaw.more.more.eq_zero (v.eval q)
  have u : Form trivialLaw.more (sharePrice e)
      (fun a => T4.QE.shared f g a.2) := (i.inter j).project
  exact (u.classify.2 () (fun z => h (unlimited_iff.mpr z))).publicCap

lemma different (cl : Closed ℂ) (big : Large ℂ) (inj : Function.Injective (fun i => (z i).1))
    {p q : Z → Prop} (a : Support z e p) (b : Support z e q) (diff : p ≠ q) :
    AtMost (fun i => p i ∧ q i) (loss e) := by
  obtain ⟨k,kc,f,hf⟩ := a
  obtain ⟨l,lc,g,hg⟩ := b
  have fin : ¬ unlimited (T4.QE.shared f.eqn.f g.eqn.f) := by
    intro high
    have same := oneWay (p:=f) (q:=g) cl big kc lc high
    exact diff (funext fun i => propext (((hf i).symm.trans (same _)).trans (hg i)))
  exact AtMost.pull _ inj (fun i t => ⟨(z i).2,(hf i).mpr t.1,(hg i).mpr t.2⟩)
    (effective f.plane g.plane fin)

lemma outside (cl : Closed ℂ) (big : Large ℂ) (inj : Function.Injective (fun i => (z i).1))
    {p : Z → Prop} (a : Support z e p) {g : Pt ℂ → ℂ} (b : Plane e g)
    (diff : ¬ ∀ i, p i → g (z i) = 0) :
    AtMost (fun i => p i ∧ g (z i) = 0) (loss e) := by
  obtain ⟨k,kc,f,hf⟩ := a
  have fin : ¬ unlimited (T4.QE.shared f.eqn.f g) := by
    intro high
    exact diff (fun i m => f.vanish cl big kc b high _ ((hf i).mpr m))
  exact AtMost.pull _ inj (fun i t => ⟨(z i).2,(hf i).mpr t.1,t.2⟩)
    (effective f.plane (upPlane b (by omega)) fin)

lemma price_growth {f : ℕ → ℕ} (a : Growth f) : Growth (fun d => loss (f d)) := by
  have u := (((Growth.const 2).mul a).add Growth.one).add Growth.one
  have v := (u.timesG u).project
  exact v.mul v

lemma enlarge_growth {f : ℕ → ℕ} (a : Growth f) : Growth (fun d => enlarged (f d)) :=
  a.add (a.mul (price_growth a))

lemma allow_growth {f : ℕ → ℕ} (a : Growth f) : Growth (fun d => allowance (f d)) :=
  (enlarge_growth a).add (price_growth a)

#print axioms different
#print axioms outside
#print axioms allow_growth
end Chord7.Rich

end
end
/- End of Chord7RichOverlap -/

/- Start of QE7MorseAverages -/
section


/-! Convert an average count of changes into a bound on the rows contained in expensive classes. The loss comes from the actual row mass. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork
variable {X Y K : Type} [Fintype X] [Fintype Y] {k R T n p t : ℕ}
  {P : X → Y → Prop} {c : X → K}

def varying (P : X → Y → Prop) (c : X → K) (a : K) :=
  univ.filter fun y => a ∈ changes c (fun x => P x y)
def expensive (P : X → Y → Prop) (c : X → K) (t : ℕ) :=
  (names c).filter fun a => t < (varying P c a).card

theorem variation (g : Split P k R T c) :
    (∑ a ∈ names c, (varying P c a).card)*R ≤ Fintype.card Y*(T*R^k) := by
  simp only [varying,card_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  have h (y : Y) : (names c).filter (· ∈ changes c (fun x => P x y)) =
      changes c (fun x => P x y) :=
    filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (filter_subset ..))
  have w (y : Y) (_ : y ∈ (univ : Finset Y)) :
      (∑ a ∈ names c, if a ∈ changes c (fun x => P x y) then 1 else 0) * R ≤ T*R^k := by
    rw [←card_filter,h]
    exact g.mixed y
  exact (Finset.sum_le_sum w).trans (by simp)

theorem expensive_bound (g : Split P k R T c) (t : ℕ) :
    (expensive P c t).card*t*R ≤ Fintype.card Y*(T*R^k) := by
  apply le_trans _ (variation g)
  apply Nat.mul_le_mul_right
  rw [←smul_eq_mul,←sum_const]
  exact (Finset.sum_le_sum (fun a m => le_of_lt (mem_filter.mp m).2)).trans
    (sum_le_sum_of_subset (filter_subset ..))

theorem group_rows (g : Split P k R T c) (s : Finset K) :
    R^k * (univ.filter fun x => c x ∈ s).card ≤ s.card*(Fintype.card X + R^k) := by
  rw [←sum_card_fiberwise_eq_card_filter,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun a _ => g.balance a)).trans (by simp)
#print axioms expensive_bound
end Morse7
end

end
/- End of QE7MorseAverages -/

/- Start of Extract7Places -/
section


/-! Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


/-- Cancellable multipliers at every listed place. -/
def room (E T:Allow F):Submodule ℂ F where
  carrier := Box ordAt (fun p => (T p:ℤ)-(E p:ℤ))
  zero_mem' := fun p => At.zero _ _
  add_mem' := by intro x y a b;exact (linear_box (ffDiv F) _).add a b
  smul_mem' := by
    intro c x h
    rw [Algebra.smul_def]
    exact (linear_box (ffDiv F) _).scale h (constant_zero F c)

theorem room_le (E T:Allow F) : room E T ≤ win E := by
  intro x hx p
  rcases hx p with e|h
  · exact .inl e
  exact .inr (show -(E p:ℤ) ≤ (ordAt p).ord x from
    le_trans (show -(E p:ℤ) ≤ (T p:ℤ)-(E p:ℤ) by omega) h)

instance room_finite (E T:Allow F) : FiniteDimensional ℂ (room E T) :=
  Submodule.finiteDimensional_of_le (room_le _ _)

def toll (E T:Allow F) := dim E - finrank ℂ (room E T)

theorem toll_eq (E T:Allow F) : toll E T + finrank ℂ (room E T) = dim E :=
  Nat.sub_add_cancel (Submodule.finrank_mono (room_le E T))

theorem cast_degree (E:Allow F) (s:Finset (Spot F)) (h:E.support⊆s) :
    (↑(Finsupp.degree E:ℕ):ℤ) = ∑p∈s,(E p:ℤ):=by
  change (↑(E.sum fun _ a => a):ℤ) = _
  rw [Finsupp.sum_of_support_subset _ h _ (by intros;rfl), Nat.cast_sum]

theorem translate {E T:Allow F} {y:F} (hy:y∈room E T) (ny:y≠0) :
    ∃ G:Allow F, Finsupp.degree G + Finsupp.degree T=Finsupp.degree E ∧
       ∀ p, (G p:ℤ)=(E p:ℤ)+(ordAt p).ord y-T p := by
  let s:=E.support ∪ T.support ∪ (functionPrincipal F).domain y
  have a:E.support⊆s:=subset_union_left.trans subset_union_left
  have b:T.support⊆s:=subset_union_right.trans subset_union_left
  have c:(functionPrincipal F).domain y⊆s:=subset_union_right
  let f:=fun p=>((E p:ℤ)+(ordAt p).ord y-T p).toNat
  have h (p) (hp:p∉s):f p=0:=by
    unfold f
    rw [Finsupp.notMem_support_iff.mp (mt (@a p) hp),
      Finsupp.notMem_support_iff.mp (mt (@b p) hp),
      show (ordAt p).ord y=0 from ord_keep (functionPrincipal F) y p (mt (@c p) hp)]
    rfl
  let G:Allow F:=Finsupp.onFinset s f (fun p hn=>by by_contra hp;exact hn (h p hp))
  have g (p):(G p:ℤ)=(E p:ℤ)+(ordAt p).ord y-T p:=by
    change (↑(f p):ℤ) = _
    have w:(T p:ℤ)-E p≤(ordAt p).ord y:=(hy p).resolve_left ny
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨G,?_,g⟩
  have t: ∑p∈s,(ordAt p).ord y=0:=
    good_total ((functionPrincipal F).outside ny) ((functionPrincipal F).total ny) c
  apply Int.ofNat_inj.mp
  have k:G.support⊆s:=by rw [show G.support = s.filter (fun p => f p ≠0) from Finsupp.support_onFinset _];exact filter_subset _ _
  rw [Nat.cast_add,cast_degree E s a,cast_degree G s k,cast_degree T s b]
  simp only [g,sum_sub_distrib,sum_add_distrib,t]
  omega

#print axioms translate
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


theorem recenter {E T:Allow F} (p:0 < finrank ℂ (room E T)) :
    ∃ G:Allow F,Finsupp.degree G+Finsupp.degree T=Finsupp.degree E ∧
      finrank ℂ (room E T) ≤ dim G := by
  obtain ⟨y,hy,ny⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
    (show room E T ≠ ⊥ from fun z=>by rw [z,finrank_bot] at p;omega)
  obtain ⟨G,g,e⟩:=translate hy ny
  let A:=LinearMap.mulLeft ℂ y⁻¹
  have h : Function.Injective A:=fun _ _ eq=>mul_left_cancel₀ (inv_ne_zero ny) eq
  have sub:(room E T).map A ≤ win G:=by
    rintro _ ⟨x,hx,rfl⟩ t
    by_cases n:x=0
    · exact .inl (by rw [n,map_zero])
    have a:(T t:ℤ)-E t≤(ordAt t).ord x:=(hx t).resolve_left n
    have b:=(ordAt t).prod y⁻¹ y (inv_ne_zero ny) ny
    rw [inv_mul_cancel₀ ny,(ordAt t).one] at b
    refine .inr (show -(G t:ℤ) ≤ (ordAt t).ord (y⁻¹*x) from ?_)
    rw [e t,(ordAt t).prod _ _ (inv_ne_zero ny) n]
    omega
  exact ⟨G,g,((Submodule.equivMapOfInjective A h _).finrank_eq).le.trans
    (Submodule.finrank_mono sub)⟩

structure Optimum (E:Allow F) (n d:ℕ) : Prop where
  size : Finsupp.degree E≤n
  large : d≤2*dim E
  descend : ∀G:Allow F,Finsupp.degree G≤n →
    2*n*dim G+d*Finsupp.degree E≤2*n*dim E+d*Finsupp.degree G

theorem optimum (D:Allow F) (pos:0<Finsupp.degree D) :
    ∃E:Allow F,Optimum E (Finsupp.degree D) (dim D):=by
  let n:=Finsupp.degree D
  let d:=dim D
  let score (E:Allow F):=2*n*dim E+d*(n-Finsupp.degree E)
  let cap:=2*n*(2*n+1)+d*n
  let P (u:ℕ):=∃E:Allow F,Finsupp.degree E≤n ∧ score E=u
  have b (E:Allow F) (h:Finsupp.degree E≤n) : score E≤cap:=by
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact (finite_rank E).2.trans (by omega)
  obtain ⟨E,k,v⟩:=Nat.findGreatest_spec (b D le_rfl) (show P (score D) from ⟨D,le_rfl,rfl⟩)
  have m (G:Allow F) (h:Finsupp.degree G≤n):
      2*n*dim G+d*Finsupp.degree E≤2*n*dim E+d*Finsupp.degree G:=by
    have s:score G ≤ score E:=by
      rw [v]
      exact le_of_not_gt fun x=>Nat.findGreatest_is_greatest x (b G h) ⟨G,h,rfl⟩
    unfold score at s
    rw [Nat.mul_sub,Nat.mul_sub] at s
    have j:=Nat.mul_le_mul_left d k
    have y:=Nat.mul_le_mul_left d h
    omega
  refine ⟨E,k,?_,m⟩
  have z:=m D le_rfl
  change 2*n*d+d*Finsupp.degree E≤2*n*dim E+d*n at z
  apply Nat.le_of_mul_le_mul_left _ pos
  change n*d ≤ n*(2*dim E)
  linarith only [z,Nat.zero_le (d*Finsupp.degree E)]

#print axioms optimum
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


theorem global_eq (E:Allow F) (x:F) : toll E (burden x)=A1.loss E x:=by
  have z: room E (burden x)=pass E x:=by
    refine le_antisymm (le_inf (room_le _ _) ?_) ?_
    · intro y hy p
      by_cases nx:x=0
      · exact .inl (show x*y=0 by rw [nx,zero_mul])
      by_cases ny:y=0
      · exact .inl (show x*y=0 by rw [ny,mul_zero])
      have a:(burden x p:ℤ)-E p≤(ordAt p).ord y:=(hy p).resolve_left ny
      rw [burden_at,debt,if_neg nx,pole] at a
      refine .inr (show -(E p:ℤ)≤(ordAt p).ord (x*y) from ?_)
      rw [(ordAt p).prod _ _ nx ny]
      omega
    intro y hy p
    by_cases ny:y=0
    · exact .inl ny
    have a:-(E p:ℤ)≤(ordAt p).ord y:=(hy.1 p).resolve_left ny
    refine .inr (show (burden x p:ℤ)-E p ≤ (ordAt p).ord y from ?_)
    rw [burden_at,debt]
    split
    · simpa using a
    rename_i nx
    have b:-(E p:ℤ)≤(ordAt p).ord (x*y):=((pass_iff.mp hy).2 p).resolve_left (mul_ne_zero nx ny)
    rw [(ordAt p).prod _ _ nx ny] at b
    unfold pole
    omega
  rw [toll,z,A1.loss]

theorem cheap {E D:Allow F} (a:Optimum E (Finsupp.degree D) (dim D)) (b:Best D)
    (p:0<Finsupp.degree D) (x:F) : Finsupp.degree D * A1.loss E x ≤ 4 * dim D * height x := by
  by_cases z: height x=0
  · simp [loss_zero E z]
  have nx:x≠0:=by rintro rfl;exact z (sizeH_zero _)
  let n:=Finsupp.degree D
  have g:=growth E nx n
  have r:=Nat.le_mul_of_pos_right (dim D) (Nat.pos_of_ne_zero z)
  by_cases high:dim D ≤ dim (E + n • burden x)
  · have k:=b _ high
    rw [map_add,map_nsmul,smul_eq_mul,deg_burden] at k
    have e:=Nat.mul_le_mul_left (2*dim D) a.size
    apply Nat.le_of_mul_le_mul_right _ p
    change n*A1.loss E x*n ≤ 4*dim D*height x*n
    change dim (E+n • burden x)*n ≤ 2*dim D*(Finsupp.degree E + n*height x) at k
    have e': 2*dim D*Finsupp.degree E≤2*dim D*n:=e
    linarith only [k,e',Nat.mul_le_mul_right n r,
      Nat.mul_le_mul_right n ((Nat.le_add_left _ _).trans g)]
  change n*A1.loss E x ≤ _
  linarith only [(Nat.le_add_left _ _).trans g,lt_of_not_ge high,r,Nat.zero_le (dim D)]

theorem Optimum.lower {E:Allow F} {n d:ℕ} (a:Optimum E n d)
    (T:Allow F) (p:toll E T < dim E) :
    d*Finsupp.degree T ≤ 2*n*toll E T:=by
  have l:=toll_eq E T
  obtain ⟨G,f,h⟩:=recenter (E:=E) (T:=T) (by omega)
  have k:=a.descend G (by have r:=a.size;omega)
  linarith only [k,Nat.mul_le_mul_left (2*n) h,congrArg (d*·) f,congrArg (2*n*·) l]

#print axioms cheap
#print axioms Optimum.lower
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


variable {A J:Type} [Fintype J]

/-- The codimension spent imposing constraints indexed by S. -/
def narrow (E:Allow F) (U:A→Submodule ℂ F) (S:Finset A):=
  win E ⊓ ⨅p∈S,U p

theorem narrow_le (E:Allow F) (U:A→Submodule ℂ F) (S:Finset A):
    narrow E U S≤win E:=inf_le_left

instance narrow_finite (E:Allow F) (U:A→Submodule ℂ F) (S:Finset A):
    FiniteDimensional ℂ (narrow E U S):=Submodule.finiteDimensional_of_le (narrow_le _ _ _)

def charge (E:Allow F) (U:A→Submodule ℂ F) (S:Finset A):=
  dim E-finrank ℂ (narrow E U S)

theorem charge_eq (E:Allow F) (U:A→Submodule ℂ F) (S:Finset A):
    charge E U S + finrank ℂ (narrow E U S) = dim E:=
  Nat.sub_add_cancel (Submodule.finrank_mono (narrow_le E U S))

theorem narrow_anti (E:Allow F) (U:A→Submodule ℂ F) {S T:Finset A} (s:T⊆S) :
    narrow E U S≤narrow E U T:=
  inf_le_inf_left _ (iInf_mono' (fun p=>⟨p,iInf_mono' (fun h=>⟨s h,le_rfl⟩)⟩))

theorem discount (E:Allow F) (U:A→Submodule ℂ F) (p:A) {S T:Finset A} (s:T⊆S) :
    charge E U (insert p S)+charge E U T ≤ charge E U S+charge E U (insert p T):=by
  have eq (Q:Finset A):narrow E U (insert p Q)=narrow E U Q ⊓ U p:=by
    simp only [narrow,Finset.iInf_insert]
    ac_rfl
  have w:=narrow_anti E U s
  have u:narrow E U S ⊔ narrow E U (insert p T) ≤ narrow E U T:=
    sup_le w (narrow_anti _ _ (subset_insert ..))
  have k:narrow E U S ⊓ narrow E U (insert p T) ≤ narrow E U (insert p S):=by
    rw [eq,eq]
    exact inf_le_inf_left _ inf_le_right
  have h:=Submodule.finrank_sup_add_finrank_inf_eq (narrow E U S) (narrow E U (insert p T))
  have x:=Submodule.finrank_mono u
  have y:=Submodule.finrank_mono k
  have a:=charge_eq E U S
  have b:=charge_eq E U T
  have c:=charge_eq E U (insert p S)
  have d:=charge_eq E U (insert p T)
  omega

#print axioms discount
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


variable {A J:Type} [Fintype J]

theorem charge_cover (E:Allow F) (U:A→Submodule ℂ F) (g:A→J→Prop) [∀p j,Decidable (g p j)]

    (large:∀p,Fintype.card J≤256*(univ.filter (g p)).card) (S:Finset A):
    Fintype.card J * charge E U S ≤ 256 * ∑j:J,charge E U (S.filter fun p=>g p j):=by
  induction S using Finset.induction_on with
  | empty =>
    have e:charge E U ∅=0:=by
      have a:win E ≤ narrow E U ∅:=le_inf le_rfl (le_iInf fun _=>le_iInf fun u=>(notMem_empty _ u).elim)
      exact Nat.sub_eq_zero_of_le (Submodule.finrank_mono a)
    simp [e]
  | insert p S hp ih =>
    let d:=charge E U (insert p S)-charge E U S
    have inc:charge E U (insert p S)=d+charge E U S:=by
      apply Eq.symm
      apply Nat.sub_add_cancel
      exact Nat.sub_le_sub_left (Submodule.finrank_mono (narrow_anti E U (subset_insert p S))) _
    have l (j:J):
        (if g p j then d else 0)+charge E U (S.filter fun q=>g q j) ≤
          charge E U ((insert p S).filter fun q=>g q j):=by
      rw [filter_insert]
      by_cases y:g p j
      · rw [if_pos y,if_pos y]
        have e:=discount E U p (filter_subset (fun q=>g q j) S)
        omega
      simp [y]
    have t:=sum_le_sum (s:=univ) (fun j _=>l j)
    rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at t
    rw [inc,mul_add]
    have u:=Nat.mul_le_mul_right d (large p)
    linarith only [t,u,ih]

#print axioms charge_cover
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}

def step (p:Spot F) (k:ℤ):Submodule ℂ F where
  carrier := {x|At (ordAt p) x k}
  zero_mem' := At.zero _ _
  add_mem' := fun hx hy=>At.add hx hy
  smul_mem' := by
    intro c x hx
    rw [Algebra.smul_def]
    have a:=Finsupp.le_degree p (burden (algebraMap ℂ F c))
    rw [deg_burden,show height (algebraMap ℂ F c)=0 from constant_zero F c] at a
    have s:=debt_at (ordAt p) (algebraMap ℂ F c)
    rw [show debt (ordAt p) (algebraMap ℂ F c)=0 from Nat.eq_zero_of_le_zero a,
      Nat.cast_zero,neg_zero] at s
    exact At.lower (At.mul s hx) (by simp)

def gates (E:Allow F) (P:Finset (Spot F)) (x:P→F) (p:P):=
  step p.val ((poleAt p.val (x p):ℤ)-E p.val)

def due (E:Allow F) (P:Finset (Spot F)) (x:P→F) :=
  charge E (gates E P x) univ

theorem covered_cost (w:Window E B L M) (h:Covered P x B) : due E P x ≤ 256*M:=by
  obtain ⟨J,t,y,n,b,k⟩:=h
  let g:=fun (p:P) (j:J)=>poleAt p.val (x p) ≤ poleAt p.val (y j)
  letI : ∀p j,Decidable (g p j):=fun p j=> Nat.decLe _ _
  have a:=charge_cover E (gates E P x) g k univ
  have l (j:J) : charge E (gates E P x) (univ.filter fun p=>g p j) ≤ M:=by
    have u:room E (burden (y j)) ≤ narrow E (gates E P x) (univ.filter fun p=>g p j):=by
      refine le_inf (room_le ..) (le_iInf fun p=>le_iInf fun hp=>?_ )
      intro z hz
      have t:poleAt p.val (x p) ≤ burden (y j) p.val:=(mem_filter.mp hp).2
      exact At.lower (hz p.val) (show (poleAt p.val (x p):ℤ)-E p.val ≤
        (burden (y j) p.val:ℤ)-E p.val by omega)
    have w' := w.upper (y j) (b j)
    rw [←global_eq] at w'
    exact (Nat.sub_le_sub_left (Submodule.finrank_mono u) (dim E)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans w')
  have c:=sum_le_sum (s:=univ) (fun j _=>l j)
  rw [sum_const,smul_eq_mul,card_univ] at c
  apply Nat.le_of_mul_le_mul_left _ n
  unfold due
  exact a.trans ((Nat.mul_le_mul_left 256 c).trans_eq (by ring))

#print axioms covered_cost
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}

def principal (P:Finset (Spot F)) (x:P→F):Allow F:=
  Finsupp.onFinset P (fun p=>if h:p∈P then poleAt p (x ⟨p,h⟩) else 0)
    (by intro p hp; by_contra n;exact hp (dif_neg n))

theorem principal_degree (P:Finset (Spot F)) (x:P→F):
    Finsupp.degree (principal P x)=mass P x:=by
  have a:(principal P x).support ⊆ P:=by
    unfold principal
    rw [Finsupp.support_onFinset]
    exact filter_subset _ _
  change (principal P x).sum (fun _ a=>a)=_
  rw [Finsupp.sum_of_support_subset _ a _ (by intros;rfl),
    ←sum_coe_sort P (fun p=>principal P x p)]
  exact sum_congr rfl fun p _=>by
    simp only [principal,Finsupp.onFinset_apply,dif_pos p.property]

theorem narrow_eq (E:Allow F) (P:Finset (Spot F)) (x:P→F):
    narrow E (gates E P x) univ = room E (principal P x):=by
  refine le_antisymm ?_ (le_inf (room_le ..) ?_)
  · intro y hy p
    dsimp only
    by_cases hp:p∈P
    · have e:=(Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 (⟨p,hp⟩:P)) (mem_univ _)
      rw [show principal P x p=poleAt p (x ⟨p,hp⟩) from dif_pos hp]
      exact e
    rw [show principal P x p=0 from dif_neg hp,Nat.cast_zero,zero_sub]
    exact hy.1 p
  refine le_iInf fun p=>le_iInf fun _=>?_
  intro y hy
  have e:=hy p.val
  dsimp only at e
  rw [show principal P x p.val=poleAt p.val (x p) from dif_pos p.property] at e
  exact e

def Solid (E:Allow F) (P:Finset (Spot F)): Submodule ℂ (P→F):=
  ⨅p:P,(step p.val (-(E p.val:ℤ))).comap (LinearMap.proj p)

theorem cancel {y:F} (hy:y∈win E):
    y ∈ narrow E (gates E P x) univ ↔ y • x∈Solid E P:=by
  constructor
  · intro a
    apply (Submodule.mem_iInf _).mpr
    intro p
    have c:At (ordAt p.val) y ((poleAt p.val (x p):ℤ)-E p.val):=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp a.2 p) (mem_univ _)
    exact (c.mul (debt_at _ (x p))).lower (show -(E p.val:ℤ) ≤ _ by unfold poleAt;omega)
  intro h
  refine ⟨hy,(Submodule.mem_iInf _).mpr fun p=>(Submodule.mem_iInf _).mpr fun _=>?_⟩
  have c:At (ordAt p.val) (y*x p) (-(E p.val:ℤ)):=(Submodule.mem_iInf _).mp h p
  change At (ordAt p.val) y ((poleAt p.val (x p):ℤ)-E p.val)
  have a:At (ordAt p.val) y (-(E p.val:ℤ)):=hy p.val
  unfold poleAt debt
  split
  · simpa using a
  rename_i n
  rw [mul_comm] at c
  have b:=c.cancel n rfl
  rcases a with z|t
  · exact .inl z
  rcases b with z|r
  · exact .inl z
  right
  unfold pole
  omega

#print axioms cancel
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}

/-- Local analogue of A1Select104.window. Principal divisors may have
redundant copies with non-unit value groups. -/
structure LocalWindow (E:Allow F) (B L M:ℕ) : Prop extends Window E B L M where
  constrained : ∀ (P:Finset (Spot F)) (x:P→F),due E P x ≤ L*M → mass P x ≤ 48*L*B

theorem local_window (B L:ℕ) (z:F) (hz:0<height z) (bz:height z≤B):
    ∃ E:Allow F,∃M:ℕ,LocalWindow E B L M:=by
  obtain ⟨D,g,e,h⟩:=exists_best (144*L*B) z hz
  have p:0<Finsupp.degree D:=by
    have u:=(finite_rank D).2
    unfold dim at e
    omega
  obtain ⟨E,a⟩:=optimum D p
  let n:=Finsupp.degree D
  let d:=dim D
  let M:=8*d*B/n+1
  have lo:8*d*B≤M*n:=by
    have u:=Nat.mod_lt (8*d*B) p
    have v:=Nat.mod_add_div (8*d*B) n
    rw [Nat.mul_comm n] at v
    unfold M
    rw [Nat.add_mul,one_mul]
    unfold n at *
    omega
  have hi:M*n ≤ 12*d*B:=by
    have l: n ≤ 4*d*B := (Nat.le_mul_of_pos_right n (loss_pos E hz)).trans
      ((cheap a h p z).trans (Nat.mul_le_mul_left _ bz))
    unfold M
    rw [Nat.add_mul,one_mul]
    linarith only [Nat.div_mul_le_self (8*d*B) n,l]
  have wide:2*L*M ≤ dim E:=by
    have r:d ≤ 3*n:=by
      have t:=(finite_rank D).2
      unfold d n dim
      omega
    have y:d≤2*dim E:=a.large
    have u:=Nat.mul_le_mul_left (2*L) hi
    have v:=Nat.mul_le_mul_left (2*L*12) (Nat.mul_le_mul_right B r)
    have t:=Nat.mul_le_mul_right n g
    change 144*L*B*n ≤ d*n at t
    apply Nat.le_of_mul_le_mul_right _ p
    change _ * n ≤ dim E*n
    linarith only [u,v,t,Nat.mul_le_mul_right n y]
  have down (T:Allow F) (ht:toll E T ≤ L*M):Finsupp.degree T≤48*L*B:=by
    have u:2≤d:=e
    have v:d≤2*dim E:=a.large
    have y:d*Finsupp.degree T ≤ 2*n*toll E T:=a.lower T (by rw [mul_assoc] at wide;omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
    linarith only [y,Nat.mul_le_mul_left (2*n) ht,Nat.mul_le_mul_left (2*L) hi,Nat.zero_le (L*d*B)]
  refine ⟨E,M,⟨⟨Nat.succ_pos _,wide,?_,?_⟩,?_⟩⟩
  · intro x hx
    have u:n*A1.loss E x ≤ 4*d*B:=(cheap a h p x).trans (Nat.mul_le_mul_left _ hx)
    apply Nat.le_of_mul_le_mul_right _ p
    change _ * n ≤ M*n
    linarith only [u,lo]
  · intro x hx
    rw [←deg_burden]
    exact down _ ((global_eq E x).le.trans hx)
  intro P x hx
  rw [←principal_degree]
  apply down
  unfold due charge at hx
  rw [narrow_eq] at hx
  exact hx

#print axioms local_window
end Places7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
/- End of Extract7Places -/

/- Start of QE7JetPrime -/
section

/-! A velocity prime is detected by two scalar projections. This tests the exact public relation with sparse specializations retained. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
variable {x y p c v w : A → Pt ℂ} {inf : Unbounded ℂ} {cl : Chords.T3Fiber.Closed ℂ}
lemma project_speed {f : A → ℂ} (a : B.ok 1 f) (b : Plain B v) :
    B.ok 3 (fun j => proj (f j) (v j)) :=
  B.add (B.raise b.1 (by decide)) (B.mul (B.mul a a) b.2)

lemma radial (px : Plain B p) (cx : Plain B c) (vx : Plain B v) (wx : Plain B w) :
    Form B 4 (fun j => Radial (p j) (c j) (v j) (w j)) :=
  equation (project_speed (B.sub px.1 cx.1) vx) (project_speed (B.sub px.1 cx.1) wx)

lemma transverse (a : Plain B x) (b : Plain B y) (g : Plain B c) :
    Form B 3 (fun j => Transverse (x j) (y j) (c j)) :=
  inequation (B.mul (B.sub a.1 g.1) (B.sub a.1 g.1)) (B.mul (B.sub b.1 g.1) (B.sub b.1 g.1))

def fitCost (d : ℕ) := times 3 (pointCost (times (acceptsCost d) 4))
def primeCost (d : ℕ) := pointHigh (fitCost d)

lemma compatible (l : I → Signals ℂ d) (i : I) (a : Plain B c) (b : Plain B w) (u : Plain B p) :
    Form B (fitCost d) (fun j => (scalarLaw cl inf l).fits i (c j) (w j) (p j)) := by
  have f := Plain.fresh B
  exact (u.onForm a).inter (point_ex (fun j t => accepts (l i) (p j) t ∧ Radial (p j) (c j) t (w j))
    ((signal (l i) u.up f).inter (radial u.up a.up f b.up)))

lemma primary (l : I → Signals ℂ d) (i : I) (a : Plain B c) (b : Plain B w) :
    Form B (primeCost d) (fun j => prime (scalarLaw cl inf l) i (c j) (w j)) := by
  have f := Plain.fresh B
  have u := (point_test (fun j => (scalarLaw cl inf l).fits i (c j) (w j))
    (compatible l i a.up b.up f)
    (compatible l i a.up b.up (p:=fun z => (port z).swap) ⟨f.2,f.1⟩)).1
  exact u.congr (fun _ => unlimited_iff.symm)

lemma clean (l : I → Signals ℂ d) (i : I) (t : Tame B r) (a : Plain B c) (b : Plain B w) :
    Form B (negCost r (primeCost d)) (fun j => Clean (scalarLaw cl inf l) i (c j) (w j)) :=
  (primary l i a b).neg t

lemma primeGrowth : Growth primeCost :=
  ((Growth.const 3).timesG (acceptsGrowth.timesG (Growth.const 4)).point).high
#print axioms clean
end Charges
end QE7
end

end
/- End of QE7JetPrime -/

/- Start of Vel7CodedAdapter -/
section


/-! Turn the polynomial two-role bound and the one-hop auxiliary projection
into the exact natural packet budget used by the coded board. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  E104Plane E104Plane.Paired Cutting Packets T4.Atoms Occ.Velocity7 Occ

variable {F I : Type} [Lean.Grind.Field F] {sl : RealSlice F}
  {V : I → Link F} {d s C : Nat}

def codedCoefficient (d a₀ a : Nat) : Nat := 4*((d+2)^occupancyPriceExponent a₀ a)^2

theorem codedCoefficient_polynomial (d a₀ a : Nat) :
    codedCoefficient d a₀ a ≤ (d+2)^(2*occupancyPriceExponent a₀ a+2) := by
  let e := occupancyPriceExponent a₀ a
  have h : (4:Nat) ≤ (d+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 2
  calc
    _ ≤ (d+2)^2*((d+2)^e)^2 := Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [← pow_mul,← pow_add]
      congr 1
      change 2+e*2 = 2*e+2
      omega

theorem coded_square_budget {n U A : Nat} {K : ℝ} (hn : 0 < n)
    (cap : (U:ℝ) ≤ K*(n:ℝ)^(1/2-18*eta)) (k : K^2 ≤ A) :
    (U^2)^velocityExponent*n ≤ A^velocityExponent*n^velocityExponent := by
  let N := (n:ℝ)
  let T := velocityExponent
  have np : 0 < N := by
    change (0:ℝ) < (n:ℝ)
    exact_mod_cast hn
  have one : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast Nat.succ_le_of_lt hn
  have grow : N^(1-36*eta) ≤ N^(1-eta) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num [eta])
  have sq : (N^(1/2-18*eta))^2 = N^(1-36*eta) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul np.le]
    congr 1
    push_cast
    ring
  have U_sq : (U:ℝ)^2 ≤ (A:ℝ)*N^(1-eta) := by
    calc
      _ ≤ (K*N^(1/2-18*eta))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) cap _
      _ = K^2*N^(1-36*eta) := by rw [mul_pow,sq]
      _ ≤ _ := mul_le_mul k grow (Real.rpow_nonneg np.le _) (Nat.cast_nonneg _)
  have exp : (1-eta)*(T:ℝ)+1 = (T:ℝ) := by norm_num [T,velocityExponent,eta]
  have rate : (N^(1-eta))^T*N = N^T := by
    calc
      _ = N^((1-eta)*(T:ℝ))*N^(1:ℝ) := by
        rw [Real.rpow_mul np.le,Real.rpow_natCast,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add np,exp,Real.rpow_natCast]
  have budget : ((U:ℝ)^2)^T*N ≤ (A:ℝ)^T*N^T := by
    calc
      _ ≤ ((A:ℝ)*N^(1-eta))^T*N := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) U_sq _) np.le
      _ = _ := by rw [mul_pow,mul_assoc,rate]
  exact (Nat.cast_le (α:=ℝ)).mp (by simpa only [Nat.cast_mul,Nat.cast_pow] using budget)

def CodedOffers (sl : RealSlice F) (V : I → Link F) (d a₀ a board : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
    {aux : X → Pt F} {n : Nat}, Table R sl n → Function.Injective aux →
    (∀ x y z, H x y z → V i (aux x) (R.q y) (R.r z)) →
    ∃ k e : Nat, k ≤ (d+2)^a₀ ∧ board ≤ k ∧ e ≤ k ∧
      Sends (swapH (rotH H)) aux R.r board e ∧
      ∀ j, Nonempty (ImageOffer R n j ((d+j+2)^a))

def CodedFinish (sl : RealSlice F) (V : I → Link F) (board v A s C : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {R : Realization F H}
    {aux : X → Pt F} {n h : Nat}, Table R sl n → Occ.Busy H h →
    (n:ℝ)^(1-eta) ≤ (h:ℝ) → Function.Injective aux →
    (∀ x y z, H x y z → V i (aux x) (R.q y) (R.r z)) →
    ∀ U, (U^2)^v*n ≤ A^v*n^v →
      Tight aux board U → Tight R.q board U → Tight R.r board U → Cost H n s C

theorem coded_price_from_occupancy (d a₀ a board : Nat)
    (geometry : CodedOffers sl V d a₀ a board) (supports : ∀ j, SupportPrice sl j ((j+2)^a) 342)
    (board_cost : CodedFinish sl V board velocityExponent (codedCoefficient d a₀ a) s C) :
    BusyCodedAt sl V s C := by
  intro i X Y Z H R aux n h table busy density injective includes
  obtain ⟨k,e,k_cap,bd,ed,send,offer⟩ := geometry i table injective includes
  obtain ⟨U,_,U_cap,qu,ru⟩ :=
    polynomial_two_role_occupancy table busy density d k a₀ a k_cap offer supports
  let K := ((d:ℝ)+2)^occupancyPriceExponent a₀ a
  obtain ⟨W,W_cap,au,qw,rw⟩ := coded_auxiliary_occupancy table busy density send ed qu ru K U_cap
  have coef : (2*K)^2 ≤ (codedCoefficient d a₀ a:ℝ) := by
    unfold codedCoefficient
    push_cast
    change (2*K)^2 ≤ 4*K^2
    nlinarith
  have budget := coded_square_budget table.pos W_cap coef
  exact board_cost i table busy density injective includes W budget
    (fun f dg nz => au.tight f dg nz)
    (fun f dg nz => qw.tight f (upPlane dg bd) nz)
    (fun f dg nz => rw.tight f (upPlane dg bd) nz)

#print axioms codedCoefficient_polynomial
#print axioms coded_square_budget
#print axioms coded_price_from_occupancy
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7CodedAdapter -/

/- Start of Vel7Ledger -/
section



/-! Exact power and coefficient bookkeeping for the geometric glare and
regularity split. This reuses the public geometric estimates at their
individual branches, with the effective scalar bounds passed explicitly. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Cutting Packets T4.Atoms Occ.Velocity7

variable {F I : Type} [Lean.Grind.Field F] {sl : RealSlice F}
  {L R' : Laws I F} {U : Law I F} {W V : Test I F} {s C D : Nat}

def LedgerAt (sl : RealSlice F) (W : Test I F) (s C : Nat) : Prop :=
  ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : Nat}
    (P : X → Jet F) (Q : Y → Jet F) (R : Z → Jet F) (K : X → Y → Z → Jet F),
    Table J sl n → (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) →
    (∀ z, (R z).x=J.r z) → (∀ x y z, H x y z → (K x y z).x=J.c x y z) →
    (∀ x y z, H x y z → W i (P x) (Q y) (R z) (K x y z)) → Cost H n s C

theorem LedgerAt.union (a : LedgerAt sl W s C) (b : LedgerAt sl V s D) (ps : 0 < s) :
    LedgerAt sl (fun i P Q R K => W i P Q R K ∨ V i P Q R K) s (C+D) := by
  intro i X Y Z H J n P Q R K table p q r k hit
  let A := fun x y z => H x y z ∧ W i (P x) (Q y) (R z) (K x y z)
  let B := fun x y z => H x y z ∧ V i (P x) (Q y) (R z) (K x y z)
  apply cost_union_same_power (H₁:=A) (H₂:=B) table.pos ps
  · exact fun x y z h => (hit x y z h).imp (And.intro h) (And.intro h)
  · exact a i P Q R K (table.sub fun _ _ _ h => h.1) p q r
      (fun _ _ _ h => k _ _ _ h.1) (fun _ _ _ h => h.2)
  · exact b i P Q R K (table.sub fun _ _ _ h => h.1) p q r
      (fun _ _ _ h => k _ _ _ h.1) (fun _ _ _ h => h.2)

theorem LedgerAt.weaken (a : LedgerAt sl W s C)
    (h : ∀ i P Q R K, V i P Q R K → W i P Q R K) : LedgerAt sl V s C := by
  intro i X Y Z H J n P Q R K t p q r k hit
  exact a i P Q R K t p q r k (fun x y z e => h _ _ _ _ _ (hit x y z e))

theorem LedgerAt.rot (a : LedgerAt sl W s C) :
    LedgerAt sl (fun i P Q R K => W i Q R P K) s C := by
  intro i X Y Z H J n P Q R K t p q r k hit
  obtain ⟨j,g,b⟩ := a i Q R P (fun y z x => K x y z) t.rot q r p
    (fun _ _ _ w => k _ _ _ w) (fun _ _ _ w => hit _ _ _ w)
  exact ⟨j,AtMost.pull (fun t => (t.2.1,t.2.2,t.1))
    (fun _ _ e => congrArg (fun t => (t.2.2,t.1,t.2.1)) e) (fun _ e => e) g,b⟩

theorem LedgerAt.power (a : LedgerAt sl W s C) (pos : 0 < s) {t : Nat} (le : s ≤ t) :
    LedgerAt sl W t C := by
  intro i X Y Z H J n P Q R K u p q r k hit
  exact cost_at_power u.pos pos le (a i P Q R K u p q r k hit)

theorem diameter_at [IsCharP F 0] (sl : RealSlice F) :
    LedgerAt sl (fun (_ : I) _ Q R _ => ¬gap4 Q.x R.x) 2 2 := by
  intro i X Y Z H J n P Q R C h p q r s hit
  have a := diaCommon (F:=F) (by grind) J.q J.r h.sep.inj.2.1 h.sep.inj.2.2
    (Classical.choice h.xs) (Classical.choice h.ys) h.lat
    (fun x y z w => by rw [←q,←r]; exact hit x y z w)
  let K := n*(3*n^2)
  obtain ⟨m,t,_,w⟩ := Occ.largest (fun j => j^2 ≤ K) (by simp) K
  refine ⟨m,AtMost.of_list ?_,?_⟩
  · intro l nl sub
    have g := latinSquare (Classical.choice h.zs) h.lat a l nl sub
    exact w _ (Nat.le_trans (Nat.le_self_pow (show 2≠0 by decide) _) g) g
  · apply Nat.le_trans (Nat.mul_le_mul_right n t)
    calc
      K*n=3*(n^2)^2 := by unfold K; simp only [Nat.pow_two];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem dark_at [IsCharP F 0] (inf : Unbounded F) (D : Nat)
    (cover : ∀ i, Within (dark U i) D) :
    LedgerAt sl (fun i _ _ _ C => dark U i C.x) 1 (D+2*D) := by
  intro i X Y Z H J n P Q R C t p q r h hit
  obtain ⟨f,a,b,e⟩ := cover i
  have u : AtMost (fun x => ¬properAt f (J.p x)) D :=
    AtMost.pull _ t.sep.inj.1 (fun _ z => z) (a.exceptional b inf)
  have v := rows (Q:=fun x (w : Y × Z) => H x w.1 w.2) u
    (fun x _ => rowCap t.lat (x:=x) (totalLabels t.ys) (fun _ _ _ => trivial))
  have w := rows (Q:=fun x (w : Y × Z) => H x w.1 w.2)
    (I:=fun x => properAt f (J.p x))
    ((totalLabels t.xs).weaken (fun _ _ => trivial))
    (fun x good => viaCenters (x:=x) J (a.base.cut (J.p x) good)
      (fun u l => ⟨l,by rw [←h _ _ _ l]; exact e _ (hit _ _ _ l),
        Chords.symm (J.tri _ _ _ l).1⟩))
  apply linear
  rw [Nat.add_mul,Nat.mul_comm (2*D)]
  apply (v.union w).weaken
  intro a m
  exact (Classical.em _).elim (fun p => .inr ⟨p,m⟩) (fun p => .inl ⟨p,m⟩)

theorem tag_cap_of_fibers (inf : Unbounded F) (cap : ∀ i p, AtMost (U.rel i p) C) :
    ∀ i, AtMost (tag U i) C := by
  intro i
  apply (planeTypical inf).separate _ (fun x V z => V.vel x=z) (U.rel i) (cap i)
  · exact fun V w => (planeTypical inf).mono (P:=fun p => U.rel i p (V.vel p)) w
      (fun p h => ⟨_,h,rfl⟩)
  · intro V W _ _ ne
    have c : Cofinite (fun x => ¬ ∃ y, V.vel (x,y)=W.vel (x,y)) :=
      ⟨2,(rigidCancel ne).weaken fun _ z => Classical.byContradiction z⟩
    exact (axisTypical inf).mono c (fun x h => (axisTypical inf).mono cofAll
      (fun y _ _ a b => h ⟨y,a.trans b.symm⟩))

theorem odd_at (tag_cap : ∀ i, AtMost (tag U i) C) :
    LedgerAt sl (fun i P _ _ K => odd U i P K) 1 (C*2) := by
  intro i X Y Z H J n P Q R K t p q r h hit
  apply linear
  rw [Nat.mul_comm]
  apply AtMost.weaken (rows (Q:=fun x (w : Y × Z) => H x w.1 w.2) (totalLabels t.xs) ?_)
    (fun _ w => ⟨trivial,w⟩)
  intro x _
  apply viaCenters (x:=x) J ((tag_cap i).proj (fun V _ => tag.hit V (P x)))
  intro w u
  obtain ⟨V,a,j,z,k⟩ := hit _ _ _ u
  refine ⟨u,V,a,?_⟩
  rw [←h _ _ _ u]
  exact ⟨j.hit,z,by rw [←k]; exact j.one⟩

def glarePrice (D C : Nat) : Nat := (D+2*D)+(C*2+(C*2+C*2))

theorem glare_at [IsCharP F 0] (inf : Unbounded F) (ps : 0 < s)
    (dark_cover : ∀ i, Within (dark U i) D) (tag_cap : ∀ i, AtMost (tag U i) C) :
    LedgerAt sl (Glare U) s (glarePrice D C) := by
  have o := (odd_at (sl:=sl) tag_cap).power (by decide) ps
  have d := (dark_at (sl:=sl) inf D dark_cover).power (by decide) ps
  apply (d.union (o.union (o.rot.union o.rot.rot ps) ps) ps).weaken
  rintro i P Q R K ⟨a,p,q,r,u⟩
  by_cases e : ∃ V, tag U i V ∧ K.v=V.vel K.x
  · obtain ⟨V,h,z⟩ := e
    right
    by_cases f : P.v=V.vel P.x
    · right
      by_cases g : Q.v=V.vel Q.x
      · exact .inr ⟨V,h,r,u V f g,z⟩
      · exact .inl ⟨V,h,q,g,z⟩
    · exact .inl ⟨V,h,p,f,z⟩
  · exact .inl ⟨K.v,a,e⟩

theorem regular_at (graph : BillAt sl (Velocity.graph L R') s C) :
    LedgerAt sl (Edge L R' · · · · ·) s C := by
  intro i X Y Z H J n P Q R K a p q r _ e
  exact graph i P a p (fun x y z w => ⟨Q y,R z,K x y z,e x y z w,q y,r z⟩)

theorem live_at [IsCharP F 0] {Cg Cl Cr : Nat} (ps : 2 ≤ s)
    (regular : BillAt sl (graph L R') s Cg)
    (left : LedgerAt sl (Glare L.one) s Cl) (right : LedgerAt sl (Glare R'.one) s Cr) :
    LedgerAt sl (fun i P Q R C => Live L R' i P Q R C) s (Cg+((Cl+Cr)+(2+(2+2)))) := by
  have pos : 0 < s := by omega
  let V : Test I F := fun i P Q R C =>
    Triple P.x Q.x R.x C.x ∧ Live L R' i P Q R C
  have d := (diameter_at (I:=I) sl).power (by decide) ps
  have t : LedgerAt sl V s (Cg+((Cl+Cr)+(2+(2+2)))) := by
    apply ((regular_at regular).union ((left.union right pos).union
      (d.union (d.rot.union d.rot.rot pos) pos) pos) pos).weaken
    rintro i P Q R C ⟨h,g⟩
    by_cases a : prime L.one i C.x C.v
    · exact .inr (.inl (.inl ⟨a,g.a,g.b,g.c,g.first⟩))
    by_cases b : prime R'.one i C.x C.v
    · exact .inr (.inl (.inr ⟨b,g.a,g.b,g.c,g.first⟩))
    by_cases u : gap4 Q.x R.x
    · by_cases v : gap4 R.x P.x
      · by_cases w : gap4 P.x Q.x
        · obtain ⟨p,q,r,pq,qr,pr⟩ := h
          have x : gap4 P.x R.x := by unfold gap4 at *; grind
          exact .inl ⟨g.a,⟨g.b,g.qv,g.qw,a,transOfGap p q pq w⟩,
            ⟨g.c,g.rv,g.rw,b,transOfGap p r pr x⟩,transOfGap q r qr u,g.rank⟩
        · exact .inr (.inr (.inr (.inr w)))
      · exact .inr (.inr (.inr (.inl v)))
    · exact .inr (.inr (.inl u))
  intro i X Y Z H J n P Q R C a p q r h e
  apply t i P Q R C a p q r h
  intro x y z b
  refine ⟨?_,e x y z b⟩
  rw [p,q,r,h x y z b]
  exact J.tri x y z b

#print axioms dark_at
#print axioms tag_cap_of_fibers
#print axioms glare_at
#print axioms live_at
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Ledger -/

/- Start of Chord7Balanced -/
section


/-! Strict balanced representatives in arbitrary prescribed open neighborhoods.
The same bound holds in every preconnected subset of the complement. -/
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Chord7.Flexible
set_option maxHeartbeats 280000
variable {A : Type} {k h j n : ℕ}

variable [Fintype A]

theorem mass_bound {D : ℕ} {U : A → Set (Room k)}
    (s : Stage U j D) (C : Set (Room k)) (conn : IsPreconnected C)
    (off : ∀ p ∈ C, aeval p s.W ≠ 0) :
    2^j * (univ.filter fun a => s.x a ∈ C).card ≤ Fintype.card A + 2^j := by
  let S := univ.filter fun a => s.x a ∈ C
  rcases S.eq_empty_or_nonempty with empty|⟨b,bm⟩
  · change 2^j * S.card ≤ _
    rw [empty,card_empty,mul_zero]
    exact Nat.zero_le _
  have meet (a : A) (am : a ∈ S) : (s.V a ∩ C).Nonempty :=
    ⟨s.x a,s.inside a,(mem_filter.mp am).2⟩
  have sub : S ⊆ piece s.u (s.u b) := by
    intro a am
    exact mem_filter.mpr ⟨mem_univ _,s.sep C conn off a b (meet a am) (meet b bm)⟩
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (s.mass _)

theorem partition (linear : Fan7.LinearBisect) (hk : 1 ≤ k) (h : ℕ)
    (x : A → Fin k → ℝ) (U : A → Set (Fin k → ℝ))
    (opened : ∀ a, IsOpen (U a)) (inside : ∀ a, x a ∈ U a) :
    ∃ (W : MvPolynomial (Fin k) ℝ) (y : A → Fin k → ℝ),
      W ≠ 0 ∧ W.totalDegree ≤ 6*k^2*2^h ∧
      (∀ a, y a ∈ U a ∧ aeval (y a) W ≠ 0) ∧
      ∀ p, (2^h)^k * (univ.filter fun a =>
        y a ∈ connectedComponentIn {z | aeval z W ≠ 0} p).card ≤
          Fintype.card A + (2^h)^k := by
  obtain ⟨s⟩ := rounds linear hk x opened inside h
  refine ⟨s.W,s.x,s.nz,s.degree,fun a =>
    ⟨s.sub a (s.inside a),s.off a _ (s.inside a)⟩,?_⟩
  intro p
  rw [← pow_mul,mul_comm h k]
  apply mass_bound s _ isPreconnected_connectedComponentIn
  intro z m
  exact connectedComponentIn_subset {z | aeval z s.W ≠ 0} p m

#print axioms partition
end Chord7.Flexible

end
end
/- End of Chord7Balanced -/

/- Start of Local7Blend -/
section

/-! Combine a witness with frequency one in C and a witness with frequency one in D at exact price C plus D. No common input sample size is required. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
lemma frequency_join {u v : P → ℕ} (uc : 0 < C) (vd : 0 < D)
    (a : Dominated P u B C) (b : Dominated P v B D) :
    Dominated P (fun p => max (u p) (v p)) B (C+D) := by
  obtain ⟨J,w,x,m,f,h⟩ := a
  obtain ⟨I,z,y,n,g,k⟩ := b
  let pick := fun q : (Fin C ⊕ Fin D) × J × I =>
    Sum.elim (fun _ => x q.2.1) (fun _ => y q.2.2) q.1
  have all : Fintype.card ((Fin C ⊕ Fin D) × J × I) =
      (C+D) * (Fintype.card J * Fintype.card I) := by simp
  refine ⟨_,inferInstance,pick,by rw [all];positivity,?_,?_⟩
  · rintro ⟨i,j,l⟩
    cases i
    · exact f j
    · exact g l
  intro p
  rw [all]
  apply Nat.mul_le_mul_left
  change _ ≤ (univ.filter fun j => max (u p) (v p) ≤ poleAt p.val (pick j)).card
  rcases le_total (v p) (u p) with e|e
  · rw [max_eq_left e]
    refine (Nat.mul_le_mul_right _ (h p)).trans ?_
    let s := ((univ : Finset (Fin C)) ×ˢ (univ.filter fun i => u p ≤ poleAt p.val (x i))) ×ˢ
      (univ : Finset I)
    rw [show C * (univ.filter fun i => u p ≤ poleAt p.val (x i)).card * Fintype.card I =
      s.card by simp [s]]
    refine card_le_card_of_injOn (fun q => (Sum.inl q.1.1,q.1.2,q.2)) ?_ ?_
    · intro q l
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp
        (mem_product.mp (mem_product.mp l).1).2).2⟩
    rintro ⟨⟨a,b⟩,c⟩ _ ⟨⟨d,e⟩,f⟩ _ t
    simpa [and_assoc] using t
  rw [max_eq_right e]
  refine (Nat.mul_le_mul_left _ (k p)).trans ?_
  let s := (univ : Finset J) ×ˢ ((univ : Finset (Fin D)) ×ˢ
    (univ.filter fun i => v p ≤ poleAt p.val (y i)))
  rw [show Fintype.card J * (D * (univ.filter fun i => v p ≤ poleAt p.val (y i)).card) =
    s.card by simp [s]]
  refine card_le_card_of_injOn (fun q => (Sum.inr q.2.1,q.1,q.2.2)) ?_ ?_
  · intro q l
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp
      (mem_product.mp (mem_product.mp l).2).2).2⟩
  rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ t
  simpa [and_left_comm] using t
#print axioms frequency_join
end Panel5.Block7.Places7
end

end
/- End of Local7Blend -/

/- Start of Local7Floor -/
section


/-! Cost of the initial core threshold, including the exact projection
pins and the required fraction of surviving sites. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α E : Type} {P : Finset (Spot F)} {B C D K : Nat}

theorem dominated_sum {u : P → Nat} (bound : Dominated P u B C) :
    (∑ p, u p) ≤ C*B := by
  obtain ⟨J,w,y,pos,small,cover⟩ := bound
  let m := Fintype.card J
  have paid (p : P) : m*u p ≤ C*(∑ j, poleAt p.val (y j)) := by
    let big := (univ : Finset J).filter (fun j => u p ≤ poleAt p.val (y j))
    have cuts : big.card*u p ≤ ∑ j ∈ big, poleAt p.val (y j) := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun j h => (mem_filter.mp h).2)
    have all : (∑ j ∈ big, poleAt p.val (y j)) ≤ ∑ j, poleAt p.val (y j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    exact (Nat.mul_le_mul_right _ (cover p)).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (cuts.trans all))
  have height : (∑ j : J, ∑ p : P, poleAt p.val (y j)) ≤ m*B := by
    calc
      _ ≤ ∑ j : J, B := sum_le_sum (fun j _ => (sum_pole P (y j)).trans (small j))
      _ = _ := by simp [m]
  have families : m*(∑ p, u p) ≤ C*(m*B) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p : P, C*(∑ j, poleAt p.val (y j)) := sum_le_sum (fun p _ => paid p)
      _ = C*(∑ p : P, ∑ j : J, poleAt p.val (y j)) := by rw [mul_sum]
      _ = C*(∑ j : J, ∑ p : P, poleAt p.val (y j)) := congrArg (fun z => C*z) sum_comm
      _ ≤ _ := Nat.mul_le_mul_left _ height
  rw [← Nat.mul_assoc,Nat.mul_comm C m,Nat.mul_assoc] at families
  exact Nat.le_of_mul_le_mul_left families pos

theorem initial_floor [DecidableEq α] {V : Finset α} {H : Finset E} {s : E → Finset α}
    {c : E → α → Fin 2 → F} {W : Finset (α × Fin 2)} {u : P → α → Nat} {v : P → E → Nat}
    (prices : Prices P V H s c W u v D B K) (pos : 0 < V.card) :
    ∃ a : P → Nat, (∑ p, a p) ≤ (100*D+W.card)*80*B ∧
      ∀ p h, a p ≤ h → FloorAt V W (u p) D h := by
  let n := V.card
  let G (p : P) := ∑ i ∈ V, u p i
  let pin (p : P) := ∑ w ∈ W, u p w.1
  let floor (p : P) := 100*D*G p/n
  let a (p : P) := floor p+pin p
  have site (i : α) (hi : i ∈ V) : (∑ p, u p i) ≤ 80*B := dominated_sum (prices.low i hi)
  have full : (∑ p, G p) ≤ n*(80*B) := by
    unfold G
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ V, 80*B := sum_le_sum site
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  have pins : (∑ p, pin p) ≤ W.card*(80*B) := by
    unfold pin
    rw [sum_comm]
    calc
      _ ≤ ∑ w ∈ W, 80*B := sum_le_sum (fun w hw => site w.1 (prices.mem w hw))
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]
  have physical : (∑ p, floor p) ≤ 100*D*(80*B) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    calc
      _ ≤ ∑ p : P, 100*D*G p := sum_le_sum (fun p _ => Nat.div_mul_le_self _ _)
      _ ≤ (100*D)*(n*(80*B)) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ full
      _ = _ := by ac_rfl
  refine ⟨a,?_ ,?_⟩
  · unfold a
    rw [sum_add_distrib,Nat.mul_assoc,Nat.add_mul]
    exact add_le_add physical pins
  · intro p h ah
    have pin_bound : pin p ≤ h := (Nat.le_add_left ..).trans ah
    refine ⟨fun w hw => (single_le_sum (fun _ _ => Nat.zero_le _) hw).trans pin_bound,?_⟩
    let bad := V.filter (fun i => h < u p i)
    have count : bad.card*(h+1) ≤ G p := by
      unfold G
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i m => (mem_filter.mp m).2)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _))
    have q : floor p < h+1 := Nat.lt_succ_of_le ((Nat.le_add_right ..).trans ah)
    have small : 100*D*G p < (h+1)*n := (Nat.div_lt_iff_lt_mul pos).mp q
    have comparison : (100*D*bad.card)*(h+1) < n*(h+1) := calc
      _ = (100*D)*(bad.card*(h+1)) := by ac_rfl
      _ ≤ (100*D)*G p := Nat.mul_le_mul_left _ count
      _ < _ := by simpa only [Nat.mul_comm n (h+1)] using small
    exact (Nat.lt_of_mul_lt_mul_right comparison).le

#print axioms dominated_sum
#print axioms initial_floor
end Panel5.Block7.Places7
end

end
/- End of Local7Floor -/

/- Start of Local7Integral -/
section

/-! Normalize a local estimate by the largest attainable pole below the output allowance. All vectors can be scaled by the same scalar. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
lemma shift_down {p : Spot F} (Z : ℕ) :
    ∃ t : F, (∀ x, poleAt p x ≤ Z → poleAt p (t*x) ≤ 0) ∧
      ∀ (x : F) (k : ℕ), poleAt p (t*x) ≤ k → poleAt p x ≤ Z+k := by
  let s := (range (Z+1)).filter (fun k => Hit p k)
  have ne : s.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),1,pole_one _⟩⟩
  let q := s.max' ne
  have m : q ∈ s := max'_mem _ _
  have sz : q ≤ Z := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp m).1)
  have v : ∀ x, poleAt p x ≤ Z → poleAt p x ≤ q := fun x e =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),x,rfl⟩)
  by_cases z : q = 0
  · refine ⟨1,fun x h => ?_,fun x k h => ?_⟩
    · simpa [z] using v x h
    · rw [one_mul] at h
      exact h.trans (Nat.le_add_left ..)
  obtain ⟨y,hy⟩ := (mem_filter.mp m).2
  obtain ⟨ny,e⟩ := order_of_pos (show 0 < poleAt p y by omega)
  refine ⟨y⁻¹,?_,?_⟩
  · intro x h
    by_cases nx : x = 0
    · simp [nx]
    have g := ((at_le ..).mp (v x h)).resolve_left nx
    apply (at_le ..).mpr
    right
    rw [Place.prod _ _ _ (inv_ne_zero ny) nx,inverse_ord p ny,e,hy]
    omega
  intro x k h
  have u := mul_le (show poleAt p y ≤ Z by omega) h
  rwa [←mul_assoc,mul_inv_cancel₀ ny,one_mul] at u

variable {p : Spot F} {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {W : Finset (α × Fin 2)} {u : α → ℕ} {v : ι → ℕ} {h : ℕ}

lemma scale_row (t : F) (x : α → Fin 2 → F) (e : ι) :
    baseRow s c (fun i j => t*x i j) e = t * baseRow s c x e := by
  simp only [baseRow,row,Finset.mul_sum,mul_add,mul_assoc]

lemma integral_core (f : ∀ (x : α → Fin 2 → F),
    (∀ e ∈ H, Inside s u v h e → poleAt p (baseRow s c x e) ≤ 0) →
    (∀ w ∈ W, poleAt p (x w.1 w.2) ≤ 0) →
    ∀ i ∈ V, u i ≤ h → ∀ j, poleAt p (x i j) ≤ K*h) :
    CoreBound p V H s c W u v h K := by
  intro x Z a b i m l j
  obtain ⟨t,w,z⟩ := shift_down (p:=p) Z
  apply z
  apply f (fun i j => t*x i j) _ _ i m l
  · intro e he d
    rw [scale_row]
    exact w _ (a e he d)
  exact fun y g => w _ (b y g)
#print axioms integral_core
end Panel5.Block7.Places7
end

end
/- End of Local7Integral -/

/- Start of Local7Mix -/
section

/-! At a fixed place at most one complex scalar can cancel a leading pole. A single linear combination works at all the tested places. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable {p : Spot F} {x y : F} {a b : ℂ} {M : ℕ}
lemma pole_const (p : Spot F) (a : ℂ) : poleAt p (algebraMap ℂ F a) ≤ 0 := by
  have h := sum_pole ({p} : Finset (Spot F)) (algebraMap ℂ F a)
  rw [← sum_subtype {p} (fun _ => Iff.rfl) (fun z => poleAt z (algebraMap ℂ F a)),sum_singleton] at h
  exact h.trans (constant_zero F a).le

lemma scalar_le (a : ℂ) (h : poleAt p x ≤ M) : poleAt p (algebraMap ℂ F a*x) ≤ M :=
  (mul_le (pole_const p a) h).trans (zero_add M).le

def blend (a : ℂ) (x y : F) := x + algebraMap ℂ F a * y
lemma cancelled (ne : a ≠ b) (l : poleAt p (blend a x y) ≤ M)
    (r : poleAt p (blend b x y) ≤ M) :
    max (poleAt p x) (poleAt p y) ≤ M := by
  have u := sub_le l r
  rw [blend,blend,add_sub_add_left_eq_sub,←sub_mul,←map_sub] at u
  have v := scalar_le (a-b)⁻¹ u
  rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one,one_mul] at v
  have k := sub_le l (scalar_le a v)
  rw [blend,add_sub_cancel_right] at k
  exact max_le k v

theorem paired (P : Finset (Spot F)) (x y : F) :
    ∃ z : F, height z ≤ height x + height y ∧
      ∀ p ∈ P, max (poleAt p x) (poleAt p y) ≤ poleAt p z := by
  let bad := fun p => {a : ℂ | poleAt p (blend a x y) < max (poleAt p x) (poleAt p y)}
  have h (p : Spot F) : (bad p).Subsingleton := by
    intro a l b r
    by_contra ne
    have j := cancelled (x:=x) (y:=y) (p:=p) ne
      (le_max_left (poleAt p (blend a x y)) (poleAt p (blend b x y))) (le_max_right ..)
    exact (max_lt l r).not_ge j
  obtain ⟨a,ha⟩ := (P.finite_toSet.biUnion (t:=bad) (fun p _ => (h p).finite)).exists_notMem
  refine ⟨blend a x y,?_,fun p q => le_of_not_gt fun t =>
    ha (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨q,t⟩⟩)⟩
  exact (sizeH_add (ffDiv F) _ _).trans (Nat.add_le_add_left
    ((sizeH_mul (ffDiv F) _ _).trans (by rw [constant_zero,zero_add])) _)
#print axioms paired
end Panel5.Block7.Places7
end

end
/- End of Local7Mix -/

/- Start of Local7Spread -/
section


/-! At a failed local inverse test, a single large coordinate forces a
positive fraction of all sites to carry a large pole. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α E : Type} [DecidableEq α] {P : Finset (Spot F)} {B D K : Nat}
  {V : Finset α} {H : Finset E} {s : E → Finset α} {W : Finset (α × Fin 2)}
  {u : P → α → Nat} {v : P → E → Nat} {c : E → α → Fin 2 → F}

def SolvesOnStars (P : Finset (Spot F)) (V : Finset α) (H : Finset E) (s : E → Finset α)
    (c : E → α → Fin 2 → F) (u : P → α → Nat) (v : P → E → Nat) : Prop :=
  ∀ i ∈ V, ∀ (p : P) (U : Finset E), 10*((starAt H s i) \ U).card ≤ (starAt H s i).card →
    SolvesAt p.val c i (U.filter (fun e => v p e ≤ u p i)) (u p i)

theorem only_loses_at_most (design : A1.Data V H s D) (bad : Finset α) (i : α) :
    ((starAt H s i) \ (A1.only H s bad i)).card ≤ bad.card := by
  let missing := (starAt H s i) \ (A1.only H s bad i)
  have witness (e : E) (he : e ∈ missing) : ∃ j, j ∈ s e ∧ j ∈ bad ∧ j ≠ i := by
    have a := mem_sdiff.mp he
    have z : ¬∀ j∈s e, j∈bad → j=i := fun ok => a.2 (mem_filter.mpr ⟨a.1,ok⟩)
    push Not at z
    exact z
  choose j hit using witness
  let pick (e : E) := if he : e ∈ missing then j e he else i
  have picks (e : E) (he : e ∈ missing) : pick e ∈ s e ∧ pick e ∈ bad ∧ pick e ≠ i := by
    simpa only [pick,dif_pos he] using hit e he
  apply card_le_card_of_injOn pick
  · exact fun e he => (picks e he).2.1
  intro e he f hf same
  have a := mem_filter.mp (mem_sdiff.mp he).1
  have b := mem_filter.mp (mem_sdiff.mp hf).1
  exact design.unique e a.1 f b.1 _ _ (picks e he).2.2 (picks e he).1 a.2
    (same.symm ▸ (picks f hf).1) b.2

theorem base_failure_spreads (design : A1.Data V H s D) (prices : Prices P V H s c W u v D B K)
    (solves : SolvesOnStars P V H s c u v) (p : P) (h : Nat)
    (floor : FloorAt V W (u p) D h) (x : α → Fin 2 → F)
    (outside : ∀ i, ¬(i ∈ V ∧ u p i ≤ h) → ∀ j, x i j = 0)
    (integral : ∀ e ∈ H, Inside s (u p) (v p) h e → poleAt p.val (baseRow s c x e) ≤ 0)
    (i : α) (hi : i ∈ V) (j : Fin 2) (large : (K+3)*h < poleAt p.val (x i j)) :
    V.card ≤ 20*D*(V.filter (fun i => ∃ j, h < poleAt p.val (x i j))).card := by
  let heavy := V.filter (fun i => ∃ j, h < poleAt p.val (x i j))
  let missed := V.filter (fun k => h < u p k)
  let bad := missed ∪ heavy
  let U := A1.only H s bad i
  let lost := (starAt H s i) \ U
  change V.card ≤ 20*D*heavy.card
  by_contra! few
  have ui : u p i ≤ h := by
    by_contra! m
    rw [outside i (fun t => m.not_ge t.2) j,pole_zero] at large
    omega
  have first : 20*D*missed.card ≤ V.card := by
    exact (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : (20:Nat) ≤ 100))).trans floor.2
  have total : 20*D*lost.card ≤ 2*V.card := by
    calc
      _ ≤ (20*D)*bad.card := Nat.mul_le_mul_left _ (only_loses_at_most design bad i)
      _ ≤ (20*D)*(missed.card+heavy.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ ≤ _ := by rw [mul_add,two_mul]; exact Nat.add_le_add first few.le
  have lost_limit : 10*lost.card ≤ (starAt H s i).card := by
    have t : 20*(D*lost.card) ≤ 2*V.card := by simpa only [Nat.mul_assoc] using total
    have t' : 10*(D*lost.card) ≤ V.card := by omega
    apply Nat.le_of_mul_le_mul_left _ design.pos
    calc
      _ = 10*(D*lost.card) := by ac_rfl
      _ ≤ V.card := t'
      _ ≤ _ := design.full i hi
  have z : ∀ e ∈ U.filter (fun e => v p e ≤ u p i), poleAt p.val (row x c e i) ≤ (K+1)*h := by
    intro e incoming
    have a := mem_filter.mp incoming
    have b : e ∈ starAt H s i ∧ ∀ y∈s e, y∈bad → y=i := mem_filter.mp a.1
    obtain ⟨eH,ie⟩ := mem_filter.mp b.1
    have paid : v p e ≤ h := a.2.trans ui
    have full (y : α) (ys : y ∈ s e) : u p y ≤ h := by
      by_cases equal : y = i
      · exact equal ▸ ui
      · by_contra! expensive
        have ym : y ∈ missed := mem_filter.mpr ⟨design.inc e eH ys,expensive⟩
        exact equal (b.2 y ys (mem_union_left _ ym))
    have max_site : localMax (s e) u p ≤ h := Finset.sup_le full
    have coeff (y : α) (ys : y ∈ s e) (q : Fin 2) :
        poleAt p.val (c e y q) ≤ K*h := (prices.cost p e eH y ys q).trans
      (Nat.mul_le_mul_left _ (max_le paid max_site))
    have sums : poleAt p.val (baseRow s c x e) ≤ (K+1)*h :=
      (integral e eH ⟨full,paid⟩).trans (Nat.zero_le _)
    have rest (y : α) (ys : y ∈ (s e).erase i) :
        poleAt p.val (row x c e y) ≤ (K+1)*h := by
      obtain ⟨other,mem⟩ := mem_erase.mp ys
      have not_large (j : Fin 2) : poleAt p.val (x y j) ≤ h := by
        by_contra! q
        have yp : y ∈ heavy := mem_filter.mpr ⟨design.inc e eH mem,j,q⟩
        exact other (b.2 y mem (mem_union_right _ yp))
      unfold row
      have m₁ := Places7.mul_le (not_large 0) (coeff y mem 0)
      have m₂ := Places7.mul_le (not_large 1) (coeff y mem 1)
      simpa only [Nat.add_mul,one_mul,Nat.add_comm (K*h) h] using Places7.add_le m₁ m₂
    have rest_sum := total_le ((s e).erase i) rest
    have isolate : row x c e i = baseRow s c x e-∑ y ∈ (s e).erase i, row x c e y := by
      unfold baseRow
      rw [← sum_erase_add _ _ ie]
      ring
    rw [isolate]
    exact Places7.sub_le sums rest_sum
  have top := solves i hi p U lost_limit x ((K+1)*h) z j
  have cap : (K+1)*h+u p i ≤ (K+3)*h := by
    calc
      _ ≤ (K+1)*h+h := Nat.add_le_add_left ui _
      _ = (K+2)*h := by rw [Nat.add_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact large.not_ge (top.trans cap)

#print axioms only_loses_at_most
#print axioms base_failure_spreads
end Panel5.Block7.Places7
end

end
/- End of Local7Spread -/

/- Start of Chord7JetPropagate -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

variable {d : K →+ K} {r : V →+ V} {t : W →+ W} {b : V}

def take (s : ℕ) (x : ℕ → V) : Fin s → V := fun i => x i

theorem take_pad (x : ℕ → V) (h : n < s) : pad (take s x) n = x n := by
  simp [pad,take,h]

theorem take_conv (Q : Quad K V W) (x y : ℕ → V) (h : n < s) :
    convolution Q (pad (take s x)) y n = convolution Q x y n ∧
    convolution Q y (pad (take s x)) n = convolution Q y x n := by
  constructor
  · apply sum_congr rfl
    intro i hi
    rw [take_pad x ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt h)]
  apply sum_congr rfl
  intro i hi
  rw [take_pad x ((Nat.sub_le n i).trans_lt h)]

theorem Along.propagate [CharZero K] (h : Along Q p d r t b) (kill : ∀ q : ℚ, d q = 0)
    (l : Lift Q p D a x s) :
    Along (repeated Q p D x s) (repeatProjection p s) d (coeffs r s)
      (coeffs (rowDer d t U) s) (take s (shift r b x)) := by
  constructor
  · apply RepeatKer.mpr
    constructor
    · intro n hn
      rw [linearPart, (take_conv _ _ _ hn).1,(take_conv _ _ _ hn).2,take_pad _ hn]
      rw [← linearPart,h.atBase,l.valid _ hn,map_zero]
    intro n hn ne i hi
    rw [take_pad _ hn,shift,if_neg ne,add_zero,h.place,l.pin _ hn i hi]
    split
    · exact kill _
    exact map_zero _
  · intro y
    funext i
    apply Prod.ext
    · change t (linearPart Q x (pad y) i) = linearPart Q x (pad (coeffs r s y)) i +
        (convolution Q (pad (take s (shift r b x))) (pad y) i +
         convolution Q (pad y) (pad (take s (shift r b x))) i)
      rw [pad_coeffs,(take_conv _ _ _ i.isLt).1,(take_conv _ _ _ i.isLt).2,h.linear]
    funext j
    by_cases e : i.val ≠ 0 ∧ j ∈ D <;> simp [coeffs,rowDer,repeated,e,h.place]
  · intro y z
    funext i
    apply Prod.ext
    · change t (convolution Q (pad y) (pad z) i) =
        convolution Q (pad (coeffs r s y)) (pad z) i +
        convolution Q (pad y) (pad (coeffs r s z)) i
      rw [pad_coeffs,pad_coeffs,h.conv]
    change (fun _ : U => d 0) = 0 + 0
    ext
    simp
  intro y i
  change p (pad (coeffs r s y) 0) i = d (p (pad y 0) i)
  rw [pad_coeffs,h.place]

#print axioms Along.propagate
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetPropagate -/

/- Start of Chord7RichParents -/
section

/-! A public cutoff cover may contain superfluous components.
Discard those without sample containment and charge their actual contacts. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

lemma raise_support {p : Z → Prop} (a : Support z e p) (le : e ≤ d) : Support z d p := by
  obtain ⟨k,kc,f,hf⟩ := a
  let R : Raw ℂ f.h (d+1) :=
    ⟨f.R.top,f.R.low,f.R.leadCap.trans (by omega),
      fun l m => (f.R.lowCap l m).trans (by omega),f.R.len,f.R.pos⟩
  have src : R.Source k f.X f.Y :=
    ⟨f.src.top,f.src.low,f.src.tr,f.src.degree,f.src.point,f.src.active⟩
  let g : Subcurve k d :=
    ⟨f.h,f.le.trans le,R,f.X,f.Y,src,f.vertical,upPlane f.plane (by omega)⟩
  exact ⟨k,kc,g,hf⟩

def covered (z : Z → Pt ℂ) (e : ℕ) (p : Z → Prop) (s : (Z → Prop) → Prop) : Prop :=
  AtMost s e ∧ (∀ q, s q → Support z e q) ∧
    AtMost (fun i => p i ∧ ∀ q, s q → ¬q i) e

theorem cover_parent (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1))
    {g : Pt ℂ → ℂ} (b : Plane e g) (nz : ∃ w, g w ≠ 0) :
    ∃ s, covered z e (fun i => g (z i) = 0) s := by
  obtain ⟨k,kc,_,⟨l,m,u⟩,_⟩ := coverTriples cl big b b b nz nz nz
  let s (q : Z → Prop) := ∃ f : Subcurve k e, f ∈ l ∧ ∀ i, f.eqn.f (z i) = 0 ↔ q i
  refine ⟨s,?_,?_,?_⟩
  · let L := l.map fun f i => f.eqn.f (z i) = 0
    refine (sized L ?_).increase (by simpa [L] using m)
    rintro q ⟨f,h,j⟩
    exact List.mem_map.mpr ⟨f,h,funext fun i => propext (j i)⟩
  · rintro q ⟨f,_,j⟩
    exact ⟨k,kc,f,j⟩
  apply AtMost.pull _ inj _ u
  rintro i ⟨h,n⟩
  exact ⟨(z i).2,h,fun f m eq =>
    n (fun a => f.eqn.f (z a)=0) ⟨f,m,fun _ => .rfl⟩ eq⟩

lemma covered.contact {p q : Z → Prop} {s : (Z → Prop) → Prop}
    (cov : covered z e p s) (pred : (Z → Prop) → Prop)
    (cost : ∀ u, s u → pred u → AtMost (fun i => u i ∧ q i) (loss e)) :
    AtMost (fun i => p i ∧ q i ∧ ∀ u, s u → u i → pred u) (enlarged e) := by
  have some : AtMost (fun i => ∃ u, s u ∧ pred u ∧ u i ∧ q i) (e*loss e) := by
    apply cov.1.proj (Q:=fun u i => pred u ∧ u i ∧ q i)
    intro u hu
    by_cases t : pred u
    · exact (cost u hu t).weaken fun _ h => h.2
    exact AtMost.of_list (by
      rintro (_|⟨i,l⟩) _ m
      · simp
      exact (t (m i List.mem_cons_self).1).elim)
  apply (cov.2.2.union some).weaken
  rintro i ⟨pi,qi,which⟩
  by_cases h : ∃ u, s u ∧ u i
  · obtain ⟨u,hu,a⟩ := h
    exact .inr ⟨u,hu,which _ hu a,a,qi⟩
  exact .inl ⟨pi,fun u hu a => h ⟨u,hu,a⟩⟩

#print axioms raise_support
#print axioms cover_parent
#print axioms covered.contact
end Chord7.Rich

end
end
/- End of Chord7RichParents -/

/- Start of QE7MorseLargeClasses -/
section

/-! Quantify the mass of the exceptional classes when R=p³ and the per-class threshold is n²/p². -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork
variable {X Y K : Type} [Fintype X] [Fintype Y] {k T n p t : ℕ}
  {P : X → Y → Prop} {c : X → K}

theorem by_filter (q : X → Prop) [DecidablePred q] :
    AtMost q (univ.filter q).card := by
  rw [←Fintype.card_subtype q]
  exact ⟨Fintype.equivFin _,(Fintype.equivFin _).injective⟩

theorem card_of_all (u : AtMost (fun _ : X => True) n) : Fintype.card X ≤ n := by
  obtain ⟨f,h⟩ := u
  let g : X → Fin n := fun x => f ⟨x,trivial⟩
  have e : Function.Injective g := fun _ _ eq => congrArg Subtype.val (h eq)
  exact (Fintype.card_le_of_injective g e).trans_eq (Fintype.card_fin _)

theorem exceptional_rows (g : Split P k (p^3) T c)
    (hn : 0 < n) (hp : 0 < p) (sz : (p^3)^k ≤ n^2) (ceil : n^2 ≤ p^2*t)
    (xx : Fintype.card X ≤ n^2) (yy : Fintype.card Y ≤ n^2) :
    (univ.filter fun x => c x ∈ expensive P c t).card * p ≤ 2*T*n^2 := by
  let J := (p^3)^k
  let s := expensive P c t
  have a : s.card*p ≤ T*J := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 2)
    calc
      _ ≤ s.card*p*(p^2*t) := Nat.mul_le_mul_left _ ceil
      _ = s.card*t*p^3 := by ring
      _ ≤ Fintype.card Y*(T*J) := expensive_bound g t
      _ ≤ (T*J)*n^2 := (Nat.mul_le_mul_right _ yy).trans_eq (mul_comm ..)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < J from pow_pos (pow_pos hp _) _)
  rw [←mul_assoc]
  calc
    _ ≤ s.card*(Fintype.card X+J)*p := Nat.mul_le_mul_right _ (group_rows g s)
    _ = s.card*p*(Fintype.card X+J) := by ring
    _ ≤ (T*J)*(2*n^2) := Nat.mul_le_mul a (by unfold J;omega)
    _ = J*(2*T*n^2) := by ring
#print axioms exceptional_rows
end Morse7
end

end
/- End of QE7MorseLargeClasses -/

/- Start of Extract7Multiplier -/
section

/-! Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords


def respond (x:J→P→F) (a:J→F) : P→F:=∑j,a j • x j

def notes (E:Allow F) (x:J→P→F):Submodule ℂ (J→win E) where
  carrier := {y | respond x (fun j=>(y j).val)∈Solid E P}
  zero_mem' := by
    have u:respond x (fun _=>0)=0:=by simp [respond]
    change respond x (fun _=>0) ∈ Solid E P
    exact u.symm ▸ (Solid E P).zero_mem
  add_mem' := by
    intro a b ha hb
    change respond x (fun j=>((a+b) j).val)∈Solid E P
    have w:respond x (fun j=>((a+b) j).val)=
        respond x (fun j=>(a j).val)+respond x (fun j=>(b j).val):=by
      simp only [respond,Pi.add_apply,Submodule.coe_add,add_smul,sum_add_distrib]
    rw [w]
    exact (Solid E P).add_mem ha hb
  smul_mem' := by
    intro r a ha
    change respond x (fun j=>((r • a) j).val)∈Solid E P
    have w:respond x (fun j=>((r • a) j).val)=
        r • respond x (fun j=>(a j).val):=by
      simp only [respond,Pi.smul_apply,Submodule.coe_smul_of_tower,smul_sum,smul_assoc]
    rw [w]
    exact (Solid E P).smul_mem _ ha

def restricted (E:Allow F) (x:J→P→F) (U:Submodule F (J→F)):=
  slim E U ⊓ notes E x

def Free (x:J→P→F) (B:ℕ) :=
  ∀ a:J→F,(∀j,height (a j)≤B)→ mass P (respond x a) ≤ B → a=0

#print axioms notes
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords

def Mobile (Z:Finset F) (b : T → win E →ₗ[ℂ] ℂ) (y : T × I → ℂ) :=
  ∀ z : T × I → ℂ, ∃ (d : Motion F) (δ : win E → win E),
    (∀ x, (δ x).val = d.d x.val) ∧
    (∀ t x, d.d (coeff F (b t x))=coeff F (b t (δ x))) ∧
    (∀ i,d.d (coeff F (y i))=coeff F (z i)) ∧ Frozen d Z ∧
    ∃u:ℂ→ℂ,∀a,coeff F (u a) = d.d (coeff F a)

theorem mobile (Z:Finset F) (b : T → win E →ₗ[ℂ] ℂ) : ∃ y : T × I → ℂ, Mobile Z b y := by
  let e := finBasis ℂ (win E)
  let s := univ.image (fun i => (e i).val)
  let g := univ.image (fun it : Fin (dim E) × T => coeff F (b it.2 (e it.1)))
  obtain ⟨y,f⟩ := vary_all ((s∪g)∪Z) (T × I)
  refine ⟨y,fun z => ?_⟩
  obtain ⟨d,h₀,k,w⟩ := f z
  choose u hu using fun a:ℂ => (show ∃ c,coeff F c = d.d (coeff F a) from k ⟨a,rfl⟩)
  let δ (x:win E) := ∑ i, u (e.repr x i) • e i
  have h : Frozen d (s∪g):=h₀.mono subset_union_left
  refine ⟨d,δ,?_,?_,w,h₀.mono subset_union_right,u,hu⟩
  · intro x
    have q := congrArg (win E).subtype (e.sum_repr x)
    change _ = d.d ((win E).subtype x)
    rw [←q,map_sum,motion_sum]
    change (win E).subtype (∑ i, u (e.repr x i) • e i) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_smul, Algebra.smul_def, d.mul,show d.d ((win E).subtype (e i))=0 from
      h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))), mul_zero,add_zero]
    exact congrArg (· * _) (hu _)
  · intro t x
    have hx := congrArg (b t) (e.sum_repr x)
    unfold δ
    rw [←hx,map_sum,map_sum,map_sum,map_sum,motion_sum]
    apply sum_congr rfl
    intro i _
    have ez : d.d (coeff F (b t (e i))) = 0 :=
      h _ (mem_union_right _ (mem_image_of_mem (fun it : Fin (dim E) × T =>
        coeff F (b it.2 (e it.1))) (mem_univ (i,t))))
    simp only [map_smul,smul_eq_mul,map_mul,d.mul,ez,mul_zero,add_zero,hu]


def preserve (C:Submodule ℂ (J→win E)) : Finset F:=
  let _ : Module.Free ℂ C:=Module.Free.of_divisionRing ℂ C
  let e:=finBasis ℂ C
  univ.image (fun i:Fin (finrank ℂ C) × J=>((e i.1).val i.2).val)

theorem preserved {C:Submodule ℂ (J→win E)} {d:Motion F} {δ:win E→win E}
    (h:Frozen d (preserve C)) (e:∀x,(δ x).val=d.d x.val)
    (k:∃u:ℂ→ℂ,∀a,coeff F (u a)=d.d (coeff F a))
    {y:J→win E} (hy:y∈C): (fun j=>δ (y j))∈C:=by
  obtain ⟨u,hu⟩:=k
  let _ : Module.Free ℂ C:=Module.Free.of_divisionRing ℂ C
  let b:=finBasis ℂ C
  let t:C:=⟨y,hy⟩
  let w:C:=∑i,u (b.repr t i) • b i
  suffices (fun j=>δ (y j))=w.val by rw [this];exact w.property
  funext j
  let L:C→ₗ[ℂ]F:=(win E).subtype.comp ((LinearMap.proj j).comp C.subtype)
  apply Subtype.ext
  change (δ (y j)).val=L w
  rw [e]
  change d.d (L t)=_
  rw [←congrArg L (b.sum_repr t),map_sum,motion_sum]
  unfold w
  rw [map_sum]
  refine sum_congr rfl fun i _=>?_
  have a:d.d (L (b i))=0:=
    h _ (mem_image_of_mem (fun k:Fin (finrank ℂ C) × J=>((b k.1).val k.2).val) (mem_univ (i,j)))
  simp only [map_smul,Algebra.smul_def,d.mul,a,mul_zero,add_zero]
  exact congrArg (· * _) (hu _).symm

#print axioms preserved
#print axioms mobile
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords

variable {s:Finset J} {g:Finset T} {D:Allow F}

def tight (v:J→P→F) (D : Allow F) (U : Submodule F (J → F)) (h : s ↪ I) (c : I → s → F):=
  tangent D U h c ⊓ ⨅ i:I,(notes D v).comap (LinearMap.proj i)

theorem tangent_cost (v:J→P→F) (D : Allow F) (U : Submodule F (J → F)) (h : s ↪ I) (c : I → s → F) :
    finrank ℂ (tight v D U h c) ≤ s.card * (Fintype.card J * dim D) +
      Fintype.card I * finrank ℂ (restricted D v U) := by
  let V := tight v D U h c
  let A : V →ₗ[ℂ] (s → J → win D) :=
    LinearMap.pi fun j => (LinearMap.proj (h j)).comp V.subtype
  have k (x:A.ker) (i:I) : x.val.val i ∈ restricted D v U := by
    have e (j:s) : x.val.val (h j) = 0 := congrFun x.property j
    have z (j:s) : unpack x.val.val (h j)=0 := by
      funext j'
      exact congrArg Subtype.val (congrFun (e j) j')
    have m : unpack x.val.val i - ∑ j:s, c i j • unpack x.val.val (h j) ∈ U :=
      x.val.property.1 i
    simp only [z,smul_zero,sum_const_zero,sub_zero] at m
    exact ⟨slim_iff.mpr m,(Submodule.mem_iInf _).mp x.val.property.2 i⟩
  let B : A.ker →ₗ[ℂ] (I → restricted D v U) := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp (V.subtype.comp A.ker.subtype)).codRestrict _ (fun x => k x i)
  have g : Function.Injective B := fun x y e =>
    Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  have m := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥V) (V₂:=(s → J → win D)) A
  change finrank ℂ V ≤ _
  rw [←m]
  refine (Nat.add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective g)).trans_eq ?_
  rw [pi_dim I ↥(restricted D v U)]
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,dim]


#print axioms tangent_cost
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords

variable {s:Finset J} {g:Finset T} {D:Allow F}

omit [Fintype T] in
theorem squeezed {Y : I → J → win D} {Z:Finset F} {v₀:J→P→F}
    (fr:preserve (notes D v₀) ⊆ Z) (good:∀i,Y i ∈ notes D v₀) {h : s ↪ I} {c : I → s → F}
    (rel : ∀ i, ∑ j:s, c i j • unpack Y (h j) = unpack Y i)
    {b : T → win D →ₗ[ℂ] ℂ} {y : T × I → ℂ} (free : Mobile Z b y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample b y).ker)
    (sol : ∀ z : g → s → ℂ, ∃ v : T × I → ℂ, ∀ t:g, ∀ j:s,
        ∑ i, v (t.val,i) * b t.val (Y i j.val) = z t j) :
    g.card * s.card ≤ finrank ℂ (tight v₀ D (carrier Y) h c) := by
  let V := tight v₀ D (carrier Y) h c
  let C (j:s) : V →ₗ[ℂ] (I → win D) :=
    LinearMap.pi fun i => (LinearMap.proj j.val).comp ((LinearMap.proj i).comp V.subtype)
  let L : V →ₗ[ℂ] (g → s → ℂ) := LinearMap.pi fun t =>
    LinearMap.pi fun j => (LinearMap.proj t.val).comp ((sample b y).comp (C j))
  have onto : Function.Surjective L := by
    intro z
    obtain ⟨v,hv⟩ := sol (-z)
    obtain ⟨d,δ,e,hd,hy,hf,u⟩ := free v
    refine ⟨⟨_,derivative_mem h c rel e,(Submodule.mem_iInf _).mpr fun i=>preserved (hf.mono fr) e u (good i)⟩,?_⟩
    funext t j
    change sample b y (fun i => δ (Y i j.val)) t.val = z t j
    rw [sample_at]
    have r := slope hd hy (fun i => Y i j.val) t.val (by
      rw [←sample_at]
      exact congrFun (base j.val) t.val)
    rw [hv t j,Pi.neg_apply,Pi.neg_apply] at r
    exact (neg_add_eq_zero.mp r).symm
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  rw [pi_dim ↥g,finrank_pi,Fintype.card_coe,Fintype.card_coe] at le
  exact le

theorem pinned_rank {Y : I → J → win D} {Z:Finset F} {v₀:J→P→F}
    (fr:preserve (notes D v₀) ⊆ Z) (good:∀i,Y i ∈ notes D v₀) (p : T ↪ Spot F) (hp : ∀ t,D (p t)=0)
    {y : T × I → ℂ} (free : Mobile Z (fun t => atWin (hp t)) y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample (fun t => atWin (hp t)) y).ker) :
    let r := finrank F (carrier Y)
    Fintype.card T * r ≤ r * (r * Finsupp.degree D) +
      (r * (Fintype.card J * dim D) + Fintype.card I * finrank ℂ (restricted D v₀ (carrier Y))) := by
  obtain ⟨s,h,size,gen,det⟩ := square Y
  obtain ⟨g,cnt,sol⟩ := independent_points det p hp
  have incl (i:I) : unpack Y i ∈ Submodule.span F (Set.range (unpack Y ∘ h)) := by
    rw [gen]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c rel using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (incl i)
  have k := (squeezed (h:=h) (c:=c) (Y:=Y) (g:=g) fr good rel free base sol).trans
    (tangent_cost v₀ D (carrier Y) h c)
  dsimp only
  rw [←size]
  have a := Nat.mul_le_mul_right s.card cnt
  rw [Nat.add_mul,Nat.mul_comm (s.card * Finsupp.degree D),Nat.add_comm] at a
  exact a.trans (Nat.add_le_add_left k _)

#print axioms pinned_rank
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords

theorem rank_short_mul {K:ℕ} (D : Allow F) (l:LocalWindow D B (L*K) M) (v:J→P→F) (U : Submodule F (J → F))
    (ne : 0 < finrank F U) (le : Fintype.card J ≤ L)
    (avoid : Free v (48*(L*K)*B)) :
    finrank ℂ (restricted D v U) + finrank F U * (K*M) < finrank F U * dim D := by
  let f : J → U →ₗ[F] F := fun i => (LinearMap.proj i).comp U.subtype
  obtain ⟨s,p⟩ := pivots f (by
    intro x h
    exact Subtype.ext (funext fun i => h i (mem_univ _)))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.card by rw [p.size];exact ne)
  obtain ⟨x,hx,h⟩ := p.unit i hi
  have nz : x.val ≠ 0 := by
    intro e
    exact one_ne_zero (hx.symm.trans (congrFun e i))
  let T : restricted D v U →ₗ[ℂ] (s.erase i → win D) :=
    LinearMap.pi (fun k => (LinearMap.proj k.val).comp (restricted D v U).subtype)
  have r := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥(restricted D v U)) (V₂:=(s.erase i → win D)) T
  have a : finrank ℂ T.range ≤ (s.card-1)*dim D := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,card_erase_of_mem hi,smul_eq_mul]
    rfl
  have same (w : T.ker) : (fun k => (w.val.val k:F)) = (w.val.val i:F) • x.val := by
    let y : U := ⟨(fun k => (w.val.val k:F)),slim_iff.mp w.val.property.1⟩
    have t : y-(w.val.val i:F) • x=0 := by
      apply p.detect
      intro k hk
      rw [map_sub,map_smul,smul_eq_mul]
      by_cases e : k=i
      · subst k
        rw [hx,mul_one]
        exact sub_self _
      rw [h k hk e,mul_zero,sub_zero]
      exact congrArg Subtype.val (congrFun w.property ⟨k,mem_erase.mpr ⟨e,hk⟩⟩)
    exact congrArg Subtype.val (sub_eq_zero.mp t)
  let G : T.ker →ₗ[ℂ] F :=
    (win D).subtype.comp ((LinearMap.proj i).comp ((restricted D v U).subtype.comp T.ker.subtype))

  have gi:Function.Injective G:= by
    intro w z e
    have t:(w.val.val i:F)=(z.val.val i:F):=e
    have u:=same w
    rw [t,←same z] at u
    exact Subtype.ext (Subtype.ext (funext fun k=>Subtype.ext (congrFun u k)))
  have c:=LinearMap.finrank_range_of_inj gi
  have b:=Nat.mul_le_mul_right (K*M) ((card_le_univ s).trans le)
  rw [←p.size]
  have d:(s.card-1)*dim D+dim D=s.card*dim D:=by
    rw [←Nat.succ_mul,show (s.card-1).succ=s.card by have:=card_pos.mpr ⟨i,hi⟩;omega]
  by_contra! high
  have u : dim D ≤ finrank ℂ G.range+L*(K*M):=by omega
  apply nz
  apply avoid
  · intro j
    have gm : G.range ≤ pass D (x.val j) := by
      rintro _ ⟨w,rfl⟩
      refine pass_iff.mpr ⟨(w.val.val i).property,?_⟩
      change x.val j*(w.val.val i:F) ∈ win D
      rw [mul_comm]
      have e:(w.val.val j:F)=(w.val.val i:F)*x.val j:=congrFun (same w) j
      rw [←e]
      exact (w.val.val j).property
    apply l.lower
    have t:=Submodule.finrank_mono gm
    rw [mul_assoc]
    unfold A1.loss
    omega
  have gm : G.range ≤ narrow D (gates D P (respond v x.val)) univ:=by
    rintro _ ⟨w,rfl⟩
    apply (cancel (w.val.val i).property).mpr
    have t : respond v (fun k=>(w.val.val k:F)) ∈ Solid D P:=w.val.property.2
    rw [same w] at t
    simpa only [respond,Pi.smul_apply,smul_assoc,smul_sum] using t
  apply l.constrained
  have t:=Submodule.finrank_mono gm
  rw [mul_assoc]
  unfold due charge
  omega


variable {D:Allow F}

theorem forced {K:ℕ} (w:LocalWindow D B (L*K) M) {Y : I → J → win D} {Z:Finset F} {v:J→P→F}
    (fr:preserve (notes D v) ⊆ Z) (good:∀i,Y i ∈ notes D v) (bad:Free v (48*(L*K)*B)) (p : T ↪ Spot F) (hp : ∀ t,D (p t)=0)
    {y : T × I → ℂ} (free : Mobile Z (fun t => atWin (hp t)) y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample (fun t => atWin (hp t)) y).ker)
     (le : Fintype.card J ≤ L)
    (many : L^2*(Finsupp.degree D + dim D)<Fintype.card I)
    (count : Fintype.card T = Fintype.card I * (dim D-K*M)) :
    Y = 0 := by
  by_contra neq
  have t : (0 : ℕ) < finrank F (carrier Y) := by
    apply Nat.pos_of_ne_zero
    intro q
    apply neq
    funext i j
    have m : unpack Y i ∈ carrier Y := Submodule.subset_span (Set.mem_range_self i)
    rw [Submodule.finrank_eq_zero.mp q,Submodule.mem_bot] at m
    exact Subtype.ext (congrFun m j)
  have a := rank_short_mul D w v (carrier Y) t le bad
  have b := pinned_rank (Y:=Y) fr good p hp free base
  change Fintype.card T * finrank F (carrier Y) ≤ _ at b
  rw [count] at b
  have h := Submodule.finrank_le (carrier Y)
  rw [finrank_pi] at h
  exact budget_contradiction b a h le many


variable {K:ℕ} {A:Finset F} {V:Submodule ℂ (I→F)}

theorem all_zero {p:T ↪ Spot F} {hp : ∀t,D (p t)=0}
    {y:T × I→ℂ} {Z:Finset F} (free:Mobile Z (fun t=>atWin (hp t)) y)
    (many:L^2*(Finsupp.degree D + dim D)<Fintype.card I)
    (count:Fintype.card T=Fintype.card I*(dim D-K*M))
    (w:LocalWindow D B (L*K) M)
    {v:J→P→F} (fr:preserve (notes D v) ⊆ Z) (j:Fintype.card J≤L)
    (no:Free v (48*(L*K)*B))
    (X:J→(sample (fun t=>atWin (hp t)) y).ker.map (includeWin D I))
    (h:∀i:I,respond v (fun j=>(X j).val i) ∈ Solid D P): X=0:=by
  let R:=sample (fun t=>atWin (hp t)) y
  choose u hu eu using fun j:J =>
    (show ∃u∈R.ker,includeWin D I u=(X j).val from (X j).property)
  let Y:I→J→win D:=fun i j=>u j i
  have ok (i:I):Y i∈notes D v:=by
    have a:(fun j=>((Y i j).val))=fun j=>(X j).val i:=funext fun j=>congrFun (eu j) i
    change respond v (fun j=>(Y i j).val)∈Solid D P
    rw [a]
    exact h i
  have n:=forced w fr ok no p hp free hu j many count
  funext k
  apply Subtype.ext
  funext i
  change (X k).val i=0
  rw [←eu k]
  exact congrArg Subtype.val (congrFun (congrFun n i) k)

#print axioms all_zero
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords


def quiet (I:Type) (E:Allow F) (x:P→F) :
    (I→narrow E (gates E P x) univ)→ₗ[ℂ](I→win E):=
  LinearMap.pi fun i=>(Submodule.inclusion (narrow_le E _ _)).comp (LinearMap.proj i)

theorem quiet_money (I:Type) [Fintype I] (E:Allow F) (x:P→F):
    finrank ℂ (quiet I E x).range+Fintype.card I * due E P x=Fintype.card I * dim E:=by
  have i:Function.Injective (quiet I E x):=fun _ _ h=>
    funext fun t=>Subtype.ext (congrArg (fun z:win E=>z.val) (congrFun h t))
  rw [LinearMap.finrank_range_of_inj i,pi_dim I,←mul_add,add_comm]
  exact congrArg (Fintype.card I*·) (charge_eq E (gates E P x) univ)

theorem hold_step (R:Submodule ℂ (I→win E)) {s:Finset F}
    (x:P→F) (w:LocalWindow E B L M) (c:Covered P x B)
    (l:∀a∈s,height a≤B):
    ∃W:Submodule ℂ (I→win E),W≤R ∧
      finrank ℂ R ≤ finrank ℂ W + Fintype.card I * ((s.card+256)*M) ∧
      (∀a∈s,∀y∈W,∀i:I,a*(y i).val∈win E) ∧
      ∀y∈W,∀i:I,(y i).val • x∈Solid E P:=by
  obtain ⟨U,u,m,g⟩:=common_step R s
  let T:=(quiet I E x).range
  refine ⟨U⊓T,inf_le_left.trans u,?_,fun a ha y hy=>g a ha y hy.1,?_⟩
  · have b:=Submodule.finrank_le (U⊔T)
    rw [pi_dim I] at b
    have e:=Submodule.finrank_sup_add_finrank_inf_eq U T
    have k:finrank ℂ T+Fintype.card I * due E P x=Fintype.card I * dim E:=
      quiet_money I E x
    have y:(∑a∈s,A1.loss E a) ≤ s.card*M:=by
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun a ha=>by have :=w.upper a (l a ha);omega
    have t:=Nat.mul_le_mul_left (Fintype.card I) y
    have d:=Nat.mul_le_mul_left (Fintype.card I) (covered_cost w.toWindow c)
    change finrank ℂ ↥(U⊔T) ≤ Fintype.card I * dim E at b
    rw [add_mul,mul_add]
    omega
  intro y hy i
  obtain ⟨t,rfl⟩:=hy.2
  exact (cancel ((quiet I E x t) i).property).mp (t i).property

#print axioms hold_step
end Places7
end Panel5.Block7

/- Local multiplier packet. Adapted from A1Generic104, A1Extract104 and A1Packet104. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
open UnitCircleNetwork Chords

structure Sample (D:Allow F) (v:J→P→F) (V:Submodule ℂ (I→F)) (A:Finset F) (r N B:ℕ):Prop where
  finite : FiniteDimensional ℂ V
  pos : 0 < finrank ℂ V
  direct : ∀X:J→V,(∀i:I,respond v (fun j=>(X j).val i) ∈ Solid D P)→X=0
  hold : ∀s⊆A,s.card≤N → (∀a∈s,height a≤B) → ∀x:P→F,Covered P x B →
    ∃W:Submodule ℂ (I→F),W≤V ∧ finrank ℂ V ≤ finrank ℂ W + finrank ℂ V / r ∧
      (∀a∈s,∀y∈W,a • y∈V) ∧ ∀y∈W,∀i:I,y i • x∈Solid D P

variable {D:Allow F} {A:Finset F} {K N r:ℕ} {v:J→P→F}
theorem sample_from (fr:Free v (48*(L*K)*B)) (j:Fintype.card J≤L)
    (hr:0<r) (key:r*(N+256)≤K) {p : T ↪ Spot F} {hp : ∀ t,D (p t)=0}
    (clear : ∀ t, Clear A (p t))
    {y : T × I → ℂ} (free : Mobile (preserve (notes D v)) (fun t => atWin (hp t)) y)
    (hn : 0 < Fintype.card I) (hk : 0<K)
    (many : L^2*(Finsupp.degree D + dim D)<Fintype.card I)
    (count : Fintype.card T = Fintype.card I * (dim D-K*M))
    (rg : K*M ≤ dim D) (w : LocalWindow D B (L*K) M) :
    Sample D v ((sample (fun t => atWin (hp t)) y).ker.map (includeWin D I)) A r N B := by
  let R := sample (fun t => atWin (hp t)) y
  have lower : Fintype.card I * (K*M) ≤ finrank ℂ R.ker := by
    have q := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=I→win D) (V₂:=T→ℂ) R
    rw [pi_dim I] at q
    have r := Submodule.finrank_le R.range
    rw [finrank_pi,count] at r
    have c := congrArg (fun x => Fintype.card I*x) (Nat.sub_add_cancel rg)
    rw [mul_add] at c
    unfold dim at *
    omega

  refine ⟨inferInstance,?_,all_zero free many count w le_rfl j fr,?_⟩
  · rw [include_dim]
    exact lt_of_lt_of_le (Nat.mul_pos hn (Nat.mul_pos hk w.pos)) lower
  intro s hs k b x cov
  obtain ⟨W,a,l,c,d⟩:=hold_step R.ker x w cov b
  refine ⟨W.map (includeWin D I),Submodule.map_mono a,?_,?_,?_⟩
  · rw [include_dim,include_dim]
    have u:r*(s.card+256)≤K:=(Nat.mul_le_mul_left _ (Nat.add_le_add_right k _)).trans key
    have z:=Nat.mul_le_mul_left (Fintype.card I) (Nat.mul_le_mul_right M u)
    have e:Fintype.card I*((s.card+256)*M) ≤ finrank ℂ R.ker / r:=by
      apply (Nat.le_div_iff_mul_le hr).mpr
      linarith only [z,lower]
    exact l.trans (Nat.add_le_add_left e _)
  · rintro q hq _ ⟨u,hu,rfl⟩
    exact transport (p:=p) (hp:=hp) (y:=y) (fun t=>clear t q (hs hq)) (a hu) (c q hq u hu)
  rintro _ ⟨u,hu,rfl⟩ i
  exact d _ hu i

theorem sample_exists (A:Finset F) {r N:ℕ} (hr:0<r) (hl:0<L)
    (fr:Free v (48*(L*(r*(N+256)))*B)) (j:Fintype.card J≤L)
    (z:F) (hz:0<height z) (bz:height z≤B):
    ∃ (u:ℕ) (D:Allow F) (V:Submodule ℂ (Fin u→F)), Sample D v V A r N B:=by
  let K:=r*(N+256)
  have hk:0<K:=by unfold K;positivity
  obtain ⟨D,M,w⟩:=local_window B (L*K) z hz bz
  let u:=L^2*(Finsupp.degree D+dim D)+1
  let n:=u*(dim D-K*M)
  obtain ⟨p,hp,c⟩:=fresh D A n
  obtain ⟨y,f⟩:=mobile (I:=Fin u) (preserve (notes D v)) (fun t=>atWin (hp t))
  have a:K*M ≤ dim D:=by
    refine le_trans ?_ w.wide
    rw [←mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  exact ⟨u,D,_,sample_from (K:=K) fr j hr le_rfl c f
    (by rw [Fintype.card_fin];exact Nat.succ_pos _)
    hk (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
    (by rw [Fintype.card_fin,Fintype.card_fin]) a w⟩

#print axioms sample_exists
end Places7
end Panel5.Block7

end
end
end
end
end
end
end
end
/- End of Extract7Multiplier -/

/- Start of QE7JetRank -/
section

/-! Failure of full speed is the projection of a system of six scalar equations. The rank test includes every rigid field, including the zero one. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
structure Clear (B : QE7.Law A) (p : A → Jet ℂ) : Prop where
  x : Plain B (fun j => (p j).x)
  v : Plain B (fun j => (p j).v)
  w : Plain B (fun j => (p j).w)
variable {p q u : A → Jet ℂ}

lemma Clear.up (a : Clear B p) : Clear B.more.more (fun j => p (root j)) :=
  ⟨a.x.up,a.v.up,a.w.up⟩

lemma affine (a : Clear B p) {x y : A → Pt ℂ} (m : Plain B x) (n : Plain B y) :
    Form B (times 3 3) (fun j => adjust (y j).1 (p j).w (p j).v =
      (Rigid.mk (x j).1 (x j).2 (y j).2).vel (p j).x) := by
  have f := equation (B.sub (B.raise a.w.1 (by decide : 1 ≤ 2)) (B.mul n.1 a.v.1))
    (B.add (B.raise m.1 (by decide)) (B.mul n.2 a.x.1))
  have g := equation (B.sub (B.raise a.w.2 (by decide : 1 ≤ 2)) (B.mul n.1 a.v.2))
    (B.sub (B.raise m.2 (by decide)) (B.mul n.2 a.x.2))
  exact (f.inter g).congr fun _ => ⟨fun h => Prod.ext h.1 h.2,
    fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

def rankCost (r : ℕ) := negCost r (pointCost (pointCost
  (times (times 3 3) (times (times 3 3) (times 3 3)))))

lemma speed_rank (t : Tame B r) (a : Clear B p) (b : Clear B q) (c : Clear B u) :
    Form B (rankCost r) (fun j => fullSpeed (p j) (q j) (u j)) := by
  let f := fun (j : A) (x y : Pt ℂ) (z : Jet ℂ) =>
    adjust y.1 z.w z.v = (Rigid.mk x.1 x.2 y.2).vel z.x
  let R := fun j x y => f j x y (p j) ∧ f j x y (q j) ∧ f j x y (u j)
  have m := (Plain.fresh B).up
  have n := Plain.fresh B.more.more
  have res := point_ex (fun j x => ∃ y, R j x y) (B:=B)
    (point_ex (fun j y => R (root j) (port j) y) (B:=B.more.more)
      ((affine a.up.up m n).inter ((affine b.up.up m n).inter (affine c.up.up m n))))
  apply (res.neg t).congr
  intro j
  constructor
  · intro no v V h k l
    exact no ⟨(V.a,V.b),(v,V.l),h,k,l⟩
  rintro w ⟨x,y,h,k,l⟩
  exact w y.1 ⟨x.1,x.2,y.2⟩ h k l
#print axioms speed_rank
end Charges
end QE7
end

end
/- End of QE7JetRank -/

/- Start of Vel7Upper -/
section



/-! Upper assembly at the extraction contract. The remaining inputs are
effective closures on the two scalar laws, the geometric image offers,
and the dense coded-board cost. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Cutting Packets T4.Atoms Occ.Velocity7

variable {F I : Type} [Lean.Grind.Field F] {sl : RealSlice F} {d s C : Nat}

theorem scalar_tag_cap (cl : Closed F) (inf : Unbounded F) (f : I → Signals F d) :
    ∀ i, AtMost (tag (scalarLaw cl inf f) i) (d*d) := by
  apply tag_cap_of_fibers inf
  intro i p
  change AtMost (fun v : Pt F => (f i).1.fits p v.1 ∧ (f i).2.fits p v.2) (d*d)
  exact rows (Q:=fun _ t => (f i).2.fits p t) ((f i).1.count p)
    (fun _ _ => (f i).2.count p)

theorem laws_at {cl : Closed F} {inf : Unbounded F} (pos : 0 < s)
    (ledger : LedgerAt sl (fun i P Q R K =>
      Live (frontLaw cl inf d) (backLaw cl inf d) i P Q R K) s C) :
    AtVelocity7 sl d s C := by
  refine ⟨pos,?_⟩
  intro L R' X Y Z H J n P Q R K table p q r c h
  apply ledger (L,R') P Q R K table p q r c
  intro x y z e
  have f := J.tri x y z e
  rw [←p x,←q y,←r z,←c x y z e] at f
  obtain ⟨a,b,u,g,l,v⟩ := h x y z e
  exact ⟨a.spoke f.1,b.spoke f.2.1,u.spoke f.2.2.1,l.1,l.2,v.1,v.2,g.first,g.full⟩

theorem AtVelocity7.increase (a : AtVelocity7 sl d s C) {D : Nat} (le : C ≤ D) :
    AtVelocity7 sl d s D := by
  refine ⟨a.1,?_⟩
  intro L R' X Y Z H J n P Q R K table p q r c h
  exact velocity_cost_increase (a.2 L R' P Q R K table p q r c h) le

def assemblyPrice (d a₀ a b : Nat) : Nat :=
  let coeff := (d+2)^b
  let sparse := (d+2)^occupancyPriceExponent a₀ a+3
  let coded := coeff+3
  let glare := glarePrice coeff (d*d)
  (sparse+(coeff+(coded+(coded+coded))))+((glare+glare)+(2+(2+2)))

def assemblyExponent (a₀ a b : Nat) : Nat :=
  max (occupancyPriceExponent a₀ a) (max b 2)+6

theorem assemblyPrice_polynomial (d a₀ a b : Nat) :
    assemblyPrice d a₀ a b ≤ (d+2)^assemblyExponent a₀ a b := by
  let e := max (occupancyPriceExponent a₀ a) (max b 2)
  let x := d+2
  have x_ge : 2 ≤ x := by dsimp [x]; omega
  have x_pos : 0 < x := by omega
  have p₁ : x^occupancyPriceExponent a₀ a ≤ x^e := Nat.pow_le_pow_right x_pos (le_max_left _ _)
  have p₂ : x^b ≤ x^e := Nat.pow_le_pow_right x_pos ((le_max_left _ _).trans (le_max_right _ _))
  have p₃ : d*d ≤ x^e := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (by omega : d ≤ x) 2).trans
      (Nat.pow_le_pow_right x_pos ((le_max_right _ _).trans (le_max_right _ _)))
  have one : 1 ≤ x^e := Nat.one_le_pow _ _ x_pos
  calc
    _ ≤ 41*x^e := by
      change ((x^occupancyPriceExponent a₀ a+3)+(x^b+((x^b+3)+((x^b+3)+(x^b+3)))))+
        ((glarePrice (x^b) (d*d)+glarePrice (x^b) (d*d))+(2+(2+2))) ≤ _
      unfold glarePrice
      omega
    _ ≤ x^6*x^e := Nat.mul_le_mul_right _ ((by decide : 41 ≤ (2:Nat)^6).trans
      (Nat.pow_le_pow_left x_ge 6))
    _ = _ := by rw [← pow_add,Nat.add_comm 6 e]; rfl

theorem quantitative_velocity [IsCharP F 0] (cl : Closed F) (inf : Unbounded F)
    (ps : velocityExponent ≤ s)
    (d k a₀ a b : Nat) (ks : k ≤ (d+2)^a₀)
    (cover : ∀ i P, ¬useful (frontLaw cl inf d) (backLaw cl inf d) i P →
      Within (fun q => ∃ r, graph (frontLaw cl inf d) (backLaw cl inf d) i P q r) k)
    (images : GraphOffers sl (frontLaw cl inf d) (backLaw cl inf d) d a)
    (output : ∀ j, SupportPrice sl j ((j+2)^a) 342)
    (rare : RareCaps (frontLaw cl inf d) (backLaw cl inf d) ((d+2)^b))
    (coded_bill : ∀ m, BusyCodedAt sl
      (coded (useful (frontLaw cl inf d) (backLaw cl inf d))
        (graph (frontLaw cl inf d) (backLaw cl inf d)) m) s ((d+2)^b))
    (dark_front : ∀ i, Within (dark (frontLaw cl inf d).one i) ((d+2)^b))
    (dark_back : ∀ i, Within (dark (backLaw cl inf d).one i) ((d+2)^b)) :
    AtVelocity7 sl d s ((d+2)^assemblyExponent a₀ a b) := by
  have enough : 2 ≤ s := (by norm_num [velocityExponent] : 2 ≤ velocityExponent).trans ps
  have pos : 0 < s := by omega
  have regular := graph_at pos (graph_sparse_at d k a₀ a ks cover images output ps)
    rare (fun m => graph_mode_at m ps (coded_bill m))
  have lf : ∀ i, AtMost (tag (frontLaw cl inf d).one i) (d*d) :=
    scalar_tag_cap cl inf (fun i : Sheets F d => i.1.1)
  have rt : ∀ i, AtMost (tag (backLaw cl inf d).one i) (d*d) :=
    scalar_tag_cap cl inf (fun i : Sheets F d => i.2.1)
  have ledger := live_at enough regular (glare_at (sl:=sl) inf pos dark_front lf)
    (glare_at (sl:=sl) inf pos dark_back rt)
  have final : AtVelocity7 sl d s (assemblyPrice d a₀ a b) := laws_at pos ledger
  exact AtVelocity7.increase final (assemblyPrice_polynomial d a₀ a b)

#print axioms scalar_tag_cap
#print axioms assemblyPrice_polynomial
#print axioms quantitative_velocity
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Upper -/

/- Start of QE7MorseCut -/
section



/-! Unconditional finite partition theorem. Its hypotheses describe the input zero tests and dimension. It is valid with coincident parameters. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7

theorem cut (k d h : ℕ) (A B : Type) [Fintype A] [Fintype B]
    (x : A → Room (Fin k)) (P : A → B → Prop)
    (D : Display x P d) (hk : 1 ≤ k) :
    ∃ c : A → Set (Room (Fin k)), Split P k (2^h) (tariff k d) c :=
  split (Chord7.Flexible.partition Fan7.linear_bisect hk h) D
#print tariff
#print Display
#print Split
#print cut
#print axioms cut
end Morse7
end

end
/- End of QE7MorseCut -/

/- Start of Local7Price -/
section


/-! Charge the omitted edges using one auxiliary price and three vertex prices. The four witnesses can be sampled in the exact proportions 16, 80, 80 and 80. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

def edgePrice (s : ι → Finset α) (u : P → α → ℕ) (v : P → ι → ℕ) (p : P) (e : ι) :=
  max (v p e) (localMax (s e) u p)

lemma price_inside (p : P) (e : ι) :
    edgePrice s u v p e ≤ h ↔ Inside s (u p) (v p) h e := by
  simp only [edgePrice,localMax,max_le_iff,Finset.sup_le_iff,Inside,FullAt,and_comm]

lemma edge_price_hit (d : Data V H s D) (tri : ∀ e ∈ H, 3 ≤ (s e).card)
    (r : Prices P V H s c W u v D B K) (p : P) (e : ι) (he : e ∈ H) :
    Hit p.val (edgePrice s u v p e) := by
  obtain ⟨i,m,n⟩ := exists_mem_eq_sup (s e) (card_pos.mp (by have := tri e he; omega)) (u p)
  unfold edgePrice localMax
  rw [n]
  rcases le_total (u p i) (v p e) with b|b
  · rw [max_eq_left b]
    exact r.edge_hit p e he
  rw [max_eq_right b]
  exact r.hit p _ (d.inc e he m)

lemma edge_paid {x : P → F} (d : Data V H s D) (tri : ∀ e ∈ H, 3 ≤ (s e).card)
    (r : Prices P V H s c W u v D B K) (e : ι) (he : e ∈ H) (pos : 0 < C)
    (f : ∀ p, poleAt p.val (x p) ≤ C * edgePrice s u v p e) : Covered P x (C * B) := by
  have l := tri e he
  have m := d.triple e he
  have a := dominated_sup (s:=s e) (f:=fun i p => u p i) (card_pos.mp (by omega))
    (fun i mi => r.low _ (d.inc e he mi))
  exact charge_paid pos (frequency_join (by decide) (by omega) (r.edge_low _ he) a) (by omega) f

lemma row_bound {p : P} {x : α → Fin 2 → F} (r : Prices P V H s c W u v D B K)
    (e : ι) (he : e ∈ H)
    (f : ∀ i ∈ s e, ∀ j, poleAt p.val (x i j) ≤ T * edgePrice s u v p e) :
    poleAt p.val (baseRow s c x e) ≤ (T+K) * edgePrice s u v p e := by
  rw [add_mul]
  apply total_le
  intro i m
  exact add_le (mul_le (f i m 0) (r.cost p e he i m 0))
    (mul_le (f i m 1) (r.cost p e he i m 1))

#print axioms edge_paid
#print axioms row_bound
end Panel5.Block7.Places7
end

end
/- End of Local7Price -/

/- Start of Local7Simultaneous -/
section

/-! Combine every scalar required on an edge into one global height witness on the requested finite place set. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
theorem collapse (P : Finset (Spot F)) (f : ι → F) (s : Finset ι) :
    ∃ z : F, height z ≤ ∑ i ∈ s, height (f i) ∧
      ∀ p ∈ P, ∀ i ∈ s, poleAt p (f i) ≤ poleAt p z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using (sizeH_zero (ffDiv F)).le,by simp⟩
  | @insert i s m ih =>
    obtain ⟨y,b,v⟩ := ih
    obtain ⟨z,d,u⟩ := paired P (f i) y
    refine ⟨z,?_,?_⟩
    · rw [sum_insert m]
      exact d.trans (Nat.add_le_add_left b _)
    intro p q j r
    rcases mem_insert.mp r with rfl|h
    · exact (le_max_left ..).trans (u p q)
    exact (v p q j h).trans ((le_max_right ..).trans (u p q))

theorem simultaneous (P : Finset (Spot F)) {Z : Type} [Fintype Z] (f : Z → F)
    (n : Fintype.card Z ≤ 15) (small : ∀ i, height (f i) ≤ 10 * B) :
    ∃ z : F, height z ≤ 150 * B ∧ ∀ p : P, ∀ i, poleAt p.val (f i) ≤ poleAt p.val z := by
  obtain ⟨z,d,u⟩ := collapse P f univ
  refine ⟨z,d.trans ((sum_le_sum (fun i _ => small i)).trans ?_),fun p i =>
    u p.val p.property i (mem_univ _)⟩
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ n).trans_eq (by ring)

lemma dominated_one {x : F} (h : height x ≤ B) (P : Finset (Spot F)) (c : 0 < C) :
    Dominated P (fun p => poleAt p.val x) B C := by
  exact ⟨Unit,inferInstance,fun _ => x,by simp,fun _ => h,fun p => by simpa using (show 1 ≤ C from c)⟩
#print axioms simultaneous
end Panel5.Block7.Places7
end

end
/- End of Local7Simultaneous -/

/- Start of Local7Prices -/
section



/-! A single global edge witness prices the coefficients and supplies
the edge cutoff in the same pair budget. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α E β : Type} [Fintype β] [DecidableEq α] {P : Finset (Spot F)} {B C D : Nat}
  {V : Finset α} {H : Finset E} {s : E → Finset α} {W : Finset (α × Fin 2)}
  {c : E → α → Fin 2 → F} {g : E → β → F} {G : (α × Fin 2) → β → F}

theorem prices_from_global_edge (matrix : FixedMatrix V H s c g W G D B)
    (site : α → Fin 2 → F) (edgeWitness : E → F)
    (site_height : ∀ i ∈ V, ∀ j, height (site i j) ≤ B)
    (edge_height : ∀ e ∈ H, height (edgeWitness e) ≤ C)
    (coeff_poles : ∀ (p : P) e, e ∈ H → ∀ i ∈ s e, ∀ j,
      poleAt p.val (c e i j) ≤ poleAt p.val (edgeWitness e)) :
    ∃ u : P → α → Nat,
      (∀ p i j, poleAt p.val (site i j) ≤ u p i) ∧
      Prices P V H s c W u (fun p e => poleAt p.val (edgeWitness e)) D (max (5*B) C) 1 ∧
      SolvesOnStars P V H s c u (fun p e => poleAt p.val (edgeWitness e)) := by
  obtain ⟨u,site_bound,hit,localData⟩ :=
    fixed_site_budgets matrix site edgeWitness site_height edge_height P
  refine ⟨u,site_bound,?_,fun i hi => (localData i hi).2⟩
  refine ⟨by decide,matrix.pins,fun p i _ => hit p i,fun i hi => (localData i hi).1,
    fun p e _ => ⟨edgeWitness e,rfl⟩,?_,?_⟩
  · intro e he
    refine ⟨Unit,inferInstance,fun _ => edgeWitness e,by simp,fun _ => (edge_height e he).trans
      (le_max_right ..),?_⟩
    intro p
    simp
  · intro p e he i hi j
    rw [one_mul]
    exact (coeff_poles p e he i hi j).trans (le_max_left ..)

#print axioms prices_from_global_edge
end Panel5.Block7.Places7
end

end
/- End of Local7Prices -/

/- Start of Chord7JetRational -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

open MvPolynomial
variable {E : Type} [Fintype E] [Fintype U] [CharZero K]

def column (f : (U → K) →ₗ[K] K) (j : Fin 2) : MvPolynomial (Fin 2 × U) K :=
  ∑ i, X (j,i) * C (f (Pi.single i 1))

theorem eval_column (f : (U → K) →ₗ[K] K) (a : Fin 2 × U → K) (j : Fin 2) :
    eval a (column f j) = f (fun i => a (j,i)) := by
  let b : U → K := fun i => a (j,i)
  have eq : ∑ i, b i • (Pi.single i 1 : U → K) = b := by
    funext i
    rw [Finset.sum_apply]
    simp only [← Pi.single_smul,smul_eq_mul,mul_one]
    exact Fintype.sum_pi_single i b
  change eval a (column f j) = f b
  rw [← eq,map_sum]
  simp [column,b]

def delta (f g : (U → K) →ₗ[K] K) : MvPolynomial (Fin 2 × U) K :=
  column f 0 * column g 1 - column f 1 * column g 0

theorem rationalPair (f g : E → (U → K) →ₗ[K] K)
    (w : ∀ e, ∃ a b, f e a * g e b ≠ f e b * g e a) :
    ∃ a b : U → ℚ, ∀ e,
      f e (rational K a) * g e (rational K b) ≠ f e (rational K b) * g e (rational K a) := by
  have nz : ∏ e, delta (f e) (g e) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro e _ zero
    obtain ⟨u,v,h⟩ := w e
    have z := congrArg (eval (fun t : Fin 2 × U => ![u,v] t.1 t.2)) zero
    exact sub_ne_zero.mpr h (by simpa [delta,eval_column] using z)
  by_contra! no
  apply nz
  apply funext_set (fun _ => Set.range (Rat.cast : ℚ → K))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective)
  intro y hy
  choose a ha using Set.mem_univ_pi.mp hy
  obtain ⟨e,b⟩ := no (fun i => a (0,i)) (fun i => a (1,i))
  rw [map_zero,map_prod]
  refine prod_eq_zero (mem_univ e) ?_
  have eu (j : Fin 2) : (fun i => y (j,i)) = rational K (fun i => a (j,i)) :=
    funext fun i => (ha (j,i)).symm
  simpa [delta,eval_column,eu] using sub_eq_zero.mpr b

#print axioms rationalPair
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRational -/

/- Start of Chord7RichNamed -/
section

/-! Only traces contained in an available parent enter the family.
Each exceptional class is counted by the chosen cover of a single parent. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

def named (z : Z → Pt ℂ) (e : ℕ) (P : X → Z → Prop) (q : Z → Prop) :=
  Support z e q ∧ ∃ x, ∀ i, q i → P x i

def parents (z : Z → Pt ℂ) (g : X → Pt ℂ → ℂ) (x : X) (i : Z) := g x (z i) = 0

variable {g : X → Pt ℂ → ℂ} {J : X → Y → Z → Prop} {D : Y → Prop}

theorem spread_named (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1))
    (deg : ∀ x, Plane e (g x)) (nz : ∀ x, ∃ w, g x w ≠ 0)
    (sub : ∀ x y i, J x y i → D y → g x (z i) = 0) :
    Spread J D (named z e (parents z g)) (enlarged e) := by
  intro x
  let p := parents z g x
  obtain ⟨s,cov⟩ := cover_parent cl big inj (deg x) (nz x)
  let live (q : Z → Prop) := ∀ i, q i → p i
  refine ⟨fun q => s q ∧ live q,
    (cov.1.weaken (fun _ h => h.1)).increase (Nat.le_add_right ..),
    fun q h => ⟨cov.2.1 q h.1, x,h.2⟩,?_⟩
  have r := cov.contact (q:=p) (fun u => ¬live u)
    (fun u h n => outside cl big inj (cov.2.1 _ h) (deg x) n)
  apply r.weaken
  rintro i ⟨⟨y,t,f⟩,no⟩
  have m := sub x y i t f
  exact ⟨m,m,fun q h yes ok => no q ⟨h,ok⟩ yes⟩

theorem other_parent (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1))
    {p q : Z → Prop} {s : (Z → Prop) → Prop} (cov : covered z e p s)
    (support : Support z e q) (out : ¬s q) :
    AtMost (fun i => q i ∧ p i) (enlarged e) := by
  have r := cov.contact (q:=q) (fun u => u ≠ q)
    (fun u h n => different cl big inj (cov.2.1 _ h) support n)
  exact r.weaken fun i m => ⟨m.2,m.1,fun u h _ eq => out (eq ▸ h)⟩

lemma on_univ [Fintype A] {p : A → Prop} [DecidablePred p] (size : AtMost p n) :
    (univ.filter p).card ≤ n := by
  obtain ⟨f,h⟩ := size
  rw [←Fintype.card_subtype p]
  exact (Fintype.card_le_of_injective f h).trans_eq (Fintype.card_fin _)

theorem exceptional [Fintype A] [Fintype Z] (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1))
    (deg : ∀ x, Plane e (g x)) (nz : ∀ x, ∃ w, g x w ≠ 0)
    (u : A → X) (q : A → Z → Prop) (dist : Function.Injective q)
    (sup : ∀ a, Support z e (q a)) :
    Exceptions q (fun a => parents z g (u a)) (allowance e) := by
  intro a
  obtain ⟨s,cov⟩ := cover_parent cl big inj (deg (u a)) (nz (u a))
  let E := univ.filter fun t => s (q t)
  refine ⟨E,?_,?_⟩
  · have b : AtMost (fun t => s (q t)) e := AtMost.pull q dist (fun _ h => h) cov.1
    exact (on_univ b).trans (le_trans (Nat.le_add_right e _) (Nat.le_add_right ..))
  intro b hb
  have out : ¬s (q b) := fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h : AtMost (fun i => q b i ∧ parents z g (u a) i) (enlarged e) :=
    other_parent cl big inj cov (sup b) out
  exact (on_univ h).trans (Nat.le_add_right (enlarged e) (loss e))

#print axioms spread_named
#print axioms exceptional
end Chord7.Rich

end
end
/- End of Chord7RichNamed -/

/- Start of QE7MorseCutRows -/
section

/-! Remove only those entire classes whose number of mixed columns exceeds the threshold. The resulting relation satisfies the public per-class cut hypothesis. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork
variable {X Y K : Type} [Fintype X] [Fintype Y] {k T n R t : ℕ}
  {P : X → Y → Prop} {c : X → K}

def lightPart (P : X → Y → Prop) (c : X → K) (t : ℕ) (x : X) (y : Y) :=
  P x y ∧ c x ∉ expensive P c t

lemma name_mem (c : X → K) (x : X) : c x ∈ names c :=
  mem_image.mpr ⟨x,mem_univ _,rfl⟩

lemma light_cut (P : X → Y → Prop) (c : X → K) (t : ℕ) :
    Cutting.Cut (lightPart P c t) (names c).card t := by
  let i (x : X) : ↥(names c) := ⟨c x,name_mem _ _⟩
  let f := (names c).equivFin
  refine ⟨fun x => f (i x),?_⟩
  intro r
  let u := f.symm r
  have same (x : X) (a : f (i x) = r) : c x = u.val :=
    congrArg Subtype.val (f.injective (a.trans (f.apply_symm_apply _).symm))
  by_cases z : u.val ∈ expensive P c t
  · apply T4.emptyBound
    rintro y ⟨x,x',hx,_,v,_⟩
    exact v.2 ((same x hx).symm ▸ z)
  have b : (varying P c u.val).card ≤ t :=
    le_of_not_gt (fun a => z (mem_filter.mpr ⟨u.property,a⟩))
  let q := fun y => u.val ∈ changes c (fun x => P x y)
  have qq : univ.filter q = varying P c u.val := by ext y;simp [varying,q]
  rw [←qq] at b
  apply ((by_filter q).increase b).weaken
  rintro y ⟨x,x',hx,hx',v,w⟩
  apply changing.mpr
  refine ⟨⟨x',same x' hx',?_⟩,x,same x hx,v.1⟩
  intro a
  exact w ⟨a,by rw [same x' hx'];exact z⟩

lemma cut_price {m b a w : ℕ} {Bad : X → X → Prop} (g : Split P k R T c)
    (h : Cutting.Tail P Bad m b) (sx : AtMost (fun _ : X => True) (n^2))
    (sy : AtMost (fun _ : Y => True) (n^2))
    (ma : m ≤ a) (k0 : t*m ≤ a^2) (wb : n^2*b ≤ w^2) :
    AtMost (Cutting.incidences (lightPart P c t)) ((2*a)*n^2 + T*R^k*(2*(n^2+w))) :=
  Cutting.count (h.subset fun _ _ z => z.1) ((light_cut ..).loosen g.cells le_rfl)
    sx sy ma k0 wb
#print axioms cut_price
end Morse7
end

end
/- End of QE7MorseCutRows -/

/- Start of Extract7Label -/
section

/-! Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false


variable {α ι Y U R : Type} [DecidableEq α] {V:Finset α} {H:Finset ι}
    {s:ι→Finset α} {D h:ℕ}
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]

theorem complex_stack (T:α→R→ₗ[ℂ]Y) (W:ι→Submodule ℂ U)
    (J:(e:ι)→α→(W e→ₗ[ℂ]R))
    (a:A1.Data V H s D) (tri:∀e∈H,3≤(s e).card)
    (big:8*D≤V.card)
    (z:∀e∈H,∀x,∑i∈s e,T i (J e i x)=0)
    (q:∀i∈V,∀A⊆A1.starAt H s i,3≤A.card→∃e∈A,∃f∈A,
      Function.Injective ((J e i).coprod (J f i)) ∧
      finrank ℂ R ≤ finrank ℂ (W e) + finrank ℂ (W f) + h)
    {S:Finset α} (sm:S⊆V) :
    finrank ℂ (Frames.total S (fun i=>(T i).range)) ≤
      64*D*finrank ℂ R + S.card*(8*D^2*h) := by
  let : Module ℝ U:=Module.compHom U (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ U:=IsScalarTower.of_compHom _ _ _
  let : FiniteDimensional ℝ U:=Module.Finite.trans ℂ U
  let : Module ℝ R:=Module.compHom R (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ R:=IsScalarTower.of_compHom _ _ _
  let : FiniteDimensional ℝ R:=Module.Finite.trans ℂ R
  let : Module ℝ Y:=Module.compHom Y (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ Y:=IsScalarTower.of_compHom _ _ _
  let X:=fun e=>(W e).restrictScalars ℝ
  let L: (e:ι)→α→X e→ₗ[ℝ]R:=fun e i=>(J e i).restrictScalars ℝ
  let B:=fun i=>(T i).restrictScalars ℝ
  have c : finrank ℝ R=2*finrank ℂ R:=by
    rw [←Complex.finrank_real_complex]
    exact (Module.finrank_mul_finrank ℝ ℂ R).symm
  have d (e):finrank ℝ (X e)=2*finrank ℂ (W e):=by
    rw [←Complex.finrank_real_complex]
    exact (Module.finrank_mul_finrank ℝ ℂ (W e)).symm
  let A:=Frames.total S (fun i=>(T i).range)
  have m:finrank ℝ (Frames.total S (fun i=>(B i).range))=2*finrank ℂ A:=by
    have w:A.restrictScalars ℝ = Frames.total S (fun i=>(B i).range):=by
      unfold A Frames.total
      rw [Submodule.restrictScalars_iSup]
      apply congrArg iSup
      funext i
      rw [Submodule.restrictScalars_iSup]
      rfl
    rw [←w,←Complex.finrank_real_complex]
    exact (Module.finrank_mul_finrank ℝ ℂ A).symm
  have t:finrank ℝ (Frames.total S (fun i=>(B i).range)) ≤
      64*D*finrank ℝ R + S.card*(8*D^2*(2*h)):=by
    apply Quota7.stack B X L a tri big z _ sm
    intro i hi A sub l
    obtain ⟨e,he,f,hf,u,v⟩:=q i hi A sub l
    refine ⟨e,he,f,hf,u,?_⟩
    rw [c,d,d]
    omega
  rw [m,c] at t
  change finrank ℂ A ≤ _
  linarith only [t]

#print axioms complex_stack
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


abbrev Output (I:Type) (E:Allow F) (P:Finset (Spot F)) := I→((P→F) ⧸ Solid E P)

def emit (E:Allow F) (U:Submodule ℂ (I→F)) (x:P→F):U→ₗ[ℂ]Output I E P where
  toFun a i:=(Solid E P).mkQ (a.val i • x)
  map_add' a b:=by
    funext i
    change ((Solid E P).mkQ ((a.val i+b.val i) • x))=_
    rw [add_smul,map_add]
    rfl
  map_smul' q a:=by
    funext i
    change ((Solid E P).mkQ ((q • a.val i) • x))=_
    rw [smul_assoc,map_smul]
    rfl

def responseMap (E:Allow F) (U:Submodule ℂ (I→F)) (v:J→P→F):(J→U)→ₗ[ℂ]Output I E P:=
  ∑j,(emit E U (v j)).comp (LinearMap.proj j)

theorem responseMap_at (E:Allow F) (v:J→P→F) (a:J→U) (i:I) :
    responseMap E U v a i=(Solid E P).mkQ (respond v (fun j=>(a j).val i)):=by
  rw [responseMap,LinearMap.sum_apply,Finset.sum_apply,respond,map_sum]
  rfl

theorem direct (k:Sample E v U A r N B) : Function.Injective (responseMap E U v):=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x h
  refine k.direct _ (fun i=>?_ )
  have y:=congrFun h i
  rw [responseMap_at,Pi.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at y
  exact y

def solo (E:Allow F) (U:Submodule ℂ (I→F)) (f:P→α→Fin 2→F) (i:α):=
  responseMap E U (fun j p=>f p i j)

def full (E:Allow F) (U:Submodule ℂ (I→F)) (z:P→β→F):=
  responseMap E U (fun j p=>z p j)

def play (E:Allow F) (U:Submodule ℂ (I→F)) (f:P→α→Fin 2→F) (z:P→β→F) (i:α):=
  (full E U z).range.mkQ.comp (solo E U f i)

#print axioms direct
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


abbrev Label (V:Finset α) (β:Type):= (↥V × Fin 2) ⊕ β

def coordinates (V:Finset α) (f:P→α→Fin 2→F) (z:P→β→F):Label V β → P → F:=
  Sum.elim (fun t p=>f p t.1.val t.2) (fun a p=>z p a)

def touch (V:Finset α) (i:Label V β):Finset α:=
  Sum.elim (fun t=>{t.1.val}) (fun _=>∅) i

theorem touched (b:J→Label V β) :
    ∃S⊆V,S.card≤Fintype.card J ∧ ∀j,touch V (b j)⊆S:=by
  let l:=fun j=>touch V (b j)
  refine ⟨univ.biUnion l,?_,?_,fun j _ e=>mem_biUnion.mpr ⟨j,mem_univ _,e⟩⟩
  · intro i hi
    obtain ⟨j,_,h⟩:=mem_biUnion.mp hi
    unfold l touch at h
    cases e:b j with
    | inl a => rw [e] at h;exact (mem_singleton.mp h).symm ▸ a.1.property
    | inr a => rw [e] at h;exact (notMem_empty _ h).elim
  have t (j:J):(l j).card≤1:=by
    unfold l touch
    cases b j <;> simp
  exact card_biUnion_le.trans ((sum_le_sum (fun j _=>t j)).trans (by simp))

theorem emitted {S:Finset α} (a:Label V β) (i:touch V a⊆S) (u:U):
    (full E U z).range.mkQ (emit E U (coordinates V f z a) u) ∈
      Frames.total S (fun j=>(play E U f z j).range):=by
  have eq {γ:Type} [Fintype γ] [DecidableEq γ] (q:γ→P→F) (j:γ) :
      responseMap E U q (Pi.single j u)=emit E U (q j) u:=by
    rw [responseMap,LinearMap.sum_apply,sum_eq_single j]
    · simp only [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_same]
    · intro k _ ne
      simp only [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_of_ne ne,map_zero]
    · intro n;exact (n (mem_univ _)).elim
  cases a with
  | inl t =>
    have r:t.1.val∈S:=i (mem_singleton_self _)
    apply Frames.into_total (fun j=>(play E U f z j).range) r
    refine ⟨Pi.single t.2 u,?_⟩
    unfold play solo
    rw [LinearMap.comp_apply,eq]
    rfl
  | inr a =>
    have e:emit E U (coordinates V f z (.inr a)) u ∈ (full E U z).range:=
      ⟨Pi.single a u,eq _ a⟩
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr e]
    exact Submodule.zero_mem _

#print axioms emitted
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


theorem expensive {S:Finset α} (b:J→Label V β)
    (m:Sample E (coordinates V f z ∘ b) U A r N B)
    (l:∀j,touch V (b j)⊆S) :
    Fintype.card J * finrank ℂ U ≤
      finrank ℂ (Frames.total S (fun j=>(play E U f z j).range))+Fintype.card β * finrank ℂ U:=by
  let : FiniteDimensional ℂ U:=m.finite
  let C:=Frames.total S (fun j=>(play E U f z j).range)
  let R:=responseMap E U (coordinates V f z ∘ b)
  let L:=full E U z
  let Q:=L.range.mkQ.comp R
  let : FiniteDimensional ℂ C:=by
    have e:C = ⨆i:S,(play E U f z i.val).range:=by
      unfold C Frames.total
      rw [iSup_subtype]
    rw [e]
    exact Submodule.finiteDimensional_iSup _
  have a:Q.range≤C:=by
    rintro _ ⟨u,rfl⟩
    unfold Q R L
    rw [LinearMap.comp_apply,responseMap,LinearMap.sum_apply,map_sum]
    exact C.sum_mem (fun j _=>emitted (b j) (l j) (u j))
  have c:finrank ℂ Q.ker≤Fintype.card β * finrank ℂ U:=by
    have i:Function.Injective R:=direct m
    have j:Q.ker.map R ≤ L.range:=by
      rintro _ ⟨u,h,rfl⟩
      change u∈Q.ker at h
      rw [LinearMap.mem_ker,show Q=L.range.mkQ.comp R from rfl,
        LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
      exact h
    have x:finrank ℂ L.range ≤ Fintype.card β * finrank ℂ U:=by
      rw [←pi_dim β U]
      exact LinearMap.finrank_range_le _
    exact (Submodule.equivMapOfInjective R i Q.ker).finrank_eq.le.trans
      ((Submodule.finrank_mono j).trans x)
  rw [←pi_dim J U,←LinearMap.finrank_range_add_finrank_ker Q]
  exact Nat.add_le_add (Submodule.finrank_mono a) c

#print axioms expensive
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


def entries (s:ι→Finset α) (c:ι→α→Fin 2→F) (g:ι→β→F) (e:ι):Finset F:=
  ((s e ×ˢ univ).image fun t=>c e t.1 t.2) ∪ univ.image (g e)

def allEntries (H:Finset ι) (s:ι→Finset α) (c:ι→α→Fin 2→F) (g:ι→β→F):=
  H.biUnion (entries s c g)

theorem rehearse (mat:FixedMatrix V H s c g W G D B)
    (m:Sample E v U (allEntries H s c g) r (6+Fintype.card β) B)
    (out:∀e∈H,Covered P (fun p=>edge s c g (f p) (z p) e) B):
    ∃A:ι→Submodule ℂ U,∀e∈H,
      finrank ℂ U ≤ finrank ℂ (A e)+finrank ℂ U / r ∧
      (∀i∈s e,∀j,∀a:A e,c e i j • a.val.val∈U) ∧
      (∀j,∀a:A e,g e j • a.val.val∈U) ∧
      ∀a:A e,∀k:I,a.val.val k • (fun p=>edge s c g (f p) (z p) e)∈Solid E P:=by
  let : FiniteDimensional ℂ U:=m.finite
  have t (e) (he:e∈H):∃A:Submodule ℂ U,
      finrank ℂ U ≤ finrank ℂ A+finrank ℂ U / r ∧
      (∀i∈s e,∀j,∀a:A,c e i j • a.val.val∈U) ∧
      (∀j,∀a:A,g e j • a.val.val∈U) ∧
      ∀a:A,∀k:I,a.val.val k • (fun p=>edge s c g (f p) (z p) e)∈Solid E P:=by
    have i:entries s c g e⊆allEntries H s c g:=fun _ h=>mem_biUnion.mpr ⟨e,he,h⟩
    have l:(entries s c g e).card≤6+Fintype.card β:=by
      unfold entries
      refine (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))
      · rw [card_product,card_univ,Fintype.card_fin]
        have:=mat.design.triple e he
        omega
      rw [card_univ]
    have b:∀x∈entries s c g e,height x≤B:=by
      intro x hx
      rcases mem_union.mp hx with a|a
      · obtain ⟨⟨i,j⟩,h,rfl⟩:=mem_image.mp a
        exact mat.low e he i (mem_product.mp h).1 j
      obtain ⟨j,_,rfl⟩:=mem_image.mp a
      exact mat.aux e he j
    obtain ⟨Q,q,k,h,y⟩:=m.hold _ i l b _ (out e he)
    let A:=Q.comap U.subtype
    have u:finrank ℂ A=finrank ℂ Q:=by
      have e:=(Submodule.equivMapOfInjective _ U.subtype_injective A).finrank_eq
      unfold A at e
      rwa [Submodule.map_comap_subtype,inf_eq_right.mpr q] at e
    refine ⟨A,u.symm ▸ k,?_,?_,fun a=>y _ a.property⟩
    · exact fun i hi j a=>h _ (mem_union_left _ (mem_image.mpr
        ⟨(i,j),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩)) _ a.property
    exact fun j a=>h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) _ a.property
  choose! Q b using t
  exact ⟨Q,b⟩

#print axioms rehearse
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


def action (T:Submodule ℂ U) (v:J→F)
    (h:∀j,∀a:T,v j • a.val.val∈U) : T→ₗ[ℂ](J→U):=
  LinearMap.pi fun j=> (v j • (U.subtype.comp T.subtype)).codRestrict U (h j)

theorem stacked {T Z:Submodule ℂ U} {p q:Fin 2→F}
    {h:∀j,∀a:T,p j • a.val.val∈U} {g:∀j,∀a:Z,q j • a.val.val∈U}
    (d:p 0*q 1-p 1*q 0≠0) :
    Function.Injective ((action T p h).coprod (action Z q g)):=by
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  have w (i:I) (j:Fin 2):p j*a.val.val i+q j*b.val.val i=p j*a'.val.val i+q j*b'.val.val i:=
    congrFun (congrArg Subtype.val (congrFun eq j)) i
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    change a.val.val i=a'.val.val i
    apply mul_left_cancel₀ d
    linear_combination q 1*w i 0-q 0*w i 1
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change b.val.val i=b'.val.val i
  apply mul_left_cancel₀ d
  linear_combination p 0*w i 1-p 1*w i 0

theorem agree {T:Submodule ℂ U} {e:ι}
    (h:∀i∈s e,∀j,∀a:T,c e i j • a.val.val∈U)
    (k:∀j,∀a:T,g e j • a.val.val∈U)
    (q:∀a:T,∀l:I,a.val.val l • (fun p=>edge s c g (f p) (z p) e)∈Solid E P)
    (u:α→T→ₗ[ℂ](Fin 2→U))
    (a:∀i,∀hi:i∈s e,u i=action T (c e i) (h i hi)) (y:T):
    ∑i∈s e,play E U f z i (u i y)=0:=by
  simp only [play,LinearMap.comp_apply]
  rw [←map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨-(action T (g e) k y),?_⟩
  rw [map_neg]
  apply neg_eq_of_add_eq_zero_right
  funext l
  rw [Pi.add_apply,Finset.sum_apply]
  simp only [solo,full,responseMap_at,Pi.zero_apply]
  rw [←map_sum,←map_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  convert q y l using 1
  funext p
  simp only [respond,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,edge]
  rw [mul_add,mul_sum,mul_sum,add_comm _ (∑_∈s e,_)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [a _ hi,Fin.sum_univ_two]
    change c e i 0*y.val.val l*f p i 0+c e i 1*y.val.val l*f p i 1=_
    unfold A1.row
    ring
  apply sum_congr rfl
  intro j _
  change g e j*y.val.val l*z p j=_
  ring

#print axioms agree
#print axioms stacked
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


theorem upper (mat:FixedMatrix V H s c g W G D B)
    (m:Sample E v U (allEntries H s c g) r (6+Fintype.card β) B)
    (out:∀e∈H,Covered P (fun p=>edge s c g (f p) (z p) e) B)
    {S:Finset α} (sm:S⊆V):
    finrank ℂ (Frames.total S (fun j=>(play E U f z j).range)) ≤
      64*D*(2*finrank ℂ U) + S.card*(8*D^2*(2*(finrank ℂ U/r))) :=by
  let : FiniteDimensional ℂ U:=m.finite
  obtain ⟨A,h⟩:=rehearse mat m out
  let L (e:ι) (i:α): A e→ₗ[ℂ](Fin 2→U):=
    if he:e∈H then if hi:i∈s e then action (A e) (c e i) ((h e he).2.1 i hi) else 0 else 0
  have eq (e) (he:e∈H) (i) (hi:i∈s e):L e i=action (A e) (c e i) ((h e he).2.1 i hi):=by
    simp only [L,dif_pos he,dif_pos hi]
  have t:finrank ℂ (Fin 2→U) = 2*finrank ℂ U:=by rw [pi_dim,Fintype.card_fin]
  rw [←t]
  apply complex_stack (play E U f z) A L mat.design mat.tri mat.big _ _ sm
  · intro e he
    exact agree (h e he).2.1 (h e he).2.2.1 (h e he).2.2.2 _ (eq e he)
  intro i hi B sb k
  obtain ⟨e,he,a,ha,d⟩:=mat.spread i hi B sb k
  obtain ⟨u,v⟩:=mem_filter.mp (sb he)
  obtain ⟨p,q⟩:=mem_filter.mp (sb ha)
  refine ⟨e,he,a,ha,?_,?_⟩
  · rw [eq e u _ v,eq a p _ q]
    exact stacked d
  have x:=(h e u).1
  have y:=(h a p).1
  omega

#print axioms upper
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}


def length (D w:ℕ):=256*D+2*w+1
def labelInvoice (D w B:ℕ):=48*(length D w*(64*D^2*(6+w+256)))*B

theorem impossible {d w m l:ℕ} (p:0< m) (s:l≤length d w)
    (h:length d w*m ≤ 64*d*(2*m)+l*(8*d^2*(2*(m/(64*d^2))))+w*m):False:=by
  have g:=Nat.div_mul_le_self m (64*d^2)
  have q:=Nat.mul_le_mul_left l g
  have c:=Nat.mul_le_mul_right m s
  have a:=Nat.zero_le (d*m)
  have b:=Nat.zero_le (w*m)
  unfold length at *
  linarith only [c,q,a,b,p,h]

theorem forbidden (mat:FixedMatrix V H s c g W G D B)
    (out:∀e∈H,Covered P (fun p=>edge s c g (f p) (z p) e) B)
    (base:∃u:F,0<height u ∧ height u≤B)
    (b:J→Label V β) (l:Fintype.card J=length D (Fintype.card β)):
    ¬ Free (coordinates V f z ∘ b) (labelInvoice D (Fintype.card β) B):=by
  intro fr
  obtain ⟨u,h,y⟩:=base
  have r:0<64*D^2:=by have :=mat.design.pos;positivity
  have lp:0<length D (Fintype.card β):=Nat.succ_pos _
  obtain ⟨n,E,U,m⟩:=sample_exists (N:=6+Fintype.card β) (allEntries H s c g)
    r lp fr l.le u h y
  obtain ⟨S,sm,q,v⟩:=touched b
  have g:=(expensive b m v).trans (Nat.add_le_add_right (upper mat m out sm) _)
  rw [l] at g
  exact impossible m.pos (q.trans l.le) g

#print axioms forbidden
end Places7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
/- End of Extract7Label -/

/- Start of QE7JetEdge -/
section

/-! Price both signals, transversality, the spoke equations and the velocity exclusions on the same four jets. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
variable {p q u c : A → Jet ℂ} {inf : Unbounded ℂ} {cl : Chords.T3Fiber.Closed ℂ}

def spokeCost := times 3 (times 4 4)
def sideCost (d r : ℕ) := times spokeCost (times (acceptsCost d)
  (times (acceptsCost d) (times (negCost r (primeCost d)) 3)))
def edgeCost (d r : ℕ) := times spokeCost (times (sideCost d r)
  (times (sideCost d r) (times 3 (rankCost r))))

lemma spoke (a : Clear B p) (b : Clear B c) :
    Form B spokeCost (fun j => Spoke (p j) (c j)) := by
  apply ((a.x.onForm b.x).inter ((radial a.x b.x a.v b.v).inter
    (radial a.x b.x a.w b.w))).congr
  exact fun _ => ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun h => ⟨h.hit,h.one,h.two⟩⟩

lemma side (l : I → ControlPair ℂ d) (i : I) (t : Tame B r)
    (a : Clear B p) (b : Clear B q) (e : Clear B c) :
    Form B (sideCost d r) (fun j => Side (lawsFrom cl inf l) i (p j) (q j) (c j)) := by
  have y := clean (cl:=cl) (inf:=inf) (fun i => (l i).1) i t e.x e.v
  apply ((spoke b e).inter ((signal (l i).1 b.x b.v).inter
    ((signal (l i).2 b.x b.w).inter (y.inter (transverse a.x b.x e.x))))).congr
  exact fun _ => ⟨fun ⟨x,y,z,v,w⟩ => ⟨x,y,z,v,w⟩,fun h =>
     ⟨h.toSpoke,h.first,h.second,h.clean,h.near⟩⟩

lemma edge (l m : I → ControlPair ℂ d) (i : I) (t : Tame B r) (a : Clear B p)
    (b : Clear B q) (z : Clear B u) (e : Clear B c) :
    Form B (edgeCost d r)
      (fun j => Edge (lawsFrom cl inf l) (lawsFrom cl inf m) i (p j) (q j) (u j) (c j)) := by
  have f := side (cl:=cl) (inf:=inf) l i t a b e
  have g := side (cl:=cl) (inf:=inf) m i t a z e
  apply ((spoke a e).inter (f.inter (g.inter ((transverse b.x z.x e.x).inter
    (speed_rank t a b z))))).congr
  exact fun _ => ⟨fun ⟨x,y,z,v,w⟩ => ⟨x,y,z,v,w⟩,fun h =>
     ⟨h.toSpoke,h.left,h.right,h.far,h.rank⟩⟩

lemma edgeGrowth (r : ℕ) : Growth (fun d => edgeCost d r) := by
  have u : Growth (fun d => sideCost d r) :=
    (Growth.const spokeCost).timesG (acceptsGrowth.timesG (acceptsGrowth.timesG
      ((primeGrowth.neg r).timesG (Growth.const 3))))
  exact (Growth.const spokeCost).timesG (u.timesG (u.timesG
    ((Growth.const 3).timesG (Growth.const (rankCost r)))))
#print axioms edge
end Charges
end QE7
end

end
/- End of QE7JetEdge -/

/- Start of Vel7Closure -/
section




/-! Effective closure of the actual graph predicate into useful jets and
nondense single-site projections. The scalar and graph formulas are
described at arbitrary filtered parameter contexts. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets Chords.T3Fiber Cutting Packets T4.Atoms

variable {I A : Type} {L R' : Laws I ℂ} {U : Law I ℂ} {B : QE7.Law A}
  {g : Nat → Nat} {r d : Nat}

def GraphForm (L R' : Laws I ℂ) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, QE7.Tame B r →
    ∀ (x v w q t : A → Pt ℂ), QE7.Plain B x → QE7.Plain B v → QE7.Plain B w →
      QE7.Plain B q → QE7.Plain B t →
      QE7.Form B (g r) (fun a => graph L R' i ⟨x a,v a,w a⟩ (q a) (t a))

def PrimeForm (U : Law I ℂ) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, QE7.Tame B r →
    ∀ (c w : A → Pt ℂ), QE7.Plain B c → QE7.Plain B w →
      QE7.Form B (g r) (fun a => prime U i (c a) (w a))

def JetForm (G : I → Jet ℂ → Prop) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, QE7.Tame B r →
    ∀ (x v w : A → Pt ℂ), QE7.Plain B x → QE7.Plain B v → QE7.Plain B w →
      QE7.Form B (g r) (fun a => G i ⟨x a,v a,w a⟩)

open QE7 in
private theorem cell_cofinite {p : A × ℂ → Prop} (h : Cell B.more d p) (a : A)
    (hu : T4.unlimited (fun z => p (a,z))) : Cofinite (fun z => p (a,z)) := by
  obtain ⟨s,f,g,sd,fd,gd,fh,gh,eq⟩ := h.pack
  have all_zero (i : Fin s) : f i a = 0 := by
    by_contra ne
    apply hu d
    exact Tiny.publicCap ⟨(f i a).roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fd i a)),
      fun z hz => Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (((eq a z).mp hz).1 i))⟩
  have gn : g a ≠ 0 := by
    intro gz
    exact hu 0 (Tiny.publicCap ⟨∅,by simp,fun z hz =>
      False.elim (((eq a z).mp hz).2 (by rw [gz,eval_zero]))⟩)
  refine ⟨d,Tiny.publicCap ⟨(g a).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (gd a)),?_⟩⟩
  intro z hz
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots gn).mpr
  exact Classical.byContradiction fun nz =>
    hz ((eq a z).mpr ⟨fun i => by simp [all_zero i],nz⟩)

open QE7 in
theorem cofinite_iff_vast {p : A × ℂ → Prop} (h : Form B.more d p) (a : A) :
    Cofinite (fun z => p (a,z)) ↔ Vast (fun z => p (a,z)) := by
  constructor
  · intro cof
    apply unlimited_iff.mp
    rintro j hj
    obtain ⟨k,hk⟩ := cof
    exact Concrete.large.infinite _ ((hk.union hj).weaken (fun _ _ => (Classical.em _).symm))
  · intro vast
    obtain ⟨s,sd,c,eq⟩ := h
    have some : ∃ f ∈ s, Vast (fun z => f (a,z)) := by
      by_contra miss
      have small (f) (hf : f ∈ s) : Tiny (d*d) (fun z => f (a,z)) :=
        ((c f hf).singleton (by
          have h : 0 < s.card := Finset.card_pos.mpr ⟨f,hf⟩
          omega)).classify.2 a (fun v => miss ⟨f,hf,v⟩)
      have all := Tiny.family s sd (fun f z => f (a,z)) small
      exact vast _ ((show (fun z => ∃ f ∈ s, f (a,z)) = fun z => p (a,z) from
        funext fun z => propext (eq (a,z)).symm) ▸ all)
    obtain ⟨f,hf,fvast⟩ := some
    exact Atoms.Small.sub (cell_cofinite (c f hf) a (unlimited_iff.mpr fvast))
      (fun z np pf => np ((eq (a,z)).mpr ⟨f,hf,pf⟩))

def broadCost (d : Nat) : Nat := QE7.fiberCost (QE7.fiberCost d)

open QE7 in
theorem broad_form (p : A → Pt ℂ → Prop)
    (h : Form B.more.more d (fun a => p (root a) (port a))) :
    Form B (broadCost d) (fun a => Broad (p a)) := by
  have inner : Form B.more (QE7.fiberCost d) (fun a => Cofinite (fun y => p a.1 (a.2,y))) :=
    h.classify.1.congr fun a => (cofinite_iff_vast h a).symm
  exact inner.classify.1.congr fun a => (cofinite_iff_vast inner a).symm

def projectionCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointCost (g (r+2))
def usefulCost (g : Nat → Nat) (r : Nat) : Nat := broadCost (projectionCost g (r+2))

open QE7 in
theorem graph_projection_form (graph_form : GraphForm L R' g)
    (i : I) (t : Tame B r)
    {x v w q : A → Pt ℂ} (hx : Plain B x) (hv : Plain B v) (hw : Plain B w) (hq : Plain B q) :
    Form B (projectionCost g r) (fun a => ∃ z, graph L R' i ⟨x a,v a,w a⟩ (q a) z) :=
  point_ex _ (graph_form i B.more.more t.pair _ _ _ _ _ hx.up hv.up hw.up hq.up (Plain.fresh B))

open QE7 in
theorem useful_form (graph_form : GraphForm L R' g) :
    JetForm (useful L R') (usefulCost g) := by
  intro i A B r ctx x v w hx hv hw
  exact broad_form _ (graph_projection_form graph_form i ctx.pair hx.up hv.up hw.up (Plain.fresh B))

open QE7 in
theorem sparse_cover (cl : Closed ℂ) (inf : Unbounded ℂ) (graph_form : GraphForm L R' g) :
    ∀ i P, ¬useful L R' i P →
      Within (fun q => ∃ z, graph L R' i P q z) (projectionCost g 2 * projectionCost g 2) := by
  obtain ⟨k,qualitative⟩ := graph.proj L R' cl inf
  intro i P rare
  have form := graph_projection_form graph_form i tame_plane
    (Plain.fix planeLaw P.x) (Plain.fix planeLaw P.v) (Plain.fix planeLaw P.w) Plain.input
  apply form.cover
  intro n f df nf
  obtain ⟨c,dc,nc,on⟩ := qualitative i P rare
  obtain ⟨z,nz⟩ := open_meet df dc nf nc
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  exact ⟨z,a,fun e => b (on z e)⟩

theorem broad_cost_growth {f : Nat → Nat} (h : QE7.Growth f) :
    QE7.Growth (fun d => broadCost (f d)) := h.fiber.fiber

theorem projection_cost_growth {g : Nat → Nat → Nat} (h : ∀ r, QE7.Growth (fun d => g d r)) (r : Nat) :
    QE7.Growth (fun d => projectionCost (g d) r) := (h (r+2)).point

theorem useful_cost_growth {g : Nat → Nat → Nat} (h : ∀ r, QE7.Growth (fun d => g d r)) (r : Nat) :
    QE7.Growth (fun d => usefulCost (g d) r) := broad_cost_growth (projection_cost_growth h (r+2))

#print axioms cofinite_iff_vast
#print axioms useful_form
#print axioms sparse_cover
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Closure -/

/- Start of Extract7Columns -/
section




/- Finite presentation of global heights for a preselected family of release columns. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α:Type} [DecidableEq α] {P:Finset (Spot F)}
    {A:Finset (M2.Row α)} {W:Finset (α × Fin 2)}

abbrev RawColumn (F:Type) (A:Finset (M2.Row α)) (W:Finset (α × Fin 2)):=
  ((e:A)→M2.supp e.val→F) × (W→F)

def CoversColumns (P:Finset (Spot F)) (Z:Finset (RawColumn F A W)):Prop:=
  ∀y∈Z,(∀e i,height (y.1 e i)=∑p:P,poleAt p.val (y.1 e i)) ∧
    ∀w,height (y.2 w)=∑p:P,poleAt p.val (y.2 w)

lemma height_on {x:F} (h:(burden x).support ⊆ P):
    height x=∑p:P,poleAt p.val x:=by
  rw [←deg_burden]
  change (burden x).sum (fun _ a=>a)=∑p:P,burden x p.val
  rw [Finsupp.sum_of_support_subset _ h _ (by intros;rfl),sum_coe_sort P (fun p=>burden x p)]

theorem cover_columns (P₀:Finset (Spot F)) (Z:Finset (RawColumn F A W)):
    ∃P:Finset (Spot F),P₀⊆P ∧ CoversColumns P Z:=by
  let supp (y:RawColumn F A W):=
    (univ.biUnion fun e:A=>univ.biUnion fun i=>(burden (y.1 e i)).support) ∪
      (univ.biUnion fun w=>(burden (y.2 w)).support)
  refine ⟨P₀ ∪ Z.biUnion supp,subset_union_left,?_⟩
  intro y hy
  constructor
  · intro e i
    apply height_on
    intro p hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_union_left _ (mem_biUnion.mpr
      ⟨e,mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,hp⟩⟩)⟩)
  intro w
  apply height_on
  intro p hp
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_union_right _
    (mem_biUnion.mpr ⟨w,mem_univ _,hp⟩)⟩)

variable {V:Finset α} {u:P→α→ℕ} {v:P→M2.Row α→ℕ}
    {c:M2.Row α→α→Fin 2→F} {D B K R:ℕ} {b:P→ℕ}

theorem edge_total (d:Data V A M2.supp D) (tri:∀e∈A,3≤(M2.supp e).card)
    (prices:Prices P V A M2.supp c W u v D B K) (e:A):
    (∑p:P,edgePrice M2.supp u v p e.val) ≤ 256*B:=by
  have few:=d.triple e.val e.property
  have more:=tri e.val e.property
  have a:=dominated_sup (s:=M2.supp e.val) (f:=fun i p=>u p i)
    (card_pos.mp (by omega)) (fun i hi=>prices.low i (d.inc _ e.property hi))
  have g:=frequency_join (by decide) (by omega) (prices.edge_low _ e.property) a
  exact (dominated_sum g).trans (Nat.mul_le_mul_right _ (by omega))

theorem column_height {Z:Finset (RawColumn F A W)}
    (d:Data V A M2.supp D) (tri:∀e∈A,3≤(M2.supp e).card)
    (prices:Prices P V A M2.supp c W u v D B K)
    (covers:CoversColumns P Z) {y:RawColumn F A W} (hy:y∈Z)
    (raw:∀p:P,∀h:ℕ,b p≤h→∀e:A,R*edgePrice M2.supp u v p e.val≤h→
      ∀i,poleAt p.val (y.1 e i)≤h)
    (pins:∀p:P,∀h:ℕ,b p≤h→∀w,poleAt p.val (y.2 w)≤h):
    (∀e i,height (y.1 e i) ≤ R*256*B + ∑p,b p) ∧
      ∀w,height (y.2 w) ≤ R*256*B + ∑p,b p:=by
  obtain ⟨h,g⟩:=covers y hy
  constructor
  · intro e i
    rw [h e i]
    have m (p:P):poleAt p.val (y.1 e i) ≤ R*edgePrice M2.supp u v p e.val+b p:=
      raw p _ (Nat.le_add_left ..) e (Nat.le_add_right ..) i
    have s:=sum_le_sum (s:=univ) (fun p _=>m p)
    rw [sum_add_distrib,←mul_sum] at s
    rw [Nat.mul_assoc R 256]
    exact s.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (edge_total d tri prices e)) _)
  intro w
  rw [g w]
  exact (sum_le_sum (s:=univ) (fun p _=>pins p (b p) le_rfl w)).trans (Nat.le_add_left ..)

#print axioms cover_columns
#print axioms column_height
end Panel5.Block7.Places7
end

end
/- End of Extract7Columns -/

/- Start of Local7Apply -/
section

/-! From the mixed vertex and edge bill to the precise weighted inverse. This lemma is independent of how the failing inputs at different places were selected. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

lemma widen_matrix (m : FixedMatrix V H s c g W G D B) (h : B ≤ C) :
    FixedMatrix V H s c g W G D C :=
  ⟨m.design,m.tri,m.big,m.pins,fun e a i b j => (m.low e a i b j).trans h,
    fun e a j => (m.aux e a j).trans h,fun w a j => (m.pinAux w a j).trans h,m.spread,m.unique⟩

def invoice (D T C B : ℕ) := (D+T+2)^100 * (C*B)

lemma apply_local (inv : LocalInverse)
    (m : FixedMatrix V H s c g W G D B) (r : Prices P V H s c W u v D B K)
    (b : ∃ y : F, 0 < height y ∧ height y ≤ B)
    (pos : 0 < C) (x : P → α → Fin 2 → F) (z : P → β → F)
    (edges : ∀ p, ∀ e ∈ H, poleAt p.val (edge s c g (x p) (z p) e) ≤ C * edgePrice s u v p e)
    (pins : ∀ p, ∀ w ∈ W, poleAt p.val (lock G (x p) (z p) w) ≤ 0) :
    (∀ i ∈ V, ∀ j, mass P (fun p => x p i j) ≤ invoice D (Fintype.card β) C B) ∧
    ∀ j, mass P (fun p => z p j) ≤ invoice D (Fintype.card β) C B := by
  have be : B ≤ C*B := Nat.le_mul_of_pos_left _ pos
  obtain ⟨y,d,hy⟩ := b
  exact inv (widen_matrix m be) ⟨y,d,hy.trans be⟩ P x z
    (fun e me => edge_paid m.design m.tri r _ me pos (fun p => edges p e me))
    (fun w mw => integral_paid (fun p => pins p w mw) (hy.trans be))

lemma sum_charge {x : P → α → Fin 2 → F} {f : P → ℕ}
    (pos : 0 < V.card) (q : ∀ i ∈ V, ∀ j, mass P (fun p => x p i j) ≤ B)
    (z : ∀ p : P, V.card * f p ≤ C * ∑ i ∈ V, ∑ j, poleAt p.val (x p i j)) :
    (∑ p, f p) ≤ 2*C*B := by
  have site (i : α) (m : i ∈ V) :
      (∑ p : P, ∑ j, poleAt p.val (x p i j)) ≤ 2*B := by
    rw [sum_comm]
    refine (sum_le_sum (fun j _ => q i m j)).trans ?_
    simp
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  refine (sum_le_sum (fun p _ => z p)).trans ?_
  rw [← mul_sum,sum_comm]
  refine (Nat.mul_le_mul_left _ (sum_le_sum site)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact le_of_eq (by ac_rfl)

lemma charge_crowd {x : α → Fin 2 → F} {p : Spot F}
    (crowd : V.card ≤ C*(V.filter (fun i => ∃ j, h < poleAt p (x i j))).card) :
    V.card * (h+1) ≤ C * ∑ i ∈ V, ∑ j, poleAt p (x i j) := by
  refine (Nat.mul_le_mul_right _ crowd).trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [←Nat.nsmul_eq_mul,←sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  intro i m
  obtain ⟨j,v⟩ := (mem_filter.mp m).2
  exact (Nat.succ_le_of_lt v).trans (weight (u:=fun j => poleAt p (x i j)) j)
#print axioms apply_local
#print axioms sum_charge
end Panel5.Block7.Places7
end

end
/- End of Local7Apply -/

/- Start of Local7BaseFailure -/
section


/-! At a failed base test normalize the largest visible coordinate and erase the others outside the tested core. The missed output of each row is now paid for by that row's own witnesses. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

def corePay (r : ℕ) := r+3+1+r

lemma base_failure (d : Data V H s D) (tri : ∀ e ∈ H, 3 ≤ (s e).card)
    (r : Prices P V H s c W u v D B K) (sol : SolvesOnStars P V H s c u v)
    (p : P) (fl : FloorAt V W (u p) D h)
    (bad : ¬CoreBound p.val V H s c W (u p) (v p) h (K+3)) :
    ∃ x : α → Fin 2 → F,
      (∀ e ∈ H, poleAt p.val (baseRow s c x e) ≤ corePay K * edgePrice s u v p e) ∧
      (∀ w ∈ W, poleAt p.val (x w.1 w.2) ≤ 0) ∧
      V.card ≤ 20*D*(V.filter (fun i => ∃ j, h < poleAt p.val (x i j))).card := by
  have t0 := mt (integral_core (K:=K+3) (p:=p.val) (V:=V) (H:=H)
    (s:=s) (c:=c) (W:=W) (u:=u p) (v:=v p) (h:=h)) bad
  push Not at t0
  obtain ⟨x,row0,pin0,i,mi,si,j,large⟩ := t0
  let y := fun i j => if i ∈ V ∧ u p i ≤ h then x i j else 0
  let b := V ×ˢ (univ : Finset (Fin 2))
  have ij : (i,j) ∈ b := mem_product.mpr ⟨mi,mem_univ _⟩
  obtain ⟨q,mq,mx⟩ := exists_max_image b (fun l => poleAt p.val (y l.1 l.2)) ⟨_,ij⟩
  have high : (K+3)*h < poleAt p.val (y q.1 q.2) := by
    apply lt_of_lt_of_le _ (mx (i,j) ij)
    simpa only [y,if_pos (And.intro mi si)] using large
  obtain ⟨t,small,more,upper⟩ := scale_failure high
  let z := fun i j => t * y i j
  have eq (i : α) (m : i ∈ V) (l : u p i ≤ h) : y i = x i := by
    funext j
    exact if_pos ⟨m,l⟩
  have above : ∀ e ∈ H, Inside s (u p) (v p) h e → poleAt p.val (baseRow s c z e) ≤ 0 := by
    intro e he inc
    have e' : baseRow s c y e = baseRow s c x e := by
      apply sum_congr rfl
      intro i m
      unfold row
      rw [eq i (d.inc e he m) (inc.1 i m)]
    unfold z
    rw [scale_row,e']
    exact mul_le small.le (row0 e he inc)
  refine ⟨z,?_,?_,?_⟩
  · intro e m
    by_cases k : Inside s (u p) (v p) h e
    · exact (above e m k).trans (Nat.zero_le _)
    have l := lt_of_not_ge (mt (price_inside (s:=s) (u:=u) (v:=v) p e).mp k)
    apply row_bound (T:=K+3+1) r e m
    intro i mi j
    exact scale_bound (mx (i,j) (mem_product.mpr ⟨d.inc e m mi,mem_univ _⟩))
      ((Nat.zero_le _).trans_lt high) t (upper _ l (edge_price_hit d tri r p e m))
  · intro w m
    unfold z
    rw [eq w.1 (r.mem w m) (fl.1 w m)]
    exact mul_le small.le (pin0 w m)
  apply base_failure_spreads d r sol p h fl z _ above q.1 (mem_product.mp mq).1 q.2 more
  intro i ni j
  simp [z,y,ni]
#print axioms base_failure
end Panel5.Block7.Places7
end

end
/- End of Local7BaseFailure -/

/- Start of Local7ExtraIntegral -/
section

/-! Translate an augmented test to integral output and isolate the cost of its global variables. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

lemma scale_edge (t : F) (x : α → Fin 2 → F) (z : β → F) (e : ι) :
    edge s c g (fun i j => t*x i j) (fun i => t*z i) e = t * edge s c g x z e := by
  change baseRow s c (fun i j => t*x i j) e + _ = t * (baseRow s c x e + _)
  rw [scale_row,mul_add,Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma scale_lock (t : F) (x : α → Fin 2 → F) (z : β → F) (w : α × Fin 2) :
    lock G (fun i j => t*x i j) (fun i => t*z i) w = t * lock G x z w := by
  unfold lock
  rw [mul_add,Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

lemma integral_extra {p : Spot F} {r : α → ℕ} {l : ι → ℕ}
    (f : ∀ (x : α → Fin 2 → F) (z : β → F),
    (∀ e ∈ H, Inside s r l h e → poleAt p (edge s c g x z e) ≤ 0) →
    (∀ w ∈ W, poleAt p (lock G x z w) ≤ 0) →
    ∀ j, poleAt p (z j) ≤ h) :
    ExtraBound p H s c g W G r l h := by
  intro x z Z rows pins j
  obtain ⟨t,small,undo⟩ := shift_down (p:=p) Z
  apply undo
  apply f (fun i j => t*x i j) (fun i => t*z i) _ _ j
  · intro e me k
    rw [scale_edge]
    exact small _ (rows e me k)
  intro w mw
  rw [scale_lock]
  exact small _ (pins w mw)

def Tolerant (p : P) (H : Finset ι) (s : ι → Finset α)
    (c : ι → α → Fin 2 → F) (g : ι → β → F) (W : Finset (α × Fin 2))
    (G : (α × Fin 2) → β → F) (u : P → α → ℕ) (v : P → ι → ℕ) (h : ℕ) :=
  ∀ (x : α → Fin 2 → F) (z : β → F),
    (∀ e ∈ H, Inside s (u p) (v p) h e → poleAt p.val (edge s c g x z e) ≤ edgePrice s u v p e) →
    (∀ w ∈ W, poleAt p.val (lock G x z w) ≤ 0) →
    ∀ j, poleAt p.val (z j) ≤ h

lemma take_row {p : Spot F} {f z : β → F} {y : F}
    (small : poleAt p (y + ∑ j, f j * z j) ≤ L+T)
    (coeff : ∀ j, poleAt p (f j) ≤ L) (vars : ∀ j, poleAt p (z j) ≤ T) :
    poleAt p y ≤ L+T := by
  have b := sub_le small
    (total_le (f:=fun j => f j * z j) univ (fun j _ => mul_le (coeff j) (vars j)))
  rwa [add_sub_cancel_right] at b
#print axioms integral_extra
#print axioms take_row
end Panel5.Block7.Places7
end

end
/- End of Local7ExtraIntegral -/

/- Start of Chord7JetHistory -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

def first (s : ℕ) : (Fin s → V) →ₗ[K] V where
  toFun y := pad y 0
  map_add' y z := by simp [pad_add]
  map_smul' r y := by simp [pad_mul]

theorem error_first (hs : 0 < s) (hx : x 0 = 0) (y : ℕ → Fin s → V) (n : ℕ) :
    (error (repeated Q p D x s) y n ⟨0,hs⟩).1 =
      error Q (fun i => first (K:=K) s (y i)) n := by
  simp only [error, repeated, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Prod.fst_add, linearPart, convolution, Finset.sum_apply, first]
  simp [hx, Prod.fst_sum]

variable [CharZero K]

/-- A price certificate only needs to cover these moves. The two children can be
bounded independently, as all intermediate arrays are shared field elements. -/
inductive Produced (K U : Type) [Field K] [CharZero K] (k : ℕ) :
    {V W : Type} → [AddCommGroup V] → [Module K V] → [AddCommGroup W] → [Module K W] →
    Quad K V W → (V →ₗ[K] U → K) → Finset U → (ℕ → V) → Prop
  | done {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U} {a : U → ℚ} {x : ℕ → V}
      (h : Chart Q p D) (l : Lift Q p D a x k) :
      Produced K U k Q p D x
  | step {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      {Q : Quad K V W} {p : V →ₗ[K] U → K} {D E : Finset U} {a : U → ℚ} {x : ℕ → V}
      {s : ℕ} {y : ℕ → Fin s → V}
      (h : Chart Q p D) (lt : s < k) (l : Stall Q p D a x s)
      (sub : E ⊆ D) (drop : E.card < D.card)
      (g : Chart (repeated Q p D x s) (repeatProjection p s) E)
      (deeper : Produced K U k (repeated Q p D x s) (repeatProjection p s) E y) :
      Produced K U k Q p D (fun n => first (K:=K) s (y n))

theorem Produced.valid (g : Produced K U k Q p D x) :
    x 0 = 0 ∧ ∀ n < k, error Q x n = 0 := by
  induction g with
  | done _ l => exact ⟨l.zero,l.valid⟩
  | @step V W _ _ _ _ Q p D E a x s y h lt l sub drop g deeper ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro n hn
    rw [← error_first (p:=p) (D:=D) (by have := l.two;omega : 0<s) l.zero y n, ih.2 _ hn]
    rfl

#print axioms Produced.valid
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetHistory -/

/- Start of Chord7RichInput -/
section

/-! Input supplied by the projection proof. Degree and test complexity
can depend on the source degree but are uniform across the source equations. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

def ImageInput (J : X → Y → Z → Prop) (q : Y → Pt ℂ) (r : Z → Pt ℂ)
    (j e d : ℕ) : Prop :=
  ∀ f : Pt ℂ → ℂ, Plane j f → (∃ w, f w ≠ 0) →
    ∃ (g : X → Pt ℂ → ℂ) (x₀ : X → Morse7.Room (Fin 12)),
      (∀ x, Plane e (g x)) ∧ (∀ x, ∃ w, g x w ≠ 0) ∧
      (∀ x y z, J x y z → f (q y) = 0 → g x (r z) = 0) ∧
      Nonempty (Morse7.Display x₀ (parents r g) d)

#print ImageInput
end Chord7.Rich

end
end
/- End of Chord7RichInput -/

/- Start of QE7MorseReinsert -/
section

/-! Apply the light-cell bound to regular rows. All expensive rows together are covered by one application of the tail estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork
variable {X Y K : Type} [Fintype X] [Fintype Y]
  {k T n p t m b a w : ℕ} {P : X → Y → Prop} {c : X → K} {Bad : X → X → Prop}

theorem reinsert (g : Split P k (p^3) T c) (h : Cutting.Tail P Bad m b)
    (hn : 0 < n) (hp : 0 < p) (sz : (p^3)^k ≤ n^2) (ceil : n^2 ≤ p^2*t)
    (sx : AtMost (fun _ : X => True) (n^2)) (sy : AtMost (fun _ : Y => True) (n^2))
    (ma : m ≤ a) (k0 : t*m ≤ a^2) (wb : n^2*b ≤ w^2) :
    ∃ j, j*p ≤ 2*T*n^2 ∧
      AtMost (Cutting.incidences P) ((2*a)*n^2 + T*(p^3)^k*(2*(n^2+w)) + (n^2+(n*m*j+w))) := by
  let q x := c x ∈ expensive P c t
  let E x y := P x y ∧ q x
  have ak : n^2*m ≤ (n*m)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_pow (by decide))
  have r := (h.subset (E:=E) (fun _ _ v => v.1)).entries
    (by_filter q) sy (fun _ _ s => s.2) (fun _ _ _ => trivial) ak wb
  refine ⟨_,exceptional_rows g hn hp sz ceil (card_of_all sx) (card_of_all sy),?_⟩
  apply ((cut_price g h sx sy ma k0 wb).union r).weaken
  intro z u
  by_cases v : q z.1
  · exact Or.inr ⟨u,v⟩
  · exact Or.inl ⟨u,v⟩

def cost (T m V : ℕ) :=
  2*(Cutting.price 1 m*2) + (2*T+1)*(1+(V+1)*2) + 2*T*m

theorem price_sum {V j : ℕ} (hp : 0 < p) (lo : a*p ≤ (Cutting.price 1 m*2)*n)
    (hi : (n^2+w)*p^(3*k+1) ≤ (1+(V+1)*2)*n^3)
    (mass : j*p ≤ 2*T*n^2) :
    ((2*a)*n^2 + T*(p^3)^k*(2*(n^2+w)) + (n^2+(n*m*j+w))) * p ≤ cost T m V*n^3 := by
  have move : (n^2+w)*p ≤ (n^2+w)*p^(3*k+1) :=
    Nat.mul_le_mul_left _ (Nat.le_pow (by omega))
  have r := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left (2*n^2) lo)
      (Nat.mul_le_mul_left (2*T+1) hi)) (Nat.mul_le_mul_left (n*m) mass)
  unfold cost
  rw [pow_succ p,pow_mul p] at move r
  linarith only [move,r]
#print axioms reinsert
end Morse7
end

end
/- End of QE7MorseReinsert -/

/- Start of Extract7Inverse -/
section

/-! Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


theorem pole_add (p:Spot F) (x y:F) :
    poleAt p (x+y) ≤ poleAt p x+poleAt p y:=by
  unfold poleAt
  exact debt_of_at _ _ (((debt_at _ x).lower (by omega)).add ((debt_at _ y).lower (by omega)))

theorem pole_mul (p:Spot F) (x y:F) :
    poleAt p (x*y) ≤ poleAt p x+poleAt p y:=by
  unfold poleAt
  exact debt_of_at _ _ (((debt_at _ x).mul (debt_at _ y)).lower (by omega))

theorem pole_neg (p:Spot F) (x:F) : poleAt p (-x) ≤ poleAt p x:=
  debt_of_at _ _ (debt_at _ x).neg

@[simp] theorem mass_zero (P:Finset (Spot F)) : mass P (0:P→F)=0:=by
  simp [mass,poleAt,debt]

theorem mass_add (x y:P→F) : mass P (x+y) ≤ mass P x+mass P y:=by
  unfold mass
  rw [←sum_add_distrib]
  exact sum_le_sum fun p _=>pole_add _ _ _

theorem mass_neg (x:P→F) : mass P (-x) ≤ mass P x:=
  sum_le_sum fun p _=>pole_neg _ _

theorem mass_sub (x y:P→F) : mass P (x-y) ≤ mass P x+mass P y:=by
  rw [sub_eq_add_neg]
  exact (mass_add _ _).trans (Nat.add_le_add_left (mass_neg _) _)

theorem mass_global (P:Finset (Spot F)) (a:F) : mass P (fun _=>a) ≤ height a:=by
  rw [←principal_degree,←deg_burden]
  apply Finsupp.degree_mono
  intro p
  simp only [principal,Finsupp.onFinset_apply]
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem mass_smul (a:F) (x:P→F) : mass P (a • x) ≤ height a+mass P x:=by
  refine le_trans ?_ (Nat.add_le_add_right (mass_global P a) _)
  unfold mass
  rw [←sum_add_distrib]
  exact sum_le_sum fun p _=>pole_mul _ _ _

theorem mass_sum (s:Finset I) (f:I→P→F) (h:∀i∈s,mass P (f i)≤B) :
    mass P (∑i∈s,f i) ≤ s.card*B:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm _ B]
    exact (mass_add _ _).trans (Nat.add_le_add (h i (mem_insert_self ..))
      (ih (fun j hj=>h j (mem_insert_of_mem hj))))

theorem Covered.mass_le (h:Covered P x B) : mass P x ≤ 256*B:=by
  obtain ⟨J,t,y,n,b,k⟩:=h
  have a (p:P):Fintype.card J * poleAt p.val (x p) ≤ 256 * ∑j:J,poleAt p.val (y j):=by
    refine (Nat.mul_le_mul_right _ (k p)).trans ?_
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [←smul_eq_mul,←sum_const]
    exact (sum_le_sum (fun j hj=>(mem_filter.mp hj).2)).trans
      (sum_le_sum_of_subset (filter_subset _ univ))
  apply Nat.le_of_mul_le_mul_left _ n
  have e:=sum_le_sum (s:=univ) (fun p _=>a p)
  rw [←mul_sum,←mul_sum,sum_comm] at e
  have u:=sum_le_sum (s:=univ) (fun j _=>(mass_global P (y j)).trans (b j))
  rw [sum_const,smul_eq_mul,card_univ] at u
  exact e.trans ((Nat.mul_le_mul_left 256 u).trans_eq (by ring))

#print axioms Covered.mass_le
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


def probe (q:J→F):(J→F)→ₗ[F]F:=
  ∑j,q j • (LinearMap.proj j)

theorem probe_at (q a:J→F): probe q a=∑j,q j*a j:=by
  rw [probe,LinearMap.sum_apply]
  rfl

theorem respond_at (v:J→P→F) (q:J→F) (p:P) :
    respond v q p=probe q (fun j=>v j p):=by
  rw [probe_at,respond,Finset.sum_apply]
  rfl

def localMap (v:J→P→F) : (J→F)→ₗ[F](P→F):=
  ∑j,(LinearMap.toSpanSingleton F _ (v j)).comp (LinearMap.proj j)

theorem localMap_apply (v:J→P→F) (a:J→F) : localMap v a = respond v a:=by
  rw [localMap,LinearMap.sum_apply]
  rfl

structure Repr (v:J→P→F) (x:P→F) (q:J→F) (H:ℕ):Prop where
  low : ∀j,height (q j)≤H
  err : mass P (x-localMap v q)≤H

theorem inv_cost (a:F):height a⁻¹≤height a:=by
  simpa only [one_div,unit_cost,zero_add] using div_cost (1:F) a

theorem obtained {q:J→F} (x:P→F) (a:F) (na:a≠0)
    (b:height a ≤ B) (r:∀j,height (q j)≤B)
    (h:mass P (a • x+respond v q)≤B):
    Repr v x ((-a⁻¹) • q) (2*B):=by
  have l:height a⁻¹ ≤ B:=(inv_cost _).trans b
  constructor
  · intro j
    change height (-a⁻¹ * q j) ≤ _
    exact (sizeH_mul _ _ _).trans ((Nat.add_le_add ((neg_cost _).trans l) (r j)).trans (by omega))
  rw [map_smul,localMap_apply]
  have e:x-(-a⁻¹) • respond v q=a⁻¹ • (a • x+respond v q):=by
    rw [smul_add,smul_smul,inv_mul_cancel₀ na,one_smul,neg_smul,sub_neg_eq_add]
  rw [e]
  exact (mass_smul _ _).trans ((Nat.add_le_add l h).trans (by omega))

#print axioms obtained
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


variable [DecidableEq I] (f:I→P→F)

def part (S:Finset I): S→P→F:=fun i=>f i.val

theorem extend_pivot {S:Finset I} {i:I} (hi:i∉S)
    (free:Free (part f S) B) (bad:¬ Free (part f (insert i S)) B):
    ∃q:S→F,Repr (part f S) (f i) q (2*B):=by
  unfold Free at bad
  push Not at bad
  obtain ⟨c,w,h,n⟩:=bad
  let T:=insert i S
  let g:I→F:=fun k=>if u:k∈T then c ⟨k,u⟩ else 0
  have e (k:T):g k.val=c k:=dif_pos k.property
  let q:S→F:=fun k=>g k.val
  have w' (k:I) (m:k∈T):height (g k)≤B:=by
    rw [show g k=c ⟨k,m⟩ from dif_pos m]
    exact w _
  have l (j:S):height (q j)≤B:=w' _ (mem_insert_of_mem j.property)
  have r:respond (part f T) c=g i • f i + respond (part f S) q:=by
    have a:=sum_coe_sort T (fun k=>g k • f k)
    simp only [e] at a
    change ∑k:T,c k • f k.val=_
    rw [a]
    unfold T
    rw [sum_insert hi,←sum_coe_sort S (fun k=>g k • f k)]
    rfl
  rw [r] at h
  have nz:g i ≠ 0:=by
    intro z
    rw [z,zero_smul,zero_add] at h
    have t:=free q l h
    apply n
    funext j
    rw [Pi.zero_apply,←e j]
    rcases mem_insert.mp j.property with a|a
    · rw [a,z]
    exact congrFun t ⟨_,a⟩
  exact ⟨_,obtained _ _ nz (w' _ (mem_insert_self ..)) l h⟩

theorem own (S:Finset I) (j:S) (B:ℕ):Repr (part f S) (f j.val) (Pi.single j 1) B:=by
  constructor
  · intro i
    by_cases k:i=j
    · rw [k,Pi.single_eq_same,unit_cost];omega
    rw [Pi.single_eq_of_ne k,zero_cost];omega
  have e:localMap (part f S) (Pi.single j 1)=f j.val:=by
    rw [localMap_apply,respond,sum_eq_single j]
    · rw [Pi.single_eq_same,one_smul];rfl
    · intro k _ n;rw [Pi.single_eq_of_ne n,zero_smul]
    intro h;exact (h (mem_univ _)).elim
  rw [e,sub_self,mass_zero]
  omega

#print axioms extend_pivot
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


variable [Fintype I] [DecidableEq I]

theorem basis (f:I→P→F) (no:∀S:Finset I,S.card=L→ ¬Free (part f S) B):
    ∃ (S:Finset I) (q:I→S→F), S.card≤L ∧ (∀i,Repr (part f S) (f i) (q i) (2*B)) ∧
      ∀t:S→F,(∀i,probe (q i) t=0)→t=0:=by
  let R:=univ.filter fun S:Finset I=>S.card≤L ∧ Free (part f S) B
  have empty:(∅:Finset I)∈R:=by
    refine mem_filter.mpr ⟨mem_univ _,by simp,?_⟩
    exact fun _ _ _=>funext fun i=>(notMem_empty _ i.property).elim
  obtain ⟨S,h,m⟩:=exists_max_image R Finset.card ⟨_,empty⟩
  obtain ⟨k,t⟩:=(mem_filter.mp h).2
  have lt:S.card<L:=lt_of_le_of_ne k (fun e=>no _ e t)
  have b (i):∃q:S→F,Repr (part f S) (f i) q (2*B) ∧
      ∀hi:i∈S,q=Pi.single (⟨i,hi⟩:S) 1:=by
    by_cases u:i∈S
    · exact ⟨_,own f S ⟨i,u⟩ _,fun _=>rfl⟩
    have z:¬Free (part f (insert i S)) B:=by
      intro a
      have g:=m (insert i S) (mem_filter.mpr ⟨mem_univ _,by rw [card_insert_of_notMem u];omega,a⟩)
      rw [card_insert_of_notMem u] at g
      omega
    obtain ⟨q,w⟩:=extend_pivot f u t z
    exact ⟨q,w,fun e=>(u e).elim⟩
  choose q a g using b
  refine ⟨S,q,k,a,?_⟩
  intro x z
  funext j
  have u:=z j.val
  rw [g _ j.property,probe_at,sum_eq_single j,Pi.single_eq_same,one_mul] at u
  · exact u
  · intro i _ n;rw [Pi.single_eq_of_ne n,zero_mul]
  intro n;exact (n (mem_univ _)).elim

#print axioms basis
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


variable {q u:J→F} {C H:ℕ}

theorem Repr.enlarge (a:Repr v x q B) (e:B≤C):Repr v x q C:=
  ⟨fun j=>(a.low j).trans e,a.err.trans e⟩

theorem Repr.plus (a:Repr v x q B) (b:Repr v y u C):Repr v (x+y) (q+u) (B+C):=by
  refine ⟨fun j=>(sizeH_add _ _ _).trans (Nat.add_le_add (a.low j) (b.low j)),?_⟩
  rw [map_add,add_sub_add_comm]
  exact (mass_add _ _).trans (Nat.add_le_add a.err b.err)

theorem Repr.times (b:Repr v x q B) (h:height a≤C):Repr v (a • x) (a • q) (C+B):=by
  refine ⟨fun j=>(sizeH_mul _ _ _).trans (Nat.add_le_add h (b.low j)),?_⟩
  rw [map_smul,←smul_sub]
  exact (mass_smul _ _).trans (Nat.add_le_add h b.err)

theorem Repr.list (s:Finset I) {x:I→P→F} {q:I→J→F}
    (h:∀i∈s,Repr v (x i) (q i) B):Repr v (∑i∈s,x i) (∑i∈s,q i) (s.card*B):=by
  refine ⟨fun j=>?_,?_⟩
  · rw [Finset.sum_apply]
    exact sum_cost _ _ (fun i hi=>(h i hi).low j)
  rw [map_sum,←sum_sub_distrib]
  exact mass_sum _ _ (fun i hi=>(h i hi).err)

theorem Repr.output (d:Repr v x q B) (a:Covered P x C):
    mass P (fun p=>probe q (fun j=>v j p)) ≤ 256*C+B:=by
  have eq: (fun p=>probe q (fun j=>v j p))=localMap v q:=
    by rw [localMap_apply];exact funext fun p=>(respond_at v q p).symm
  rw [eq]
  have r:=(mass_sub x (x-localMap v q)).trans (Nat.add_le_add a.mass_le d.err)
  rwa [sub_sub_cancel] at r

theorem Repr.apply (b:Repr v x q B) (money:∀j,mass P (v j) ≤ C):
    mass P x ≤ B+Fintype.card J*(B+C):=by
  have d:mass P (localMap v q) ≤ Fintype.card J*(B+C):=by
    rw [localMap_apply,respond,←card_univ]
    exact mass_sum _ _ (fun i _=>(mass_smul _ _).trans (Nat.add_le_add (b.low i) (money i)))
  exact (show mass P x=mass P ((x-localMap v q)+localMap v q) by rw [sub_add_cancel]).le.trans
    ((mass_add _ _).trans (Nat.add_le_add b.err d))

#print axioms Repr.apply
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 170000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}


open Matrix


theorem determinant (A:Matrix J J F) (h:∀i j,height (A i j)≤B) :
    height A.det ≤ Fintype.card J*(Fintype.card J*(Fintype.card J*B)):=by
  let D:Allow F:=∑i:J,∑j:J,burden (A i j)
  have u (i j:J) : A i j∈win D:=by
    apply win_iff.mpr
    exact (single_le_sum (f:=fun k=>burden (A i k)) (fun _ _=>bot_le) (mem_univ j)).trans
      (single_le_sum (f:=fun t=>∑k:J,burden (A t k)) (fun _ _=>bot_le) (mem_univ i))
  let Y:J→J→win D:=fun i j=>⟨A i j,u i j⟩
  change height (sq Y).det ≤ _
  apply (sq_cost Y).trans
  apply Nat.mul_le_mul_left
  unfold D
  simp only [map_sum,deg_burden]
  have t:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>h i j))
  simpa only [sum_const,smul_eq_mul,card_univ] using t

theorem cofactors (A:Matrix J J F) (h:∀i j,height (A i j)≤B) (k j:J):
    height (A.adjugate k j) ≤ Fintype.card J*(Fintype.card J*(Fintype.card J*B)):=by
  rw [adjugate_apply]
  refine determinant (B:=B) (A.updateRow j (Pi.single k 1)) ?_
  intro i l
  by_cases e:i=j
  · rw [e,updateRow_self]
    by_cases z:l=k
    · rw [z,Pi.single_eq_same,unit_cost];omega
    rw [Pi.single_eq_of_ne z,zero_cost];omega
  rw [updateRow_ne e]
  exact h _ _

def solveFee (n B C:ℕ):=n*(n*(n*B))+n*(n*(n*(n*B))+C)

theorem square_solve (A:Matrix J J F) (h:∀i j,height (A i j)≤B)
    (inj:Function.Injective A.mulVec) {C:ℕ}
    (v:P→J→F) (low:∀i,mass P (fun p=>(A *ᵥ v p) i) ≤ C):
    ∀j,mass P (fun p=>v p j) ≤ solveFee (Fintype.card J) B C:=by
  have k:A.det≠0:=by
    rw [←isUnit_iff_ne_zero,←isUnit_iff_isUnit_det,←mulVec_injective_iff_isUnit]
    exact inj
  intro j
  let b:=fun i p=>(A *ᵥ v p) i
  have e:(fun p=>v p j)=A.det⁻¹ • ∑i:J,A.adjugate j i • b i:=by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    change v p j=A.det⁻¹*(A.adjugate *ᵥ (A *ᵥ v p)) j
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
      inv_mul_cancel_left₀ k]
  rw [e]
  apply (mass_smul _ _).trans
  apply Nat.add_le_add ((inv_cost _).trans (determinant A h))
  simpa only [card_univ] using mass_sum (s:=univ) (fun i=>A.adjugate j i • b i)
    (fun i _=>(mass_smul _ _).trans (Nat.add_le_add (cofactors A h j i) (low i)))

#print axioms square_solve
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {y:P→F} {a:F} {I J :Type} [Fintype J] {v:J→P→F}

open Matrix
variable [Fintype I] {C:ℕ}

theorem sparse_solve (Q:I→J→F)
    (h:∀i j,height (Q i j)≤B)
    (inj:∀w:J→F,(∀i,probe (Q i) w=0)→w=0)
    (v:P→J→F) (low:∀i,mass P (fun p=>probe (Q i) (v p)) ≤ C):
    ∀j,mass P (fun p=>v p j) ≤ solveFee (Fintype.card J) B C:=by
  obtain ⟨S,a⟩:=pivots (fun i=>probe (Q i)) (fun w l=>inj w (fun i=>l i (mem_univ _)))
  have d:Fintype.card J=Fintype.card S:=by rw [Fintype.card_coe,a.size,finrank_pi]
  let e:=Fintype.equivOfCardEq d
  let A:Matrix J J F:=Matrix.of (fun i=>Q (e i).val)
  have eq (w:J→F) (i:J):(A *ᵥ w) i=probe (Q (e i).val) w:=(probe_at _ _).symm
  have l:Function.Injective A.mulVec:=by
    intro x y q
    apply sub_eq_zero.mp
    apply a.detect
    intro i hi
    obtain ⟨t,z⟩:=e.surjective (⟨i,hi⟩:S)
    have w:=congrFun q t
    rw [eq,eq,z] at w
    rw [map_sub]
    exact sub_eq_zero.mpr w
  exact square_solve A (fun i=>h (e i).val) l v
    (fun i=>by simp only [eq];exact low (e i).val)

#print axioms sparse_solve
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}
variable {R:ℕ} {q:α→Fin 2→J→F} {u:β→J→F}


def traceEdge (s:ι→Finset α) (c:ι→α→Fin 2→F) (g:ι→β→F) (q:α→Fin 2→J→F)
    (u:β→J→F) (e:ι): J→F:=
  (∑i∈s e,(c e i 0 • q i 0+c e i 1 • q i 1)) + ∑j,g e j • u j

def traceLock (G:(α × Fin 2)→β→F) (q:α→Fin 2→J→F)
    (u:β→J→F) (i:α×Fin 2) : J→F:=
  q i.1 i.2 + ∑j,G i j • u j

theorem commute (w y:J→F):probe w y=probe y w:=by
  rw [probe_at,probe_at]
  exact sum_congr rfl fun _ _=>mul_comm .. 

theorem edge_at (e:ι) (t:J→F):
    probe (traceEdge s c g q u e) t=edge s c g (fun i j=>probe (q i j) t) (fun j=>probe (u j) t) e:=by
  rw [commute,traceEdge]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,edge,A1.row]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    rw [commute t,commute t,mul_comm (c e i 0),mul_comm (c e i 1)]
  apply sum_congr rfl
  intro j _
  rw [commute t]

theorem lock_at (i:α×Fin 2) (t:J→F):
    probe (traceLock G q u i) t=lock G (fun i j=>probe (q i j) t) (fun j=>probe (u j) t) i:=by
  rw [commute,traceLock]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,lock]
  apply congrArg₂ (· + ·) (commute ..)
  apply sum_congr rfl
  intro j _
  rw [commute t]

#print axioms edge_at
#print axioms lock_at
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}
variable {R:ℕ} {q:α→Fin 2→J→F} {u:β→J→F}


def outFee (w B R:ℕ) := 6*(B+R) + w*(B+R)

theorem edge_reduced (mat:FixedMatrix V H s c g W G D B)
    (a:∀i∈V,∀j,Repr v (fun p=>f p i j) (q i j) R)
    (b:∀j,Repr v (fun p=>z p j) (u j) R)
    (e:ι) (he:e∈H):
    Repr v (fun p=>edge s c g (f p) (z p) e) (traceEdge s c g q u e)
      (outFee (Fintype.card β) B R):=by
  have l:=Repr.list (s e) (x:=fun i=>c e i 0 • (fun p=>f p i 0)+c e i 1 • (fun p=>f p i 1))
      (q:=fun i=>c e i 0 • q i 0+c e i 1 • q i 1)
      (fun i hi=>((a i (mat.design.inc _ he hi) 0).times (mat.low e he i hi 0)).plus
        ((a i (mat.design.inc _ he hi) 1).times (mat.low e he i hi 1)))
  have h:=Repr.list univ (x:=fun j=>g e j • (fun p=>z p j)) (q:=fun j=>g e j • u j)
    (fun j _=>(b j).times (mat.aux e he j))
  rw [card_univ] at h
  have r:=(l.plus h).enlarge (C:=outFee (Fintype.card β) B R) (by
    unfold outFee
    have t:=Nat.mul_le_mul_right (B+R) (mat.design.triple e he)
    linarith only [t])
  unfold traceEdge
  convert r using 1
  funext p
  simp only [edge,A1.row,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply congrArg (· + _)
  exact sum_congr rfl fun i _=>congrArg₂ (· + ·) (mul_comm ..) (mul_comm ..)

theorem lock_reduced (mat:FixedMatrix V H s c g W G D B)
    (a:∀i∈V,∀j,Repr v (fun p=>f p i j) (q i j) R)
    (b:∀j,Repr v (fun p=>z p j) (u j) R)
    (k:α×Fin 2) (hk:k∈W):
    Repr v (fun p=>lock G (f p) (z p) k) (traceLock G q u k)
      (outFee (Fintype.card β) B R):=by
  have h:=Repr.list univ (x:=fun j=>G k j • (fun p=>z p j)) (q:=fun j=>G k j • u j)
    (fun j _=>(b j).times (mat.pinAux k hk j))
  rw [card_univ] at h
  have r:=((a _ (mat.pins _ hk) k.2).plus h).enlarge
    (C:=outFee (Fintype.card β) B R) (by unfold outFee;omega)
  unfold traceLock
  convert r using 1
  funext p
  simp only [lock,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms edge_reduced
#print axioms lock_reduced
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}
variable {R:ℕ} {q:α→Fin 2→J→F} {u:β→J→F}


def rowFee (n w B R:ℕ):=solveFee n (outFee w B R) (256*B+outFee w B R)

theorem row_solver (mat:FixedMatrix V H s c g W G D B)
    (out:∀e∈H,Covered P (fun p=>edge s c g (f p) (z p) e) B)
    (pin:∀i∈W,Covered P (fun p=>lock G (f p) (z p) i) B)
    (a:∀i∈V,∀j,Repr v (fun p=>f p i j) (q i j) R)
    (b:∀j,Repr v (fun p=>z p j) (u j) R)
    (inj:∀t:J→F,(∀i∈V,∀j,probe (q i j) t=0)→(∀j,probe (u j) t=0)→t=0):
    ∀j,mass P (v j) ≤ rowFee (Fintype.card J) (Fintype.card β) B R:=by
  let I:=↥H ⊕ ↥W
  let Q:I→J→F:=Sum.elim (fun e=>traceEdge s c g q u e.val) (fun i=>traceLock G q u i.val)
  have cap (i:I): ∀j,height (Q i j) ≤ outFee (Fintype.card β) B R:=by
    cases i with
    | inl e=>exact (edge_reduced mat a b _ e.property).low
    | inr k=>exact (lock_reduced mat a b _ k.property).low
  have k (t:J→F) (m:∀i,probe (Q i) t=0):t=0:=by
    let X:=fun i j=>probe (q i j) t
    let Z:=fun j=>probe (u j) t
    have e (i) (hi:i∈H):edge s c g X Z i=0:=
      (edge_at _ _).symm.trans (m (.inl ⟨i,hi⟩))
    have h (i) (hi:i∈W):lock G X Z i=0:=
      (lock_at _ _).symm.trans (m (.inr ⟨i,hi⟩))
    obtain ⟨x,r⟩:=mat.unique X Z e h
    exact inj _ x (fun j=>congrFun r j)
  have l (i:I):mass P (fun p=>probe (Q i) (fun j=>v j p)) ≤ 256*B+outFee (Fintype.card β) B R:=by
    cases i with
    | inl e=>exact (edge_reduced mat a b _ e.property).output (out _ e.property)
    | inr k=>exact (lock_reduced mat a b _ k.property).output (pin _ k.property)
  exact sparse_solve Q cap k (fun p j=>v j p) l

#print axioms row_solver
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 180000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}
variable {R:ℕ} {q:α→Fin 2→J→F} {u:β→J→F}



private theorem times_cost {a b t s X B:ℕ}
    (ha:a≤X^s) (hb:b≤X^t*B) : a*b≤X^(s+t)*B:=by
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul ha hb

private theorem add_cost {X a b m B:ℕ} (x:3≤X) (j:a≤X^m*B) (k:b≤X^m*B):a+b≤X^(m+1)*B:=by
  rw [pow_succ,mul_right_comm]
  exact (Nat.add_le_add j k).trans (by rw [←mul_two];exact Nat.mul_le_mul_left _ (by omega))

private theorem first_cost {D w B X:ℕ} (x:3≤X) (d:D≤X) (b:w≤X):
    length D w ≤ X^7 ∧ 6+w≤ X^7 ∧ 2*labelInvoice D w B ≤ X^25*B:=by
  have c:263≤X^6:=(show 263≤3^6 by decide).trans (Nat.pow_le_pow_left x 6)
  have h:263*X≤X^7:=(Nat.mul_le_mul_right _ c).trans_eq (pow_succ X 6).symm
  have f:length D w ≤ X^7:=le_trans (by unfold length;omega) h
  have g:6+w+256 ≤ X^7:=le_trans (by omega) h
  refine ⟨f,by omega,?_⟩
  have l:6144≤X^9:=(show 6144≤3^9 by decide).trans (Nat.pow_le_pow_left x 9)
  calc
    2*labelInvoice D w B = 6144*length D w*D^2*(6+w+256)*B:=by unfold labelInvoice;ring
    _ ≤ X^9*X^7*X^2*X^7*B:=Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul l f) (Nat.pow_le_pow_left d 2)) g)
    _ = X^25*B:=by rw [←pow_add,←pow_add,←pow_add]

private theorem last_cost {X n w B R:ℕ} (x:3≤X)
    (e:n≤X^7) (g:6+w≤X^7) (t:R≤X^25*B):
    R+n*(R+rowFee n w B R) ≤ X^100*B:=by
  have mono (s t:ℕ) (l:s≤t):X^s*B≤X^t*B:=Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right ((show 1≤3 by decide).trans x) l)
  have v:outFee w B R ≤ X^33*B:=by
    have l:=add_cost x (show B≤X^25*B by simpa only [pow_zero,one_mul] using mono 0 25 (by decide)) t
    unfold outFee
    rw [←add_mul]
    exact times_cost g l
  have c:256≤X^33:=(show 256≤3^33 by decide).trans (Nat.pow_le_pow_left x 33)
  have o:=add_cost x (Nat.mul_le_mul_right B c) v
  have y:n*(n*(n*outFee w B R)) ≤ X^54*B:=times_cost e (times_cost e (times_cost e v))
  have l:=add_cost x y (o.trans (mono 34 54 (by decide)))
  have h:rowFee n w B R ≤ X^63*B:=
    add_cost x (y.trans (mono 54 62 (by decide))) (times_cost e l)
  have j:=add_cost x (t.trans (mono 25 63 (by decide))) h
  have k:n*(R+rowFee n w B R) ≤ X^71*B:=times_cost e j
  exact (add_cost x (t.trans (mono 25 71 (by decide))) k).trans (mono 72 100 (by decide))

theorem total_fee {D w B n:ℕ} (p:0<D) (a:n≤length D w):
    let R:=2*labelInvoice D w B
    R+n*(R+rowFee n w B R) ≤ (D+w+2)^100*B:=by
  have x:3≤D+w+2:=by omega
  obtain ⟨l,g,r⟩:=first_cost (B:=B) (D:=D) (w:=w) x (by omega) (by omega)
  exact last_cost x (a.trans l) g r

#print axioms total_fee
end Places7
end Panel5.Block7

/- Local pole bounds on the public rescaled principal divisor system. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000

namespace Places7
open A0 A1 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false

variable {P:Finset (Spot F)} {E:Allow F} {x:P→F} {B L M:ℕ}
variable {I J α ι β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq α]
    {U:Submodule ℂ (I→F)} {A:Finset F} {r N:ℕ} {v:J→P→F}
    {V:Finset α} {H:Finset ι} {s:ι→Finset α}
    {c:ι→α→Fin 2→F} {g:ι→β→F} {W:Finset (α × Fin 2)} {G:(α × Fin 2)→β→F}
    {D:ℕ} {f:P→α→Fin 2→F} {z:P→β→F}
variable {R:ℕ} {q:α→Fin 2→J→F} {u:β→J→F}


theorem inverse (mat:FixedMatrix V H s c g W G D B)
    (out:∀e∈H,Covered P (fun p=>edge s c g (f p) (z p) e) B)
    (pin:∀i∈W,Covered P (fun p=>lock G (f p) (z p) i) B)
    (base:∃u:F,0<height u ∧ height u≤B):
    (∀i∈V,∀j,mass P (fun p=>f p i j)≤(D+Fintype.card β+2)^100*B) ∧
      ∀j,mass P (fun p=>z p j)≤(D+Fintype.card β+2)^100*B:=by
  let w:=Fintype.card β
  let R:=2*labelInvoice D w B
  let x:=coordinates V f z
  have n (S:Finset (Label V β)) (l:S.card=length D w):¬ Free (part x S) (labelInvoice D w B):=
    forbidden mat out base (fun j:S=>j.val) ((Fintype.card_coe S).trans l)
  obtain ⟨S,Q,l,r,inj⟩:=basis x n
  let v:=part x S
  let q:α→Fin 2→S→F:=fun i j=>if h:i∈V then Q (.inl (⟨i,h⟩,j)) else 0
  let u:β→S→F:=fun j=>Q (.inr j)
  have a (i) (hi:i∈V) (j):Repr v (fun p=>f p i j) (q i j) R:=by
    unfold q
    rw [dif_pos hi]
    exact r (.inl (⟨i,hi⟩,j))
  have b (j):Repr v (fun p=>z p j) (u j) R:=r (.inr j)
  have e (t:S→F) (y:∀i∈V,∀j,probe (q i j) t=0) (k:∀j,probe (u j) t=0):t=0:=by
    apply inj
    rintro (⟨i,j⟩|j)
    · simpa only [q,dif_pos i.property] using y _ i.property j
    exact k j
  have price:=row_solver mat out pin a b e
  have total:=total_fee (B:=B) mat.design.pos ((Fintype.card_coe S).le.trans l)
  exact ⟨fun i hi j=>((a i hi j).apply price).trans total,
    fun j=>((b j).apply price).trans total⟩

theorem local_inverse : LocalInverse:=by
  intro F _ _ _ _ _ α ι β _ _ V H s c g W G D B mat base P f z out pin
  exact inverse mat out pin base

#print axioms local_inverse
end Places7
end Panel5.Block7

end
end
end
end
end
end
end
end
end
end
end
end
end
/- End of Extract7Inverse -/

/- Start of QE7JetQuantify -/
section

/-! Expose six new free scalar coordinates and remove them by six projections. All three paired coordinates refer to the same jet. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
abbrev wide (A : Type) := room (room (room A))
def stem (a : wide A) := root (root (root a))
def current (a : wide A) : Jet ℂ := ⟨port (root (root a)),port (root a),port a⟩
abbrev joined (B : QE7.Law A) := B.more.more.more.more.more.more

lemma Clear.lift {p : A → Jet ℂ} (a : Clear B p) :
    Clear (joined B) (fun j => p (stem j)) := a.up.up.up
lemma clear_current (B : QE7.Law A) : Clear (joined B) current :=
  ⟨(Plain.fresh B).up.up,(Plain.fresh B.more.more).up,Plain.fresh _⟩

def jetCost (d : ℕ) := pointCost (pointCost (pointCost d))
lemma jet_ex (p : A → Jet ℂ → Prop)
    (h : Form (joined B) d (fun a => p (stem a) (current a))) :
    Form B (jetCost d) (fun j => ∃ Q, p j Q) := by
  have f := point_ex (B:=B) (fun a x => ∃ v w, p a ⟨x,v,w⟩)
    (point_ex (B:=B.more.more) (fun a v => ∃ w, p (root a) ⟨port a,v,w⟩)
      (point_ex (B:=B.more.more.more.more)
        (fun a w => p (root (root a)) ⟨port (root a),port a,w⟩) h))
  apply f.congr
  intro j
  exact ⟨fun ⟨x,v,w,t⟩ => ⟨⟨x,v,w⟩,t⟩,fun ⟨Q,t⟩ => ⟨Q.x,Q.v,Q.w,t⟩⟩

def pairCost := times 2 2
lemma pin {p q : A → Pt ℂ} (a : Plain B p) (b : Plain B q) :
    Form B pairCost (fun j => p j = q j) :=
  ((equation a.1 b.1).inter (equation a.2 b.2)).congr
    fun _ => ⟨fun u => Prod.ext u.1 u.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
#print axioms jet_ex
end Charges
end QE7
end

end
/- End of QE7JetQuantify -/

/- Start of Vel7BoardForms -/
section



/-! Uniform effective formulas for the literal track, shared column, and
exceptional relations in the public SparseBoard contract. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets T4.Atoms

variable {I A : Type} {V : I → Link ℂ} {B : QE7.Law A} {g : Nat → Nat} {r : Nat}
  {p p' b b' q q' z : A → Pt ℂ}

def trackFormCost (g : Nat → Nat) (r : Nat) : Nat :=
  QE7.pointCost (QE7.times (g (r+2)) (g (r+2)))
def shareFormCost (g : Nat → Nat) (r : Nat) : Nat :=
  QE7.pointCost (QE7.times (trackFormCost g (r+2)) (trackFormCost g (r+2)))
def firstLargeFormCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointHigh (g (r+2))
def highFormCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointHigh (shareFormCost g (r+2))
def thickFormCost (g : Nat → Nat) (r : Nat) : Nat := broadCost (shareFormCost g (r+2))
def projectedFormCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointCost (thickFormCost g (r+2))

open QE7 in
theorem board_track_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B p) (a' : Plain B p') (u : Plain B q) (u' : Plain B q') :
    Form B (trackFormCost g r) (fun x => track (V i) (p x) (p' x) (q x) (q' x)) := by
  let t := Plain.fresh B
  exact point_ex _
    ((f i _ ctx.pair _ _ _ a.up u.up t).inter (f i _ ctx.pair _ _ _ a'.up u'.up t))

open QE7 in
theorem board_share_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B p) (a' : Plain B p') (u : Plain B b) (u' : Plain B b') (w : Plain B q') :
    Form B (shareFormCost g r) (fun x => share (V i) (p x) (p' x) (b x) (b' x) (q' x)) := by
  let t := Plain.fresh B
  exact point_ex _ ((board_track_form f i ctx.pair a.up a'.up t w.up).inter
    (board_track_form f i ctx.pair u.up u'.up t w.up))

open QE7 in
theorem board_first_large_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B q) (z : Plain B q') :
    Form B (firstLargeFormCost g r) (fun x => firstLarge (V i) (q x) (q' x)) := by
  let t := Plain.fresh B
  have swap : Plain B.more.more (fun x => (port x).swap) := ⟨t.2,t.1⟩
  have v := point_test (fun x t => V i t (q x) (q' x))
    (f i _ ctx.pair _ _ _ t a.up z.up) (f i _ ctx.pair _ _ _ swap a.up z.up)
  exact v.1.congr (fun _ => unlimited_iff.symm)

open QE7 in
theorem board_high_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B p) (a' : Plain B p') (u : Plain B b) (u' : Plain B b') :
    Form B (highFormCost g r) (fun x => high (V i) (p x) (p' x) (b x) (b' x)) ∧
    ∀ x, ¬high (V i) (p x) (p' x) (b x) (b' x) →
      AtMost (share (V i) (p x) (p' x) (b x) (b' x)) (pointCap (shareFormCost g (r+2))) := by
  let t := Plain.fresh B
  have swap : Plain B.more.more (fun x => (port x).swap) := ⟨t.2,t.1⟩
  have v := point_test (fun x => share (V i) (p x) (p' x) (b x) (b' x))
    (board_share_form f i ctx.pair a.up a'.up u.up u'.up t)
    (board_share_form f i ctx.pair a.up a'.up u.up u'.up swap)
  exact ⟨v.1.congr (fun _ => unlimited_iff.symm),fun x hx =>
    (v.2 x (fun a => hx (unlimited_iff.mpr a))).publicCap⟩

open QE7 in
theorem board_thick_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B p) (a' : Plain B p') (u : Plain B b) (u' : Plain B b') :
    Form B (thickFormCost g r) (fun x => thick (V i) (p x) (p' x) (b x) (b' x)) :=
  broad_form _ (board_share_form f i ctx.pair a.up a'.up u.up u'.up (Plain.fresh B))

open QE7 in
theorem board_projected_form (f : TameLink V g) (i : I) (ctx : Tame B r)
    (a : Plain B p) (a' : Plain B p') (u' : Plain B b') :
    Form B (projectedFormCost g r) (fun x => Packets.projected (V i) (p x) (p' x) (b' x)) :=
  point_ex _ (board_thick_form f i ctx.pair a.up a'.up (Plain.fresh B) u'.up)

open QE7 in
theorem bounded_from_tame (f : TameLink V g)
    (right : ∀ i a q, Small (V i a q)) (middle : ∀ i a z, Small (fun q => V i a q z))
    (left : ∀ i q z, Small (fun a => V i a q z)) : ∀ i, Bounded (V i) (pointCap (g 2)) := by
  let T := trivialLaw.more.more
  let ctx := tame_unit.pair
  let t := Plain.fresh trivialLaw
  have swapped : Plain T (fun x => (port x).swap) := ⟨t.2,t.1⟩
  have finite (R : Pt ℂ → Prop) (small : Small R)
      (f : Form T (g 2) (fun x => R (port x))) (f' : Form T (g 2) (fun x => R (port x).swap)) :
      AtMost R (pointCap (g 2)) :=
    ((point_test (fun _ => R) f f').2 () (fun vast => small.avoid (unlimited_iff.mpr vast))).publicCap
  intro i
  refine ⟨?_,?_,?_⟩
  · intro a q
    exact finite _ (right i a q)
      (f i _ ctx _ _ _ (Plain.fix T a) (Plain.fix T q) t)
      (f i _ ctx _ _ _ (Plain.fix T a) (Plain.fix T q) swapped)
  · intro a z
    exact finite _ (middle i a z)
      (f i _ ctx _ _ _ (Plain.fix T a) t (Plain.fix T z))
      (f i _ ctx _ _ _ (Plain.fix T a) swapped (Plain.fix T z))
  · intro q z
    exact finite _ (left i q z)
      (f i _ ctx _ _ _ t (Plain.fix T q) (Plain.fix T z))
      (f i _ ctx _ _ _ swapped (Plain.fix T q) (Plain.fix T z))

open QE7 in
theorem track_form_cost_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) (r : Nat) :
    Growth (fun d => trackFormCost (g d) r) := ((h (r+2)).timesG (h (r+2))).point

open QE7 in
theorem share_form_cost_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) (r : Nat) :
    Growth (fun d => shareFormCost (g d) r) :=
  ((track_form_cost_growth h (r+2)).timesG (track_form_cost_growth h (r+2))).point

#print axioms board_track_form
#print axioms board_projected_form
#print axioms bounded_from_tame
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7BoardForms -/

/- Start of Vel7Dark -/
section


/-! Complexity of the exact dark-center locus. The tagged rigid motions
are a finite family of cardinality at most the scalar root-count bound. -/
open Finset
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets Chords.T3Fiber Cutting Packets T4.Atoms

variable {I A : Type} {U : Law I ℂ} {B : QE7.Law A}
  {g : Nat → Nat} {r d : Nat}

open QE7 in
private theorem rigid_velocity_plain (V : Rigid ℂ) {c : A → Pt ℂ} (hc : Plain B c) :
    Plain B (fun a => V.vel (c a)) := by
  have a := B.mul (B.const 0 V.l) hc.1
  have b := B.mul (B.const 0 V.l) hc.2
  exact ⟨B.add (B.const 1 _) a,B.sub (B.const 1 _) b⟩

open QE7 in
private theorem point_eq_form {v w : A → Pt ℂ} (hv : Plain B v) (hw : Plain B w) :
    Form B 8 (fun a => v a = w a) := by
  have a := B.eq_zero (B.sub hv.1 hw.1)
  have b := B.eq_zero (B.sub hv.2 hw.2)
  exact (a.inter b).congr fun a => by rw [sub_eq_zero,sub_eq_zero,Prod.ext_iff]

open QE7 in
theorem tag_match_form {c w : A → Pt ℂ} {k : Nat} (i : I) (hc : Plain B c) (hw : Plain B w)
    (cap : AtMost (tag U i) k) :
    Form B (branch k 8) (fun a => ∃ V, tag U i V ∧ w a = V.vel (c a)) := by
  obtain ⟨code,inj⟩ := cap
  let T := {V : Rigid ℂ // tag U i V}
  let _ : Fintype T := Fintype.ofInjective code inj
  have card : Fintype.card T ≤ k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code inj
  have all := Form.some (B:=B) (d:=8) (e:=k) (univ : Finset T)
    (by simpa only [card_univ] using card) (fun (V : T) a => w a = V.val.vel (c a))
    (fun V _ => point_eq_form hw (rigid_velocity_plain V.val hc))
  refine all.congr fun _ => ?_
  exact ⟨fun ⟨V,_,eq⟩ => ⟨V.val,V.property,eq⟩,fun ⟨V,h,eq⟩ => ⟨⟨V,h⟩,mem_univ _,eq⟩⟩

def darkFormCost (g : Nat → Nat) (k r : Nat) : Nat :=
  QE7.pointCost (QE7.times (g (r+2)) (QE7.negCost (r+2) (QE7.branch k 8)))

def darkPrice (g : Nat → Nat) (k : Nat) : Nat := darkFormCost g k 2*darkFormCost g k 2

open QE7 in
theorem dark_form (primes : PrimeForm U g) (i : I) (ctx : Tame B r)
    {c : A → Pt ℂ} (hc : Plain B c) {k : Nat} (tags : AtMost (tag U i) k) :
    Form B (darkFormCost g k r) (fun a => dark U i (c a)) := by
  let p := Plain.fresh B
  have prime := primes i B.more.more ctx.pair _ _ hc.up p
  have no_tag := (tag_match_form i hc.up p tags).neg ctx.pair
  exact point_ex _ (prime.inter no_tag)

open QE7 in
theorem dark_cover (cl : Closed ℂ) (big : Large ℂ) (primes : PrimeForm U g) {k : Nat}
    (tags : ∀ i, AtMost (tag U i) k) :
    ∀ i, Within (dark U i) (darkPrice g k) := by
  obtain ⟨m,cover⟩ := dark.within U cl big
  intro i
  apply (dark_form primes i tame_plane Plain.input (tags i)).cover
  intro n f df nf
  obtain ⟨c,dc,nc,on⟩ := cover i
  obtain ⟨z,nz⟩ := open_meet df dc nf nc
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  exact ⟨z,a,fun e => b (on z e)⟩

open QE7 in
theorem dark_price_growth {g : Nat → Nat → Nat} {k : Nat → Nat}
    (hf : ∀ r, Growth (fun d => g d r)) (hk : Growth k) :
    Growth (fun d => darkPrice (g d) (k d)) := by
  have tag := hk.branchG (Growth.const 8)
  have inner := ((hf 4).timesG (tag.neg 4)).point
  exact inner.mul inner

#print axioms tag_match_form
#print axioms dark_cover
#print axioms dark_price_growth
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Dark -/

/- Start of Vel7Rare -/
section


/-! Uniform scalar exceptional sets for the three actual rare predicates. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets Chords.T3Fiber Cutting Packets T4.Atoms

variable {I A : Type} {G : I → Jet ℂ → Prop} {L R' : Laws I ℂ}
  {B : QE7.Law A} {g : Nat → Nat} {r : Nat}

def jetValueCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointCost (g (r+2))
def liveCost (g : Nat → Nat) (r : Nat) : Nat := QE7.pointHigh (jetValueCost g (r+2))
def heavyCost (g : Nat → Nat) (r : Nat) : Nat := broadCost (jetValueCost g (r+2))
def rareAxisCost (g : Nat → Nat) (r : Nat) : Nat := QE7.fiberCost (liveCost g (r+1))
def rareExtraCost (g : Nat → Nat) (r : Nat) : Nat :=
  let miss := QE7.negCost (r+1) (rareAxisCost g (r+1))
  QE7.projectCost (QE7.times (heavyCost g (r+1))
    (QE7.times miss (QE7.times miss (liveCost g (r+1)))))

def rarePrice (g : Nat → Nat) : Nat :=
  rareAxisCost g 1*rareAxisCost g 1+
    (rareAxisCost g 1*rareAxisCost g 1+rareExtraCost g 1*rareExtraCost g 1)

open QE7 in
theorem jet_value_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x v : A → Pt ℂ} (hx : Plain B x) (hv : Plain B v) :
    Form B (jetValueCost g r) (fun a => jetV G i (x a) (v a)) :=
  point_ex _ (jets i _ ctx.pair _ _ _ hx.up hv.up (Plain.fresh B))

open QE7 in
theorem live_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x : A → Pt ℂ} (hx : Plain B x) :
    Form B (liveCost g r) (fun a => live G i (x a)) := by
  have z : Plain B.more.more (fun a => (port a).swap) :=
    ⟨(Plain.fresh B).2,(Plain.fresh B).1⟩
  have p := point_test (fun a => jetV G i (x a))
    (jet_value_form jets i ctx.pair hx.up (Plain.fresh B))
    (jet_value_form jets i ctx.pair hx.up z)
  exact p.1.congr fun a => (unlimited_iff (p:=jetV G i (x a))).symm

open QE7 in
theorem heavy_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x : A → Pt ℂ} (hx : Plain B x) :
    Form B (heavyCost g r) (fun a => heavyV G i (x a)) :=
  broad_form _ (jet_value_form jets i ctx.pair hx.up (Plain.fresh B))

open QE7 in
theorem rare_vert_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x : A → ℂ} (hx : B.ok 1 x) :
    Form B (rareAxisCost g r) (fun a => vert G i (x a)) := by
  have h : Plain B.more (fun a => (x a.1,a.2)) := ⟨B.old hx,B.last⟩
  exact (live_form jets i ctx.more h).classify.1.congr (fun _ => unlimited_iff.symm)

open QE7 in
theorem rare_horiz_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x : A → ℂ} (hx : B.ok 1 x) :
    Form B (rareAxisCost g r) (fun a => horiz G i (x a)) := by
  have h : Plain B.more (fun a => (a.2,x a.1)) := ⟨B.last,B.old hx⟩
  exact (live_form jets i ctx.more h).classify.1.congr (fun _ => unlimited_iff.symm)

open QE7 in
theorem rare_extra_form (jets : JetForm G g) (i : I) (ctx : Tame B r)
    {x : A → ℂ} (hx : B.ok 1 x) :
    Form B (rareExtraCost g r) (fun a => extra G i (x a)) := by
  have h : Plain B.more (fun a => (x a.1,a.2)) := ⟨B.old hx,B.last⟩
  have v := (rare_vert_form jets i ctx.more (B.old hx)).neg ctx.more
  have w := (rare_horiz_form jets i ctx.more B.last).neg ctx.more
  have z := (heavy_form jets i ctx.more h).inter
    (v.inter (w.inter (live_form jets i ctx.more h)))
  exact z.project

open QE7 in
private theorem finite_axis_from_form {p : ℂ → Prop} {c : Nat}
    (form : Form trivialLaw.more c (fun a => p a.2)) (finite : ¬ T4.unlimited p) :
    AtMost p (c*c) :=
  (form.classify.2 () fun h => finite (unlimited_iff.mpr h)).publicCap

open QE7 in
theorem rare_caps (cl : Closed ℂ) (big : Large ℂ)
    (jets : JetForm (useful L R') g) : RareCaps L R' (rarePrice g) := by
  obtain ⟨a,b,c,finite⟩ := (useful.form L R' cl big.infinite).bounds cl big
    (useful.limited L R' cl big.infinite)
  intro i
  obtain ⟨hv,hh,he⟩ := finite i
  refine ⟨_,_,_,le_rfl,?_⟩
  have ctx := tame_unit.more
  exact ⟨finite_axis_from_form (rare_vert_form jets i ctx trivialLaw.last) (fun h => h _ hv),
    finite_axis_from_form (rare_horiz_form jets i ctx trivialLaw.last) (fun h => h _ hh),
    finite_axis_from_form (rare_extra_form jets i ctx trivialLaw.last) (fun h => h _ he)⟩

open QE7 in
theorem rare_price_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) :
    Growth (fun d => rarePrice (g d)) := by
  have jet (r : Nat) : Growth (fun d => jetValueCost (g d) r) := (h (r+2)).point
  have live (r : Nat) : Growth (fun d => liveCost (g d) r) := (jet (r+2)).high
  have heavy (r : Nat) : Growth (fun d => heavyCost (g d) r) := broad_cost_growth (jet (r+2))
  have axis (r : Nat) : Growth (fun d => rareAxisCost (g d) r) := (live (r+1)).fiber
  have extra (r : Nat) : Growth (fun d => rareExtraCost (g d) r) := by
    have neg := (axis (r+1)).neg (r+1)
    exact ((heavy (r+1)).timesG (neg.timesG (neg.timesG (live (r+1))))).project
  exact ((axis 1).mul (axis 1)).add (((axis 1).mul (axis 1)).add ((extra 1).mul (extra 1)))

#print axioms rare_extra_form
#print axioms rare_caps
#print axioms rare_price_growth
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Rare -/

/- Start of Local7Base -/
section



/-! Select one threshold simultaneously for all sites. Sum over vertices first so that the number of sites cancels. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

def coreCost (D pins columns K B : ℕ) :=
  (100*D+pins)*80*B + 2*(20*D)*invoice D columns (corePay K) B

lemma base_threshold (inv : LocalInverse)
    (m : FixedMatrix V H s c g W G D B) (r : Prices P V H s c W u v D B K)
    (sol : SolvesOnStars P V H s c u v)
    (b : ∃ y : F, 0 < height y ∧ height y ≤ B) :
    ∃ a : P → ℕ, (∑ p, a p) ≤ coreCost D W.card (Fintype.card β) K B ∧
      ∀ p h, a p ≤ h → FloorAt V W (u p) D h ∧
        CoreBound p.val V H s c W (u p) (v p) h (K+3) := by
  have n := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 8) m.design.pos) m.big
  obtain ⟨a,low,fl⟩ := initial_floor r n
  let bad := fun (p : P) (h : ℕ) => ¬CoreBound p.val V H s c W (u p) (v p) h (K+3)
  let cost := 2*(20*D)*invoice D (Fintype.card β) (corePay K) B
  have pay (w : P → ℕ) :
      (∑ p, if a p ≤ w p ∧ bad p (w p) then w p + 1 else 0) ≤ cost := by
    let f := fun p => if a p ≤ w p ∧ bad p (w p) then w p + 1 else 0
    have get (p : P) : ∃ x : α → Fin 2 → F,
        (∀ e ∈ H, poleAt p.val (edge s c g x 0 e) ≤ corePay K * edgePrice s u v p e) ∧
        (∀ i ∈ W, poleAt p.val (lock G x 0 i) ≤ 0) ∧
        V.card * f p ≤ 20 * D * ∑ i ∈ V, ∑ j, poleAt p.val (x i j) := by
      by_cases q : a p ≤ w p ∧ bad p (w p)
      · obtain ⟨x,rows,pins,active⟩ := base_failure m.design m.tri r sol p (fl p _ q.1) q.2
        refine ⟨x,?_,?_,?_⟩
        · simpa only [edge,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,baseRow] using rows
        · simpa only [lock,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] using pins
        simpa only [f,if_pos q] using charge_crowd active
      refine ⟨0,?_,?_,?_⟩ <;> simp [edge,lock,row,f,q]
    choose x rows pins charge using get
    exact sum_charge n (apply_local inv m r b (C:=corePay K) (by unfold corePay; omega)
      x (fun _ => 0) rows pins).1 charge
  obtain ⟨z,above,cap,ok⟩ := outside_threshold bad a pay
  exact ⟨z,cap.trans (Nat.add_le_add_right low _),fun p h h' =>
    ⟨fl p _ ((above p).trans h'),not_not.mp (ok p h h')⟩⟩
#print axioms base_threshold
end Panel5.Block7.Places7
end

end
/- End of Local7Base -/

/- Start of Local7ExtraFailure -/
section

/-! A failed global-column test can be normalized using the biggest global input. Inside the core the old inverse controls the site inputs, so the missing rows have the same finite row charge. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

def extraPay (L T K : ℕ) := L+2+T+K

lemma extra_failure (d : Data V H s D) (tri : ∀ e ∈ H, 3 ≤ (s e).card)
    (r : Prices P V H s c W u v D B K) (p : P) (fl : FloorAt V W (u p) D h)
    (core : CoreBound p.val V H s c W (u p) (v p) h T)
    (gc : ∀ e ∈ H, ∀ j, poleAt p.val (g e j) ≤ L * max h (edgePrice s u v p e))
    (pc : ∀ w ∈ W, ∀ j, poleAt p.val (G w j) ≤ L*h)
    (bad : ¬Tolerant p H s c g W G u v h) :
    ∃ (x : α → Fin 2 → F) (z : β → F),
      (∀ e ∈ H, poleAt p.val (edge s c g x z e) ≤ extraPay L T K * edgePrice s u v p e) ∧
      (∀ w ∈ W, poleAt p.val (lock G x z w) ≤ 0) ∧
      h+1 ≤ ∑ j, poleAt p.val (z j) := by
  have t0 := bad
  unfold Tolerant at t0
  push Not at t0
  obtain ⟨x,z,rows,pins,j,large⟩ := t0
  obtain ⟨i,mi,mx⟩ := exists_max_image univ (fun i => poleAt p.val (z i)) ⟨j,mem_univ _⟩
  have w : 1*h < poleAt p.val (z i) := by
    rw [one_mul]
    exact large.trans_le (mx j (mem_univ _))
  obtain ⟨t,small,high,upper⟩ := scale_failure w
  let y := fun i j => t * x i j
  let b := fun j => t * z j
  have ip : ∀ w ∈ W, poleAt p.val (lock G y b w) ≤ 0 := by
    intro w m
    unfold y b
    rw [scale_lock]
    exact mul_le small.le (pins w m)
  have ir : ∀ e ∈ H, Inside s (u p) (v p) h e → poleAt p.val (edge s c g y b e) ≤ edgePrice s u v p e := by
    intro e m ne
    unfold y b
    rw [scale_edge]
    simpa only [zero_add] using mul_le small.le (rows e m ne)
  let x' := fun i j => if i ∈ V ∧ u p i ≤ h then y i j else 0
  have eq (k : α) (m : k ∈ V) (l : u p k ≤ h) : x' k = y k := by
    funext j
    exact if_pos ⟨m,l⟩
  refine ⟨x',b,?_,?_,?_⟩
  · intro e m
    by_cases k : Inside s (u p) (v p) h e
    · have same : baseRow s c x' e = baseRow s c y e := by
        apply sum_congr rfl
        intro i me
        unfold row
        rw [eq i (d.inc e m me) (k.1 i me)]
      change poleAt _ (baseRow s c x' e + _) ≤ _
      rw [same]
      exact (ir e m k).trans (Nat.le_mul_of_pos_left _ (by unfold extraPay; omega))
    let M := edgePrice s u v p e
    have gt : h < M := lt_of_not_ge (mt (price_inside (s:=s) (u:=u) (v:=v) p e).mp k)
    have glob : ∀ j, poleAt p.val (b j) ≤ 2*M := fun j =>
      scale_bound (mx j (mem_univ _)) ((Nat.zero_le _).trans_lt w) t
        (upper _ gt (edge_price_hit d tri r p e m))
    have edge0 : ∀ l ∈ H, Inside s (u p) (v p) h l →
        poleAt p.val (baseRow s c y l) ≤ L*h + 2*M := by
      intro l ml sub
      refine take_row (z:=b) (f:=g l) ((ir l ml sub).trans (((price_inside p l).mpr sub).trans (by omega))) (fun j => ?_) glob
      exact (gc l ml j).trans (Nat.mul_le_mul_left _ (max_le le_rfl ((price_inside p l).mpr sub)))
    have pin0 : ∀ a ∈ W, poleAt p.val (y a.1 a.2) ≤ L*h + 2*M := fun a ma =>
      take_row (z:=b) (f:=G a) ((ip a ma).trans (Nat.zero_le _)) (pc a ma) glob
    apply add_le
    · apply row_bound (T:=L+2+T) r e m
      intro q mq j
      by_cases uq : u p q ≤ h
      · rw [eq q (d.inc e m mq) uq,add_mul,add_mul]
        exact (core y _ edge0 pin0 q (d.inc e m mq) uq j).trans
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ gt.le) le_rfl)
            (Nat.mul_le_mul_left _ gt.le))
      simp [x',uq]
    apply total_le
    intro j _
    have vj := gc e m j
    rw [max_eq_right gt.le] at vj
    refine (mul_le vj (glob j)).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold extraPay; omega)
  · intro w m
    unfold lock
    rw [eq w.1 (r.mem w m) (fl.1 w m)]
    exact ip w m
  rw [one_mul] at high
  exact (Nat.succ_le_of_lt high).trans (weight (u:=fun j => poleAt p.val (b j)) i)
#print axioms extra_failure
end Panel5.Block7.Places7
end

end
/- End of Local7ExtraFailure -/

/- Start of Chord7JetPair -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

theorem Chart.invert (h : Chart Q p D) :
    ∃ M : (D → K) →ₗ[K] V, ∀ v, Q.J v = 0 → M (fun i : D => p v i.val) = v := by
  have inj : Function.Injective (selected Q p D) := by
    intro u v eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h.sep
    · rw [map_sub,LinearMap.mem_ker.mp u.property,LinearMap.mem_ker.mp v.property,sub_self]
    intro i hi
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun eq ⟨i,hi⟩
  obtain ⟨g,fg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨(LinearMap.ker Q.J).subtype.comp g,fun v hv => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun fg (⟨v,hv⟩ : LinearMap.ker Q.J))

variable {E : Type} [Fintype E] [CharZero K]

def Admitted (Q : Quad K V W) (p : V →ₗ[K] U → K) (v : V) : Prop :=
  ∃ (d : K →+ K) (r : V →+ V) (t : W →+ W), (∀ q : ℚ, d q = 0) ∧ Along Q p d r t v

def Witness (Q : Quad K V W) (p : V →ₗ[K] U → K) (f g : E → V →ₗ[K] K) : Prop :=
  ∀ e, ∃ u v, Admitted Q p u ∧ Admitted Q p v ∧ f e u * g e v ≠ f e v * g e u

variable {f g : E → V →ₗ[K] K}

theorem Witness.propagate (w : Witness Q p f g) (l : Lift Q p D a x s) (hs : 0 < s) :
    Witness (repeated Q p D x s) (repeatProjection p s)
      (fun e => (f e).comp (first s)) (fun e => (g e).comp (first s)) := by
  have up (u : V) (h : Admitted Q p u) :
      ∃ u', Admitted (repeated Q p D x s) (repeatProjection p s) u' ∧ first (K:=K) s u' = u := by
    obtain ⟨d,r,t,k,h⟩ := h
    refine ⟨_,⟨d,_,_,k,h.propagate k l⟩,?_⟩
    change pad (take s (shift r u x)) 0 = u
    rw [take_pad _ hs]
    simp [shift,l.zero]
  intro e
  obtain ⟨u,v,a,b,c⟩ := w e
  obtain ⟨u',au,eu⟩ := up _ a
  obtain ⟨v',av,ev⟩ := up _ b
  exact ⟨u',v',au,av,by simpa only [LinearMap.comp_apply,eu,ev] using c⟩

theorem Witness.pick (w : Witness Q p f g) (h : Chart Q p D) (hk : 2 ≤ k)
    (suc : Full Q p D k) :
    ∃ x y, Produced K U k Q p D x ∧ Produced K U k Q p D y ∧
      ∀ e, f e (x 1) * g e (y 1) ≠ f e (y 1) * g e (x 1) := by
  obtain ⟨M,hm⟩ := h.invert
  have r : ∀ e, ∃ a b, (f e).comp M a * (g e).comp M b ≠ (f e).comp M b * (g e).comp M a := by
    intro e
    obtain ⟨u,v,⟨_,_,_,_,a⟩,⟨_,_,_,_,b⟩,c⟩ := w e
    refine ⟨fun i => p u i.val,fun i => p v i.val,?_⟩
    simpa only [LinearMap.comp_apply,hm u a.base,hm v b.base] using c
  obtain ⟨u,v,det⟩ := rationalPair (fun e => (f e).comp M) (fun e => (g e).comp M) r
  have lift (b : D → ℚ) : ∃ x, Produced K U k Q p D x ∧ M (rational K b) = x 1 := by
    obtain ⟨x,l⟩ := suc (fun i => if hi : i∈D then b ⟨i,hi⟩ else 0)
    obtain ⟨r,u⟩ := l.first hk
    refine ⟨x,.done h l,?_⟩
    have eq : rational K b = fun i : D => p (x 1) i.val := by
      funext i
      simp only [rational,u i.val i.property,dif_pos i.property]
    rw [eq, hm _ r]
  obtain ⟨x,hx,ex⟩ := lift u
  obtain ⟨y,hy,ey⟩ := lift v
  exact ⟨x,y,hx,hy,by simpa only [LinearMap.comp_apply,ex,ey] using det⟩

#print axioms Witness.propagate
#print axioms Witness.pick
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetPair -/

/- Start of Chord7RichFamily -/
section


/-! Reapply the partition to every finite list of distinct support traces.
Parent parameters are pulled back without any injectivity requirement. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

lemma matrix_cap [Fintype A] [Fintype B] (q : A → B → Prop) :
    AtMost (fun x : A × B => q x.1 x.2) (hits q univ) := by
  let p (x : A × B) := q x.1 x.2
  have eq : hits q univ = (univ.filter p).card := by
    rw [card_eq_sum_ones,sum_filter,←univ_product_univ,sum_product]
    apply sum_congr rfl
    intro a _
    rw [row,card_eq_sum_ones,sum_filter]
  rw [eq,← Fintype.card_subtype p]
  exact ⟨Fintype.equivFin _,(Fintype.equivFin _).injective⟩

def display_pull {x : X → Morse7.Room (Fin 12)} {P : X → Z → Prop}
    (v : Display x P d) (u : A → X) :
    Display (x ∘ u) (fun a => P (u a)) d :=
  ⟨v.tests,v.size,v.deg,fun b a a' => v.decide b (u a) (u a')⟩

def chargeA (e d H : ℕ) := coeffA (tariff 12 d) (allowance e) H
def chargeB (e d h : ℕ) := coeffB (tariff 12 d) (allowance e) ((2^h)^12)

variable {g : X → Pt ℂ → ℂ} {x : X → Morse7.Room (Fin 12)} {h : ℕ}

theorem family [Fintype A] [Fintype Z] (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1)) (nb : Fintype.card Z ≤ n)
    (sz : n ≤ 2^h * H^2)
    (deg : ∀ r, Plane e (g r)) (nz : ∀ r, ∃ w, g r w ≠ 0)
    (v : Display x (parents z g) d)
    (q : A → Z → Prop) (dist : Function.Injective q)
    (inT : ∀ a, named z e (parents z g) (q a)) :
    AtMost (fun w : A × Z => q w.1 w.2)
      (Fintype.card A * chargeA e d H + n * chargeB e d h) := by
  choose u sub using fun a => (inT a).2
  obtain ⟨c,split⟩ := Morse7.cut 12 d h A Z _ _ (display_pull v u) (by decide)
  have sup (a : A) := (inT a).1
  have few (a b : A) (ne : a ≠ b) : shared q q a b ≤ allowance e :=
    (on_univ (different cl big inj (sup a) (sup b) (fun h => ne (dist h)))).trans
      (Nat.le_add_left _ _)
  have out := exceptional cl big inj deg nz u q dist sup
  exact (matrix_cap q).increase (price split Nat.one_le_two_pow sz few nb sub out)

#print axioms family
end Chord7.Rich

end
end
/- End of Chord7RichFamily -/

/- Start of Chord7RichProject -/
section



/-! Actual geometric projection data before coefficient selection. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

def ProjectInput (J : X → Y → Z → Prop) (q : Y → Pt ℂ) (r : Z → Pt ℂ)
    (j d : ℕ) : Prop :=
  ∀ f : Pt ℂ → ℂ, Plane j f → (∃ w, f w ≠ 0) →
    ∃ (p : X → Pt ℂ → Prop) (x₀ : X → Morse7.Room (Fin 12)),
      Form (realLaw x₀).more.more d (fun w => p (root w) (port w)) ∧
      (∀ a, Sparse (p a)) ∧
      ∀ x y z, J x y z → f (q y) = 0 → p x (r z)

#print ProjectInput
end Chord7.Rich

end
end
/- End of Chord7RichProject -/

/- Start of QE7MorseGain -/
section

/-! An incidence estimate with one absolute exponent and polynomial dependence on complexity, uniform in the indexing maps. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork UnitCircleNetwork.T4
variable {X Y K : Type} [Fintype X] [Fintype Y]
  {k T n p t m b a w u V : ℕ} {P : X → Y → Prop} {Bad : X → X → Prop}
def exponent (k u : ℕ) := (3*k+1)*2*u
def coefficient (T m V : ℕ) := 2*(2*cost T m V)

lemma fix_scale (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    ∃ h : ℕ, (2^h)^s ≤ n ∧ n ≤ (2*(2*2^h))^s := by
  obtain ⟨q,l,b,g⟩ := root_scale hn hs
  obtain ⟨h,z,t⟩ := exists_nat_pow_near (show 1 ≤ q from l) (by decide : 1 < (2:ℕ))
  rw [pow_succ'] at t
  exact ⟨h,(Nat.pow_le_pow_left z s).trans b,
    g.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t.le) s)⟩

lemma light_scale (up : t*p^2 ≤ 2*n^2) (z : a^2 ≤ Cutting.price 1 m*t) :
    a*p ≤ (Cutting.price 1 m*2)*n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow (Cutting.price .. * 2)]
  apply (Nat.mul_le_mul_right _ z).trans
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ up).trans
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_pow (by decide))

lemma gain (h : Cutting.Tail P Bad m b)
    (part : ∀ l : ℕ, ∃ c : X → K, Split P k (2^l) T c)
    (hn : 0 < n) (sx : AtMost (fun _ : X => True) (n^2))
    (sy : AtMost (fun _ : Y => True) (n^2))
    (pu : 0 < u) (z : b^u*n ≤ V^u*(n^4)^u) :
    Cutting.GoodCount P n (exponent k u) (coefficient T m V) := by
  let j := 3*k+1
  let s := exponent k u
  have pj : 0 < j := by unfold j;omega
  have js : j ≤ s := (Nat.le_mul_of_pos_right j (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_right _ pu)
  obtain ⟨l,lp,up⟩ := fix_scale n s hn (pj.trans_le js)
  let p := 2^l
  have hp : 0 < p := by unfold p;positivity
  have q : p^j ≤ n := (Nat.pow_le_pow_right hp js).trans lp
  have pn : p ≤ n := (Nat.le_pow pj).trans q
  have sz : (p^3)^k ≤ n^2 := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right hp (show 3*k ≤ j by unfold j;omega)).trans
      (q.trans (Nat.le_pow (by decide)))
  have z' : b*(p^j)^2 ≤ V*n^4 := by
    apply (Nat.pow_le_pow_iff_left pu.ne').mp
    rw [mul_pow,mul_pow V,←pow_mul p,←pow_mul p]
    exact (Nat.mul_le_mul_left _ lp).trans z
  obtain ⟨w,wb,w'⟩ := Cutting.pressure q hp z'
  obtain ⟨t,pt,g₀,g₁⟩ := Cutting.rounded (n^2) (pow_pos hp 2) (Nat.pow_le_pow_left pn 2)
  obtain ⟨a,ma,k0,au⟩ := Cutting.allowance 1 m pt
  rw [one_mul] at k0
  obtain ⟨c,g⟩ := part (l*3)
  rw [pow_mul] at g
  obtain ⟨i,r,wc⟩ := reinsert g h hn hp sz g₀ sx sy ma k0 wb
  have zc := price_sum hp (light_scale g₁ au) w' r
  refine ⟨_,wc,?_⟩
  have wide := Nat.mul_le_mul_left 2 zc
  rw [mul_left_comm 2 _ p,←mul_assoc 2 (cost T m V)] at wide
  have u' := Cutting.saved up wide
  rw [←mul_assoc 2 (2*cost T m V) (n^3),mul_pow (2*(2*cost T m V))] at u'
  exact u'
#print axioms gain
end Morse7
end

end
/- End of QE7MorseGain -/

/- Start of QE7JetGraph -/
section

/-! A uniform degree bound for both directions of the original velocity graph. No transversality or nonvanishing hypothesis is dropped. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
variable {p : A → Jet ℂ} {q u : A → Pt ℂ}
  {inf : Unbounded ℂ} {cl : Chords.T3Fiber.Closed ℂ}

def graphCost (d r : ℕ) :=
  jetCost (jetCost (jetCost (times (edgeCost d (r+18)) (times pairCost pairCost))))

set_option maxHeartbeats 450000 in
lemma graph_formula (l m : I → ControlPair ℂ d) (i : I)
    (t : Tame B r) (a : Clear B p) (b : Plain B q) (e : Plain B u) :
    Form B (graphCost d r)
      (fun j => graph (lawsFrom cl inf l) (lawsFrom cl inf m) i (p j) (q j) (u j)) := by
  let F := fun j Q R C =>
    Edge (lawsFrom cl inf l) (lawsFrom cl inf m) i (p j) Q R C ∧ Q.x = q j ∧ R.x = u j
  let J := joined B
  let K := joined J
  have f := clear_current B
  have g := clear_current J
  have h := clear_current K
  have deep : Tame (joined K) (r+18) := t.pair.pair.pair.pair.pair.pair.pair.pair.pair
  have z := edge (cl:=cl) (inf:=inf) l m i deep a.lift.lift.lift f.lift.lift g.lift h
  have x := pin f.lift.lift.x b.up.up.up.up.up.up.up.up.up
  have y := pin g.lift.x e.up.up.up.up.up.up.up.up.up
  exact jet_ex (B:=B) (fun j Q => ∃ R C, F j Q R C)
    (jet_ex (B:=J) (fun j R => ∃ C, F (stem j) (current j) R C)
      (jet_ex (B:=K) (fun j C => F (stem (stem j)) (current (stem j)) (current j) C)
        (z.inter (x.inter y))))

lemma jetGrowth {f : ℕ → ℕ} (a : Growth f) : Growth (fun d => jetCost (f d)) :=
  a.point.point.point
lemma graphGrowth (r : ℕ) : Growth (fun d => graphCost d r) :=
  jetGrowth (jetGrowth (jetGrowth ((edgeGrowth (r+18)).timesG
    (Growth.const (times pairCost pairCost)))))
#print axioms graph_formula
#print axioms graphGrowth
end Charges
end QE7
end

end
/- End of QE7JetGraph -/

/- Start of QE7Pruned -/
section


/-! Remove infinite first fibres at a fixed polynomial cost, before the finite row tests are formed. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets.Marked
open UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE UnitCircleNetwork.T4.QE.Packets
variable {A I : Type} {r : ℕ} {B : Law A}
  {V : I → Link ℂ} {g : ℕ → ℕ}

def prunedCost (g : ℕ → ℕ) (r : ℕ) := times (g r) (negCost r (pointHigh (g (r+2))))
lemma TameLink.prune (a : TameLink V g) :
    TameLink (fun i => pruned (V i)) (prunedCost g) := by
  intro i A B r t p q s b c d
  exact (a i B t p q s b c d).inter ((Velocity.Poly7.board_first_large_form a i t c d).neg t)

lemma prunedGrowth {f : ℕ → ℕ → ℕ} (u : ∀ r, Growth (fun d => f d r)) (r : ℕ) :
    Growth (fun d => prunedCost (f d) r) :=
  (u r).timesG ((u (r+2)).high.neg r)
#print axioms TameLink.prune
end QE7
end

end
/- End of QE7Pruned -/

/- Start of Vel7BoardThin -/
section


/-! Charge one sparse coordinate fiber at a time, using the same physical
labels and the exact occupation parameter. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets T4.Atoms

variable {X Y : Type} {n h d : Nat}

open QE7 Polynomial in
private theorem cofinite_nonzeros {A : Type} {B : QE7.Law A} {f : A × ℂ → ℂ}
    (hf : B.more.ok d f) (a : A) (nz : ∃ z, f (a,z) ≠ 0) :
    Cofinite (fun z => f (a,z) ≠ 0) := by
  obtain ⟨p,degree,_,eq⟩ := B.expose hf
  have nonzero : p a ≠ 0 := by
    rintro e
    obtain ⟨z,nz⟩ := nz
    exact nz (by rw [eq,e,eval_zero])
  refine ⟨d,Tiny.publicCap ⟨(p a).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree a)),?_⟩⟩
  intro z hz
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots nonzero).mpr ((eq a z).symm.trans (not_not.mp hz))

open QE7 in
theorem broad_nonzeros {f : Pt ℂ → ℂ} (hf : Plane d f) (nz : ∃ p, f p ≠ 0) :
    Broad (fun p => f p ≠ 0) := by
  obtain ⟨q,nq⟩ := nz
  have line : Plain trivialLaw.more (fun a => (a.2,q.2)) :=
    ⟨trivialLaw.last,trivialLaw.more.const _ _⟩
  have base := cofinite_nonzeros (line.eval hf) () ⟨q.1,nq⟩
  unfold Broad
  apply Atoms.Small.sub base
  intro x miss hit
  have vert : Plain trivialLaw.more (fun a => (x,a.2)) :=
    ⟨trivialLaw.more.const _ _,trivialLaw.last⟩
  exact miss (cofinite_nonzeros (vert.eval hf) () ⟨q.2,hit⟩)

theorem sparse_of_not_broad {p : Pt ℂ → Prop} (nobroad : ¬Broad p) : Sparse p := by
  intro k f hf nf
  by_contra none
  apply nobroad
  have includes : ∀ x, f x ≠ 0 → p x := by
    intro x hx
    exact Classical.byContradiction (fun miss => none ⟨x,hx,miss⟩)
  unfold Broad
  apply Atoms.Small.sub (broad_nonzeros hf nf)
  intro x fail on
  apply fail
  exact Atoms.Small.sub on (fun y miss a => miss (includes (x,y) a))

theorem cover_from_form {p : Pt ℂ → Prop} {e : Nat}
    (form : QE7.Form QE7.planeLaw e p) (rare : ¬Broad p) (le : e*e ≤ d) : Within p d := by
  obtain ⟨f,q,nz,hit⟩ := form.cover (sparse_of_not_broad rare)
  exact ⟨f,upPlane q le,nz,hit⟩

private theorem next_slice {a m : Nat} {R : X → Pt ℂ → Prop} {p : Y → Pt ℂ}
    (size : AtMost (fun _ : X => True) a) (size' : AtMost (fun _ : Y => True) n)
    (bad : AtMost (fun x => Broad (R x)) m)
    (profile : ∀ x, ¬Broad (R x) → Within (R x) d) (fee : Tight p d h) :
    AtMost (fun z : X × Y => R z.1 (p z.2)) (m*n+a*h) := by
  have e := rows (Q:=fun _ _ => (True : Prop)) bad (fun _ _ => size')
  have f := rows (Q:=fun x y => R x (p y)) (size.weaken
    (P:=fun x => ¬Broad (R x)) (fun _ _ => trivial)) (fun x t => fee.count (profile x t))
  apply (e.union f).weaken
  intro z w
  by_cases t : Broad (R z.1)
  · exact .inl ⟨t,trivial⟩
  exact .inr ⟨t,w⟩

private theorem grid {m : Nat} (sx : AtMost (fun _ : X => True) m)
    (sy : AtMost (fun _ : Y => True) n) : AtMost (fun _ : X × Y => True) (m*n) :=
  (rows (Q:=fun _ _ => True) sx (fun _ _ => sy)).weaken (fun _ _ => ⟨trivial,trivial⟩)

theorem thin_two_at {R : Pt ℂ → Pt ℂ → Prop} {p : X → Pt ℂ} {q : Y → Pt ℂ}
    (head : Within (fun a => Broad (R a)) d)
    (leaf : ∀ a, ¬Broad (R a) → Within (R a) d)
    (sx : AtMost (fun _ : X => True) n) (sy : AtMost (fun _ : Y => True) n)
    (px : Tight p d h) (qy : Tight q d h) :
    AtMost (fun z : X × Y => R (p z.1) (q z.2)) (2*h*n) := by
  have e := next_slice (R:=fun z => R (p z)) sx sy (px.count head) (fun z => leaf (p z)) qy
  rw [Nat.mul_comm n h,←Nat.two_mul,←Nat.mul_assoc] at e
  exact e

theorem thin_three_at {R : Link ℂ} {p : X → Pt ℂ}
    (head : Within (fun a => Broad (fun b => Broad (R a b))) d)
    (mid : ∀ a, ¬Broad (fun b => Broad (R a b)) → Within (fun b => Broad (R a b)) d)
    (leaf : ∀ a b, ¬Broad (R a b) → Within (R a b) d)
    (sx : AtMost (fun _ : X => True) n) (px : Tight p d h) :
    AtMost (fun z : (X × X) × X => R (p z.1.1) (p z.1.2) (p z.2)) (3*h*n^2) := by
  have eq := thin_two_at head mid sx sx px px
  have c : AtMost (fun _ : X × X => True) (n^2) := by rw [pow_two]; exact grid sx sx
  have e := next_slice (R:=fun z : X × X => R (p z.1) (p z.2)) c sx eq
    (fun z => leaf (p z.1) (p z.2)) px
  rw [Nat.mul_assoc (2*h),←Nat.pow_two,Nat.mul_comm (n^2) h] at e
  rw [show 3*h=2*h+h by omega,Nat.add_mul]
  exact e

theorem thin_four_at {R : Allowed ℂ} {p : X → Pt ℂ}
    (head : Within (fun a => Broad (fun b => Broad (fun c => Broad (R a b c)))) d)
    (mid : ∀ a, ¬Broad (fun b => Broad (fun c => Broad (R a b c))) →
      Within (fun b => Broad (fun c => Broad (R a b c))) d)
    (next : ∀ a b, ¬Broad (fun c => Broad (R a b c)) → Within (fun c => Broad (R a b c)) d)
    (leaf : ∀ a b c, ¬Broad (R a b c) → Within (R a b c) d)
    (sx : AtMost (fun _ : X => True) n) (px : Tight p d h) :
    AtMost (fun z : ((X × X) × X) × X => R (p z.1.1.1) (p z.1.1.2) (p z.1.2) (p z.2))
      (4*h*n^3) := by
  have e := thin_three_at head mid next sx px
  have c : AtMost (fun _ : (X × X) × X => True) (n^3) := by
    rw [pow_succ,pow_two]
    exact grid (grid sx sx) sx
  have e := next_slice (R:=fun z : (X × X) × X => R (p z.1.1) (p z.1.2) (p z.2)) c sx e
    (fun z => leaf (p z.1.1) (p z.1.2) (p z.2)) px
  rw [Nat.mul_assoc (3*h),←Nat.pow_succ,Nat.mul_comm (n^3) h] at e
  rw [show 4*h=3*h+h by omega,Nat.add_mul]
  exact e

#print axioms broad_nonzeros
#print axioms sparse_of_not_broad
#print axioms thin_four_at
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7BoardThin -/

/- Start of Local7Extra -/
section


/-! One new place threshold suffices for all additional coordinates, with a charge proportional to their number. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

lemma extra_threshold (inv : LocalInverse)
    (m : FixedMatrix V H s c g W G D B) (r : Prices P V H s c W u v D B K)
    (b : ∃ y : F, 0 < height y ∧ height y ≤ B)
    (fl : ∀ p h, a p ≤ h → FloorAt V W (u p) D h)
    (core : ∀ p h, a p ≤ h → CoreBound p.val V H s c W (u p) (v p) h T)
    (gc : ∀ p h, a p ≤ h → ∀ e ∈ H, ∀ j, poleAt p.val (g e j) ≤ L * max h (edgePrice s u v p e))
    (pc : ∀ p h, a p ≤ h → ∀ w ∈ W, ∀ j, poleAt p.val (G w j) ≤ L*h) :
    ∃ y : P → ℕ, (∀ p, a p ≤ y p) ∧
      (∑ p, y p) ≤ (∑ p, a p) + Fintype.card β * invoice D (Fintype.card β) (extraPay L T K) B ∧
      ∀ p h, y p ≤ h → Tolerant p H s c g W G u v h := by
  let bad := fun (p : P) (h : ℕ) => ¬Tolerant p H s c g W G u v h
  let bill := invoice D (Fintype.card β) (extraPay L T K) B
  have pay (w : P → ℕ) :
      (∑ p, if a p ≤ w p ∧ bad p (w p) then w p + 1 else 0) ≤ Fintype.card β * bill := by
    let f := fun p => if a p ≤ w p ∧ bad p (w p) then w p + 1 else 0
    have get (p : P) : ∃ (x : α → Fin 2 → F) (z : β → F),
        (∀ e ∈ H, poleAt p.val (edge s c g x z e) ≤ extraPay L T K * edgePrice s u v p e) ∧
        (∀ i ∈ W, poleAt p.val (lock G x z i) ≤ 0) ∧
        f p ≤ ∑ j, poleAt p.val (z j) := by
      by_cases q : a p ≤ w p ∧ bad p (w p)
      · simpa only [f,if_pos q] using (extra_failure m.design m.tri r p (fl p _ q.1)
          (core p _ q.1) (gc p _ q.1) (pc p _ q.1) q.2)
      refine ⟨0,0,?_,?_,?_⟩ <;> simp [edge,lock,row,f,q]
    choose x z rows pins charge using get
    have bound := (apply_local inv m r b (C:=extraPay L T K) (by unfold extraPay; omega)
      x z rows pins).2
    refine (sum_le_sum (fun p _ => charge p)).trans ?_
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => bound i)).trans ?_
    simp [bill]
  obtain ⟨z,above,cap,ok⟩ := outside_threshold bad a pay
  exact ⟨z,above,cap,fun p h h' => not_not.mp (ok p h h')⟩
#print axioms extra_threshold
end Panel5.Block7.Places7
end

end
/- End of Local7Extra -/

/- Start of Chord7JetStop -/
section

open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {a : U → ℚ} {x y z : ℕ → V} {s k n : ℕ}

variable {E : Type} [Fintype E] [CharZero K]
    {f g : E → V →ₗ[K] K}

theorem Witness.stop {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q : Quad K V W} {p : V →ₗ[K] U → K} {D : Finset U}
    {f g : E → V →ₗ[K] K}
    (w : Witness Q p f g) (h : Chart Q p D) (hk : 2 ≤ k) :
    ∃ x y, Produced K U k Q p D x ∧ Produced K U k Q p D y ∧
      ∀ e, f e (x 1) * g e (y 1) ≠ f e (y 1) * g e (x 1) := by
  rcases h.next k with suc | ⟨a,x,s,lt,l⟩
  · exact w.pick h hk suc
  obtain ⟨D',sub,drop,g'⟩ := h.release l
  have hs := l.two
  obtain ⟨u,v,r,t,det⟩ := Witness.stop (w.propagate l.toLift (by omega)) g' hk
  exact ⟨_,_,.step h lt l sub drop g' r,.step h lt l sub drop g' t,det⟩
termination_by D.card

#print axioms Witness.stop
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetStop -/

/- Start of Chord7RichWealth -/
section

/-! Uniform natural prices for the actual sampled support families,
with an independent named parent assignment in each subfamily. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

variable {g : X → Pt ℂ → ℂ} {x : X → Morse7.Room (Fin 12)} {h j : ℕ}
variable {q : Y → Pt ℂ} {J : X → Y → Z → Prop}

theorem bills (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1)) (nb : AtMost (fun _ : Z => True) n)
    (sz : n ≤ 2^h * H^2)
    (deg : ∀ r, Plane e (g r)) (nz : ∀ r, ∃ w, g r w ≠ 0)
    (v : Display x (parents z g) d) :
    Bills (named z e (parents z g)) n (chargeA e d H) (chargeB e d h) := by
  intro W m wm supports
  let I := {q // W q}
  obtain ⟨f,fi⟩ := wm
  obtain ⟨l,li⟩ := nb
  let l' (a : Z) := l ⟨a,trivial⟩
  have jl : Function.Injective l' := fun _ _ h => congrArg Subtype.val (li h)
  let _ := Fintype.ofInjective f fi
  let _ := Fintype.ofInjective l' jl
  have mi : Fintype.card I ≤ m := (Fintype.card_le_of_injective f fi).trans_eq (Fintype.card_fin _)
  have nj : Fintype.card Z ≤ n := (Fintype.card_le_of_injective l' jl).trans_eq (Fintype.card_fin _)
  have cost := family (A:=I) cl big inj nj sz deg nz v Subtype.val
    Subtype.val_injective (fun a => supports a.val a.property)
  obtain ⟨u,ui⟩ := cost.increase
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ mi) (n * chargeB e d h))
  refine ⟨fun w => u ⟨(⟨w.val.1,w.property.1⟩,w.val.2),w.property.2⟩,?_⟩
  intro a b h
  exact Subtype.ext (congrArg (fun w : {w : I × Z // w.1.val w.2} => (w.val.1.val,w.val.2))
    (ui h))

theorem real_image (cl : Closed ℂ) (big : Large ℂ)
    (inj : Function.Injective (fun i => (z i).1)) (nb : AtMost (fun _ : Z => True) n)
    (sz : n ≤ 2^h * H^2) (input : ImageInput J q z j e d) :
    ∀ P, planes q j P → ∃ T, Spread J P T (enlarged e) ∧
      (∀ Q, T Q → Support z (enlarged e) Q) ∧
      Wealth T n (chargeA e d H) (chargeB e d h) := by
  rintro P ⟨f,p,u,rfl⟩
  obtain ⟨g,x,a,b,c,⟨v⟩⟩ := input f p u
  refine ⟨named z e (parents z g),spread_named cl big inj a b c,?_,
    wealthy (bills cl big inj nb sz a b v)⟩
  exact fun _ t => raise_support t.1 (Nat.le_add_right ..)

#print axioms bills
#print axioms real_image
end Chord7.Rich

end
end
/- End of Chord7RichWealth -/

/- Start of Chord7RichAtoms -/
section

/-! Each test specializes in both directions. Fixing a target leaves
the original law, fixing a row produces a plane polynomial of degree ≤2d. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
variable {M : Law X} {f : room X → ℂ}

lemma place_value {g : X × ℂ → ℂ} (h : M.more.ok d g) (z : ℂ) :
    M.ok d (fun x => g (x,z)) := by
  obtain ⟨p,u,a,b⟩ := M.expose h
  have eq (x : X) : g (x,z) = ∑ i ∈ range (d+1), (p x).coeff i * z^i := by
    exact (b x z).trans (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (u x)) z)
  simp only [eq]
  exact M.sum _ _ (fun i _ => M.mul (a i) (M.const 0 (z^i)))

lemma target_value (h : M.more.more.ok d f) (z : Pt ℂ) :
    M.ok d (fun x => f ((x,z.1),z.2)) :=
  place_value (place_value h z.2) z.1

lemma coord_power {g : Pt ℂ → ℂ} (p : Plane 1 g) (m : ℕ) :
    Plane m (fun z => g z ^ m) := by
  induction m with
  | zero => simpa using (Plane.const (1:ℂ))
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul p

lemma horizontal_value {g : X × ℂ → ℂ} (h : M.more.ok d g) (x : X) :
    Plane d (fun z : Pt ℂ => g (x,z.1)) := by
  obtain ⟨p,u,_,b⟩ := M.expose h
  simp only [b,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (u x))]
  apply planeLaw.sum
  intro i m
  exact upPlane ((Plane.const ((p x).coeff i)).mul (coord_power Plane.x i))
    (by simpa using Nat.le_of_lt_succ (mem_range.mp m))

lemma plane_value (h : M.more.more.ok d f) (x : X) :
    Plane (d+d) (fun z : Pt ℂ => f ((x,z.1),z.2)) := by
  obtain ⟨p,u,a,b⟩ := M.more.expose h
  have eq (z : Pt ℂ) : f ((x,z.1),z.2) =
      ∑ i ∈ range (d+1), (p (x,z.1)).coeff i * z.2^i :=
    (b _ _).trans (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (u _)) _)
  simp only [eq]
  apply planeLaw.sum
  intro i m
  exact (horizontal_value (a i) x).mul
    (upPlane (coord_power Plane.y i) (Nat.le_of_lt_succ (mem_range.mp m)))

#print axioms target_value
#print axioms plane_value
end Chord7.Rich

end
end
/- End of Chord7RichAtoms -/

/- Start of QE7MorseTrack -/
section



/-! Count the actual coded records using the public two-tail argument and the new balanced finite partition price. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Packets UnitCircleNetwork.Chords.Jets.Marked
variable {X Y Z : Type} {H : X → Y → Z → Prop} {n h A v k m T d : ℕ}

def trackMatrix (W : Link ℂ) (p : X → Pt ℂ) (u : Y → Pt ℂ) (a : X × X) (z : Y × Y) :=
  track (pruned W) (p a.1) (p a.2) (u z.1) (u z.2)

def trackCost (T m A : ℕ) := 2*(coefficient T m (2*m^2*A)+2*A)

theorem track_cost [Fintype X] [Fintype Y] {W : Link ℂ}
    {p : X → Pt ℂ} {u : Y → Pt ℂ} {w : Z → Pt ℂ}
    (bd : SparseBoard W d m)
    (hx : Labels X n) (hy : Labels Y n) (hz : Labels Z n) (lat : Latin H)
    (hn : 0 < n) (xp : Function.Injective p) (yu : Function.Injective u)
    (inc : ∀ x y z, H x y z → W (p x) (u y) (w z))
    (pv : 0 < v) (cap : (h^2)^v*n ≤ A^v*n^v)
    (tx : Tight p d h) (ty : Tight u d h) (tz : Tight w d h)
    {K : Type} (part : ∀ l : ℕ, ∃ c : X × X → K, Split (trackMatrix W p u) k (2^l) T c) :
    Cost H n (2*max (exponent k v) v) (trackCost T m A) := by
  have sx : AtMost (fun _ : X => True) n := AtMost.byCode hx.f (fun _ _ _ _ e => hx.inj e)
  have sy : AtMost (fun _ : Y => True) n := AtMost.byCode hy.f (fun _ _ _ _ e => hy.inj e)
  have sz : AtMost (fun _ : Z => True) n := AtMost.byCode hz.f (fun _ _ _ _ e => hz.inj e)
  obtain ⟨b,f,r⟩ := Cutting.twoTail (P:=trackMatrix W p u) hn cap
    (bd.bad sx tx) (bd.rare sx xp tx)
    (fun _ _ _ e => bd.light yu e)
    (fun _ _ _ _ e => bd.medium yu ty e)
    (fun x x' _ _ _ => bd.large (a:=p x.1) (a':=p x.2) (b:=p x'.1) (b':=p x'.2) yu sy)
  have z := gain f part hn (Cutting.labelSquare hx) (Cutting.labelSquare hy) pv r
  have pos : 0 < exponent k v := by unfold exponent;positivity
  exact Cutting.table hz lat hn pos pv cap (bd.loss sy sz ty tz)
    (fun x x' y y' r e e' l l' => ⟨w r,⟨inc _ _ _ e,l⟩,inc _ _ _ e',l'⟩) z
#print axioms track_cost
end Morse7
end

end
/- End of QE7MorseTrack -/

/- Start of QE7JetRules -/
section


/-! Specialize the general cost to both scalar controls in the exact joint predicate used in the two-role estimate. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
open UnitCircleNetwork.T4.QE.Velocity.Poly7

variable (cl : Chords.T3Fiber.Closed ℂ) (inf : Unbounded ℂ)

theorem sheet_graph (d : ℕ) :
    GraphForm (frontLaw cl inf d) (backLaw cl inf d) (graphCost d) := by
  intro i A B r t x v w q u a b c e f
  exact graph_formula (cl:=cl) (inf:=inf) (d:=d) Prod.fst Prod.snd i t
    (p:=fun j => ⟨x j,v j,w j⟩) ⟨a,b,c⟩ e f

def primeBill (d _r : ℕ) := primeCost d
theorem sheet_front (d : ℕ) : PrimeForm (frontLaw cl inf d).one (primeBill d) := by
  intro i A B r t x w a b
  exact primary (cl:=cl) (inf:=inf) (fun i : Sheets ℂ d => i.1.1) i a b

theorem sheet_back (d : ℕ) : PrimeForm (backLaw cl inf d).one (primeBill d) := by
  intro i A B r t x w a b
  exact primary (cl:=cl) (inf:=inf) (fun i : Sheets ℂ d => i.2.1) i a b

lemma primeBillGrowth (r : ℕ) : Growth (fun d => primeBill d r) := primeGrowth

def familyCost (g : ℕ → ℕ) (r : ℕ) := fiberCost (jetValueCost g (r+1))
variable {G : I → Jet ℂ → Prop} {g : ℕ → ℕ}
lemma family (j : JetForm G g) (i : I) (t : Tame B r)
    {p : A → Pt ℂ} {u : A → ℂ} (a : Plain B p) (b : B.ok 1 u) :
    Form B (familyCost g r) (fun z => familyV G i (p z) (u z)) := by
  have f : Plain B.more (fun z => p z.1) := ⟨B.old a.1,B.old a.2⟩
  have l : Plain B.more (fun z => (u z.1,z.2)) := ⟨B.old b,B.last⟩
  exact (jet_value_form j i t.more f l).classify.1.congr fun _ => unlimited_iff.symm
#print axioms sheet_graph
#print axioms sheet_front
#print axioms sheet_back
#print axioms family
end Charges
end QE7
end

end
/- End of QE7JetRules -/

/- Start of Vel7BoardProfiles -/
section


/-! Strip bound variables by two exact cofinite tests at each step. The
terminal projections are plane forms with the counted sites as inputs. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets T4.Atoms

variable {I X Y : Type} {g : Nat → Nat} {n h : Nat}

open QE7 in
def UnaryForm (R : I → Pt ℂ → Prop) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, Tame B r →
    ∀ {p : A → Pt ℂ}, Plain B p → Form B (g r) (fun x => R i (p x))

open QE7 in
def BinaryForm (R : I → Pt ℂ → Pt ℂ → Prop) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, Tame B r →
    ∀ {p q : A → Pt ℂ}, Plain B p → Plain B q → Form B (g r) (fun x => R i (p x) (q x))

open QE7 in
def QuaternaryForm (R : I → Allowed ℂ) (g : Nat → Nat) : Prop :=
  ∀ (i : I) {A : Type} (B : QE7.Law A) {r : Nat}, Tame B r →
    ∀ {p q z w : A → Pt ℂ}, Plain B p → Plain B q → Plain B z → Plain B w →
      Form B (g r) (fun x => R i (p x) (q x) (z x) (w x))

def peel (g : Nat → Nat) (r : Nat) : Nat := broadCost (g (r+2))

open QE7 in
theorem peel_binary {R : I → Pt ℂ → Pt ℂ → Prop} (f : BinaryForm R g) :
    UnaryForm (fun i a => Broad (R i a)) (peel g) := by
  intro i A B r ctx p hp
  exact broad_form _ (f i B.more.more ctx.pair hp.up (Plain.fresh B))

open QE7 in
theorem peel_ternary {R : I → Link ℂ} (f : TameLink R g) :
    BinaryForm (fun i a b => Broad (R i a b)) (peel g) := by
  intro i A B r ctx p q hp hq
  exact broad_form _ (f i B.more.more ctx.pair _ _ _ hp.up hq.up (Plain.fresh B))

open QE7 in
theorem peel_quaternary {R : I → Allowed ℂ} (f : QuaternaryForm R g) :
    TameLink (fun i a b c => Broad (R i a b c)) (peel g) := by
  intro i A B r ctx p q w hp hq hw
  exact broad_form _ (f i B.more.more ctx.pair hp.up hq.up hw.up (Plain.fresh B))

def coverageDegree (g : Nat → Nat) : Nat := g 2*g 2
def twoDegree (g : Nat → Nat) : Nat := coverageDegree (peel g)+coverageDegree g
def threeDegree (g : Nat → Nat) : Nat := twoDegree (peel g)+coverageDegree g
def fourDegree (g : Nat → Nat) : Nat := threeDegree (peel g)+coverageDegree g

open QE7 in
theorem thin_two_from_form {R : I → Pt ℂ → Pt ℂ → Prop} (f : BinaryForm R g) (i : I)
    (thin : Thin2 (R i)) {p : X → Pt ℂ} {q : Y → Pt ℂ}
    (sx : AtMost (fun _ : X => True) n) (sy : AtMost (fun _ : Y => True) n)
    (px : Tight p (twoDegree g) h) (qy : Tight q (twoDegree g) h) :
    AtMost (fun z : X × Y => R i (p z.1) (q z.2)) (2*h*n) := by
  have head := peel_binary f i planeLaw tame_plane Plain.input
  have tail (p : Pt ℂ) := f i planeLaw tame_plane (Plain.fix planeLaw p) Plain.input
  exact thin_two_at (cover_from_form head thin (Nat.le_add_right ..))
    (fun a miss => cover_from_form (tail a) miss (Nat.le_add_left ..)) sx sy px qy

open QE7 in
theorem thin_three_from_form {R : I → Link ℂ} (f : TameLink R g) (i : I)
    (thin : Thin3 (R i)) {p : X → Pt ℂ}
    (sx : AtMost (fun _ : X => True) n) (px : Tight p (threeDegree g) h) :
    AtMost (fun z : (X × X) × X => R i (p z.1.1) (p z.1.2) (p z.2)) (3*h*n^2) := by
  let f₂ := peel_ternary f
  have head := peel_binary f₂ i planeLaw tame_plane Plain.input
  have mid (p : Pt ℂ) := f₂ i planeLaw tame_plane (Plain.fix planeLaw p) Plain.input
  have tail (p q : Pt ℂ) := f i planeLaw tame_plane _ _ _
    (Plain.fix planeLaw p) (Plain.fix planeLaw q) Plain.input
  exact thin_three_at (cover_from_form head thin ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
    (fun a miss => cover_from_form (mid a) miss ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
    (fun a b miss => cover_from_form (tail a b) miss (Nat.le_add_left ..)) sx px

open QE7 in
theorem thin_four_from_form {R : I → Allowed ℂ} (f : QuaternaryForm R g) (i : I)
    (thin : Thin4 (R i)) {p : X → Pt ℂ}
    (sx : AtMost (fun _ : X => True) n) (px : Tight p (fourDegree g) h) :
    AtMost (fun z : ((X × X) × X) × X => R i (p z.1.1.1) (p z.1.1.2) (p z.1.2) (p z.2))
      (4*h*n^3) := by
  let f₃ := peel_quaternary f
  let f₂ := peel_ternary f₃
  have head := peel_binary f₂ i planeLaw tame_plane Plain.input
  have mid (p : Pt ℂ) := f₂ i planeLaw tame_plane (Plain.fix planeLaw p) Plain.input
  have next (p q : Pt ℂ) := f₃ i planeLaw tame_plane _ _ _
    (Plain.fix planeLaw p) (Plain.fix planeLaw q) Plain.input
  have tail (p q w : Pt ℂ) := f i planeLaw tame_plane
    (Plain.fix planeLaw p) (Plain.fix planeLaw q) (Plain.fix planeLaw w) Plain.input
  exact thin_four_at
    (cover_from_form head thin (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)))
    (fun a miss => cover_from_form (mid a) miss (((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans
      (Nat.le_add_right ..)))
    (fun a b miss => cover_from_form (next a b) miss ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
    (fun a b c miss => cover_from_form (tail a b c) miss (Nat.le_add_left ..)) sx px

open QE7 in
theorem peel_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) (r : Nat) :
    Growth (fun d => peel (g d) r) := broad_cost_growth (h (r+2))

open QE7 in
theorem coverage_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) :
    Growth (fun d => coverageDegree (g d)) := (h 2).mul (h 2)

open QE7 in
theorem two_degree_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) :
    Growth (fun d => twoDegree (g d)) := (coverage_growth (peel_growth h)).add (coverage_growth h)

open QE7 in
theorem three_degree_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) :
    Growth (fun d => threeDegree (g d)) := (two_degree_growth (peel_growth h)).add (coverage_growth h)

open QE7 in
theorem four_degree_growth {g : Nat → Nat → Nat} (h : ∀ r, Growth (fun d => g d r)) :
    Growth (fun d => fourDegree (g d)) := (three_degree_growth (peel_growth h)).add (coverage_growth h)

#print axioms thin_two_from_form
#print axioms thin_three_from_form
#print axioms thin_four_from_form
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7BoardProfiles -/

/- Start of Local7Rescale -/
section

/-! Rescale every price by the same positive slope. This preserves frequencies under taking powers and allows the next core to be read at integer division by the old slope. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
variable [DecidableEq α] [Fintype β] {V : Finset α} {H : Finset ι} {s : ι → Finset α}
    {c : ι → α → Fin 2 → F} {g : ι → β → F} {G : (α × Fin 2) → β → F}
    {W : Finset (α × Fin 2)} {u : P → α → ℕ} {v : P → ι → ℕ} {a : P → ℕ} {L T h : ℕ}

variable {R : ℕ}

def timesPrice (R : ℕ) (w : P → α → ℕ) (p : P) (i : α) := R * w p i

lemma scale_dom {z : P → ℕ} (a : Dominated P z B K) (q : 0 < R) (b : R*B ≤ C) :
    Dominated P (fun p => R*z p) C K := by
  obtain ⟨J,w,y,n,s,cap⟩ := a
  refine ⟨J,w,fun i => (y i)^R,n,?_,?_⟩
  · intro i
    refine le_trans ?_ b
    change height (y i ^ R) ≤ R*B
    by_cases h : y i = 0
    · rw [h,zero_pow q.ne']
      exact (h ▸ s i : height (0 : F) ≤ B).trans (Nat.le_mul_of_pos_left _ q)
    rw [A1.height_pow h]
    exact Nat.mul_le_mul_left _ (s _)
  intro p
  refine (cap p).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  rw [mem_filter,pole_pow]
  exact ⟨mem_univ _,Nat.mul_le_mul_left _ (mem_filter.mp hi).2⟩

lemma scaled_price (p : P) (e : ι) :
    edgePrice s (timesPrice R u) (timesPrice R v) p e = R*edgePrice s u v p e := by
  apply le_antisymm
  · rw [price_inside]
    exact ⟨fun i m => Nat.mul_le_mul_left _ ((Finset.le_sup (f:=u p) m).trans (le_max_right ..)),
      Nat.mul_le_mul_left _ (le_max_left ..)⟩
  unfold edgePrice localMax
  rcases le_total ((s e).sup (u p)) (v p e) with g|g
  · rw [max_eq_left g]
    exact le_max_left ..
  rw [max_eq_right g]
  apply le_trans _ (le_max_right ..)
  rcases (s e).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨i,mi,eq⟩ := exists_mem_eq_sup (s e) he (u p)
  rw [eq]
  exact Finset.le_sup (f:=timesPrice R u p) mi

lemma scale_prices (r : Prices P V H s c W u v D B K) (q : 0 < R) (b : R*B ≤ C) :
    Prices P V H s c W (timesPrice R u) (timesPrice R v) D C K := by
  refine ⟨r.pos,r.mem,?_,fun i m => scale_dom (r.low i m) q b,?_,
    fun e m => scale_dom (r.edge_low e m) q b,?_⟩
  · intro p i m
    obtain ⟨y,t⟩ := r.hit p i m
    exact ⟨y^R,by rw [pole_pow,t]; rfl⟩
  · intro p e m
    obtain ⟨y,t⟩ := r.edge_hit p e m
    exact ⟨y^R,by rw [pole_pow,t]; rfl⟩
  intro p e he i mi j
  change _ ≤ K * edgePrice s (timesPrice R u) (timesPrice R v) p e
  rw [scaled_price]
  exact (r.cost p e he i mi j).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ q))

lemma scaled_inside (q : 0 < R) (p : P) (e : ι) :
    Inside s (timesPrice R u p) (timesPrice R v p) h e ↔
    Inside s (u p) (v p) (h/R) e := by
  rw [← price_inside,← price_inside,scaled_price,Nat.le_div_iff_mul_le q,Nat.mul_comm R]

lemma scaled_core {p : P} (q : 0 < R)
    (o : CoreBound p.val V H s c W (u p) (v p) (h/R) K) :
    CoreBound p.val V H s c W (timesPrice R u p) (timesPrice R v p) h K := by
  intro x z rows pins i mi l j
  have a : u p i ≤ h/R := (Nat.le_div_iff_mul_le q).mpr ((Nat.mul_comm _ _).le.trans l)
  exact (o x z (fun e he k => rows e he ((scaled_inside q p e).mpr k)) pins i mi a j).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _)

lemma scaled_floor {p : P} (q : 0 < R) (t : FloorAt V W (u p) D (h/R)) :
    FloorAt V W (timesPrice R u p) D h := by
  have g (i : α) : u p i ≤ h/R ↔ timesPrice R u p i ≤ h := by
    rw [Nat.le_div_iff_mul_le q,Nat.mul_comm]; rfl
  refine ⟨fun w m => (g w.1).mp (t.1 w m),?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) t.2
  intro i mi
  exact mem_filter.mpr ⟨(mem_filter.mp mi).1,lt_of_not_ge (fun l =>
    (mem_filter.mp mi).2.not_ge ((g i).mp l))⟩
#print axioms scale_prices
#print axioms scaled_core
end Panel5.Block7.Places7
end

end
/- End of Local7Rescale -/

/- Start of Chord7JetDeriv -/
section


open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 

/-- A derivation over the prime field, with no condition on the field of height-zero elements. -/
structure Diff (K : Type) [Field K] where
  d : K →+ K
  one : d 1 = 0
  mul : ∀ u v, d (u*v) = d u * v + u * d v

theorem Diff.kills [CharZero K] (D : Diff K) (q : ℚ) : D.d q = 0 := by
  have z (n : ℕ) : D.d (n : K) = 0 := by
    simpa only [nsmul_eq_mul, mul_one, D.one, mul_zero] using D.d.map_nsmul n (1:K)
  have b (n : ℤ) : D.d (n : K) = 0 := by
    simpa only [zsmul_eq_mul, mul_one, D.one, mul_zero] using D.d.map_zsmul n (1:K)
  have nz : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : (q : K) * (q.den : K) = q.num := by
    have a : (q : K) = (q.num:K) / q.den := by exact_mod_cast q.num_div_den.symm
    rw [a,div_mul_cancel₀ _ nz]
  have h := congrArg D.d eq
  rw [D.mul,z,b,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right nz

theorem differential (τ : K →+* ℂ) (u v : K)
    (ind : AlgebraicIndependent ℚ ![τ u,τ v]) :
    ∃ D E : Diff K, D.d u = 1 ∧ E.d u = 0 ∧ E.d v = 1 := by
  obtain ⟨D,_,du⟩ := M1.choose_dir
    (ind.transcendental_adjoin (i:=0) (s:=∅) (by simp))
  obtain ⟨E,eu,ev⟩ := M1.choose_dir
    (ind.transcendental_adjoin (i:=1) (s:={0}) (by decide))
  have eu' : E.d (τ u) = 0 := eu _ (Algebra.subset_adjoin ⟨0,rfl,rfl⟩)
  change D.d (τ u) = 1 at du
  change E.d (τ v) = 1 at ev
  let : Algebra K ℂ := τ.toAlgebra
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K ℂ)
    (LinearMap.ker_eq_bot.mpr τ.injective)
  have back (x : K) : r (τ x) = x := LinearMap.congr_fun hr _
  have one : r 1 = 1 := by simpa using back 1
  have mul (x : K) (y : ℂ) : r (τ x * y) = x * r y := r.map_smul x y
  let descend (T : UnitCircleNetwork.Chords.Motion ℂ) : Diff K := {
    d := {
      toFun := fun x => r (T.d (τ x))
      map_zero' := by rw [map_zero,T.zero,map_zero]
      map_add' := by intros; rw [map_add,T.add,map_add]
    }
    one := by change r (T.d (τ 1)) = _; rw [map_one,T.one,map_zero]
    mul := by
      intro a b
      change r (T.d (τ (a*b))) = r (T.d (τ a)) * b + a * r (T.d (τ b))
      rw [map_mul,T.mul,map_add,mul_comm _ (τ b),mul,mul,mul_comm b]
  }
  exact ⟨descend D,descend E,(congrArg r du).trans one,
    (congrArg r eu').trans (map_zero _),(congrArg r ev).trans one⟩

#print axioms differential
#print axioms Diff.kills
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetDeriv -/

/- Start of Chord7RichProduct -/
section

/-! Multiply precisely the nonzero specialized tests. A covered point
missing all factors would have the same truth value as an entire principal open set. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
variable {M : Law X} {f : room X → ℂ}

def active (f : room X → ℂ) (x : X) := ∃ z : Pt ℂ, f ((x,z.1),z.2) ≠ 0

def factors (s : Finset (room X → ℂ)) (x : X) := s.filter fun f => active f x

def product (s : Finset (room X → ℂ)) (x : X) (z : Pt ℂ) :=
  ∏ f ∈ factors s x, f ((x,z.1),z.2)

def mainDegree (d : ℕ) := decisionCost d * (d+d)

variable {s : Finset (room X → ℂ)}

lemma factor_degree (size : s.card ≤ decisionCost d)
    (ok : ∀ f ∈ s, M.more.more.ok d f) (x : X) : Plane (mainDegree d) (product s x) := by
  have deg (f) (h : f ∈ factors s x) := plane_value (ok _ (mem_filter.mp h).1) x
  exact upPlane (planeLaw.prod (factors s x) (fun f z => f ((x,z.1),z.2)) deg)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans size))

lemma product_nonzero (ok : ∀ f ∈ s, M.more.more.ok d f) (x : X) :
    ∃ z, product s x z ≠ 0 :=
  all_open (s:=factors s x) (f:=fun f z => f ((x,z.1),z.2))
    (fun _ h => plane_value (ok _ (mem_filter.mp h).1) x)
    (fun _ h => (mem_filter.mp h).2)

lemma product_keeps (x : X) (z : Pt ℂ) (h : product s x z ≠ 0)
    (f : room X → ℂ) (m : f ∈ s) : f ((x,z.1),z.2) = 0 ↔ ¬active f x := by
  constructor
  · exact fun v a => h (Finset.prod_eq_zero (mem_filter.mpr ⟨m,a⟩) v)
  exact fun a => Classical.byContradiction (fun n => a ⟨z,n⟩)

theorem sparse_product {p : X → Pt ℂ → Prop}
    (size : s.card ≤ decisionCost d)
    (ok : ∀ f ∈ s, M.more.more.ok d f)
    (same : ∀ a b : room X, (∀ f ∈ s, f a = 0 ↔ f b = 0) →
      (p (root a) (port a) ↔ p (root b) (port b)))
    (sp : ∀ x, Sparse (p x)) (x : X) (z : Pt ℂ) (hit : p x z) :
    product s x z = 0 := by
  by_contra h
  obtain ⟨w,hw,miss⟩ := sp x _ _ (factor_degree size ok x) (product_nonzero ok x)
  exact miss ((same ((x,z.1),z.2) ((x,w.1),w.2)
    (fun f m => (product_keeps x z h f m).trans (product_keeps x w hw f m).symm)).mp hit)

#print axioms sparse_product
end Chord7.Rich

end
end
/- End of Chord7RichProduct -/

/- Start of QE7MorseCoded -/
section


/-! A saving on coded triples from a finite list of coordinate tests in eight real parameters. -/
open Finset
open scoped Classical
noncomputable section
namespace Morse7
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Packets UnitCircleNetwork.Chords.Jets.Marked
variable {X Y Z : Type} {H : X → Y → Z → Prop} {n h A v k m T d : ℕ}

theorem coded {W : Link ℂ}
    {p : X → Pt ℂ} {u : Y → Pt ℂ} {w : Z → Pt ℂ}
    (bd : SparseBoard W d m)
    (hx : Labels X n) (hy : Labels Y n) (hz : Labels Z n) (lat : Latin H)
    (hn : 0 < n) (xp : Function.Injective p) (yu : Function.Injective u)
    (inc : ∀ x y z, H x y z → W (p x) (u y) (w z))
    (pv : 0 < v) (cap : (h^2)^v*n ≤ A^v*n^v)
    (tx : Tight p d h) (ty : Tight u d h) (tz : Tight w d h)

    {D : ℕ} {x : X × X → Room (Fin 8)}
    (disp : Nonempty (Display x (trackMatrix W p u) D)) :
    Cost H n (100*v) (trackCost (tariff 8 D) m A) := by
  letI := Fintype.ofInjective hx.f hx.inj
  letI := Fintype.ofInjective hy.f hy.inj
  have eq : 2*max (exponent 8 v) v = 100*v := by unfold exponent;omega
  rw [←eq]
  exact track_cost bd hx hy hz lat hn xp yu inc pv cap tx ty tz
    (fun l => cut 8 D l _ _ x _ disp.some (by decide))
#print axioms coded
end Morse7
end

end
/- End of QE7MorseCoded -/

/- Start of QE7JetMode -/
section

/-! The three code choices are treated at a common explicit complexity. This includes the exceptional row tests. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
open UnitCircleNetwork.T4.QE.Velocity.Poly7

variable {G : I → Jet ℂ → Prop} {g : ℕ → ℕ}

def clearCost (g : ℕ → ℕ) (r : ℕ) :=
  times (negCost r (rareAxisCost g r)) (times (negCost r (rareAxisCost g r))
    (negCost r (rareExtraCost g r)))
def mode0 (g : ℕ → ℕ) (r : ℕ) := times (g r) (negCost r (liveCost g r))
def mode1 (g : ℕ → ℕ) (r : ℕ) := times (g r)
  (times (clearCost g r) (times (liveCost g r) (negCost r (familyCost g r))))
def mode2 (g : ℕ → ℕ) (r : ℕ) := times (g r)
  (times (clearCost g r) (times (liveCost g r) (familyCost g r)))
def modeCost (g : ℕ → ℕ) (r : ℕ) := mode0 g r + (mode1 g r + mode2 g r)

lemma general_mode {p : A → Jet ℂ} {d₀ d₁ d₂ d₃ d₄ d₅ : ℕ} (m : Mode)
    (x : Form B d₀ (fun j => G i (p j)))
    (l : Form B d₁ (fun j => live G i (p j).x))
    (nl : Form B d₂ (fun j => ¬live G i (p j).x))
    (z : Form B d₃ (fun j => familyV G i (p j).x (p j).v.1))
    (nz : Form B d₄ (fun j => ¬familyV G i (p j).x (p j).v.1))
    (c : Form B d₅ (fun j => clear G i (p j).x)) :
    Form B (times d₀ d₂ + (times d₀ (times d₅ (times d₁ d₄)) +
       times d₀ (times d₅ (times d₁ d₃)))) (fun j => select G i m (p j)) := by
  cases m
  · exact (x.inter nl).raise (Nat.le_add_right ..)
  · exact (x.inter (c.inter (l.inter nz))).raise (le_trans (Nat.le_add_right ..) (Nat.le_add_left ..))
  · exact (x.inter (c.inter (l.inter z))).raise (le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))

lemma select_form (h : JetForm G g) (i : I) (m : Mode) (t : Tame B r)
    {p : A → Jet ℂ} (a : Clear B p) :
    Form B (modeCost g r) (fun j => select G i m (p j)) := by
  have x : Form B (g r) (fun j => G i (p j)) := h i B t _ _ _ a.x a.v a.w
  have l := live_form h i t a.x
  have z := family h i t a.x a.v.1
  have c : Form B (clearCost g r) (fun j => clear G i (p j).x) :=
    ((rare_vert_form h i t a.x.1).neg t).inter
      (((rare_horiz_form h i t a.x.2).neg t).inter ((rare_extra_form h i t a.x.1).neg t))
  exact general_mode (i:=i) (p:=p) (G:=G) m x l (l.neg t) z (z.neg t) c

lemma code_plain {p : A → Jet ℂ} (a : Clear B p) (m : Mode) :
    Plain B (fun j => code m (p j)) := by
  cases m
  · exact a.x
  · exact ⟨a.x.1,a.v.1⟩
  · exact ⟨a.x.1,a.v.2⟩

lemma modeGrowth {f : ℕ → ℕ → ℕ} (u : ∀ r, Growth (fun d => f d r)) (r : ℕ) :
    Growth (fun d => modeCost (f d) r) := by
  have v (s : ℕ) : Growth (fun d => jetValueCost (f d) s) := (u (s+2)).point
  have l (s : ℕ) : Growth (fun d => liveCost (f d) s) := (v (s+2)).high
  have n (s : ℕ) : Growth (fun d => negCost s (rareAxisCost (f d) s)) :=
    (l (s+1)).fiber.neg s
  have q : Growth (fun d => rareExtraCost (f d) r) :=
    ((broad_cost_growth (v (r+1+2))).timesG
      ((n (r+1)).timesG ((n (r+1)).timesG (l (r+1))))).project
  have c : Growth (fun d => clearCost (f d) r) :=
    (n r).timesG ((n r).timesG (q.neg r))
  have z : Growth (fun d => familyCost (f d) r) := (v (r+1)).fiber
  exact ((u r).timesG ((l r).neg r)).add (((u r).timesG (c.timesG ((l r).timesG (z.neg r)))).add
    ((u r).timesG (c.timesG ((l r).timesG z))))
#print axioms select_form
#print axioms modeGrowth
end Charges
end QE7
end

end
/- End of QE7JetMode -/

/- Start of Vel7Board -/
section


/-! Supply all six branches of the coded packet's public SparseBoard
certificate with effective degrees and fees. The qualitative results
are used only to prove exclusion of broad parameter sets. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets T4.Atoms

variable {I : Type} {V : I → Link ℂ} {g gp : Nat → Nat}

def boardDegree (g gp : Nat → Nat) : Nat :=
  twoDegree (firstLargeFormCost g)+(threeDegree (projectedFormCost gp)+
    (fourDegree (highFormCost gp)+coverageDegree (shareFormCost gp)))

def boardFee (gp : Nat → Nat) : Nat :=
  Packets.fee (QE7.pointCap (gp 2)) (QE7.pointCap (shareFormCost gp 2))

open QE7 in
theorem sparse_board (cl : Closed ℂ) (big : Large ℂ) (uniform : Uniform V)
    (marker : Bind (fun i B => Marker B (V i)))
    (right : ∀ i a q, Small (V i a q)) (middle : ∀ i a z, Small (fun q => V i a q z))
    (tame : TameLink V g) (pruned_tame : TameLink (fun i => pruned (V i)) gp) :
    ∀ i, SparseBoard (V i) (boardDegree g gp) (boardFee gp) := by
  let W := fun i => pruned (V i)
  let inf := big.infinite
  let k := pointCap (gp 2)
  let l := pointCap (shareFormCost gp 2)
  let D := boardDegree g gp
  have pruned_uniform : Uniform W := uniform.pruned cl inf
  have first_finite : ∀ i q z, Small (fun a => W i a q z) := fun i => pruned.finite (V i)
  have bounded : ∀ i, Bounded (W i) k := bounded_from_tame pruned_tame
    (fun i a q => (right i a q).sub (fun _ e => e.1))
    (fun i a z => (middle i a z).sub (fun _ e => e.1)) first_finite
  have first_form : BinaryForm (fun i => firstLarge (V i)) (firstLargeFormCost g) := by
    intro i A B r ctx p q hp hq
    exact board_first_large_form tame i ctx hp hq
  have projected_form : TameLink (fun i => Packets.projected (W i)) (projectedFormCost gp) := by
    intro i A B r ctx p q z hp hq hz
    exact board_projected_form pruned_tame i ctx hp hq hz
  have high_form : QuaternaryForm (fun i => high (W i)) (highFormCost gp) := by
    intro i A B r ctx p q z w hp hq hz hw
    exact (board_high_form pruned_tame i ctx hp hq hz hw).1
  have degree₁ : twoDegree (firstLargeFormCost g) ≤ D := Nat.le_add_right ..
  have degree₂ : threeDegree (projectedFormCost gp) ≤ D := (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  have degree₃ : fourDegree (highFormCost gp) ≤ D := (Nat.le_add_right ..).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have degree₄ : coverageDegree (shareFormCost gp) ≤ D := (Nat.le_add_left ..).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  intro i
  obtain ⟨_,t₂,c₂⟩ := uniform.fifth cl big right i
  obtain ⟨_,t₃,c₃⟩ := pruned_uniform.sixth cl big (markerPrune marker) bounded i
  obtain ⟨_,t₄,c₄⟩ := pruned_uniform.ninth cl big first_finite i
  constructor
  · intro Y Z h n u v sy sz a e
    rw [Nat.mul_right_comm]
    exact thin_two_from_form first_form i (exclude2 t₂ c₂) sy sz (a.low degree₁) (e.low degree₁)
  · intro X h n p sx a
    exact badRows k l (thin_four_from_form high_form i (exclude4 t₄ c₄) sx (a.low degree₃))
  · intro X h n p sx inj a
    exact (bounded i).rare inf l inj
      (thin_three_from_form projected_form i (exclude3 t₃ c₃) sx (a.low degree₂))
  · intro a a' b b' Y u inj e
    have z := (board_high_form pruned_tame i tame_unit (Plain.fix trivialLaw a)
      (Plain.fix _ a') (Plain.fix _ b) (Plain.fix _ b')).2 () e
    exact (bounded i).light inj (fun _ => z) e
  · intro a a' b b' Y h u inj c e
    have z := board_share_form pruned_tame i tame_plane (Plain.fix planeLaw a)
      (Plain.fix _ a') (Plain.fix _ b) (Plain.fix _ b') Plain.input
    exact (bounded i).medium l inj c (cover_from_form z e degree₄)
  · intro a a' b b' Y n u inj sy
    exact (bounded i).large l inj sy

open QE7 in
theorem board_degree_growth {g gp : Nat → Nat → Nat}
    (f : ∀ r, Growth (fun d => g d r)) (p : ∀ r, Growth (fun d => gp d r)) :
    Growth (fun d => boardDegree (g d) (gp d)) := by
  have first (r : Nat) : Growth (fun d => firstLargeFormCost (g d) r) := (f (r+2)).high
  have high (r : Nat) : Growth (fun d => highFormCost (gp d) r) := (share_form_cost_growth p (r+2)).high
  have thick (r : Nat) : Growth (fun d => thickFormCost (gp d) r) :=
    broad_cost_growth (share_form_cost_growth p (r+2))
  have proj (r : Nat) : Growth (fun d => projectedFormCost (gp d) r) := (thick (r+2)).point
  exact (two_degree_growth first).add ((three_degree_growth proj).add
    ((four_degree_growth high).add (coverage_growth (share_form_cost_growth p))))

open QE7 in
theorem board_fee_growth {gp : Nat → Nat → Nat} (p : ∀ r, Growth (fun d => gp d r)) :
    Growth (fun d => boardFee (gp d)) := by
  have k := (p 2).cap
  have l := (share_form_cost_growth p 2).cap
  exact (((Growth.const 4).add ((Growth.const 3).mul (k.mul (k.mul (k.mul k))))).add
    (l.mul (k.mul k))).add (k.mul k)

#print axioms sparse_board
#print axioms board_degree_growth
#print axioms board_fee_growth
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Board -/

/- Start of Chord7JetSites -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

/-- Only sites and actual centers are unknowns. -/
abbrev Vars (K : Type) (A : Finset (M2.Row α)) :=
  ((i : sites A) → K × K) × ((e : A) → K × K)

abbrev Rows (K : Type) (A : Finset (M2.Row α)) :=
  (e : A) → (i : M2.supp e.val) → K

def site (i : α) : Vars K A →ₗ[K] K × K where
  toFun z := if hi : i ∈ sites A then z.1 ⟨i,hi⟩ else 0
  map_add' _ _ := by by_cases hi : i ∈ sites A <;> simp [hi]
  map_smul' _ _ := by by_cases hi : i ∈ sites A <;> simp [hi]

def center (e : M2.Row α) : Vars K A →ₗ[K] K × K where
  toFun z := if he : e ∈ A then z.2 ⟨e,he⟩ else 0
  map_add' _ _ := by by_cases he : e ∈ A <;> simp [he]
  map_smul' _ _ := by by_cases he : e ∈ A <;> simp [he]

def slot (K : Type) [Field K] (A : Finset (M2.Row α)) :
    Vars K A →ₗ[K] (α × Fin 2 → K) where
  toFun z i := A2.split (site i.1 z) i.2
  map_add' x y := by
    ext i
    simp only [map_add,Pi.add_apply]
    unfold A2.split
    split <;> rfl
  map_smul' r x := by
    ext i
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    unfold A2.split
    split <;> rfl

def rangeSlots (A : Finset (M2.Row α)) := sites A ×ˢ (univ : Finset (Fin 2))

def chordDiff (P : α → K × K) (i j : α) : Vars K A →ₗ[K] K where
  toFun z := A2.value (P i - P j) (site i z - site j z)
  map_add' x y := by simp [A2.value]; ring
  map_smul' r x := by simp [A2.value]; ring

def incidence (A : Finset (M2.Row α)) (P : α → K × K) (C : M2.Row α → K × K) :
    Quad K (Vars K A) (Rows K A) where
  J := {
    toFun := fun z e i => A2.value (P i.val - C e.val) (site i.val z - center e.val z)
    map_add' := by intros; ext; simp [A2.value]; ring
    map_smul' := by intros; ext; simp [A2.value]; ring
  }
  B := {
    toFun := fun y => {
      toFun := fun z e i => (site i.val y - center e.val y).1 * (site i.val z - center e.val z).2
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring
    }
    map_add' := by intros; apply LinearMap.ext; intro y; funext e i; simp; ring
    map_smul' := by intros; apply LinearMap.ext; intro y; funext e i; simp; ring
  }

theorem incidence_ker {z : Vars K A} : (incidence A P C).J z = 0 ↔
    ∀ e ∈ A, ∀ i ∈ M2.supp e, A2.value (P i - C e) (site i z - center e z) = 0 := by
  constructor
  · intro h e he i hi
    exact congrFun (congrFun h ⟨e,he⟩) ⟨i,hi⟩
  exact fun h => funext fun e => funext fun i => h e.val e.property i.val i.property

#print axioms incidence_ker
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetSites -/

/- Start of Chord7RichGuard -/
section

/-! A component test at a sampled target is a finite disjunction of
equalities guarded by nonvanishing after specialization. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
variable {M : Law X} {f : room X → ℂ}

def atomCost (d : ℕ) := times (pointCost (d+1)) (d+1)
def projectTests (d : ℕ) := QE7.branch (decisionCost d) (atomCost d)
def testDegree (d : ℕ) := showCost (projectTests d)

lemma active_form (h : M.more.more.ok d f) :
    Form M (pointCost (d+1)) (active f) :=
  point_ex (fun x z => f ((x,z.1),z.2) ≠ 0) (M.more.more.ne_zero h)

lemma branch_form (h : M.more.more.ok d f) (z : Pt ℂ) :
    Form M (atomCost d) (fun x => active f x ∧ f ((x,z.1),z.2) = 0) :=
  (active_form h).inter (M.eq_zero (target_value h z))

theorem product_form {s : Finset (room X → ℂ)} (size : s.card ≤ decisionCost d)
    (ok : ∀ f ∈ s, M.more.more.ok d f) (z : Pt ℂ) :
    Form M (projectTests d) (fun x => product s x z = 0) := by
  have h := Form.some s size _ (fun f m => branch_form (ok f m) z)
  apply h.congr
  intro x
  rw [product,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨f,m,u,n⟩
    exact ⟨f,mem_filter.mpr ⟨m,u⟩,n⟩
  rintro ⟨f,m,n⟩
  exact ⟨f,(mem_filter.mp m).1,(mem_filter.mp m).2,n⟩

theorem project_image {J : X → Y → Z → Prop} {q : Y → Pt ℂ} {r : Z → Pt ℂ} {j : ℕ}
    (input : ProjectInput J q r j d) :
    ImageInput J q r j (mainDegree d) (testDegree d) := by
  intro f b n
  obtain ⟨p,x₀,h,sp,hit⟩ := input f b n
  obtain ⟨s,size,ok,same⟩ := h.decision
  exact ⟨product s,x₀,factor_degree size ok,product_nonzero ok,
    fun x y z i e => sparse_product size ok same sp x (r z) (hit x y z i e),
    Morse7.display (fun z => product_form size ok (r z))⟩

#print axioms project_image
end Chord7.Rich

end
end
/- End of Chord7RichGuard -/

/- Start of Vel7MorseAssembly -/
section




/-! The coded-occupancy output feeds the actual pruned track and its
balanced-cell estimate. All coefficients have polynomial growth. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Cutting Packets Occ.Velocity7 QE7

variable {I : Type} {sl : RealSlice ℂ} {V : I → Link ℂ}

def TrackDisplayAt (V : I → Link ℂ) (D : ℕ) : Prop :=
  ∀ (i : I) {X Y : Type} (p : X → Pt ℂ) (u : Y → Pt ℂ),
    ∃ x : X × X → Morse7.Room (Fin 8),
      Nonempty (Morse7.Display x (Morse7.trackMatrix (V i) p u) D)

theorem morse_coded_finish (board m D A : Nat)
    (bd : ∀ i, SparseBoard (V i) board m) (displays : TrackDisplayAt V D) :
    CodedFinish sl V board velocityExponent A (100*velocityExponent)
      (Morse7.trackCost (Morse7.tariff 8 D) m A) := by
  intro i X Y Z H R aux n h table _ _ injective includes U budget pu qu ru
  obtain ⟨x,c⟩ := displays i aux R.q
  exact Morse7.coded (bd i) table.xs.some table.ys.some table.zs.some table.lat
    table.pos injective table.sep.inj.2.1 includes
    (by norm_num [velocityExponent]) budget pu qu ru (x:=x) c

theorem morse_busy_coded (d a₀ a board m D : Nat)
    (geometry : CodedOffers sl V d a₀ a board)
    (supports : ∀ j, SupportPrice sl j ((j+2)^a) 342)
    (bd : ∀ i, SparseBoard (V i) board m) (displays : TrackDisplayAt V D) :
    BusyCodedAt sl V (100*velocityExponent)
      (Morse7.trackCost (Morse7.tariff 8 D) m (codedCoefficient d a₀ a)) :=
  coded_price_from_occupancy d a₀ a board geometry supports (morse_coded_finish board m D _ bd displays)

theorem morse_busy_coded_increase {s C D : Nat} (c : BusyCodedAt sl V s C) (le : C ≤ D) :
    BusyCodedAt sl V s D := by
  intro i X Y Z H R aux n h t b dn inj inc
  exact velocity_cost_increase (c i t b dn inj inc) le

theorem tariff8_growth {g : Nat → Nat} (h : Growth g) :
    Growth (fun d => Morse7.tariff 8 (g d)) := by
  have shifted : Growth (fun d => 6*8^2+2*g d) :=
    (Growth.const _).add ((Growth.const 2).mul h)
  have base : Growth (fun d => 2*((6*8^2+2*g d)+2*8)+2) :=
    ((Growth.const 2).mul (shifted.add (Growth.const _))).add (Growth.const 2)
  exact (Growth.const _).add (h.mul (base.powerN 8))

theorem track_cost_growth {T m A : Nat → Nat} (t : Growth T) (g : Growth m) (a : Growth A) :
    Growth (fun d => Morse7.trackCost (T d) (m d) (A d)) := by
  have ct := Growth.const 2
  have l : Growth (fun d => Cutting.price 1 (m d)) := by
    simpa only [Cutting.price] using
      (Growth.const 4).mul ((((Growth.one.mul g).add Growth.one).add g).powerN 2)
  have cost {V : Nat → Nat} (v : Growth V) : Growth (fun d => Morse7.cost (T d) (m d) (V d)) :=
    (ct.mul (l.mul ct)).add
      (((ct.mul t).add Growth.one).mul (Growth.one.add ((v.add Growth.one).mul ct))) |>.add
      ((ct.mul t).mul g)
  have value := (ct.mul (g.powerN 2)).mul a
  exact ct.mul ((ct.mul (ct.mul (cost value))).add (ct.mul a))

theorem codedCoefficient_growth (a₀ a : Nat) : Growth (fun d => codedCoefficient d a₀ a) :=
  ⟨_,fun _ => codedCoefficient_polynomial _ a₀ a⟩

#print axioms morse_coded_finish
#print axioms morse_busy_coded
#print axioms track_cost_growth
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7MorseAssembly -/

/- Start of Chord7JetBudget -/
section


open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}

/-- At one place and one core. -/
structure Meter (p : Spot K) (X : Type) [AddCommGroup X] [Module K X] where
  low : X → ℕ → Prop
  zero : ∀ n, low 0 n
  grow : ∀ {x a b}, low x a → a ≤ b → low x b
  plus : ∀ {x y a}, low x a → low y a → low (x+y) a
  times : ∀ {r : K} {x a b}, poleAt p r ≤ a → low x b → low (r • x) (a+b)

abbrev Meters (L : Finset (Spot K)) (X : Type) [AddCommGroup X] [Module K X] :=
  (p : L) → ℕ → Meter p.val X

def core (m : Meters L X) (p : L) (R h : ℕ) := m p (h/R)

def budget (B R : ℕ) (b : L → ℕ) := R*B + ∑ p, b p

def Indep (M : X →ₗ[K] Y) [Fintype I] (C : I → Y) : Prop :=
  ∀ (x : X) (z : I → K), M x + ∑ i, z i • C i = 0 → x = 0 ∧ z = 0

def Plain (M : X →ₗ[K] Y) (mx : Meters L X) (my : Meters L Y)
    (b : L → ℕ) (F : ℕ) : Prop :=
  ∀ (p : L) (h : ℕ), b p ≤ h → ∀ (x : X) (Z : ℕ),
    (my p h).low (M x) Z → (mx p h).low x (Z + F*h)

def Extra (M : X →ₗ[K] Y) (my : Meters L Y) (b₀ : L → ℕ) (T B F : ℕ) (Z : Finset Y) : Prop :=
  ∀ (R : ℕ), 0 < R → ∀ (b : L → ℕ), (∀ p, R*b₀ p ≤ b p) →
    ∀ {I : Type} [Fintype I] (C : I → Y), Fintype.card I ≤ T → Indep M C →
    (∀ i, C i ∈ Z) →
    (∀ p h, b p ≤ h → ∀ i, (core my p R h).low (C i) h) →
    ∃ b' : L → ℕ, (∀ p, b p ≤ b' p) ∧ budget B R b' ≤ F * budget B R b ∧
    ∀ p h, b' p ≤ h → ∀ (x : X) (z : I → K) (Z : ℕ),
      (core my p R h).low (M x + ∑ i, z i • C i) Z →
      ∀ i, poleAt p.val (z i) ≤ Z + h

#print Extra
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetBudget -/

/- Start of Chord7JetEdges -/
section


open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K]
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K}

structure Waves (A : Finset (M2.Row α)) (P : α → K × K) (C : M2.Row α → K × K)
    (c : Jac7.Coeff α K) (d : M2.Row α → α → K) (B : ℕ) : Prop where
  spread : Jac7.Strong A c
  small : ∀ e ∈ A, ∀ i ∈ M2.supp e, ∀ j, height (c e i j) ≤ 10*B
  aux : ∀ e ∈ A, ∀ i ∈ M2.supp e, d e i ≠ 0 ∧ height (d e i) ≤ 8*B
  eq : ∀ e ∈ A, ∀ Q : α → K × K, ∀ Z : K × K,
    (∑ i ∈ M2.supp e, A1.row (fun x => A2.split (Q x)) c e i) =
      ∑ i ∈ M2.supp e, A2.value (P i - C e) (Q i - Z) * d e i

theorem waves (pack : Packed A) (a : Chassis A M2.supp (sites A) P C B) :
    ∃ c d, Waves A P C c d B := by
  obtain ⟨c,r,s,d,q,t⟩ := Jac7.wave_system pack a
  exact ⟨c,d,r,s,q,t⟩

structure EdgeLow (P : α → K × K) (C : M2.Row α → K × K)
    (c : Jac7.Coeff α K) (d : M2.Row α → α → K)
    (p : Spot K) (e : M2.Row α) (h : ℕ) : Prop where
  left : poleAt p (C e).1 ≤ h
  right : poleAt p (C e).2 ≤ h
  solve : ∃ i ∈ M2.supp e, ∃ j ∈ M2.supp e, i ≠ j ∧
    poleAt p ((det (P i - C e) (P j - C e))⁻¹) ≤ h
  coeff : ∀ i ∈ M2.supp e, ∀ j, poleAt p (c e i j) ≤ h
  aux : ∀ i ∈ M2.supp e, poleAt p (d e i) ≤ h ∧ poleAt p ((d e i)⁻¹) ≤ h

theorem Waves.edgePrice (w : Waves A P C c d B) (pack : Packed A)
    (a : Chassis A M2.supp (sites A) P C B) (e : M2.Row α) (he : e ∈ A) :
    ∃ Z : Type, ∃ _ : Fintype Z, 0 < Fintype.card Z ∧ Fintype.card Z ≤ 15 ∧
    ∃ f : Z → K, (∀ z, height (f z) ≤ 10*B) ∧
      ∀ p h, (∀ z, poleAt p (f z) ≤ h) → EdgeLow P C c d p e h := by
  have card := Jac7.sizes pack he
  obtain ⟨i,j,t,ij,_,_,row⟩ := card_eq_three.mp card
  have hi : i ∈ M2.supp e := by simp [row]
  have hj : j ∈ M2.supp e := by simp [row]
  let v := (det (P i - C e) (P j - C e))⁻¹
  have cheap : height v ≤ 10*B := by
    unfold v
    rw [Anchor.price_inv]
    exact ((short.minus (a.points i (support he hi)) (a.centers e he)).minor
      (short.minus (a.points j (support he hj)) (a.centers e he))).trans (by omega)
  let Z := Fin 3 ⊕ (M2.supp e × Fin 2) ⊕ (M2.supp e × Fin 2)
  let f : Z → K := Sum.elim ![(C e).1,(C e).2,v] (Sum.elim
    (fun l => c e l.1.val l.2)
    (fun l => if l.2=0 then d e l.1.val else (d e l.1.val)⁻¹))
  have size : Fintype.card Z = 15 := by simp [Z,card]
  refine ⟨Z,inferInstance,by omega,by omega,f,?_,?_⟩
  · intro l
    rcases l with l | l | l
    · fin_cases l
      · exact (a.centers e he).1.trans (by omega)
      · exact (a.centers e he).2.trans (by omega)
      exact cheap
    · exact w.small e he _ l.1.property _
    have r := (w.aux e he _ l.1.property).2
    simp only [f,Sum.elim_inr]
    split
    · exact r.trans (by omega)
    rw [Anchor.price_inv]
    exact r.trans (by omega)
  intro p h r
  exact ⟨r (.inl 0),r (.inl 1),⟨i,hi,j,hj,ij,r (.inl 2)⟩,
    fun i hi j => r (.inr (.inl (⟨i,hi⟩,j))),
    fun i hi => ⟨r (.inr (.inr (⟨i,hi⟩,0))),r (.inr (.inr (⟨i,hi⟩,1)))⟩⟩

#print axioms Waves.edgePrice
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetEdges -/

/- Start of Chord7RichGrowth -/
section


/-! A single polynomial charge pays for the support cap and both
numerical coefficients in the incidence estimate. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}

def variableA (e d : ℕ) := allowance e + (allowance e + tariff 12 d)*2
def variableB (e d : ℕ) := (allowance e*tariff 12 d + tariff 12 d + 1)*2^12
def fullCost (d : ℕ) := enlarged (mainDegree d) +
  variableA (mainDegree d) (testDegree d) + variableB (mainDegree d) (testDegree d)

lemma pow_growth {f : ℕ → ℕ} (u : Growth f) (i : ℕ) : Growth (fun d => (f d)^i) := by
  obtain ⟨a,v⟩ := u
  refine ⟨a*i,fun d => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (v d) i

lemma decision_growth {f : ℕ → ℕ} (u : Growth f) :
    Growth (fun d => decisionCost (f d)) := u.mul (u.add Growth.one)

lemma test_growth : Growth testDegree := by
  have a := Growth.self.add Growth.one
  have b := (decision_growth Growth.self).branchG (a.project.project.timesG a)
  exact ((Growth.const 2).mul b).add (decision_growth b)

lemma bill_growth {f : ℕ → ℕ} (u : Growth f) (i : ℕ) :
    Growth (fun d => Morse7.bill i (f d)) :=
  pow_growth (((Growth.const 2).mul (u.add (Growth.const (2*i)))).add (Growth.const 2)) i

lemma tariff_growth {f : ℕ → ℕ} (u : Growth f) (i : ℕ) :
    Growth (fun d => tariff i (f d)) := by
  have b := Growth.const (6*i^2)
  exact (bill_growth b i).add (u.mul (bill_growth (b.add ((Growth.const 2).mul u)) i))

theorem full_growth : Growth fullCost := by
  have e : Growth mainDegree := (decision_growth Growth.self).mul (Growth.self.add Growth.self)
  have a := allow_growth e
  have t := tariff_growth test_growth 12
  have c := a.add ((a.add t).mul (Growth.const 2))
  have b := (((a.mul t).add t).add Growth.one).mul (Growth.const (2^12))
  exact ((enlarge_growth e).add c).add b

lemma input_raise {J : X → Y → Z → Prop} {q : Y → Pt ℂ} {r : Z → Pt ℂ} {j : ℕ}
    (input : ProjectInput J q r j d) (le : d ≤ u) : ProjectInput J q r j u := by
  intro f hf nz
  obtain ⟨p,x,h,sp,t⟩ := input f hf nz
  exact ⟨p,x,h.raise le,sp,t⟩

theorem exponent (b : ℕ) :
    ∃ a : ℕ, ∀ d j, fullCost ((d+j+2)^b) ≤ (d+j+2)^a := by
  obtain ⟨a,h⟩ := full_growth
  refine ⟨(b+2)*a,fun d j => ?_⟩
  have k : 2 ≤ d+j+2 := by omega
  have p : 0 < (d+j+2)^b := pow_pos (by omega) b
  rw [pow_mul,pow_add]
  apply (h _).trans
  apply Nat.pow_le_pow_left
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k 2))
  norm_num
  omega

#print axioms exponent
end Chord7.Rich

end
end
/- End of Chord7RichGrowth -/

/- Start of Vel7Join -/
section




/-! Assemble quantitative velocity with costs uniform in the control
sheets and in the physical table. -/
open scoped Classical
noncomputable section
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets QE7 Occ.Velocity7

variable {sl : RealSlice ℂ}

private theorem widen_cover {P : Pt ℂ → Prop} {k l : Nat} (cover : Within P k) (le : k ≤ l) :
    Within P l := by
  obtain ⟨f,d,n,hit⟩ := cover
  exact ⟨f,upPlane d le,n,hit⟩

def velocityLink (cl : Closed ℂ) (inf : Unbounded ℂ) (d : Nat) (m : Mode) :
    Sheets ℂ d → Link ℂ :=
  coded (useful (frontLaw cl inf d) (backLaw cl inf d))
    (graph (frontLaw cl inf d) (backLaw cl inf d)) m

theorem velocity_from_forms (cl : Closed ℂ) (big : Large ℂ) (a₀ a : Nat)
    (g f b : Nat → Nat → Nat)
    (graph_growth : ∀ r, Growth (fun d => g d r))
    (front_growth : ∀ r, Growth (fun d => f d r))
    (back_growth : ∀ r, Growth (fun d => b d r))
    (graph_form : ∀ d, GraphForm (frontLaw cl big.infinite d) (backLaw cl big.infinite d) (g d))
    (front_prime : ∀ d, PrimeForm (frontLaw cl big.infinite d).one (f d))
    (back_prime : ∀ d, PrimeForm (backLaw cl big.infinite d).one (b d))
    (supports : ∀ j, SupportPrice sl j ((j+2)^a) 342)
    (physical : ∀ d, GraphOffers sl (frontLaw cl big.infinite d) (backLaw cl big.infinite d) d a)
    (board fee display : Nat → Nat) (fee_growth : Growth fee) (display_growth : Growth display)
    (coded_geometry : ∀ d m, CodedOffers sl (velocityLink cl big.infinite d m) d a₀ a (board d))
    (board_supply : ∀ d m i, SparseBoard (velocityLink cl big.infinite d m i) (board d) (fee d))
    (display_supply : ∀ d m, TrackDisplayAt (velocityLink cl big.infinite d m) (display d)) :
    ∃ c : Nat, ∀ d, AtVelocity7 sl d (100*velocityExponent) ((d+2)^c) := by
  have proj := projection_cost_growth graph_growth 2
  obtain ⟨k,pk⟩ := proj.mul proj
  obtain ⟨cr,pr⟩ := rare_price_growth (useful_cost_growth graph_growth)
  have roots := Growth.self.mul Growth.self
  obtain ⟨cd,pd⟩ := dark_price_growth front_growth roots
  obtain ⟨ce,pe⟩ := dark_price_growth back_growth roots
  obtain ⟨ct,pt⟩ := track_cost_growth (tariff8_growth display_growth) fee_growth
    (codedCoefficient_growth a₀ a)
  let e := max cr (max ct (max cd ce))
  refine ⟨assemblyExponent k a e,?_⟩
  intro d
  have pos : 0 < d+2 := by omega
  have lift {i : Nat} (le : i ≤ e) : (d+2)^i ≤ (d+2)^e := Nat.pow_le_pow_right pos le
  have rare_bound : rarePrice (usefulCost (g d)) ≤ (d+2)^e :=
    (pr d).trans (lift (le_max_left ..))
  have left_bound : darkPrice (f d) (d*d) ≤ (d+2)^e :=
    (pd d).trans (lift ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))))
  have right_bound : darkPrice (b d) (d*d) ≤ (d+2)^e :=
    (pe d).trans (lift ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  have coded_bound : Morse7.trackCost (Morse7.tariff 8 (display d)) (fee d)
      (codedCoefficient d a₀ a) ≤ (d+2)^e :=
    (pt d).trans (lift ((le_max_left ..).trans (le_max_right ..)))
  have cap_left : ∀ i, AtMost (tag (frontLaw cl big.infinite d).one i) (d*d) :=
    scalar_tag_cap cl big.infinite (fun i : Sheets ℂ d => i.1.1)
  have cap_right : ∀ i, AtMost (tag (backLaw cl big.infinite d).one i) (d*d) :=
    scalar_tag_cap cl big.infinite (fun i : Sheets ℂ d => i.2.1)
  refine quantitative_velocity cl big.infinite (Nat.le_mul_of_pos_left _ (by decide))
    d _ k a e (pk d) (sparse_cover cl big.infinite (graph_form d)) (physical d) supports
    ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨p,q,t,z,l,r,u⟩ := rare_caps cl big (useful_form (graph_form d)) i
    exact ⟨p,q,t,z.trans rare_bound,l,r,u⟩
  · intro m
    exact morse_busy_coded_increase
      (morse_busy_coded d a₀ a (board d) (fee d) (display d) (coded_geometry d m)
        supports (board_supply d m) (display_supply d m)) coded_bound
  · exact fun i => widen_cover (dark_cover cl big (front_prime d) cap_left i) left_bound
  · exact fun i => widen_cover (dark_cover cl big (back_prime d) cap_right i) right_bound

#print axioms velocity_from_forms
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Join -/

/- Start of Chord7JetMeter -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}

def rootMap (Q : Quad K V W) (p : V →ₗ[K] U → K) (D : Finset U) :
    V →ₗ[K] (W × (D → K)) where
  toFun x := (Q.J x,fun i => p x i.val)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

namespace Meter
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {p : Spot K} (m : Meter p X) {x y : X} {a d : ℕ}

theorem neg (h : m.low x a) : m.low (-x) a := by
  have z : poleAt p (-1) ≤ 0 := by
    simpa using Places7.sub_le (F:=K) (p:=p) (a:=0) (x:=0) (y:=1) (by simp) (by simp)
  simpa using m.times z h

theorem minus (h : m.low x a) (g : m.low y a) : m.low (x-y) a := by
  rw [sub_eq_add_neg]
  exact m.plus h (m.neg g)

theorem total (s : Finset I) {f : I → X} (h : ∀ i ∈ s, m.low (f i) a) :
    m.low (∑ i ∈ s, f i) a := by
  induction s using Finset.induction_on with
  | empty => simpa using m.zero a
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact m.plus (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

def array (I : Type) : Meter p (I → X) where
  low x n := ∀ i, m.low (x i) n
  zero n _ := m.zero n
  grow h le i := m.grow (h i) le
  plus h g i := m.plus (h i) (g i)
  times r h i := m.times r (h i)

def extra : Meter p (X × K) where
  low x n := m.low x.1 n ∧ poleAt p x.2 ≤ n
  zero n := ⟨m.zero n,by simp⟩
  grow h le := ⟨m.grow h.1 le,h.2.trans le⟩
  plus h g := ⟨m.plus h.1 g.1,Places7.add_le h.2 g.2⟩
  times r h := ⟨m.times r h.1,Places7.mul_le r h.2⟩

end Meter

#print axioms rootMap
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetMeter -/

/- Start of Local7Meters -/
section


/-! Two coordinate meters on the actual sites, actual centers, incidence rows and fixed pins. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7
variable [DecidableEq α]

def varMeter (A : Finset (M2.Row α)) (u : P → α → ℕ) (v : P → M2.Row α → ℕ) :
    Meters P (Vars F A) := fun p h => {
  low := fun x n =>
    (∀ i : sites A, u p i.val ≤ h →
      poleAt p.val (x.1 i).1 ≤ n ∧ poleAt p.val (x.1 i).2 ≤ n) ∧
    (∀ e : A, Inside M2.supp (u p) (v p) h e.val →
      poleAt p.val (x.2 e).1 ≤ n ∧ poleAt p.val (x.2 e).2 ≤ n)
  zero := by intro n; constructor <;> intro i m <;> simp
  grow := fun f g =>
    ⟨fun i m => ⟨(f.1 i m).1.trans g,(f.1 i m).2.trans g⟩,
     fun e m => ⟨(f.2 e m).1.trans g,(f.2 e m).2.trans g⟩⟩
  plus := fun f g =>
    ⟨fun i m => ⟨add_le (f.1 i m).1 (g.1 i m).1,add_le (f.1 i m).2 (g.1 i m).2⟩,
     fun e m => ⟨add_le (f.2 e m).1 (g.2 e m).1,add_le (f.2 e m).2 (g.2 e m).2⟩⟩
  times := fun f g =>
    ⟨fun i m => ⟨mul_le f (g.1 i m).1,mul_le f (g.1 i m).2⟩,
     fun e m => ⟨mul_le f (g.2 e m).1,mul_le f (g.2 e m).2⟩⟩
}

def rowMeter (A : Finset (M2.Row α)) (W : Finset (α × Fin 2))
    (u : P → α → ℕ) (v : P → M2.Row α → ℕ) :
    Meters P (Rows F A × (W → F)) := fun p h => {
  low := fun y n =>
    (∀ e : A, Inside M2.supp (u p) (v p) h e.val → ∀ i, poleAt p.val (y.1 e i) ≤ n) ∧
    ∀ w, poleAt p.val (y.2 w) ≤ n
  zero := by intro n; constructor <;> intros <;> simp
  grow := fun f g => ⟨fun e m i => (f.1 e m i).trans g,fun w => (f.2 w).trans g⟩
  plus := fun f g => ⟨fun e m i => add_le (f.1 e m i) (g.1 e m i),fun w => add_le (f.2 w) (g.2 w)⟩
  times := fun f g => ⟨fun e m i => mul_le f (g.1 e m i),fun w => mul_le f (g.2 w)⟩
}
#print axioms varMeter
#print axioms rowMeter
end Panel5.Block7.Places7
end

end
/- End of Local7Meters -/

/- Start of Chord7JetEdgePrice -/
section


open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K]
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K}

variable [Algebra ℂ K] [IsScalarTower ℂ RF K]

theorem Waves.edge_price (w : Waves A P C c d B) (pack : Packed A)
    (a : Chassis A M2.supp (sites A) P C B) (L : Finset (Spot K)) :
    ∃ z : M2.Row α → K, ∀ e ∈ A, height (z e) ≤ 150*B ∧
      ∀ p : L, EdgeLow P C c d p.val e (poleAt p.val (z e)) := by
  have h (e : M2.Row α) (he : e ∈ A) : ∃ z : K, height z ≤ 150*B ∧
      ∀ p : L, EdgeLow P C c d p.val e (poleAt p.val z) := by
    obtain ⟨Z,fz,_,b,f,lo,v⟩ := w.edgePrice pack a e he
    obtain ⟨z,cost,r⟩ := simultaneous L f b lo
    exact ⟨z,cost,fun p => v p.val _ (r p)⟩
  choose! z cost clean using h
  exact ⟨z,fun e he => ⟨cost e he,clean e he⟩⟩

#print axioms Waves.edge_price
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetEdgePrice -/

/- Start of Chord7JetInitial -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K]
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K}

theorem normals {u v z : K × K} (h : det u v ≠ 0)
    (a : A2.value u z = 0) (b : A2.value v z = 0) : z = 0 := by
  have r : det u v * z.1 = 0 := by
    unfold A2.det
    unfold A2.value at a b
    linear_combination v.1*a-u.1*b
  have t : det u v * z.2 = 0 := by
    unfold A2.det
    unfold A2.value at a b
    linear_combination -v.2*a+u.2*b
  exact Prod.ext ((mul_eq_zero.mp r).resolve_left h) ((mul_eq_zero.mp t).resolve_left h)

theorem separate (pack : Packed A) (a : Chassis A M2.supp (sites A) P C B) :
    Separates (incidence A P C) (slot K A) (rangeSlots A) := by
  intro z ker sub
  have hz (i) (hi : i ∈ sites A) : site i z = 0 := by
    exact Prod.ext (sub (i,0) (mem_product.mpr ⟨hi,mem_univ _⟩))
      (sub (i,1) (mem_product.mpr ⟨hi,mem_univ _⟩))
  apply Prod.ext
  · funext i
    simpa [site,i.property] using hz i.val i.property
  funext e
  have h (i) (hi : i ∈ M2.supp e.val) : A2.value (P i - C e.val) (-center e.val z) = 0 := by
    simpa [hz i (support e.property hi)] using incidence_ker.mp ker e.val e.property i hi
  obtain ⟨i,j,t,ij,_,_,row⟩ := card_eq_three.mp (Jac7.sizes pack e.property)
  have hi : i ∈ M2.supp e.val := by simp [row]
  have hj : j ∈ M2.supp e.val := by simp [row]
  have v := normals (a.indep e.property hi hj ij (support e.property)) (h i hi) (h j hj)
  simpa [center,e.property] using v

theorem initial (pack : Packed A) (a : Chassis A M2.supp (sites A) P C B)
    (cap : Jac7.Bound A P C T) :
    ∃ D ⊆ rangeSlots A, D.card ≤ T ∧ Chart (incidence A P C) (slot K A) D := by
  have sep := separate pack a
  obtain ⟨D,m,h⟩ := sep.subchart
  refine ⟨D,m,?_,h⟩
  rw [h.rank]
  let M := LinearMap.ker (incidence A P C).J
  let q := fun i j => (LinearMap.proj (i,j)).comp ((slot K A).comp M.subtype)
  refine cap (q:=q) ?_ ?_
  · intro z test
    apply Subtype.ext
    refine sep z.val z.property ?_
    intro i hi
    exact test i.1 (mem_product.mp hi).1 i.2
  intro z e he
  refine ⟨center e z.val,?_⟩
  intro i hi
  exact incidence_ker.mp (show (incidence A P C).J z.val = 0 from z.property) e he i hi

#print axioms initial
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetInitial -/

/- Start of Local7Center -/
section



/-! Exact two-normal elimination and the cost of reconstructing actual
center coefficients on a core edge. -/
open Finset Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option linter.unusedSectionVars false

variable {K α : Type} [Field K]

def solveCenter (u v : K × K) (a b : K) : K × K :=
  ((v.1*a-u.1*b)*(det u v)⁻¹,(u.2*b-v.2*a)*(det u v)⁻¹)

theorem solveCenter_left {u v : K × K} {a b : K} (ne : det u v ≠ 0) :
    A2.value u (solveCenter u v a b) = a := by
  unfold A2.value solveCenter
  dsimp
  field_simp [ne]
  unfold A2.det
  ring

theorem solveCenter_right {u v : K × K} {a b : K} (ne : det u v ≠ 0) :
    A2.value v (solveCenter u v a b) = b := by
  unfold A2.value solveCenter
  dsimp
  field_simp [ne]
  unfold A2.det
  ring

theorem solveCenter_exact {u v z : K × K} {a b : K} (ne : det u v ≠ 0)
    (ha : A2.value u z = a) (hb : A2.value v z = b) :
    z = solveCenter u v a b := by
  have e₁ : det u v * z.1 = v.1*a-u.1*b := by
    unfold A2.det A2.value at *
    linear_combination v.1*ha-u.1*hb
  have e₂ : det u v * z.2 = u.2*b-v.2*a := by
    unfold A2.det A2.value at *
    linear_combination u.2*hb-v.2*ha
  apply Prod.ext
  · change z.1 = (v.1*a-u.1*b)*(det u v)⁻¹
    rw [←e₁]
    field_simp [ne]
  · change z.2 = (u.2*b-v.2*a)*(det u v)⁻¹
    rw [←e₂]
    field_simp [ne]

theorem value_sub_center (u q z : K × K) : A2.value u (q-z) = A2.value u q-A2.value u z := by
  unfold A2.value
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

theorem center_from_weighted {S : Finset α} (size : S.card = 3)
    (n q : S → K × K) (d r : S → K)
    (indep : ∀ i j, i ≠ j → det (n i) (n j) ≠ 0) (hn : ∀ i, d i ≠ 0)
    (balance : ∀ z : K × K, (∑ i : S, (A2.value (n i) (q i-z)+r i)*d i) = 0) :
    ∃ z : K × K, ∀ i : S, A2.value (n i) (q i-z)+r i = 0 := by
  let L := (univ : Finset S)
  have sz : L.card = 3 := by simpa only [L,card_univ,Fintype.card_coe] using size
  obtain ⟨i,j,k,ij,ik,jk,listing⟩ := card_eq_three.mp sz
  let a := fun i => A2.value (n i) (q i)+r i
  let z := solveCenter (n i) (n j) (a i) (a j)
  have lu : A2.value (n i) (q i-z)+r i = 0 := by
    have h : A2.value (n i) z = a i := solveCenter_left (indep i j ij)
    rw [value_sub_center,h]
    dsimp [a]
    ring
  have ru : A2.value (n j) (q j-z)+r j = 0 := by
    have h : A2.value (n j) z = a j := solveCenter_right (indep i j ij)
    rw [value_sub_center,h]
    dsimp [a]
    ring
  have mid : A2.value (n k) (q k-z)+r k = 0 := by
    have h := balance z
    change (∑ e ∈ L, (A2.value (n e) (q e-z)+r e)*d e) = 0 at h
    rw [listing,sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton,
      lu,ru,zero_mul,zero_mul,zero_add,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (hn k)
  refine ⟨z,?_⟩
  intro e
  have member : e ∈ L := mem_univ _
  rw [listing] at member
  simp only [mem_insert,mem_singleton] at member
  rcases member with rfl | rfl | rfl
  · exact lu
  · exact ru
  · exact mid

variable [Algebra RF K] [FiniteDimensional RF K] [Algebra ℂ K] [IsScalarTower ℂ RF K]

theorem normal_value_bound (p : Spot K) {n q : K × K} {H Z : Nat}
    (a : poleAt p n.1 ≤ H) (b : poleAt p n.2 ≤ H)
    (u : poleAt p q.1 ≤ Z) (v : poleAt p q.2 ≤ Z) :
    poleAt p (A2.value n q) ≤ H+Z := by
  unfold A2.value
  exact Places7.add_le (Places7.mul_le b u) (Places7.mul_le a v)

theorem EdgeLow.grow [DecidableEq α]
    {P : α → K × K} {C : M2.Row α → K × K} {c : Jac7.Coeff α K}
    {d : M2.Row α → α → K} {p : Spot K} {e : M2.Row α} {h k : Nat}
    (price : EdgeLow P C c d p e h) (le : h ≤ k) : EdgeLow P C c d p e k := by
  obtain ⟨i,hi,j,hj,ij,b⟩ := price.solve
  exact ⟨price.left.trans le,price.right.trans le,⟨i,hi,j,hj,ij,b.trans le⟩,
    fun i hi j => (price.coeff i hi j).trans le,
    fun i hi => ⟨(price.aux i hi).1.trans le,(price.aux i hi).2.trans le⟩⟩

theorem solved_center_bound [DecidableEq α]
    {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K} {B : Nat}
    (chassis : Chassis A M2.supp (sites A) P C B) (p : Spot K)
    {e : M2.Row α} (he : e ∈ A) {h M R : Nat} (price : EdgeLow P C c d p e h)
    (q : α → K × K) (z : K × K)
    (given_site : ∀ i ∈ M2.supp e, poleAt p (P i).1 ≤ h ∧ poleAt p (P i).2 ≤ h)
    (site_bound : ∀ i ∈ M2.supp e, poleAt p (q i).1 ≤ M ∧ poleAt p (q i).2 ≤ M)
    (row_bound : ∀ i ∈ M2.supp e, poleAt p (A2.value (P i-C e) (q i-z)) ≤ R) :
    poleAt p z.1 ≤ max (h+M) R+2*h ∧ poleAt p z.2 ≤ max (h+M) R+2*h := by
  let cap := max (h+M) R
  let n := fun i => P i-C e
  let a := fun i => A2.value (n i) (q i)-A2.value (n i) (q i-z)
  have norms (i) (hi : i ∈ M2.supp e) : poleAt p (n i).1 ≤ h ∧ poleAt p (n i).2 ≤ h :=
    ⟨Places7.sub_le (given_site i hi).1 price.left,Places7.sub_le (given_site i hi).2 price.right⟩
  have ax (i) (hi : i ∈ M2.supp e) : poleAt p (a i) ≤ cap := by
    have a₀ := normal_value_bound p (norms i hi).1 (norms i hi).2 (site_bound i hi).1 (site_bound i hi).2
    exact Places7.sub_le (a₀.trans (le_max_left ..)) ((row_bound i hi).trans (le_max_right ..))
  have each (i) : A2.value (n i) z = a i := by
    change _ = A2.value (n i) (q i)-A2.value (n i) (q i-z)
    rw [value_sub_center]
    ring
  obtain ⟨i,hi,j,hj,ij,inv⟩ := price.solve
  have nonzero : det (n i) (n j) ≠ 0 :=
    chassis.indep he hi hj ij (support he)
  rw [solveCenter_exact nonzero (each i) (each j)]
  have c₁ := Places7.sub_le (Places7.mul_le (norms j hj).1 (ax i hi))
    (Places7.mul_le (norms i hi).1 (ax j hj))
  have c₂ := Places7.sub_le (Places7.mul_le (norms i hi).2 (ax j hj))
    (Places7.mul_le (norms j hj).2 (ax i hi))
  change poleAt p (((n j).1*a i-(n i).1*a j)*(det (n i) (n j))⁻¹) ≤ _ ∧
    poleAt p (((n i).2*a j-(n j).2*a i)*(det (n i) (n j))⁻¹) ≤ _
  exact ⟨(Places7.mul_le c₁ inv).trans_eq (by omega),(Places7.mul_le c₂ inv).trans_eq (by omega)⟩

#print axioms center_from_weighted
#print axioms solved_center_bound
end Panel5.Block7.Jet7
end

end
/- End of Local7Center -/

/- Start of Chord7RichScale -/
section


/-! The dyadic scale and rounded square root depend only on n.
The target exponents are applied at the two actual polynomial costs. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}

theorem choose_scale (n : ℕ) (hn : 0 < n) :
    ∃ h H : ℕ, n ≤ 2^h * H^2 ∧
      (H:ℝ) ≤ 2*(n:ℝ)^(1/2-20*eta) ∧
      (((2^h)^12:ℕ):ℝ) ≤ 2^12*(n:ℝ)^(480*eta) := by
  have pos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos' : 0 < (n:ℝ) := by positivity
  let a := 1/2 - 20*eta
  let b := 40*eta
  have x : 1 ≤ (n:ℝ)^a := Real.one_le_rpow pos (by norm_num [a,eta])
  have y : 1 ≤ (n:ℝ)^b := Real.one_le_rpow pos (by norm_num [b,eta])
  obtain ⟨l,lower,upper⟩ := exists_nat_pow_near y (by norm_num : (1:ℝ) < 2)
  let H := ⌈(n:ℝ)^a⌉₊
  refine ⟨l+1,H,?_,?_,?_⟩
  · have eq : (n:ℝ) = (n:ℝ)^b * ((n:ℝ)^a)^2 := by
      rw [←Real.rpow_mul_natCast pos'.le,← Real.rpow_add pos',
        show b + a * (↑(2:ℕ) : ℝ) = 1 by unfold b a; push_cast; ring, Real.rpow_one]
    have step : (n:ℝ) ≤ (2:ℝ)^(l+1)*(H:ℝ)^2 :=
      eq.le.trans (mul_le_mul upper.le
        (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2) (by positivity) (by positivity))
    exact_mod_cast step
  · have ht : (H:ℝ) < (n:ℝ)^a+1 := Nat.ceil_lt_add_one (by positivity)
    change (H:ℝ) ≤ 2*(n:ℝ)^a
    linarith
  have low : (2:ℝ)^(l+1) ≤ 2*(n:ℝ)^b := by rw [pow_succ']; gcongr
  push_cast
  apply (pow_le_pow_left₀ (by positivity) low 12).trans
  rw [mul_pow,←Real.rpow_mul_natCast pos'.le,
    show b*(↑(12:ℕ) : ℝ) = 480*eta by unfold b; push_cast; ring]

#print axioms choose_scale
end Chord7.Rich

end
end
/- End of Chord7RichScale -/

/- Start of QE7JetCode -/
section



/-! All three coding modes satisfy the same effective ternary formula contract on arbitrary parameter charts. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
open UnitCircleNetwork.T4.QE.Velocity.Poly7

variable (cl : Chords.T3Fiber.Closed ℂ) (inf : Unbounded ℂ)

def codeCost (d r : ℕ) :=
  jetCost (times (modeCost (usefulCost (graphCost d)) (r+6))
    (times pairCost (graphCost d (r+6))))

theorem codeGrowth (r : ℕ) : Growth (fun d => codeCost d r) :=
  jetGrowth ((modeGrowth (useful_cost_growth graphGrowth) (r+6)).timesG
    ((Growth.const pairCost).timesG (graphGrowth (r+6))))

theorem code_form (d : ℕ) (m : Mode) :
    TameLink (velocityLink cl inf d m) (codeCost d) := by
  intro i A B r t p q u a b c
  have f := clear_current B
  have s : Tame (joined B) (r+6) := t.pair.pair.pair
  have v := sheet_graph cl inf d
  have h := select_form (useful_form v) i m s f
  have y := pin (code_plain f m) a.up.up.up
  have z := v i _ s _ _ _ _ _ f.x f.v f.w b.up.up.up c.up.up.up
  exact jet_ex (B:=B) (fun j P =>
    select (useful (frontLaw cl inf d) (backLaw cl inf d)) i m P ∧
    code m P = p j ∧ graph (frontLaw cl inf d) (backLaw cl inf d) i P (q j) (u j))
    (h.inter (y.inter z))
#print axioms code_form
#print axioms codeGrowth
end Charges
end QE7
end

end
/- End of QE7JetCode -/

/- Start of Chord7JetFront -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}

def Earlier (S : X →ₗ[K] I → Y) (i : I) (y : Y) :=
  ∃ x, (∀ j < i, S x j = 0) ∧ S x i = y

structure Front (M : A →ₗ[K] Y) (S : X →ₗ[K] I → Y) (i : I) (d : ℕ) where
  n : ℕ
  size : n ≤ d
  col : Fin n → Y
  free : Indep M col
  exacts : ∀ y, Earlier S i y ↔ ∃ (x : A) (z : Fin n → K), M x + ∑ j, z j • col j = y

def Down (f : I → Prop) := ∀ i, f i → ∀ j < i, f j

structure Fold (M : A →ₗ[K] Y) (S : X →ₗ[K] I → Y) (d : ℕ) where
  inj : Function.Injective S
  norm : (I → Prop) → X → X
  keeps : ∀ f, Down f → ∀ x i, f i → S (norm f x) i = S x i
  front : ∀ i, Front M S i d

theorem Fold.full (D : Fold M S d) {f : I → Prop} (all : ∀ i, f i) (x : X) :
    D.norm f x = x := D.inj (funext fun i => D.keeps f (fun _ _ j _ => all j) x i (all i))

variable {p : Spot K} {mx : Meter p X} {my : Meter p Y}

structure Good (D : Fold M S d) (mx : Meter p X) (my : Meter p Y) (h : ℕ) : Prop where
  load : ∀ x Z, mx.low x Z → ∀ i, my.low (S x i) (Z+h)
  solve : ∀ f, Down f → ∀ x Z, (∀ i, f i → my.low (S x i) Z) → mx.low (D.norm f x) (Z+h)
  light : ∀ i j, my.low ((D.front i).col j) h

theorem Good.raise {D : Fold M S d} {h k : ℕ} (q : Good D mx my h) (a : h ≤ k) :
    Good D mx my k :=
  ⟨fun x Z m i => my.grow (q.load x Z m i) (by omega),
    fun f g x Z y => mx.grow (q.solve f g x Z y) (by omega),
    fun i j => my.grow (q.light i j) a⟩

theorem Good.inverse {D : Fold M S d} {h Z : ℕ} {x : X}
    (q : Good D mx my h) (y : ∀ i, my.low (S x i) Z) : mx.low x (Z+h) := by
  have l := q.solve (fun _ => True) (fun _ _ _ _ => trivial) x Z (fun i _ => y i)
  rwa [D.full (fun _ => trivial)] at l

def more (S : X →ₗ[K] I → Y) (c : I → Y) : (X × K) →ₗ[K] I → Y where
  toFun v := S v.1 + v.2 • c
  map_add' x y := by simp [add_smul]; abel
  map_smul' a x := by simp [smul_add,mul_smul]

@[simp] theorem more_apply (c : I → Y) (x : X) (z : K) (i : I) :
    more S c (x,z) i = S x i + z • c i := rfl

structure Pivot (D : Fold M S d) (c : I → Y) where
  atI : I
  lift : X
  before : ∀ j < atI, S lift j + c j = 0
  proper : ¬ Earlier S atI (S lift atI + c atI)
  cost : ∀ {p : Spot K} {mx : Meter p X} {my : Meter p Y} {h : ℕ},
    Good D mx my h → (∀ i, my.low (c i) 0) → mx.low lift h

#print axioms Good.inverse
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetFront -/

/- Start of Chord7JetMotion -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

def vec (D : Diff K) (p : K × K) := (D.d p.1,D.d p.2)

def velocity (D : Diff K) (A : Finset (M2.Row α)) (P : α → K × K) (C : M2.Row α → K × K) :
    Vars K A := (fun i => vec D (P i.val), fun e => vec D (C e.val))

def vary (D : Diff K) (A : Finset (M2.Row α)) : Vars K A →+ Vars K A where
  toFun z := (fun i => vec D (z.1 i), fun e => vec D (z.2 e))
  map_zero' := by ext <;> simp [vec]
  map_add' _ _ := by ext <;> simp [vec]

def derivRows (D : Diff K) (A : Finset (M2.Row α)) : Rows K A →+ Rows K A where
  toFun z e i := D.d (z e i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem site_vary (D : Diff K) (z : Vars K A) (i : α) :
    site i (vary D A z) = vec D (site i z) := by
  by_cases m : i ∈ sites A <;> simp [site,vary,m,vec] <;> rfl

theorem center_vary (D : Diff K) (z : Vars K A) (e : M2.Row α) :
    center e (vary D A z) = vec D (center e z) := by
  by_cases m : e ∈ A <;> simp [center,vary,m,vec] <;> rfl

theorem site_velocity (D : Diff K) (i : α) (hi : i ∈ sites A) :
    site i (velocity D A P C) = vec D (P i) := by
  simp [site,velocity,hi]

theorem center_velocity (D : Diff K) (e : M2.Row α) (he : e ∈ A) :
    center e (velocity D A P C) = vec D (C e) := by
  simp [center,velocity,he]

theorem admitted [CharZero K] (D : Diff K) (ph : Physical A M2.supp (sites A) P C) :
    Admitted (incidence A P C) (slot K A) (velocity D A P C) := by
  refine ⟨D.d,vary D A,derivRows D A,D.kills,?_⟩
  constructor
  · rw [incidence_ker]
    intro e he i hi
    have eq := ph.hit _ he _ hi
    change (P i - C e).1 * (P i - C e).2 = 1 at eq
    have u := congrArg D.d eq
    rw [D.mul,D.one] at u
    rw [site_velocity D i (support he hi),center_velocity D e he]
    simp [vec,A2.value] at u ⊢
    linear_combination u
  · intro z
    funext e i
    simp [derivRows,incidence,A2.value,site_vary,center_vary,site_velocity D i.val
      (support e.property i.property),center_velocity D e.val e.property,vec,D.mul]
    ring
  · intro y z
    funext e i
    simp [derivRows,incidence,site_vary,center_vary,vec,D.mul]
  intro y i
  simp only [slot,LinearMap.coe_mk,AddHom.coe_mk,site_vary,A2.split,vec]
  split <;> rfl

theorem chord_velocity (D : Diff K) (i j : α) (hi : i ∈ sites A) (hj : j ∈ sites A) :
    chordDiff P i j (velocity D A P C) = D.d (A0.chord (P i) (P j)) := by
  simp [chordDiff,A2.value,A0.chord,site_velocity D i hi,site_velocity D j hj,vec,D.mul]
  ring

#print axioms admitted
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetMotion -/

/- Start of Local7CenterElim -/
section



/-! Transfer injectivity of the full incidence equations with projection
pins to the actual weighted site equations. The weight combination uses
the three original equations of each row and the original free columns. -/
open Finset Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option linter.unusedSectionVars false

variable {K α I : Type} [Field K] [DecidableEq α] [Fintype I]
  {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
  {c : Jac7.Coeff α K} {d : M2.Row α → α → K} {B : Nat}
  {D : Finset (α × Fin 2)}

abbrev RootColumns (K : Type) (A : Finset (M2.Row α)) (D : Finset (α × Fin 2)) (I : Type) :=
  I → Rows K A × (D → K)

def reduceRows (d : M2.Row α → α → K) (e : A) : Rows K A →ₗ[K] K where
  toFun f := ∑ i : M2.supp e.val, f e i * d e.val i.val
  map_add' a b := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' k a := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

def reducedColumn (d : M2.Row α → α → K) (cols : RootColumns K A D I)
    (e : M2.Row α) (j : I) : K :=
  if he : e ∈ A then reduceRows d ⟨e,he⟩ (cols j).1 else 0

def reducedPin (cols : RootColumns K A D I) (w : α × Fin 2) (j : I) : K :=
  if hw : w ∈ D then (cols j).2 ⟨w,hw⟩ else 0

theorem reduction_equation [Algebra RF K] [FiniteDimensional RF K]
    (wave : Waves A P C c d B) (e : A) (x : α → K × K) (z : K × K) :
    (∑ i : M2.supp e.val, A2.value (P i.val-C e.val) (x i.val-z)*d e.val i.val) =
      baseRow M2.supp c (fun i => A2.split (x i)) e.val := by
  have eq := sum_subtype (F:=(inferInstance : Fintype ↥(M2.supp e.val))) (M2.supp e.val) (fun _ => Iff.rfl)
    (fun i => A2.value (P i-C e.val) (x i-z)*d e.val i)
  exact eq.symm.trans (wave.eq e.val e.property x z).symm

theorem reduced_row_rhs [Algebra RF K] [FiniteDimensional RF K]
    (wave : Waves A P C c d B) (cols : RootColumns K A D I)
    (x : Vars K A) (z : I → K) (e : A) :
    reduceRows d e (rootMap (incidence A P C) (slot K A) D x+∑ j, z j • cols j).1 =
      Places7.edge M2.supp c (reducedColumn d cols) (fun i j => slot K A x (i,j)) z e.val := by
  have pr : (∑ j, z j • cols j).1 = ∑ j, z j • (cols j).1 :=
    map_sum (LinearMap.fst K (Rows K A) (D → K)) (fun j => z j • cols j) univ
  have head : reduceRows d e ((incidence A P C).J x) =
      baseRow M2.supp c (fun i j => slot K A x (i,j)) e.val :=
    reduction_equation wave e (fun i => site i x) (center e.val x)
  change reduceRows d e ((incidence A P C).J x + (∑ j, z j • cols j).1) = _
  rw [pr,map_add,head,map_sum]
  simp only [edge,baseRow,reducedColumn,e.property,dif_pos,map_smul,smul_eq_mul,mul_comm]

theorem reduced_pin_rhs [Algebra RF K] [FiniteDimensional RF K]
    (cols : RootColumns K A D I) (x : Vars K A) (z : I → K) (w : D) :
    (rootMap (incidence A P C) (slot K A) D x+∑ j, z j • cols j).2 w =
      lock (reducedPin cols) (fun i j => slot K A x (i,j)) z w.val := by
  have pr : (∑ j, z j • cols j).2 = ∑ j, z j • (cols j).2 :=
    map_sum (LinearMap.snd K (Rows K A) (D → K)) (fun j => z j • cols j) univ
  simp [rootMap,lock,pr,reducedPin,w.property,Finset.sum_apply,smul_eq_mul,mul_comm]

theorem reduced_column_height [Algebra RF K] [FiniteDimensional RF K]
    (pack : Packed A) (wave : Waves A P C c d B) (cols : RootColumns K A D I)
    (e : A) (j : I) {M : Nat} (col_height : ∀ i, height ((cols j).1 e i) ≤ M) :
    height (reducedColumn d cols e.val j) ≤ 3*(M+8*B) := by
  rw [reducedColumn,dif_pos e.property]
  change height (∑ i : M2.supp e.val, (cols j).1 e i * d e.val i.val) ≤ 3*(M+8*B)
  have b := sum_cost (univ : Finset ↥(M2.supp e.val)) (fun i => (cols j).1 e i * d e.val i.val)
    (fun i _ => (sizeH_mul (ffDiv K) _ _).trans
      (Nat.add_le_add (col_height i) (wave.aux e.val e.property i.val i.property).2))
  simpa only [card_univ,Fintype.card_coe,Jac7.sizes pack e.property] using b

theorem reduced_pin_height [Algebra RF K] [FiniteDimensional RF K]
    (cols : RootColumns K A D I) (w : D) (j : I) {M : Nat}
    (pin_height : height ((cols j).2 w) ≤ M) : height (reducedPin cols w.val j) ≤ M := by
  simpa only [reducedPin,w.property,dif_pos] using pin_height

theorem reduced_row_pole [Algebra RF K] [FiniteDimensional RF K]
    [Algebra ℂ K] [IsScalarTower ℂ RF K]
    (wave : Waves A P C c d B) (cols : RootColumns K A D I) (p : Spot K)
    (x : Vars K A) (z : I → K) (e : A) {h Z : Nat} (price : EdgeLow P C c d p e.val h)
    (input : ∀ i, poleAt p ((rootMap (incidence A P C) (slot K A) D x+∑ j, z j • cols j).1 e i) ≤ Z) :
    poleAt p (Places7.edge M2.supp c (reducedColumn d cols) (fun i j => slot K A x (i,j)) z e.val) ≤
      Z+h := by
  rw [← reduced_row_rhs wave cols x z e]
  change poleAt p (∑ i : M2.supp e.val,
    (rootMap (incidence A P C) (slot K A) D x+∑ j, z j • cols j).1 e i * d e.val i.val) ≤ Z+h
  exact total_le univ (fun i _ => Places7.mul_le (input i) (price.aux i.val i.property).1)

private theorem split_coordinates (x : Fin 2 → K) : A2.split (x 0,x 1) = x := by
  funext j
  fin_cases j <;> rfl

theorem reduced_injective [Algebra RF K] [FiniteDimensional RF K]
    (pack : Packed A) (physical : Chassis A M2.supp (sites A) P C B)
    (wave : Waves A P C c d B) (pins : D ⊆ rangeSlots A) (cols : RootColumns K A D I)
    (independent : Indep (rootMap (incidence A P C) (slot K A) D) cols) :
    ∀ x : α → Fin 2 → K, ∀ z : I → K,
      (∀ e ∈ A, Places7.edge M2.supp c (reducedColumn d cols) x z e = 0) →
      (∀ p ∈ D, lock (reducedPin cols) x z p = 0) →
      (∀ i ∈ sites A, ∀ j, x i j = 0) ∧ z = 0 := by
  intro x z row_zero pin_zero
  let X : α → K × K := fun i => (x i 0,x i 1)
  have split (i : α) : A2.split (X i) = x i := split_coordinates (x i)
  have center_exists (e : A) : ∃ q : K × K, ∀ i : M2.supp e.val,
      A2.value (P i.val-C e.val) (X i.val-q)+∑ j, z j*(cols j).1 e i = 0 := by
    apply center_from_weighted (Jac7.sizes pack e.property)
      (fun i => P i.val-C e.val) (fun i => X i.val)
      (fun i => d e.val i.val) (fun i => ∑ j, z j*(cols j).1 e i)
    · exact fun i j ij => physical.indep e.property i.property j.property
        (fun h => ij (Subtype.ext h)) (support e.property)
    · exact fun i => (wave.aux e.val e.property i.val i.property).1
    · intro q
      let residual : Rows K A := fun w i => A2.value (P i.val-C w.val) (X i.val-q)
      have rew :
          (∑ i : M2.supp e.val,
            (A2.value (P i.val-C e.val) (X i.val-q)+∑ j, z j*(cols j).1 e i)*d e.val i.val) =
            reduceRows d e (residual+∑ j, z j • (cols j).1) := by
        simp [reduceRows,residual,Finset.sum_apply,smul_eq_mul]
      rw [rew,map_add,map_sum]
      have leading : reduceRows d e residual = baseRow M2.supp c x e.val := by
        unfold reduceRows
        change (∑ i : M2.supp e.val, A2.value (P i.val-C e.val) (X i.val-q)*d e.val i.val) = _
        rw [reduction_equation wave e X q]
        simp only [split]
      rw [leading]
      have eqn := row_zero e.val e.property
      simp only [edge,baseRow,reducedColumn,e.property,dif_pos,map_smul,smul_eq_mul] at eqn ⊢
      simpa only [mul_comm] using eqn
  choose q solved using center_exists
  let full : Vars K A := ((fun i => X i.val),q)
  have on_site (i) (hi : i ∈ sites A) : site i full = X i := by simp [site,full,hi]
  have on_center (e : A) : center e.val full = q e := by simp [center,full,e.property]
  have first_sum : (∑ j, z j • cols j).1 = ∑ j, z j • (cols j).1 :=
    map_sum (LinearMap.fst K (Rows K A) (D → K)) (fun j => z j • cols j) univ
  have second_sum : (∑ j, z j • cols j).2 = ∑ j, z j • (cols j).2 :=
    map_sum (LinearMap.snd K (Rows K A) (D → K)) (fun j => z j • cols j) univ
  have root_eq : rootMap (incidence A P C) (slot K A) D full+
      ∑ j, z j • cols j = 0 := by
    apply Prod.ext
    · ext e i
      simpa [rootMap,incidence,first_sum,Finset.sum_apply,smul_eq_mul,on_site i.val (support e.property i.property),
        on_center e] using solved e i
    · ext w
      have wp := (mem_product.mp (pins w.property)).1
      have q := pin_zero w.val w.property
      simpa [rootMap,slot,on_site w.val.1 wp,split,lock,reducedPin,w.property,
        second_sum,Finset.sum_apply,smul_eq_mul,mul_comm] using q
  obtain ⟨full_zero,z_zero⟩ := independent full z root_eq
  refine ⟨fun i hi j => ?_,z_zero⟩
  have zero : X i = 0 := by
    rw [← on_site i hi,full_zero,map_zero]
  rw [← split,zero]
  fin_cases j <;> rfl

theorem fixedMatrix_from_root [Algebra RF K] [FiniteDimensional RF K]
    (pack : Packed A) (physical : Chassis A M2.supp (sites A) P C B)
    (wave : Waves A P C c d B) (pins : D ⊆ rangeSlots A) (cols : RootColumns K A D I)
    (independent : Indep (rootMap (incidence A P C) (slot K A) D) cols)
    {F M : Nat} (design : A1.Data (sites A) A M2.supp F) (big : 8*F ≤ (sites A).card)
    (coeff : 10*B ≤ M)
    (global : ∀ e ∈ A, ∀ j, height (reducedColumn d cols e j) ≤ M)
    (pin : ∀ p ∈ D, ∀ j, height (reducedPin cols p j) ≤ M) :
    FixedMatrix (sites A) A M2.supp c (reducedColumn d cols) D (reducedPin cols) F M := by
  refine ⟨design,fun e he => (Jac7.sizes pack he).ge,big,
    fun p hp => (mem_product.mp (pins hp)).1,
    fun e he i hi j => (wave.small e he i hi j).trans coeff,
    global,pin,wave.spread,reduced_injective pack physical wave pins cols independent⟩

#print axioms reduced_injective
#print axioms fixedMatrix_from_root
#print axioms reduced_row_pole
end Panel5.Block7.Jet7
end

end
/- End of Local7CenterElim -/

/- Start of Chord7RichMoney -/
section

/-! Uniform prices for rounded occupancy loss and class count. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}

theorem price_A (hn : 0 < n) (size : (H:ℝ) ≤ 2*(n:ℝ)^(1/2-20*eta))
    (fee_le : variableA e d ≤ fee) :
    (chargeA e d H : ℝ) ≤ (fee:ℝ)*(n:ℝ)^(1/2-20*eta) := by
  let r := (n:ℝ)^(1/2-20*eta)
  have lo : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num [eta])
  have cast : (variableA e d:ℝ) ≤ fee := by exact_mod_cast fee_le
  apply le_trans _ (mul_le_mul_of_nonneg_right cast (by positivity : 0 ≤ r))
  unfold variableA chargeA coeffA
  push_cast
  change (allowance e:ℝ) + ((allowance e:ℝ)+tariff 12 d)*H ≤
    ((allowance e:ℝ)+((allowance e:ℝ)+tariff 12 d)*2)*r
  rw [add_mul _ (_*2),mul_assoc]
  exact add_le_add (le_mul_of_one_le_right (by positivity) lo)
    (mul_le_mul_of_nonneg_left size (by positivity))

theorem price_B (size : (((2^h)^12:ℕ):ℝ) ≤ 2^12*(n:ℝ)^(480*eta))
    (fee_le : variableB e d ≤ fee) :
    (chargeB e d h : ℝ) ≤ (fee:ℝ)*(n:ℝ)^(480*eta) := by
  have cast : (variableB e d:ℝ) ≤ fee := by exact_mod_cast fee_le
  apply le_trans _ (mul_le_mul_of_nonneg_right cast (by positivity))
  unfold variableB chargeB coeffB
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow 2 12,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left size (by positivity)

#print axioms price_A
#print axioms price_B
end Chord7.Rich

end
end
/- End of Chord7RichMoney -/

/- Start of QE7JetDisplay -/
section

/-! Two complex pairs give eight real coordinates in fixed order, including all coincidences and all zero coordinates. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace QE7
namespace Charges
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.Chords.Jets UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.T4.QE.Velocity
variable {A I : Type} {B : QE7.Law A} {d k r : ℕ} {i : I}
open UnitCircleNetwork.T4.QE.Velocity.Poly7

open Morse7
def encoded {X : Type} (p : X → Pt ℂ) (a : X × X) : Room (Fin 8) :=
  ![(p a.1).1.re,(p a.1).1.im,(p a.1).2.re,(p a.1).2.im,
    (p a.2).1.re,(p a.2).1.im,(p a.2).2.re,(p a.2).2.im]

lemma encoded_ok {x : A → Room (Fin 8)} (f : A → ℂ) (i j : Fin 8)
    (u : ∀ a, (f a).re = x a i) (v : ∀ a, (f a).im = x a j) :
    (realLaw x).ok 1 f :=
  ⟨MvPolynomial.X i,MvPolynomial.X j,by simp,by simp,fun a =>
    ⟨(u a).trans (MvPolynomial.aeval_X _ _).symm,(v a).trans (MvPolynomial.aeval_X _ _).symm⟩⟩

lemma pair_plain {X : Type} (p : X → Pt ℂ) :
    Plain (realLaw (encoded p)) (fun a => p a.1) ∧ Plain (realLaw (encoded p)) (fun a => p a.2) :=
  ⟨⟨encoded_ok _ 0 1 (fun _ => rfl) (fun _ => rfl),encoded_ok _ 2 3 (fun _ => rfl) (fun _ => rfl)⟩,
    ⟨encoded_ok _ 4 5 (fun _ => rfl) (fun _ => rfl),encoded_ok _ 6 7 (fun _ => rfl) (fun _ => rfl)⟩⟩

def displayPrice (g : ℕ → ℕ) := showCost (trackFormCost (prunedCost g) 8)
theorem link_display {V : I → Link ℂ} {g : ℕ → ℕ} (a : TameLink V g) :
    TrackDisplayAt V (displayPrice g) := by
  intro i X Y p u
  obtain ⟨b,c⟩ := pair_plain p
  exact ⟨encoded p, display (P:=trackMatrix (V i) p u)
    (fun z => board_track_form a.prune i (Tame.real (encoded p)) b c
      (Plain.fix _ (u z.1)) (Plain.fix _ (u z.2)))⟩

def trackSize (d : ℕ) := displayPrice (codeCost d)
theorem displayGrowth : Growth trackSize := by
  have g := track_form_cost_growth (prunedGrowth codeGrowth) 8
  exact ((Growth.const 2).mul g).add (g.mul (g.add Growth.one))

theorem display_supply (cl : Chords.T3Fiber.Closed ℂ) (inf : Unbounded ℂ) (d : ℕ) (m : Mode) :
    TrackDisplayAt (velocityLink cl inf d m) (trackSize d) :=
  link_display (code_form cl inf d m)
#print axioms display_supply
#print axioms displayGrowth
end Charges
end QE7
end

end
/- End of QE7JetDisplay -/

/- Start of Chord7JetPivot -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {D : Fold M S d} {c : I → Y}

theorem Fold.pivot [Fintype I] (D : Fold M S d) (inj : Function.Injective (more S c)) :
    Nonempty (Pivot D c) := by
  let ok (i : I) := ∃ x, ∀ j ≤ i, S x j + c j = 0
  let bad := univ.filter fun i => ¬ok i
  have no : ¬ ∃ x, ∀ j, S x j + c j = 0 := by
    rintro ⟨x,h⟩
    have eq : more S c (x,1) = more S c 0 := by
      ext j
      rw [map_zero,more_apply,one_smul,h]
      rfl
    exact one_ne_zero (congrArg Prod.snd (inj eq))
  have ne : bad.Nonempty := by
    by_contra! hyp
    apply no
    by_cases r : (univ : Finset I).Nonempty
    · have m : ok (univ.max' r) := by
        by_contra w
        exact (show univ.max' r ∉ bad by simp [hyp]) (mem_filter.mpr ⟨mem_univ _,w⟩)
      obtain ⟨x,u⟩ := m
      exact ⟨x,fun i => u i (le_max' _ _ (mem_univ i))⟩
    exact ⟨0,fun i => (r ⟨i,mem_univ _⟩).elim⟩
  let β := bad.min' ne
  have proper : ¬ok β := (mem_filter.mp (min'_mem bad ne)).2
  let t := univ.filter fun j => j < β
  have prev : ∃ x, ∀ j < β, S x j + c j = 0 := by
    by_cases r : t.Nonempty
    · have m : ok (t.max' r) := by
        by_contra w
        have le : β ≤ t.max' r := min'_le bad _ (mem_filter.mpr ⟨mem_univ _,w⟩)
        exact le.not_gt (mem_filter.mp (max'_mem t r)).2
      obtain ⟨x,u⟩ := m
      exact ⟨x,fun j hj => u j (le_max' t _ (mem_filter.mpr ⟨mem_univ _,hj⟩))⟩
    exact ⟨0,fun j hj => (r ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim⟩
  obtain ⟨x,hx⟩ := prev
  have down : Down (fun j => j < β) := fun _ u _ a => a.trans u
  let v := D.norm (fun j => j < β) x
  have hv : ∀ j < β, S v j + c j = 0 := fun j hj =>
    by rw [show S v j = _ from D.keeps _ down x j hj,hx _ hj]
  refine ⟨⟨β,v,hv,?_,?_⟩⟩
  · rintro ⟨z,r,e⟩
    apply proper
    refine ⟨v-z,fun j hj => ?_⟩
    rw [map_sub,Pi.sub_apply]
    rcases hj.eq_or_lt with h|h
    · subst j
      rw [e]; abel
    rw [r _ h,sub_zero,hv _ h]
  intro p mx my h q small
  have y := q.solve _ down x 0 (fun j hj => by
    rw [eq_neg_of_add_eq_zero_left (hx j hj)]
    exact my.neg (small j))
  rwa [zero_add] at y

def residual (r : Pivot D c) (j : I) : Y := S r.lift j + c j

theorem Pivot.force (r : Pivot D c) {x : X} {z : K}
    (h : ∀ j ≤ r.atI, S x j + z • residual r j = 0) : z = 0 := by
  by_contra ne
  apply r.proper
  have eq (j) (hj : j ≤ r.atI) : S (z⁻¹ • (-x)) j = residual r j := by
    rw [map_smul,map_neg,Pi.smul_apply,Pi.neg_apply,
      eq_neg_of_add_eq_zero_left (h j hj),neg_neg,inv_smul_smul₀ ne]
  exact ⟨_, fun j hj => (eq j hj.le).trans (r.before j hj),eq _ le_rfl⟩

theorem split_more (r : Pivot D c) (x : X) (z : K) (i : I) :
    more S c (x,z) i = S (x-z • r.lift) i + z • residual r i := by
  simp [residual,smul_add]
  abel

#print axioms Fold.pivot
#print axioms Pivot.force
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetPivot -/

/- Start of Chord7JetRaw -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

def returnTo (p : K × K) (y : ℕ → K × K) (n : ℕ) := if n = 0 then p else y n

theorem passes_of_error {p c : K × K} {v w : ℕ → K × K}
    (hit : unit p c) (v0 : v 0 = 0) (w0 : w 0 = 0)
    (eq : ∀ n < j, A2.value (p-c) (v n - w n) +
       (∑ i ∈ range (n+1), (v i - w i).1 * (v (n-i) - w (n-i)).2) = 0) :
    passes j (returnTo p v) (returnTo c w) := by
  intro n hn
  by_cases e : n=0
  · simpa [returnTo,e,unit] using hit
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  rw [if_neg e, sum_range_succ, sum_range_succ']
  have t := eq (m+1) hn
  rw [sum_range_succ, sum_range_succ'] at t
  simp only [A2.value, v0,w0,sub_self,Nat.sub_self, Nat.sub_zero,Prod.fst_zero,Prod.snd_zero,
    zero_mul,mul_zero,add_zero] at t
  have r : (∑ i ∈ range m,
      ((returnTo p v (i+1)).1-(returnTo c w (i+1)).1) *
      ((returnTo p v (m+1-(i+1))).2-(returnTo c w (m+1-(i+1))).2)) =
      ∑ i ∈ range m, (v (i+1) - w (i+1)).1 * (v (m+1-(i+1)) - w (m+1-(i+1))).2 := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [returnTo,show m-i ≠ 0 by omega]
  rw [r]
  simp only [returnTo,if_neg e, Nat.sub_self,if_true, Nat.sub_zero, Prod.fst_sub, Prod.snd_sub] at t ⊢
  linear_combination t

variable [CharZero K]

def pointJet (P : α → K × K) (x : ℕ → Vars K A) (i : α) :=
  returnTo (P i) (fun n => site i (x n))
def centerJet (C : M2.Row α → K × K) (x : ℕ → Vars K A) (e : M2.Row α) :=
  returnTo (C e) (fun n => center e (x n))

theorem Produced.passes {D : Finset (α × Fin 2)} {x : ℕ → Vars K A}
    (l : Produced K _ j (incidence A P C) (slot K A) D x)
    (ph : Physical A M2.supp (sites A) P C) (e : M2.Row α) (he : e ∈ A)
    (i : α) (hi : i ∈ M2.supp e) :
    A2.passes j (pointJet P x i) (centerJet C x e) := by
  obtain ⟨a,b⟩ := l.valid
  apply passes_of_error (ph.hit _ he _ hi) (by simp [a]) (by simp [a])
  intro n hn
  have h := congrFun (congrFun (b n hn) ⟨e,he⟩) ⟨i,hi⟩
  simpa only [error,convolution,Pi.add_apply,Finset.sum_apply,Pi.zero_apply,
    incidence, LinearMap.coe_mk, AddHom.coe_mk] using h

theorem change_coeff (x : ℕ → Vars K A) (i l : α) :
    A2.change (pointJet P x i) (pointJet P x l) = chordDiff P i l (x 1) := by
  simp [A2.change,pointJet,returnTo,chordDiff,A2.value]
  ring

#print axioms Produced.passes
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRaw -/

/- Start of Local7Lift -/
section



/-! Return from the weighted equation to all actual incidence rows. The residual at a reduced row is allowed the price of that row even when all incidence outputs have pole zero. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7 A2
variable [DecidableEq α] {A : Finset (M2.Row α)} {X : α → F × F} {Y : M2.Row α → F × F}
    {c : Jac7.Coeff α F} {d : M2.Row α → α → F} {W : Finset (α × Fin 2)}
    {u : P → α → ℕ} {v : P → M2.Row α → ℕ} {a b : P → ℕ} {R T h : ℕ}
    [Fintype β] {cols : RootColumns F A W β}

lemma row_scaling {p : P} {x : Vars F A} {z : β → F}
    (Z : ℕ) (q : (rowMeter A W u v p h).low
      (rootMap (incidence A X Y) (slot F A) W x + ∑ j, z j • cols j) Z) :
    ∃ t : F, (rowMeter A W u v p h).low
        (rootMap (incidence A X Y) (slot F A) W (t • x) + ∑ j, (t*z j) • cols j) 0 ∧
      ∀ y : F, ∀ k, poleAt p.val (t*y) ≤ k → poleAt p.val y ≤ Z+k := by
  obtain ⟨t,small,undo⟩ := shift_down (p:=p.val) Z
  refine ⟨t,?_,undo⟩
  rw [map_smul]
  have sums : ∑ j, (t * z j) • cols j = t • ∑ j, z j • cols j := by
    simp only [Finset.smul_sum,mul_smul]
  rw [sums,←smul_add]
  exact ⟨fun e m i => small _ (q.1 e m i),fun w => small _ (q.2 w)⟩

lemma lift_extra {p : P} (q : 0 < R) (wave : Waves A X Y c d B)
    (paid : ∀ e ∈ A, EdgeLow X Y c d p.val e (v p e))
    (test : Tolerant p A M2.supp c (reducedColumn d cols) W (reducedPin cols)
      (timesPrice R u) (timesPrice R v) h) (x : Vars F A) (z : β → F) (Z : ℕ)
    (low : (Jet7.core (rowMeter A W u v) p R h).low
      (rootMap (incidence A X Y) (slot F A) W x + ∑ j, z j • cols j) Z) :
    ∀ j, poleAt p.val (z j) ≤ Z+h := by
  obtain ⟨t,small,undo⟩ := row_scaling (p:=p) (h:=h/R) (cols:=cols) (X:=X) (Y:=Y)
    (u:=u) (v:=v) (x:=x) (z:=z) Z low
  intro j
  apply undo
  apply test (fun i k => slot F A (t • x) (i,k)) (fun l => t*z l) _ _ j
  · intro e he live
    have inc := (scaled_inside q p e).mp live
    have g := reduced_row_pole wave cols p.val (t • x) (fun l => t*z l) ⟨e,he⟩
      (paid e he) (small.1 ⟨e,he⟩ inc)
    rw [zero_add] at g
    exact g.trans ((Nat.le_mul_of_pos_left _ q).trans (le_max_left ..))
  intro w hw
  exact (congrArg (poleAt p.val) (reduced_pin_rhs cols (t • x) (fun l => t*z l) ⟨w,hw⟩)).symm.le.trans
    (small.2 ⟨w,hw⟩)

#print axioms lift_extra
end Panel5.Block7.Places7
end

end
/- End of Local7Lift -/

/- Start of Local7RootPlain -/
section



/-! Move the core estimate in both directions between actual incidence
rows and the site and center meters. -/
open Finset Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] [DecidableEq α] [Algebra RF K] [FiniteDimensional RF K]
  [Algebra ℂ K] [IsScalarTower ℂ RF K]
  {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
  {c : Jac7.Coeff α K} {d : M2.Row α → α → K} {B : Nat}
  {D : Finset (α × Fin 2)} {L : Finset (Spot K)}
  {u : L → α → Nat} {v : L → M2.Row α → Nat} {b : L → Nat}

theorem root_load (pins : D ⊆ rangeSlots A)
    (site_cost : ∀ (p : L) i, i ∈ sites A → poleAt p.val (P i).1 ≤ u p i ∧
      poleAt p.val (P i).2 ≤ u p i)
    (edge_cost : ∀ p e, e ∈ A → EdgeLow P C c d p.val e (v p e))
    (p : L) {h Z : Nat} (pinned : ∀ w ∈ D, u p w.1 ≤ h)
    (x : Vars K A) (low : (varMeter A u v p h).low x Z) :
    (rowMeter A D u v p h).low ((rootMap (incidence A P C) (slot K A) D) x) (Z+h) := by
  constructor
  · intro e he i
    have hi := support e.property i.property
    have ui := he.1 i.val i.property
    have basepoint := site_cost p i.val hi
    have edge := (edge_cost p e.val e.property).grow he.2
    have b₁ : poleAt p.val (P i.val-C e.val).1 ≤ h :=
      Places7.sub_le (basepoint.1.trans ui) edge.left
    have b₂ : poleAt p.val (P i.val-C e.val).2 ≤ h :=
      Places7.sub_le (basepoint.2.trans ui) edge.right
    have a := low.1 ⟨i.val,hi⟩ ui
    have b := low.2 e he
    have first : poleAt p.val (site i.val x).1 ≤ Z := by simpa [site,hi] using a.1
    have second : poleAt p.val (site i.val x).2 ≤ Z := by simpa [site,hi] using a.2
    have third : poleAt p.val (center e.val x).1 ≤ Z := by
      simpa [center,e.property] using b.1
    have fourth : poleAt p.val (center e.val x).2 ≤ Z := by
      simpa [center,e.property] using b.2
    exact (normal_value_bound p.val b₁ b₂ (Places7.sub_le first third)
      (Places7.sub_le second fourth)).trans_eq (Nat.add_comm h Z)
  · intro w
    have hi := (mem_product.mp (pins w.property)).1
    have chosen := low.1 ⟨w.val.1,hi⟩ (pinned w.val w.property)
    have one : poleAt p.val (A2.split (x.1 ⟨w.val.1,hi⟩) w.val.2) ≤ Z := by
      unfold A2.split
      split
      · exact chosen.1
      · exact chosen.2
    exact (show poleAt p.val (slot K A x w.val) ≤ Z from by simpa [slot,site,hi] using one).trans
      (Nat.le_add_right _ _)

theorem plain_from_core (physical : Chassis A M2.supp (sites A) P C B)
    (wave : Waves A P C c d B)
    (site_cost : ∀ (p : L) i, i ∈ sites A → poleAt p.val (P i).1 ≤ u p i ∧
      poleAt p.val (P i).2 ≤ u p i)
    (edge_cost : ∀ p e, e ∈ A → EdgeLow P C c d p.val e (v p e))
    (bound : ∀ p h, b p ≤ h → CoreBound p.val (sites A) A M2.supp c D (u p) (v p) h 4) :
    Plain (rootMap (incidence A P C) (slot K A) D) (varMeter A u v) (rowMeter A D u v) b 8 := by
  intro p h bh x Z low
  let sx := fun i j => slot K A x (i,j)
  have rows (e : M2.Row α) (he : e ∈ A) (inside : Inside M2.supp (u p) (v p) h e) :
      poleAt p.val (baseRow M2.supp c sx e) ≤ Z+h := by
    change poleAt p.val (baseRow M2.supp c (fun i => A2.split (site i x)) e) ≤ Z+h
    rw [← reduction_equation wave ⟨e,he⟩ (fun i => site i x) (center e x)]
    exact total_le univ (fun i _ => Places7.mul_le (low.1 ⟨e,he⟩ inside i)
      (((edge_cost p e he).aux i.val i.property).1.trans inside.2))
  have pins (w : α × Fin 2) (hw : w ∈ D) : poleAt p.val (sx w.1 w.2) ≤ Z+h :=
    (low.2 ⟨w,hw⟩).trans (Nat.le_add_right ..)
  have occupation := bound p h bh sx (Z+h) rows pins
  have in_site (i : sites A) (hi : u p i.val ≤ h) :
      poleAt p.val (x.1 i).1 ≤ Z+5*h ∧ poleAt p.val (x.1 i).2 ≤ Z+5*h := by
    have a := occupation i.val i.property hi 0
    have b := occupation i.val i.property hi 1
    have eq : Z+h+4*h = Z+5*h := by omega
    exact ⟨(by simpa [sx,slot,site,i.property,A2.split] using a.trans_eq eq),
      (by simpa [sx,slot,site,i.property,A2.split] using b.trans_eq eq)⟩
  constructor
  · intro i hi
    have a := in_site i hi
    exact ⟨a.1.trans (by omega),a.2.trans (by omega)⟩
  · intro e he
    have local_site (i : α) (hi : i ∈ M2.supp e.val) :
        poleAt p.val (site i x).1 ≤ Z+5*h ∧ poleAt p.val (site i x).2 ≤ Z+5*h := by
      have si := support e.property hi
      simpa [site,si] using in_site ⟨i,si⟩ (he.1 i hi)
    have original_site (i : α) (hi : i ∈ M2.supp e.val) :
        poleAt p.val (P i).1 ≤ h ∧ poleAt p.val (P i).2 ≤ h :=
      ⟨(site_cost p i (support e.property hi)).1.trans (he.1 i hi),
        (site_cost p i (support e.property hi)).2.trans (he.1 i hi)⟩
    have center_bound := solved_center_bound physical p.val e.property
      ((edge_cost p e.val e.property).grow he.2) (fun i => site i x) (center e.val x)
      original_site local_site (fun i hi => low.1 e he ⟨i,hi⟩)
    have reduce : max (h+(Z+5*h)) Z+2*h = Z+8*h := by
      rw [max_eq_left (by omega)]
      omega
    simpa [center,e.property,reduce] using center_bound

#print axioms root_load
#print axioms plain_from_core
end Panel5.Block7.Jet7
end

end
/- End of Local7RootPlain -/

/- Start of Chord7RichOffer -/
section



/-! A common degree and a pair of prices for the two physical directions. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}

theorem offer (tab : Table D S n) (fw : ProjectInput J D.q D.r j d)
    (bw : ProjectInput (swapH J) D.r D.q j d) (enough : fullCost d ≤ fee) :
    Nonempty (ImageOffer D n j fee) := by
  obtain ⟨h,H,sz,s,t⟩ := choose_scale n tab.pos
  obtain ⟨ys⟩ := tab.ys
  obtain ⟨zs⟩ := tab.zs
  unfold fullCost at enough
  refine ⟨⟨enlarged (mainDegree d),chargeA (mainDegree d) (testDegree d) H,
    chargeB (mainDegree d) (testDegree d) h,by omega,?_,?_,?_,?_⟩⟩
  · exact real_image Concrete.closed Concrete.large (tab.sep.r true)
      (from_labels zs _) sz (project_image fw)
  · exact real_image Concrete.closed Concrete.large (tab.sep.q true)
      (from_labels ys _) sz (project_image bw)
  · exact price_A tab.pos s (by omega)
  exact price_B t (by omega)

theorem image_offer (b : ℕ) :
    ∃ a : ℕ, ∀ {X Y Z : Type} {J : X → Y → Z → Prop} {D : Realization ℂ J}
      {S : RealSlice ℂ} {n d j f g fee : ℕ},
      Table D S n → ProjectInput J D.q D.r j f → ProjectInput (swapH J) D.r D.q j g →
      f ≤ (d+j+2)^b → g ≤ (d+j+2)^b → (d+j+2)^a ≤ fee →
      Nonempty (ImageOffer D n j fee) := by
  obtain ⟨a,v⟩ := exponent b
  refine ⟨a,?_⟩
  intro X Y Z J D S n d j f g fee tab fw bw u t y
  exact offer tab (input_raise fw u) (input_raise bw t) ((v _ _).trans y)

#print axioms image_offer
end Chord7.Rich

end
end
/- End of Chord7RichOffer -/

/- Start of Chord7JetAdd -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {D : Fold M S d} {c : I → Y}

theorem Pivot.image (r : Pivot D c) (i : I) (y : Y) :
    Earlier (more S c) i y ↔ ∃ w, ∃ z : K, Earlier S i w ∧ w + z •
      (if i = r.atI then residual r i else 0) = y := by
  constructor
  · rintro ⟨⟨x,z⟩,h,rfl⟩
    let v := x-z • r.lift
    have e (j) (hj : j < i) : S v j + z • residual r j = 0 :=
      (split_more r x z j).symm.trans (h j hj)
    have k : i ≤ r.atI ∨ z=0 := le_or_gt i r.atI |>.imp_right fun l =>
      r.force (fun j hj => e j (hj.trans_lt l))
    refine ⟨S v i,z,⟨v,?_,rfl⟩,?_⟩
    · intro j hj
      rcases k with h'|h'
      · simpa [residual,r.before j (hj.trans_le h')] using e j hj
      simpa [h'] using e j hj
    rw [split_more r]
    split
    · rfl
    rename_i ne
    rcases k with h'|h'
    · rw [show residual r i = 0 from r.before _ (lt_of_le_of_ne h' ne)]
    simp [h',v]
  rintro ⟨w,z,⟨v,h,rfl⟩,rfl⟩
  split
  · rename_i eq
    subst i
    refine ⟨(v+z • r.lift,z),?_,?_⟩
    · intro j hj
      rw [split_more r,add_sub_cancel_right,h j hj,
        show residual r j=0 from r.before j hj,smul_zero,add_zero]
    rw [split_more r,add_sub_cancel_right]
  exact ⟨(v,0),fun j hj => by simp [h j hj],by simp⟩

theorem Pivot.augFree (r : Pivot D c) :
    Indep M (Fin.cons (residual r r.atI) (D.front r.atI).col) := by
  intro x z eq
  rw [Fin.sum_univ_succ] at eq
  simp only [Fin.cons_zero,Fin.cons_succ] at eq
  let t := fun j => z (Fin.succ j)
  let a := M x + ∑ j, t j • (D.front r.atI).col j
  have aux : a + z 0 • residual r r.atI = 0 := by
    unfold a t
    rw [add_assoc,add_comm _ (z 0 • _)]
    exact eq
  have old : Earlier S r.atI a := (D.front r.atI).exacts _ |>.mpr ⟨x,t,rfl⟩
  obtain ⟨v,k,h⟩ := old
  have zero : z 0 = 0 := by
    apply r.force (x:=v)
    intro j hj
    rcases hj.eq_or_lt with u|u
    · subst j
      rwa [h]
    rw [k _ u, show residual r j = 0 from r.before _ u,smul_zero,add_zero]
  rw [zero,zero_smul,add_zero] at aux
  obtain ⟨a,b⟩ := (D.front r.atI).free x t aux
  refine ⟨a,?_⟩
  funext j
  exact Fin.cases zero (fun i => congrFun b i) j

def Pivot.addFront (r : Pivot D c) (i : I) : Front M (more S c) i (d+1) := by
  by_cases e : i = r.atI
  · subst i
    refine ⟨_,Nat.succ_le_succ (D.front r.atI).size,_,r.augFree,?_⟩
    intro y
    rw [r.image,if_pos rfl]
    constructor
    · rintro ⟨w,z,h,rfl⟩
      obtain ⟨x,t,rfl⟩ := ((D.front _).exacts _).mp h
      refine ⟨x,Fin.cons z t,?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      abel
    rintro ⟨x,t,rfl⟩
    refine ⟨_,t 0,((D.front _).exacts _).mpr ⟨x,fun j => t j.succ,rfl⟩,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    abel
  refine ⟨_,(D.front i).size.trans (Nat.le_succ _),_,(D.front i).free,?_⟩
  intro y
  rw [r.image,if_neg e,← (D.front i).exacts]
  simp

#print axioms Pivot.addFront
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetAdd -/

/- Start of Chord7JetDesign -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Erdos104.Anchor
variable {X : α → ℂ × ℂ} {Y : M2.Row α → ℂ × ℂ} {τ : K →+* ℂ}
  [CharZero K]

theorem match_chord (al : Align (sites A) A X Y P C τ) (i l : α) (hi : i ∈ sites A)
    (hl : l ∈ sites A) : τ (chord (P i) (P l)) = chord (X i) (X l) := by
  obtain ⟨a,b,h,u,_⟩ := al.move
  have eq : τ (chord (P i) (P l)) = chord (mapVec τ (P i)) (mapVec τ (P l)) := by
    simp [chord,mapVec]
  rw [eq,u i hi,u l hl]
  simp only [pose,chord]
  field_simp
  <;> ring

theorem constructed (ph : Physical A M2.supp (sites A) P C)
    (al : Align (sites A) A X Y P C τ) (sh : M1.Shape A M2.supp X)
    {D : Finset (α × Fin 2)} (h : Chart (incidence A P C) (slot K A) D) (hj : 2 ≤ j) :
    ∃ x : Fin 2 → ℕ → Vars K A,
      (∀ t, Produced K _ j (incidence A P C) (slot K A) D (x t)) ∧
      Raw (sites A) A M2.supp P C (fun t => pointJet P (x t))
        (fun t => centerJet C (x t)) j := by
  choose i hi l hl r hr s hs good using fun e : A => sh e.val e.property
  let f := fun e => chordDiff (A:=A) P (i e) (l e)
  let g := fun e => chordDiff (A:=A) P (r e) (s e)
  have det : Witness (incidence A P C) (slot K A) f g := by
    intro e
    have mi := support e.property (hi e)
    have ml := support e.property (hl e)
    have mr := support e.property (hr e)
    have ms := support e.property (hs e)
    have eq := good e
    rw [← match_chord al _ _ mi ml,← match_chord al _ _ mr ms] at eq
    obtain ⟨D,E,du,eu,ev⟩ := differential _ _ _ eq
    refine ⟨_,_,admitted D ph,admitted E ph,?_⟩
    unfold f g
    rw [chord_velocity D _ _ mi ml,chord_velocity E _ _ mr ms,chord_velocity E _ _ mi ml,
      du,ev,eu,one_mul,zero_mul]
    exact one_ne_zero
  obtain ⟨x,y,u,v,w⟩ := det.stop h hj
  let z := ![x,y]
  have pr (t : Fin 2) : Produced K _ j (incidence A P C) (slot K A) D (z t) := by
    fin_cases t
    · exact u
    exact v
  refine ⟨z,pr,fun _ _ _ => rfl,fun _ _ _ => rfl,
    fun t => (pr t).passes ph,?_⟩
  intro e he
  let a : A := ⟨e,he⟩
  refine ⟨_,hi a,_,hl a,_,hr a,_,hs a,?_⟩
  simp only [change_coeff]
  exact w a

#print axioms constructed
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetDesign -/

/- Start of Local7Columns -/
section


/-! All extra columns come from a fixed finite list. Their local bounds on the scaled cores recover global height bounds including the cost of the actual weighted reduction. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7 A2
variable [DecidableEq α] {A : Finset (M2.Row α)} {X : α → F × F} {Y : M2.Row α → F × F}
    {c : Jac7.Coeff α F} {d : M2.Row α → α → F} {W : Finset (α × Fin 2)}
    {u : P → α → ℕ} {v : P → M2.Row α → ℕ} {a b : P → ℕ} {R T h : ℕ}
    [Fintype β] {cols : RootColumns F A W β}

variable {Z : Finset (RawColumn F A W)}

def columnLow (u : P → α → ℕ) (v : P → M2.Row α → ℕ) (R : ℕ) (b : P → ℕ)
    (cols : RootColumns F A W β) :=
  ∀ p h, b p ≤ h → ∀ i, (Jet7.core (rowMeter A W u v) p R h).low (cols i) h

lemma column_global (q : 0 < R) (pack : Packed A) (wave : Waves A X Y c d B)
    (design : Data (sites A) A M2.supp D)
    (r : Prices P (sites A) A M2.supp c W u v D (150*B) 1)
    (covers : CoversColumns P Z) (allowed : ∀ i, cols i ∈ Z)
    (low : columnLow u v R b cols) (j : β) :
    let n := R*256*(150*B) + ∑ p, b p
    (∀ e ∈ A, height (reducedColumn d cols e j) ≤ 3*(n+8*B)) ∧
    (∀ w ∈ W, height (reducedPin cols w j) ≤ n) := by
  have raw (p : P) (h : ℕ) (bh : b p ≤ h) (e : A) (he : R*edgePrice M2.supp u v p e.val ≤ h) :
      ∀ i, poleAt p.val ((cols j).1 e i) ≤ h := by
    apply (low p h bh j).1 e
    rw [← price_inside,Nat.le_div_iff_mul_le q,Nat.mul_comm]
    exact he
  obtain ⟨e,w⟩ := column_height design (fun _ h => (Jac7.sizes pack h).ge) r covers (allowed j) raw
    (fun p h bh => (low p h bh j).2)
  exact ⟨fun e0 m => reduced_column_height pack wave cols ⟨e0,m⟩ j (e ⟨e0,m⟩),
    fun v0 m => reduced_pin_height cols ⟨v0,m⟩ j (w ⟨v0,m⟩)⟩

lemma column_local (q : 0 < R) (low : columnLow u v R b cols)
    (paid : ∀ p e, e ∈ A → EdgeLow X Y c d p.val e (v p e)) (p : P) (h : ℕ) (bh : b p ≤ h) :
    (∀ e ∈ A, ∀ j, poleAt p.val (reducedColumn d cols e j) ≤
      2 * max h (edgePrice M2.supp (timesPrice R u) (timesPrice R v) p e)) ∧
    (∀ w ∈ W, ∀ j, poleAt p.val (reducedPin cols w j) ≤ 2*h) := by
  constructor
  · intro e m j
    let n := max h (edgePrice M2.supp (timesPrice R u) (timesPrice R v) p e)
    have nh : h ≤ n := le_max_left .. 
    have em : edgePrice M2.supp (timesPrice R u) (timesPrice R v) p e ≤ n := le_max_right ..
    have a := (scaled_inside q p e).mp ((price_inside p e).mp em)
    have sm := (low p n (bh.trans nh) j).1 ⟨e,m⟩ a
    rw [reducedColumn,dif_pos m,two_mul]
    change poleAt p.val (∑ i : M2.supp e, (cols j).1 ⟨e,m⟩ i * d e i.val) ≤ n+n
    exact total_le univ (fun i _ => mul_le (sm i) (((paid p e m).aux i.val i.property).1.trans
      (a.2.trans (Nat.div_le_self ..))))
  intro w m j
  rw [reducedPin,dif_pos m]
  exact ((low p h bh j).2 ⟨w,m⟩).trans (Nat.le_mul_of_pos_left _ (by decide))
#print axioms column_global
#print axioms column_local
end Panel5.Block7.Places7
end

end
/- End of Local7Columns -/

/- Start of Local7Plain -/
section




/-! Build the Plain estimate for the original site-and-center equations
from the quantitative core bound. -/
open Finset Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] [DecidableEq α] [Algebra RF K] [FiniteDimensional RF K]
  [Algebra ℂ K] [IsScalarTower ℂ RF K]
  {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
  {c : Jac7.Coeff α K} {d : M2.Row α → α → K} {B F : Nat}
  {D : Finset (α × Fin 2)} {L : Finset (Spot K)}

theorem plain_bill_from_edge (inv : LocalInverse) (pack : Packed A)
    (physical : Chassis A M2.supp (sites A) P C B) (wave : Waves A P C c d B)
    (pins : D ⊆ rangeSlots A) (chart : Chart (incidence A P C) (slot K A) D)
    (design : A1.Data (sites A) A M2.supp F) (big : 8*F ≤ (sites A).card)
    (positive : ∃ y : K, 0 < height y ∧ height y ≤ B)
    (z : M2.Row α → K)
    (edge_witness : ∀ e ∈ A, height (z e) ≤ 150*B ∧
      ∀ p : L, EdgeLow P C c d p.val e (poleAt p.val (z e))) :
    ∃ u : L → α → Nat, ∃ a : L → Nat,
      let v := fun (p : L) e => poleAt p.val (z e)
      Prices L (sites A) A M2.supp c D u v F (150*B) 1 ∧
      SolvesOnStars L (sites A) A M2.supp c u v ∧
      (∀ p i, i ∈ sites A → poleAt p.val (P i).1 ≤ u p i ∧ poleAt p.val (P i).2 ≤ u p i) ∧
      (∀ p h, a p ≤ h → FloorAt (sites A) D (u p) F h) ∧
      (∑ p, a p) ≤ coreCost F D.card 0 1 (150*B) ∧
      (∀ p h, a p ≤ h → CoreBound p.val (sites A) A M2.supp c D (u p) (v p) h 4) ∧
      Plain (rootMap (incidence A P C) (slot K A) D) (varMeter A u v) (rowMeter A D u v) a 8 ∧
      ∀ p h, a p ≤ h → ∀ (x : Vars K A) Z, (varMeter A u v p h).low x Z →
        (rowMeter A D u v p h).low ((rootMap (incidence A P C) (slot K A) D) x) (Z+h) := by
  let cols : RootColumns K A D PEmpty := fun i => PEmpty.elim i
  have independent : Indep (rootMap (incidence A P C) (slot K A) D) cols := by
    intro x y h
    have core : rootMap (incidence A P C) (slot K A) D x = 0 := by simpa using h
    refine ⟨chart.sep x (congrArg Prod.fst core) ?_,funext fun j => PEmpty.elim j⟩
    intro i hi
    exact congrFun (congrArg Prod.snd core) ⟨i,hi⟩
  have mat : FixedMatrix (sites A) A M2.supp c (reducedColumn d cols) D (reducedPin cols) F (10*B) :=
    fixedMatrix_from_root pack physical wave pins cols independent design big le_rfl
      (fun _ _ j => PEmpty.elim j) (fun _ _ j => PEmpty.elim j)
  let s := fun i => A2.split (P i)
  have site_height (i : α) (hi : i ∈ sites A) (j : Fin 2) : height (s i j) ≤ 10*B := by
    have b := physical.points i hi
    fin_cases j
    · exact b.1.trans (by omega)
    · exact b.2.trans (by omega)
  have edge_height (e) (he : e ∈ A) := (edge_witness e he).1
  have coeff (p : L) (e : M2.Row α) (he : e ∈ A) (i : α) (hi : i ∈ M2.supp e) (j : Fin 2) :=
    ((edge_witness e he).2 p).coeff i hi j
  obtain ⟨u,u_bound,prices,solves⟩ :=
    prices_from_global_edge mat s z site_height edge_height coeff
  have bill : max (5*(10*B)) (150*B) = 150*B := max_eq_right (by omega)
  rw [bill] at prices
  obtain ⟨a,cost,inside⟩ := base_threshold inv (widen_matrix mat (by omega)) prices solves
    (by obtain ⟨y,pos,le⟩ := positive; exact ⟨y,pos,le.trans (by omega)⟩)
  have sites (p : L) (i : α) (hi : i ∈ sites A) :
      poleAt p.val (P i).1 ≤ u p i ∧ poleAt p.val (P i).2 ≤ u p i :=
    ⟨u_bound p i 0,u_bound p i 1⟩
  have floor (p : L) (h : Nat) (ah : a p ≤ h) := (inside p h ah).1
  have matrix_bound (p : L) (h : Nat) (ah : a p ≤ h) := (inside p h ah).2
  refine ⟨u,a,prices,solves,sites,floor,?_,matrix_bound,?_,?_⟩
  · simpa only [Fintype.card_pempty] using cost
  · exact plain_from_core physical wave sites (fun p e he => (edge_witness e he).2 p) matrix_bound
  · intro p h bh x Z low
    exact root_load pins sites (fun p e he => (edge_witness e he).2 p) p (floor p h bh).1 x low

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
theorem initial_bill_polynomial {D pins T B : Nat} (small : pins ≤ T) :
    coreCost D pins 0 1 (150*B) ≤ (D+T+2)^180*B := by
  let Q := D+T+2
  have q2 : 2 ≤ Q := by dsimp [Q]; omega
  have q0 : 0 < Q := by omega
  have qd : D ≤ Q := by dsimp [Q]; omega
  have qt : pins ≤ Q := small.trans (by dsimp [Q]; omega)
  have first_scaler : (100*D+pins) ≤ Q^9 := by
    have hundred : 100 ≤ Q^7 :=
      (by decide : 100 ≤ (2:Nat)^7).trans (Nat.pow_le_pow_left q2 7)
    have a : 100*D ≤ Q^8 := by
      exact (Nat.mul_le_mul hundred qd).trans_eq (pow_succ Q 7).symm
    have b : pins ≤ Q^8 := qt.trans (Nat.le_pow (by decide))
    exact (Nat.add_le_add a b).trans (by rw [← mul_two,pow_succ Q 8]; exact Nat.mul_le_mul_left _ q2)
  have eighty : 80 ≤ Q^7 := (by decide : 80 ≤ (2:Nat)^7).trans (Nat.pow_le_pow_left q2 7)
  have one_fifty : 150 ≤ Q^8 := (by decide : 150 ≤ (2:Nat)^8).trans (Nat.pow_le_pow_left q2 8)
  have twenty : 20 ≤ Q^5 := (by decide : 20 ≤ (2:Nat)^5).trans (Nat.pow_le_pow_left q2 5)
  have six : 6 ≤ Q^3 := (by decide : 6 ≤ (2:Nat)^3).trans (Nat.pow_le_pow_left q2 3)
  have first : (100*D+pins)*80*(150*B) ≤ Q^24*B := by
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul first_scaler eighty) one_fifty) (le_refl B)
    simpa only [Nat.mul_assoc,← pow_add] using v
  have second : 2*(20*D)*invoice D 0 (corePay 1) (150*B) ≤ Q^118*B := by
    have z : D+2 ≤ Q := by dsimp [Q]; omega
    have first : 2*(20*D) ≤ Q^7 := calc
      _ ≤ Q*(Q^5*Q) := Nat.mul_le_mul q2 (Nat.mul_le_mul twenty qd)
      _ = Q^1*(Q^5*Q^1) := by simp only [pow_one]
      _ = _ := by rw [← pow_add,← pow_add]
    have last : invoice D 0 (corePay 1) (150*B) ≤ Q^111*B := calc
      _ ≤ Q^100*(Q^3*(Q^8*B)) := Nat.mul_le_mul (Nat.pow_le_pow_left z 100)
        (Nat.mul_le_mul six (Nat.mul_le_mul one_fifty (le_refl B)))
      _ = (Q^100*(Q^3*Q^8))*B := by
        rw [mul_assoc (Q^100) (Q^3*Q^8) B,mul_assoc (Q^3) (Q^8) B]
      _ = (Q^100*Q^3*Q^8)*B := by rw [mul_assoc (Q^100) (Q^3) (Q^8)]
      _ = _ := by rw [← pow_add,← pow_add]
    exact (Nat.mul_le_mul first last).trans_eq (by rw [← mul_assoc,← pow_add])
  have raise : Q^24 ≤ Q^118 := Nat.pow_le_pow_right q0 (by decide)
  calc
    _ ≤ Q^118*B+Q^118*B := add_le_add (first.trans (Nat.mul_le_mul_right _ raise)) second
    _ ≤ _ := by
      rw [← add_mul,← mul_two]
      apply Nat.mul_le_mul_right
      exact (Nat.mul_le_mul_left _ q2).trans_eq (pow_succ Q 118).symm |>.trans
        (Nat.pow_le_pow_right q0 (by decide))

#print axioms plain_bill_from_edge
#print axioms initial_bill_polynomial
end Panel5.Block7.Jet7
end

end
/- End of Local7Plain -/

/- Start of Chord7RichPush -/
section




/-! Source-curve projection uniformly across all first-role parameters.
Only the qualitative finite-fiber theorem is used for sparsity. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}

def movingCost (j t : ℕ) := pointCost (times (j+1) t)

def ProjectGraph (V : I → Link ℂ) (i : X → I) (a : X → Pt ℂ) (v : X → Morse7.Room (Fin 12))
    (d : ℕ) :=
  Form (realLaw v).more.more.more.more d
    (fun w => V (i (root (root w))) (a (root (root w))) (port w) (port (root w)))

theorem push_source (uniform : Uniform V) (small : ∀ i x q, Small (V i x q))
    {i : X → I} {a : X → Pt ℂ} {v : X → Morse7.Room (Fin 12)}
    {q : Y → Pt ℂ} {r : Z → Pt ℂ} (hit : ∀ x y z, J x y z → V (i x) (a x) (q y) (r z))
    (form : ProjectGraph V i a v d) (j : ℕ) :
    ProjectInput J q r j (movingCost j d) := by
  intro f b n
  let p (x : X) (z : Pt ℂ) := ∃ y, f y = 0 ∧ V (i x) (a x) y z
  have sp (x : X) : Sparse (p x) :=
    notBroad (uniform.imageSmall Concrete.closed Concrete.large small (i x) (a x) b n)
  let M := (realLaw v).more.more
  have eq := M.more.more.eq_zero ((Plain.fresh M).eval b)
  have form' : Form M (movingCost j d) (fun w => p (root w) (port w)) :=
    point_ex (fun w y => f y = 0 ∧ V (i (root w)) (a (root w)) y (port w)) (eq.inter form)
  exact ⟨p,v,form',sp,fun x y z h e => ⟨q y,e,hit _ _ _ h⟩⟩

theorem move_growth {f t : ℕ → ℕ} (b : Growth f) (v : Growth t) :
    Growth (fun d => movingCost (f d) (t d)) :=
  ((b.add Growth.one).timesG v).project.project

#print axioms push_source
end Chord7.Rich

end
end
/- End of Chord7RichPush -/

/- Start of Chord7JetRelease -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {D : Fold M S d} {c : I → Y}

def Pivot.fold (r : Pivot D c) (inj : Function.Injective (more S c)) :
    Fold M (more S c) (d+1) where
  inj := inj
  norm f w := if f r.atI then (D.norm f w.1,w.2)
              else (D.norm f (w.1-w.2 • r.lift),0)
  keeps := by
    rintro f down ⟨x,z⟩ i hi
    split
    · rw [more_apply,more_apply,D.keeps f down _ _ hi]
    rename_i no
    have lt : i < r.atI := by
      by_contra! g
      apply no
      rcases g.eq_or_lt with e|e
      · rwa [e]
      exact down i hi _ e
    rw [more_apply,D.keeps f down _ _ hi,zero_smul,add_zero,split_more r x z i,
      show residual r i=0 from r.before _ lt,smul_zero,add_zero]
  front := r.addFront

def aug (r : Pivot D c) : Fin ((D.front r.atI).n + 1) → Y :=
  Fin.cons (residual r r.atI) (D.front r.atI).col

variable {p : Spot K} {mx : Meter p X} {my : Meter p Y} {h : ℕ}

theorem Good.residue (q : Good D mx my h) (r : Pivot D c) (small : ∀ i, my.low (c i) 0)
    (i : I) : my.low (residual r i) (h+h) :=
  my.plus (q.load r.lift h (r.cost q small) i) (my.grow (small i) (by omega))

theorem Good.extras (q : Good D mx my h) (r : Pivot D c) (small : ∀ i, my.low (c i) 0) :
    ∀ i, my.low (aug r i) (h+h) := by
  intro i
  cases i using Fin.cases with
  | zero => exact q.residue r small _
  | succ i => exact my.grow (q.light _ i) (by omega)

theorem Good.columns (q : Good D mx my h) (r : Pivot D c) (small : ∀ i, my.low (c i) 0) :
    ∀ i j, my.low ((r.addFront i).col j) (h+h) := by
  intro i
  by_cases e : i=r.atI
  · subst i
    rw [Pivot.addFront,dif_pos rfl]
    exact q.extras r small
  rw [Pivot.addFront,dif_neg e]
  exact fun j => my.grow (q.light i j) (by omega)

theorem Good.pay (q : Good D mx my h) (r : Pivot D c) (small : ∀ i, my.low (c i) 0)
    {x : X} {z : K} {Z : ℕ}
    (low : ∀ j ≤ r.atI, my.low (more S c (x,z) j) Z)
    (test : ∀ (u : A) (t : Fin ((D.front r.atI).n + 1) → K) (a : ℕ),
      my.low (M u + ∑ i, t i • aug r i) a → ∀ i, poleAt p (t i) ≤ a+h) :
    poleAt p z ≤ Z+3*h := by
  let v := x-z • r.lift
  have out (j) (hj : j ≤ r.atI) : my.low (S v j + z • residual r j) Z := by
    rw [show S v j + z • residual r j = _ from (split_more r x z j).symm]
    exact low _ hj
  let f := fun j => j < r.atI
  have down : Down f := fun _ u _ a => a.trans u
  have bound : mx.low (D.norm f v) (Z+h) := by
    apply q.solve _ down
    intro j hj
    simpa only [show residual r j=0 from r.before _ hj,smul_zero,add_zero] using
      out j (le_of_lt hj)
  have span : Earlier S r.atI (S (v-D.norm f v) r.atI) := by
    refine ⟨_,fun j hj => ?_,rfl⟩
    rw [map_sub,Pi.sub_apply,D.keeps _ down _ _ hj,sub_self]
  obtain ⟨u,t,e⟩ := ((D.front r.atI).exacts _).mp span
  have g : my.low (M u + ∑ i, (Fin.cons z t : Fin ((D.front r.atI).n + 1) → K) i • aug r i) (Z+h+h) := by
    rw [Fin.sum_univ_succ]
    simp only [aug,Fin.cons_succ,Fin.cons_zero]
    rw [add_comm (z • _), ← add_assoc,e,map_sub,Pi.sub_apply,sub_add_eq_add_sub]
    exact my.minus (my.grow (out _ le_rfl) (by omega)) (q.load _ _ bound _)
  exact (test u (Fin.cons z t) _ g 0).trans (by omega)

#print axioms Good.pay
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRelease -/

/- Start of Chord7JetGoals -/
section

open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K]
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K}

def fee (D T j : ℕ) := ((D+T+2)^180+j+2)^(12*(T+1))

def LocalRate (L : Finset (Spot K)) (j b : ℕ) (x : ℕ → Vars K A) : Prop :=
  (∀ i ∈ sites A, ∀ n < j, ∑ p : L, poleAt p.val (site i (x n)).1 ≤ b ∧
      ∑ p : L, poleAt p.val (site i (x n)).2 ≤ b) ∧
  (∀ e ∈ A, ∀ n < j, ∑ p : L, poleAt p.val (center e (x n)).1 ≤ b ∧
      ∑ p : L, poleAt p.val (center e (x n)).2 ≤ b)

variable [CharZero K]
def Paid (A : Finset (M2.Row α)) (P : α → K × K) (C : M2.Row α → K × K)
    (B D T : ℕ) : Prop :=
  ∀ (W : Finset (α × Fin 2)), W ⊆ rangeSlots A → W.card ≤ T →
    Chart (incidence A P C) (slot K A) W →
    ∀ j, 2 ≤ j → ∀ x, Produced K _ j (incidence A P C) (slot K A) W x →
    ∀ L, LocalRate L j (fee D T j * B) x

#print Paid
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetGoals -/

/- Start of Local7Ledger -/
section


/-! A uniform polynomial independent of the slope and of the chosen augmented matrix. Per release the new bill is paid from the existing scaled budget. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7 A2
variable [DecidableEq α] {A : Finset (M2.Row α)} {X : α → F × F} {Y : M2.Row α → F × F}
    {c : Jac7.Coeff α F} {d : M2.Row α → α → F} {W : Finset (α × Fin 2)}
    {u : P → α → ℕ} {v : P → M2.Row α → ℕ} {a b : P → ℕ} {R T h : ℕ}
    [Fintype β] {cols : RootColumns F A W β}

def capRate (D T : ℕ) := (D+T+2)^180

lemma cap_high (D T : ℕ) : 65536 ≤ capRate D T := by
  have q : 2 ≤ D+T+2 := by omega
  exact (by decide : 65536 ≤ (2 : ℕ)^16).trans
    ((Nat.pow_le_pow_left q _).trans (Nat.pow_le_pow_right (by omega) (by decide : 16 ≤ 180)))

lemma initial_expand (q : 0 < R) (B D T : ℕ) (b : P → ℕ) :
    let M := 4 * Jet7.budget (capRate D T * B) R b
    R * (150*B) ≤ M ∧ 10*B ≤ M ∧ 3 * (R*256*(150*B) + (∑ p, b p) + 8*B) ≤ M := by
  have e := Nat.mul_le_mul_left R (Nat.mul_le_mul_right B (cap_high D T))
  rw [mul_left_comm R] at e
  have g : B ≤ R*B := Nat.le_mul_of_pos_left _ q
  dsimp only [Jet7.budget]
  rw [Nat.mul_assoc R 256,mul_left_comm R 256,mul_left_comm R 150]
  omega

lemma ledger_limit {m : ℕ} (mle : m ≤ T) (U : ℕ) :
    U + m * invoice D m (extraPay 2 4 1) (4*U) ≤ capRate D T * U := by
  let Q := D+T+2
  have q : 2 ≤ Q := by dsimp [Q]; omega
  have d : D+m+2 ≤ Q := by dsimp [Q]; omega
  have t : m ≤ Q := by omega
  have a : 36 ≤ Q^6 := (by decide : 36 ≤ (2 : ℕ)^6).trans (Nat.pow_le_pow_left q 6)
  have g : m*((D+m+2)^100*36) ≤ Q^107 := by
    refine (Nat.mul_le_mul t (Nat.mul_le_mul (Nat.pow_le_pow_left d 100) a)).trans_eq ?_
    rw [←pow_add,←pow_succ']
  have small : 1 ≤ Q^107 := Nat.one_le_pow _ _ (by omega)
  have h : 1 + m*((D+m+2)^100*36) ≤ capRate D T := by
    refine (Nat.add_le_add small g).trans ?_
    rw [←mul_two]
    have v := (Nat.mul_le_mul_left (Q^107) q).trans_eq (pow_succ Q 107).symm
    exact v.trans (Nat.pow_le_pow_right (by omega) (by decide : 108 ≤ 180))
  refine le_trans ?_ (Nat.mul_le_mul_right U h)
  rw [add_mul,one_mul]
  apply le_of_eq
  unfold invoice extraPay
  rw [←Nat.mul_assoc (2+2+4+1),←Nat.mul_assoc ((D+m+2)^100),←Nat.mul_assoc m]

#print axioms initial_expand
#print axioms ledger_limit
end Panel5.Block7.Places7
end

end
/- End of Local7Ledger -/

/- Start of Chord7RichPair -/
section

/-! One absolute exponent works at every source degree, for either
the physical or the coded graph, with both projection directions. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}

def reverse (V : I → Link ℂ) := fun i a r q => V i a q r

lemma projection_raise {q : Y → Pt ℂ} {r : Z → Pt ℂ} {j' : ℕ}
    (h : ProjectInput J q r j' d) (smaller : j ≤ j') : ProjectInput J q r j d :=
  fun f u nz => h f (upPlane u smaller) nz

lemma graph_raise {i : X → I} {a : X → Pt ℂ} {v : X → Morse7.Room (Fin 12)}
    (h : ProjectGraph V i a v d) (le : d ≤ e) : ProjectGraph V i a v e :=
  Form.raise h le

theorem both_cost (b : ℕ) :
    ∃ a : ℕ, ∀ {d r : ℕ}, r ≤ (d+2)^b →
      ∀ {X Y Z I : Type} {V : I → Link ℂ} {J : X → Y → Z → Prop}
        {D : Realization ℂ J} {S : RealSlice ℂ} {n : ℕ} {i : X → I}
        {u : X → Pt ℂ} {v : X → Morse7.Room (Fin 12)},
      Table D S n → Uniform V →
      (∀ i a q, Small (V i a q)) → (∀ i a r, Small (fun q => V i a q r)) →
      (∀ x y z, J x y z → V (i x) (u x) (D.q y) (D.r z)) →
      ProjectGraph V i u v r → ProjectGraph (reverse V) i u v r →
      ∀ j, Nonempty (ImageOffer D n j ((d+j+2)^a)) := by
  have grow := move_growth Growth.self (pow_growth (Growth.self.add (Growth.const 2)) b)
  obtain ⟨e,ceiling⟩ := grow
  obtain ⟨a,cost⟩ := image_offer e
  refine ⟨a,?_⟩
  intro d r price X Y Z I V J D S n i u v t uf left right inc fw bw j
  have le : r ≤ (d+j+2)^b := price.trans (Nat.pow_le_pow_left (by omega) _)
  have f := push_source uf left inc (graph_raise fw le) (d+j)
  have w := push_source (V:=reverse V) uf.swap right
    (J:=swapH J) (i:=i) (a:=u) (q:=D.r) (r:=D.q)
    (fun x z y h => inc x y z h) (graph_raise bw le) (d+j)
  exact cost (d:=d) t (projection_raise f (by omega)) (projection_raise w (by omega))
    (ceiling (d+j)) (ceiling (d+j)) le_rfl

#print axioms both_cost
end Chord7.Rich

end
end
/- End of Chord7RichPair -/

/- Start of Chord7JetPaid -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {D : Fold M S d} {c : I → Y}

variable {p : Spot K} {mx : Meter p X} {my : Meter p Y} {h : ℕ}

theorem Good.paid (q : Good D mx my h) (r : Pivot D c) (small : ∀ i, my.low (c i) 0)
    (inj : Function.Injective (more S c))
    (test : ∀ (u : A) (t : Fin ((D.front r.atI).n + 1) → K) (a : ℕ),
      my.low (M u + ∑ i, t i • aug r i) a → ∀ i, poleAt p (t i) ≤ a+h) :
    Good (r.fold inj) mx.extra my (4*h) := by
  constructor
  · rintro ⟨x,z⟩ Z ⟨l,k⟩ i
    exact my.plus (my.grow (q.load x Z l i) (by omega))
      (my.grow (my.times k (small i)) (by omega))
  · rintro f down ⟨x,z⟩ Z out
    simp only [Pivot.fold, Meter.extra]
    split
    · rename_i on
      have zp : poleAt p z ≤ Z+3*h := by
        refine q.pay (x:=x) r small ?_ test
        intro j hj
        rcases hj.eq_or_lt with u|u
        · subst j
          exact out _ on
        exact out _ (down _ on j u)
      refine ⟨mx.grow (q.solve f down x (Z+3*h) ?_) (by omega),zp.trans (by omega)⟩
      intro i hi
      have b := my.minus (my.grow (out i hi) (show Z ≤ Z+3*h by omega))
        (my.grow (my.times zp (small i)) (by omega))
      simpa only [more_apply,add_sub_cancel_right] using b
    rename_i off
    refine ⟨mx.grow (q.solve f down (x-z • r.lift) Z ?_) (by omega),by simp⟩
    intro i hi
    have lt : i < r.atI := by
      by_contra! g
      apply off
      rcases g.eq_or_lt with e|e
      · rwa [e]
      exact down i hi _ e
    have b := out i hi
    rw [split_more r,show residual r i=0 from r.before _ lt,smul_zero,add_zero] at b
    exact b
  exact fun i j => my.grow (q.columns r small i j) (by omega)

#print axioms Good.paid
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetPaid -/

/- Start of Chord7JetSupply -/
section



open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K]
    {c : Jac7.Coeff α K} {d : M2.Row α → α → K}

variable [Algebra ℂ K] [IsScalarTower ℂ RF K] [CharZero K]

def Supply (A : Finset (M2.Row α)) (P : α → K × K) (C : M2.Row α → K × K)
    (B D T : ℕ) : Prop :=
  let F := (D+T+2)^180
  ∀ (W : Finset (α × Fin 2)), W ⊆ rangeSlots A → W.card ≤ T →
    Chart (incidence A P C) (slot K A) W →
    ∀ (L₀ : Finset (Spot K)) (Z : Finset (Rows K A × (W → K))),
    ∃ L : Finset (Spot K), L₀ ⊆ L ∧
    ∃ (u : L → α → ℕ) (v : L → M2.Row α → ℕ) (b : L → ℕ),
    let M := rootMap (incidence A P C) (slot K A) W
    let mx := varMeter A u v
    let my := rowMeter A W u v
    (∑ p, b p) ≤ F*B ∧
    (∀ i ∈ sites A, ∑ p, u p i ≤ F*B) ∧
    (∀ e ∈ A, ∑ p, v p e ≤ F*B) ∧
    (∀ p h, b p ≤ h → ∀ x a, (mx p h).low x a → (my p h).low (M x) (a+F*h)) ∧
    Plain M mx my b F ∧ Extra M my b T (F*B) F Z

#print Supply
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetSupply -/

/- Start of Extract7Finish -/
section


/-! Recover all requested coordinates from the integrated bounds at enlarged finite sets of places. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000
namespace Jet7
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Places7
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] [DecidableEq α] [Algebra RF K] [FiniteDimensional RF K]
    [Algebra ℂ K] [IsScalarTower ℂ RF K] [CharZero K]
    {A : Finset (M2.Row α)} {D T j B R : ℕ} {L₀ L : Finset (Spot K)}
    {u : L → α → ℕ} {v : L → M2.Row α → ℕ} {b : L → ℕ} {x : ℕ → Vars K A}

theorem finish_bill {F m : ℕ} (q : m ≤ (F+j+2)^(8*(T+1))*B) :
    2*j*(4*m) ≤ (F+j+2)^(12*(T+1))*B := by
  have z : 2 ≤ F+j+2 := by omega
  have le : 8*j ≤ (F+j+2)^4 := by
    rw [show 4=3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left z 3) (by omega)
  rw [show 2*j*(4*m)=8*j*m by ring]
  refine (Nat.mul_le_mul le q).trans ?_
  rw [←Nat.mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem finish_entry {w : K × K} {F : ℕ} {c : L → ℕ}
    (sub : L₀ ⊆ L) (hr : 0 < R) (hc : ∑ p, c p ≤ 4*(F*B))
    (hbudget : budget (F*B) R b ≤ (F+j+2)^(8*(T+1))*B)
    (g : ∀p:L, ∀h, b p ≤ h → c p ≤ h/R →
      poleAt p.val w.1 ≤ 2*j*h ∧ poleAt p.val w.2 ≤ 2*j*h) :
    (∑ p : L₀, poleAt p.val w.1) ≤ (F+j+2)^(12*(T+1))*B ∧
      (∑ p : L₀, poleAt p.val w.2) ≤ (F+j+2)^(12*(T+1))*B := by
  let h p := b p + c p*R
  have cost : (∑ p, h p) ≤ 4*budget (F*B) R b := by
    unfold h budget
    rw [sum_add_distrib,←sum_mul]
    have v := Nat.mul_le_mul_right R hc
    rw [Nat.mul_assoc 4,Nat.mul_comm (F*B) R] at v
    omega
  have p (t:L) := g t (h t) (Nat.le_add_right ..) ((Nat.le_div_iff_mul_le hr).mpr
    (Nat.le_add_left ..))
  have aux (a:K) (small : ∀p:L, poleAt p.val a ≤ 2*j*h p) :
      (∑ p:L₀, poleAt p.val a) ≤ (F+j+2)^(12*(T+1))*B := by
    have zz : (∑ p:L₀,poleAt p.val a) ≤ ∑ p:L,poleAt p.val a := by
      rw [sum_coe_sort L₀ (fun p=>poleAt p a),sum_coe_sort L (fun p=>poleAt p a)]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    refine zz.trans ((sum_le_sum (s:=univ) fun t _=>small t).trans ?_)
    rw [←mul_sum]
    exact (Nat.mul_le_mul_left _ cost).trans (finish_bill hbudget)
  exact ⟨aux _ (fun t=>(p t).1),aux _ (fun t=>(p t).2)⟩

theorem finish_rate (pack : Packed A) (sub : L₀ ⊆ L)
    (hu : ∀i∈sites A, ∑ p, u p i ≤ (D+T+2)^180*B)
    (hv : ∀e∈A, ∑ p, v p e ≤ (D+T+2)^180*B)
    (hr : 0 < R)
    (hbudget : budget ((D+T+2)^180*B) R b ≤ ((D+T+2)^180+j+2)^(8*(T+1))*B)
    (hcore : ∀ p h, b p ≤ h → ∀ n < j, (core (varMeter A u v) p R h).low (x n) (2*j*h)) :
    LocalRate L₀ j (fee D T j * B) x := by
  constructor
  · intro i hi n hn
    refine finish_entry (c:=fun p=>u p i) sub hr ((hu i hi).trans ?_) hbudget ?_
    · exact Nat.le_mul_of_pos_left _ (by decide)
    intro p h hp ci
    simpa [site,hi] using (hcore p h hp n hn).1 ⟨i,hi⟩ ci
  intro e he n hn
  let c (p:L) := v p e + ∑ i∈M2.supp e, u p i
  refine finish_entry (c:=c) sub hr ?_ hbudget ?_
  · unfold c
    rw [sum_add_distrib,sum_comm (s:=univ) (t:=M2.supp e)]
    have a := sum_le_sum (s:=M2.supp e) (fun i hi => hu i (support he hi))
    rw [sum_const,smul_eq_mul,Jac7.sizes pack he] at a
    have := hv e he
    omega
  intro p h hp cc
  have ok : Inside M2.supp (u p) (v p) (h/R) e := by
    refine ⟨fun i hi=>?_, (Nat.le_add_right ..).trans cc⟩
    exact (single_le_sum (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_left ..).trans cc)
  simpa [center,he] using (hcore p h hp n hn).2 ⟨e,he⟩ ok

#print axioms finish_rate
end Jet7
end Panel5.Block7


end
end
/- End of Extract7Finish -/

/- Start of Extract7Frames -/
section


/-! One function-field placement suffices for every requested jet order. -/
open Real Finset Erdos104
open scoped BigOperators Classical
noncomputable section
namespace Panel5.Block7
set_option maxHeartbeats 1500000
namespace Jet7
open A0 A1 A2 Anchor CapScaleVal101 CapVal101 Erdos104Valuation Places7
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] [Algebra ℂ K] [Algebra RF K]
    [IsScalarTower ℂ RF K] [FiniteDimensional RF K] [CharZero K] [DecidableEq α]
    {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {B D T k h j : ℕ} {γ : ℝ} {X : α → ℂ × ℂ} {Y : M2.Row α → ℂ × ℂ}

/-- Local estimates are applied only to the actual constrained incidence systems. -/
def Applied : Prop :=
  ∀ {K α : Type} [Field K] [Algebra ℂ K] [Algebra RF K]
    [IsScalarTower ℂ RF K] [FiniteDimensional RF K] [CharZero K] [DecidableEq α]
    {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K} {B D T : ℕ},
    Packed A → A1.Data (sites A) A M2.supp D → 8*D ≤ (sites A).card →
    A2.Chassis A M2.supp (sites A) P C B → (∃u:K, 0 < height u ∧ height u ≤ B) →
    Paid A P C B D T

/-- If every entry had zero height then every jump would be constant and all
the median offsets would vanish. The positive scale rules this out. -/
theorem frame_witness (a : Anchor.Frame (sites A) A M2.supp X Y k h γ)
    (d : A0.Design A M2.supp (sites A) γ) :
    ∃u:a.K, 0 < height u ∧ height u ≤ a.B := by
  let : Algebra ℂ a.K := Algebra.compHom a.K (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF a.K := IsScalarTower.of_algebraMap_eq' rfl
  by_contra fail
  have cst (x : a.K) (small : height x ≤ a.B) : ∃z:ℂ, algebraMap ℂ a.K z = x := by
    apply (constant_iff a.K x).mp
    exact Nat.eq_zero_of_not_pos (fun pos => fail ⟨x,pos,small⟩)
  have cov : A0.Covers (functionPlaces a.K) ∅ a.p a.c A M2.supp := by
    intro e he i hi p _
    obtain ⟨x,hx⟩ := cst (a.p i).1 ((Nat.le_add_right ..).trans (a.vp i (support he hi)))
    obtain ⟨y,hy⟩ := cst (a.c e).1 ((Nat.le_add_right ..).trans (a.vc e he))
    rw [A0.jump,←hx,←hy,←map_sub]
    exact A1.const_ord p (x-y)
  have zero : A0.total (functionPlaces a.K) a.Z a.m a.p a.c A M2.supp = 0 := by
    refine sum_eq_zero fun e he => sum_eq_zero fun i hi => sum_eq_zero fun p _ => ?_
    rw [A0.ν,cov e he i hi p (notMem_empty _),a.med.off cov d p (notMem_empty _)]
    simp
  have tmp := a.scale
  rw [A0.scale,zero,zero_div] at tmp
  exact a.pos.ne tmp

theorem full_rate {ι : Type} {V : Finset ι} {q : ι → K × K}
    {y : Fin 2 → ι → ℕ → K × K} {b : ℕ}
    (q₀ : ∀i∈V,height (q i).1 + height (q i).2 ≤ B) (b₀ : B ≤ b)
    (lo : ∀ L : Finset (Spot K), ∀ t i, i ∈ V → ∀ n < j,
       (∑ p : L, poleAt p.val (y t i n).1) ≤ b ∧ (∑ p : L, poleAt p.val (y t i n).2) ≤ b) :
    A2.Rate V (fun t i => returnTo (q i) (y t i)) j 1 b := by
  intro t i hi n hn
  simp only [returnTo,one_mul]
  split
  · exact ⟨(Nat.le_add_right ..).trans ((q₀ i hi).trans b₀),
      (Nat.le_add_left ..).trans ((q₀ i hi).trans b₀)⟩
  constructor
  · rw [height_on (P:=(burden (y t i n).1).support) (fun _ h=>h)]
    exact (lo _ t i hi n hn).1
  rw [height_on (P:=(burden (y t i n).2).support) (fun _ h=>h)]
  exact (lo _ t i hi n hn).2

theorem paid_at (a : Anchor.Frame (sites A) A M2.supp X Y k h γ)
    [Algebra ℂ a.K] [IsScalarTower ℂ RF a.K] [CharZero a.K]
    (shape : M1.Shape A M2.supp X) (paid : Paid A a.p a.c a.B D T)
    {W : Finset (α × Fin 2)} (sw : W ⊆ rangeSlots A) (tw : W.card ≤ T)
    (chart : Chart (incidence A a.p a.c) (slot a.K A) W) (hj : 2 ≤ j) :
    Nonempty (Anchor.Extra a j (fee D T j)) := by
  obtain ⟨x,pr,raw⟩ := constructed a.phys a.match_ shape chart hj
  have l (L : Finset (Spot a.K)) (t : Fin 2) := paid W sw tw chart j hj (x t) (pr t) L
  have b : a.B ≤ fee D T j * a.B :=
    Nat.le_mul_of_pos_left _ (by unfold fee; positivity)
  refine ⟨_,_,raw,?_,?_⟩
  · exact full_rate (y := fun t i n => site i (x t n)) a.vp b (fun L t => (l L t).1)
  exact full_rate (y := fun t e n => center e (x t n)) a.vc b (fun L t => (l L t).2)

#print axioms frame_witness
#print axioms paid_at
/-- Reciprocal of the selected density, without rounding. -/
def denom (L:ℕ) : ℕ := 24*(6*2^L)^4

theorem sufficient {L:ℕ} (hl:1 ≤ L) : 8*denom L ≤ 2^(24*L^8) := by
  unfold denom
  rw [mul_pow,←Nat.mul_assoc,←Nat.mul_assoc,←pow_mul]
  refine le_trans (Nat.mul_le_mul_right _ (show 8*24*6^4 ≤ 2^18 by decide)) ?_
  rw [←pow_add]
  have : L ≤ L^8 := Nat.le_self_pow (by decide) L
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem design {L:ℕ} (d:A0.Design A M2.supp (sites A) (Block7.base L)) :
    A1.Data (sites A) A M2.supp (denom L) := by
  apply Anchor.density d (by unfold denom; positivity)
  unfold denom Block7.base Block7.rate Block7.density Block7.inverseD
  push_cast
  apply le_of_eq
  field_simp

open Cost7
theorem motion (S:Cost7.Scale) :
    Cost7.Motion S (fun L j=>fee (denom L) (S.t L) j) := by
  obtain ⟨C,h⟩ := S.cap
  have t : Tiny S 0 S.t :=
    ((Tiny.k C).mul (Tiny.self.pow 5)).mono fun L hL =>
      (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans (h L hL)
  have d : Tiny S 0 denom :=
    (Tiny.k 24).mul (((Tiny.k 6).mul Tiny.twos).pow 4)
  obtain ⟨k,u⟩ := ((((d.add t).add (Tiny.k 2)).pow 180).add (Tiny.k 1)).bound
  refine ⟨(k+1)*24,?_⟩
  intro L hl j
  have small : (denom L + S.t L + 2)^180+1 ≤ (2^L)^k := by
    simpa only [Cost7.bill,pow_zero,mul_one,pow_mul,Nat.mul_comm k L] using u L hl
  have up : (denom L + S.t L + 2)^180+j+2 ≤ (2^L*(j+2))^(k+1) := by
    rw [mul_pow]
    refine le_trans (b:=((denom L + S.t L + 2)^180+1)*(j+2)) ?_
      (Nat.mul_le_mul (small.trans (Nat.pow_le_pow_right (by positivity) (by omega)))
        (Nat.le_self_pow (by omega) _))
    rw [Nat.add_mul,one_mul,Nat.mul_add]
    omega
  unfold fee
  refine (Nat.pow_le_pow_left up _).trans ?_
  rw [←pow_mul,Nat.mul_assoc (k+1) 24]
  refine Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ ?_)
  have := S.one L hl
  omega

#print axioms motion

open EuclideanGeometry UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Bridge104 Erdos104C4.Bridge Erdos104C4 Anchor.G2 Panel5.Finite7
open scoped EuclideanGeometry

theorem finite_frames (pay : Applied) {L : ℕ} (hl:1 ≤ L) (r : Jac7.Control L T) :
    Room7.FiniteFrames 24 L (fee (denom L) T) := by
  intro B H z A col act rows sub size pack d I ok
  obtain ⟨ph,rv,re⟩ := actual_rows z (V:=sites A) act sub
  have shape := shapes (A:=A) (fun _ h => (rows _ (sub h)).2)
  have sharp := shape.sharp ph d.three
  obtain ⟨_,_,get⟩ := Anchor.many _ (Block7.base_pos L)
  obtain ⟨a,_⟩ := get 2 (by decide) ∅ (by simp) d ph sharp shape rv re
  let : Algebra ℂ a.K := Algebra.compHom a.K (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF a.K := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero a.K := charZero_of_injective_algebraMap (algebraMap ℂ a.K).injective
  have big : 2^(20*L^8) ≤ (sites A).card :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 20≤24))).trans size
  have ch := Jac7.place_chassis a sharp
  obtain ⟨W,subW,leW,c⟩ := initial pack.best.pack ch (r big pack sharp a)
  have prices : Paid A a.p a.c a.B (denom L) T :=
    pay pack.best.pack (design d) ((sufficient hl).trans size) ch (frame_witness a d)
  have family := fun j hj => paid_at (j:=j) a shape prices subW leW c hj
  obtain ⟨u⟩ := family 2 le_rfl
  refine ⟨u.second,?_⟩
  intro j hj
  obtain ⟨v⟩ := family j (ok j hj).le
  exact ⟨⟨v.f,v.g,v.raw,v.low,v.center⟩⟩

theorem jets (pay : Applied) : Room7.Jets := by
  obtain ⟨S,rapid,bound⟩ := Jac7.effective
  exact ⟨S,fun L => fee (denom L) (S.t L),24,rapid,motion S,
    fun L hl => finite_frames pay hl (bound L hl)⟩

#print axioms finite_frames
#print axioms jets

end Jet7
end Panel5.Block7


end
end
/- End of Extract7Frames -/

/- Start of Local7More -/
section

/-! The actual augmented matrix with any prescribed finite family of release columns. All latent place sets and matrix height bounds are quantified before the request for a particular inverse input. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7 A2
variable [DecidableEq α] {A : Finset (M2.Row α)} {X : α → F × F} {Y : M2.Row α → F × F}
    {c : Jac7.Coeff α F} {d : M2.Row α → α → F} {W : Finset (α × Fin 2)}
    {u : P → α → ℕ} {v : P → M2.Row α → ℕ} {a b : P → ℕ} {R T h : ℕ}
    [Fintype β] {cols : RootColumns F A W β}

lemma pay_more (inv : LocalInverse)
    (pack : Packed A) (physical : Chassis A M2.supp (sites A) X Y B)
    (wave : Waves A X Y c d B)
    (design : Data (sites A) A M2.supp D) (big : 8*D ≤ (sites A).card)
    (positive : ∃ z : F, 0 < height z ∧ height z ≤ B)
    (pins : W ⊆ rangeSlots A)
    (r : Prices P (sites A) A M2.supp c W u v D (150*B) 1)
    (paid : ∀ p e, e ∈ A → EdgeLow X Y c d p.val e (v p e))
    (fl : ∀ p h, a p ≤ h → FloorAt (sites A) W (u p) D h)
    (bc : ∀ p h, a p ≤ h → CoreBound p.val (sites A) A M2.supp c W (u p) (v p) h 4)
    {Z : Finset (RawColumn F A W)} (covers : CoversColumns P Z) (T : ℕ) :
    Jet7.Extra (rootMap (incidence A X Y) (slot F A) W) (rowMeter A W u v)
      a T (capRate D T * B) (capRate D T) Z := by
  intro R q b above I fi cols num independent allowed low
  let U := Jet7.budget (capRate D T * B) R b
  have small := initial_expand q B D T b
  have hB : B ≤ 4*U := (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans small.2.1
  have global := column_global q pack wave design r covers allowed low
  have mat : FixedMatrix (sites A) A M2.supp c (reducedColumn d cols) W (reducedPin cols)
      D (4*U) := by
    apply fixedMatrix_from_root pack physical wave pins cols independent design big small.2.1
    · exact fun e m i => ((global i).1 e m).trans small.2.2
    intro w m i
    exact ((global i).2 w m).trans ((le_trans (Nat.le_add_right ..)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))).trans small.2.2)
  have rp := scale_prices r q small.1
  have valid (p : P) (h : ℕ) (bh : b p ≤ h) : a p ≤ h/R :=
    (Nat.le_div_iff_mul_le q).mpr ((Nat.mul_comm _ _).le.trans ((above p).trans bh))
  have localCost := column_local q (show columnLow u v R b cols from low) paid
  obtain ⟨y,py,hy⟩ := positive
  obtain ⟨a',above',sum',out⟩ := extra_threshold inv mat rp ⟨y,py,hy.trans hB⟩
    (a:=b) (T:=4) (L:=2)
    (fun p h bh => scaled_floor q (fl p _ (valid p h bh)))
    (fun p h bh => scaled_core q (bc p _ (valid p h bh)))
    (fun p h bh => (localCost p h bh).1) (fun p h bh => (localCost p h bh).2)
  refine ⟨a',above',?_,?_⟩
  · refine le_trans ?_ (ledger_limit (D:=D) num U)
    change R * (capRate D T * B) + (∑ p, a' p) ≤ _
    rw [show U = R*(capRate D T * B) + ∑ p, b p from rfl,add_assoc]
    exact Nat.add_le_add_left sum' _
  intro p h bh x z l row
  exact lift_extra q wave (paid p) (out p h bh) x z l row
#print axioms pay_more
end Panel5.Block7.Places7
end

end
/- End of Local7More -/

/- Start of Chord7RichPack -/
section

/-! Twelve real coordinates represent three arbitrary complex plane points. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}

def pack (x v w : X → Pt ℂ) (u : X) : Morse7.Room (Fin 12) :=
  ![(x u).1.re,(x u).1.im,(x u).2.re,(x u).2.im,
    (v u).1.re,(v u).1.im,(v u).2.re,(v u).2.im,
    (w u).1.re,(w u).1.im,(w u).2.re,(w u).2.im]

lemma slot {x : X → Morse7.Room (Fin 12)} {f : X → ℂ} (i j : Fin 12)
    (at_i : ∀ a, (f a).re = x a i) (at_j : ∀ a, (f a).im = x a j) :
    (realLaw x).ok 1 f :=
  ⟨MvPolynomial.X i,MvPolynomial.X j,by simp,by simp,fun a => by simp [at_i,at_j]⟩

theorem pack_plain (x v w : X → Pt ℂ) :
    Plain (realLaw (pack x v w)) x ∧ Plain (realLaw (pack x v w)) v ∧
      Plain (realLaw (pack x v w)) w := by
  exact ⟨⟨slot 0 1 (fun _ => rfl) (fun _ => rfl),slot 2 3 (fun _ => rfl) (fun _ => rfl)⟩,
    ⟨slot 4 5 (fun _ => rfl) (fun _ => rfl),slot 6 7 (fun _ => rfl) (fun _ => rfl)⟩,
    ⟨slot 8 9 (fun _ => rfl) (fun _ => rfl),slot 10 11 (fun _ => rfl) (fun _ => rfl)⟩⟩

#print axioms pack_plain
end Chord7.Rich

end
end
/- End of Chord7RichPack -/

/- Start of Chord7JetTriangle -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {H : (Fin n → X) →ₗ[K] (Fin n ×ₗ I) → Y} {D : Fold M S d}

def Triangle (S : X →ₗ[K] I → Y) (H : (Fin n → X) →ₗ[K] (Fin n ×ₗ I) → Y) :=
  ∀ x i, (∀ j < i, x j = 0) → ∀ l, H x (toLex (i,l)) = S (x i) l

theorem Triangle.left (b : Triangle S H) (D : Fold M S d) (x : Fin n → X)
    (i : Fin n) (h : ∀ j < i, ∀ l, H x (toLex (j,l)) = 0) : ∀ j < i, x j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro lt
    apply D.inj
    funext l
    rw [← b x j (fun a ha => ih a ha (ha.trans lt)),h j lt l,map_zero]
    rfl

theorem Triangle.injective (b : Triangle S H) (D : Fold M S d) :
    Function.Injective H := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  funext i
  have g := b.left D x i (fun j hj l => by rw [h];rfl)
  apply D.inj
  funext l
  rw [← b x i g,h,Pi.zero_apply,Pi.zero_apply,map_zero]
  rfl

theorem Triangle.earlier (b : Triangle S H) (D : Fold M S d) (i : Fin n) (l : I) (y : Y) :
    Earlier H (toLex (i,l)) y ↔ Earlier S l y := by
  constructor
  · rintro ⟨x,h,e⟩
    have left := b.left D x i (fun j hj l' => h (toLex (j,l'))
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj)))
    refine ⟨x i,fun l' ht => ?_,(b x i left l).symm.trans e⟩
    rw [← b x i left]
    exact h _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,ht⟩))
  rintro ⟨x,h,e⟩
  let w : Fin n → X := fun j => if j=i then x else 0
  have first (j) (u : j ≤ i) (r : I) : H w (toLex (j,r)) = S (w j) r :=
    b _ _ (fun a ha => if_neg (ha.trans_le u).ne) _
  refine ⟨w,?_,by rw [first i le_rfl];simpa [w] using e⟩
  intro a ha
  obtain ⟨⟨j,k⟩,rfl⟩ := toLex.surjective a
  rcases Prod.Lex.toLex_lt_toLex.mp ha with u|⟨u,v⟩
  · change j < i at u
    rw [first _ u.le]
    simp [w,u.ne]
  change j=i at u
  subst j
  rw [first _ le_rfl]
  simpa [w] using h k v

def chunk (f : (Fin n ×ₗ I) → Prop) (i : Fin n) (l : I) :=
  f (toLex (i,l))

theorem Down.chunked {f : (Fin n ×ₗ I) → Prop} (h : Down f) (i : Fin n) :
    Down (chunk f i) :=
  fun l hl t ht => h _ hl _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,ht⟩))

def Triangle.fold (b : Triangle S H) (D : Fold M S d) :
    Fold M H d where
  inj := b.injective D
  norm f x i := D.norm (chunk f i) (x i)
  keeps := by
    intro f down x a ha
    obtain ⟨⟨i,l⟩,rfl⟩ := toLex.surjective a
    let y := fun j => D.norm (chunk f j) (x j)
    have prev (j) (hj : j < i) : (y-x) j = 0 := by
      change D.norm _ _ - _ = 0
      rw [sub_eq_zero]
      apply D.full
      intro t
      exact down _ ha _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj))
    have e := b (y-x) i prev l
    rw [map_sub,Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply,
      show S (y i) l = S (x i) l from D.keeps _ (down.chunked i) _ _ ha,
      sub_self,sub_eq_zero] at e
    exact e
  front a := {
    n := (D.front (ofLex a).2).n
    size := (D.front (ofLex a).2).size
    col := (D.front (ofLex a).2).col
    free := (D.front (ofLex a).2).free
    exacts := fun y => (b.earlier D (ofLex a).1 (ofLex a).2 y).trans
      ((D.front (ofLex a).2).exacts y)
  }

#print axioms Triangle.fold
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetTriangle -/

/- Start of Local7Supply -/
section




/-! Assemble all priced tests on the original physical sites and centers. The family of allowed future columns is fixed before choosing the finite set of places. -/
open Finset Erdos104
open scoped Classical
noncomputable section
namespace Panel5.Block7.Places7
open A0 A1 CapScaleVal101 CapVal101 Erdos104Valuation
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
  [IsScalarTower ℂ RF F] [FiniteDimensional RF F]
set_option linter.unusedSectionVars false
variable {α ι β : Type} {P : Finset (Spot F)} {B D K C : ℕ}
open Jet7 A2
variable [DecidableEq α] {A : Finset (M2.Row α)} {X : α → F × F} {Y : M2.Row α → F × F}
    {c : Jac7.Coeff α F} {d : M2.Row α → α → F} {W : Finset (α × Fin 2)}
    {u : P → α → ℕ} {v : P → M2.Row α → ℕ} {a b : P → ℕ} {R T h : ℕ}
    [Fintype β] {cols : RootColumns F A W β}

theorem supply [CharZero F] (inv : LocalInverse)
    (pack : Packed A) (design : Data (sites A) A M2.supp D) (big : 8*D ≤ (sites A).card)
    (physical : Chassis A M2.supp (sites A) X Y B)
    (positive : ∃ z : F, 0 < height z ∧ height z ≤ B) (T : ℕ) :
    Jet7.Supply A X Y B D T := by
  intro W pins small chart L₀ Z
  obtain ⟨L,sub,cover⟩ := cover_columns L₀ Z
  obtain ⟨c,d,wave⟩ := waves pack physical
  obtain ⟨z,hz⟩ := wave.edge_price pack physical L
  obtain ⟨u,a,r,_,_,fl,ac,bc,plain,forward⟩ :=
    plain_bill_from_edge inv pack physical wave pins chart design big positive z hz
  let v := fun (p : L) e => poleAt p.val (z e)
  have h := cap_high D T
  have h' : 8 ≤ capRate D T := by omega
  refine ⟨L,sub,u,v,a,ac.trans (initial_bill_polynomial small),?_,?_,?_,?_,?_⟩
  · intro i m
    have g := dominated_sum (r.low i m)
    rw [←mul_assoc] at g
    exact g.trans (Nat.mul_le_mul_right B (by change 80*150 ≤ capRate D T; omega))
  · intro e m
    exact (sum_pole L (z e)).trans ((hz e m).1.trans
      (Nat.mul_le_mul_right B (by change 150 ≤ capRate D T; omega)))
  · intro p k kp x l hw
    exact (rowMeter A W u v p k).grow (forward p k kp x l hw)
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (show 0 < capRate D T by omega)) _)
  · intro p k kp x l hw
    exact (varMeter A u v p k).grow (plain p k kp x l hw)
      (Nat.add_le_add_left (Nat.mul_le_mul_right k h') _)
  exact pay_more inv pack physical wave design big positive pins r
    (fun p e m => (hz e m).2 p) fl bc cover T

#print axioms supply
end Panel5.Block7.Places7
end

end
/- End of Local7Supply -/

/- Start of Chord7RichGraphs -/
section


/-! The original graph predicate has an arbitrary first jet.
Its three plane points give precisely twelve real coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms UnitCircleNetwork.T4.QE.Velocity.Poly7
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}
open UnitCircleNetwork.T4.QE.Velocity
variable {L M : Laws I ℂ}

def jetGraph (L M : Laws I ℂ) (i : I × Jet ℂ) (_ : Pt ℂ) := graph L M i.1 i.2
def jetCoordinates (P : X → Jet ℂ) :=
  pack (fun a => (P a).x) (fun a => (P a).v) (fun a => (P a).w)

theorem jet_forms (form : GraphForm L M g) (i : I) (P : X → Jet ℂ) :
    ProjectGraph (jetGraph L M) (fun x => (i,P x)) (fun _ => (0,0)) (jetCoordinates P) (g 16) ∧
    ProjectGraph (reverse (jetGraph L M)) (fun x => (i,P x)) (fun _ => (0,0))
      (jetCoordinates P) (g 16) := by
  obtain ⟨a,b,c⟩ := pack_plain (fun x => (P x).x) (fun x => (P x).v) (fun x => (P x).w)
  let B := realLaw (jetCoordinates P)
  have w := (Tame.real (jetCoordinates P)).pair.pair
  have u := Plain.fresh B.more.more
  have v := (Plain.fresh B).up
  exact ⟨form i _ w _ _ _ _ _ a.up.up b.up.up c.up.up u v,
    form i _ w _ _ _ _ _ a.up.up b.up.up c.up.up v u⟩

lemma larger {a b : ℕ} (out : Nonempty (ImageOffer D n j a)) (le : a ≤ b) :
    Nonempty (ImageOffer D n j b) := by
  obtain ⟨z⟩ := out
  have t : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast le
  exact ⟨⟨z.e,z.A,z.B,z.degree.trans le,z.forward,z.backward,
    z.A_price.trans (mul_le_mul_of_nonneg_right t (by positivity)),
    z.B_price.trans (mul_le_mul_of_nonneg_right t (by positivity))⟩⟩

theorem graph_offers (b : ℕ) :
    ∃ a : ℕ, ∀ {I : Type} {L M : Laws I ℂ} {g : ℕ → ℕ} {S : RealSlice ℂ} {d e : ℕ},
      g 16 ≤ (d+2)^b → GraphForm L M g → a ≤ e → GraphOffers S L M d e := by
  obtain ⟨a,cost⟩ := both_cost b
  refine ⟨a,?_⟩
  intro I L M g S d e small form up i X Y Z J D P n tab _ hit j
  obtain ⟨fw,bw⟩ := jet_forms form i P
  obtain ⟨f,r⟩ := graph.bound L M Concrete.closed Concrete.large
  have u : Uniform (jetGraph L M) := graph.unif L M Concrete.closed Concrete.large.infinite
  have o := cost (d:=d) small (i:=fun x => (i,P x)) (u:=fun _ => (0,0))
    (v:=jetCoordinates P) tab u (fun i _ => f i.1 i.2) (fun i _ => r i.1 i.2)
    hit fw bw j
  exact larger o (Nat.pow_le_pow_right (by omega) up)

#print axioms graph_offers
end Chord7.Rich

end
end
/- End of Chord7RichGraphs -/

/- Start of Chord7JetCascade -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {H : (Fin n → X) →ₗ[K] (Fin n ×ₗ I) → Y} {D : Fold M S d}

variable {p : Spot K} {mx : Meter p X} {my : Meter p Y} {h a : ℕ}

def Off (S : X →ₗ[K] I → Y) (H : (Fin n → X) →ₗ[K] (Fin n ×ₗ I) → Y)
    (mx : Meter p X) (my : Meter p Y) (a : ℕ) :=
  ∀ x i Z, (∀ j < i, mx.low (x j) Z) →
    ∀ l, my.low (H x (toLex (i,l)) - S (x i) l) (Z+a)

theorem Good.cascade (q : Good D mx my h) (tri : Triangle S H) (off : Off S H mx my a)
    {m : ℕ} (cap : (n+1)*(a+h) ≤ m) : Good (tri.fold D) (mx.array (Fin n)) my m := by
  have big : a+h ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < n+1)).trans cap
  constructor
  · intro x Z y u
    obtain ⟨⟨i,l⟩,rfl⟩ := toLex.surjective u
    have t := off x i Z (fun j _ => y j) l
    have b := my.plus (my.grow t (show Z+a ≤ Z+m by omega))
        (my.grow (q.load _ _ (y i) l) (by omega))
    rwa [sub_add_cancel] at b
  · intro f down x Z out i
    have r (j : Fin n) : mx.low (D.norm (chunk f j) (x j)) (Z+(j.val+1)*(a+h)) := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rw [Nat.add_mul,one_mul,← add_assoc,← add_assoc]
        apply q.solve _ (down.chunked j)
        intro l hl
        have prev (s : Fin n) (hs : s < j) : mx.low (x s) (Z+j.val*(a+h)) := by
          have full : ∀ t, chunk f s t := fun t =>
            down _ hl _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hs))
          have z := ih s hs
          rw [D.full full] at z
          exact mx.grow z (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (show s.val+1 ≤ j.val from hs)) _)
        have g := my.minus (my.grow (out _ hl) (show Z ≤ Z+j.val*(a+h)+a by omega))
          (off x j _ prev l)
        rwa [sub_sub_cancel] at g
    exact mx.grow (r i) (Nat.add_le_add_left
      ((Nat.mul_le_mul_right _ (show i.val+1 ≤ n+1 by omega)).trans cap) _)
  exact fun i j => my.grow (q.light (ofLex i).2 j) (by omega)

#print axioms Good.cascade
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetCascade -/

/- Start of Chord7RichAux -/
section


/-! The coded relation has an extra direction of propagation.
Fixing the second role leaves a polynomial image of the curve on auxiliary sites. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms UnitCircleNetwork.T4.QE.Velocity.Poly7
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}

theorem coded_forms (form : TameLink V g) (i : I) (a : X → Pt ℂ) :
    ProjectGraph V (fun _ => i) a (pack a a a) (g 16) ∧
    ProjectGraph (reverse V) (fun _ => i) a (pack a a a) (g 16) := by
  have p := (pack_plain a a a).1
  let B := realLaw (pack a a a)
  have w := (Tame.real (pack a a a)).pair.pair
  have u := Plain.fresh B.more.more
  have v := (Plain.fresh B).up
  exact ⟨form i _ w _ _ _ p.up.up u v,form i _ w _ _ _ p.up.up v u⟩

def transitPrice (e : ℕ) := movingCost e e * movingCost e e

theorem aux_propagates (form : TameLink V g) (uniform : Uniform V)
    (finite : ∀ i p q, Small (V i p q)) (i : I)
    (u : j ≤ e) (price : g 4 ≤ e) :
    Propagates (fun q p r => V i p q r) j (transitPrice e) := by
  intro q f hf nz
  have sp : Sparse (fun r => ∃ p, f p = 0 ∧ V i p q r) :=
    notBroad (uniform.exchange.imageSmall Concrete.closed Concrete.large
      (fun i q p => finite i p q) i q hf nz)
  have pf := Plain.fresh planeLaw
  have eq := planeLaw.more.more.eq_zero (pf.eval (upPlane hf u))
  have rel := form i _ tame_plane.pair _ _ _ pf (Plain.fix _ q) Plain.input.up
  have image : Form planeLaw (movingCost e e) (fun r => ∃ p, f p = 0 ∧ V i p q r) :=
    point_ex (fun r p => f p = 0 ∧ V i p q r) (eq.inter (rel.raise price))
  exact image.cover sp

theorem start_cost (b : ℕ) :
    ∃ a₀ : ℕ, ∀ d, (d+2)^b + transitPrice ((d+2)^b) ≤ (d+2)^a₀ := by
  have t := pow_growth (Growth.self.add (Growth.const 2)) b
  have z := move_growth t t
  exact t.add (z.mul z)

#print axioms aux_propagates
#print axioms start_cost
end Chord7.Rich

end
end
/- End of Chord7RichAux -/

/- Start of Chord7JetPresent -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}

/-- A representation of a pinned Jacobian with the discarded coordinates carried
as extra scalar unknowns, and the same basic row space in every coefficient. -/
structure Present (Q : Quad K V W) (pr : V →ₗ[K] U → K) (D : Finset U)
    (S : X →ₗ[K] I → Y) where
  view : X →ₗ[K] V
  rows : W →ₗ[K] I → Y
  pin : (U → K) →ₗ[K] I → Y
  ok : Submodule K W
  bilin : ∀ y z, Q.B y z ∈ ok
  exists_rep : ∀ (v : V) (w : W) (b : U → K), w ∈ ok → Q.J v+w=0 →
    (∀ i ∈ D, pr v i=b i) → ∃ t, view t=v ∧ S t + rows w = pin b
  test : ∀ (t : X) (w : W) (b : U → K), w ∈ ok → S t + rows w = pin b →
    Q.J (view t)+w=0 ∧ ∀ i ∈ D, pr (view t) i = b i
  rigid : ∀ t, S t=0 → view t=0 → t=0

variable {G : Present Q pr D S}
theorem Present.inj (G : Present Q pr D S) (sep : Separates Q pr D) :
    Function.Injective S := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t h
  have r := G.test t 0 0 G.ok.zero_mem (by simp [h])
  exact G.rigid t h (sep _ (by simpa using r.1) r.2)

theorem Present.conv_ok (G : Present Q pr D S) (x y : ℕ → V) (n : ℕ) :
    convolution Q x y n ∈ G.ok := G.ok.sum_mem fun _ _ => G.bilin _ _

def unitColumn (K : Type) [Field K] (u : U) : U → K :=
  fun i => if i=u then 1 else 0

def Present.release (G : Present Q pr D S) (hu : u∈D) (iS : Function.Injective S) :
    Present Q pr (D.erase u) (more S (G.pin (unitColumn K u))) where
  view := G.view.comp (LinearMap.fst K X K)
  rows := G.rows
  pin := G.pin
  ok := G.ok
  bilin := G.bilin
  exists_rep := by
    intro v w b hw e h
    let z := b u-pr v u
    let c := unitColumn K u
    have eq : ∀ i ∈ D, pr v i=(b-z • c) i := by
      intro i hi
      by_cases m : i=u
      · subst i
        simp [c,z,unitColumn]
      simp [c,unitColumn,m,h i (mem_erase.mpr ⟨m,hi⟩)]
    obtain ⟨t,vw,im⟩ := G.exists_rep _ _ _ hw e eq
    refine ⟨(t,z),vw,?_⟩
    change S t + z • G.pin c + G.rows w = G.pin b
    rw [add_right_comm,im,map_sub,map_smul,sub_add_cancel]
  test := by
    rintro ⟨t,z⟩ w b hw eq
    change S t + z • G.pin _ + G.rows w = G.pin b at eq
    rw [add_right_comm,← eq_sub_iff_add_eq,← map_smul,← map_sub] at eq
    obtain ⟨h,g⟩ := G.test _ _ _ hw eq
    refine ⟨h,fun i hi => ?_⟩
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    change pr (G.view t) i = b i
    simpa [unitColumn,ne] using g i m
  rigid := by
    rintro ⟨t,z⟩ eq view
    change S t + z • G.pin _ = 0 at eq
    have q := G.test t 0 (-(z • unitColumn K u)) G.ok.zero_mem (by
      rw [map_zero,add_zero,map_neg,map_smul]
      exact eq_neg_of_add_eq_zero_left eq)
    have g := q.2 u hu
    change G.view t = 0 at view
    simp [view,unitColumn] at g
    subst z
    rw [zero_smul,add_zero] at eq
    exact Prod.ext (iS (eq.trans (map_zero _).symm)) rfl

#print axioms Present.release
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetPresent -/

/- Start of Chord7RichCoded -/
section


/-! Coded prices for both physical directions, with the one-step
auxiliary image allowed its own larger initial degree. -/
open Finset
open scoped Classical
noncomputable section
namespace Chord7.Rich
open Morse7
set_option maxHeartbeats 360000
variable {A B K : Type} {k R T L n H : ℕ} {P Q : A → B → Prop} {c : A → K}
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE UnitCircleNetwork.Chords.T3Fiber
open UnitCircleNetwork.Occ QE7
variable {X Y Z : Type} {e d u : ℕ} {z : Z → Pt ℂ}
open UnitCircleNetwork.Occ.Velocity7
variable {h j fee : ℕ} {J : X → Y → Z → Prop} {S : RealSlice ℂ}
  {D : Realization ℂ J}
open UnitCircleNetwork.Chords.Jets.Marked UnitCircleNetwork.T4.QE.Packets
open UnitCircleNetwork.T4.Atoms UnitCircleNetwork.T4.QE.Velocity.Poly7
variable {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ}

theorem coded_offers (b : ℕ) :
    ∃ a₀ a : ℕ, ∀ {I : Type} {V : I → Link ℂ} {g : ℕ → ℕ} {S : RealSlice ℂ}
      {d board start e : ℕ},
      board ≤ (d+2)^b → g 16 ≤ (d+2)^b → g 4 ≤ (d+2)^b →
      TameLink V g → Uniform V →
      (∀ i p q, Small (V i p q)) → (∀ i p r, Small (fun q => V i p q r)) →
      a₀ ≤ start → a ≤ e → CodedOffers S V d start e board := by
  obtain ⟨a₀,fee⟩ := start_cost b
  obtain ⟨a,cost⟩ := both_cost b
  refine ⟨a₀,a,?_⟩
  intro I V g S d board start e sz price auxprice form uniform left right u v
    i X Y Z J D aux n tab _ inc
  let m := (d+2)^b
  refine ⟨m+transitPrice m,transitPrice m,(fee d).trans (Nat.pow_le_pow_right (by omega) u),
    sz.trans (Nat.le_add_right ..),Nat.le_add_left ..,?_,?_⟩
  · exact (aux_propagates form uniform left i sz auxprice).sends
      (p:=D.q) (le:=le_rfl) (fun y x z h => inc x y z h)
  intro j
  obtain ⟨fw,bw⟩ := coded_forms form i aux
  have r := cost (d:=d) price (i:=fun _ => i) (u:=aux) (v:=pack aux aux aux)
    tab uniform left right inc fw bw j
  exact larger r (Nat.pow_le_pow_right (by omega) v)

#print axioms coded_offers
end Chord7.Rich

end
end
/- End of Chord7RichCoded -/

/- Start of Chord7JetTower -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}

def across (Q : Quad K V W) (x : ℕ → V) (n : ℕ) : (Fin n → V) →ₗ[K] Fin n → W where
  toFun b i := convolution Q (pad b) x i + convolution Q x (pad b) i
  map_add' := by
    intro u v
    funext i
    simp only [Pi.add_apply,pad_add,(conv_add Q _ _ _ _).1,(conv_add Q _ _ _ _).2]
    abel
  map_smul' := by
    intro r u
    funext i
    simp only [Pi.smul_apply,pad_mul,(conv_mul Q _ _ _ _).1,(conv_mul Q _ _ _ _).2,
      RingHom.id_apply,smul_add]

theorem across_zero (Q : Quad K V W) {t : Fin n → V} (hx : x 0 = 0) (i : Fin n)
    (h : ∀ j < i, t j = 0) : across Q x n t i = 0 := by
  have v : ∀ j < i.val, pad t j = (0 : ℕ → V) j := by
    intro j hj
    have l := hj.trans i.isLt
    rw [pad, dif_pos l]
    exact h ⟨j,l⟩ hj
  obtain ⟨a,b⟩ := ShiftEq (Q:=Q) hx v
  simp only [across,LinearMap.coe_mk,AddHom.coe_mk,a,b]
  simp [convolution]

def expand (G : Present Q pr D S) (x : ℕ → V) (n : ℕ) :
    (Fin n → X) →ₗ[K] (Fin n ×ₗ I) → Y where
  toFun y j := S (y (ofLex j).1) (ofLex j).2 +
    G.rows (across Q x n (fun i => G.view (y i)) (ofLex j).1) (ofLex j).2
  map_add' := by
    intro y z
    funext j
    have r : (fun i => G.view ((y+z) i)) = (fun i => G.view (y i)) + (fun i => G.view (z i)) :=
      by ext; simp
    rw [r]
    simp only [map_add,Pi.add_apply]
    abel
  map_smul' := by
    intro a y
    funext j
    have r : (fun i => G.view ((a • y) i)) = a • (fun i => G.view (y i)) := by ext; simp
    rw [r]
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_add]

theorem expand_eq (G : Present Q pr D S) (x : ℕ → V) (y : Fin n → X) (j : Fin n) (l : I) :
    expand G x n y (toLex (j,l)) = S (y j) l +
      G.rows (across Q x n (fun i => G.view (y i)) j) l := rfl

theorem Present.triangle (G : Present Q pr D S) (hx : x 0 = 0) (n : ℕ) :
    Triangle S (expand G x n) := by
  intro y i h l
  have v : ∀ j < i, G.view (y j) = 0 := fun j hj => by rw [h j hj,map_zero]
  rw [expand_eq,across_zero Q hx i v,map_zero,Pi.zero_apply,add_zero]

def repeatedRows (G : Present Q pr D S) (n : ℕ) :
    (Fin n → W × (U → K)) →ₗ[K] (Fin n ×ₗ I) → Y where
  toFun w j := G.rows (w (ofLex j).1).1 (ofLex j).2
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def constantPin (G : Present Q pr D S) (n : ℕ) :
    (U → K) →ₗ[K] (Fin n ×ₗ I) → Y where
  toFun b j := G.pin (if (ofLex j).1.val = 0 then b else 0) (ofLex j).2
  map_add' := by
    intro b c
    funext j
    by_cases e : (ofLex j).1.val = 0 <;> simp [e]
  map_smul' := by
    intro r b
    funext j
    by_cases e : (ofLex j).1.val = 0 <;> simp [e]

def viewAll (G : Present Q pr D S) (n : ℕ) :
    (Fin n → X) →ₗ[K] (Fin n → V) where
  toFun y i := G.view (y i)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

def allowed (G : Present Q pr D S) (n : ℕ) : Submodule K (Fin n → W × (U → K)) where
  carrier := {w | ∀ i, (w i).1 ∈ G.ok ∧ (w i).2 = 0}
  zero_mem' _ := ⟨G.ok.zero_mem,rfl⟩
  add_mem' h g i := ⟨G.ok.add_mem (h i).1 (g i).1,by simp [ (h i).2,(g i).2]⟩
  smul_mem' r w h i := ⟨G.ok.smul_mem r (h i).1, by simp [(h i).2]⟩

#print axioms Present.triangle
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetTower -/

/- Start of Vel7Concrete -/
section





/-! Specialize all finite geometry to the actual scalar-control link.
Only the uniform input formulas and the coded track display are exposed. -/
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open Chords Chords.Jets.Marked Chords.T3Fiber Cutting Packets T4.Atoms
open Occ.Velocity7 QE7

variable {I : Type} {sl : RealSlice ℂ}

structure LinkGeometry (V : I → Link ℂ) : Prop where
  uniform : Uniform V
  marker : Bind (fun i B => Marker B (V i))
  right : ∀ i p q, Small (V i p q)
  middle : ∀ i p z, Small (fun q => V i p q z)

theorem velocity_link_geometry (cl : Closed ℂ) (big : Large ℂ) (d : Nat) (m : Mode) :
    LinkGeometry (velocityLink cl big.infinite d m) := by
  let L := frontLaw cl big.infinite d
  let R := backLaw cl big.infinite d
  let W := graph L R
  let J := useful.form L R cl big.infinite
  have geo := useful.limited L R cl big.infinite
  obtain ⟨f,r⟩ := graph.bound L R cl big
  refine ⟨J.define cl big.infinite (graph.legal L R cl big.infinite) m,
    J.marked cl big.infinite (graph.triple L R) m,?_,?_⟩
  · intro i a q
    apply (joinSmall (J.finiteCodes cl big geo i m a) (B:=fun P => W i P q)
      (fun P _ => f i P q)).sub
    rintro z ⟨P,j,h,v⟩
    exact ⟨P,⟨j,h⟩,v⟩
  · intro i a z
    apply (joinSmall (J.finiteCodes cl big geo i m a) (B:=fun P q => W i P q z)
      (fun P _ => r i P z)).sub
    rintro q ⟨P,j,h,v⟩
    exact ⟨P,⟨j,h⟩,v⟩

theorem support_price_increase {k C D e : Nat} (price : SupportPrice sl k C e) (le : C ≤ D) :
    SupportPrice sl k D e := by
  intro X Y Z H R n table
  obtain ⟨v,b,h,p⟩ := price table
  exact ⟨v,b,h,p.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _))⟩

theorem velocity_from_coded (cl : Closed ℂ) (big : Large ℂ)
    (g f b code : Nat → Nat → Nat)
    (graph_growth : ∀ r, Growth (fun d => g d r))
    (front_growth : ∀ r, Growth (fun d => f d r))
    (back_growth : ∀ r, Growth (fun d => b d r))
    (code_growth : ∀ r, Growth (fun d => code d r))
    (graph_form : ∀ d, GraphForm (frontLaw cl big.infinite d) (backLaw cl big.infinite d) (g d))
    (front_prime : ∀ d, PrimeForm (frontLaw cl big.infinite d).one (f d))
    (back_prime : ∀ d, PrimeForm (backLaw cl big.infinite d).one (b d))
    (coded_form : ∀ d m, TameLink (velocityLink cl big.infinite d m) (code d))
    (trackSize : Nat → Nat) (track_growth : Growth trackSize)
    (track_display : ∀ d m, TrackDisplayAt (velocityLink cl big.infinite d m) (trackSize d))
    (support : ∃ a : Nat, ∀ d, SupportPrice sl d ((d+2)^a) 342) :
    ∃ c : Nat, ∀ d, AtVelocity7 sl d (100*velocityExponent) ((d+2)^c) := by
  let board (d : Nat) := boardDegree (code d) (prunedCost (code d))
  let fee (d : Nat) := boardFee (prunedCost (code d))
  obtain ⟨sa,outputs⟩ := support
  obtain ⟨dg,graph_bound⟩ := graph_growth 16
  obtain ⟨cg,code_bound⟩ := code_growth 16
  obtain ⟨ac,aux_bound⟩ := code_growth 4
  obtain ⟨db,board_bound⟩ := board_degree_growth code_growth (prunedGrowth code_growth)
  let e := max dg (max cg (max ac db))
  have ge : dg ≤ e := le_max_left ..
  have ce : cg ≤ e := (le_max_left ..).trans (le_max_right ..)
  have ae : ac ≤ e := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have be : db ≤ e := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨ga,graph_offers⟩ := Chord7.Rich.graph_offers e
  obtain ⟨a₀,ca,coded_offers⟩ := Chord7.Rich.coded_offers e
  let a := max sa (max ga ca)
  have ga_le : ga ≤ a := (le_max_left ..).trans (le_max_right ..)
  have ca_le : ca ≤ a := (le_max_right ..).trans (le_max_right ..)
  have cover (j : Nat) : SupportPrice sl j ((j+2)^a) 342 :=
    support_price_increase (outputs j) (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have lift {i : Nat} (d : Nat) (le : i ≤ e) : (d+2)^i ≤ (d+2)^e :=
    Nat.pow_le_pow_right (by omega) le
  refine velocity_from_forms cl big a₀ a g f b graph_growth front_growth back_growth
    graph_form front_prime back_prime cover ?_ board fee trackSize
    (board_fee_growth (prunedGrowth code_growth)) track_growth ?_ ?_ track_display
  · exact fun d => graph_offers ((graph_bound d).trans (lift d ge)) (graph_form d) ga_le
  · intro d m
    have geo := velocity_link_geometry cl big d m
    exact coded_offers ((board_bound d).trans (lift d be)) ((code_bound d).trans (lift d ce))
      ((aux_bound d).trans (lift d ae)) (coded_form d m) geo.uniform geo.right geo.middle le_rfl ca_le
  · intro d m
    have geo := velocity_link_geometry cl big d m
    exact sparse_board cl big geo.uniform geo.marker geo.right geo.middle (coded_form d m)
      (coded_form d m).prune

#print axioms velocity_link_geometry
#print axioms velocity_from_coded
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
end
/- End of Vel7Concrete -/

/- Start of Chord7JetUp -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}

theorem expanded_relation (G : Present Q pr D S) (v : Fin n → V) (w : Fin n → W × (U→K))
    (b : U → K) (hn : 0 < n) (hw : w ∈ allowed G n) :
    ((repeated Q pr D x n).J v + w = 0 ∧ ∀ i ∈ D, repeatProjection pr n v i = b i) ↔
      ∀ j : Fin n, Q.J (v j) + (across Q x n v j + (w j).1) = 0 ∧
        ∀ i ∈ D, pr (v j) i = (if j.val=0 then b else 0) i := by
  constructor
  · rintro ⟨eq,u⟩ j
    have a := congrArg Prod.fst (congrFun eq j)
    have c := congrArg Prod.snd (congrFun eq j)
    change (Q.J (pad v j) + across Q x n v j) + (w j).1 = 0 at a
    rw [pad_on,add_assoc] at a
    refine ⟨a,fun i hi => ?_⟩
    by_cases e : j.val = 0
    · rw [if_pos e]
      change ∀ i ∈ D, pr (pad v 0) i = b i at u
      rw [← e,pad_on] at u
      exact u i hi
    have t := congrFun c i
    change (if j.val ≠ 0 ∧ i∈D then pr (v j) i else 0) + (w j).2 i = 0 at t
    simpa [e,hi,(hw j).2] using t
  intro r
  constructor
  · funext j
    apply Prod.ext
    · change (Q.J (pad v j) + across Q x n v j) + (w j).1 = 0
      rw [pad_on,add_assoc]
      exact (r j).1
    funext i
    change (if j.val ≠ 0 ∧ i∈D then pr (v j) i else 0) + (w j).2 i = 0
    rw [(hw j).2,Pi.zero_apply,add_zero]
    split
    · rename_i t
      simpa [t.1] using (r j).2 i t.2
    rfl
  intro i hi
  change pr (pad v 0) i = b i
  rw [pad,dif_pos hn]
  simpa using (r ⟨0,hn⟩).2 i hi

theorem reader_relation (G : Present Q pr D S) (y : Fin n → X)
    (w : Fin n → W × (U→K)) (b : U → K) :
    (expand G x n y + repeatedRows G n w = constantPin G n b) ↔
      ∀ j : Fin n, S (y j) + G.rows (across Q x n (viewAll G n y) j + (w j).1) =
        G.pin (if j.val=0 then b else 0) := by
  constructor
  · intro h j
    funext i
    rw [map_add,Pi.add_apply,Pi.add_apply,← add_assoc]
    exact congrFun h (toLex (j,i))
  intro g
  funext a
  obtain ⟨⟨j,i⟩,rfl⟩ := toLex.surjective a
  have h := congrFun (g j) i
  rw [map_add,Pi.add_apply,Pi.add_apply,← add_assoc] at h
  exact h

theorem Present.ok_at (G : Present Q pr D S) {w : Fin n → W × (U→K)} (hw : w ∈ allowed G n)
    (v : Fin n → V) (x : ℕ → V) (j : Fin n) :
    across Q x n v j + (w j).1 ∈ G.ok :=
  G.ok.add_mem (G.ok.add_mem (G.conv_ok _ _ _) (G.conv_ok _ _ _)) (hw j).1

def Present.rise (G : Present Q pr D S) (x : ℕ → V) (hn : 0 < n)
    (inj : Function.Injective (expand G x n)) :
    Present (repeated Q pr D x n) (repeatProjection pr n) D (expand G x n) where
  view := viewAll G n
  rows := repeatedRows G n
  pin := constantPin G n
  ok := allowed G n
  bilin y z j := ⟨G.conv_ok _ _ _,rfl⟩
  exists_rep := by
    intro v w b hw eq g
    have r := (expanded_relation G v w b hn hw).mp ⟨eq,g⟩
    choose y view seen using fun j => G.exists_rep _ _ _ (G.ok_at hw v x j) (r j).1 (r j).2
    have e : viewAll G n y = v := funext view
    refine ⟨y,e,(reader_relation G y w b).mpr ?_⟩
    rw [e]
    exact seen
  test := by
    intro y w b hw eq
    have r := (reader_relation G y w b).mp eq
    apply (expanded_relation G (viewAll G n y) w b hn hw).mpr
    exact fun j => G.test _ _ _ (G.ok_at hw _ x j) (r j)
  rigid z h _ := inj (h.trans (map_zero _).symm)

#print axioms Present.rise
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetUp -/

/- Start of Vel7Effective -/
section




/-! Uniform polynomial velocity for the concrete complex realization. -/
namespace UnitCircleNetwork.T4.QE.Velocity.Poly7
open QE7 QE7.Charges Occ.Velocity7

theorem effective_velocity7 :
    ∃ c : Nat, ∀ d, AtVelocity7 Concrete.slice d (100*velocityExponent) ((d+2)^c) :=
  velocity_from_coded Concrete.closed Concrete.large graphCost primeBill primeBill codeCost
    graphGrowth primeBillGrowth primeBillGrowth codeGrowth
    (sheet_graph Concrete.closed Concrete.large.infinite) (sheet_front Concrete.closed Concrete.large.infinite)
    (sheet_back Concrete.closed Concrete.large.infinite) (code_form Concrete.closed Concrete.large.infinite)
    trackSize displayGrowth (display_supply Concrete.closed Concrete.large.infinite) QE7.two_supports

#print axioms effective_velocity7
end UnitCircleNetwork.T4.QE.Velocity.Poly7

end
/- End of Vel7Effective -/

/- Start of Chord7JetFit -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}

structure Fits (G : Present Q pr D S) (ρ : V →ₗ[K] A) (mx : Meter p X)
    (my : Meter p Y) (ma : Meter p A) : Prop where
  trace : ∀ x r, mx.low x r → ma.low (ρ (G.view x)) r
  pin : ∀ a i, my.low (G.pin (rational K a) i) 0
  cost : ∀ y z r t, mx.low y r → mx.low z t →
    ∀ i, my.low (G.rows (Q.B (G.view y) (G.view z)) i) (r+t)

theorem Fits.one (q : Fits G ρ mx my ma) (u : U) :
    ∀ i, my.low (G.pin (unitColumn K u) i) 0 := by
  have e : unitColumn K u = rational K (unitColumn ℚ u) := by
    funext i
    by_cases e : i=u <;> simp [rational,unitColumn,e]
  rw [e]
  exact q.pin _

theorem Fits.release (q : Fits G ρ mx my ma) (hu : u ∈ D) (iS : Function.Injective S) :
    Fits (G.release hu iS) ρ mx.extra my ma :=
  ⟨fun y r t => q.trace y.1 r t.1,q.pin,fun y z r t a b => q.cost y.1 z.1 r t a.1 b.1⟩

theorem Fits.rise (q : Fits G ρ mx my ma) (hn : 0 < n) (inj : Function.Injective (expand G x n)) :
    Fits (G.rise x hn inj) (ρ.comp (first n)) (mx.array (Fin n)) my ma := by
  constructor
  · intro y r t
    change ma.low (ρ (pad (viewAll G n y) 0)) r
    rw [pad,dif_pos hn]
    exact q.trace (y ⟨0,hn⟩) r (t _)
  · intro a i
    change my.low (G.pin (if (ofLex i).1.val = 0 then rational K a else 0) (ofLex i).2) 0
    split
    · exact q.pin _ _
    rw [map_zero,Pi.zero_apply]
    exact my.zero _
  intro y z r t a b i
  let j := (ofLex i).1
  let l := (ofLex i).2
  change my.low (G.rows (convolution Q (pad (viewAll G n y)) (pad (viewAll G n z)) j) l) (r+t)
  rw [convolution,map_sum,Finset.sum_apply]
  apply my.total
  intro u hu
  have hn' := (Nat.le_of_lt_succ (mem_range.mp hu)).trans_lt j.isLt
  have lt := (Nat.sub_le j.val u).trans_lt j.isLt
  rw [pad,dif_pos hn',pad,dif_pos lt]
  exact q.cost _ _ _ _ (a ⟨u,hn'⟩) (b ⟨_,lt⟩) l

def Cheap (G : Present Q pr D S) (mx : Meter p X) (v : V) (a : ℕ) : Prop :=
  ∃ x, G.view x=v ∧ mx.low x a

theorem Cheap.grow {v : V} {r t : ℕ} (z : Cheap G mx v r) (rt : r ≤ t) :
    Cheap G mx v t := by
  obtain ⟨x,e,m⟩ := z
  exact ⟨x,e,mx.grow m rt⟩

theorem Fits.pair (f : Fits G ρ mx my ma) {u v : V} {r t : ℕ}
    (a : Cheap G mx u r) (b : Cheap G mx v t) :
    ∀ i, my.low (G.rows (Q.B u v) i) (r+t) := by
  obtain ⟨w,rfl,g⟩ := a
  obtain ⟨z,rfl,h⟩ := b
  exact f.cost _ _ _ _ g h

#print axioms Fits.rise
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetFit -/

/- Start of OneInput7 -/
section


/-! Close the uniform velocity estimate on the physical complex slice.
The finite frame in the second theorem remains an explicit input. -/
namespace Panel5
open EuclideanGeometry Erdos104 UnitCircleNetwork
open scoped Classical

theorem speeds_closed : Block7.Cost7.Speeds := by
  obtain ⟨c,h⟩ := T4.QE.Velocity.Poly7.effective_velocity7
  exact ⟨_,fun d => (d+2)^c,⟨c,fun _ => le_rfl⟩,h⟩

theorem from_jets (frames : Block7.Room7.Jets) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  from_motion speeds_closed frames

#print Block7.Cost7.Speeds
#print Block7.Room7.FiniteFrames
#print Block7.Room7.Jets
#print speeds_closed
#print axioms speeds_closed
#print from_jets
#print axioms from_jets
end Panel5

end
/- End of OneInput7 -/

/- Start of Chord7JetOrder -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}

theorem Fits.solve (f : Fits G ρ mx my ma) (q : Good J mx my h)
    (l : Lift Q pr D a x k) (hn : n < k) {r : ℕ}
    (b : ∀ i, my.low (G.rows (convolution Q x x n) i) r) :
    Cheap G mx (x n) (r+h) := by
  let t : U → ℚ := if n=1 then a else 0
  have pin (j) (hj : j ∈ D) : pr (x n) j = rational K t j := by
    rw [l.pin n hn _ hj]
    by_cases e : n=1 <;> simp [t,e,rational]
  obtain ⟨z,u,m⟩ := G.exists_rep _ _ _ (G.conv_ok x x n) (l.valid n hn) pin
  refine ⟨z,u,q.inverse ?_⟩
  intro i
  rw [eq_sub_iff_add_eq.mpr m,Pi.sub_apply]
  exact my.minus (my.grow (f.pin t i) (Nat.zero_le _)) (b _)

theorem Fits.order (f : Fits G ρ mx my ma) (q : Good J mx my h)
    (l : Lift Q pr D a x k) : ∀ n < k, Cheap G mx (x n) ((2*n-1)*h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases nz : n=0
    · subst n
      exact ⟨0,by rw [map_zero,l.zero],mx.zero _⟩
    have eq : (2*n-1)*h = (2*n-2)*h+h := by
      conv => lhs; rw [show 2*n-1 = (2*n-2)+1 by omega,add_mul,one_mul]
    rw [eq]
    apply f.solve q l hn
    intro i
    rw [convolution,map_sum,Finset.sum_apply]
    apply my.total
    intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases a : j=0
    · rw [a,l.zero,map_zero,LinearMap.zero_apply,map_zero,Pi.zero_apply]
      exact my.zero _
    by_cases b : j=n
    · rw [b,Nat.sub_self,l.zero,map_zero,map_zero,Pi.zero_apply]
      exact my.zero _
    have lt : j<n := by omega
    have lt' : n-j<n := by omega
    refine my.grow (f.pair (ih j lt (lt.trans hn)) (ih _ lt' (lt'.trans hn)) i) ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem Fits.last (f : Fits G ρ mx my ma) (q : Good J mx my h)
    (l : Lift Q pr D a x k) (n : ℕ) (hn : n < k) :
    ma.low (ρ (x n)) (2*k*h) := by
  obtain ⟨z,e,m⟩ := f.order q l n hn
  rw [← e]
  exact ma.grow (f.trace _ _ m) (Nat.mul_le_mul_right _ (by omega))

#print axioms Fits.last
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetOrder -/

/- Start of Chord7JetRepeatCost -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}

theorem Fits.off (f : Fits G ρ mx my ma) (q : Good J mx my h)
    (l : Lift Q pr D a x n) : Off S (expand G x n) mx my (2*n*h) := by
  intro y i Z prev r
  rw [expand_eq,add_sub_cancel_left]
  let v := fun j => G.view (y j)
  have by' (j) (hj : j < i.val) : Cheap G mx (pad v j) Z := by
    let m : Fin n := ⟨j,hj.trans i.isLt⟩
    exact ⟨y m,by rw [pad,dif_pos (hj.trans i.isLt)],prev m hj⟩
  have bx (j) (hj : j ≤ i.val) : Cheap G mx (x j) (2*n*h) :=
    (f.order q l j (hj.trans_lt i.isLt)).grow (Nat.mul_le_mul_right _ (by omega))
  change my.low (G.rows (convolution Q (pad v) x i + convolution Q x (pad v) i) r) _
  rw [map_add,Pi.add_apply,convolution,convolution,map_sum,map_sum,
    Finset.sum_apply, Finset.sum_apply]
  apply my.plus
  · apply my.total
    intro j hj
    have e := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases e.eq_or_lt with u|u
    · rw [u,Nat.sub_self,l.zero,map_zero,map_zero,Pi.zero_apply]
      exact my.zero _
    exact f.pair (by' _ u) (bx _ (Nat.sub_le _ _)) r
  apply my.total
  intro j hj
  have e := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases b : j=0
  · rw [b,l.zero,map_zero,LinearMap.zero_apply,map_zero,Pi.zero_apply]
    exact my.zero _
  rw [add_comm Z]
  exact f.pair (bx _ e) (by' _ (by omega)) r

def widthBill (n : ℕ) := (n+1)*(2*n+1)

theorem Fits.cascade (f : Fits G ρ mx my ma) (q : Good J mx my h)
    (l : Lift Q pr D a x n) :
    Good ((G.triangle l.zero n).fold J) (mx.array (Fin n)) my (widthBill n*h) := by
  exact q.cascade _ (f.off q l) (le_of_eq (by unfold widthBill; ring))

#print axioms Fits.cascade
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRepeatCost -/

/- Start of Chord7JetScale -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}

def bill (R : ℕ) (b : L → ℕ) := fun p => R*b p

theorem bill_budget {t : ℕ} :
    budget B (R*t) (bill t b) = t * budget B R b := by
  unfold budget bill
  rw [mul_add, mul_sum]
  ring

theorem bill_le {t : ℕ} {b₀ : L → ℕ} (h : ∀ p, R*b₀ p ≤ b p) :
    ∀ p, (R*t)*b₀ p ≤ bill t b p := by
  intro p
  unfold bill
  rw [mul_comm R t,mul_assoc]
  exact Nat.mul_le_mul_left _ (h p)

theorem divide_bill {t : ℕ} {p : L} (pos : 0 < t) (hh : bill t b p ≤ h) :
    b p ≤ h/t := (Nat.le_div_iff_mul_le pos).mpr ((mul_comm _ _).le.trans hh)

theorem core_bill (m : Meters L X) (p : L) (R t h : ℕ) :
    core m p (R*t) h = core m p R (h/t) := by
  unfold core
  rw [Nat.div_div_eq_div_mul,mul_comm t R]

theorem Extra.shrink {my : Meters L Y} {Z Z' : Finset Y}
    (e : Extra M my b T B F Z') (sub : Z ⊆ Z') : Extra M my b T B F Z := by
  intro r g a h J inst C card u t
  exact e r g a h C card u (fun i => sub (t i))

abbrev Seed (K A Y : Type) [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup A] [Module K A] [AddCommGroup Y] [Module K Y] :=
  (p : Spot K) → Meter p A → Meter p Y → ℕ → Prop

def Ready (s : Seed K A Y) (ma : Meters L A) (my : Meters L Y) (b : L → ℕ) (F : ℕ) :=
  ∀ p h, b p ≤ h → s p.val (ma p h) (my p h) (F*h)

def RatedAt (G : Present Q pr D S) (J : Fold M S d) (ρ : V →ₗ[K] A)
    (ma : Meters L A) (my : Meters L Y) (R : ℕ) (b : L → ℕ) :=
  ∀ p h, b p ≤ h → ∃ mx : Meter p.val X,
    Fits G ρ mx (core my p R h) (core ma p R h) ∧ Good J mx (core my p R h) h

def Ledger (G : Present Q pr D S) (J : Fold M S d) (ρ : V →ₗ[K] A)
    (s : Seed K A Y) (T F w : ℕ) : Prop :=
  ∃ Z : Finset Y, ∀ {L : Finset (Spot K)} (B : ℕ) (ma : Meters L A) (my : Meters L Y)
    (b₀ : L → ℕ), Ready s ma my b₀ F → Extra M my b₀ T B F Z →
    ∃ (R : ℕ) (b : L → ℕ), 0 < R ∧ (∀ p, R*b₀ p ≤ b p) ∧
      budget B R b ≤ w*budget B 1 b₀ ∧ RatedAt G J ρ ma my R b

#print axioms bill_budget
#print Ledger
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetScale -/

/- Start of Chord7JetExpand -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}
variable {s : Seed K A Y} {w : ℕ}

theorem Ledger.rise (l : Ledger G J ρ s T F w) (e : Lift Q pr D a x n) (hn : 0 < n) :
    Ledger (G.rise x hn ((G.triangle e.zero n).injective J))
      ((G.triangle e.zero n).fold J) (ρ.comp (first n)) s T F (widthBill n*w) := by
  obtain ⟨Z,l⟩ := l
  refine ⟨Z,?_⟩
  intro L B ma my b₀ base extra
  obtain ⟨R,b,pos,large,total,active⟩ := l B ma my b₀ base extra
  let t := widthBill n
  have tp : 0 < t := by unfold t widthBill; positivity
  refine ⟨R*t,bill t b,mul_pos pos tp,bill_le large,?_,?_⟩
  · rw [bill_budget,mul_assoc]
    exact Nat.mul_le_mul_left _ total
  intro p h hh
  rw [core_bill,core_bill]
  obtain ⟨mx,f,q⟩ := active p (h/t) (divide_bill tp hh)
  exact ⟨_,f.rise hn _,(f.cascade q e).raise (Nat.mul_div_le h t)⟩

theorem Ledger.weaken (l : Ledger G J ρ s T F w) {w' : ℕ} (h : w ≤ w') :
    Ledger G J ρ s T F w' := by
  obtain ⟨Z,l⟩ := l
  refine ⟨Z,?_⟩
  intro L B ma my b₀ base extra
  obtain ⟨R,b,pos,large,total,active⟩ := l B ma my b₀ base extra
  exact ⟨R,b,pos,large,total.trans (Nat.mul_le_mul_right _ h),active⟩

theorem Ledger.release (l : Ledger G J ρ s T F w) (hu : u∈D)
    (r : Pivot J (G.pin (unitColumn K u)))
    (inj : Function.Injective (more S (G.pin (unitColumn K u)))) (room : d+1 ≤ T) :
    Ledger (G.release hu J.inj) (r.fold inj) ρ s T F (8*F*w) := by
  obtain ⟨Z,l⟩ := l
  refine ⟨Z ∪ univ.image (aug r),?_⟩
  intro L B ma my b₀ base extra
  obtain ⟨R,b,pos,large,total,active⟩ := l B ma my b₀ base (extra.shrink subset_union_left)
  have card : Fintype.card (Fin ((J.front r.atI).n + 1)) ≤ T := by
    rw [Fintype.card_fin]
    exact (Nat.succ_le_succ (J.front r.atI).size).trans room
  have safe (p) (h) (hh : bill 2 b p ≤ h) : ∀ i, (core my p (R*2) h).low (aug r i) h := by
    rw [core_bill]
    obtain ⟨mx,f,q⟩ := active p (h/2) (divide_bill (by decide) hh)
    exact fun i => (core my p R (h/2)).grow (q.extras r (f.one u) i) (by omega)
  obtain ⟨b',lb,pay,test⟩ := extra (R*2) (by omega) _ (bill_le large) (aug r)
    card r.augFree (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))) safe
  have high := bill_le (t:=2) large
  have h' : ∀p, R*2*b₀ p ≤ b' p := fun p => (high p).trans (lb p)
  refine ⟨R*2*4,bill 4 b',by omega,bill_le h',?_,?_⟩
  · rw [bill_budget]
    rw [bill_budget] at pay
    exact (Nat.mul_le_mul_left 4 pay).trans ((Nat.mul_le_mul_left 4
      (Nat.mul_le_mul_left F (Nat.mul_le_mul_left 2 total))).trans_eq (by ring))
  intro p h hh
  have last : b' p ≤ h/4 := divide_bill (by decide) hh
  have low := divide_bill (show 0 < 2 by decide) ((lb p).trans last)
  obtain ⟨mx,f,q⟩ := active p _ low
  have v := test p (h/4) last
  rw [core_bill my p R 2] at v
  rw [core_bill my p (R*2) 4,core_bill ma p (R*2) 4,core_bill,core_bill]
  exact ⟨_,f.release hu J.inj,((q.raise (show h/4/2 ≤ h/4 by omega)).paid r
    (f.one u) inj v).raise (by omega)⟩

#print axioms Ledger.rise
#print axioms Ledger.release
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetExpand -/

/- Start of Chord7JetFunded -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}
variable {s : Seed K A Y} {w : ℕ}

def Funded (Q : Quad K V W) (pr : V →ₗ[K] U → K) (D : Finset U) (ρ : V →ₗ[K] A)
    (M : A →ₗ[K] Y) (s : Seed K A Y) (T F w : ℕ) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (I : Type) (_ : LinearOrder I)
    (_ : Fintype I) (S : X →ₗ[K] I → Y) (G : Present Q pr D S)
    (d : ℕ) (J : Fold M S d), d + D.card ≤ T ∧ Ledger G J ρ s T F w

theorem Funded.rise (f : Funded Q pr D ρ M s T F w) (e : Lift Q pr D a x n) (hn : 0 < n) :
    Funded (repeated Q pr D x n) (repeatProjection pr n) D (ρ.comp (first n))
      M s T F (widthBill n*w) := by
  obtain ⟨X,iX,mX,I,lI,fI,S,G,d,J,c,q⟩ := f
  exact ⟨_,inferInstance,inferInstance,_,inferInstance,inferInstance,_,_,d,_,c,q.rise e hn⟩

theorem Funded.release (f : Funded Q pr D ρ M s T F w) (hu : u∈D)
    (sep : Separates Q pr (D.erase u)) :
    Funded Q pr (D.erase u) ρ M s T F (8*F*w) := by
  obtain ⟨X,iX,mX,I,lI,fI,S,G,d,J,c,q⟩ := f
  have inj := (G.release hu J.inj).inj sep
  obtain ⟨r⟩ := J.pivot inj
  have lt := card_erase_lt_of_mem hu
  exact ⟨_,inferInstance,inferInstance,_,inferInstance,inferInstance,_,_,d+1,_,by omega,
    q.release hu r inj (by omega)⟩

theorem Funded.prune {D : Finset U} {w : ℕ} (f : Funded Q pr D ρ M s T F w)
    (sub : E ⊆ D) (sep : Separates Q pr E) :
    Funded Q pr E ρ M s T F ((8*F)^(D.card-E.card)*w) := by
  by_cases e : D = E
  · subst D
    simpa using f
  obtain ⟨i,hi,off⟩ := exists_of_ssubset (show E ⊂ D from ⟨sub,fun h => e (Subset.antisymm h sub)⟩)
  have inc : E ⊆ D.erase i := subset_erase.mpr ⟨sub,off⟩
  have q : Separates Q pr (D.erase i) :=
    fun x j r => sep x j (fun l hl => r _ (inc hl))
  have pred := (f.release hi q).prune inc sep
  have l := card_le_card inc
  have dc := card_erase_of_mem hi
  have lt := card_erase_lt_of_mem hi
  rw [show D.card-E.card = ((D.erase i).card-E.card)+1 by omega,pow_succ,mul_assoc]
  exact pred
termination_by D.card
decreasing_by exact card_erase_lt_of_mem hi

#print axioms Funded.prune
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetFunded -/

/- Start of Chord7JetEnd -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}
variable {G : Present Q pr D S}
variable [CharZero K] {p : Spot K} {mx : Meter p X} {my : Meter p Y} {ma : Meter p A}
    {ρ : V →ₗ[K] A} {h : ℕ}
variable {J : Fold M S d}
variable {s : Seed K A Y} {w : ℕ}

def Assured (M : A →ₗ[K] Y) (s : Seed K A Y) (T F k w : ℕ) (z : ℕ → A) : Prop :=
  ∃ Z : Finset Y, ∀ {L : Finset (Spot K)} (B : ℕ) (ma : Meters L A) (my : Meters L Y)
    (b₀ : L → ℕ), Ready s ma my b₀ F → Extra M my b₀ T B F Z →
    ∃ (R : ℕ) (b : L → ℕ), 0 < R ∧ budget B R b ≤ w*budget B 1 b₀ ∧
    ∀ p h, b p ≤ h → ∀ i < k, (core ma p R h).low (z i) (2*k*h)

theorem Assured.grow {z : ℕ → A} {v : ℕ}
    (g : Assured M s T F k w z) (u : w ≤ v) : Assured M s T F k v z := by
  obtain ⟨Z,r⟩ := g
  refine ⟨Z,?_⟩
  intro L B ma my b₀ a e
  obtain ⟨R,b,pos,bound,t⟩ := r B ma my b₀ a e
  exact ⟨R,b,pos,bound.trans (Nat.mul_le_mul_right _ u),t⟩

theorem Funded.done (f : Funded Q pr D ρ M s T F w) (e : Lift Q pr D a x k) :
    Assured M s T F k w (fun i => ρ (x i)) := by
  obtain ⟨X,iX,mX,I,lI,fI,S,G,d,J,c,Z,q⟩ := f
  refine ⟨Z,?_⟩
  intro L B ma my b₀ r t
  obtain ⟨R,b,pos,_,budget,active⟩ := q B ma my b₀ r t
  refine ⟨R,b,pos,budget,?_⟩
  intro p h hh
  obtain ⟨mx,v,r⟩ := active p h hh
  exact v.last r e

theorem factor_step {m n t k F w : ℕ} (lt : m < n) (u : t < k) :
    (F+k+2)^(6*m) * ((8*F)^(n-m)*(widthBill t*w)) ≤
      (F+k+2)^(6*n) * w := by
  let A := F+k+2
  have pos : 0 < A := by unfold A; omega
  have one : 8*F ≤ A^3 := by
    unfold A
    nlinarith [show 0 ≤ F^3 by positivity, show 0 ≤ F^2*k by positivity,
      show 0 ≤ F*k^2 by positivity]
  have two : widthBill t ≤ A^3 := by
    calc
      _ ≤ A*(2*A) := Nat.mul_le_mul (by unfold A; omega) (by unfold A; omega)
      _ ≤ A^3 := by
        rw [pow_succ,pow_two,mul_comm (A*A)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold A;omega))
  have three : (8*F)^(n-m) * widthBill t ≤ A^(6*(n-m)) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left one _) two).trans
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  rw [←mul_assoc ((8*F)^(n-m)),←mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left _ three).trans
  unfold A
  rw [←pow_add,show 6*m+6*(n-m)=6*n by omega]

theorem Produced.assured (g : Produced K U k Q pr D x)
    (f : Funded Q pr D ρ M s T F w) :
    Assured M s T F k ((F+k+2)^(6*D.card)*w) (fun i => ρ (x i)) := by
  induction g generalizing w with
  | done h l =>
    exact (f.done l).grow (Nat.le_mul_of_pos_left _ (by positivity))
  | @step V W _ _ _ _ Q pr D E a x t y h lt l sub drop endChart deeper ih =>
    have up := (f.rise l.toLift (by have := l.two;omega)).prune sub endChart.sep
    exact (ih up).grow (factor_step drop lt)

#print axioms Produced.assured
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetEnd -/

/- Start of Chord7JetRoot -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}

def singleMap (M : A →ₗ[K] Y) : A →ₗ[K] (Fin 1 → Y) where
  toFun x _ := M x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def start (Q : Quad K V W) (pr : V →ₗ[K] U → K) (D : Finset U) :
    Present Q pr D (singleMap (rootMap Q pr D)) where
  view := LinearMap.id
  rows := {
    toFun := fun w _ => (w,0)
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp
  }
  pin := {
    toFun := fun b _ => (0,fun i => b i.val)
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp
  }
  ok := ⊤
  bilin _ _ := Submodule.mem_top
  exists_rep := by
    intro v w b _ eq k
    refine ⟨v,rfl,?_⟩
    funext i
    apply Prod.ext
    · exact eq
    funext j
    change pr v j.val + 0 = b j.val
    exact (add_zero _).trans (k _ j.property)
  test := by
    intro v w b _ eq
    refine ⟨congrArg Prod.fst (congrFun eq 0),fun j hj => ?_⟩
    have t := congrFun (congrArg Prod.snd (congrFun eq 0)) (⟨j,hj⟩ : D)
    change pr v j + 0 = b j at t
    rwa [add_zero] at t
  rigid _ _ h := h

def singletonFold (M : A →ₗ[K] Y) (inj : Function.Injective M) :
    Fold M (singleMap M) 0 where
  inj := fun _ _ eq => inj (congrFun eq 0)
  norm f x := if f 0 then x else 0
  keeps f _ x i hi := by
    have e : i=0 := Subsingleton.elim _ _
    subst i
    rw [if_pos hi]
  front i := {
    n := 0
    size := le_rfl
    col := fun _ => 0
    free := by
      intro x z h
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
      exact ⟨inj (h.trans (map_zero _).symm),Subsingleton.elim _ _⟩
    exacts := by
      intro y
      constructor
      · rintro ⟨x,_,rfl⟩
        exact ⟨x,0,by simp [singleMap]⟩
      rintro ⟨x,z,rfl⟩
      exact ⟨x,fun j h => (h.ne (Subsingleton.elim _ _)).elim,by simp [singleMap]⟩
  }

theorem root_inj (h : Chart Q pr D) : Function.Injective (rootMap Q pr D) := by
  intro v w eq
  exact (start Q pr D).inj h.sep (a₁:=v) (a₂:=w) (funext fun _ => eq)

theorem singletonGood {p : Spot K} {ma : Meter p A} {my : Meter p Y} {h : ℕ}
    (inj : Function.Injective M)
    (load : ∀ x Z, ma.low x Z → my.low (M x) (Z+h))
    (solve : ∀ x Z, my.low (M x) Z → ma.low x (Z+h)) :
    Good (singletonFold M inj) ma my h := by
  constructor
  · exact fun x Z t _ => load x Z t
  · intro f _ x Z t
    change ma.low (if f 0 then x else 0) (Z+h)
    split
    · exact solve _ _ (t 0 (by assumption))
    exact ma.zero _
  exact fun i j => Fin.elim0 j

#print axioms singletonGood
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetRoot -/

/- Start of Chord7JetBaseline -/
section

open Erdos104 Erdos104.A1 Finset
open CapScaleVal101 CapVal101 Erdos104Valuation
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
open Places7
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {K X Y V W U I : Type} [Field K] [Algebra RF K] [FiniteDimensional RF K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {L : Finset (Spot K)} {R T B F : ℕ} {b : L → ℕ}
variable [Algebra ℂ K] [IsScalarTower ℂ RF K]
variable {A : Type} [AddCommGroup A] [Module K A]
    [LinearOrder I] {M : A →ₗ[K] Y} {S : X →ₗ[K] I → Y} {d k n : ℕ}
variable {Q : Quad K V W} {pr : V →ₗ[K] U → K} {D E : Finset U}
    {u : U} {x : ℕ → V} {a : U → ℚ}

variable [CharZero K]

def basic (Q : Quad K V W) (pr : V →ₗ[K] U → K) (D : Finset U) :
    Seed K V (W × (D → K)) := fun _ mx my h =>
  Fits (start Q pr D) LinearMap.id mx my mx ∧
  (∀ x Z, mx.low x Z → my.low (rootMap Q pr D x) (Z+h)) ∧
  (∀ x Z, my.low (rootMap Q pr D x) Z → mx.low x (Z+h))

theorem initial_fund (h : Chart Q pr D) (cap : D.card ≤ T) (pos : 0 < F) :
    Funded Q pr D LinearMap.id (rootMap Q pr D) (basic Q pr D) T F F := by
  refine ⟨_,inferInstance,inferInstance,_,inferInstance,inferInstance,_,start Q pr D,0,
    singletonFold _ (root_inj h),by omega,∅,?_⟩
  intro L B ma my b₀ base extra
  refine ⟨F,bill F b₀,pos,fun _ => le_rfl,?_,?_⟩
  · have e := bill_budget (t:=F) (B:=B) (R:=1) (b:=b₀)
    simpa using e.le
  intro p a ha
  obtain ⟨fit,load,solve⟩ := base p (a/F) (divide_bill pos ha)
  exact ⟨ma p (a/F),fit,(singletonGood (root_inj h) load solve).raise (Nat.mul_div_le a F)⟩

theorem Produced.priced (g : Produced K U k Q pr D x)
    (h : Chart Q pr D) (cap : D.card ≤ T) (pos : 0 < F) :
    Assured (rootMap Q pr D) (basic Q pr D) T F k ((F+k+2)^(6*D.card)*F) x :=
  g.assured (initial_fund h cap pos)

theorem bill_bound (cap : d ≤ T) (low : ∑ p, b p ≤ F*B) :
    (F+k+2)^(6*d)*F * budget (F*B) 1 b ≤ (F+k+2)^(8*(T+1))*B := by
  let A := F+k+2
  have fp : F ≤ A := by unfold A; omega
  have ap : 2 ≤ A := by unfold A; omega
  have bup : budget (F*B) 1 b ≤ A^2*B := by
    unfold budget
    rw [one_mul]
    apply (Nat.add_le_add_left low (F*B)).trans
    rw [←two_mul,←mul_assoc,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ap fp)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ fp) bup).trans ?_
  change A^(6*d) * A * (A^2*B) ≤ A^(8*(T+1))*B
  rw [←mul_assoc,←pow_succ,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms Produced.priced
#print axioms bill_bound
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetBaseline -/

/- Start of Chord7JetSeal -/
section




open Erdos104 Erdos104.A0 Erdos104.A1 Erdos104.A2
open CapScaleVal101 CapVal101 Erdos104Valuation
open Finset
open scoped Classical
noncomputable section
namespace Panel5.Block7.Jet7
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {K α : Type} [Field K] 
variable [DecidableEq α] {A : Finset (M2.Row α)} {P : α → K × K} {C : M2.Row α → K × K}
    {j B T : ℕ}

open Places7
variable [Algebra RF K] [FiniteDimensional RF K] [Algebra ℂ K] [IsScalarTower ℂ RF K]
    [CharZero K] {L : Finset (Spot K)} {u : L → α → ℕ} {v : L → M2.Row α → ℕ}
    {p : L} {h : ℕ}

theorem prime_cost (p : Spot K) (q : ℚ) : poleAt p (q:K) ≤ 0 := by
  simpa using Places7.pole_const p (q:ℂ)

theorem rawFits (P : α → K × K) (C : M2.Row α → K × K) (W : Finset (α × Fin 2)) :
    Fits (start (incidence A P C) (slot K A) W) LinearMap.id
      (varMeter A u v p h) (rowMeter A W u v p h) (varMeter A u v p h) := by
  constructor
  · exact fun _ _ t => t
  · intro a i
    refine ⟨?_,fun w => prime_cost p.val (a w.val)⟩
    intro e _ l
    change poleAt p.val 0 ≤ 0
    simp
  intro y z r t ly lz i
  constructor
  · intro e visible l
    let w : sites A := ⟨l.val,support e.property l.property⟩
    have hw : u p w.val ≤ h := visible.1 _ l.property
    have by' := Places7.sub_le (ly.1 w hw).1 (ly.2 e visible).1
    have bz := Places7.sub_le (lz.1 w hw).2 (lz.2 e visible).2
    change poleAt p.val ((site l.val y-center e.val y).1 * (site l.val z-center e.val z).2) ≤ r+t
    simpa only [w,site,center, LinearMap.coe_mk, AddHom.coe_mk, dif_pos e.property,
      dif_pos (support e.property l.property),Prod.fst_sub,Prod.snd_sub] using
      Places7.mul_le by' bz
  intro w
  change poleAt p.val 0 ≤ r+t
  simp

theorem supply_paid {D : ℕ} (pack : Packed A) (s : Supply A P C B D T) :
    Paid A P C B D T := by
  intro W sub cap h j hj x g L₀
  let F := (D+T+2)^180
  have pos : 0 < F := by unfold F; positivity
  obtain ⟨Z,endgame⟩ := g.priced h cap pos
  obtain ⟨L,inc,u,v,b,low,hu,hv,load,solve,extra⟩ := s W sub cap h L₀ Z
  have ready : Ready (basic (incidence A P C) (slot K A) W)
      (varMeter A u v) (rowMeter A W u v) b F :=
    fun p h m => ⟨rawFits P C W,load p h m,solve p h m⟩
  obtain ⟨R,b',hr,bound,out⟩ := endgame (F*B) _ _ b ready extra
  exact finish_rate (D:=D) (T:=T) (B:=B) (R:=R) (u:=u) (v:=v) (b:=b') (x:=x)
    pack inc hu hv hr (bound.trans (bill_bound cap low)) out

#print axioms supply_paid
end Panel5.Block7.Jet7
end

end
/- End of Chord7JetSeal -/

/- Start of FrameClosed7 -/
section





/-! One placement satisfies the required finite family of derivative bounds. -/
namespace Panel5
open EuclideanGeometry Erdos104 UnitCircleNetwork
open scoped Classical
open Block7 Block7.Places7

theorem applied_closed : Jet7.Applied := by
  intro K α _ _ _ _ _ _ _ A P C B D T pack design big physical positive
  exact Jet7.supply_paid pack (supply local_inverse pack design big physical positive T)

theorem jets_closed : Room7.Jets := Jet7.jets applied_closed

#print applied_closed
#print axioms applied_closed
#print jets_closed
#print axioms jets_closed
end Panel5

end
/- End of FrameClosed7 -/

/- Start of Closed7 -/
section



/-! Quantitative bound for the official maximum number of unit circles. -/
namespace Panel5
open EuclideanGeometry Erdos104 UnitCircleNetwork
open scoped Classical

theorem erdos104_extended :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  from_jets jets_closed

#print erdos104_extended
#print axioms erdos104_extended
end Panel5

end
/- End of Closed7 -/
