import Fixed104
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Nonvanishing on the actual role's physical specialization.
One dependent row is trapped by a plane determined by all other rows. -/

namespace Erdos104.Sampling
open Finset Matrix UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.Chords

variable {F D X : Type} [Field F] [Fintype D] [DecidableEq D]

private theorem constants (x : F) (n : ℕ) : Plane n (fun _ => x) := by
  induction n with
  | zero => exact Plane.const _
  | succ n ih => exact ih.step

omit [Fintype D] in
private theorem product (T : Finset D) (g : D → Pt F → F) (h : ∀ d, Plane 1 (g d)) :
    Plane T.card (fun p => ∏ u ∈ T, g u p) := by
  induction T using Finset.induction_on with
  | empty => simpa using Plane.const (1:F)
  | @insert u T hu ih =>
    rw [card_insert_of_notMem hu, Nat.add_comm]
    simp only [prod_insert hu]
    exact (h u).mul ih

private theorem combo {ι : Type} {d : ℕ} (T : Finset ι) (g : ι → Pt F → F)
    (h : ∀ j, Plane d (g j)) : Plane d (fun p => ∑ j ∈ T, g j p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using constants (0:F) d
  | @insert u T hu ih =>
    simp only [sum_insert hu]
    exact (h u).add ih

def basis {F : Type} [CommRing F] (a b : D → F) (p : Pt F) (j : D × D) : F :=
  (∏ u ∈ univ.erase j.1, (p.1-a u)) * ∏ u ∈ univ.erase j.2, (p.2-b u)

def degree (D : Type) [Fintype D] := (Fintype.card D-1) + (Fintype.card D-1)

theorem plane_basis (a b : D → F) (j : D × D) :
    Plane (degree D) (fun p => basis a b p j) := by
  have h1 := product (F:=F) (univ.erase j.1) (fun i p => p.1 - a i)
    (fun d => by simpa only [sub_eq_add_neg] using Plane.x.add (constants (-a d) 1))
  have h2 := product (F:=F) (univ.erase j.2) (fun i p => p.2 - b i)
    (fun d => by simpa only [sub_eq_add_neg] using Plane.y.add (constants (-b d) 1))
  simpa only [basis,degree,card_erase_of_mem (mem_univ _),card_univ] using h1.mul h2

theorem plane_dot (a b : D → F) (w : D × D → F) :
    Plane (degree D) (fun p => basis a b p ⬝ᵥ w) := by
  apply combo univ (fun j p => basis a b p j * w j)
  intro j
  exact (plane_basis a b j).mul (Plane.const _)

theorem nonzero_dot {a b : D → F} (ha : Function.Injective a)
    (hb : Function.Injective b) {w : D × D → F} (hw : w ≠ 0) :
    ∃ p : Pt F, basis a b p ⬝ᵥ w ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  refine ⟨(a j.1,b j.2),?_⟩
  unfold dotProduct
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · apply mul_ne_zero _ hj
    exact mul_ne_zero
      (prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
        (fun e => (mem_erase.mp hi).1 (ha e).symm))
      (prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
        (fun e => (mem_erase.mp hi).1 (hb e).symm))
  · intro i _ hij
    by_cases hx : j.1 = i.1
    · have hy : j.2 ≠ i.2 := fun e => hij (Prod.ext hx e).symm
      unfold basis
      rw [prod_eq_zero (mem_erase.mpr ⟨hy,mem_univ _⟩)
        (show (b j.2 - b j.2) = 0 by rw [sub_self]),mul_zero,zero_mul]
    · unfold basis
      rw [prod_eq_zero (mem_erase.mpr ⟨hx,mem_univ _⟩)
        (show (a j.1 - a j.1) = 0 by rw [sub_self]),zero_mul,zero_mul]

section Dependence
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
def dependent (M : Matrix ι ι F) (i : ι) :=
  ∃ w : ι → F, w i ≠ 0 ∧ w ᵥ* M = 0

theorem dependent_row {M : Matrix ι ι F} (h : M.det = 0) :
    ∃ i, dependent M i := by
  obtain ⟨w,hw,hzero⟩ := exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h'
    exact hw (funext h')
  exact ⟨i,w,hi,hzero⟩

theorem witness (M : Matrix ι ι F) (i : ι) :
    ∃ w : ι → F, w ≠ 0 ∧ ∀ N : Matrix ι ι F,
      (∀ j, j ≠ i → N j = M j) → dependent N i → N i ⬝ᵥ w = 0 := by
  let B := Matrix.of fun j k => if j = i then 0 else M j k
  have hd : B.det = 0 := det_eq_zero_of_row_eq_zero i (fun _ => if_pos rfl)
  obtain ⟨w,hw,hker⟩ := exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨w,hw,?_⟩
  intro N same hdep
  obtain ⟨v,hv,hn⟩ := hdep
  have hi : v ⬝ᵥ (N *ᵥ w) = 0 := by rw [dotProduct_mulVec,hn,zero_dotProduct]
  unfold dotProduct at hi
  rw [sum_eq_single_of_mem i (mem_univ i)] at hi
  · exact (mul_eq_zero.mp hi).resolve_left hv
  · intro j _ hj
    have eq : N j = B j := by
      rw [same j hj]
      funext k
      exact (if_neg hj).symm
    have ht : (N *ᵥ w) j = 0 := by
      change N j ⬝ᵥ w = 0
      rw [eq]
      exact congrFun hker j
    rw [ht,mul_zero]

end Dependence

def cleared {F : Type} [CommRing F] (a b : D → F) (p : D × D → Pt F) : Matrix (D × D) (D × D) F :=
  Matrix.of fun i j => basis a b (p i) j

theorem trap {a b : D → F} (ha : Function.Injective a)
    (hb : Function.Injective b) (p : D × D → Pt F) (i : D × D) :
    ∃ G : Pt F → F, Plane (degree D) G ∧ (∃ x, G x ≠ 0) ∧
      ∀ p' : D × D → Pt F, (∀ j, j ≠ i → p' j = p j) →
        dependent (cleared a b p') i → G (p' i) = 0 := by
  obtain ⟨w,hw,h⟩ := witness (cleared a b p) i
  refine ⟨_,plane_dot a b w,nonzero_dot ha hb hw,?_⟩
  intro p' same h'
  apply h (cleared a b p') _ h'
  intro j hj
  funext k
  change basis a b (p' j) k = basis a b (p j) k
  rw [same j hj]


def raw (a b : D → F) (p : D × D → Pt F) : Matrix (D × D) (D × D) F :=
  Matrix.of fun i j => ((p i).1 - a j.1)⁻¹ * ((p i).2 - b j.2)⁻¹

theorem raw_nonzero {a b : D → F} {p : D × D → Pt F}
    (ha : ∀ i u, (p i).1 - a u ≠ 0) (hb : ∀ i u, (p i).2 - b u ≠ 0)
    (det : (cleared a b p).det ≠ 0) : (raw a b p).det ≠ 0 := by
  let r := fun i => (∏ u, ((p i).1 - a u)) * ∏ v, ((p i).2 - b v)
  have e : cleared a b p = diagonal r * raw a b p := by
    ext i j
    rw [diagonal_mul]
    simp only [cleared,basis,raw,Matrix.of_apply,r]
    rw [mul_mul_mul_comm (∏ u, ((p i).1 - a u)),
      ← prod_erase_mul univ (fun u => (p i).1 - a u) (mem_univ j.1),
      ← prod_erase_mul univ (fun u => (p i).2 - b u) (mem_univ j.2),
      mul_inv_cancel_right₀ (ha i j.1),mul_inv_cancel_right₀ (hb i j.2)]
  intro h
  exact det (by rw [e,det_mul,h,mul_zero])

section Lift
variable {K : Type} [Field K] {R : Subring K} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lift_nonzero (ev : R →+* F) (A : Matrix ι ι R)
    (det : (ev.mapMatrix A).det ≠ 0) : (R.subtype.mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det] at det ⊢
  intro h
  have ha : A.det = 0 := R.subtype_injective (h.trans (map_zero _).symm)
  exact det (by rw [ha,map_zero])

theorem mapped_nonzero (ev : R →+* F) (M : Matrix ι ι K) (B : Matrix ι ι F)
    (regular : ∀ i j, M i j ∈ R)
    (eval : ∀ i j, ev ⟨M i j,regular i j⟩ = B i j)
    (det : B.det ≠ 0) : M.det ≠ 0 := by
  let A : Matrix ι ι R := Matrix.of fun i j => ⟨M i j,regular i j⟩
  have eq : ev.mapMatrix A = B := by ext i j; exact eval i j
  have up : R.subtype.mapMatrix A = M := by ext i j; rfl
  rw [← up]
  exact lift_nonzero ev A (by rwa [eq])

theorem map_cleared {L : Type} [CommRing L] (ev : R →+* L)
    (a b : D → R) (p : D × D → Pt R) :
    ev.mapMatrix (cleared a b p) =
      cleared (ev ∘ a) (ev ∘ b) (fun i => (ev (p i).1,ev (p i).2)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,cleared,basis,Matrix.of_apply,
    map_mul,map_prod,map_sub,Function.comp_apply]

/-- No denominator is required to belong to the unit group of R.
The polynomial cleared determinant is specialized before taking inverses. -/
theorem specialize (ev : R →+* F) (a b : D → R) (p : D × D → Pt R)
    (ha : ∀ i u, ev (p i).1 ≠ ev (a u)) (hb : ∀ i u, ev (p i).2 ≠ ev (b u))
    (det : (cleared (ev ∘ a) (ev ∘ b) (fun i => (ev (p i).1,ev (p i).2))).det ≠ 0) :
    (raw (R.subtype ∘ a) (R.subtype ∘ b)
      (fun i => (R.subtype (p i).1,R.subtype (p i).2))).det ≠ 0 := by
  rw [← map_cleared] at det
  have top := lift_nonzero ev _ det
  rw [map_cleared] at top
  exact raw_nonzero (fun i u => sub_ne_zero.mpr fun h =>
    ha i u (congrArg ev (R.subtype_injective h)))
    (fun i u => sub_ne_zero.mpr fun h =>
      hb i u (congrArg ev (R.subtype_injective h))) top

end Lift

end Erdos104.Sampling
