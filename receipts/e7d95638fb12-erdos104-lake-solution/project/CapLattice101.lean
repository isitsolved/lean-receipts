import CapDetField101
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Discrete lattice heights over an arbitrary discrete place

Only primitive linear forms and the given integer orders are used.
No explicit residue-field construction is needed.
-/
namespace CapLattice101
open CapVal101 Matrix
noncomputable section
open Classical
variable {F ι α : Type} [Field F] [Fintype ι]
  {v:Place F} {x y f:ι→F} {a b:F} {m n:ℤ} {X:α→ι→F} {R S T:Matrix ι ι F}

def height (v:Place F) (x:ι→F) : ℤ :=
  if h:x≠0 then
    let I := Finset.univ.filter (fun i => x i≠0)
    I.inf' (by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩) (fun i => v.ord (x i))
  else 0

def primitive (v:Place F) (f:ι→F) :=
  (∀i,At v (f i) 0) ∧ ∃i,f i≠0 ∧ v.ord (f i)=0

def inside (v:Place F) (Y:α→ι→F) (f:ι→F) (i:α) :=
  At v (dotProduct f (Y i)) (height v (Y i)+1)

def act (T:Matrix ι ι F) (X:α→ι→F) (i:α) : ι→F := T *ᵥ X i

theorem height_at (v:Place F) (x:ι→F) (i:ι) : At v (x i) (height v x) := by
  by_cases hi:x i=0
  · exact .inl hi
  have hx : x≠0 := fun h => hi (congrFun h i)
  rw [height,dif_pos hx]
  exact .inr (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))

theorem height_hit (v:Place F) (hx:x≠0) :
    ∃i,x i≠0 ∧ v.ord (x i)=height v x := by
  rw [height,dif_pos hx]
  let I := Finset.univ.filter (fun i => x i≠0)
  have hI : I.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hI (fun i => v.ord (x i))
  exact ⟨i,(Finset.mem_filter.mp hi).2,he.symm⟩

theorem height_ge (hx:x≠0) (h:∀i,At v (x i) m) : m≤height v x := by
  obtain ⟨i,hi,he⟩ := height_hit v hx
  rw [←he]
  exact (h i).resolve_left hi

theorem height_smul (v:Place F) (ha:a≠0) (hx:x≠0) :
    height v (a • x)=v.ord a+height v x := by
  apply le_antisymm
  · obtain ⟨i,hi,he⟩ := height_hit v hx
    have hh := (height_at v (a • x) i).resolve_left (mul_ne_zero ha hi)
    change height v (a • x)≤v.ord (a*x i) at hh
    rwa [v.prod _ _ ha hi,he] at hh
  apply height_ge (smul_ne_zero ha hx)
  intro i
  exact (At.mul (show At v a (v.ord a) from .inr (le_refl _)) (height_at v x i))

theorem primitive_height (h:primitive v f) : f≠0 ∧ height v f=0 := by
  obtain ⟨i,hi,he⟩ := h.2
  have hf : f≠0 := fun h => hi (congrFun h i)
  have hh := (height_at v f i).resolve_left hi
  exact ⟨hf,le_antisymm (hh.trans he.le) (height_ge hf h.1)⟩

theorem ord_inv (v:Place F) (ha:a≠0) : v.ord a⁻¹ = -v.ord a := by
  have h := v.prod _ _ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha,v.one] at h
  omega

theorem at_sum {β:Type} {s:Finset β} {g:β→F}
    (h:∀i∈s, At v (g i) m) : At v (∑i∈s,g i) m := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact At.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem at_prod {β:Type} {s:Finset β} {g:β→F} {w:β→ℤ}
    (h:∀i∈s, At v (g i) (w i)) : At v (∏i∈s,g i) (∑i∈s,w i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty];exact At.one _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem at_dot (hf:∀i,At v (f i) n) (hx:∀i,At v (x i) m) :
    At v (f ⬝ᵥ x) (n+m) := by
  exact at_sum fun i _ => (hf i).mul (hx i)

theorem primitive_dot (hf:primitive v f) (x:ι→F) :
    At v (f ⬝ᵥ x) (height v x) := by
  simpa only [zero_add] using at_dot hf.1 (height_at v x)

def floorMat (v:Place F) (R:Matrix ι ι F) : ℤ :=
  height v (fun z:ι×ι => R z.1 z.2)

theorem floor_at (v:Place F) (R:Matrix ι ι F) (i j:ι) :
    At v (R i j) (floorMat v R) :=
  height_at v (fun z:ι×ι => R z.1 z.2) (i,j)

theorem floor_hit (v:Place F) (hR:R≠0) :
    ∃i j,R i j≠0 ∧ v.ord (R i j)=floorMat v R := by
  have hx : (fun z:ι×ι => R z.1 z.2) ≠ 0 :=
    fun he => hR (Matrix.ext fun i j => congrFun he (i,j))
  obtain ⟨z,hz,he⟩ := height_hit v hx
  exact ⟨z.1,z.2,hz,he⟩

theorem height_mulVec (v:Place F) (h:R *ᵥ x≠0) :
    floorMat v R+height v x ≤ height v (R *ᵥ x) := by
  apply height_ge h
  intro i
  exact at_dot (floor_at v R i) (height_at v x)

theorem form (v:Place F) (hR:R≠0) :
    ∃f:ι→F,primitive v f ∧ ∃i:ι,∀x:ι→F,∀t:ℤ,
      At v (f ⬝ᵥ x) t ↔ At v ((R *ᵥ x) i) (floorMat v R+t) := by
  obtain ⟨i,j,hz,he⟩ := floor_hit v hR
  let a := R i j
  have ha : a≠0 := hz
  have hi : v.ord a⁻¹ = -floorMat v R := (ord_inv v ha).trans (congrArg Neg.neg he)
  have ht : At v a⁻¹ (-floorMat v R) := .inr hi.ge
  have hw : At v a (floorMat v R) := .inr he.ge
  refine ⟨a⁻¹ • R i,⟨?_,?_⟩,i,?_⟩
  · intro k
    change At v (a⁻¹ * R i k) 0
    simpa only [neg_add_cancel] using ht.mul (floor_at v R i k)
  · refine ⟨j,?_⟩
    change a⁻¹*a≠0 ∧ v.ord (a⁻¹*a)=0
    rw [inv_mul_cancel₀ ha]
    exact ⟨one_ne_zero,v.one⟩
  intro x t
  rw [smul_dotProduct]
  change At v (a⁻¹*((R *ᵥ x) i)) t ↔ At v ((R *ᵥ x) i) (floorMat v R+t)
  constructor
  · intro h
    have h' := hw.mul h
    rwa [mul_inv_cancel_left₀ ha] at h'
  intro h
  exact (ht.mul h).lower (by omega)

theorem sharp_form (v:Place F) (hR:R≠0) :
    ∃f:ι→F,primitive v f ∧ ∀x:ι→F,
      (R *ᵥ x)≠0 → ¬At v (f ⬝ᵥ x) (height v x+1) →
      height v (R *ᵥ x)=floorMat v R+height v x := by
  obtain ⟨f,hf,i,hi⟩ := form v hR
  refine ⟨f,hf,?_⟩
  intro x hx hn
  apply le_antisymm _ (height_mulVec v hx)
  by_contra! h
  exact hn ((hi x _).mpr ((height_at v (R *ᵥ x) i).lower (by omega)))

section Matrices
variable [DecidableEq ι]

theorem mulVec_nz (hT:T.det≠0) (hx:x≠0) : T *ᵥ x≠0 := by
  intro h
  have h' := congrArg (fun y => T⁻¹ *ᵥ y) h
  simp only [mulVec_mulVec,nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT),one_mulVec,
    mulVec_zero] at h'
  exact hx h'

theorem matrix_nz [Nonempty ι] (hT:T.det≠0) : T≠0 := by
  intro h
  rw [h,Matrix.det_zero] at hT
  exact hT rfl

omit [DecidableEq ι] in
theorem act_mul (R T:Matrix ι ι F) (X:α→ι→F) (a:α) :
    act (R*T) X a=R *ᵥ act T X a := (mulVec_mulVec _ _ _).symm

end Matrices
end
end CapLattice101

