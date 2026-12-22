module
public import Localisation_I_Action_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

open scoped Classical
open Function
variable {d : ℕ}
def maskV (i : Lattice d) (A : Set (Config d)) (ω : Config d) (x : State d) : State d :=
  ⟨fun k => if env (k-i) ω ∈ A then x k else 0,
    (lp.memℓp x).mono' fun k => by split <;> simp⟩

def mask (i : Lattice d) (A : Set (Config d)) : Field d := fun ω =>
  LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := maskV i A ω
      map_add' := fun x y => by
        apply lp.ext; funext k
        change (if env (k-i) ω ∈ A then x k + y k else 0) =
          (if env (k-i) ω ∈ A then x k else 0) + (if env (k-i) ω ∈ A then y k else 0)
        split <;> simp
      map_smul' := fun z x => by
        apply lp.ext; funext k
        change (if env (k-i) ω ∈ A then z * x k else 0) =
          z * (if env (k-i) ω ∈ A then x k else 0)
        split <;> simp } 1 (by
          intro x
          change ‖maskV i A ω x‖ ≤ 1 * ‖x‖
          rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
          refine hasSum_le ?_ (hasSquares (maskV i A ω x)) (hasSquares x)
          intro k
          change ‖if env (k-i) ω ∈ A then x k else 0‖^2 ≤ ‖x k‖^2
          split <;> simp)

theorem mask_at (i : Lattice d) (A : Set (Config d)) (ω : Config d) (x : State d)
    (k : Lattice d) : mask i A ω x k = if env (k-i) ω ∈ A then x k else 0 := rfl

def eventF (i : Lattice d) (A : Set (Config d)) : BF d :=
  if ha : MeasurableSet A then
    ⟨mask i A,show Reg _ from by
      refine ⟨?_,?_,1,fun ω => ?_⟩
      · intro a ω x; apply lp.ext; funext k
        rw [tr_at,mask_at,mask_at,tr_at,env_add,sub_add_eq_add_sub]
      · intro x; apply meas_state; intro k
        simp only [mask_at]
        exact Measurable.ite ((env (k-i)).measurable ha) measurable_const measurable_const
      · exact LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  else 0

theorem event_at (i : Lattice d) {A : Set (Config d)} (ha : MeasurableSet A) :
    (eventF i A).val = mask i A := by simp only [eventF,dite_eq_left ha]

theorem mask_site (i : Lattice d) (A : Set (Config d)) (ω : Config d) :
    mask i A ω (site i) = if ω ∈ A then site i else 0 := by
  apply lp.ext; funext k
  rw [mask_at]
  by_cases e : k = i
  · subst k; rw [sub_self,env_zero]; split <;> rfl
  · by_cases h : ω ∈ A <;> simp [h,site,lp.single_apply_ne _ _ _ e]

theorem mask_pos (i : Lattice d) (A : Set (Config d)) (ω : Config d) (x : State d) :
    inner ℝ x (mask i A ω x) = ‖mask i A ω x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro k; rw [mask_at]
  split <;> simp

theorem mask_one (i : Lattice d) (ω : Config d) (x : State d) : mask i univ ω x = x := by
  apply lp.ext; funext k; simp [mask_at]

theorem event_empty (i : Lattice d) : eventF i ∅ = 0 := by
  apply Subtype.ext; rw [event_at i MeasurableSet.empty]
  funext ω; ext x : 1; apply lp.ext; funext k
  simp [mask_at]

theorem event_compl (i : Lattice d) (A : Set (Config d)) (ha : MeasurableSet A) :
    eventF i A + eventF i Aᶜ = eventF i univ := by
  apply Subtype.ext
  change (eventF i A).val + (eventF i Aᶜ).val = _
  rw [event_at i ha,event_at i ha.compl,event_at i MeasurableSet.univ]
  funext ω; ext x : 1; apply lp.ext; funext k
  change mask i A ω x k + mask i Aᶜ ω x k = _
  rw [mask_at,mask_at,mask_one]; by_cases h : env (k-i) ω ∈ A <;> simp [h]

theorem event_fin (i : Lattice d) (s : Finset ℕ) (D : ℕ → Set (Config d))
    (m : ∀ n, MeasurableSet (D n)) (dis : Pairwise (Disjoint on D)) :
    eventF i (⋃ n ∈ s, D n) = ∑ n ∈ s, eventF i (D n) := by
  apply Subtype.ext
  rw [event_at i (MeasurableSet.biUnion (Set.to_countable _) (fun n _ => m n))]
  change _ = (regular d).subtype (∑ n ∈ s, eventF i (D n))
  rw [map_sum]
  funext ω; ext x : 1; apply lp.ext; funext k
  simp only [Finset.sum_apply,FunLike.coe_sum,Submodule.subtype_apply,event_at i (m _),mask_at]
  split
  · next h =>
      obtain ⟨n,hn,hmem⟩ := Set.mem_iUnion₂.mp h
      rw [Finset.sum_eq_single_of_mem n hn,ite_eq_left hmem]
      intro l _ hl
      exact ite_eq_right fun h' => Set.disjoint_left.mp (dis hl) h' hmem
  · next h =>
      symm; apply Finset.sum_eq_zero; intro n hn
      exact ite_eq_right fun h' => h (Set.mem_iUnion₂.mpr ⟨n,hn,h'⟩)

#print axioms event_fin
end Ballistic
