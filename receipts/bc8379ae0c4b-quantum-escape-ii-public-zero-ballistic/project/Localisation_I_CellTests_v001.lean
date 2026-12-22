module
public import Localisation_I_CellAction_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

open scoped Classical
open Function
variable {d : Spec}
def maskV (i : Index d) (A : Set (World d)) (ω : World d) (x : Vec d) : Vec d :=
  ⟨fun k => if env (k-i) ω ∈ A then x k else 0,
    (lp.memℓp x).mono' fun k => by split <;> simp⟩

def mask (i : Index d) (A : Set (World d)) : Field d := fun ω =>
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

theorem mask_at (i : Index d) (A : Set (World d)) (ω : World d) (x : Vec d)
    (k : Index d) : mask i A ω x k = if env (k-i) ω ∈ A then x k else 0 := rfl

def eventF (i : Index d) (A : Set (World d)) : BF d :=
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

theorem event_at (i : Index d) {A : Set (World d)} (ha : MeasurableSet A) :
    (eventF i A).val = mask i A := by simp only [eventF,dite_eq_left ha]

theorem mask_site (i : Index d) (A : Set (World d)) (ω : World d) :
    mask i A ω (site i) = if ω ∈ A then site i else 0 := by
  apply lp.ext; funext k
  rw [mask_at]
  by_cases e : k = i
  · subst k; rw [sub_self,env_zero]; split <;> rfl
  · by_cases h : ω ∈ A <;> simp [h,site,lp.single_apply_ne _ _ _ e]

theorem mask_pos (i : Index d) (A : Set (World d)) (ω : World d) (x : Vec d) :
    inner ℝ x (mask i A ω x) = ‖mask i A ω x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro k; rw [mask_at]
  split <;> simp

theorem mask_one (i : Index d) (ω : World d) (x : Vec d) : mask i univ ω x = x := by
  apply lp.ext; funext k; simp [mask_at]

theorem event_empty (i : Index d) : eventF i ∅ = 0 := by
  apply Subtype.ext; rw [event_at i MeasurableSet.empty]
  funext ω; ext x : 1; apply lp.ext; funext k
  simp [mask_at]

theorem event_compl (i : Index d) (A : Set (World d)) (ha : MeasurableSet A) :
    eventF i A + eventF i Aᶜ = eventF i univ := by
  apply Subtype.ext
  change (eventF i A).val + (eventF i Aᶜ).val = _
  rw [event_at i ha,event_at i ha.compl,event_at i MeasurableSet.univ]
  funext ω; ext x : 1; apply lp.ext; funext k
  change mask i A ω x k + mask i Aᶜ ω x k = _
  rw [mask_at,mask_at,mask_one]; by_cases h : env (k-i) ω ∈ A <;> simp [h]

theorem event_fin (i : Index d) (s : Finset ℕ) (D : ℕ → Set (World d))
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

theorem state_inner (x y : Vec d) : ⟪x,y⟫ = RCLike.re (inner ℂ x y) := by
  linarith only [norm_add_sq_real x y,norm_add_sq (𝕜 := ℂ) x y]

theorem alpha_eval (c t : ℝ) (A : BF d) (ω : World d) (x : Vec d) :
    ⟪x,(turn c t A).val ω x⟫ =
      ⟪(flow c ω).U t x,A.val ω ((flow c ω).U t x)⟫ := by
  let F := flow c ω
  change ⟪x,F.U (-t) (A.val ω (F.U t x))⟫ = _
  rw [state_inner,state_inner,← F.ip t x (F.U (-t) _),(group c ω).cancel]

theorem event_one (c t : ℝ) (i : Index d) : turn c t (eventF i univ) = eventF i univ := by
  apply Subtype.ext; funext ω; ext x : 1
  let F := flow c ω
  change F.U (-t) ((eventF i univ).val ω (F.U t x)) = (eventF i univ).val ω x
  rw [event_at i MeasurableSet.univ,mask_one,mask_one,group c ω,neg_add_cancel,F.init]

def gram (A : BF d) : BF d :=
  ⟨prodF (adjF A.val) A.val, (goodF A).adj.prod (goodF A)⟩

theorem gram_diag (A : BF d) (ω : World d) (x : Vec d) :
    ⟪x,(gram A).val ω x⟫ = ‖A.val ω x‖^2 := by
  change ⟪x,ContinuousLinearMap.adjoint (A.val ω) (A.val ω x)⟫ = _
  rw [state_inner,ContinuousLinearMap.adjoint_inner_right,← state_inner,real_inner_self_eq_norm_sq]

variable (μ : Ensemble d)
theorem ensHt_site (i : Index d) (A B : BF d) : ⟪ensEmbed μ A,ensEmbed μ B⟫ =
    ∫ ω, ⟪A.val ω (site i),B.val ω (site i)⟫ ∂μ.P := by
  rw [ensHt_inner,← (μ.inv i).integral_comp (env i).measurableEmbedding]
  have hi : tr i (site i) = site 0 := by simpa using tr_site i 0
  apply integral_congr_ae
  filter_upwards with ω
  rw [← hi,(goodF A).cov,(goodF B).cov,state_inner,state_inner]
  exact congrArg _ (permuteIP _ _ _)

theorem ensEvent_test (i : Index d) {A : Set (World d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪ensEmbed μ (eventF i A),ensEmbed μ B⟫ =
      ∫ ω in A, ⟪site i,B.val ω (site i)⟫ ∂μ.P := by
  rw [ensHt_site μ i,← integral_indicator ha]
  apply integral_congr_ae; filter_upwards with ω
  rw [event_at i ha,mask_site]; by_cases h : ω ∈ A <;> simp [h]

def ensTests (c : ℝ) (j : Fin d.dim) (i : Index d) : Indicators (μ.P) (ensModelAction μ c j) where
  p A := ensEmbed μ (eventF i A)
  empty := by rw [event_empty,map_zero]
  one t := by
    change ensHeisIso μ c t _ = _
    rw [ensHeis_on,event_one]
  comp A ha := by rw [← map_add,event_compl i A ha]
  finite s D m dis := by rw [event_fin i s D m dis,map_sum]
  mass A ha := by
    rw [ensEvent_test μ i ha,event_at i MeasurableSet.univ]
    simp only [mask_one,real_inner_self_eq_norm_sq,site,lp.norm_single (p := 2) (by simp),norm_one,one_pow,
      setIntegral_const,smul_eq_mul,mul_one]
  pos A B ha hb t := by
    change 0 ≤ ⟪ensHeisIso μ c t _,_⟫
    rw [ensHeis_on,real_inner_comm,ensEvent_test μ i hb]
    apply integral_nonneg; intro ω; dsimp only [Pi.zero_apply]
    rw [alpha_eval,event_at i ha,mask_pos]
    exact sq_nonneg _

theorem ensGram_pair (c : ℝ) (j : Fin d.dim) (i : Index d) (s : ℝ)
    {A : Set (World d)} (ha : MeasurableSet A) (B : BF d) :
    ⟪(ensModelAction μ c j).T (-s) ((ensTests μ c j i).p A), ensEmbed μ (gram B)⟫ =
      ∫ ω in A, ‖B.val ω ((flow c ω).U s (site i))‖^2 ∂μ.P := by
  let a := ensModelAction μ c j
  rw [← a.ip s,a.mul,add_neg_cancel,a.zero]
  change ⟪ensEmbed μ (eventF i A),ensHeisIso μ c s (ensEmbed μ (gram B))⟫ = _
  rw [ensHeis_on,ensEvent_test μ i ha]
  simp only [alpha_eval,gram_diag]


#print axioms ensGram_pair
end Ballistic.Cell
