import CapAuxTest101
namespace CapAuxSpec101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxGerm101 CapAuxEmbed101 CapAuxSmall101 CapAuxTrace101 CapAuxBudget101 CapAuxTest101
open Finset CapVal101
set_option maxHeartbeats 1500000
variable {β:Type} [Fintype β] {K:IntermediateField RF AC} [FiniteDimensional RF K]

theorem along (S:ℕ→Finset AC) (M:ℕ→ℕ) (u:ℕ→β→AC)
    (h:∀j,∀x∈S j,Safe K (M j) x) (n:ℕ) :
    ∃C:ℕ,∀ᶠj in U,∃w:β→AC,(∀i,Safe K (C*M j) (w i)) ∧ Faithful (S j) (u j) w n := by
  let ss := ⋃ j:ℕ,(S j:Set AC)
  have ct : ss.Countable := Set.countable_iUnion (fun j=>(S j).countable_toSet)
  let F := Subfield.closure ss
  have : Countable F := closure_count ct
  let t (i:β) : G := (fun j=>u j i)
  obtain ⟨H,ht⟩ := embed_finite K M F (univ.image t)
  have mm (i:β) := ht (t i) (mem_image_of_mem t (mem_univ _))
  let a (i:β) : H.T := ⟨t i,mm i⟩
  choose w ew using fun i=>rep (H.φ (a i):G)
  have hp (x:ℕ→AC) (hx:∀ᶠ j in U,x j∈S j) :
      (x:G)∈small K M ∧ (x:G)∈visible F := by
    refine ⟨(coe_iff K M x).mpr ⟨1,?_⟩,x,rfl,?_⟩
    · exact hx.mono fun j hj=>by rw [one_mul];exact h j _ hj
    · exact hx.mono fun j hj=>Subfield.subset_closure (Set.mem_iUnion.mpr ⟨j,hj⟩)
  let W (j:ℕ) (i:β) := w i j
  have hu (i:β) : matchG H (t i) ((fun j=>W j i):G) := ⟨a i,rfl,(ew i).symm⟩
  have hw := eventually_faithful (u:=u) (w:=W) hp hu n
  have hc (i:β) : ∃c:ℕ,∀ᶠ j in U,Safe K (c*M j) (w i j) :=
    (coe_iff K M _).mp (by rw [ew]; exact (H.φ (a i)).2)
  choose c hc using hc
  let C := ∑i,c i
  have hl : ∀ᶠ j in U,∀i,Safe K (c i*M j) (w i j) := eventually_all.mpr hc
  refine ⟨C,?_⟩
  filter_upwards [hw,hl] with j hj hl
  refine ⟨W j,fun i=>(hl i).mono (Nat.mul_le_mul_right _ ?_),hj⟩
  exact single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) (mem_univ _)

theorem replace (K:IntermediateField RF AC) [FiniteDimensional RF K] (β:Type)
    [Fintype β] (n:ℕ) :
    ∃C:ℕ,∀M:ℕ,∀S:Finset AC,∀u:β→AC,(∀x∈S,Safe K M x) →
      ∃w:β→AC,(∀i,Safe K (C*M) (w i)) ∧ Faithful S u w n := by
  by_contra! bad
  choose M S u h fail using bad
  obtain ⟨C,hC⟩ := along S M u h n
  obtain ⟨j,hj,w,hw,hf⟩ := ((Eventually.filter_mono large (eventually_ge_atTop C)).and hC).exists
  exact fail j w (fun i=>(hw i).mono (Nat.mul_le_mul_right _ hj)) hf

structure Result (K:IntermediateField RF AC) [FiniteDimensional RF K] (C M:ℕ)
    (S:Finset K) (u:β→K) (n:ℕ) where
  L : IntermediateField RF AC
  finite : FiniteDimensional RF L
  ext : K≤L
  c : ℕ
  pos : 0<c
  eqn : ∀x:K, CapAuxScale101.fac K * sizeH (ffDiv L) (IntermediateField.inclusion ext x) =
      c * sizeH (ffDiv K) x
  w : β→L
  low : ∀i,CapAuxScale101.fac K * sizeH (ffDiv L) (w i)≤ c*(C*M)
  good : Faithful (S.image Subtype.val) (fun i=>(u i:AC)) (fun i=>(w i:AC)) n

theorem specialize (K:IntermediateField RF AC) [FiniteDimensional RF K] (β:Type)
    [Fintype β] (n:ℕ) :
    ∃C:ℕ,∀M:ℕ,∀S:Finset K,∀u:β→K,(∀x∈S,sizeH (ffDiv K) x≤M) →
      Nonempty (Result K C M S u n) := by
  obtain ⟨C,hC⟩ := replace K β n
  refine ⟨C,?_⟩
  intro M S u h
  have hs (x:AC) (hx:x∈S.image Subtype.val) : Safe K M x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact of_base a (h a ha)
  obtain ⟨w,hw,hf⟩ := hC M _ (fun i=>(u i:AC)) hs
  have h : ∀ᶠ s in (atTop:Filter (Finset AC)), ∀i,∃hx:w i∈(layer K s).L,
      fee K s (w i) hx≤ (layer K s).c*(C*M) := eventually_all.mpr hw
  obtain ⟨s,he⟩ := h.exists
  choose hx hy using he
  exact ⟨⟨_,(layer K s).finite,(layer K s).ext,_,(layer K s).pos,(layer K s).eqn,
    fun i=>⟨w i,hx i⟩,hy,hf⟩⟩


end
end CapAuxSpec101
#print axioms CapAuxSpec101.along
#print axioms CapAuxSpec101.replace
#print axioms CapAuxSpec101.specialize
