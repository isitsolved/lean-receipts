import CapAuxLink101


namespace Erdos104.FlexSmall
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAuxRoot101 CapAuxBudget101 CapAuxGerm101
open Finset
set_option maxHeartbeats 1400000

variable (K:ℕ→IntermediateField RF AC) [∀ j, FiniteDimensional RF (K j)] (M:ℕ→ℕ)
def Bounded (z:G) := ∃f:ℕ→AC,(f:G)=z ∧ ∃c:ℕ,∀ᶠ j in U,Safe (K j) (c*M j) (f j)

theorem of_const (c:ℂ) : Bounded K M (embed (algebraMap ℂ AC c)) := by
  refine ⟨fun _=>_,rfl,0,Eventually.of_forall fun _=>?_⟩
  rw [zero_mul]
  exact CapAuxBudget101.constant _ _

theorem bounded_zero : Bounded K M 0 := by simpa using of_const K M 0
theorem bounded_one : Bounded K M 1 := by simpa using of_const K M 1

theorem binary (op:AC→AC→AC)
    (hop:∀j x y a b,Safe (K j) a x → Safe (K j) b y → Safe (K j) (a+b) (op x y))
    (f g:ℕ→AC) (hf:Bounded K M f) (hg:Bounded K M g) :
    Bounded K M ((fun j=>op (f j) (g j)):G) := by
  obtain ⟨f',ef,A,hA⟩ := hf
  obtain ⟨g',eg,B,hB⟩ := hg
  refine ⟨_,rfl,A+B,?_⟩
  filter_upwards [Germ.coe_eq.mp ef,Germ.coe_eq.mp eg,hA,hB] with j ej ek hj hk
  rw [←ej,←ek,add_mul]
  exact hop j _ _ _ _ hj hk

def small : Subfield G := by
  have sub {x y:G} (hx:Bounded K M x) (hy:Bounded K M y) : Bounded K M (x-y) := by
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨g,rfl⟩ := rep y
    exact binary K M (·-·) (fun _ _ _ _ _=>Safe.sub) f g hx hy
  have neg {x:G} (hx:Bounded K M x) : Bounded K M (-x) := by
    simpa using sub (bounded_zero K M) hx
  refine {
    carrier:=Bounded K M, zero_mem':=bounded_zero K M, one_mem':=bounded_one K M
    neg_mem':=(fun hx=>neg hx), add_mem':=?_,mul_mem':=?_,inv_mem':=?_}
  · intro x y hx hy
    obtain ⟨f,rfl⟩ := rep x
    obtain ⟨g,rfl⟩ := rep y
    exact binary K M (·*·) (fun _ _ _ _ _=>Safe.mul) f g hx hy
  · intro x y hx hy
    change Bounded K M (x+y)
    simpa using sub hx (neg hy)
  · intro x hx
    obtain ⟨f,rfl⟩ := rep x
    rw [← Germ.coe_inv]
    have := binary K M (·/·) (fun _ _ _ _ _=>Safe.div) (fun _=>1) f (bounded_one K M) hx
    change Bounded K M ((fun j=>(f j)⁻¹):G)
    simpa using this

theorem coe_iff (f:ℕ→AC) :
    (f:G)∈small K M ↔ ∃c:ℕ,∀ᶠj in U,Safe (K j) (c*M j) (f j) := by
  constructor
  · rintro ⟨g,e,c,h⟩
    refine ⟨c,?_⟩
    filter_upwards [Germ.coe_eq.mp e,h] with j ej hj
    exact (ej:g j=f j) ▸ hj
  exact fun h=>⟨f,rfl,h⟩

theorem closed : IsAlgClosed (small K M) := by
  apply CapAuxGerm101.roots
  intro n hn c
  choose f ef using fun i=>rep (c i:G)
  have low (i:ℕ) : ∃b:ℕ,∀ᶠj in U,Safe (K j) (b*M j) (f i j) :=
    (coe_iff K M _).mp (by rw [ef];exact (c i).2)
  choose b hb using low
  choose x hx using fun j => CapAuxRoot101.exists_root hn (fun i=>f i j)
  have bd : (x:G)∈small K M := by
    refine (coe_iff K M x).mpr ⟨∑i∈range n,b i,?_⟩
    have h : ∀ᶠj in U, ∀i∈range n,Safe (K j) (b i*M j) (f i j) :=
      (eventually_all_finset _).mpr (fun i _=>hb i)
    filter_upwards [h] with j hj
    rw [sum_mul]
    exact Safe.root _ _ (hx j) hj
  refine ⟨⟨_,bd⟩,?_⟩
  apply (small K M).subtype.injective
  rw [map_pow,map_sum]
  have he := (root_iff (c:=f) (x:=x) (n:=n)).mpr (Eventually.of_forall hx)
  refine he.trans (sum_congr rfl fun i _=>?_ )
  simp only [map_mul,map_pow,ef]
  rfl


end
end Erdos104.FlexSmall



namespace Erdos104.FlexEmbed
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxRoot101 CapAuxGerm101 CapAuxTrace101 Erdos104.FlexSmall
open IntermediateField
set_option maxHeartbeats 1300000

open CapAuxEmbed101 (augment range_mem)
variable {K:ℕ→IntermediateField RF AC} [∀ j, FiniteDimensional RF (K j)] {M:ℕ→ℕ}
theorem further {T:Type} [Field T] [Algebra T (small K M)] (F:Subfield AC) [Countable F]
    (h:∀x:T,(algebraMap T (small K M) x:G)∈visible F) :
    ∃z:small K M,Transcendental T z := by
  obtain ⟨z,hz⟩ := fresh F
  let x : small K M := ⟨_,of_const K M z⟩
  refine ⟨x,?_⟩
  intro hx
  obtain ⟨n,_,c,eq⟩ := root_of_algebraic hx
  apply hz n (fun i=>(algebraMap T (small K M) (c i):G)) (fun _=>h _)
  have he := congrArg (small K M).subtype eq
  rw [map_pow,map_sum] at he
  simp only [map_mul,map_pow] at he
  exact he

structure Map (K:ℕ→IntermediateField RF AC) [∀ j, FiniteDimensional RF (K j)] (M:ℕ→ℕ)
    (P:G→Prop) where
  T : Subfield G
  φ : T →+* small K M
  support : ∃F:Subfield AC, Countable F ∧ ∀x:T,(φ x:G)∈visible F
  contains : ∀x, P x → x∈T
  fixes : ∀(x:T),P (x:G) → (φ x:G)=(x:G)

variable {P:G→Prop}
theorem grow (H:Map K M P) (x:G) :
    ∃H':Map K M P,H.T≤H'.T ∧ x∈H'.T := by
  obtain ⟨F,ct,hf⟩ := H.support
  let : Algebra H.T (small K M) := H.φ.toAlgebra
  have : IsAlgClosed (small K M) := closed K M
  obtain ⟨ψ⟩ := augment x (further (T:=H.T) (K:=K) (M:=M) F hf)
  let T := IntermediateField.adjoin H.T ({x}:Set G)
  have hψ (z:H.T) : ψ (algebraMap H.T T z)=H.φ z := ψ.commutes z
  let ρ := (small K M).subtype.comp ψ.toRingHom
  obtain ⟨F',ct',incl,hn⟩ := enlarge F (ρ (AdjoinSimple.gen H.T x))
  have sub : H.T≤T.toSubfield := fun a ha=>T.algebraMap_mem (⟨a,ha⟩:H.T)
  have fix (z:T) (hz:P (z:G)) : (ψ z:G)=(z:G) := by
    let u : H.T := ⟨z,H.contains _ hz⟩
    have eq : algebraMap H.T T u = z := rfl
    exact (congrArg (fun y:small K M=>(y:G)) ((congrArg ψ eq.symm).trans (hψ u))).trans (H.fixes u hz)
  refine ⟨⟨T.toSubfield,ψ.toRingHom,⟨F',ct',?_⟩,fun _ ha=>sub (H.contains _ ha),fix⟩,
    sub,mem_adjoin_simple_self H.T x⟩
  apply range_mem x ρ (visible F') hn
  intro z
  change (ψ (algebraMap H.T T z):G)∈visible F'
  rw [hψ]
  exact incl (hf z)

theorem expand (H:Map K M P) (s:Finset G) :
    ∃H':Map K M P,H.T≤H'.T ∧ ∀x∈s,x∈H'.T := by
  induction s using Finset.induction_on with
  | empty => exact ⟨H,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨H',hsub,mem⟩ := ih
    obtain ⟨H'',hi,hm⟩ := grow H' x
    refine ⟨H'',hsub.trans hi,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hm
    · exact hi (mem y hy)

/-- All internal low entries, and any fixed finite number of other germs, admit
one injective field map into low germs fixing every low entry. -/
theorem embed_finite (K:ℕ→IntermediateField RF AC) [∀ j, FiniteDimensional RF (K j)] (M:ℕ→ℕ)
    (F:Subfield AC) [Countable F] (s:Finset G) :
    ∃H:Map K M (fun z=>z∈small K M ∧ z∈visible F),∀x∈s,x∈H.T := by
  let T := small K M ⊓ visible F
  let H : Map K M (fun z=>z∈small K M ∧ z∈visible F) :=
    ⟨T,Subfield.inclusion inf_le_left,⟨F,inferInstance,fun z=>z.2.2⟩,
      fun _ h=>h,fun _ _=>rfl⟩
  obtain ⟨H',_,h⟩ := expand H s
  exact ⟨H',h⟩


end
end Erdos104.FlexEmbed






namespace Erdos104.FlexTest
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxGerm101 Erdos104.FlexEmbed Erdos104.FlexSmall CapAuxTrace101 CapAuxBudget101
set_option maxHeartbeats 1600000
variable {β:Type} {K:ℕ→IntermediateField RF AC} [∀ j, FiniteDimensional RF (K j)] {M:ℕ→ℕ}
  {P:G→Prop} {H:Map K M P}

def matchG (H:Map K M P) (x y:G) := ∃z:H.T,(z:G)=x ∧ (H.φ z:G)=y
theorem matchG.eq (h:matchG H x y) (h':matchG H u v) : x=u ↔ y=v := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨fun e=>by rw [show a=b from Subtype.ext e],fun e=>by rw [H.φ.injective (Subtype.ext e)]⟩

open CapAuxTest101 (Step stage Faithful calc_coe ev_witness)
theorem matchG.step (s:Step) (h:matchG H x y) (h':matchG H u v) :
    matchG H (s.calc x u) (s.calc y v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  refine ⟨s.calc a b,?_,?_⟩
  · cases s <;> rfl
  · cases s <;> simp [Step.calc]

theorem transfer [Finite β] {S:ℕ→Finset AC} {u w:ℕ→β→AC}
    (hs:∀x:ℕ→AC,(∀ᶠj in U,x j∈S j)→P (x:G))
    (hu:∀i,matchG H ((fun j=>u j i):G) ((fun j=>w j i):G))
    (n:ℕ) (x y:ℕ→AC) (h:∀ᶠj in U, stage (S j) (u j) (w j) n (x j) (y j)) :
    matchG H x y := by
  induction n generalizing x y with
  | zero =>
    simp only [stage] at h
    rcases Ultrafilter.eventually_or.mp h with h|h
    · have hp := hs x (h.mono (fun _ h=>h.1))
      exact ⟨⟨x,H.contains _ hp⟩,rfl,(H.fixes _ hp).trans (Germ.coe_eq.mpr (h.mono (fun _ h=>h.2)))⟩
    obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
    have a : ((fun j=>u j i):G)=x := Germ.coe_eq.mpr (hi.mono (fun _ h=>h.1))
    have b : ((fun j=>w j i):G)=y := Germ.coe_eq.mpr (hi.mono (fun _ h=>h.2))
    rw [← a,← b]
    exact hu i
  | succ n ih =>
    simp only [stage] at h
    obtain ⟨s,hs'⟩ := Ultrafilter.eventually_exists_iff.mp h
    obtain ⟨a,ha⟩ := ev_witness hs'
    obtain ⟨b,hb⟩ := ev_witness ha
    obtain ⟨c,hc⟩ := ev_witness hb
    obtain ⟨d,hd⟩ := ev_witness hc
    have ex : s.calc (a:G) (c:G)=x :=
      (calc_coe s a c).trans (Germ.coe_eq.mpr (hd.mono (fun _ h=>h.2.2.1)))
    have ey : s.calc (b:G) (d:G)=y :=
      (calc_coe s b d).trans (Germ.coe_eq.mpr (hd.mono (fun _ h=>h.2.2.2)))
    rw [← ex,← ey]
    exact matchG.step s (ih a b (hd.mono (fun _ h=>h.1))) (ih c d (hd.mono (fun _ h=>h.2.1)))

theorem eventually_faithful [Finite β] {S:ℕ→Finset AC} {u w:ℕ→β→AC}
    (hs:∀x:ℕ→AC,(∀ᶠj in U,x j∈S j)→P (x:G))
    (hu:∀i,matchG H ((fun j=>u j i):G) ((fun j=>w j i):G))
    (n:ℕ) : ∀ᶠj in U,Faithful (S j) (u j) (w j) n := by
  by_contra h
  have hn := Ultrafilter.eventually_not.mpr h
  unfold Faithful at hn
  simp only [not_forall] at hn
  obtain ⟨x,hx⟩ := ev_witness hn
  obtain ⟨y,hy⟩ := ev_witness hx
  obtain ⟨a,ha⟩ := ev_witness hy
  obtain ⟨b,hb⟩ := ev_witness ha
  have he := (transfer hs hu n x y (hb.mono (fun _ h=>h.1))).eq
    (transfer hs hu n a b (hb.mono (fun _ h=>h.2.1)))
  rw [Germ.coe_eq,Germ.coe_eq] at he
  by_cases ht : ∀ᶠj in U,x j=a j
  · obtain ⟨j,h₁,h₂,h₃⟩ := (hb.and (ht.and (he.mp ht))).exists
    exact h₁.2.2 (iff_of_true h₂ h₃)
  · have hv : ¬∀ᶠ j in U,y j=b j := mt he.mpr ht
    obtain ⟨j,h₁,h₂,h₃⟩ :=
      (hb.and ((Ultrafilter.eventually_not.mpr ht).and (Ultrafilter.eventually_not.mpr hv))).exists
    exact h₁.2.2 (iff_of_false h₂ h₃)


end
end Erdos104.FlexTest



namespace Erdos104.FlexSpec
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxGerm101 Erdos104.FlexEmbed Erdos104.FlexSmall CapAuxTrace101 CapAuxBudget101 Erdos104.FlexTest
open Finset CapVal101
open CapAuxTest101 (Faithful)
set_option maxHeartbeats 1500000
variable {β:Type} [Fintype β] {K:ℕ→IntermediateField RF AC} [∀ j, FiniteDimensional RF (K j)]

theorem along (S:ℕ→Finset AC) (M:ℕ→ℕ) (u:ℕ→β→AC)
    (h:∀j,∀x∈S j,Safe (K j) (M j) x) (n:ℕ) :
    ∃C:ℕ,∀ᶠj in U,∃w:β→AC,(∀i,Safe (K j) (C*M j) (w i)) ∧ Faithful (S j) (u j) w n := by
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
  have hc (i:β) : ∃c:ℕ,∀ᶠ j in U,Safe (K j) (c*M j) (w i j) :=
    (coe_iff K M _).mp (by rw [ew]; exact (H.φ (a i)).2)
  choose c hc using hc
  let C := ∑i,c i
  have hl : ∀ᶠ j in U,∀i,Safe (K j) (c i*M j) (w i j) := eventually_all.mpr hc
  refine ⟨C,?_⟩
  filter_upwards [hw,hl] with j hj hl
  refine ⟨W j,fun i=>(hl i).mono (Nat.mul_le_mul_right _ ?_),hj⟩
  exact single_le_sum (f:=c) (fun _ _=>Nat.zero_le _) (mem_univ _)


theorem replace (β:Type) [Fintype β] (n:ℕ) :
    ∃C:ℕ,∀ (L:IntermediateField RF AC) [FiniteDimensional RF L],∀M:ℕ,∀S:Finset AC,∀u:β→AC,(∀x∈S,Safe L M x) →
      ∃w:β→AC,(∀i,Safe L (C*M) (w i)) ∧ Faithful S u w n := by
  by_contra! bad
  choose K finite M S u h fail using bad
  let : ∀ j,FiniteDimensional RF (K j) := finite
  obtain ⟨C,hC⟩ := along (K:=K) S M u h n
  obtain ⟨j,hj,w,hw,hf⟩ := ((Eventually.filter_mono large (eventually_ge_atTop C)).and hC).exists
  exact fail j w (fun i=>(hw i).mono (Nat.mul_le_mul_right _ hj)) hf

end
end Erdos104.FlexSpec


namespace Erdos104.FlexSpec
open Filter Classical
open CapScaleVal101 CapVal101 CapAuxBudget101 CapAuxSpec101
open Finset
noncomputable section

theorem specialize (β:Type) [Fintype β] (n:ℕ) :
    ∃ C:ℕ,∀ (K:IntermediateField RF AC) [FiniteDimensional RF K],
      ∀ M:ℕ,∀ S:Finset K,∀ u:β→K,(∀x∈S,sizeH (ffDiv K) x≤M) →
      Nonempty (Result K C M S u n) := by
  obtain ⟨C,hC⟩ := Erdos104.FlexSpec.replace β n
  refine ⟨C,?_⟩
  intro K hK M S u h
  have hs (x:AC) (hx:x∈S.image Subtype.val) : Safe K M x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact of_base a (h a ha)
  obtain ⟨w,hw,hf⟩ := hC K M _ (fun i=>(u i:AC)) hs
  have h : ∀ᶠ s in (atTop:Filter (Finset AC)), ∀i,∃hx:w i∈(layer K s).L,
      fee K s (w i) hx≤ (layer K s).c*(C*M) := eventually_all.mpr hw
  obtain ⟨s,he⟩ := h.exists
  choose hx hy using he
  exact ⟨⟨_,(layer K s).finite,(layer K s).ext,_,(layer K s).pos,(layer K s).eqn,
    fun i=>⟨w i,hx i⟩,hy,hf⟩⟩

end
end Erdos104.FlexSpec
