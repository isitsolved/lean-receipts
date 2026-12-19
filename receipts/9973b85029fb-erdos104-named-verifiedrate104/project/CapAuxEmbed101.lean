import CapAuxTrace101
import CapAuxSmall101
namespace CapAuxEmbed101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxRoot101 CapAuxGerm101 CapAuxTrace101 CapAuxSmall101
open IntermediateField
set_option maxHeartbeats 1300000

theorem augment {T A B:Type} [Field T] [Field A] [Field B] [Algebra T A] [Algebra T B]
    [IsAlgClosed B] (x:A) (hy:∃y:B,Transcendental T y) :
    Nonempty (T⟮x⟯ →ₐ[T] B) := by
  by_cases h:IsAlgebraic T x
  · have : FiniteDimensional T T⟮x⟯ := adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp h)
    exact ⟨IsAlgClosed.lift⟩
  obtain ⟨y,hy⟩ := hy
  let e := (RatFunc.algEquivOfTranscendental x h).symm.trans
    (RatFunc.algEquivOfTranscendental y hy)
  exact ⟨(T⟮y⟯).val.comp e.toAlgHom⟩

theorem range_mem {T A B:Type} [Field T] [Field A] [Field B] [Algebra T A]
    (x:A) (f:T⟮x⟯→+* B) (S:Subfield B) (hx:f (AdjoinSimple.gen T x)∈S)
    (hT:∀t:T,f (algebraMap T T⟮x⟯ t)∈S) (z:T⟮x⟯) : f z∈S := by
  refine adjoin_induction T (p:=fun a ha => f ⟨a,ha⟩ ∈S) ?_ hT ?_ ?_ ?_ z.2
  · intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact hx
  · intro a b ha hb h₁ h₂
    change f (⟨a,ha⟩+⟨b,hb⟩) ∈ S
    rw [map_add]
    exact S.add_mem h₁ h₂
  · intro a ha h₁
    change f (⟨a,ha⟩⁻¹) ∈ S
    rw [map_inv₀]
    exact S.inv_mem h₁
  · intro a b ha hb h₁ h₂
    change f (⟨a,ha⟩*⟨b,hb⟩) ∈ S
    rw [map_mul]
    exact S.mul_mem h₁ h₂

variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {M:ℕ→ℕ}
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

structure Map (K:IntermediateField RF AC) [FiniteDimensional RF K] (M:ℕ→ℕ)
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
theorem embed_finite (K:IntermediateField RF AC) [FiniteDimensional RF K] (M:ℕ→ℕ)
    (F:Subfield AC) [Countable F] (s:Finset G) :
    ∃H:Map K M (fun z=>z∈small K M ∧ z∈visible F),∀x∈s,x∈H.T := by
  let T := small K M ⊓ visible F
  let H : Map K M (fun z=>z∈small K M ∧ z∈visible F) :=
    ⟨T,Subfield.inclusion inf_le_left,⟨F,inferInstance,fun z=>z.2.2⟩,
      fun _ h=>h,fun _ _=>rfl⟩
  obtain ⟨H',_,h⟩ := expand H s
  exact ⟨H',h⟩


end
end CapAuxEmbed101
#print axioms CapAuxEmbed101.augment
#print axioms CapAuxEmbed101.range_mem
#print axioms CapAuxEmbed101.further
#print axioms CapAuxEmbed101.grow
#print axioms CapAuxEmbed101.embed_finite
