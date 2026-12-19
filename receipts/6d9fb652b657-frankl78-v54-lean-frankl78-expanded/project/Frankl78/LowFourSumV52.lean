import Frankl78.LowFourFibreV52

namespace Frankl78.Low52
variable {α : Type*} [DecidableEq α] {F : Family α} {V : Finset α}
set_option maxHeartbeats 3500000

def credit (C : Finset α) (z y : α) (O : Finset α) :=
  if z∈O then 1 else if (O∩C).card=1 then (if y∈O then 1 else 0) else 3

def broad (C : Finset α) (z : α) (I : Family α) :=
  I.filter (fun O=>z∉O ∧ (O∩C).card≠1)

theorem four_upper (R : Root F) (hd : V.card=4) (hz : 3≤(block F V).card)
    (C : Finset α) (z y : α)
    (ho : ∀ O∈F.image (fun A=>A \ V), z∉O → (O∩C).card=1 → y∉O → O.card≤2) :
    6*F.card + 9*(broad C z (F.image (fun A=>A \ V))).card ≤
      12*R.k + (∑ A∈F,credit C z y (A \ V)) := by
  obtain ⟨hdF,T,hT,htV,ht3⟩ := four_block R hd hz
  let proj := fun A : Finset α => A \ V
  let trace := fun A : Finset α => A ∩ V
  let I := F.image proj
  have hproj : ∀ A ∈ F, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O∈I,(∑ _A∈F.filter (fun A=>proj A=O),(6:ℕ)) +
      9*(if z∉O ∧ (O∩C).card≠1 then 1 else 0) ≤
      (∑ A∈F.filter (fun A=>proj A=O), (3*(trace A).card + credit C z y (proj A))) := by
    intro O hO
    let J := F.filter (fun A=>proj A=O)
    let K := J.image trace
    have hi : Set.InjOn trace (↑J : Set (Finset α)) := by
      intro A ha B hb he
      have h : A \ V = B \ V :=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      calc
        A = (A \ V) ∪ trace A := (Finset.sdiff_union_inter _ _).symm
        _ = (B \ V) ∪ trace B := by rw [h,he]
        _ = B := Finset.sdiff_union_inter _ _
    have hu : UC K := by
      intro X hx Y hy
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨A ∪ B,Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa B hfb,?_⟩,Finset.union_inter_distrib_right _ _ _⟩
      unfold proj at hoa hob ⊢
      rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
    have hs : ∀ X ∈ K, X ⊆ V := by
      intro X hx
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.inter_subset_right
    have hjoin : ∀ A ∈ J, ∀ X ∈ F, X ⊆ V → trace A ∪ X ∈ K := by
      intro A ha X hx hxd
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨A ∪ X, Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa X hx,?_⟩,?_⟩
      · unfold proj at hoa ⊢
        rw [Finset.union_sdiff_distrib,hoa,Finset.sdiff_eq_empty_iff_subset.mpr hxd]
        simp
      · unfold trace
        rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hxd]
    have top : V ∈ K := by
      obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
      have h := hjoin A (Finset.mem_filter.mpr ⟨hf,he⟩) V hdF (Finset.Subset.refl _)
      rwa [Finset.union_eq_right.mpr (show trace A ⊆ V from Finset.inter_subset_right)] at h
    have he : ∅∈K → 1≤(crownTriplesV22 K).card := by
      intro he
      obtain ⟨A,ha,he⟩ := Finset.mem_image.mp he
      have hh := hjoin A ha T hT htV
      rw [he,Finset.empty_union] at hh
      exact Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨hh,ht3⟩⟩
    have ha : z∉O → (O∩C).card=1 → y∉O → ∅∉K := by
      intro h1 h2 h3 hem
      obtain ⟨A,hA,e⟩ := Finset.mem_image.mp hem
      obtain ⟨hA,heq⟩ := Finset.mem_filter.mp hA
      have hAO : A=O := by
        calc
          A = proj A ∪ trace A := (Finset.sdiff_union_inter _ _).symm
          _ = O := by rw [heq,e,Finset.union_empty]
      subst A
      have hn : O≠∅ := by intro h;rw [h] at h2;simp at h2
      have := root_nonempty_rank_three R hA hn
      have := ho O hO h1 h2 h3
      omega
    have hb := four_balance hd hu hs top he
    obtain ⟨hb1,hb2,hb3⟩ := hb
    have hb2' : z∉O → (O∩C).card=1 → y∉O → 2*K.card≤crownRankSum K :=
      fun h1 h2 h3=>hb2 (ha h1 h2 h3)
    unfold crownRankSum K at hb1 hb2' hb3
    rw [Finset.card_image_of_injOn hi, Finset.sum_image hi] at hb1 hb2' hb3
    have hc : (∑ A∈J,credit C z y (proj A))=J.card*credit C z y O := by
      exact Finset.sum_const_nat (m:=credit C z y O) (fun A h=>by rw [(Finset.mem_filter.mp h).2])
    change (∑ _A∈J,(6:ℕ))+_ ≤ ∑ A∈J, (3*(trace A).card + credit C z y (proj A))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,hc,←Finset.mul_sum]
    by_cases h1 : z∈O
    · simp only [credit,h1,not_true_eq_false,false_and,if_false,if_true,mul_one]
      omega
    by_cases h2 : (O∩C).card=1
    · by_cases h3 : y∈O
      · simp only [credit,h1,h2,h3,ne_eq,not_true_eq_false,and_false,if_false,if_true,mul_one]
        omega
      have := hb2' h1 h2 h3
      simp only [credit,h1,h2,h3,ne_eq,not_true_eq_false,and_false,if_false,if_true,mul_zero]
      omega
    simp only [credit,h1,h2,ne_eq,not_false_eq_true,and_self,if_true,if_false,mul_one]
    omega
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_fiberwise_of_maps_to hproj,
    Finset.sum_const_nat (m:=6) (fun _ _=>rfl),←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
    Finset.sum_add_distrib,←Finset.mul_sum] at hall
  have hcap : (∑ A∈F,(trace A).card)≤V.card*R.k := Low51.budget_sum (J:=V) (fun _ _=>root_cap R _)
  rw [hd] at hcap
  unfold broad
  unfold I proj at hall
  omega
end Frankl78.Low52
