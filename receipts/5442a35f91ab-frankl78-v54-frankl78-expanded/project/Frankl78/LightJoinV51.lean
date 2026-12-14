import Frankl78.LightTraceV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

theorem light_join (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hu : UC A) (h0 : ∅∈A)
    (hp : 3*t < (properUnselected A J Q).card)
    (hwide : ((singles A J).card+5)*t < 2*(properUnselected A J Q).card)
    (hj : 4≤J.card) :
    let P := properUnselected A J Q
    let S := singles A J
    S.card.choose 2 + S.card*(light P J S).card ≤ (innerRich P J S).card := by
  intro P S
  let B := S.powersetCard 2
  let D := light P J S
  let K := innerRich P J S
  have hsub : B ⊆ K := by
    intro T ht
    have h := pure_rich (pure_pairs hu h0 hQ hb hp) (by decide) ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_filter.mpr ⟨h,?_⟩
    rw [Finset.inter_eq_left.mpr hs]
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  have hproj : ∀ x∈S, ∀ T∈D, (insert x T) ∩ S={x} ∧ (insert x T)\S=T := by
    intro x hx T ht
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hdis : Disjoint T S := Finset.disjoint_iff_inter_eq_empty.mpr he
    constructor <;> ext i <;> by_cases hi : i=x
    · subst i; simp [hx]
    · by_cases his : i∈S
      · simp [his,hi,show i∉T from fun h=>Finset.disjoint_left.mp hdis h his]
      · simp [his,hi]
    · subst i; simp [hx,show x∉T from fun h=>Finset.disjoint_left.mp hdis h hx]
    · by_cases his : i∈S
      · simp [his,hi,show i∉T from fun h=>Finset.disjoint_left.mp hdis h his]
      · simp [his,hi]
  have hcount : (S ×ˢ D).card ≤ (K\B).card := by
    apply Finset.card_le_card_of_injOn (fun p : α × Finset α=>insert p.1 p.2)
    · rintro ⟨x,T⟩ h
      obtain ⟨hx,ht⟩ := Finset.mem_product.mp h
      change x∈S at hx
      change T∈D at ht
      obtain ⟨ht',hc⟩ := Finset.mem_filter.mp ht
      obtain ⟨ho,he⟩ := Finset.mem_filter.mp ht'
      have hn : x∉T := fun h=>Finset.disjoint_left.mp
        (Finset.disjoint_iff_inter_eq_empty.mpr he) h hx
      have h3 : (insert x T).card=3 := by rw [Finset.card_insert_of_not_mem hn,hc]
      have hocc : T ∈ occupied A J := by
        obtain ⟨T',ht',he'⟩ := Finset.mem_image.mp ho
        exact Finset.mem_image.mpr ⟨T',(proper_mem_v17 ht').1,he'⟩
      have hh := occthree hQ hb hwide hj (occ_insert hu hx hocc) h3
      have h1 := (hproj x hx T ht).1
      change insert x T∈K\B
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hh,by rw [h3,h1];simp⟩,by rw [h1];simp⟩,?_⟩
      intro hq
      have := (Finset.mem_powersetCard.mp hq).2
      omega
    · rintro ⟨x,T⟩ h₁ ⟨y,U⟩ h₂ he
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
      obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
      obtain ⟨h1,h2⟩ := hproj x ha T hb
      obtain ⟨h3,h4⟩ := hproj y hc U hd
      change insert x T = insert y U at he
      rw [he] at h1 h2
      exact Prod.ext (Finset.singleton_injective (h1.symm.trans h3)) (h2.symm.trans h4)
  have he := Finset.card_sdiff_add_card_eq_card hsub
  have hB : B.card = S.card.choose 2 := Finset.card_powersetCard _ _
  rw [Finset.card_product] at hcount
  change S.card.choose 2 + S.card*D.card ≤ K.card
  omega

end Frankl78.Low51
