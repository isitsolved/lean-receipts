import Frankl78.CrownTail

/-! Improved ordered-pair bounds when each four-element set contains at
most two triples. Count incidences between triples and four-element sets
inside a fixed union, then encode each ordered pair by its first member
and its intersection. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem triple_four_incidence_v49
    (hfc : ∀ D : Finset α, D.card=4 → ((crownTriplesV22 F).filter (fun A => A ⊆ D)).card ≤ 2)
    (A : Finset α) :
    ((crownTriplesV22 F).filter (fun T => T ⊆ A)).card * (A.card-3) ≤
      A.card.choose 4 * 2 := by
  classical
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ A)
  let H := A.powersetCard 4
  have hlo : ∀ T∈C, A.card-3 ≤ ∑ D∈H, (if T ⊆ D then 1 else 0 : ℕ) := by
    intro T hT
    obtain ⟨ht,hsub⟩ := Finset.mem_filter.mp hT
    have h3 : T.card=3 := (Finset.mem_filter.mp ht).2
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    rw [show A.card-3=(A \ T).card by omega]
    apply Finset.card_le_card_of_injOn (fun x => insert x T)
    · intro x hx
      obtain ⟨hxa,hxt⟩ := Finset.mem_sdiff.mp hx
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hxa hsub,
        by rw [Finset.card_insert_of_not_mem hxt, h3]⟩, Finset.subset_insert _ _⟩
    · intro x hx y _ he
      change insert x T = insert y T at he
      have h : x ∈ insert y T := he ▸ Finset.mem_insert_self x T
      exact (Finset.mem_insert.mp h).resolve_right (Finset.mem_sdiff.mp hx).2
  have hhi : ∀ D∈H, (∑ T∈C, (if T ⊆ D then 1 else 0 : ℕ)) ≤ 2 := by
    intro D hD
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    apply le_trans _ (hfc D (Finset.mem_powersetCard.mp hD).2)
    apply Finset.card_le_card
    intro T hT
    obtain ⟨ht,hsub⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hsub⟩
  have h := Finset.sum_le_sum hlo
  rw [Finset.sum_comm] at h
  have h' := le_trans h (Finset.sum_le_sum hhi)
  simpa [H,C,Finset.card_powersetCard] using h'

theorem triple_union_bound_v49
    (hfc : ∀ D : Finset α, D.card=4 → ((crownTriplesV22 F).filter (fun A => A ⊆ D)).card ≤ 2)
    (R : Finset α) :
    (crownTripleBlockV22 F R).card ≤ (if R.card=4 then 2 else if 5≤R.card then 15 else 0) := by
  classical
  let S := crownTripleBlockV22 F R
  let C := (crownTriplesV22 F).filter (fun A => A ⊆ R)
  have hrowC (p : Finset α × Finset α) (hp : p∈S) : p.1 ∈ C ∧ p.2 ∈ C := by
    obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    exact ⟨Finset.mem_filter.mpr ⟨ha,by rw [←hu]; exact Finset.subset_union_left⟩,
      Finset.mem_filter.mpr ⟨hb,by rw [←hu]; exact Finset.subset_union_right⟩⟩
  by_cases h4 : R.card=4
  · rw [if_pos h4]
    have hC : C.card ≤ 2 := hfc R h4
    have hT : crownTriplesV22 C = C := by
      ext A
      exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr
        ⟨h,(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩⟩
    have hsub : S ⊆ crownOrderedPairsV22 C := by
      intro p hp
      apply Finset.mem_filter.mpr
      rw [hT]
      exact ⟨Finset.mem_product.mpr (hrowC p hp),
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
    have hc := Finset.card_le_card hsub
    have he := crown_ordered_pair_count_v22 C
    rw [hT] at he
    have hsq := Nat.mul_le_mul_right C.card hC
    rw [←pow_two] at hsq
    change S.card ≤ 2
    omega
  rw [if_neg h4]
  by_cases hs : S.Nonempty
  · have hrow (p : Finset α × Finset α) (hp : p∈S) :
        p.1.card=3 ∧ p.2.card=3 ∧ p.1≠p.2 ∧ p.1∪p.2=R := by
      have ht := Finset.mem_filter.mp hp
      have ht' := Finset.mem_filter.mp ht.1
      have ht'' := Finset.mem_product.mp ht'.1
      exact ⟨(Finset.mem_filter.mp ht''.1).2,(Finset.mem_filter.mp ht''.2).2,ht'.2,ht.2⟩
    obtain ⟨p,hp⟩ := hs
    obtain ⟨ha,hb,hne,hu⟩ := hrow p hp
    have hlo : 4≤R.card := by
      have hA : p.1⊆R := by rw [←hu]; exact Finset.subset_union_left
      have hB : p.2⊆R := by rw [←hu]; exact Finset.subset_union_right
      have hc := Finset.card_le_card hA
      apply Classical.byContradiction; intro hn
      have heA := Finset.eq_of_subset_of_card_le hA (by omega)
      have heB := Finset.eq_of_subset_of_card_le hB (by omega)
      exact hne (heA.trans heB.symm)
    have hhi : R.card≤6 := by
      have hc := Finset.card_union_add_card_inter p.1 p.2
      rw [hu] at hc
      omega
    let f : Finset α → Finset (Finset α × Finset α) :=
      fun A=>(A.powersetCard (6-R.card)).image (fun I=>(A,I))
    have hfd : ∀ A∈C,∀ B∈C,A≠B→Disjoint (f A) (f B) := by
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨I,hI,hx'⟩ := Finset.mem_image.mp hx
      obtain ⟨J,hJ,hy'⟩ := Finset.mem_image.mp hy
      exact hne (congrArg Prod.fst (hx'.trans hy'.symm))
    have hfcard : ∀ A∈C,(f A).card=Nat.choose 3 (6-R.card) := by
      intro A hA
      have hac := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      unfold f
      rw [Finset.card_image_of_injOn (by
        intro I hI J hJ he
        exact congrArg Prod.snd he),Finset.card_powersetCard,hac]
    let U := C.biUnion f
    have hU : U.card=C.card * Nat.choose 3 (6-R.card) := by
      unfold U; rw [crown_disjoint_blocks_v22 C f hfd]
      calc
        (∑ A∈C,(f A).card) = ∑ _A∈C,Nat.choose 3 (6-R.card) := Finset.sum_congr rfl hfcard
        _ = _ := by simp [Nat.mul_comm]
    let g : Finset α × Finset α → Finset α × Finset α := fun p=>(p.1,p.1∩p.2)
    have hmap : ∀ p∈S,g p∈U := by
      intro p hp
      obtain ⟨ha,hb,hne,hu⟩ := hrow p hp
      have hI := Finset.card_union_add_card_inter p.1 p.2
      rw [hu] at hI
      apply Finset.mem_biUnion.mpr
      refine ⟨p.1,(hrowC p hp).1,?_⟩
      · exact Finset.mem_image.mpr ⟨p.1∩p.2,Finset.mem_powersetCard.mpr
          ⟨Finset.inter_subset_left,by omega⟩,rfl⟩
    have hinj : Set.InjOn g (↑S : Set (Finset α × Finset α)) := by
      intro p hp q hq he
      have ha : p.1=q.1 := by have hh := congrArg Prod.fst he; exact hh
      have hi : p.1∩p.2=q.1∩q.2 := congrArg Prod.snd he
      have hpU := (hrow p hp).2.2.2
      have hqU := (hrow q hq).2.2.2
      apply Prod.ext ha
      ext x
      have hUeq : p.1∪p.2=q.1∪q.2 := hpU.trans hqU.symm
      have hUmem := congrArg (fun A : Finset α=>x∈A) hUeq
      have hImem := congrArg (fun A : Finset α=>x∈A) hi
      rw [←ha] at hUmem hImem
      simp only [Finset.mem_union,Finset.mem_inter] at hUmem hImem
      tauto
    have hc := Finset.card_le_card_of_injOn g hmap hinj
    rw [hU] at hc
    rw [if_pos (show 5≤R.card by omega)]
    change S.card ≤ 15
    have hi : C.card * (R.card-3) ≤ R.card.choose 4 * 2 := triple_four_incidence_v49 hfc R
    have hr : R.card=5 ∨ R.card=6 := by omega
    rcases hr with hr|hr
    · rw [hr] at hc hi
      change S.card ≤ C.card * 3 at hc
      change C.card * 2 ≤ 10 at hi
      omega
    · rw [hr] at hc hi
      change S.card ≤ C.card * 1 at hc
      change C.card * 3 ≤ 30 at hi
      omega
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card ≤ _
    simp [he]

#print axioms triple_four_incidence_v49
#print axioms triple_union_bound_v49
end Frankl78
