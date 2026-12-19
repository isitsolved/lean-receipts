import Frankl78.CrownTail

/-! Ordered pairs of distinct four-element members, indexed by their union.
Each union allows at most 20, 90, 140 or 70 pairs according to its rank. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

def quadCapV49 (r : ℕ) : ℕ :=
  if r=5 then 20 else if r=6 then 90 else if r=7 then 140 else if r=8 then 70 else 0

def quadRowsV49 (T : Family α) : Family α := T.filter (fun A=>A.card=4)

def quadPairsV49 (T : Family α) : Finset (Finset α × Finset α) :=
  ((quadRowsV49 T).product (quadRowsV49 T)).filter (fun p=>p.1≠p.2)

def quadBlockV49 (T : Family α) (R : Finset α) :=
  (quadPairsV49 T).filter (fun p=>p.1∪p.2=R)

theorem quad_pair_count_v49 (T : Family α) :
    (quadPairsV49 T).card+(quadRowsV49 T).card=(quadRowsV49 T).card^2 := by
  classical
  let C := quadRowsV49 T
  let f : Finset α → Finset α × Finset α := fun A=>(A,A)
  have hi : Set.InjOn f (↑C : Set (Finset α)) := by
    intro A hA B hB he
    exact congrArg Prod.fst he
  have he : (C ×ˢ C).filter (fun p=>¬p.1≠p.2)=C.image f := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_image,ne_eq,not_not]
    constructor
    · rintro ⟨⟨ha,hb⟩,he⟩
      exact ⟨p.1,ha,Prod.ext rfl he⟩
    · rintro ⟨A,hA,he⟩
      subst p
      exact ⟨⟨hA,hA⟩,rfl⟩
  have hc := Finset.card_filter_add_card_filter_not (s:=C ×ˢ C) (fun p=>p.1≠p.2)
  rw [he,Finset.card_image_of_injOn hi] at hc
  rw [Finset.card_product] at hc
  simpa [quadPairsV49,C,pow_two] using hc

/-- All ordered pairs producing one fixed union are encoded by the first
four-element set and the intersection with the second. The code is injective because
B = (R \ A) ∪ (A ∩ B). -/
theorem quad_block_bound_v49 (T : Family α) (R : Finset α) :
    (quadBlockV49 T R).card≤quadCapV49 R.card := by
  classical
  let S := quadBlockV49 T R
  by_cases hs : S.Nonempty
  · have hrow (p : Finset α × Finset α) (hp : p∈S) :
        p.1.card=4 ∧ p.2.card=4 ∧ p.1≠p.2 ∧ p.1∪p.2=R := by
      have ht := Finset.mem_filter.mp hp
      have ht' := Finset.mem_filter.mp ht.1
      have ht'' := Finset.mem_product.mp ht'.1
      exact ⟨(Finset.mem_filter.mp ht''.1).2,(Finset.mem_filter.mp ht''.2).2,ht'.2,ht.2⟩
    obtain ⟨p,hp⟩ := hs
    obtain ⟨ha,hb,hne,hu⟩ := hrow p hp
    have hlo : 5≤R.card := by
      have hA : p.1⊆R := by rw [←hu]; exact Finset.subset_union_left
      have hB : p.2⊆R := by rw [←hu]; exact Finset.subset_union_right
      have hc := Finset.card_le_card hA
      apply Classical.byContradiction; intro hn
      have heA := Finset.eq_of_subset_of_card_le hA (by omega)
      have heB := Finset.eq_of_subset_of_card_le hB (by omega)
      exact hne (heA.trans heB.symm)
    have hhi : R.card≤8 := by
      have hc := Finset.card_union_add_card_inter p.1 p.2
      rw [hu] at hc
      omega
    let C := R.powersetCard 4
    let f : Finset α → Finset (Finset α × Finset α) :=
      fun A=>(A.powersetCard (8-R.card)).image (fun I=>(A,I))
    have hfd : ∀ A∈C,∀ B∈C,A≠B→Disjoint (f A) (f B) := by
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨I,hI,hx'⟩ := Finset.mem_image.mp hx
      obtain ⟨J,hJ,hy'⟩ := Finset.mem_image.mp hy
      exact hne (congrArg Prod.fst (hx'.trans hy'.symm))
    have hfcard : ∀ A∈C,(f A).card=Nat.choose 4 (8-R.card) := by
      intro A hA
      have hac := (Finset.mem_powersetCard.mp hA).2
      unfold f
      rw [Finset.card_image_of_injOn (by
        intro I hI J hJ he
        exact congrArg Prod.snd he),Finset.card_powersetCard,hac]
    let U := C.biUnion f
    have hU : U.card=Nat.choose R.card 4 * Nat.choose 4 (8-R.card) := by
      unfold U; rw [crown_disjoint_blocks_v22 C f hfd]
      calc
        (∑ A∈C,(f A).card) = ∑ _A∈C,Nat.choose 4 (8-R.card) := Finset.sum_congr rfl hfcard
        _ = _ := by simp [C,Finset.card_powersetCard,Nat.mul_comm]
    let g : Finset α × Finset α → Finset α × Finset α := fun p=>(p.1,p.1∩p.2)
    have hmap : ∀ p∈S,g p∈U := by
      intro p hp
      obtain ⟨ha,hb,hne,hu⟩ := hrow p hp
      have hI := Finset.card_union_add_card_inter p.1 p.2
      rw [hu] at hI
      apply Finset.mem_biUnion.mpr
      refine ⟨p.1,Finset.mem_powersetCard.mpr ⟨?_,ha⟩,?_⟩
      · rw [←hu]; exact Finset.subset_union_left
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
    change S.card≤quadCapV49 R.card
    have hr : R.card=5 ∨ R.card=6 ∨ R.card=7 ∨ R.card=8 := by omega
    rcases hr with hr|hr|hr|hr <;> rw [hr] at hc ⊢ <;> norm_num [quadCapV49,Nat.choose] at hc ⊢ <;> omega
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card≤quadCapV49 R.card
    simp [he]

#print axioms quad_block_bound_v49
end Frankl78
