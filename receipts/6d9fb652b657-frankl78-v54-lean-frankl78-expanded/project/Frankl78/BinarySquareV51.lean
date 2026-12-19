import Frankl78.QuadDoubleV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

def binaryCapV51 (r : ℕ) : ℕ :=
  if r=3 ∨ r=4 then 6 else 0

def binaryRowsV51 (T : Family α) : Family α := T.filter (fun A=>A.card=2)

def binaryPairsV51 (T : Family α) : Finset (Finset α × Finset α) :=
  ((binaryRowsV51 T).product (binaryRowsV51 T)).filter (fun p=>p.1≠p.2)

def binaryBlockV51 (T : Family α) (R : Finset α) :=
  (binaryPairsV51 T).filter (fun p=>p.1∪p.2=R)

theorem binary_pair_count_v51 (T : Family α) :
    (binaryPairsV51 T).card+(binaryRowsV51 T).card=(binaryRowsV51 T).card^2 := by
  classical
  let C := binaryRowsV51 T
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
  simpa [binaryPairsV51,C,pow_two] using hc


theorem binary_block_bound_v51 (T : Family α) (R : Finset α) :
    (binaryBlockV51 T R).card≤binaryCapV51 R.card := by
  classical
  let S := binaryBlockV51 T R
  by_cases hs : S.Nonempty
  · have hrow (p : Finset α × Finset α) (hp : p∈S) :
        p.1.card=2 ∧ p.2.card=2 ∧ p.1≠p.2 ∧ p.1∪p.2=R := by
      have ht := Finset.mem_filter.mp hp
      have ht' := Finset.mem_filter.mp ht.1
      have ht'' := Finset.mem_product.mp ht'.1
      exact ⟨(Finset.mem_filter.mp ht''.1).2,(Finset.mem_filter.mp ht''.2).2,ht'.2,ht.2⟩
    obtain ⟨p,hp⟩ := hs
    obtain ⟨ha,hb,hne,hu⟩ := hrow p hp
    have hlo : 3≤R.card := by
      have hA : p.1⊆R := by rw [←hu]; exact Finset.subset_union_left
      have hB : p.2⊆R := by rw [←hu]; exact Finset.subset_union_right
      have hc := Finset.card_le_card hA
      apply Classical.byContradiction; intro hn
      have heA := Finset.eq_of_subset_of_card_le hA (by omega)
      have heB := Finset.eq_of_subset_of_card_le hB (by omega)
      exact hne (heA.trans heB.symm)
    have hhi : R.card≤4 := by
      have hc := Finset.card_union_add_card_inter p.1 p.2
      rw [hu] at hc
      omega
    let C := R.powersetCard 2
    let f : Finset α → Finset (Finset α × Finset α) :=
      fun A=>(A.powersetCard (4-R.card)).image (fun I=>(A,I))
    have hfd : ∀ A∈C,∀ B∈C,A≠B→Disjoint (f A) (f B) := by
      intro A hA B hB hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨I,hI,hx'⟩ := Finset.mem_image.mp hx
      obtain ⟨J,hJ,hy'⟩ := Finset.mem_image.mp hy
      exact hne (congrArg Prod.fst (hx'.trans hy'.symm))
    have hfcard : ∀ A∈C,(f A).card=Nat.choose 2 (4-R.card) := by
      intro A hA
      have hac := (Finset.mem_powersetCard.mp hA).2
      unfold f
      rw [Finset.card_image_of_injOn (by
        intro I hI J hJ he
        exact congrArg Prod.snd he),Finset.card_powersetCard,hac]
    let U := C.biUnion f
    have hU : U.card=Nat.choose R.card 2 * Nat.choose 2 (4-R.card) := by
      unfold U; rw [crown_disjoint_blocks_v22 C f hfd]
      calc
        (∑ A∈C,(f A).card) = ∑ _A∈C,Nat.choose 2 (4-R.card) := Finset.sum_congr rfl hfcard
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
    change S.card≤binaryCapV51 R.card
    interval_cases R.card <;> norm_num [binaryCapV51,Nat.choose] at hc ⊢ <;> omega
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card≤binaryCapV51 R.card
    simp [he]

theorem binary_square_v51 (hu : UC F) :
    let p := (F.filter (fun X=>X.card=2)).card
    p^2 ≤ p + 6*(F.filter (fun X=>X.card=3 ∨ X.card=4)).card := by
  let f := binaryBlockV51 F
  have hd : ∀ A∈F,∀ D∈F,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hp : F.biUnion f=binaryPairsV51 F := by
    ext p
    constructor
    · intro h
      obtain ⟨A,ha,h⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp h).1
    · intro h
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp h).1
      have hR := hu p.1 (Finset.mem_filter.mp hpp.1).1 p.2 (Finset.mem_filter.mp hpp.2).1
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hR,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 F f hd
  rw [hp] at hblocks
  have h : (∑ A∈F,(f A).card) ≤ ∑ A∈F, (if A.card=3 ∨ A.card=4 then 6 else 0) :=
    Finset.sum_le_sum (fun A _=>binary_block_bound_v51 F A)
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have := binary_pair_count_v51 F
  change (binaryRowsV51 F).card^2 ≤ (binaryRowsV51 F).card + 6*(F.filter (fun X=>X.card=3 ∨ X.card=4)).card
  omega

#print axioms binary_square_v51
end Frankl78
