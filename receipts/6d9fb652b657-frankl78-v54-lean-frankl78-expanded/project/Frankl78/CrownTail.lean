import Frankl78.CrownZero
import Mathlib.Tactic.Linarith

/-! V22: ordered triple pairs and a linear tail floor.
All counts refer to distinct physical members. -/
namespace Frankl78
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem crown_disjoint_blocks_v22 {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (f : β→Finset γ)
    (h : ∀ x∈S,∀ y∈S,x≠y→Disjoint (f x) (f y)) :
    (S.biUnion f).card=∑ x∈S,(f x).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have he : (insert x S).biUnion f=f x∪S.biUnion f := by
      ext y; simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
      constructor
      · rintro ⟨z,hz,hzy⟩
        rcases hz with rfl|hz
        · exact Or.inl hzy
        · exact Or.inr ⟨z,hz,hzy⟩
      · rintro (hy|⟨z,hz,hy⟩)
        · exact ⟨x,Or.inl rfl,hy⟩
        · exact ⟨z,Or.inr hz,hy⟩
    have hd : Disjoint (f x) (S.biUnion f) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨z,hz,hzy⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp (h x (Finset.mem_insert_self _ _) z
        (Finset.mem_insert.mpr (Or.inr hz)) (fun e=>hx (e.symm ▸ hz))) hy hzy
    rw [he,Finset.card_union_of_disjoint hd,Finset.sum_insert hx]
    rw [ih (fun a ha b hb hab=>h a (Finset.mem_insert.mpr (Or.inr ha)) b (Finset.mem_insert.mpr (Or.inr hb)) hab)]


def crownTriplesV22 (T : Family α) : Family α := T.filter (fun A=>A.card=3)

def crownOrderedPairsV22 (T : Family α) : Finset (Finset α × Finset α) :=
  ((crownTriplesV22 T).product (crownTriplesV22 T)).filter (fun p=>p.1≠p.2)

def crownTripleBlockV22 (T : Family α) (R : Finset α) :=
  (crownOrderedPairsV22 T).filter (fun p=>p.1∪p.2=R)

theorem crown_ordered_pair_count_v22 (T : Family α) :
    (crownOrderedPairsV22 T).card+(crownTriplesV22 T).card=(crownTriplesV22 T).card^2 := by
  classical
  let C := crownTriplesV22 T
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
  simpa [crownOrderedPairsV22,C,pow_two] using hc

/-- All ordered pairs producing one fixed union are encoded by the first
triple and the intersection with the second. The code is injective because
B = (R \ A) ∪ (A ∩ B). -/
theorem crown_triple_block_bound_v22 (T : Family α) (R : Finset α) :
    (crownTripleBlockV22 T R).card≤15*(R.card-3) := by
  classical
  let S := crownTripleBlockV22 T R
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
    let C := R.powersetCard 3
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
      have hac := (Finset.mem_powersetCard.mp hA).2
      unfold f
      rw [Finset.card_image_of_injOn (by
        intro I hI J hJ he
        exact congrArg Prod.snd he),Finset.card_powersetCard,hac]
    let U := C.biUnion f
    have hU : U.card=Nat.choose R.card 3 * Nat.choose 3 (6-R.card) := by
      unfold U; rw [crown_disjoint_blocks_v22 C f hfd]
      calc
        (∑ A∈C,(f A).card) = ∑ _A∈C,Nat.choose 3 (6-R.card) := Finset.sum_congr rfl hfcard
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
    change S.card≤15*(R.card-3)
    have hr : R.card=4 ∨ R.card=5 ∨ R.card=6 := by omega
    rcases hr with hr|hr|hr <;> rw [hr] at hc ⊢ <;> norm_num [Nat.choose] at hc ⊢ <;> omega
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card≤15*(R.card-3)
    simp [he]

/-- Linear strengthening of the trivial rank floor. This avoids computing
an excess table in the eventual scalar exclusion. -/
theorem crown_tail_linear_v22 {T : Family α} (hU : UC T) (h0 : (∅ : Finset α)∈T)
    (hr : ∀ A∈T,A≠∅→3≤A.card) :
    ∃ E : ℕ, crownRankSum T=3*(T.card-1)+E ∧ 21*T.card≤36*E+142 := by
  classical
  let C := crownTriplesV22 T
  let H := T.filter (fun A=>3<A.card)
  let E := ∑ A∈T,(A.card-3)
  have hC : C⊆T := Finset.filter_subset _ _
  have hH : H⊆T := Finset.filter_subset _ _
  have hpart : T=insert ∅ (C∪H) := by
    ext A
    simp only [C,H,crownTriplesV22,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hA
      by_cases he : A=∅
      · exact Or.inl he
      · have hh := hr A hA he
        by_cases h3 : A.card=3
        · exact Or.inr (Or.inl ⟨hA,h3⟩)
        · exact Or.inr (Or.inr ⟨hA,by omega⟩)
    · rintro (rfl|h|h)
      · exact h0
      · exact h.1
      · exact h.1
  have hdis : Disjoint C H := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have hc := (Finset.mem_filter.mp hA).2
    have hh := (Finset.mem_filter.mp hB).2
    omega
  have hn0 : (∅ : Finset α)∉C∪H := by simp [C,H,crownTriplesV22]
  have hcount : T.card=C.card+H.card+1 := by
    rw [hpart,Finset.card_insert_of_not_mem hn0,Finset.card_union_of_disjoint hdis]
  have hHle : H.card≤E := by
    calc
      H.card = ∑ _A∈H,(1:ℕ) := by simp
      _ ≤ ∑ A∈H,(A.card-3) := Finset.sum_le_sum (fun A hA=>by
        have h := (Finset.mem_filter.mp hA).2; omega)
      _ ≤ E := Finset.sum_le_sum_of_subset_of_nonneg hH (fun _ _ _=>Nat.zero_le _)
  have hsum : crownRankSum T=3*(T.card-1)+E := by
    have hT3 : ∀ A∈T.erase (∅ : Finset α), A.card=3+(A.card-3) := by
      intro A hA
      have ha := Finset.mem_erase.mp hA
      have hh := hr A ha.2 ha.1
      omega
    have hs := Finset.sum_congr rfl hT3
    rw [Finset.sum_add_distrib] at hs
    have hsize := Finset.card_erase_add_one h0
    have hE := Finset.sum_erase_add T (f:=fun A : Finset α=>A.card-3) h0
    have hR := Finset.sum_erase_add T (f:=fun A : Finset α=>A.card) h0
    simp only [Finset.card_empty,Nat.zero_sub,add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hs hE hR
    unfold crownRankSum E
    rw [← hR, ← hE]
    refine hs.trans ?_
    rw [Nat.mul_comm (Finset.erase T ∅).card, show (Finset.erase T ∅).card = T.card-1 by omega]
  let f := crownTripleBlockV22 T
  have hfdis : ∀ A∈T,∀ B∈T,A≠B→Disjoint (f A) (f B) := by
    intro A hA B hB hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : T.biUnion f=crownOrderedPairsV22 T := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hp' := Finset.mem_filter.mp hp
      have hpp := Finset.mem_product.mp hp'.1
      have hR := hU p.1 (Finset.mem_filter.mp hpp.1).1 p.2 (Finset.mem_filter.mp hpp.2).1
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hR,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 T f hfdis
  rw [hpair] at hblocks
  have hcap : (crownOrderedPairsV22 T).card≤15*E := by
    rw [hblocks]
    calc
      _ ≤ ∑ A∈T,15*(A.card-3) := Finset.sum_le_sum (fun A _=>crown_triple_block_bound_v22 T A)
      _ = _ := by simp [E,Finset.mul_sum]
  have hc := crown_ordered_pair_count_v22 T
  change (crownOrderedPairsV22 T).card+C.card=C.card^2 at hc
  have htang : 22*C.card≤C.card^2+121 := by
    have h : (22:ℤ)*(C.card:ℤ)≤(C.card:ℤ)^2+121 := by
      nlinarith [sq_nonneg ((C.card:ℤ)-11)]
    exact_mod_cast h
  exact ⟨E,hsum,by omega⟩

#print axioms crown_tail_linear_v22
end Frankl78
