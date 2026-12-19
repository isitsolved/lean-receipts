import Frankl78.CrownPositiveScalar


namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def tailPairCapV27 (r : ℕ) : ℕ :=
  if r=4 then 12 else if r=5 then 30 else if r=6 then 20 else 0

theorem crown_triple_block_exact_v27 (T : Family α) (R : Finset α) :
    (crownTripleBlockV22 T R).card≤tailPairCapV27 R.card := by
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
      rw [crown_disjoint_blocks_v22 C f hfd]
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
    change S.card≤tailPairCapV27 R.card
    have hr : R.card=4 ∨ R.card=5 ∨ R.card=6 := by omega
    rcases hr with hr|hr|hr <;> rw [hr] at hc ⊢ <;> norm_num [tailPairCapV27,Nat.choose] at hc ⊢ <;> omega
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card≤tailPairCapV27 R.card
    simp [he]

/-- Three- to six-element rank classes and one class for all larger sets.
There is exactly one greatest member, so every rank-R set equals it. -/
def tailClassV27 (r : ℕ) : ℕ := if r≥7 then 7 else r

def tailBucketV27 (T : Family α) (i : ℕ) := T.filter (fun A=>tailClassV27 A.card=i)

def TailHistogramV27 (B R c3 c4 c5 c6 c7 E : ℕ) : Prop :=
  3≤R ∧ B=1+c3+c4+c5+c6+c7 ∧
  c3≤Nat.choose R 3 ∧ c4≤Nat.choose R 4 ∧ c5≤Nat.choose R 5 ∧ c6≤Nat.choose R 6 ∧
  (R=3→c3=1) ∧ (R=4→c4=1) ∧ (R=5→c5=1) ∧ (R=6→c6=1) ∧
  (R≤6→c7=0) ∧ (7≤R→1≤c7) ∧
  c4+2*c5+3*c6+4*c7+(R-7)≤E ∧ c3*c3≤c3+12*c4+30*c5+20*c6

instance (B R c3 c4 c5 c6 c7 E : ℕ) : Decidable (TailHistogramV27 B R c3 c4 c5 c6 c7 E) := by
  unfold TailHistogramV27; infer_instance

/-- Sum a function of the seven-valued rank code by its physical buckets. -/
theorem tail_bucket_sum_v27 (T : Family α) (f : ℕ→ℕ) :
    (∑ A∈T,f (tailClassV27 A.card)) =
      ∑ i∈Finset.range 8,f i*(tailBucketV27 T i).card := by
  classical
  calc
    _ = ∑ A∈T,∑ i∈Finset.range 8,(if tailClassV27 A.card=i then f i else 0) := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.sum_eq_single (tailClassV27 A.card)]
      · simp
      · intro i hi hn; simp [Ne.symm hn]
      · intro hn
        apply False.elim; apply hn; apply Finset.mem_range.mpr
        unfold tailClassV27; split <;> omega
    _ = ∑ i∈Finset.range 8,∑ A∈T,(if tailClassV27 A.card=i then f i else 0) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter]
      simp [tailBucketV27,Nat.mul_comm]

theorem tail_bucket_small_v27 (T : Family α) {i : ℕ} (hi : i<7) :
    tailBucketV27 T i=rankRowsV26 T i := by
  ext A
  simp only [tailBucketV27,rankRowsV26,Finset.mem_filter,tailClassV27]
  by_cases h : 7≤A.card
  · have h7 : 7≠i := by omega
    have ha : A.card≠i := by omega
    simp [h,h7,ha]
  · simp [h]

theorem tail_histogram_v27 {T : Family α} {W : ℕ}
    (hU : UC T) (h0 : (∅ : Finset α)∈T) (hB : 2≤T.card)
    (hr : ∀ A∈T,A≠∅→3≤A.card) (hW : ∀ A∈T,A.card≤W) :
    ∃ R c3 c4 c5 c6 c7 E : ℕ, R≤W ∧
      crownRankSum T=3*(T.card-1)+E ∧ TailHistogramV27 T.card R c3 c4 c5 c6 c7 E := by
  classical
  obtain ⟨M,hM,_,hMax⟩ := exists_join_bound hU ∅ h0 T (fun _ h=>h)
  have hM0 : M≠∅ := by
    intro he
    have hsub : T⊆{∅} := by
      intro A hA
      have hs := hMax A hA
      rw [he] at hs
      simpa using hs
    have hh:=Finset.card_le_card hsub
    simp at hh; omega
  let R:=M.card
  let c (i : ℕ) := (tailBucketV27 T i).card
  let E:=∑ A∈T,(A.card-3)
  have hR : 3≤R := hr M hM hM0
  have hci (i : ℕ) (hi : i<7) : c i≤Nat.choose R i := by
    have hsub : tailBucketV27 T i⊆M.powersetCard i := by
      rw [tail_bucket_small_v27 T hi]
      intro A hA
      have ha:=Finset.mem_filter.mp hA
      exact Finset.mem_powersetCard.mpr ⟨hMax A ha.1,ha.2⟩
    have hh:=Finset.card_le_card hsub
    simpa [c,R,Finset.card_powersetCard] using hh
  have hcTop (i : ℕ) (hi : i<7) (he : R=i) : c i=1 := by
    have hset : tailBucketV27 T i={M} := by
      rw [tail_bucket_small_v27 T hi]
      ext A
      simp only [rankRowsV26,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨ha,hac⟩
        exact Finset.eq_of_subset_of_card_le (hMax A ha) (by dsimp [R] at he; omega)
      · rintro rfl; exact ⟨hM,he⟩
    simp [c,hset]
  have hc0 : c 0=1 := by
    have he : tailBucketV27 T 0={∅} := by
      rw [tail_bucket_small_v27 T (by omega : 0<7)]
      ext A; simp [rankRowsV26,Finset.card_eq_zero,h0]
      rintro rfl; exact h0
    simp [c,he]
  have hc1 : c 1=0 := by
    have he : tailBucketV27 T 1=∅ := by
      rw [tail_bucket_small_v27 T (by omega : 1<7)]
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro A hA
      have ha:=Finset.mem_filter.mp hA
      have hn : A≠∅ := by intro h; simp [h] at ha
      have hh:=hr A ha.1 hn; omega
    simp [c,he]
  have hc2 : c 2=0 := by
    have he : tailBucketV27 T 2=∅ := by
      rw [tail_bucket_small_v27 T (by omega : 2<7)]
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro A hA
      have ha:=Finset.mem_filter.mp hA
      have hn : A≠∅ := by intro h; simp [h] at ha
      have hh:=hr A ha.1 hn; omega
    simp [c,he]
  have hc7lo : 7≤R→1≤c 7 := by
    intro he
    apply Finset.card_pos.mpr
    exact ⟨M,Finset.mem_filter.mpr ⟨hM,by simp [tailClassV27,show 7≤M.card from he]⟩⟩
  have hc7hi : R≤6→c 7=0 := by
    intro he
    have hnone : tailBucketV27 T 7=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro A ha
      have hh:=Finset.mem_filter.mp ha
      have hc:=Finset.card_le_card (hMax A hh.1)
      dsimp [R] at he
      simp [tailClassV27,show ¬7≤A.card by omega] at hh
      omega
    simp [c,hnone]
  have hpop := tail_bucket_sum_v27 T (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] at hpop
  change T.card=∑ i∈Finset.range 8,c i at hpop
  norm_num [Finset.sum_range_succ] at hpop
  have hpop' : T.card=1+c 3+c 4+c 5+c 6+c 7 := by omega
  have hcost : c 4+2*c 5+3*c 6+4*c 7+(R-7)≤E := by
    have hpoint : ∀ A∈T,(tailClassV27 A.card-3)+(if A=M then R-7 else 0)≤A.card-3 := by
      intro A ha
      by_cases he : A=M
      · subst A; dsimp [R,tailClassV27]; split <;> simp <;> omega
      · simp [he,tailClassV27]; split <;> omega
    have hs := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib,tail_bucket_sum_v27 T (fun i=>i-3)] at hs
    have hI : (∑ A∈T,if A=M then R-7 else 0)=R-7 := by simp [hM]
    rw [hI] at hs
    change (∑ i∈Finset.range 8,(i-3)*c i)+(R-7)≤E at hs
    norm_num [Finset.sum_range_succ] at hs
    omega
  have hsum : crownRankSum T=3*(T.card-1)+E := by
    have hp : ∀ A∈T.erase (∅ : Finset α), A.card=3+(A.card-3) := by
      intro A hA
      have ha:=Finset.mem_erase.mp hA
      have hh:=hr A ha.2 ha.1; omega
    have hs:=Finset.sum_congr rfl hp
    rw [Finset.sum_add_distrib] at hs
    have hsize:=Finset.card_erase_add_one h0
    have hE:=Finset.sum_erase_add T (f:=fun A : Finset α=>A.card-3) h0
    have hS:=Finset.sum_erase_add T (f:=fun A : Finset α=>A.card) h0
    simp only [Finset.card_empty,Nat.zero_sub,add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hs hE hS
    unfold E crownRankSum
    rw [← hS, ← hE]
    refine hs.trans ?_
    rw [Nat.mul_comm (Finset.erase T ∅).card, show (Finset.erase T ∅).card = T.card-1 by omega]
  let f:=crownTripleBlockV22 T
  have hfdis : ∀ A∈T,∀ B∈T,A≠B→Disjoint (f A) (f B) := by
    intro A hA B hB hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : T.biUnion f=crownOrderedPairsV22 T := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩:=Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hp':=Finset.mem_filter.mp hp
      have hpp:=Finset.mem_product.mp hp'.1
      have hR':=hU p.1 (Finset.mem_filter.mp hpp.1).1 p.2 (Finset.mem_filter.mp hpp.2).1
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hR',Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hb:=crown_disjoint_blocks_v22 T f hfdis
  rw [hpair] at hb
  have hpc : (crownOrderedPairsV22 T).card≤12*c 4+30*c 5+20*c 6 := by
    rw [hb]
    have h := Finset.sum_le_sum (s:=T) (fun A _=>crown_triple_block_exact_v27 T A)
    have hcap (A : Finset α) : tailPairCapV27 A.card=tailPairCapV27 (tailClassV27 A.card) := by
      unfold tailClassV27; split
      · simp [tailPairCapV27,show A.card≠4 by omega,show A.card≠5 by omega,show A.card≠6 by omega]
      · rfl
    rw [Finset.sum_congr rfl (fun A _=>hcap A),tail_bucket_sum_v27] at h
    change (∑ A∈T,(f A).card)≤∑ i∈Finset.range 8,tailPairCapV27 i*c i at h
    norm_num [Finset.sum_range_succ,tailPairCapV27] at h
    omega
  have hcc := crown_ordered_pair_count_v22 T
  have heC : (crownTriplesV22 T).card=c 3 := by
    unfold c; rw [tail_bucket_small_v27 T (by omega : 3<7)]; rfl
  rw [heC] at hcc
  refine ⟨R,c 3,c 4,c 5,c 6,c 7,E,hW M hM,hsum,?_⟩
  exact ⟨hR,hpop',hci 3 (by omega),hci 4 (by omega),hci 5 (by omega),hci 6 (by omega),
    hcTop 3 (by omega),hcTop 4 (by omega),hcTop 5 (by omega),hcTop 6 (by omega),hc7hi,hc7lo,hcost,by rw [pow_two] at hcc; omega⟩

/-- The bounded check rules out every histogram with excess less than e.
Using E=e-1 is legitimate because the only excess constraint is monotone. -/
def TailFloorCheckV27 (B e : ℕ) : Prop :=
  ∀ R : Fin 16, ∀ a b c d : Fin e,
    ¬ TailHistogramV27 B R.val (B-1-a.val-b.val-c.val-d.val) a.val b.val c.val d.val (e-1)

instance (B e : ℕ) : Decidable (TailFloorCheckV27 B e) := by
  unfold TailFloorCheckV27; infer_instance

theorem tail_floor_of_check_v27 {B e W : ℕ} {T : Family α}
    (H : TailFloorCheckV27 B e) (hB : T.card=B) (hB2 : 2≤B) (hW : W≤15)
    (hU : UC T) (h0 : (∅ : Finset α)∈T) (hr : ∀ A∈T,A≠∅→3≤A.card)
    (hrW : ∀ A∈T,A.card≤W) : 3*(B-1)+e≤crownRankSum T := by
  obtain ⟨R,c3,c4,c5,c6,c7,E,hR,hs,hh⟩ := tail_histogram_v27 hU h0 (by omega) hr hrW
  rw [hB] at hs hh
  apply Classical.byContradiction; intro hn
  have hEe : E<e := by omega
  rcases hh with ⟨hr0,hpop,h3,h4,h5,h6,ht3,ht4,ht5,ht6,ht7,ht7',hcost,hp⟩
  have he3 : B-1-c4-c5-c6-c7=c3 := by omega
  have hbad := H ⟨R,by omega⟩ ⟨c4,by omega⟩ ⟨c5,by omega⟩ ⟨c6,by omega⟩ ⟨c7,by omega⟩
  apply hbad
  change TailHistogramV27 B R (B-1-c4-c5-c6-c7) c4 c5 c6 c7 (e-1)
  rw [he3]
  exact ⟨hr0,hpop,h3,h4,h5,h6,ht3,ht4,ht5,ht6,ht7,ht7',by omega,hp⟩

#print axioms tail_histogram_v27
#print axioms tail_floor_of_check_v27
end Frankl78
