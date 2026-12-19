import Frankl78.CrownTail

/-! V22: relaxed cross-star rank capacities. Unlike the original Lemma
10.3, no joint bound on the two anchor edge counts is required. -/
namespace Frankl78
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def CrownPairsV22 (X : Finset α) (E : Family α) : Prop :=
  (∀ A∈E,A⊆X ∧ A.card=2) ∧
  ∀ A∈E,∀ B∈E,A≠B→Disjoint A B

def CrownCrossV22 (P Q E : Family α) : Prop :=
  ∀ A∈P,∀ B∈Q,(A∩B).card≤1 ∨ A∩B∈E

def crownMaxRowsV22 (P : Family α) (p : ℕ) := P.filter (fun A=>A.card=p)

theorem crown_matching_inside_v22 {X D : Finset α} {E : Family α} {M : ℕ}
    (hE : CrownPairsV22 X E) (hM : E.card≤M) :
    (E.filter (fun A=>A⊆D)).card≤min M (D.card/2) := by
  classical
  let K := E.filter (fun A=>A⊆D)
  have hKE : K⊆E := Finset.filter_subset _ _
  have hK : K.card≤M := le_trans (Finset.card_le_card hKE) hM
  have hD : K.biUnion id⊆D := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hA).2 hx
  have hs := crown_disjoint_blocks_v22 K id (fun A hA B hB hn=>hE.2 A (hKE hA) B (hKE hB) hn)
  have he : (∑ A∈K,A.card)=2*K.card := by
    calc
      _ = ∑ _A∈K,(2:ℕ) := Finset.sum_congr rfl (fun A hA=>(hE.1 A (hKE hA)).2)
      _ = _ := by simp [Nat.mul_comm]
  have hc := Finset.card_le_card hD
  change (K.biUnion id).card=∑ A∈K,A.card at hs
  rw [he] at hs
  apply le_min hK
  omega

/-- The upper analogue of crown_rank_sum_minima. -/
theorem crown_rank_sum_maxima_v22 {P : Family α} {p : ℕ}
    (hp : ∀ T∈P,T.card≤p) (hp1 : 1≤p) :
    crownRankSum P+P.card≤p*P.card+(crownMaxRowsV22 P p).card := by
  classical
  have h : (∑ T∈P,(T.card+1))≤∑ T∈P,(p+(if T.card=p then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T hT
    have ht := hp T hT
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole] at h
  simpa [crownRankSum,crownMaxRowsV22,Nat.mul_comm] using h

theorem crown_cross_card_v22 {X A D : Finset α} {E : Family α}
    (hA : A⊆X) (hD : D⊆X) (hE : CrownPairsV22 X E)
    (hc : (A∩D).card≤1 ∨ A∩D∈E) :
    (A∩D).card≤2 ∧ A.card+D.card≤X.card+2 := by
  have hi : (A∩D).card≤2 := by
    rcases hc with h|h
    · omega
    · have h2 := (hE.1 _ h).2; omega
  have hu := Finset.card_le_card (Finset.union_subset hA hD)
  have hs := Finset.card_union_add_card_inter A D
  omega

/-- Reconstruction from intersection and union with a fixed anchor. -/
theorem crown_anchor_injective_v22 {A B D : Finset α}
    (hi : A∩D=B∩D) (hu : A∪D=B∪D) : A=B := by
  ext x
  have h1 := congrArg (fun T : Finset α=>x∈T) hi
  have h2 := congrArg (fun T : Finset α=>x∈T) hu
  simp only [Finset.mem_inter,Finset.mem_union] at h1 h2
  tauto

theorem crown_union_from_missing_v22 {X A B : Finset α}
    (ha : A⊆X) (hb : B⊆X) (he : X\A=X\B) : A=B := by
  ext x
  have h := congrArg (fun T : Finset α=>x∈T) he
  simp only [Finset.mem_sdiff] at h
  constructor
  · intro hx
    apply Classical.byContradiction; intro hn
    exact (h.mpr ⟨ha hx,hn⟩).2 hx
  · intro hx
    apply Classical.byContradiction; intro hn
    exact (h.mp ⟨hb hx,hn⟩).2 hx

/-- Maximum masks when the two maximum ranks sum to W+2: every such
mask is uniquely determined by its intersection edge with the anchor. -/
theorem crown_anchor_plus_two_v22 {X D : Finset α} {P E : Family α} {p : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X) (hE : CrownPairsV22 X E)
    (hc : ∀ A∈P,(A∩D).card≤1 ∨ A∩D∈E)
    (he : p+D.card=X.card+2) : (crownMaxRowsV22 P p).card≤E.card := by
  classical
  let R := crownMaxRowsV22 P p
  have hrow : ∀ A∈R,A∩D∈E ∧ A∪D=X := by
    intro A hA
    have ha := Finset.mem_filter.mp hA
    have hs := Finset.card_union_add_card_inter A D
    have hsub := Finset.union_subset (hP A ha.1) hD
    have hcard := Finset.card_le_card hsub
    have hb := (crown_cross_card_v22 (hP A ha.1) hD hE (hc A ha.1)).1
    have hi : 2≤(A∩D).card := by omega
    have hf : A∩D∈E := by rcases hc A ha.1 with h|h <;> first | omega | exact h
    exact ⟨hf,Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  apply Finset.card_le_card_of_injOn (fun A : Finset α=>A∩D)
  · intro A hA; exact (hrow A hA).1
  · intro A hA B hB hi
    exact crown_anchor_injective_v22 hi ((hrow A hA).2.trans (hrow B hB).2.symm)

/-- When the two maximum ranks sum to W+1, intersections of rank one
are encoded by their singleton, and intersections of rank two by an
interior matching edge and the one omitted exterior point. -/
theorem crown_anchor_plus_one_v22 {X D : Finset α} {P E : Family α} {p M : ℕ}
    (hD : D⊆X) (hP : ∀ A∈P,A⊆X) (hE : CrownPairsV22 X E)
    (hM : E.card≤M) (hc : ∀ A∈P,(A∩D).card≤1 ∨ A∩D∈E)
    (he : p+D.card=X.card+1) :
    (crownMaxRowsV22 P p).card≤D.card+(X.card-D.card)*min M (D.card/2) := by
  classical
  let R := crownMaxRowsV22 P p
  let R1 := R.filter (fun A=>(A∩D).card=1)
  let R2 := R.filter (fun A=>¬(A∩D).card=1)
  let K := E.filter (fun A=>A⊆D)
  let V := X\D
  have hrow : ∀ A∈R, 1≤(A∩D).card ∧ (A∩D).card≤2 := by
    intro A hA
    have ha := Finset.mem_filter.mp hA
    have hs := Finset.card_union_add_card_inter A D
    have hb := Finset.card_le_card (Finset.union_subset (hP A ha.1) hD)
    have hi := (crown_cross_card_v22 (hP A ha.1) hD hE (hc A ha.1)).1
    omega
  have h1 : R1.card≤D.card := by
    have hin : ∀ A∈R1,A∩D∈D.powersetCard 1 := fun A hA=>
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,(Finset.mem_filter.mp hA).2⟩
    have hinj : Set.InjOn (fun A : Finset α=>A∩D) (↑R1 : Set (Finset α)) := by
      intro A hA B hB hi
      have hu : ∀ C∈R1,C∪D=X := by
        intro C hC
        have hC' := Finset.mem_filter.mp hC
        have hC'' := Finset.mem_filter.mp hC'.1
        have hs := Finset.card_union_add_card_inter C D
        apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hP C hC''.1) hD)
        omega
      exact crown_anchor_injective_v22 hi ((hu A hA).trans (hu B hB).symm)
    have hh := Finset.card_le_card_of_injOn (fun A : Finset α=>A∩D) hin hinj
    simpa [Finset.card_powersetCard] using hh
  have h2 : R2.card≤K.card*V.card := by
    let f : Finset α → Finset α × Finset α := fun A=>(A∩D,X\(A∪D))
    have hm : ∀ A∈R2,f A∈K ×ˢ (V.powersetCard 1) := by
      intro A hA
      have ha := Finset.mem_filter.mp hA
      have hA' := Finset.mem_filter.mp ha.1
      have hI := hrow A ha.1
      have hI2 : (A∩D).card=2 := by omega
      have he' : A∩D∈E := by rcases hc A hA'.1 with h|h <;> first | omega | exact h
      have hu := Finset.card_union_add_card_inter A D
      have hsub := Finset.union_subset (hP A hA'.1) hD
      have hs := Finset.card_sdiff_add_card_eq_card hsub
      have hV : X\(A∪D)⊆V := by
        intro x hx
        have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hx'.1,fun hd=>hx'.2 (Finset.mem_union.mpr (Or.inr hd))⟩
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_filter.mpr ⟨he',Finset.inter_subset_right⟩,
        Finset.mem_powersetCard.mpr ⟨hV,by change (X\(A∪D)).card=1; omega⟩⟩
    have hi : Set.InjOn f (↑R2 : Set (Finset α)) := by
      intro A hA B hB he'
      have hA' := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      have hB' := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
      exact crown_anchor_injective_v22 (congrArg Prod.fst he')
        (crown_union_from_missing_v22 (Finset.union_subset (hP A hA') hD)
          (Finset.union_subset (hP B hB') hD) (congrArg Prod.snd he'))
    have hh := Finset.card_le_card_of_injOn f hm hi
    simpa [Finset.card_product,Finset.card_powersetCard] using hh
  have hpart := Finset.card_filter_add_card_filter_not (s:=R) (fun A=>(A∩D).card=1)
  have hK := crown_matching_inside_v22 (D:=D) hE hM
  have hV := Finset.card_sdiff_add_card_eq_card hD
  have hv : V.card=X.card-D.card := by change (X\D).card=X.card-D.card; omega
  have hmul := Nat.mul_le_mul_right V.card hK
  change K.card * V.card ≤ min M (D.card/2) * V.card at hmul
  change R1.card+R2.card=R.card at hpart
  change R.card≤D.card+(X.card-D.card)*min M (D.card/2)
  rw [←hv,Nat.mul_comm V.card]
  omega

/-- Numerical consequences of actual cross-star geometry. The separate
rank bounds are stronger than a single bound on their sum. -/
theorem crown_star_capacities_v22 {X : Finset α} {P Q E : Family α} {M : ℕ}
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hsubP : ∀ A∈P,A⊆X) (hsubQ : ∀ A∈Q,A⊆X)
    (hrP : ∀ A∈P,1≤A.card ∧ A.card+2≤X.card)
    (hrQ : ∀ A∈Q,1≤A.card ∧ A.card+2≤X.card)
    (hE : CrownPairsV22 X E) (hM : E.card≤M) (hcross : CrownCrossV22 P Q E) :
    ∃ p q : ℕ, 1≤p ∧ 1≤q ∧ p+2≤X.card ∧ q+2≤X.card ∧ p+q≤X.card+2 ∧
      crownRankSum P≤p*P.card ∧ crownRankSum Q≤q*Q.card ∧
      (p+q=X.card+2 → 1≤M ∧
        crownRankSum P+P.card≤p*P.card+M ∧ crownRankSum Q+Q.card≤q*Q.card+M) ∧
      (p+q=X.card+1 →
        crownRankSum P+P.card≤p*P.card+q+(X.card-q)*min M (q/2) ∧
        crownRankSum Q+Q.card≤q*Q.card+p+(X.card-p)*min M (p/2)) := by
  classical
  obtain ⟨A,hA,hmaxA⟩ := exists_max_rank_v8 P hP
  obtain ⟨D,hD,hmaxD⟩ := exists_max_rank_v8 Q hQ
  let p := A.card
  let q := D.card
  have hpa := hrP A hA
  have hqd := hrQ D hD
  have hcapP : crownRankSum P≤p*P.card := by
    unfold crownRankSum
    calc
      _ ≤ ∑ _T∈P,p := Finset.sum_le_sum hmaxA
      _ = _ := by simp [Nat.mul_comm]
  have hcapQ : crownRankSum Q≤q*Q.card := by
    unfold crownRankSum
    calc
      _ ≤ ∑ _T∈Q,q := Finset.sum_le_sum hmaxD
      _ = _ := by simp [Nat.mul_comm]
  have hsum := (crown_cross_card_v22 (hsubP A hA) (hsubQ D hD) hE (hcross A hA D hD)).2
  have hr1 := crown_rank_sum_maxima_v22 hmaxA hpa.1
  have hr2 := crown_rank_sum_maxima_v22 hmaxD hqd.1
  have hflip : ∀ B∈Q,(B∩A).card≤1 ∨ B∩A∈E := by
    intro B hB
    simpa [Finset.inter_comm] using hcross A hA B hB
  dsimp only [p,q] at hcapP hcapQ
  refine ⟨p,q,hpa.1,hqd.1,hpa.2,hqd.2,hsum,hcapP,hcapQ,?_,?_⟩
  · intro he
    have h1 := crown_anchor_plus_two_v22 (hsubQ D hD) hsubP hE (fun B hB=>hcross B hB D hD) he
    have he' : q+A.card=X.card+2 := by change q+p=X.card+2; omega
    have h2 := crown_anchor_plus_two_v22 (hsubP A hA) hsubQ hE hflip he'
    have hpos : 0<(crownMaxRowsV22 P p).card := Finset.card_pos.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,rfl⟩⟩
    dsimp only [p,q] at *
    exact ⟨by omega,by omega,by omega⟩
  · intro he
    have h1 := crown_anchor_plus_one_v22 (hsubQ D hD) hsubP hE hM (fun B hB=>hcross B hB D hD) he
    have he' : q+A.card=X.card+1 := by change q+p=X.card+1; omega
    have h2 := crown_anchor_plus_one_v22 (hsubP A hA) hsubQ hE hM hflip he'
    dsimp only [p,q] at *
    exact ⟨by omega,by omega⟩

#print axioms crown_star_capacities_v22
end Frankl78
