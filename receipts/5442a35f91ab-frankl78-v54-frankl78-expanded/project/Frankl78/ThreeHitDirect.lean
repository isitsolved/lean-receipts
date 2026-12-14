import Frankl78.ThreeHitBridge

/-! V20: direct maximal-projection argument. The physical rows of K are
never replaced by their projections. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem covered_iff_v20 {G : Family α} {W T : Finset α} :
    T ∈ coveredRows G W ↔ T∈G ∧ ∃ b∈W, b∈T := by
  classical
  simp [coveredRows]

theorem covered_mono_v20 {G H : Family α} {U W : Finset α}
    (hGH : G⊆H) (hUW : U⊆W) : coveredRows G U⊆coveredRows H W := by
  intro T hT
  obtain ⟨ht,b,hb,hbt⟩ := covered_iff_v20.mp hT
  exact covered_iff_v20.mpr ⟨hGH ht,b,hUW hb,hbt⟩

theorem covered_remove_v20 {K P : Family α} (W : Finset α) :
    (coveredRows K W).card ≤ P.card+(coveredRows (K\P) W).card := by
  classical
  have hs : coveredRows K W⊆P∪coveredRows (K\P) W := by
    intro T hT
    obtain ⟨ht,b,hb,hbt⟩ := covered_iff_v20.mp hT
    by_cases hp : T∈P
    · exact Finset.mem_union.mpr (Or.inl hp)
    · exact Finset.mem_union.mpr (Or.inr (covered_iff_v20.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,hp⟩,b,hb,hbt⟩))
  have h := Finset.card_le_card hs
  have hu := Finset.card_union_add_card_inter P (coveredRows (K\P) W)
  omega

/-- Exact removal of chosen physical anchors from a column. -/
theorem freq_split_v20 {K P : Family α} (hP : P⊆K) (b : α) :
    freq (K\P) b+freq P b=freq K b := by
  classical
  have hu : (K\P)∪P=K := by
    ext T
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h); exact h; exact hP h
    · intro h; by_cases hp : T∈P
      · exact Or.inr hp
      · exact Or.inl ⟨h,hp⟩
  have hi : (K\P)∩P=∅ := by ext T; simp
  have hh := freq_union_inter (K\P) P b
  rw [hu,hi] at hh
  simp [freq,column] at hh
  exact hh.symm

theorem max_above_v20 {K : Family α} {W T : Finset α} (hT : T∈K) :
    ∃ C, MaxProjectionV13 K W C ∧ T∩W⊆C∩W := by
  classical
  let Q := K.image (fun B=>B∩W)
  obtain ⟨D,hD,hTD⟩ := maximal_above_v8 (S:=Q)
    (Finset.mem_image.mpr ⟨T,hT,rfl⟩ : T∩W∈Q)
  obtain ⟨C,hC,he⟩ := Finset.mem_image.mp (max_mem_v8 hD)
  refine ⟨C,⟨hC,?_⟩,by rw [he]; exact hTD⟩
  intro B hB hCB
  have hb : B∩W∈Q := Finset.mem_image.mpr ⟨B,hB,rfl⟩
  unfold MaxRows at hD
  exact ((Finset.mem_filter.mp hD).2 _ hb (by rwa [he] at hCB)).symm.trans he.symm

/-- A row that has a bit outside a maximal projection must join to the
crown. This needs no maximality of the other row. -/
theorem max_join_external_v20 {K : Family α} {W C T : Finset α}
    (hj : CrownJoinV13 K W) (hC : MaxProjectionV13 K W C) (hT : T∈K)
    (he : ¬ T∩W⊆C∩W) : (W\(C∪T)).card≤1 := by
  rcases hj C hC.1 T hT with hm|⟨B,hB,hp⟩
  · exact hm
  · exfalso
    have hc : C∩W⊆B∩W := by
      rw [hp]; intro b hb
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hb).1),(Finset.mem_inter.mp hb).2⟩
    have eq := hC.2 B hB hc
    apply he
    intro b hb
    rw [←eq,hp]
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hb).1),(Finset.mem_inter.mp hb).2⟩

theorem max_pair_v20 {K : Family α} {W C T : Finset α}
    (hj : CrownJoinV13 K W) (hC : MaxProjectionV13 K W C)
    (hT : MaxProjectionV13 K W T) (hne : T∩W≠C∩W) : (W\(C∪T)).card≤1 := by
  apply max_join_external_v20 hj hC hT.1
  intro h
  exact hne (hT.2 C hC.1 h).symm

theorem two_missing_v20 {W T : Finset α} {b c : α}
    (hb : b∈W) (hc : c∈W) (hne : b≠c) (hbt : b∉T) (hct : c∉T) :
    2≤(W\T).card := by
  have hsub : ({b,c}:Finset α)⊆W\T := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_sdiff.mpr ⟨hb,hbt⟩
    · exact Finset.mem_sdiff.mpr ⟨hc,hct⟩
  simpa [hne] using Finset.card_le_card hsub

/-- Each row meeting a group of omitted coordinates contains all but one
of that group. This is the reusable local geometric bound. -/
theorem omitted_group_near_v20 {K : Family α} {W C I T : Finset α}
    (hj : CrownJoinV13 K W) (hC : MaxProjectionV13 K W C)
    (hI : I⊆W\C) (hT : T∈coveredRows K I) : (I\T).card≤1 := by
  obtain ⟨ht,b,hb,hbt⟩ := covered_iff_v20.mp hT
  have he : ¬ T∩W⊆C∩W := by
    intro hs
    exact (Finset.mem_sdiff.mp (hI hb)).2 ((Finset.mem_inter.mp (hs (Finset.mem_inter.mpr ⟨hbt,(Finset.mem_sdiff.mp (hI hb)).1⟩))).1)
  have hm := max_join_external_v20 hj hC ht he
  have hs : I\T⊆W\(C∪T) := by
    intro q hq
    obtain ⟨hqI,hqt⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqw,hqc⟩ := Finset.mem_sdiff.mp (hI hqI)
    exact Finset.mem_sdiff.mpr ⟨hqw,by simp [hqc,hqt]⟩
  exact le_trans (Finset.card_le_card hs) hm

/-- If all hit rows cover all but one bit of a group, a per-bit budget of
one permits at most two physical rows and a budget of two at most four.
Uses integer incidence, not a distinct-mask assumption. -/
theorem near_group_count_v20 {G : Family α} {I : Finset α} {q : ℕ}
    (hcap : ∀ b∈I, freq G b≤q)
    (hnear : ∀ T∈coveredRows G I, (I\T).card≤1) :
    (coveredRows G I).card≤2*q := by
  classical
  let A := coveredRows G I
  change A.card≤2*q
  have hAG : A⊆G := fun T hT=>(covered_iff_v20.mp hT).1
  have hinc : (∑ T∈A,traceRankV48 I T)≤q*I.card := by
    rw [incidence_sum_v48]
    calc
      _ ≤ ∑ _b∈I,q := Finset.sum_le_sum (fun b hb=>le_trans (freq_mono hAG b) (hcap b hb))
      _ = _ := by simp [Nat.mul_comm]
  by_cases hI : I.card≤1
  · have hc := covered_le_incidence_v14 G I
    have hsum : (∑ b∈I,freq G b)≤q*I.card := by
      calc
        _ ≤ ∑ _b∈I,q := Finset.sum_le_sum hcap
        _ = _ := by simp [Nat.mul_comm]
    have hq := Nat.mul_le_mul_left q hI
    simp at hq
    change A.card≤_ at hc
    omega
  · have hlow : A.card*(I.card-1)≤∑ T∈A,traceRankV48 I T := by
      calc
        _ = ∑ _T∈A,(I.card-1) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun T hT=>by
          have h := rank_complement_v48 I T
          have hn := hnear T hT
          omega)
    apply Classical.byContradiction
    intro hn
    have hA : 2*q+1≤A.card := by omega
    have h1 := Nat.mul_le_mul_right (I.card-1) hA
    have h2 : q*I.card≤q*(2*(I.card-1)) := Nat.mul_le_mul_left q (by omega)
    -- Linearize the two products using distributivity.
    have he : q*(2*(I.card-1))=(2*q)*(I.card-1) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2]
    rw [he] at h2
    rw [Nat.add_mul,one_mul] at h1
    omega

/-- Removing all the rows of a disjoint class containing almost all of a
one-budget group leaves at most one positive row on that group. -/
theorem one_budget_after_near_v20 {G B : Family α} {I T : Finset α}
    (hBG : B⊆G) (hT : T∈G) (hTB : T∉B)
    (hcap : ∀ b∈I,freq G b≤1) (hnear : (I\T).card≤1) :
    (coveredRows B I).card≤1 := by
  classical
  have hmiss : coveredRows B I⊆coveredRows B (I\T) := by
    intro U hU
    obtain ⟨hu,b,hb,hbu⟩ := covered_iff_v20.mp hU
    have hbt : b∉T := by
      intro hbt
      have hne : T≠U := fun e=>hTB (e.symm ▸ hu)
      have hs : ({T,U}:Family α)⊆column G b := by
        intro V hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨hT,hbt⟩
        · exact Finset.mem_filter.mpr ⟨hBG hu,hbu⟩
      have hc := Finset.card_le_card hs
      simp [hne] at hc
      change 2≤freq G b at hc
      have hh := hcap b hb
      omega
    exact covered_iff_v20.mpr ⟨hu,b,Finset.mem_sdiff.mpr ⟨hb,hbt⟩,hbu⟩
  have hc := Finset.card_le_card hmiss
  have hh := covered_le_incidence_v14 B (I\T)
  have hsum : (∑ b∈I\T,freq B b)≤(I\T).card := by
    calc
      _ ≤ ∑ _b∈I\T,(1:ℕ) := Finset.sum_le_sum (fun b hb=>le_trans (freq_mono hBG b) (hcap b (Finset.mem_sdiff.mp hb).1))
      _ = _ := by simp
  omega

/-- The zero-budget conclusion of the same argument when T covers I. -/
theorem one_budget_after_full_v20 {G B : Family α} {I T : Finset α}
    (hBG : B⊆G) (hT : T∈G) (hTB : T∉B)
    (hcap : ∀ b∈I,freq G b≤1) (hfull : I⊆T) :
    (coveredRows B I).card=0 := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<(coveredRows B I).card by omega)
  obtain ⟨hu,b,hb,hbu⟩ := covered_iff_v20.mp hU
  have hne : T≠U := fun e=>hTB (e.symm ▸ hu)
  have hs : ({T,U}:Family α)⊆column G b := by
    intro V hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hT,hfull hb⟩
    · exact Finset.mem_filter.mpr ⟨hBG hu,hbu⟩
  have hc := Finset.card_le_card hs
  simp [hne] at hc
  change 2≤freq G b at hc
  have hh := hcap b hb
  omega

/-- Three-maxima arithmetic. n_i counts residual rows carrying private
coordinate i; c_i counts private-free rows hitting the group omitted only
by maximum i. Bounds include all multiplicities and all overlaps. -/
theorem three_max_arithmetic_v20 {n1 n2 n3 c1 c2 c3 : ℕ}
    (hn1 : n1≤2) (hn2 : n2≤2) (hn3 : n3≤2)
    (hc1 : c1≤2) (hc2 : c2≤2) (hc3 : c3≤2)
    (h1 : 0<n1 → c2≤1 ∧ c3≤1)
    (h2 : 0<n2 → c1≤1 ∧ c3≤1)
    (h3 : 0<n3 → c1≤1 ∧ c2≤1)
    (h12 : 0<n1 → 0<n2 → c3=0)
    (h13 : 0<n1 → 0<n3 → c2=0)
    (h23 : 0<n2 → 0<n3 → c1=0) :
    n1+n2+n3+c1+c2+c3≤6 := by
  by_cases a : 0<n1 <;> by_cases b : 0<n2 <;> by_cases c : 0<n3
  all_goals try have ha := h1 a
  all_goals try have hb := h2 b
  all_goals try have hc := h3 c
  all_goals try have hab := h12 a b
  all_goals try have hac := h13 a c
  all_goals try have hbc := h23 b c
  all_goals omega

/-- Two-maxima arithmetic: one side is full; no private-free residual
class can have more than one physical member. -/
theorem two_max_arithmetic_v20 {n1 n2 c : ℕ} (h1:n1≤4) (h2:n2≤4)
    (hc:c≤1) (hfull:n1≤2 ∨ n2≤2) : 2+n1+n2+c≤9 := by
  rcases hfull with h|h <;> omega


theorem rank_budget_v20 {G : Family α} {I : Finset α} {q : ℕ}
    (hcap : ∀ b∈I, freq G b≤q) : (coveredRows G I).card≤I.card*q := by
  classical
  have h := covered_le_incidence_v14 G I
  calc
    _ ≤ ∑ b∈I,freq G b := h
    _ ≤ ∑ _b∈I,q := Finset.sum_le_sum hcap
    _ = _ := by simp

theorem private_group_cap_v20 {G : Family α} {I : Finset α} {q : ℕ}
    (hI : I.card≤1) (hcap : ∀ b∈I, freq G b≤q) : (coveredRows G I).card≤q := by
  have h := rank_budget_v20 hcap
  have ht := Nat.mul_le_mul_right q hI
  simp at ht
  omega

/-- An outside witness yields a near-full join even if the row does not
itself touch the designated omitted group. -/
theorem external_group_near_v20 {K : Family α} {W C I T : Finset α} {x : α}
    (hj : CrownJoinV13 K W) (hC : MaxProjectionV13 K W C)
    (hI : I⊆W\C) (hT : T∈K) (hxW : x∈W) (hxT : x∈T) (hxC : x∉C) : (I\T).card≤1 := by
  have h := max_join_external_v20 hj hC hT (by
    intro hsub
    exact hxC (Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hxT,hxW⟩))).1)
  have hs : I\T⊆W\(C∪T) := by
    intro b hb
    obtain ⟨hbI,hbT⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbW,hbC⟩ := Finset.mem_sdiff.mp (hI hbI)
    exact Finset.mem_sdiff.mpr ⟨hbW,by simp [hbC,hbT]⟩
  exact le_trans (Finset.card_le_card hs) h

theorem external_group_full_v20 {K : Family α} {W C I T : Finset α} {x y : α}
    (hj : CrownJoinV13 K W) (hC : MaxProjectionV13 K W C)
    (hI : I⊆W\C) (hT : T∈K) (hxW : x∈W) (hxT : x∈T) (hxC : x∉C)
    (hyW : y∈W) (hyC : y∉C) (hyT : y∉T) (hyI : y∉I) : I⊆T := by
  have h := max_join_external_v20 hj hC hT (by
    intro hsub
    exact hxC (Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hxT,hxW⟩))).1)
  intro b hb
  apply Classical.byContradiction
  intro hn
  obtain ⟨hbW,hbC⟩ := Finset.mem_sdiff.mp (hI hb)
  have hne : b≠y := fun e=>hyI (e ▸ hb)
  have htwo := two_missing_v20 (T:=C∪T) hbW hyW hne (by simp [hbC,hn]) (by simp [hyC,hyT])
  omega

/-- A finite family covered by six subfamilies is bounded by their summed
physical cardinalities (the subfamilies need not be disjoint). -/
theorem six_cover_v20 {G A B C D E F : Family α}
    (h : G⊆((((A∪B)∪C)∪D)∪E)∪F) : G.card≤A.card+B.card+C.card+D.card+E.card+F.card := by
  have h0 := Finset.card_le_card h
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A∪B) C
  have h3 := Finset.card_union_add_card_inter ((A∪B)∪C) D
  have h4 := Finset.card_union_add_card_inter (((A∪B)∪C)∪D) E
  have h5 := Finset.card_union_add_card_inter ((((A∪B)∪C)∪D)∪E) F
  omega


end Frankl78
