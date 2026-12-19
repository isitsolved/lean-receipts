import Frankl78.Deletion


namespace Frankl78
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def scheduleMiss (I : Finset ι) (row : ι → Finset α) (b : α) : Finset ι :=
  I.filter (fun i => b ∉ row i)

def ScheduleTransfer (A : Family α) (V : Finset α) (Q : Finset ι)
    (E : α → Finset ι) (r : α → ℕ) (L : ℕ) (x : α) (w : ι → α) : Prop :=
  ∀ b ∈ V, r b < L → ∀ i ∈ Q, ∀ B ∈ A,
    x ∈ B → w i ∉ B → b ∉ B → i ∉ E b →
    ∃ c ∈ V, E b ⊆ E c ∧ i ∈ E c ∧ column A b ⊆ column A c ∧ r c ≤ r b

/-- A transfer can lose at most the number of extra lower occurrences. -/
theorem schedule_miss_loss {A : Family α} {I : Finset ι} {row : ι → Finset α}
    (hrows : ∀ i ∈ I, row i ∈ A) (hinj : Set.InjOn row (↑I : Set ι))
    {b c : α} (hcol : column A b ⊆ column A c) :
    (scheduleMiss I row b).card + freq A b ≤
      (scheduleMiss I row c).card + freq A c := by
  classical
  let X := scheduleMiss I row b
  let Y := scheduleMiss I row c
  let D := X \ Y
  have hd : D.image row ⊆ column A c \ column A b := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    have hh := Finset.mem_sdiff.mp hi
    have hm := Finset.mem_filter.mp hh.1
    have hc : c ∈ row i := by
      by_contra hc
      exact hh.2 (Finset.mem_filter.mpr ⟨hm.1,hc⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrows i hm.1,hc⟩,
      fun hb => hm.2 (Finset.mem_filter.mp hb).2⟩
  have hi : (D.image row).card = D.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    exact hinj (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1 he
  have hcard := Finset.card_le_card hd
  rw [hi] at hcard
  have hf := Finset.card_sdiff_add_card_eq_card hcol
  change (column A c \ column A b).card + freq A b = freq A c at hf
  have hXY : X ⊆ Y ∪ D := by
    intro i hi
    by_cases hj : i ∈ Y
    · exact Finset.mem_union.mpr (Or.inl hj)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hi,hj⟩))
  have hXYc := Finset.card_le_card hXY
  have hsum := Finset.card_union_add_card_inter Y D
  change X.card + freq A b ≤ Y.card + freq A c
  omega

/-- Strengthened reserve bound for an arbitrary fixed set S of unused
positions contained in E(b). Choose a violating coordinate minimizing
its number of uncovered positions; the transfer strictly improves it. -/
theorem schedule_reserve_bound {A : Family α} {V : Finset α} {Q I S : Finset ι}
    {E : α → Finset ι} {r : α → ℕ} {L M : ℕ} {x : α} {w : ι → α}
    {row : ι → Finset α}
    (hI : I ⊆ Q) (hS : S ⊆ Q) (hdis : Disjoint I S)
    (hrows : ∀ i ∈ I, row i ∈ A ∧ x ∈ row i ∧ w i ∉ row i)
    (hinj : Set.InjOn row (↑I : Set ι))
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hreserve : ∀ b ∈ V, (Q ∩ E b).card ≤ r b)
    (htrans : ScheduleTransfer A V Q E r L x w)
    {b : α} (hb : b ∈ V) (hrb : r b < L) (hSb : S ⊆ E b) :
    (scheduleMiss I row b).card + S.card ≤ r b := by
  classical
  by_contra hn
  let bad := V.filter (fun c => r c < L ∧ S ⊆ E c ∧
    r c < (scheduleMiss I row c).card + S.card)
  let gaps := bad.image (fun c => Q \ E c)
  have hbad : b ∈ bad := Finset.mem_filter.mpr ⟨hb,hrb,hSb,by omega⟩
  have hgn : gaps.Nonempty := ⟨Q \ E b,Finset.mem_image.mpr ⟨b,hbad,rfl⟩⟩
  obtain ⟨U,hU,hmin⟩ := exists_min_rank gaps hgn
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hU
  have ha' := Finset.mem_filter.mp ha
  have haV : a ∈ V := ha'.1
  have haL : r a < L := ha'.2.1
  have haS : S ⊆ E a := ha'.2.2.1
  have hviol : r a < (scheduleMiss I row a).card + S.card := ha'.2.2.2
  let X := scheduleMiss I row a
  have hXI : X ⊆ I := fun i hi => (Finset.mem_filter.mp hi).1
  have hXS : Disjoint X S := Finset.disjoint_left.mpr
    (fun i hi hs => (Finset.disjoint_left.mp hdis) (hXI hi) hs)
  have hex : ∃ i ∈ X, i ∉ E a := by
    by_contra hno
    have hsub : X ∪ S ⊆ Q ∩ E a := by
      intro i hi
      rcases Finset.mem_union.mp hi with hx | hs
      · refine Finset.mem_inter.mpr ⟨hI (hXI hx),?_⟩
        by_contra hne
        exact hno ⟨i,hx,hne⟩
      · exact Finset.mem_inter.mpr ⟨hS hs,haS hs⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hXS] at hc
    have hr := hreserve a haV
    change r a < X.card + S.card at hviol
    omega
  obtain ⟨i,hi,hiE⟩ := hex
  have hiI := hXI hi
  have hiQ := hI hiI
  have hrow := hrows i hiI
  have hmiss := (Finset.mem_filter.mp hi).2
  obtain ⟨c,hc,hEc,hiEc,hcol,hrc⟩ :=
    htrans a haV haL i hiQ (row i) hrow.1 hrow.2.1 hrow.2.2 hmiss hiE
  have hloss := schedule_miss_loss (fun j hj => (hrows j hj).1) hinj hcol
  have hfa := hlevels a haV
  have hfc := hlevels c hc
  have hcBad : c ∈ bad := Finset.mem_filter.mpr ⟨hc,by omega,
    fun j hj => hEc (haS hj),by omega⟩
  have hsmall : Q \ E c ⊆ (Q \ E a).erase i := by
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_sdiff.mpr ⟨hj'.1,?_⟩⟩
    · intro heq
      exact hj'.2 (heq.symm ▸ hiEc)
    · exact fun h => hj'.2 (hEc h)
  have hci := Finset.card_le_card hsmall
  have hia : i ∈ Q \ E a := Finset.mem_sdiff.mpr ⟨hiQ,hiE⟩
  have hec := Finset.card_erase_add_one hia
  have hminc := hmin (Q \ E c) (Finset.mem_image.mpr ⟨c,hcBad,rfl⟩)
  rw [← he] at hminc
  omega

/-- An unperformed action has a legal surviving row. -/
theorem schedule_next_row {A : Family α} {V : Finset α} {Q I : Finset ι}
    {E : α → Finset ι} {r : α → ℕ} {L M : ℕ} {x : α} {w : ι → α}
    {row : ι → Finset α} {i : ι}
    (hI : I ⊆ Q) (hi : i ∈ Q) (hiI : i ∉ I) (hQ : Q.card = L)
    (hrows : ∀ j ∈ I, row j ∈ A ∧ x ∈ row j ∧ w j ∉ row j)
    (hinj : Set.InjOn row (↑I : Set ι)) (hx : freq A x = M)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hreserve : ∀ b ∈ V, (Q ∩ E b).card ≤ r b)
    (hguard : ∀ j ∈ Q, w j ∈ V ∧ (r (w j) < L → j ∈ E (w j)))
    (htrans : ScheduleTransfer A V Q E r L x w) :
    ∃ B ∈ A \ I.image row, x ∈ B ∧ w i ∉ B := by
  classical
  have hw := hguard i hi
  have hgap : (scheduleMiss I row (w i)).card < r (w i) := by
    by_cases hr : r (w i) < L
    · have hsi : ({i} : Finset ι) ⊆ Q := by simpa using hi
      have hdi : Disjoint I ({i} : Finset ι) := by
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        have he : j = i := Finset.mem_singleton.mp hj'
        exact hiI (he ▸ hj)
      have hse : ({i} : Finset ι) ⊆ E (w i) := by simpa using hw.2 hr
      have hc := schedule_reserve_bound hI hsi hdi hrows hinj hlevels hreserve htrans hw.1 hr hse
      simp at hc
      omega
    · have hsub : I ⊆ Q.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun he => hiI (he ▸ hj),hI hj⟩
      have hc := Finset.card_le_card hsub
      have he := Finset.card_erase_add_one hi
      have hm : (scheduleMiss I row (w i)).card ≤ I.card :=
        Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).1)
      omega
  by_contra hn
  let X := scheduleMiss I row (w i)
  have hsub : column A x ⊆ column A (w i) ∪ X.image row := by
    intro B hB
    have hb := Finset.mem_filter.mp hB
    by_cases hwB : w i ∈ B
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hb.1,hwB⟩))
    · have hd : B ∈ I.image row := by
        by_contra hd
        exact hn ⟨B,Finset.mem_sdiff.mpr ⟨hb.1,hd⟩,hb.2,hwB⟩
      obtain ⟨j,hj,hjB⟩ := Finset.mem_image.mp hd
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨j,Finset.mem_filter.mpr ⟨hj,fun h => hwB (hjB ▸ h)⟩,hjB⟩))
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter (column A (w i)) (X.image row)
  have hix : (X.image row).card = X.card := by
    apply Finset.card_image_of_injOn
    intro j hj k hk he
    exact hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1 he
  have hl := hlevels (w i) hw.1
  change (column A x).card = M at hx
  change (column A (w i)).card + r (w i) = M at hl
  change X.card < r (w i) at hgap
  omega

/-- Guarded classes inherit membership through a union operand. -/
theorem guarded_operand (G : Family α) (x w : α) :
    OperandClass G (fun B => x ∈ B ∧ w ∉ B) := by
  intro A hA B hB h
  have ha : w ∉ A := fun hw => h.2 (Finset.mem_union.mpr (Or.inl hw))
  have hb : w ∉ B := fun hw => h.2 (Finset.mem_union.mpr (Or.inr hw))
  rcases Finset.mem_union.mp h.1 with hx | hx
  · exact Or.inl ⟨hx,ha⟩
  · exact Or.inr ⟨hx,hb⟩

/-- Construct the entire packet by induction on the set of assigned positions. -/
theorem realize_schedule {A : Family α} {V : Finset α} {Q : Finset ι}
    {E : α → Finset ι} {r : α → ℕ} {L M : ℕ} {x : α} {w : ι → α}
    (hA : UC A) (hQ : Q.card = L) (hx : freq A x = M)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hreserve : ∀ b ∈ V, (Q ∩ E b).card ≤ r b)
    (hguard : ∀ j ∈ Q, w j ∈ V ∧ (r (w j) < L → j ∈ E (w j)))
    (htrans : ScheduleTransfer A V Q E r L x w)
    (I : Finset ι) (hI : I ⊆ Q) :
    ∃ row : ι → Finset α, Set.InjOn row (↑I : Set ι) ∧
      (∀ j ∈ I, row j ∈ A ∧ x ∈ row j ∧ w j ∉ row j) ∧
      UC (A \ I.image row) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · simp
    · simpa using hA
  | @insert i I hiI ih =>
    have hiQ : i ∈ Q := hI (Finset.mem_insert_self _ _)
    have hIQ : I ⊆ Q := fun j hj => hI (Finset.mem_insert.mpr (Or.inr hj))
    obtain ⟨row,hinj,hrows,hGU⟩ := ih hIQ
    let G := A \ I.image row
    let C := G.filter (fun B => x ∈ B ∧ w i ∉ B)
    obtain ⟨B,hB,hBx,hBw⟩ := schedule_next_row hIQ hiQ hiI hQ hrows hinj hx hlevels hreserve hguard htrans
    have hCn : C.Nonempty := ⟨B,Finset.mem_filter.mpr ⟨hB,hBx,hBw⟩⟩
    obtain ⟨R,hR,hmin⟩ := exists_min_rank C hCn
    have hr := Finset.mem_filter.mp hR
    have hrG : R ∈ G := hr.1
    have hrA := (Finset.mem_sdiff.mp hrG).1
    have hrnot := (Finset.mem_sdiff.mp hrG).2
    let row' := Function.update row i R
    have hsame : ∀ j ∈ I, row' j = row j := by
      intro j hj
      have hji : j ≠ i := fun h => hiI (h ▸ hj)
      simp [row',hji]
    have hnew : row' i = R := by simp [row']
    have hEq : I.image row' = I.image row := by
      ext T
      constructor
      · intro hT
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hT
        exact Finset.mem_image.mpr ⟨j,hj,(hsame j hj).symm.trans he⟩
      · intro hT
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hT
        exact Finset.mem_image.mpr ⟨j,hj,(hsame j hj).trans he⟩
    have himage : (insert i I).image row' = insert R (I.image row) := by
      rw [Finset.image_insert,hnew,hEq]
    refine ⟨row', ?_, ?_, ?_⟩
    · intro j hj k hk he
      rcases Finset.mem_insert.mp hj with hj' | hj
      · subst j
        rcases Finset.mem_insert.mp hk with hk' | hk
        · subst k; rfl
        · exact False.elim (hrnot (Finset.mem_image.mpr ⟨k,hk,
            (hsame k hk).symm.trans (he.symm.trans hnew)⟩))
      · rcases Finset.mem_insert.mp hk with hk' | hk
        · subst k
          exact False.elim (hrnot (Finset.mem_image.mpr ⟨j,hj,
            (hsame j hj).symm.trans (he.trans hnew)⟩))
        · exact hinj hj hk ((hsame j hj).symm.trans (he.trans (hsame k hk)))
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj' | hj
      · subst j
        rw [hnew]
        exact ⟨hrA,hr.2.1,hr.2.2⟩
      · rw [hsame j hj]
        exact hrows j hj
    · have hU' : UC (G.erase R) := erase_min_class_UC hGU (guarded_operand G x (w i)) hr.2
          (fun T hT hCT => hmin T (Finset.mem_filter.mpr ⟨hT,hCT⟩))
      have he : A \ (insert i I).image row' = G.erase R := by
        rw [himage]
        ext T
        simp only [G,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
        tauto
      rw [he]
      exact hU'

/-- Exact frequency identity after deleting distinct scheduled rows. -/
theorem schedule_remaining_frequency {A : Family α} {I : Finset ι} {row : ι → Finset α}
    (hrows : ∀ i ∈ I, row i ∈ A) (hinj : Set.InjOn row (↑I : Set ι)) (b : α) :
    freq (A \ I.image row) b + I.card = freq A b + (scheduleMiss I row b).card := by
  classical
  let P := I.filter (fun i => b ∈ row i)
  have hP : P.image row = column (I.image row) b := by
    ext T
    constructor
    · intro hT
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
      have h := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,h.1,rfl⟩,h.2⟩
    · intro hT
      have h := Finset.mem_filter.mp hT
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h.1
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h.2⟩,rfl⟩
  have hi : (P.image row).card = P.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
  rw [hP] at hi
  have hsub : column (I.image row) b ⊆ column A b := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h.1
    exact Finset.mem_filter.mpr ⟨hrows i hi,h.2⟩
  have he : column (A \ I.image row) b = column A b \ column (I.image row) b := by
    ext T
    simp only [column,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [← he,hi] at hc
  have hp : P.card + (scheduleMiss I row b).card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (fun i => b ∈ row i)
  unfold freq
  omega

/-- Abstract endpoint of §8.1: the schedule hypotheses must be proved
    separately on each actual upper geometry. -/
theorem schedule_contradiction {F A : Family α} {V : Finset α} {Q : Finset ι}
    {E : α → Finset ι} {r : α → ℕ} {L M : ℕ} {x : α} {w : ι → α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card + L = 2*M+1) (hML : L < M)
    (hQ : Q.card = L) (hx : freq A x = M)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hreserve : ∀ b ∈ V, (Q ∩ E b).card ≤ r b)
    (hguard : ∀ j ∈ Q, w j ∈ V ∧ (r (w j) < L → j ∈ E (w j)))
    (htrans : ScheduleTransfer A V Q E r L x w) : False := by
  classical
  obtain ⟨row,hinj,hrows,hU⟩ := realize_schedule hA hQ hx hlevels hreserve hguard htrans Q (fun _ h => h)
  let G := A \ Q.image row
  have hsub : Q.image row ⊆ A := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    exact (hrows i hi).1
  have hci : (Q.image row).card = Q.card := Finset.card_image_of_injOn hinj
  have hGc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hci,hQ] at hGc
  change G.card + L = A.card at hGc
  have hnon : HasNonemptyMember G := nontrivial_of_card_ge_two (by omega)
  have hcap : ∀ b, freq G b ≤ M-L := by
    intro b
    have hm := freq_mono (F := G) (G := A) (fun T hT => (Finset.mem_sdiff.mp hT).1) b
    by_cases hb : b ∈ V
    · have hl := hlevels b hb
      by_cases hr : r b < L
      · have hs := schedule_reserve_bound (I := Q) (S := ∅) (fun _ h => h)
          (by simp) (by simp) hrows hinj hlevels hreserve htrans hb hr (by simp)
        simp at hs
        have he := schedule_remaining_frequency (fun i hi => (hrows i hi).1) hinj b
        change freq G b + Q.card = freq A b + (scheduleMiss Q row b).card at he
        omega
      · omega
    · exact le_trans hm (hother b hb)
  apply hF.2 G (by omega)
  exact ⟨hU,hnon,fun b hb => by have hc := hcap b; omega⟩

#print axioms schedule_reserve_bound
#print axioms schedule_next_row
#print axioms realize_schedule
#print axioms schedule_contradiction
end Frankl78
