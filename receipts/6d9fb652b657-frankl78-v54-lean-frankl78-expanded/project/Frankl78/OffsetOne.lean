import Frankl78.UpperBudget


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

def OneAssigned (K : Family α) (W : Finset α) (L : ℕ) (T : Finset α) : Prop :=
  ∃ w ∈ W, (freq K w < L+1 ∧ w ∈ T) ∨ (L+1 ≤ freq K w ∧ w ∉ T)

/-- Unassigned rows agree on every allowed guard. -/
theorem one_unassigned_agree {K : Family α} {W : Finset α} {L : ℕ} {T U : Finset α}
    (hT : ¬ OneAssigned K W L T) (hU : ¬ OneAssigned K W L U)
    {b : α} (hb : b ∈ W) : b ∈ T ↔ b ∈ U := by
  by_cases h : freq K b < L+1
  · have ht : b ∉ T := fun ht => hT ⟨b,hb,Or.inl ⟨h,ht⟩⟩
    have hu : b ∉ U := fun hu => hU ⟨b,hb,Or.inl ⟨h,hu⟩⟩
    simp [ht,hu]
  · have ht : b ∈ T := by
      by_contra hn
      exact hT ⟨b,hb,Or.inr ⟨by omega,hn⟩⟩
    have hu : b ∈ U := by
      by_contra hn
      exact hU ⟨b,hb,Or.inr ⟨by omega,hn⟩⟩
    simp [ht,hu]

/-- Choose one representative of each occupied fibre, retaining every bad row
    when each fibre contains at most one bad row. -/
theorem reserve_fibre_reps {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (f : β → γ) (bad : β → Prop)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, bad a → bad b → f a = f b → a = b) :
    ∃ R : Finset β, R ⊆ S ∧ R.card ≤ (S.image f).card ∧
      (∀ a ∈ S, bad a → a ∈ R) ∧ (∀ a ∈ S, ∃ b ∈ R, f b = f a) := by
  classical
  have pick : ∀ y ∈ S.image f, ∃ a ∈ S, f a = y ∧
      ∀ b ∈ S, bad b → f b = y → b = a := by
    intro y hy
    by_cases h : ∃ a ∈ S, bad a ∧ f a = y
    · obtain ⟨a,ha,hba,hfa⟩ := h
      exact ⟨a,ha,hfa,fun b hb hbb hfb => huniq b hb a ha hbb hba (hfb.trans hfa.symm)⟩
    · obtain ⟨a,ha,hfa⟩ := Finset.mem_image.mp hy
      exact ⟨a,ha,hfa,fun b hb hbb hfb => False.elim (h ⟨b,hb,hbb,hfb⟩)⟩
  let rep : {y // y ∈ S.image f} → β := fun y => Classical.choose (pick y.1 y.2)
  have hre : ∀ y, rep y ∈ S ∧ f (rep y) = y.1 ∧
      ∀ b ∈ S, bad b → f b = y.1 → b = rep y :=
    fun y => Classical.choose_spec (pick y.1 y.2)
  let R := (S.image f).attach.image rep
  have hsub : R ⊆ S := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    exact (hre y).1
  have hc : R.card ≤ (S.image f).card := by
    calc
      R.card ≤ (S.image f).attach.card := Finset.card_image_le
      _ = (S.image f).card := by simp
  refine ⟨R,hsub,hc,?_,?_⟩
  · intro a ha hb
    let y : {y // y ∈ S.image f} := ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    exact Finset.mem_image.mpr ⟨y,by simp, ((hre y).2.2 a ha hb rfl).symm⟩
  · intro a ha
    let y : {y // y ∈ S.image f} := ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    exact ⟨rep y,Finset.mem_image.mpr ⟨y,by simp,rfl⟩,(hre y).2.1⟩

/-- A one-hit reserve protects the budget against the extra unit δ=1. -/
theorem one_reserve_budget {K Q P : Family α} {b : α} {r : ℕ}
    (hQ : Q ⊆ K \ P) (hbound : freq K b ≤ r+1)
    (hhit : (column K b).Nonempty → ∃ T ∈ P, T ∈ column K b) :
    (Q ∩ column K b).card ≤ r := by
  classical
  by_cases hn : (column K b).Nonempty
  · obtain ⟨T,hTP,hTb⟩ := hhit hn
    have hsub : Q ∩ column K b ⊆ (column K b).erase T := by
      intro U hU
      have hu := Finset.mem_inter.mp hU
      refine Finset.mem_erase.mpr ⟨?_,hu.2⟩
      intro he
      exact (Finset.mem_sdiff.mp (hQ hu.1)).2 (he.symm ▸ hTP)
    have hc := Finset.card_le_card hsub
    have ht := Finset.card_erase_add_one hTb
    change (column K b).card ≤ r+1 at hbound
    omega
  · have he : column K b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

/-- If a reserve is small, contains all unassigned tags and hits every
    nonempty varying column, L admissible distinct positions exist. -/
theorem one_select_positions {K P : Family α} {V W : Finset α} {L : ℕ}
    (hP : P ⊆ K) (hsize : P.card+L ≤ K.card)
    (hbad : ∀ T ∈ K, ¬ OneAssigned K W L T → T ∈ P)
    (hhit : ∀ b ∈ V, (column K b).Nonempty → ∃ T ∈ P, T ∈ column K b) :
    ∃ Q : Family α, Q ⊆ K \ P ∧ Q.card = L ∧
      (∀ T ∈ Q, OneAssigned K W L T) ∧
      (∀ b ∈ V, ∀ r : ℕ, freq K b ≤ r+1 → (Q ∩ column K b).card ≤ r) := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K \ P) L (by omega)
  refine ⟨Q,hQ,hQc,?_,?_⟩
  · intro T hT
    have ht := Finset.mem_sdiff.mp (hQ hT)
    by_contra hn
    exact ht.2 (hbad T ht.1 hn)
  · intro b hb r hr
    exact one_reserve_budget hQ hr (hhit b hb)

/-- No exceptional upper row: reserve one hit per nonempty guard column
    and the possible unique unassigned tag. -/
theorem one_reserve_no_exception {K : Family α} {V : Finset α} {x : α} {L : ℕ}
    (hxV : x ∈ V) (hx : ∀ T ∈ K, x ∉ T)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T = U) :
    ∃ P : Family α, P ⊆ K ∧ P.card ≤ V.card ∧
      (∀ T ∈ K, ¬ OneAssigned K (V.erase x) L T → T ∈ P) ∧
      (∀ b ∈ V, (column K b).Nonempty → ∃ T ∈ P, T ∈ column K b) := by
  classical
  let W := V.erase x
  let W' := W.filter (fun b => (column K b).Nonempty)
  let rep : {b // b ∈ W'} → Finset α := fun b =>
    Classical.choose (Finset.mem_filter.mp b.2).2
  have hr : ∀ b, rep b ∈ column K b.1 := fun b =>
    Classical.choose_spec (Finset.mem_filter.mp b.2).2
  let P0 := W'.attach.image rep
  let Z := K.filter (fun T => ¬ OneAssigned K W L T)
  let P := P0 ∪ Z
  have h0 : P0 ⊆ K := by
    intro T hT
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.mem_filter.mp (hr b)).1
  have hzc : Z.card ≤ 1 := by
    by_cases hn : Z.Nonempty
    · obtain ⟨T,hT⟩ := hn
      have ht := Finset.mem_filter.mp hT
      have hsub : Z ⊆ ({T} : Family α) := by
        intro U hU
        have hu := Finset.mem_filter.mp hU
        have he : U = T := hdet U hu.1 T ht.1 (by
          intro b hb
          by_cases he : b = x
          · subst b; simp [hx U hu.1,hx T ht.1]
          · exact one_unassigned_agree hu.2 ht.2 (Finset.mem_erase.mpr ⟨he,hb⟩))
        simp [he]
      simpa using Finset.card_le_card hsub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hc0 : P0.card ≤ W'.card := by
    calc
      P0.card ≤ W'.attach.card := Finset.card_image_le
      _ = W'.card := by simp
  have hcW : W'.card ≤ W.card := Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).1)
  have hc := Finset.card_erase_add_one hxV
  have hu := Finset.card_union_add_card_inter P0 Z
  have hPc : P.card ≤ V.card := by
    change (P0 ∪ Z).card ≤ V.card
    change W.card+1 = V.card at hc
    omega
  refine ⟨P,?_,hPc,?_,?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with ht | ht
    · exact h0 ht
    · exact (Finset.mem_filter.mp ht).1
  · intro T hT hn
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hT,hn⟩))
  · intro b hb hn
    have hbx : b ≠ x := by
      intro he
      subst b
      obtain ⟨T,hT⟩ := hn
      have ht := Finset.mem_filter.mp hT
      exact hx T ht.1 ht.2
    let b' : {b // b ∈ W'} := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbx,hb⟩,hn⟩⟩
    exact ⟨rep b',Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨b',by simp,rfl⟩)),hr b'⟩

/-- A singleton exception X: joining the x-free rows to X gives at most
    d-|X∩V|+2 images. Each selected image omits a varying point outside X. -/
theorem one_join_image_bound {H K : Family α} {V : Finset α}
    {R : α → Finset α} {top X : Finset α} {x : α}
    (hH : UC H) (hK : K ⊆ H) (hX : X ∈ K) (hxX : x ∈ X)
    (huniq : ∀ T ∈ K, x ∈ T → T = X)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (hpart : ∀ T ∈ H, T = top ∨ T ∈ K ∨ ∃ b ∈ V, T = R b) :
    ((K.erase X).image (fun T => T ∪ X)).card ≤ (V \ X).card+2 := by
  classical
  let S := (V \ X).image R
  have hsub : (K.erase X).image (fun T => T ∪ X) ⊆ insert X (insert top S) := by
    intro U hU
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hU
    have hJ := hH T (hK (Finset.mem_erase.mp hT).2) X (hK hX)
    rcases hpart (T ∪ X) hJ with ht | hk | ⟨b,hb,he⟩
    · rw [ht]; simp
    · have he := huniq (T ∪ X) hk (Finset.mem_union.mpr (Or.inr hxX))
      rw [he]; simp
    · have hbx : b ∉ X := fun hn => (hR b hb).2.1 (he ▸ Finset.mem_union.mpr (Or.inr hn))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨b,Finset.mem_sdiff.mpr ⟨hb,hbx⟩,he.symm⟩))))
  have hc := Finset.card_le_card hsub
  have h1 : (insert X (insert top S)).card ≤ (insert top S).card+1 := Finset.card_insert_le _ _
  have h2 : (insert top S).card ≤ S.card+1 := Finset.card_insert_le _ _
  have h3 : S.card ≤ (V \ X).card := Finset.card_image_le
  omega

/-- The one-exception reserve, using one representative per join fibre.
    X itself is reserved, so all coordinates in X receive a hit. -/
theorem one_reserve_single_exception {K : Family α} {V : Finset α} {X : Finset α} {x : α} {L : ℕ}
    (hxV : x ∈ V) (hX : X ∈ K) (hxX : x ∈ X)
    (huniq : ∀ T ∈ K, x ∈ T → T = X)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T = U) :
    ∃ P : Family α, P ⊆ K ∧ P.card ≤ ((K.erase X).image (fun T => T ∪ X)).card+1 ∧
      (∀ T ∈ K, ¬ OneAssigned K ((V ∩ X).erase x) L T → T ∈ P) ∧
      (∀ b ∈ V, (column K b).Nonempty → ∃ T ∈ P, T ∈ column K b) := by
  classical
  let S := K.erase X
  let W := (V ∩ X).erase x
  have hxfree : ∀ T ∈ S, x ∉ T := by
    intro T hT hxT
    have ht := Finset.mem_erase.mp hT
    exact ht.1 (huniq T ht.2 hxT)
  have hbad : ∀ T ∈ S, ∀ U ∈ S, ¬ OneAssigned K W L T → ¬ OneAssigned K W L U →
      T ∪ X = U ∪ X → T = U := by
    intro T hT U hU ht hu he
    apply hdet T (Finset.mem_erase.mp hT).2 U (Finset.mem_erase.mp hU).2
    intro b hb
    by_cases hbx : b ∈ X
    · by_cases h : b = x
      · subst b; simp [hxfree T hT,hxfree U hU]
      · exact one_unassigned_agree ht hu (Finset.mem_erase.mpr ⟨h,Finset.mem_inter.mpr ⟨hb,hbx⟩⟩)
    · have h : b ∈ T ∪ X ↔ b ∈ U ∪ X := by rw [he]
      simpa [Finset.mem_union,hbx] using h
  obtain ⟨P0,hP0,hc,hbad0,hcover⟩ := reserve_fibre_reps S (fun T => T ∪ X)
    (fun T => ¬ OneAssigned K W L T) hbad
  let P := insert X P0
  refine ⟨P,?_,?_,?_,?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with he | ht
    · simpa [he] using hX
    · exact (Finset.mem_erase.mp (hP0 ht)).2
  · have hi : P.card ≤ P0.card+1 := Finset.card_insert_le _ _
    dsimp only [S] at *; omega
  · intro T hT ht
    by_cases he : T = X
    · simp [P,he]
    · exact Finset.mem_insert.mpr (Or.inr (hbad0 T (Finset.mem_erase.mpr ⟨he,hT⟩) ht))
  · intro b hb hn
    by_cases hbx : b ∈ X
    · exact ⟨X,Finset.mem_insert_self _ _,Finset.mem_filter.mpr ⟨hX,hbx⟩⟩
    · obtain ⟨T,hT⟩ := hn
      have ht := Finset.mem_filter.mp hT
      have hne : T ≠ X := fun he => hbx (he ▸ ht.2)
      obtain ⟨U,hU,he⟩ := hcover T (Finset.mem_erase.mpr ⟨hne,ht.1⟩)
      have hUb : b ∈ U := by
        have hJ : b ∈ U ∪ X := he.symm ▸ Finset.mem_union.mpr (Or.inl ht.2)
        exact (Finset.mem_union.mp hJ).resolve_right hbx
      exact ⟨U,Finset.mem_insert.mpr (Or.inr hU),Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (hP0 hU)).2,hUb⟩⟩

/-- A protected set of guards plus a one-hit reserve realizes the V6 schedule. -/
theorem one_offset_from_reserve {F A H K P : Family α} {V W : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ} {L M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card+L=2*M+1) (hML : L < M) (hx : freq A x=M)
    (hlevels : ∀ b ∈ V, freq A b+r b=M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hbound : ∀ b ∈ V, freq K b ≤ r b+1)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T=top ∨ T ∈ K ∨ ∃ c ∈ V, T=R c)
    (hW : W ⊆ V) (hprotect : ∀ w ∈ W, ∀ T ∈ K, x ∈ T → w ∈ T)
    (hpair : 2*L < K.card) (hP : P ⊆ K) (hPc : P.card+L ≤ K.card)
    (hbad : ∀ T ∈ K, ¬ OneAssigned K W L T → T ∈ P)
    (hhit : ∀ b ∈ V, (column K b).Nonempty → ∃ T ∈ P, T ∈ column K b) : False := by
  classical
  obtain ⟨Q,hQ,hQc,hassigned,hres⟩ := one_select_positions hP hPc hbad hhit
  have hQK : Q ⊆ K := fun i hi => (Finset.mem_sdiff.mp (hQ hi)).1
  let w : Finset α → α := fun i => if h : OneAssigned K W L i then Classical.choose h else x
  have hchoose : ∀ i ∈ Q, w i ∈ W ∧
      ((freq K (w i) < L+1 ∧ w i ∈ i) ∨ (L+1 ≤ freq K (w i) ∧ w i ∉ i)) := by
    intro i hi
    have h := hassigned i hi
    simpa only [w,dif_pos h] using Classical.choose_spec h
  have hreserve : ∀ b ∈ V, (Q ∩ column K b).card ≤ r b := fun b hb => hres b hb (r b) (hbound b hb)
  have hguard : ∀ i ∈ Q, w i ∈ V ∧ (r (w i) < L → i ∈ column K (w i)) := by
    intro i hi
    have hw := hchoose i hi
    refine ⟨hW hw.1,?_⟩
    intro hr
    rcases hw.2 with hlo | hhi
    · exact Finset.mem_filter.mpr ⟨hQK hi,hlo.2⟩
    · have hb := hbound (w i) (hW hw.1)
      omega
  have hkind : ∀ i ∈ Q, w i ∈ V ∧ (i ∈ column K (w i) ∨ L+1 ≤ freq K (w i)) := by
    intro i hi
    have hw := hchoose i hi
    refine ⟨hW hw.1,?_⟩
    rcases hw.2 with hlo | hhi
    · exact Or.inl (Finset.mem_filter.mpr ⟨hQK hi,hlo.2⟩)
    · exact Or.inr hhi.1
  have htrans : ScheduleTransfer A V Q (column K) r L x w := by
    apply schedule_transfer_from_thresholds (δ := 1) (M := M) hAbs hK hR htop hpart hlevels hbound hkind
    intro b hb hr i hi B hB hxB hwB hbB hiE
    have hw := hchoose i hi
    have hT : ∃ T ∈ K, w i ∉ T ∧ b ∉ T := by
      rcases hw.2 with hlo | hhi
      · have hsum : freq K b+freq K (w i) < K.card := by
          have hh := hbound b hb
          omega
        obtain ⟨T,hT,hbT,hwT⟩ := common_omission_of_sum_lt K b (w i) hsum
        exact ⟨T,hT,hwT,hbT⟩
      · exact ⟨i,hQK hi,hhi.2,fun h => hiE (Finset.mem_filter.mpr ⟨hQK hi,h⟩)⟩
    obtain ⟨T,hT,hwT,hbT⟩ := hT
    refine ⟨T,hT,hwT,hbT,?_⟩
    intro hJ
    have hhitw := hprotect (w i) hw.1 (B ∪ T) hJ (Finset.mem_union.mpr (Or.inl hxB))
    exact (Finset.mem_union.mp hhitw).elim hwB hwT
  exact schedule_contradiction hF hA hsmall hsize hML hQc hx hlevels hother hreserve hguard htrans

/-- Both offset-one cases, without an external certificate. The upper
    family partition and frequency cap are explicit actual-cut obligations. -/
theorem one_offset_schedule {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ} {L M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hH : UC H) (hsmall : A.card < F.card)
    (hsize : A.card+L=2*M+1) (hML : L < M) (hL : 2 ≤ L)
    (hxV : x ∈ V) (hx : freq A x=M) (hxK : freq K x ≤ 1)
    (hlevels : ∀ b ∈ V, freq A b+r b=M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hbound : ∀ b ∈ V, freq K b ≤ r b+1)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T=top ∨ T ∈ K ∨ ∃ c ∈ V, T=R c)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U)
    (hpair : 2*L < K.card) (hN : V.card+L+1 ≤ K.card) : False := by
  classical
  by_cases hn : (column K x).Nonempty
  · obtain ⟨X,hXc⟩ := hn
    have hX := (Finset.mem_filter.mp hXc).1
    have hxX := (Finset.mem_filter.mp hXc).2
    have hs : ({X} : Family α) ⊆ column K x := by
      intro T hT
      have he := Finset.mem_singleton.mp hT
      simpa [he] using hXc
    have heq : column K x = ({X} : Family α) :=
      (Finset.eq_of_subset_of_card_le hs (by simpa [freq] using hxK)).symm
    have huniq : ∀ T ∈ K, x ∈ T → T=X := by
      intro T hT hxT
      have hc : T ∈ column K x := Finset.mem_filter.mpr ⟨hT,hxT⟩
      rw [heq] at hc
      exact Finset.mem_singleton.mp hc
    have hxc : x ∈ V ∩ X := Finset.mem_inter.mpr ⟨hxV,hxX⟩
    have hsub : V ∩ X ⊆ V := fun b hb => (Finset.mem_inter.mp hb).1
    have hdiff : V \ (V ∩ X) = V \ X := by
      ext b
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff] at hcard
    have him := one_join_image_bound hH hK hX hxX huniq hR hpart
    have htwo : 2 ≤ (V ∩ X).card := by
      by_contra ht
      have hsing : ({x} : Finset α) ⊆ V ∩ X := by simpa using hxc
      have hXX : V ∩ X = ({x} : Finset α) :=
        (Finset.eq_of_subset_of_card_le hsing (by simp; omega)).symm
      have hi : Set.InjOn (fun T : Finset α => T ∪ X) (↑(K.erase X) : Set (Finset α)) := by
        intro T hT U hU he
        have ht' := Finset.mem_erase.mp hT
        have hu' := Finset.mem_erase.mp hU
        apply hdet T ht'.2 U hu'.2
        intro b hb
        by_cases hbx : b ∈ X
        · have hbI : b ∈ V ∩ X := Finset.mem_inter.mpr ⟨hb,hbx⟩
          rw [hXX] at hbI
          have heq := Finset.mem_singleton.mp hbI
          subst b
          have hTn : x ∉ T := fun h => ht'.1 (huniq T ht'.2 h)
          have hUn : x ∉ U := fun h => hu'.1 (huniq U hu'.2 h)
          simp [hTn,hUn]
        · have h : b ∈ T ∪ X ↔ b ∈ U ∪ X := by change T ∪ X = U ∪ X at he; rw [he]
          simpa [Finset.mem_union,hbx] using h
      have hci := Finset.card_image_of_injOn hi
      have hce := Finset.card_erase_add_one hX
      have hxx : (V ∩ X).card=1 := by rw [hXX]; simp
      omega
    obtain ⟨P,hP,hPc,hbad,hhit⟩ := one_reserve_single_exception (L := L) hxV hX hxX huniq hdet
    let W := (V ∩ X).erase x
    have hW : W ⊆ V := fun b hb => (Finset.mem_inter.mp (Finset.mem_erase.mp hb).2).1
    have hprotect : ∀ w ∈ W, ∀ T ∈ K, x ∈ T → w ∈ T := by
      intro w hw T hT hxT
      rw [huniq T hT hxT]
      exact (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2
    have hp : P.card+L ≤ K.card := by omega
    exact one_offset_from_reserve hF hA hsmall hsize hML hx hlevels hother hbound
      hAbs hK hR htop hpart hW hprotect hpair hP hp hbad hhit
  · have hx0 : ∀ T ∈ K, x ∉ T := by
      intro T hT hxT
      exact hn ⟨T,Finset.mem_filter.mpr ⟨hT,hxT⟩⟩
    obtain ⟨P,hP,hPc,hbad,hhit⟩ := one_reserve_no_exception (L := L) hxV hx0 hdet
    have hW : V.erase x ⊆ V := fun b hb => (Finset.mem_erase.mp hb).2
    have hprotect : ∀ w ∈ V.erase x, ∀ T ∈ K, x ∈ T → w ∈ T :=
      fun w hw T hT hxT => False.elim (hx0 T hT hxT)
    exact one_offset_from_reserve hF hA hsmall hsize hML hx hlevels hother hbound
      hAbs hK hR htop hpart hW hprotect hpair hP (by omega) hbad hhit

/-- Arithmetic + geometric entrance of offset one: s=h-2d, 4≤s≤d+2.
    The endpoint excludes M=k-d-1 when M is the actual varying maximum.
    No conclusion is claimed outside this band. -/
theorem no_one_offset_in_band {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {k s : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hHuc : UC H) (hsmall : A.card < F.card)
    (hFsize : F.card=2*k+1) (hcut : A.card+H.card=F.card)
    (hHk : H.card ≤ k) (hH : H.card=2*V.card+s)
    (hs : 4 ≤ s) (hsd : s ≤ V.card+2) (hKsize : K.card+1=V.card+s)
    (hxV : x ∈ V) (hx : freq A x+V.card+1=k)
    (hmax : ∀ b ∈ V, freq A b ≤ freq A x)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ q ∈ V, Threshold H q (R q)) (hinj : Set.InjOn R (↑V : Set α))
    (htopH : top ∈ H) (htop : ∀ q ∈ V, q ∈ top)
    (hKtop : top ∉ K) (hKsel : ∀ q ∈ V, R q ∉ K)
    (hcap : ∀ q ∈ V, freq A q+freq H q ≤ k)
    (hother : ∀ b ∉ V, freq A b ≤ k-H.card)
    (hpart : ∀ T ∈ H, T=top ∨ T ∈ K ∨ ∃ c ∈ V, T=R c)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U) : False := by
  let M := freq A x
  let L := s-2
  let r : α → ℕ := fun b => M-freq A b
  have hb : ∀ b ∈ V, freq A b+freq K b+V.card ≤ k :=
    fun b hb => basic_upper_frequency_budget hAbs hK hR hinj htopH htop hKtop hKsel hcap hb
  have hlev : ∀ b ∈ V, freq A b+r b=M := by
    intro b hb'
    have h := hmax b hb'
    dsimp [r,M]
    omega
  have hbud : ∀ b ∈ V, freq K b ≤ r b+1 := by
    intro b hb'
    have hh := hb b hb'
    have hl := hlev b hb'
    change freq A b+r b=freq A x at hl
    omega
  have hxK : freq K x ≤ 1 := by
    have hh := hb x hxV
    omega
  have hsize : A.card+L=2*M+1 := by dsimp [L,M]; omega
  have hML : L < M := by dsimp [L,M]; omega
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hrest : ∀ b ∉ V, freq A b ≤ M-L := by
    intro b hb'
    have hh := hother b hb'
    dsimp [M,L]
    omega
  have hpair : 2*L < K.card := by dsimp [L]; omega
  have hN : V.card+L+1 ≤ K.card := by dsimp [L]; omega
  exact one_offset_schedule hF hA hHuc hsmall hsize hML hL hxV rfl hxK hlev hrest hbud
    hAbs hK hR htop hpart hdet hpair hN

/-- Combined entrance: eliminate both offsets in 4≤s≤d, and derive the
    remaining offset range from the actual lower half-frequency inequality. -/
theorem residual_offset_in_band {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {k s δ : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hHuc : UC H) (hsmall : A.card < F.card)
    (hFsize : F.card=2*k+1) (hcut : A.card+H.card=F.card)
    (hHk : H.card ≤ k) (hH : H.card=2*V.card+s)
    (hs : 4 ≤ s) (hsd : s ≤ V.card) (hKsize : K.card+1=V.card+s)
    (hxV : x ∈ V) (hx : freq A x+V.card+δ=k)
    (hhalf : A.card ≤ 2*freq A x) (hmax : ∀ b ∈ V, freq A b ≤ freq A x)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ q ∈ V, Threshold H q (R q)) (hinj : Set.InjOn R (↑V : Set α))
    (htopH : top ∈ H) (htop : ∀ q ∈ V, q ∈ top)
    (hKtop : top ∉ K) (hKsel : ∀ q ∈ V, R q ∉ K)
    (hcap : ∀ q ∈ V, freq A q+freq H q ≤ k)
    (hother : ∀ b ∉ V, freq A b ≤ k-H.card)
    (hpart : ∀ T ∈ H, T=top ∨ T ∈ K ∨ ∃ c ∈ V, T=R c)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U) :
    2 ≤ δ ∧ 2*δ+1 ≤ s := by
  refine ⟨?_,by omega⟩
  by_contra hn
  have hcases : δ=0 ∨ δ=1 := by omega
  rcases hcases with he | he
  · have hx0 : freq A x=k-V.card := by omega
    exact no_zero_offset_in_band hF hA hsmall hFsize hcut hHk hH (by omega) hsd
      (by omega) hKsize hxV hx0 hAbs hK hR hinj htopH htop hKtop hKsel hcap hother hpart hdet
  · have hx1 : freq A x+V.card+1=k := by omega
    exact no_one_offset_in_band hF hA hHuc hsmall hFsize hcut hHk hH hs (by omega)
      hKsize hxV hx1 hmax hAbs hK hR hinj htopH htop hKtop hKsel hcap hother hpart hdet

/-- Scalar residuals after applying the zero- and one-offset exclusions.
    The two exclusions remain explicit until actual-cut instantiation. -/
theorem cp21_residual_offset (δ : ℕ) (hδ : 2*δ+1 ≤ 6) (h0 : δ ≠ 0) (h1 : δ ≠ 1) : δ=2 := by omega

theorem cp22_residual_offset (δ : ℕ) (hδ : 2*δ+1 ≤ 7) (h0 : δ ≠ 0) (h1 : δ ≠ 1) : δ=2 ∨ δ=3 := by omega

#print axioms reserve_fibre_reps
#print axioms one_reserve_no_exception
#print axioms one_reserve_single_exception
#print axioms one_offset_from_reserve
#print axioms one_offset_schedule
#print axioms no_one_offset_in_band
#print axioms residual_offset_in_band
end Frankl78
