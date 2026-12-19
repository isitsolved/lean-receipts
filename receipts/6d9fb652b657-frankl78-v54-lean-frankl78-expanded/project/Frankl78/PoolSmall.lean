import Frankl78.PoolReserve
import Frankl78.FiveSlackNonminimal


namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {α : Type*} [DecidableEq α]

noncomputable def smallEscapeV18 (S : Family α) (X : Finset α) : Family α := by
  classical
  exact S.filter (fun T => ¬ T ⊆ X)

def ReserveResultV18 (K : Family α) (V : Finset α) (x : α) : Prop :=
  ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
    (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV15 K V x T)

private theorem free_mem_v18 {K : Family α} {x : α} {T : Finset α}
    (h : T∈K\column K x) : T∈K ∧ x∉T := by
  have ht := Finset.mem_sdiff.mp h
  exact ⟨ht.1,fun hx=>ht.2 (Finset.mem_filter.mpr ⟨ht.1,hx⟩)⟩

private theorem escape_mem_v18 {S : Family α} {X T : Finset α} :
    T∈smallEscapeV18 S X ↔ T∈S ∧ ¬ T⊆X := by
  classical
  simp [smallEscapeV18]

/-- The low-guard part of the pattern-injectivity proof only needs a large
pool when that guard actually occurs in the unassigned row. -/
theorem pool_pattern_present_v18 {K Z : Family α} {V : Finset α} {x : α}
    (hz : ∀ T∈Z, T∈K ∧ x∉T ∧ ¬ PoolAssignedV15 K V x T)
    (hlarge : ∀ T∈Z, ∀ w∈V, w≠x → w∈T → 8<(escapePoolV15 K x w).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) :
    Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α)) := by
  classical
  intro T ht U hu he
  have hdir : ∀ B∈Z, ∀ C∈Z, exceptionPattern K x B=exceptionPattern K x C →
      ∀ b∈V, b∈B → b∈C := by
    intro B hB C hC hpat b hb hbb
    have hB' := hz B hB
    have hC' := hz C hC
    have hn : b≠x := fun eq=>hB'.2.1 (eq ▸ hbb)
    by_cases hl : freq K b<5
    · exact False.elim (hB'.2.2 ⟨b,hb,hn,Or.inl ⟨hl,hbb,hlarge B hB b hb hn hbb⟩⟩)
    · apply Classical.byContradiction; intro hc
      have hp : C∈escapePoolV15 K x b := by
        apply mem_escape_pool_v15.mpr
        refine ⟨hC'.1,hC'.2.1,?_⟩
        intro X hX hbx hCX
        have h : X∈exceptionPattern K x C := Finset.mem_filter.mpr ⟨hX,hCX⟩
        rw [←hpat] at h
        exact hbx ((Finset.mem_filter.mp h).2 hbb)
      exact hC'.2.2 ⟨b,hb,hn,Or.inr ⟨by omega,hc,hp⟩⟩
  exact hdet T (hz T ht).1 U (hz U hu).1 (fun b hb=>
    ⟨hdir T ht U hu he b hb,hdir U hu T ht he.symm b hb⟩)

/-- If a fixed exception contains every row under consideration, one
containment bit is fixed and can be erased without losing injectivity. -/
theorem fixed_pattern_count_v18 {K Z : Family α} {x : α} {X : Finset α}
    (hX : X∈column K x) (hsub : ∀ T∈Z, T⊆X)
    (hi : Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α))) :
    Z.card≤2^(freq K x-1) := by
  classical
  let f : Finset α→Family α := fun T => (exceptionPattern K x T).erase X
  have hf : Set.InjOn f (↑Z : Set (Finset α)) := by
    intro T ht U hu he
    apply hi ht hu
    have hxt : X∈exceptionPattern K x T := Finset.mem_filter.mpr ⟨hX,hsub T ht⟩
    have hxu : X∈exceptionPattern K x U := Finset.mem_filter.mpr ⟨hX,hsub U hu⟩
    have h1 := Finset.insert_erase hxt
    have h2 := Finset.insert_erase hxu
    change (exceptionPattern K x T).erase X=(exceptionPattern K x U).erase X at he
    rw [←h1,←h2,he]
  have hs : Z.image f ⊆ ((column K x).erase X).powerset := by
    intro B hB
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
    apply Finset.mem_powerset.mpr
    intro C hC
    have hc := Finset.mem_erase.mp hC
    exact Finset.mem_erase.mpr ⟨hc.1,(Finset.mem_filter.mp hc.2).1⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hf,Finset.card_powerset,Finset.card_erase_of_mem hX] at h
  exact h

/-- Nonempty patterns omit the empty member of the powerset. -/
theorem nonempty_pattern_count_v18 {K Z : Family α} {x : α}
    (hi : Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α)))
    (hne : ∀ T∈Z, (exceptionPattern K x T).Nonempty) : Z.card≤2^freq K x-1 := by
  classical
  have hs : Z.image (exceptionPattern K x)⊆((column K x).powerset).erase ∅ := by
    intro P hP
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hP
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp (hne T hT),
      Finset.mem_powerset.mpr (fun X hX=>(Finset.mem_filter.mp hX).1)⟩
  have h0 : (∅ : Family α)∈(column K x).powerset := by simp
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hi,Finset.card_erase_of_mem h0,Finset.card_powerset] at h
  exact h

/-- A reserve plus a bound on the unassigned rows suffices to choose
three actual positions, without merging or replacing any row. -/
theorem choose_three_after_reserve_v18 {K P : Family α} {V : Finset α} {x : α}
    (hP : P⊆K) (hhit : ∀ b∈V, min 2 (freq K b)≤freq P b)
    (hcount : P.card+((K\P).filter (fun T=>¬PoolAssignedV15 K V x T)).card+3≤K.card) :
    ReserveResultV18 K V x := by
  classical
  let A := (K\P).filter (fun T=>PoolAssignedV15 K V x T)
  have hc := Finset.card_sdiff_add_card_eq_card hP
  have ha := Finset.card_filter_add_card_filter_not (s:=K\P) (fun T=>PoolAssignedV15 K V x T)
  change A.card+((K\P).filter (fun T=>¬PoolAssignedV15 K V x T)).card=(K\P).card at ha
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 A 3 (by omega)
  exact ⟨P,Q,hP,fun T hT=>(Finset.mem_filter.mp (hQ hT)).1,hQc,hhit,
    fun T hT=>(Finset.mem_filter.mp (hQ hT)).2⟩

/-- If an observed bit is carried by one exception, then at most one
exception omits it. With all relevant singleton escape pools large, its
actual guard pool is large. -/
theorem observed_guard_large_v18 {K : Family α} {x w : α} {X : Finset α}
    (he : freq K x≤2) (hX : X∈column K x) (hwX : w∈X)
    (hS : 8<(K\column K x).card)
    (hlarge : ∀ Y∈column K x, w∉Y → 8<(smallEscapeV18 (K\column K x) Y).card) :
    8<(escapePoolV15 K x w).card := by
  classical
  by_cases h : ∃ Y∈column K x, w∉Y
  · obtain ⟨Y,hY,hwY⟩ := h
    have hXY : X≠Y := fun eq=>hwY (eq ▸ hwX)
    have hpair : ∀ Z∈column K x, Z=X ∨ Z=Y := by
      intro Z hZ
      apply Classical.byContradiction; intro hn
      have hzx : Z≠X := fun eq=>hn (Or.inl eq)
      have hzy : Z≠Y := fun eq=>hn (Or.inr eq)
      have hs : ({Z,X,Y}:Family α)⊆column K x := by
        intro T hT
        simp only [Finset.mem_insert,Finset.mem_singleton] at hT
        rcases hT with eq|eq|eq
        · simpa [eq] using hZ
        · simpa [eq] using hX
        · simpa [eq] using hY
      have hc := Finset.card_le_card hs
      simp [hzx,hzy,hXY] at hc
      change (column K x).card≤2 at he
      omega
    have hp : escapePoolV15 K x w=smallEscapeV18 (K\column K x) Y := by
      ext T
      rw [mem_escape_pool_v15,escape_mem_v18]
      constructor
      · rintro ⟨hT,hx,hp⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨hT,fun ht=>hx (Finset.mem_filter.mp ht).2⟩,hp Y hY hwY⟩
      · rintro ⟨hT,hnot⟩
        have ht := free_mem_v18 hT
        refine ⟨ht.1,ht.2,?_⟩
        intro Z hZ hwZ hTZ
        rcases hpair Z hZ with eq|eq
        · exact hwZ (eq.symm ▸ hwX)
        · exact hnot (eq ▸ hTZ)
    rw [hp]
    exact hlarge Y hY hwY
  · have hh : ∀ Y∈column K x, w∈Y := by
      intro Y hY
      apply Classical.byContradiction; intro hn
      exact h ⟨Y,hY,hn⟩
    rw [shared_guard_pool_v15 hh]
    exact hS

/-- When a bit has a missed occurrence, two reserved hits are sufficient;
when no occurrence is missed the column is unchanged. -/
theorem reserve_from_missed_v18 {K P : Family α} {V : Finset α}
    (hP : P⊆K) (hmiss : ∀ b∈V, (∃ T∈K\P, b∈T) → 2≤freq P b) :
    ∀ b∈V, min 2 (freq K b)≤freq P b := by
  classical
  intro b hb
  by_cases hm : ∃ T∈K\P, b∈T
  · exact le_trans (min_le_left _ _) (hmiss b hb hm)
  · have hs : column K b⊆column P b := by
      intro T hT
      have ht := Finset.mem_filter.mp hT
      refine Finset.mem_filter.mpr ⟨?_,ht.2⟩
      apply Classical.byContradiction; intro hn
      exact hm ⟨T,Finset.mem_sdiff.mpr ⟨ht.1,hn⟩,ht.2⟩
    exact le_trans (min_le_right _ _) (Finset.card_le_card hs)

/-- Case B: one nonempty small singleton escape pool. Reserve that pool,
all exceptions, and the at most one maximal proper row contained in X. -/
theorem one_small_pool_v18 {K : Family α} {V : Finset α} {x : α} {M X : Finset α}
    (hK : 16≤K.card) (he : freq K x≤2) (hX : X∈column K x)
    (hU : UC (insert M (K\column K x))) (hsub : ∀ T∈K\column K x, T⊆M)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hn : (smallEscapeV18 (K\column K x) X).Nonempty)
    (hc : (smallEscapeV18 (K\column K x) X).card≤8)
    (hother : ∀ Y∈column K x, Y≠X → 8<(smallEscapeV18 (K\column K x) Y).card) :
    ReserveResultV18 K V x := by
  classical
  let E := column K x
  let S := K\E
  let B := smallEscapeV18 S X
  let C := (MaxRows S).filter (fun T=>T⊆X)
  have hE : E⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have hSc := Finset.card_sdiff_add_card_eq_card hE
  change S.card+E.card=K.card at hSc
  have hS : 8<S.card := by change E.card≤2 at he; omega
  have hC : C.card≤1 := by
    by_cases hN : C.Nonempty
    · obtain ⟨D,hD⟩ := hN
      have hCd : C⊆({D}:Family α) := by
        intro T hT
        have hd := Finset.mem_filter.mp hD
        have ht := Finset.mem_filter.mp hT
        have hEq : T=D := by
          apply Classical.byContradiction; intro hne
          have hj := distinct_max_join_v8 hU ht.1 hd.1 hne
          obtain ⟨L,hL⟩ := hn
          have hl := escape_mem_v18.mp hL
          apply hl.2
          intro b hb
          have hbM := hsub L hl.1 hb
          rw [←hj] at hbM
          exact (Finset.mem_union.mp hbM).elim (fun h => ht.2 h) (fun h => hd.2 h)
        simp [hEq]
      simpa using Finset.card_le_card hCd
    · simp [Finset.not_nonempty_iff_eq_empty.mp hN]
  let P := E∪B∪C
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with ht|ht
    · rcases Finset.mem_union.mp ht with ht|ht
      · exact hE ht
      · exact (Finset.mem_sdiff.mp (escape_mem_v18.mp ht).1).1
    · exact (Finset.mem_sdiff.mp (max_mem_v8 (Finset.mem_filter.mp ht).1)).1
  have hPc : P.card≤E.card+9 := by
    have h1 := Finset.card_union_add_card_inter E B
    have h2 := Finset.card_union_add_card_inter (E∪B) C
    change B.card≤8 at hc
    change (E∪B∪C).card≤E.card+9
    omega
  have hEP : E⊆P := fun T ht=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ht)))
  have hBP : B⊆P := fun T ht=>Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ht)))
  have hhit : ∀ b∈V, min 2 (freq K b)≤freq P b := by
    apply reserve_from_missed_v18 hP
    intro b hb hm
    obtain ⟨T,hT,hbT⟩ := hm
    have ht := Finset.mem_sdiff.mp hT
    have hTS : T∈S := Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (hEP h)⟩
    have hTX : T⊆X := by
      apply Classical.byContradiction; intro hnot
      exact ht.2 (hBP (escape_mem_v18.mpr ⟨hTS,hnot⟩))
    obtain ⟨D,hD,hTD⟩ := maximal_above_v8 hTS
    have hDS := max_mem_v8 hD
    have hDP : D∈P := by
      by_cases hd : D⊆X
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hD,hd⟩))
      · exact hBP (escape_mem_v18.mpr ⟨hDS,hd⟩)
    exact two_distinct_hits_v8 (hEP hX) hDP
      (fun eq=>(Finset.mem_sdiff.mp hDS).2 (eq ▸ hX)) (hTX hbT) (hTD hbT)
  let Z := (K\P).filter (fun T=>¬PoolAssignedV15 K V x T)
  have hz : ∀ T∈Z, T∈K ∧ x∉T ∧ ¬PoolAssignedV15 K V x T := by
    intro T hT
    have ht := Finset.mem_filter.mp hT
    have hs := Finset.mem_sdiff.mp ht.1
    exact ⟨hs.1,fun hx=>hs.2 (hEP (Finset.mem_filter.mpr ⟨hs.1,hx⟩)),ht.2⟩
  have hzsub : ∀ T∈Z, T⊆X := by
    intro T hT
    have ht := Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1
    have hs : T∈S := Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (hEP h)⟩
    apply Classical.byContradiction; intro hn
    exact ht.2 (hBP (escape_mem_v18.mpr ⟨hs,hn⟩))
  have hi := pool_pattern_present_v18 hz (by
    intro T hT w hw hwn hwt
    have hwX := hzsub T hT hwt
    exact observed_guard_large_v18 he hX hwX hS (fun Y hY hwY=>
      hother Y hY (fun eq=>hwY (eq.symm ▸ hwX)))) hdet
  have hZ := fixed_pattern_count_v18 hX hzsub hi
  have hZ' : Z.card≤2 := by
    have hpos : 0<freq K x := Finset.card_pos.mpr ⟨X,hX⟩
    have hcase : freq K x=1 ∨ freq K x=2 := by omega
    rcases hcase with h|h <;> rw [h] at hZ <;> norm_num at hZ <;> omega
  apply choose_three_after_reserve_v18 hP hhit
  change P.card+Z.card+3≤K.card
  change E.card≤2 at he
  omega

/-- The joint escape pool for two exceptions. -/
noncomputable def jointEscapeV18 (S : Family α) (X Y : Finset α) : Family α := by
  classical
  exact smallEscapeV18 S X ∩ smallEscapeV18 S Y

private theorem joint_mem_v18 {S : Family α} {X Y T : Finset α} :
    T∈jointEscapeV18 S X Y ↔ T∈S ∧ ¬ T⊆X ∧ ¬ T⊆Y := by
  classical
  simp only [jointEscapeV18,Finset.mem_inter,escape_mem_v18]
  tauto

private theorem outside_joint_v18 {S : Family α} {X Y T : Finset α}
    (hT : T∈S) (h : T∉jointEscapeV18 S X Y) : T⊆X ∨ T⊆Y := by
  classical
  apply Classical.byContradiction; intro hn
  push_neg at hn
  exact h (joint_mem_v18.mpr ⟨hT,hn.1,hn.2⟩)

/-- A maximal proper row confined to one exception, together with a row
escaping that exception but confined to the other, covers the whole top. -/
theorem confined_max_covers_top_v18 {S : Family α} {M X Y D : Finset α}
    (hU : UC (insert M S)) (hD : D∈MaxRows S) (hDX : D⊆X ∨ D⊆Y)
    (hx : 8<(smallEscapeV18 S X).card) (hy : 8<(smallEscapeV18 S Y).card)
    (hB : (jointEscapeV18 S X Y).card≤8) : M⊆X∪Y := by
  classical
  rcases hDX with hd|hd
  · obtain ⟨T,hT,hTJ⟩ := pickOutsideV13 (S:=smallEscapeV18 S X) (P:=jointEscapeV18 S X Y) (by omega)
    have ht := escape_mem_v18.mp hT
    have hTY : T⊆Y := (outside_joint_v18 ht.1 hTJ).resolve_left ht.2
    have hj := join_maximal_top_v8 hU hD ht.1 (fun hn=>ht.2 (fun b hb=>hd (hn hb)))
    intro b hb
    rw [←hj] at hb
    rcases Finset.mem_union.mp hb with h|h
    · exact Finset.mem_union.mpr (Or.inl (hd h))
    · exact Finset.mem_union.mpr (Or.inr (hTY h))
  · obtain ⟨T,hT,hTJ⟩ := pickOutsideV13 (S:=smallEscapeV18 S Y) (P:=jointEscapeV18 S X Y) (by omega)
    have ht := escape_mem_v18.mp hT
    have hTX : T⊆X := (outside_joint_v18 ht.1 hTJ).resolve_right ht.2
    have hj := join_maximal_top_v8 hU hD ht.1 (fun hn=>ht.2 (fun b hb=>hd (hn hb)))
    intro b hb
    rw [←hj] at hb
    rcases Finset.mem_union.mp hb with h|h
    · exact Finset.mem_union.mpr (Or.inr (hd h))
    · exact Finset.mem_union.mpr (Or.inl (hTX h))

/-- Cases C1 and C2: both singleton pools large and joint pool small.
If the naive reserve fails, a missing physical hit forces a confined
maximal proper row. A second maximal row in the joint pool then repairs
all columns at once. -/
theorem small_joint_pool_v18 {K : Family α} {V : Finset α} {x : α} {M X Y : Finset α}
    (hK : 16≤K.card) (he : freq K x≤2) (hX : X∈column K x) (hY : Y∈column K x)
    (hXY : X≠Y) (hU : UC (insert M (K\column K x)))
    (hsub : ∀ T∈K\column K x, T⊆M)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hlarge : ∀ U∈column K x, 8<(smallEscapeV18 (K\column K x) U).card)
    (hn : (jointEscapeV18 (K\column K x) X Y).Nonempty)
    (hc : (jointEscapeV18 (K\column K x) X Y).card≤8) : ReserveResultV18 K V x := by
  classical
  let E := column K x
  let S := K\E
  let B := jointEscapeV18 S X Y
  let P := E∪B
  have hE : E⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have hSc := Finset.card_sdiff_add_card_eq_card hE
  change S.card+E.card=K.card at hSc
  have hEc : E.card≤2 := he
  have hS : 8<S.card := by omega
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with ht|ht
    · exact hE ht
    · exact (Finset.mem_sdiff.mp (joint_mem_v18.mp ht).1).1
  have hEP : E⊆P := fun T ht=>Finset.mem_union.mpr (Or.inl ht)
  have hBP : B⊆P := fun T ht=>Finset.mem_union.mpr (Or.inr ht)
  have hfree : ∀ T∈K\P, T∈S := by
    intro T hT
    have ht := Finset.mem_sdiff.mp hT
    exact Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (hEP h)⟩
  have hconf : ∀ T∈K\P, T⊆X ∨ T⊆Y := by
    intro T hT
    exact outside_joint_v18 (hfree T hT) (fun h=>(Finset.mem_sdiff.mp hT).2 (hBP h))
  have hgl : ∀ b∈V, b∈X ∨ b∈Y → 8<(escapePoolV15 K x b).card := by
    intro b hb h
    rcases h with hx|hy
    · exact observed_guard_large_v18 he hX hx hS (fun U hU _=>hlarge U hU)
    · exact observed_guard_large_v18 he hY hy hS (fun U hU _=>hlarge U hU)
  by_cases hhit : ∀ b∈V, min 2 (freq K b)≤freq P b
  · let Z := (K\P).filter (fun T=>¬PoolAssignedV15 K V x T)
    have hz : ∀ T∈Z, T∈K ∧ x∉T ∧ ¬PoolAssignedV15 K V x T := by
      intro T hT
      have ht := Finset.mem_filter.mp hT
      have hf := free_mem_v18 (hfree T ht.1)
      exact ⟨hf.1,hf.2,ht.2⟩
    have hi := pool_pattern_present_v18 hz (by
      intro T hT b hb hbx hbT
      have hs := hconf T (Finset.mem_filter.mp hT).1
      exact hgl b hb (hs.imp (fun h=>h hbT) (fun h=>h hbT))) hdet
    have hne : ∀ T∈Z, (exceptionPattern K x T).Nonempty := by
      intro T hT
      rcases hconf T (Finset.mem_filter.mp hT).1 with h|h
      · exact ⟨X,Finset.mem_filter.mpr ⟨hX,h⟩⟩
      · exact ⟨Y,Finset.mem_filter.mpr ⟨hY,h⟩⟩
    have hzcard := nonempty_pattern_count_v18 hi hne
    have hz3 : Z.card≤3 := by
      have h4 : 2 ^ freq K x ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) he
      omega
    have hp := Finset.card_union_add_card_inter E B
    change B.card≤8 at hc
    apply choose_three_after_reserve_v18 hP hhit
    change (E∪B).card+Z.card+3≤K.card
    omega
  · push_neg at hhit
    obtain ⟨b,hb,hbad⟩ := hhit
    have hm : freq P b<freq K b := lt_of_lt_of_le hbad (min_le_right _ _)
    have hf := freq_sdiff_exact_v8 hP b
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(column (K\P) b).card by change 0<freq (K\P) b; omega)
    have ht := Finset.mem_filter.mp hT
    have hTS := hfree T ht.1
    obtain ⟨D,hD,hTD⟩ := maximal_above_v8 hTS
    have hd := max_mem_v8 hD
    have hbD := hTD ht.2
    have hDnot : D∉B := by
      intro hDB
      have hDP := hBP hDB
      have hdiffX : X≠D := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq ▸ hX)
      have hdiffY : Y≠D := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq ▸ hY)
      have htwo : 2≤freq P b := by
        rcases hconf T ht.1 with h|h
        · exact two_distinct_hits_v8 (hEP hX) hDP hdiffX (h ht.2) hbD
        · exact two_distinct_hits_v8 (hEP hY) hDP hdiffY (h ht.2) hbD
      have hmin := min_le_left 2 (freq K b)
      omega
    have hcover := confined_max_covers_top_v18 hU hD (outside_joint_v18 hd hDnot)
      (hlarge X hX) (hlarge Y hY) hc
    obtain ⟨L,hL⟩ := hn
    have hl := joint_mem_v18.mp hL
    obtain ⟨C,hC,hLC⟩ := maximal_above_v8 hl.1
    have hcS := max_mem_v8 hC
    have hcB : C∈B := joint_mem_v18.mpr ⟨hcS,
      fun h=>hl.2.1 (fun b hb=>h (hLC hb)),fun h=>hl.2.2 (fun b hb=>h (hLC hb))⟩
    have hCD : C≠D := fun eq=>hDnot (eq ▸ hcB)
    have hj := distinct_max_join_v8 hU hC hD hCD
    let P' := E∪({C,D}:Family α)
    have hP' : P'⊆K := by
      intro T hT
      rcases Finset.mem_union.mp hT with ht|ht
      · exact hE ht
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with eq|eq
        · simpa [eq] using (Finset.mem_sdiff.mp hcS).1
        · simpa [eq] using (Finset.mem_sdiff.mp hd).1
    have hEP' : E⊆P' := fun T ht=>Finset.mem_union.mpr (Or.inl ht)
    have hhit' : ∀ b∈V, min 2 (freq K b)≤freq P' b := by
      apply reserve_from_missed_v18 hP'
      intro q hq hmiss
      obtain ⟨U,hU',hqU⟩ := hmiss
      have hu := Finset.mem_sdiff.mp hU'
      have huS : U∈S := Finset.mem_sdiff.mpr ⟨hu.1,fun h=>hu.2 (hEP' h)⟩
      have hqM := hsub U huS hqU
      obtain ⟨A,hAE,hqA⟩ : ∃ A∈E, q∈A := by
        rcases Finset.mem_union.mp (hcover hqM) with h|h
        · exact ⟨X,hX,h⟩
        · exact ⟨Y,hY,h⟩
      have hqCD : q∈C∪D := hj.symm ▸ hqM
      obtain ⟨R,hRS,hqR,hRP⟩ : ∃ R∈S, q∈R ∧ R∈P' := by
        rcases Finset.mem_union.mp hqCD with h|h
        · exact ⟨C,hcS,h,Finset.mem_union.mpr (Or.inr (by simp))⟩
        · exact ⟨D,hd,h,Finset.mem_union.mpr (Or.inr (by simp))⟩
      exact two_distinct_hits_v8 (hEP' hAE) hRP
        (fun eq=>(Finset.mem_sdiff.mp hRS).2 (eq ▸ hAE)) hqA hqR
    let Z' := (K\P').filter (fun T=>¬PoolAssignedV15 K V x T)
    have hZS : ∀ T∈Z', T∈S := by
      intro T hT
      have ht := Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (hEP' h)⟩
    have hi := pool_pattern_present_v18 (K:=K) (Z:=Z') (V:=V) (x:=x) (by
      intro T hT
      have h := free_mem_v18 (hZS T hT)
      exact ⟨h.1,h.2,(Finset.mem_filter.mp hT).2⟩)
      (by intro T hT q hq hqx hqT; exact hgl q hq (Finset.mem_union.mp (hcover (hsub T (hZS T hT) hqT)))) hdet
    have hz := arbitrary_pattern_count_v15 hi
    have hz4 : Z'.card≤4 := by
      have hcase : freq K x=0 ∨ freq K x=1 ∨ freq K x=2 := by omega
      rcases hcase with h|h|h <;> rw [h] at hz <;> norm_num at hz <;> omega
    have hp := Finset.card_union_add_card_inter E ({C,D}:Family α)
    have hpc : ({C,D}:Family α).card=2 := by simp [hCD]
    apply choose_three_after_reserve_v18 hP' hhit'
    change (E∪({C,D}:Family α)).card+Z'.card+3≤K.card
    omega

#print axioms one_small_pool_v18
#print axioms small_joint_pool_v18
end Frankl78
