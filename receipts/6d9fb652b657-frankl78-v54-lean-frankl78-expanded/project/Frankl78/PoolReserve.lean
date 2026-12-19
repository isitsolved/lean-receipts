import Frankl78.LargeDimension
import Frankl78.MasterScalar

/-! V15: final large-dimension offset s=7, δ=2 (L=3).
The pool-to-schedule and actual Root interfaces are Lean proofs.
The full geometric existence of a reserve is proved separately in PROOF.md;
its nonempty-small-pool cases still need translation and kernel checking. -/
namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def escapePoolV15 (K : Family α) (x w : α) : Family α := by
  classical
  exact (K \ column K x).filter (fun T => ∀ X∈column K x, w∉X → ¬ T⊆X)

theorem mem_escape_pool_v15 {K : Family α} {x w : α} {T : Finset α} :
    T∈escapePoolV15 K x w ↔
      T∈K ∧ x∉T ∧ ∀ X∈column K x, w∉X → ¬ T⊆X := by
  classical
  simp only [escapePoolV15,Finset.mem_filter,Finset.mem_sdiff,column]
  tauto

theorem escape_pool_sub_v15 (K : Family α) (x w : α) : escapePoolV15 K x w⊆K :=
  fun _ h => (mem_escape_pool_v15.mp h).1

theorem present_in_escape_pool_v15 {K : Family α} {x w : α} {T : Finset α}
    (hT : T∈K) (hx : x∉T) (hw : w∈T) : T∈escapePoolV15 K x w := by
  apply mem_escape_pool_v15.mpr
  exact ⟨hT,hx,fun X hX hnot hsub=>hnot (hsub hw)⟩

def PoolAssignedV15 (K : Family α) (V : Finset α) (x : α) (i : Finset α) : Prop :=
  ∃ w∈V, w≠x ∧ ((freq K w<5 ∧ w∈i ∧ 8<(escapePoolV15 K x w).card) ∨
    (5≤freq K w ∧ w∉i ∧ i∈escapePoolV15 K x w))

/-- The witness avoids every x-positive unused row by construction.
No assumed closure or computed verdict enters this implication. -/
theorem pool_join_not_unused_v15 {K : Family α} {x w : α} {B T : Finset α}
    (hT : T∈escapePoolV15 K x w) (hxB : x∈B) (hwB : w∉B) (hwT : w∉T) : B∪T∉K := by
  intro hJ
  have hE : B∪T∈column K x := Finset.mem_filter.mpr ⟨hJ,Finset.mem_union.mpr (Or.inl hxB)⟩
  have hW : w∉B∪T := by simp [hwB,hwT]
  exact (mem_escape_pool_v15.mp hT).2.2 (B∪T) hE hW (fun a ha=>Finset.mem_union.mpr (Or.inr ha))

/-- Given three assigned rows outside a two-hit reserve, the V6/V8
schedule applies to the actual lower family. -/
theorem pool_reserve_contradiction_v15 {F A H K P Q : Family α}
    {V : Finset α} {R : α → Finset α} {top : Finset α} {r : α → ℕ}
    {M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card<F.card)
    (hsize : A.card+3=2*M+1) (hML : 3<M) (hx : freq A x=M)
    (hlevels : ∀ b∈V, freq A b+r b=M) (hother : ∀ b∉V, freq A b≤M-3)
    (hbound : ∀ b∈V, freq K b≤r b+2)
    (hP : P⊆K) (hQ : Q⊆K\P) (hQc : Q.card=3)
    (hhit : ∀ b∈V, min 2 (freq K b)≤freq P b)
    (hAbs : Absorbs A H) (hK : K⊆H) (hR : ∀ b∈V, Threshold H b (R b))
    (htop : ∀ b∈V, b∈top)
    (hpart : ∀ T∈H, T=top ∨ T∈K ∨ ∃ c∈V, T=R c)
    (hassign : ∀ i∈Q, PoolAssignedV15 K V x i) : False := by
  classical
  let w : Finset α→α := fun i=>if h : PoolAssignedV15 K V x i then Classical.choose h else x
  have hw : ∀ i∈Q, w i∈V ∧ w i≠x ∧
      ((freq K (w i)<5 ∧ w i∈i ∧ 8<(escapePoolV15 K x (w i)).card) ∨
       (5≤freq K (w i) ∧ w i∉i ∧ i∈escapePoolV15 K x (w i))) := by
    intro i hi
    simpa only [w,dif_pos (hassign i hi)] using Classical.choose_spec (hassign i hi)
  apply offset_two_schedule_from_reserve hF hA hsmall hsize hML hx hlevels hother hbound hP hQ hQc hhit hAbs hK hR htop hpart (w:=w)
  · intro i hi
    obtain ⟨hwV,_,hkind⟩ := hw i hi
    refine ⟨hwV,?_⟩
    rcases hkind with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hQ hi)).1,h.2.1⟩)
    · exact Or.inr (by omega)
  · intro b hb hr i hi B hB hxB hwB hbB hiE
    obtain ⟨_,_,hkind⟩ := hw i hi
    have hbcap := hbound b hb
    rcases hkind with hl|hh
    · let S := escapePoolV15 K x (w i)
      have hs := escape_pool_sub_v15 K x (w i)
      have hf1 := freq_mono hs b
      have hf2 := freq_mono hs (w i)
      have hsiz : 8<S.card := hl.2.2
      obtain ⟨T,hT,hbT,hwT⟩ := common_omission_of_sum_lt S b (w i) (by dsimp only [S]; omega)
      exact ⟨T,hs hT,hwT,hbT,pool_join_not_unused_v15 hT hxB hwB hwT⟩
    · have hbi : b∉i := fun h => hiE (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hQ hi)).1,h⟩)
      exact ⟨i,(Finset.mem_sdiff.mp (hQ hi)).1,hh.2.1,hbi,
        pool_join_not_unused_v15 hh.2.2 hxB hwB hh.2.1⟩

/-- On rows outside every small guard pool, the unassigned rows have
one representative at most per containment pattern. -/
theorem pool_unassigned_pattern_inj_v15 {K Z : Family α} {V : Finset α} {x : α}
    (hz : ∀ T∈Z, T∈K ∧ x∉T ∧ ¬ PoolAssignedV15 K V x T)
    (hlarge : ∀ T∈Z, ∀ w∈V, w≠x → T∈escapePoolV15 K x w → 8<(escapePoolV15 K x w).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) :
    Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α)) := by
  classical
  intro T hT U hU hpat
  have hT' := hz T hT
  have hU' := hz U hU
  apply hdet T hT'.1 U hU'.1
  intro b hb
  have hf : ∀ S∈Z, ∀ P∈Z, exceptionPattern K x S=exceptionPattern K x P → b∈S → b∈P := by
    intro S hS P hP hsp hbS
    have hs := hz S hS
    have hp := hz P hP
    have hne : b≠x := fun e=>hs.2.1 (e ▸ hbS)
    by_cases hlow : freq K b<5
    · have hpool := present_in_escape_pool_v15 hs.1 hs.2.1 hbS
      exact False.elim (hs.2.2 ⟨b,hb,hne,Or.inl ⟨hlow,hbS,hlarge S hS b hb hne hpool⟩⟩)
    · by_contra hbP
      have hpool : P∈escapePoolV15 K x b := by
        apply mem_escape_pool_v15.mpr
        refine ⟨hp.1,hp.2.1,?_⟩
        intro X hX hbX hPX
        have hpX : X∈exceptionPattern K x P := Finset.mem_filter.mpr ⟨hX,hPX⟩
        rw [←hsp] at hpX
        exact hbX ((Finset.mem_filter.mp hpX).2 hbS)
      exact hp.2.2 ⟨b,hb,hne,Or.inr ⟨by omega,hbP,hpool⟩⟩
  exact ⟨hf T hT U hU hpat,hf U hU T hT hpat.symm⟩

theorem arbitrary_pattern_count_v15 {K Z : Family α} {x : α}
    (hinj : Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α))) :
    Z.card≤2^freq K x := by
  classical
  have hs : Z.image (exceptionPattern K x)⊆(column K x).powerset := by
    intro B hB
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_powerset.mpr (fun X hX=>(Finset.mem_filter.mp hX).1)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj,Finset.card_powerset] at hc
  exact hc

/-- Extending a two-reserve on the x-free ideal by all exceptional rows
preserves the two-reserve for the entire unused family. -/
theorem reserve_add_exceptions_v15 {K S P : Family α} {x : α}
    (hS : S=K\column K x) (hP : P⊆S)
    (hhit : ∀ b, min 2 (freq S b)≤freq P b) :
    ∀ b, min 2 (freq K b)≤freq (P∪column K x) b := by
  classical
  intro b
  have hE : column K x⊆K := fun T hT=>(Finset.mem_filter.mp hT).1
  have he := freq_sdiff_exact_v8 hE b
  rw [←hS] at he
  have hdis : P∩column K x=∅ := by
    ext T
    simp only [Finset.mem_inter,Finset.not_mem_empty,iff_false]
    rintro ⟨hT,hE'⟩
    have ht := hP hT
    rw [hS] at ht
    exact (Finset.mem_sdiff.mp ht).2 hE'
  have hf := freq_union_inter P (column K x) b
  have hzero : freq (∅ : Family α) b=0 := by simp [freq,column]
  rw [hdis,hzero] at hf
  have hp := hhit b
  by_cases h : freq S b≤2
  · rw [min_eq_right h] at hp
    have hh := min_le_right 2 (freq K b)
    omega
  · rw [min_eq_left (by omega : 2≤freq S b)] at hp
    have hh := min_le_left 2 (freq K b)
    omega

/-- Empty union of small pools: at most four reserve rows and at most
four unassigned rows in the x-free ideal; the remaining rows suffice. -/
theorem no_small_pool_reserve_v15 {K : Family α} {V : Finset α} {x : α} {Rx : Finset α}
    (hK : 16≤K.card) (he : freq K x≤2)
    (hU : UC (insert Rx (K\column K x)))
    (hsub : ∀ T∈K\column K x, T⊆Rx) (hRx : Rx∉K\column K x)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hlarge : ∀ T∈K\column K x, ∀ w∈V, w≠x → T∈escapePoolV15 K x w → 8<(escapePoolV15 K x w).card) :
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV15 K V x T) := by
  classical
  let E := column K x
  let S := K\E
  let Z := S.filter (fun T=>¬ PoolAssignedV15 K V x T)
  obtain ⟨P0,hP0,hP0c,hP0hit⟩ := two_reserve_proper_rows_v8 hU hsub hRx
  have hZinj := pool_unassigned_pattern_inj_v15 (K:=K) (Z:=Z) (V:=V) (x:=x)
    (by
      intro T hT
      have ht := Finset.mem_filter.mp hT
      have hs := Finset.mem_sdiff.mp ht.1
      exact ⟨hs.1,fun h=>hs.2 (Finset.mem_filter.mpr ⟨hs.1,h⟩),ht.2⟩)
    (by intro T hT; exact hlarge T (Finset.mem_filter.mp hT).1) hdet
  have hz := arbitrary_pattern_count_v15 hZinj
  have hzc : Z.card≤4 := by
    have hcase : freq K x=0 ∨ freq K x=1 ∨ freq K x=2 := by omega
    rcases hcase with h|h|h <;> rw [h] at hz <;> norm_num at hz <;> omega
  let P := P0∪E∪Z
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with hp|hz
    · rcases Finset.mem_union.mp hp with hp|hp
      · exact (Finset.mem_sdiff.mp (hP0 hp)).1
      · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hp : P.card≤10 := by
    have h1 := Finset.card_union_add_card_inter P0 E
    have h2 := Finset.card_union_add_card_inter (P0∪E) Z
    change E.card≤2 at he
    change (P0∪E∪Z).card≤10
    omega
  have hs := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K\P) 3 (by omega)
  refine ⟨P,Q,hP,hQ,hQc,?_,?_⟩
  · intro b hb
    have hf := reserve_add_exceptions_v15 (S:=S) (P:=P0) (x:=x) rfl hP0 hP0hit b
    exact le_trans hf (freq_mono (show P0∪E⊆P from fun T hT=>Finset.mem_union.mpr (Or.inl hT)) b)
  · intro T hT
    by_contra hbad
    have hTK := Finset.mem_sdiff.mp (hQ hT)
    have hTE : T∉E := fun ht=>hTK.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ht))))
    exact hTK.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTK.1,hTE⟩,hbad⟩)))

/-- For a coordinate carried by all exceptions, the escape pool is the
entire anchor-free ideal. -/
theorem shared_guard_pool_v15 {K : Family α} {x w : α}
    (h : ∀ X∈column K x, w∈X) : escapePoolV15 K x w=K\column K x := by
  classical
  ext T
  constructor
  · intro hT
    have ht := mem_escape_pool_v15.mp hT
    exact Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2.1 (Finset.mem_filter.mp h).2⟩
  · intro hT
    have ht := Finset.mem_sdiff.mp hT
    exact mem_escape_pool_v15.mpr ⟨ht.1,fun h=>ht.2 (Finset.mem_filter.mpr ⟨ht.1,h⟩),
      fun X hX hn _=>False.elim (hn (h X hX))⟩

/-- Two unassigned x-free rows agree on every shared varying guard. -/
theorem shared_unassigned_agree_v15 {K : Family α} {V : Finset α} {x b : α} {T U : Finset α}
    (hb : b∈V) (hbx : b≠x) (hshared : ∀ X∈column K x, b∈X)
    (hsize : 8<(K\column K x).card)
    (hT : T∈K\column K x) (hU : U∈K\column K x)
    (hbadT : ¬ PoolAssignedV15 K V x T) (hbadU : ¬ PoolAssignedV15 K V x U) : b∈T ↔ b∈U := by
  have hpool := shared_guard_pool_v15 hshared
  by_cases hlow : freq K b<5
  · have hT' : b∉T := fun h=>hbadT ⟨b,hb,hbx,Or.inl ⟨hlow,h,by rwa [hpool]⟩⟩
    have hU' : b∉U := fun h=>hbadU ⟨b,hb,hbx,Or.inl ⟨hlow,h,by rwa [hpool]⟩⟩
    simp [hT',hU']
  · have hT' : b∈T := by
      by_contra hn
      exact hbadT ⟨b,hb,hbx,Or.inr ⟨by omega,hn,by rwa [hpool]⟩⟩
    have hU' : b∈U := by
      by_contra hn
      exact hbadU ⟨b,hb,hbx,Or.inr ⟨by omega,hn,by rwa [hpool]⟩⟩
    simp [hT',hU']

/-- When at least four x-free rows lie in both exceptions, reserve all
outside that common part. At most one common row is unassigned. -/
theorem common_part_reserve_v15 {K : Family α} {V : Finset α} {x : α} {X Y : Finset α}
    (he : column K x=({X,Y}:Family α)) (hXY : X≠Y)
    (hsize : 8<(K\column K x).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hc : 4≤((K\column K x).filter (fun T=>T⊆X∩Y)).card) :
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV15 K V x T) := by
  classical
  let S := K\column K x
  let C := S.filter (fun T=>T⊆X∩Y)
  let Z := C.filter (fun T=>¬ PoolAssignedV15 K V x T)
  have hC : C⊆K := fun T hT=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1).1
  have hZ : Z.card≤1 := by
    by_cases hn : Z.Nonempty
    · obtain ⟨T,hT⟩ := hn
      have ht := Finset.mem_filter.mp hT
      have hs : Z⊆({T}:Family α) := by
        intro U hU
        have hu := Finset.mem_filter.mp hU
        have hEq : U=T := by
          apply hdet U (hC hu.1) T (hC ht.1)
          intro b hb
          by_cases hbx : b=x
          · subst b
            have hU' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hu.1).1
            have hT' := Finset.mem_sdiff.mp (Finset.mem_filter.mp ht.1).1
            have hxU : x∉U := fun h=>hU'.2 (Finset.mem_filter.mpr ⟨hU'.1,h⟩)
            have hxT : x∉T := fun h=>hT'.2 (Finset.mem_filter.mpr ⟨hT'.1,h⟩)
            simp [hxU,hxT]
          · by_cases hI : b∈X∩Y
            · have hsh : ∀ E∈column K x, b∈E := by
                intro E hE
                rw [he] at hE
                simp only [Finset.mem_insert,Finset.mem_singleton] at hE
                rcases hE with e|e
                · simpa [e] using (Finset.mem_inter.mp hI).1
                · simpa [e] using (Finset.mem_inter.mp hI).2
              exact shared_unassigned_agree_v15 hb hbx hsh hsize
                (Finset.mem_filter.mp hu.1).1 (Finset.mem_filter.mp ht.1).1 hu.2 ht.2
            · have hbu : b∉U := fun h=>hI ((Finset.mem_filter.mp hu.1).2 h)
              have hbt : b∉T := fun h=>hI ((Finset.mem_filter.mp ht.1).2 h)
              simp [hbu,hbt]
        simp [hEq]
      simpa using Finset.card_le_card hs
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  change 4 ≤ C.card at hc
  have hZC : Z⊆C := fun T hT=>(Finset.mem_filter.mp hT).1
  have hs := Finset.card_sdiff_add_card_eq_card hZC
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (C\Z) 3 (by omega)
  let P := K\C
  have hP : P⊆K := fun T hT=>(Finset.mem_sdiff.mp hT).1
  have hQ' : Q⊆K\P := by
    intro T hT
    have ht := (Finset.mem_sdiff.mp (hQ hT)).1
    exact Finset.mem_sdiff.mpr ⟨hC ht,fun h=>(Finset.mem_sdiff.mp h).2 ht⟩
  have hXP : X∈P := by
    have hX : X∈column K x := by rw [he]; simp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hX).1,
      fun h=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hX⟩
  have hYP : Y∈P := by
    have hY : Y∈column K x := by rw [he]; simp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hY).1,
      fun h=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hY⟩
  refine ⟨P,Q,hP,hQ',hQc,?_,?_⟩
  · intro b hb
    by_cases h : ∃ T∈C, b∈T
    · obtain ⟨T,hT,hbT⟩ := h
      have hi := Finset.mem_inter.mp ((Finset.mem_filter.mp hT).2 hbT)
      exact le_trans (min_le_left _ _) (two_distinct_hits_v8 hXP hYP hXY hi.1 hi.2)
    · have hcol : column K b⊆column P b := by
        intro T hT
        have ht := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht.1,fun hn=>h ⟨T,hn,ht.2⟩⟩,ht.2⟩
      exact le_trans (min_le_right _ _) (Finset.card_le_card hcol)
  · intro T hT
    apply Classical.byContradiction; intro hn
    have ht := Finset.mem_sdiff.mp (hQ hT)
    exact ht.2 (Finset.mem_filter.mpr ⟨ht.1,hn⟩)

/-- The two small singleton pools and small common part yield these
integer bounds; they do not assume geometric realizability. -/
theorem small_pool_counts_v15 {a b c t d : ℕ}
    (hd : 10≤d) (hc : c≤3) (h1 : a+t≤8) (h2 : b+t≤8)
    (hs : a+b+c+t=d+4) : 3≤a ∧ 3≤b ∧ t≤5 ∧ (t=5→a=3∧b=3∧c=3∧d=10) := by omega

/-- Product bound for the two pure-part projections implies at most
11 reserved proper rows, including two representatives per escaped fibre. -/
theorem small_pool_fibre_budget_v15 {a b c t d p q : ℕ}
    (hd : 10≤d) (hc : c≤3) (h1 : a+t≤8) (h2 : b+t≤8)
    (hs : a+b+c+t=d+4) (hp : 0<p) (hq : 0<q)
    (hpa : p≤a) (hqb : q≤b) (hpq : p*q≤t+1) : t+p+q+1≤11 := by
  have hh := small_pool_counts_v15 hd hc h1 h2 hs
  by_cases ht : t = 5
  · have hab := hh.2.2.2 ht
    apply Classical.byContradiction; intro hn
    have hp3 : p=3 := by omega
    have hq3 : q=3 := by omega
    rw [hp3,hq3] at hpq
    omega
  · have h : (p-1)*1 ≤ (p-1)*q := Nat.mul_le_mul_left (p-1) hq
    rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at h
    omega

/-- Precise remaining geometric obligation. It is not an axiom: the
following Root theorem takes it explicitly as an argument. -/
def PoolExistenceV15 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (V : Finset α) (x : α) (Rx : Finset α),
    x∈V → 10≤V.card → K.card=V.card+6 → freq K x≤2 →
    UC (insert Rx (K\column K x)) →
    (∀ T∈K\column K x, T⊆Rx) → Rx∉K\column K x →
    (∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) →
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV15 K V x T)

/-- Connect the geometric pool obligation to the actual minimum-root
residual offset, with a globally minimal maximum-lower anchor. -/
theorem pool_residual_from_geometry_v15 (geom : PoolExistenceV15 α) : LargePoolResidualV14 α := by
  classical
  intro F R hd hh hex
  obtain ⟨u,hu,hM,hmax⟩ := hex
  let V := rootVarying F R.z
  let A := lower F R.z
  let H := upper F R.z
  let M := freq A u
  let r : α→ℕ := fun b=>M-freq A b
  obtain ⟨C⟩ := root_upper_data R
  let K := C.K
  let Q := C.Q
  have hAbs := cut_absorbs R.minimal.1.1 R.z
  have hU := upper_UC R.minimal.1.1 R.z
  obtain ⟨x,hx,hxu,hxmin⟩ := exists_minimal_threshold_below V Q hu
  have hxf := threshold_frequency hAbs (C.threshold u hu) (C.threshold x hx) hxu
  have hxf' := hmax x hx
  have hxe : freq A x=M := le_antisymm hxf' hxf
  have hlevels : ∀ b∈V, freq A b+r b=M := by
    intro b hb
    have h := hmax b hb
    change freq A b≤M at h
    dsimp [r]; omega
  have hbudget : ∀ b∈V, freq K b≤r b+2 := by
    intro b hb
    have h := basic_upper_frequency_budget (R:=Q) (K:=K) (top:=C.top)
      hAbs C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun b hb=>root_varying_combined_cap R hb) hb
    change freq A b+freq K b+R.d≤R.k at h
    have hl := hlevels b hb
    change M+R.d+2=R.k at hM
    omega
  have he : freq K x≤2 := by
    have hb := hbudget x hx
    have hl := hlevels x hx
    omega
  have hcard := root_lower_card R
  change A.card+R.h=2*R.k+1 at hcard
  change M+R.d+2=R.k at hM
  have hML : 3<M := by have h := (root_h_bounds R).2; omega
  have hsize : A.card+3=2*M+1 := by omega
  have hother : ∀ b∉V, freq A b≤M-3 := by
    intro b hb
    have h := root_nonvarying_cap R hb
    change freq A b≤R.k-R.h at h
    omega
  have hKc : K.card=V.card+6 := by
    have h := C.size
    change K.card+V.card+1=R.h at h
    change R.h=2*V.card+7 at hh
    omega
  have hfree := xfree_ideal_eq_v8 hx C.sub C.threshold (C.topFull x hx) C.part hxmin
  have hUC : UC (insert (Q x) (K\column K x)) := by
    rw [←hfree]
    intro T hT U hU'
    have ht := Finset.mem_filter.mp hT
    have hu := Finset.mem_filter.mp hU'
    exact Finset.mem_filter.mpr ⟨hU T ht.1 U hu.1,by simp [ht.2,hu.2]⟩
  have hsub : ∀ T∈K\column K x, T⊆Q x := by
    intro T ht
    have h := Finset.mem_sdiff.mp ht
    apply (C.threshold x hx).2.2 T (C.sub h.1)
    exact fun hxT=>h.2 (Finset.mem_filter.mpr ⟨h.1,hxT⟩)
  have hRx : Q x∉K\column K x := fun h=>C.selectedNot x hx (Finset.mem_sdiff.mp h).1
  obtain ⟨P,S,hP,hS,hSc,hhit,hassign⟩ := geom K V x (Q x) hx hd hKc he hUC hsub hRx C.det
  exact pool_reserve_contradiction_v15 R.minimal (lower_UC R.minimal.1.1 R.z)
    (root_lower_smaller R) hsize hML hxe hlevels hother hbudget hP hS hSc hhit
    hAbs C.sub C.threshold C.topFull C.part hassign

/-- Assembly with both remaining inputs explicit; not a certified main theorem. -/
theorem root_large_dimension_v15 {F : Family α} (R : Root F)
    (support : ThreeHitSupportV14 α) (geom : PoolExistenceV15 α) (hd : 10≤R.d) : 2*R.d+8≤R.h :=
  root_large_dimension_v14 R support (pool_residual_from_geometry_v15 geom) hd

/-- Direct master-theorem wrapper: replace the large-dimension field by
its two explicit and much narrower geometric/computational obligations.
Neither is asserted without a proof. -/
theorem target78_from_v15_obligations
    (small : SmallGround12 α) (support : ThreeHitSupportV14 α)
    (geom : PoolExistenceV15 α)
    (slack4 : ∀ (F : Family α) (R : Root F) (t : ℕ),
      4≤R.j → ActualSlack R t → 4≤t)
    (slack5 : ∀ (F : Family α) (R : Root F) (t : ℕ),
      7≤R.j → ActualSlack R t → 5≤t)
    (terminals : MasterTerminalObligations α) : Target78 α := by
  apply target78_of_refined_obligations (E:=terminals)
  exact ⟨small,fun F R hd=>root_large_dimension_v15 R support geom hd,slack4,slack5⟩

#print axioms target78_from_v15_obligations
#print axioms pool_reserve_contradiction_v15
#print axioms no_small_pool_reserve_v15
#print axioms common_part_reserve_v15
#print axioms pool_residual_from_geometry_v15
#print axioms root_large_dimension_v15
end Frankl78
