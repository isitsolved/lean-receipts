import Frankl78.MasterStructural
import Frankl78.ProjectedPatterns


namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- A join can leave the unused rows only through a projected coatom or top. -/
def CrownJoinV13 (K : Family α) (W : Finset α) : Prop :=
  ∀ T ∈ K, ∀ U ∈ K, (W \ (T ∪ U)).card ≤ 1 ∨
    ∃ B ∈ K, B ∩ W = (T ∪ U) ∩ W

theorem pickOutsideV13 {β : Type*} [DecidableEq β] {S P : Finset β}
    (h : P.card < S.card) : ∃ x ∈ S, x ∉ P := by
  classical
  by_contra hn
  have hs : S ⊆ P := by
    intro x hx
    by_contra hp
    exact hn ⟨x,hx,hp⟩
  have hc := Finset.card_le_card hs
  omega

private theorem coveredSubsetV13 (K : Family α) (W : Finset α) : coveredRows K W ⊆ K := by
  intro T hT
  exact (Finset.mem_filter.mp hT).1

private theorem coveredWitnessV13 {K : Family α} {W T : Finset α}
    (h : T ∈ coveredRows K W) : T ∈ K ∧ ∃ b ∈ W, b ∈ T := by
  classical
  simpa only [coveredRows,Finset.mem_filter] using h

private theorem coveredMemV13 {K : Family α} {W T : Finset α}
    (hT : T ∈ K) {b : α} (hb : b ∈ W) (hbt : b ∈ T) : T ∈ coveredRows K W := by
  classical
  exact Finset.mem_filter.mpr ⟨hT,b,hb,hbt⟩

private theorem hitExhaustV13 {K : Family α} {b : α} {C U X : Finset α}
    (hcap : freq K b ≤ 2) (hC : C ∈ K) (hU : U ∈ K) (hX : X ∈ K)
    (hne : C ≠ U) (hc : b ∈ C) (hu : b ∈ U) (hx : b ∈ X) : X=C ∨ X=U := by
  classical
  by_contra hn
  have hxc : X ≠ C := fun h => hn (Or.inl h)
  have hxu : X ≠ U := fun h => hn (Or.inr h)
  have hs : ({X,C,U} : Family α) ⊆ column K b := by
    intro T hT
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with e|e|e
    · subst T; exact Finset.mem_filter.mpr ⟨hX,hx⟩
    · subst T; exact Finset.mem_filter.mpr ⟨hC,hc⟩
    · subst T; exact Finset.mem_filter.mpr ⟨hU,hu⟩
  have h := Finset.card_le_card hs
  simp [hxc,hxu,hne,freq] at hcap h
  omega

private theorem missTwoV13 {W T : Finset α} {b c : α}
    (hb : b ∈ W) (hc : c ∈ W) (hn : b ≠ c) (hbt : b ∉ T) (hct : c ∉ T) :
    2 ≤ (W \ T).card := by
  classical
  have hsub : ({b,c}:Finset α) ⊆ W \ T := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with e|e
    · subst q; exact Finset.mem_sdiff.mpr ⟨hb,hbt⟩
    · subst q; exact Finset.mem_sdiff.mpr ⟨hc,hct⟩
  have h := Finset.card_le_card hsub
  simpa [hn] using h

/-- Even with repeated projected masks, only three other physical rows can
meet an anchor mask: their hits inside the anchor are disjoint. -/
theorem anchor_other_hits_v13 {K : Family α} {W C : Finset α}
    (hC : C ∈ K) (hcap : ∀ b ∈ W, freq K b ≤ 2) (hj : CrownJoinV13 K W) :
    (coveredRows (K.erase C) (W∩C)).card ≤ 3 := by
  classical
  let S := coveredRows (K.erase C) (W∩C)
  change S.card ≤ 3
  by_contra hn
  obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨V,hV,hVU⟩ := pickOutsideV13 (S:=S) (P:={U}) (by simpa using (show 1 < S.card by omega))
  obtain ⟨Y,hY,hYuv⟩ := pickOutsideV13 (S:=S) (P:={U,V}) (by
    have hc : ({U,V}:Family α).card ≤ 2 := by by_cases e : U=V <;> simp [e]
    omega)
  obtain ⟨Z,hZ,hZuvy⟩ := pickOutsideV13 (S:=S) (P:={U,V,Y}) (by
    have h : ({U,V,Y}:Family α).card ≤ 3 := by
      calc
        ({U,V,Y}:Family α).card ≤ ({V,Y}:Family α).card+1 := Finset.card_insert_le _ _
        _ ≤ 3 := by
          have h' : ({V,Y}:Family α).card ≤ 2 := by by_cases e : V=Y <;> simp [e]
          omega
    omega)
  have hVU' : V ≠ U := by simpa using hVU
  have hY' : Y ≠ U ∧ Y ≠ V := by simpa using hYuv
  have hZ' : Z ≠ U ∧ Z ≠ V ∧ Z ≠ Y := by simpa using hZuvy
  obtain ⟨hu,a,ha,haU⟩ := coveredWitnessV13 hU
  obtain ⟨hv,b,hb,hbV⟩ := coveredWitnessV13 hV
  obtain ⟨hy,c,hc,hcY⟩ := coveredWitnessV13 hY
  obtain ⟨hz,d,hd,hdZ⟩ := coveredWitnessV13 hZ
  have hu' := Finset.mem_erase.mp hu
  have hv' := Finset.mem_erase.mp hv
  have hy' := Finset.mem_erase.mp hy
  have hz' := Finset.mem_erase.mp hz
  have ha' := Finset.mem_inter.mp ha
  have hb' := Finset.mem_inter.mp hb
  have hc' := Finset.mem_inter.mp hc
  have hd' := Finset.mem_inter.mp hd
  have hunique : ∀ q ∈ W∩C, ∀ {T}, T ∈ K.erase C → q∈T → ∀ {B}, B∈K.erase C → q∈B → B=T := by
    intro q hq T hT hqT B hB hqB
    have ht := Finset.mem_erase.mp hT
    have hb := Finset.mem_erase.mp hB
    rcases hitExhaustV13 (hcap q (Finset.mem_inter.mp hq).1) hC ht.2 hb.2
        (Ne.symm ht.1) (Finset.mem_inter.mp hq).2 hqT hqB with he | he
    · exact False.elim (hb.1 he)
    · exact he
  have hcnU : c ∉ U := fun h => hY'.1 (hunique c hc hu h hy hcY)
  have hcnV : c ∉ V := fun h => hY'.2 (hunique c hc hv h hy hcY)
  have hdnU : d ∉ U := fun h => hZ'.1 (hunique d hd hu h hz hdZ)
  have hdnV : d ∉ V := fun h => hZ'.2.1 (hunique d hd hv h hz hdZ)
  have hcd : c ≠ d := by
    intro he; subst d; exact hZ'.2.2 (hunique c hc hy hcY hz hdZ)
  have hm := missTwoV13 (T := U ∪ V) hc'.1 hd'.1 hcd (by simp [hcnU,hcnV]) (by simp [hdnU,hdnV])
  rcases hj U hu'.2 V hv'.2 with hj' | ⟨B,hB,he⟩
  · omega
  have haB : a∈B := (Finset.mem_inter.mp (he.symm ▸ Finset.mem_inter.mpr
    ⟨Finset.mem_union.mpr (Or.inl haU),ha'.1⟩)).1
  have hbB : b∈B := (Finset.mem_inter.mp (he.symm ▸ Finset.mem_inter.mpr
    ⟨Finset.mem_union.mpr (Or.inr hbV),hb'.1⟩)).1
  have hcB : c∉B := by
    intro h
    have h' : c∈(U∪V)∩W := he ▸ Finset.mem_inter.mpr ⟨h,hc'.1⟩
    exact (by simp [hcnU,hcnV] : c∉U∪V) (Finset.mem_inter.mp h').1
  have hBC : B ≠ C := fun e => hcB (e.symm ▸ hc'.2)
  have hBe : B∈K.erase C := Finset.mem_erase.mpr ⟨hBC,hB⟩
  exact hVU' ((hunique b hb hv hbV hBe hbB).symm.trans (hunique a ha hu haU hBe haB))

/-- Cover split according to whether a positive row meets X or Y. -/
private theorem coverUnionV13 (K : Family α) (X Y : Finset α) :
    coveredRows K (X∪Y)=coveredRows K X ∪ coveredRows K Y := by
  classical
  ext T
  simp only [coveredRows,Finset.mem_filter,Finset.mem_union]
  aesop

private theorem coverMonoV13 {K G : Family α} {W V : Finset α} (hK : K⊆G) (hW : W⊆V) :
    coveredRows K W ⊆ coveredRows G V := by
  intro T hT
  obtain ⟨ht,b,hb,hbt⟩ := coveredWitnessV13 hT
  exact coveredMemV13 (hK ht) (hW hb) hbt

/-- A crownish actual anchor uses all but at most one column. The omitted
column can supply at most two further rows. -/
theorem crownish_anchor_bound_v13 {K : Family α} {W C : Finset α}
    (hC : C∈K) (hcap : ∀ b∈W, freq K b≤2) (hj : CrownJoinV13 K W)
    (hc : (W\C).card≤1) : (coveredRows K W).card≤6 := by
  classical
  let G := K.erase C
  have hA := anchor_other_hits_v13 hC hcap hj
  have hB : (coveredRows G (W\C)).card≤2 := by
    by_cases h0 : (W\C).Nonempty
    · obtain ⟨b,hb⟩ := h0
      have hs : ({b}:Finset α)⊆W\C := by simpa using hb
      have he := Finset.eq_of_subset_of_card_le hs (by simpa using hc)
      have he' : coveredRows G {b}=column G b := by ext T; simp [coveredRows,column]
      rw [← he,he']
      exact le_trans (freq_mono (Finset.erase_subset _ _) b) (hcap b (Finset.mem_sdiff.mp hb).1)
    · have he : W\C=∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      simp [he,coveredRows]
  have hw : (W∩C) ∪ (W\C)=W := by ext b; simp; tauto
  have he := coverUnionV13 G (W∩C) (W\C)
  rw [hw] at he
  have hs := Finset.card_union_add_card_inter (coveredRows G (W∩C)) (coveredRows G (W\C))
  have hsub : coveredRows K W ⊆ insert C (coveredRows G W) := by
    intro T hT
    obtain ⟨ht,b,hb,hbt⟩ := coveredWitnessV13 hT
    by_cases h : T=C
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (coveredMemV13 (Finset.mem_erase.mpr ⟨h,ht⟩) hb hbt))
  have hcount := Finset.card_le_card hsub
  have hi := Finset.card_insert_le C (coveredRows G W)
  change (coveredRows G (W∩C)).card ≤ 3 at hA
  rw [he] at hi hcount
  omega


/-- The actual physical row is maximal with respect to the projection. -/
def MaxProjectionV13 (K : Family α) (W C : Finset α) : Prop :=
  C∈K ∧ ∀ B∈K, C∩W⊆B∩W → B∩W=C∩W

private theorem maxProjectionAboveV13 {K : Family α} {W T : Finset α} (hT : T∈K) :
    ∃ C, MaxProjectionV13 K W C ∧ T∩W⊆C∩W := by
  classical
  let P := K.image (fun B=>B∩W)
  obtain ⟨D,hD,hTD⟩ := maximal_above_v8 (S:=P)
    (Finset.mem_image.mpr ⟨T,hT,rfl⟩ : T∩W∈P)
  have hm := max_mem_v8 hD
  obtain ⟨C,hC,he⟩ := Finset.mem_image.mp hm
  refine ⟨C,⟨hC,?_⟩,by rw [he]; exact hTD⟩
  intro B hB hCB
  have hb : B∩W∈P := Finset.mem_image.mpr ⟨B,hB,rfl⟩
  unfold MaxRows at hD
  exact ((Finset.mem_filter.mp hD).2 _ hb (by rwa [he] at hCB)).symm.trans he.symm

private theorem unionProjLeftV13 (W T U : Finset α) : T∩W⊆(T∪U)∩W := by
  intro b hb
  exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hb).1),(Finset.mem_inter.mp hb).2⟩

private theorem unionProjRightV13 (W T U : Finset α) : U∩W⊆(T∪U)∩W := by
  intro b hb
  exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hb).1),(Finset.mem_inter.mp hb).2⟩

private theorem maxPairCrownV13 {K : Family α} {W C D : Finset α}
    (hj : CrownJoinV13 K W) (hc : MaxProjectionV13 K W C) (hd : MaxProjectionV13 K W D)
    (hne : C∩W ≠ D∩W) : (W\(C∪D)).card≤1 := by
  rcases hj C hc.1 D hd.1 with h | ⟨B,hB,hBproj⟩
  · exact h
  · have heC := hc.2 B hB (by rw [hBproj]; exact unionProjLeftV13 W C D)
    have heD := hd.2 B hB (by rw [hBproj]; exact unionProjRightV13 W C D)
    exact False.elim (hne (heC.symm.trans heD))

private theorem coverRemoveV13 (K P : Family α) (W : Finset α) :
    (coveredRows K W).card ≤ (coveredRows (K\P) W).card+P.card := by
  classical
  have hs : coveredRows K W ⊆ coveredRows (K\P) W ∪ P := by
    intro T hT
    obtain ⟨ht,b,hb,hbt⟩ := coveredWitnessV13 hT
    by_cases h : T∈P
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (coveredMemV13 (Finset.mem_sdiff.mpr ⟨ht,h⟩) hb hbt))
  have h := Finset.card_le_card hs
  have h' := Finset.card_union_add_card_inter (coveredRows (K\P) W) P
  omega

/-- With two different maximal projections, each side supports at most two
additional physical rows. A join of one of three with the opposite maximum
would miss two disjoint anchor coordinates and strictly enlarge the maximum. -/
theorem two_max_side_v13 {K G : Family α} {W C D : Finset α}
    (hcap : ∀ b∈W, freq K b≤2) (hj : CrownJoinV13 K W)
    (hc : C∈K) (hd : MaxProjectionV13 K W D) (hne : C≠D)
    (hG : G⊆K\{C,D}) : (coveredRows G (W∩C)).card≤2 := by
  classical
  let S := coveredRows G (W∩C)
  change S.card ≤ 2
  by_contra hn
  obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨V,hV,hvu⟩ := pickOutsideV13 (S:=S) (P:={U}) (by simpa using (show 1<S.card by omega))
  obtain ⟨Y,hY,hyuv⟩ := pickOutsideV13 (S:=S) (P:={U,V}) (by
    have hc' : ({U,V}:Family α).card≤2 := by by_cases e : U=V <;> simp [e]
    omega)
  have hvu' : V≠U := by simpa using hvu
  have hyuv' : Y≠U ∧ Y≠V := by simpa using hyuv
  have hrow : ∀ T∈G, T∈K ∧ T≠C ∧ T≠D := by
    intro T hT
    have h := Finset.mem_sdiff.mp (hG hT)
    exact ⟨h.1,by simpa using h.2⟩
  have hmissD : ∀ q∈W∩C, ∀ T∈G, q∈T → q∉D := by
    intro q hq T hT hqT hqD
    rcases hitExhaustV13 (hcap q (Finset.mem_inter.mp hq).1) hc hd.1 (hrow T hT).1
      hne (Finset.mem_inter.mp hq).2 hqD hqT with e | e
    · exact (hrow T hT).2.1 e
    · exact (hrow T hT).2.2 e
  have hunique : ∀ q∈W∩C, ∀ {T}, T∈G → q∈T → ∀ {B}, B∈G → q∈B → B=T := by
    intro q hq T hT hqT B hB hqB
    rcases hitExhaustV13 (hcap q (Finset.mem_inter.mp hq).1) hc (hrow T hT).1 (hrow B hB).1
      (Ne.symm (hrow T hT).2.1) (Finset.mem_inter.mp hq).2 hqT hqB with e | e
    · exact False.elim ((hrow B hB).2.1 e)
    · exact e
  obtain ⟨hu,a,ha,haU⟩ := coveredWitnessV13 hU
  obtain ⟨hv,b,hb,hbV⟩ := coveredWitnessV13 hV
  obtain ⟨hy,c,hc',hcY⟩ := coveredWitnessV13 hY
  have haD := hmissD a ha U hu haU
  have hbD := hmissD b hb V hv hbV
  have hcD := hmissD c hc' Y hy hcY
  have hbU : b∉U := fun h=>hvu' (hunique b hb hu h hv hbV)
  have hcU : c∉U := fun h=>hyuv'.1 (hunique c hc' hu h hy hcY)
  have hbc : b≠c := by intro he; subst c; exact hyuv'.2 (hunique b hb hv hbV hy hcY)
  have hm := missTwoV13 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hc').1 hbc
    (by simp [hbD,hbU] : b∉D∪U) (by simp [hcD,hcU] : c∉D∪U)
  rcases hj D hd.1 U (hrow U hu).1 with hj' | ⟨B,hB,he⟩
  · omega
  have hh := hd.2 B hB (by rw [he]; exact unionProjLeftV13 W D U)
  have haJ : a∈(D∪U)∩W := Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr haU),(Finset.mem_inter.mp ha).1⟩
  rw [←he,hh] at haJ
  exact haD (Finset.mem_inter.mp haJ).1

private theorem pairMissUnionV13 {W C D E : Finset α}
    (hCD : (W\(C∪D)).card≤1) (hCE : (W\(C∪E)).card≤1) (hDE : (W\(D∪E)).card≤1) :
    ((W\(C∪D))∪(W\(C∪E))∪(W\(D∪E))).card≤3 := by
  have h1 := Finset.card_union_add_card_inter (W\(C∪D)) (W\(C∪E))
  have h2 := Finset.card_union_add_card_inter ((W\(C∪D))∪(W\(C∪E))) (W\(D∪E))
  omega

/-- Three chosen maximal projections are enough: a residual hit must miss
at least two of the three anchors. Each pair omits at most one coordinate. -/
theorem three_max_residual_v13 {K G : Family α} {W C D E : Finset α}
    (hcap : ∀ b∈W, freq K b≤2) (hC : C∈K) (hD : D∈K) (hE : E∈K)
    (hCD : C≠D) (hCE : C≠E) (hDE : D≠E)
    (hCDm : (W\(C∪D)).card≤1) (hCEm : (W\(C∪E)).card≤1) (hDEm : (W\(D∪E)).card≤1)
    (hG : G⊆K\{C,D,E}) : (coveredRows G W).card≤3 := by
  classical
  let P := ({C,D,E}:Family α)
  let X := W\(C∪D)
  let Y := W\(C∪E)
  let Z := W\(D∪E)
  let U := X∪Y∪Z
  have hrow : ∀ T∈G, T∈K ∧ T≠C ∧ T≠D ∧ T≠E := by
    intro T hT
    have h := Finset.mem_sdiff.mp (hG hT)
    exact ⟨h.1,by simpa using h.2⟩
  have hCov : coveredRows G W ⊆ coveredRows G U := by
    intro T hT
    obtain ⟨ht,b,hb,hbt⟩ := coveredWitnessV13 hT
    have hh := hrow T ht
    have hbu : b∈U := by
      have cd : ¬(b∈C ∧ b∈D) := by
        rintro ⟨hc,hd⟩
        exact (hitExhaustV13 (hcap b hb) hC hD hh.1 hCD hc hd hbt).elim hh.2.1 hh.2.2.1
      have ce : ¬(b∈C ∧ b∈E) := by
        rintro ⟨hc,he⟩
        exact (hitExhaustV13 (hcap b hb) hC hE hh.1 hCE hc he hbt).elim hh.2.1 hh.2.2.2
      have de : ¬(b∈D ∧ b∈E) := by
        rintro ⟨hd,he⟩
        exact (hitExhaustV13 (hcap b hb) hD hE hh.1 hDE hd he hbt).elim hh.2.2.1 hh.2.2.2
      simp only [U,X,Y,Z,Finset.mem_union,Finset.mem_sdiff]
      tauto






    exact coveredMemV13 ht hbu hbt
  have hcnt := Finset.card_le_card hCov
  have hU := pairMissUnionV13 hCDm hCEm hDEm
  by_cases hcommon : ∃ b∈W, b∉C ∧ b∉D ∧ b∉E
  · obtain ⟨b,hb,hc,hd,he⟩ := hcommon
    have hx : b∈X := by simp [X,hb,hc,hd]
    have hy : b∈Y := by simp [Y,hb,hc,he]
    have hz : b∈Z := by simp [Z,hb,hd,he]
    have ex : X={b} := (Finset.eq_of_subset_of_card_le (show ({b}:Finset α)⊆X by simpa using hx) (by simpa using hCDm)).symm
    have ey : Y={b} := (Finset.eq_of_subset_of_card_le (show ({b}:Finset α)⊆Y by simpa using hy) (by simpa using hCEm)).symm
    have ez : Z={b} := (Finset.eq_of_subset_of_card_le (show ({b}:Finset α)⊆Z by simpa using hz) (by simpa using hDEm)).symm
    have hu : U={b} := by simp [U,ex,ey,ez]
    have hEq : coveredRows G U=column G b := by rw [hu]; ext T; simp [coveredRows,column]
    rw [hEq] at hcnt
    have h := freq_mono (fun T hT=>(hrow T hT).1) b
    change (column G b).card≤freq K b at h
    have h2 := hcap b hb
    omega
  · have hsingle : ∀ b∈U, freq G b≤1 := by
      intro b hb
      have hw : b∈W := by
        simp only [U,X,Y,Z,Finset.mem_union,Finset.mem_sdiff] at hb
        tauto
      have hseen : b∈C ∨ b∈D ∨ b∈E := by
        apply Classical.byContradiction; intro hn
        push_neg at hn
        exact hcommon ⟨b,hw,hn⟩
      have hs : ∀ T, T∈G → b∈T → ∀ B, B∈G → b∈B → B=T := by
        intro T ht hbt B hB hbB
        have ht' := hrow T ht
        have hb' := hrow B hB
        rcases hseen with hc|hd|he
        · rcases hitExhaustV13 (hcap b hw) hC ht'.1 hb'.1 (Ne.symm ht'.2.1) hc hbt hbB with e|e
          · exact False.elim (hb'.2.1 e)
          · exact e
        · rcases hitExhaustV13 (hcap b hw) hD ht'.1 hb'.1 (Ne.symm ht'.2.2.1) hd hbt hbB with e|e
          · exact False.elim (hb'.2.2.1 e)
          · exact e
        · rcases hitExhaustV13 (hcap b hw) hE ht'.1 hb'.1 (Ne.symm ht'.2.2.2) he hbt hbB with e|e
          · exact False.elim (hb'.2.2.2 e)
          · exact e
      by_cases hN : (column G b).Nonempty
      · obtain ⟨T,hT⟩ := hN
        have ht := Finset.mem_filter.mp hT
        have hc : column G b⊆({T}:Family α) := by
          intro B hB
          have hb' := Finset.mem_filter.mp hB
          exact Finset.mem_singleton.mpr (hs T ht.1 ht.2 B hb'.1 hb'.2)
        have h := Finset.card_le_card hc
        simpa [freq] using h
      · have h : column G b=∅ := Finset.not_nonempty_iff_eq_empty.mp hN
        simp [freq,h]
    have h := singleton_columns_cover_bound G U hsingle
    change U.card≤3 at hU
    omega

/-- Pure combinatorial q=2 support bound. No distinction of columns or
finite mask enumeration is required. K contains PHYSICAL rows. -/
theorem two_hit_crown_support_v13 {K : Family α} {W : Finset α}
    (hcap : ∀ b∈W, freq K b≤2) (hj : CrownJoinV13 K W) : (coveredRows K W).card≤6 := by
  classical
  by_cases hhigh : ∃ C∈K, (W\C).card≤1
  · obtain ⟨C,hC,hc⟩ := hhigh
    exact crownish_anchor_bound_v13 hC hcap hj hc
  by_cases hK : K.Nonempty
  · obtain ⟨T,hT⟩ := hK
    obtain ⟨C,hC,_⟩ := maxProjectionAboveV13 (W:=W) hT
    by_cases h2 : ∃ D, MaxProjectionV13 K W D ∧ D∩W≠C∩W
    · obtain ⟨D,hD,hDC⟩ := h2
      have hCD : C≠D := fun e=>hDC (by rw [e])
      have hCDm := maxPairCrownV13 hj hC hD hDC.symm
      by_cases h3 : ∃ E, MaxProjectionV13 K W E ∧ E∩W≠C∩W ∧ E∩W≠D∩W
      · obtain ⟨E,hE,hEC,hED⟩ := h3
        have hCE : C≠E := fun e=>hEC (by rw [e])
        have hDE : D≠E := fun e=>hED (by rw [e])
        let P := ({C,D,E}:Family α)
        let G := K\P
        have h := three_max_residual_v13 (G:=G) hcap hC.1 hD.1 hE.1 hCD hCE hDE hCDm
          (maxPairCrownV13 hj hC hE hEC.symm) (maxPairCrownV13 hj hD hE hED.symm) (fun _ h=>h)
        have hc := coverRemoveV13 K P W
        have hp : P.card=3 := by simp [P,hCD,hCE,hDE]
        change (coveredRows G W).card≤3 at h
        change (coveredRows K W).card ≤ (coveredRows G W).card + P.card at hc
        omega
      · let P := ({C,D}:Family α)
        let G := K\P
        have hl := two_max_side_v13 (G:=G) hcap hj hC.1 hD hCD (fun _ h=>h)
        have hr := two_max_side_v13 (G:=G) hcap hj hD.1 hC hCD.symm (by
          intro T hT
          simpa [G,P,Finset.mem_sdiff,or_comm] using hT)
        have hs : coveredRows G W⊆coveredRows G (W∩C)∪coveredRows G (W∩D) := by
          intro B hB
          obtain ⟨hb,b,hw,hbB⟩ := coveredWitnessV13 hB
          obtain ⟨E,hE,hBE⟩ := maxProjectionAboveV13 (W:=W) (Finset.mem_sdiff.mp hb).1
          have he : E∩W=C∩W ∨ E∩W=D∩W := by
            apply Classical.byContradiction; intro hn
            push_neg at hn
            exact h3 ⟨E,hE,hn⟩
          have hbE := hBE (Finset.mem_inter.mpr ⟨hbB,hw⟩)
          rcases he with e|e
          · rw [e] at hbE
            exact Finset.mem_union.mpr (Or.inl (coveredMemV13 hb (Finset.mem_inter.mpr ⟨hw,(Finset.mem_inter.mp hbE).1⟩) hbB))
          · rw [e] at hbE
            exact Finset.mem_union.mpr (Or.inr (coveredMemV13 hb (Finset.mem_inter.mpr ⟨hw,(Finset.mem_inter.mp hbE).1⟩) hbB))
        have hn := Finset.card_le_card hs
        have hu := Finset.card_union_add_card_inter (coveredRows G (W∩C)) (coveredRows G (W∩D))
        have hc := coverRemoveV13 K P W
        have hp : P.card=2 := by simp [P,hCD]
        change (coveredRows G W).card≤_ at hn
        change (coveredRows K W).card ≤ (coveredRows G W).card + P.card at hc
        omega
    · have hs : coveredRows (K.erase C) W⊆coveredRows (K.erase C) (W∩C) := by
        intro B hB
        obtain ⟨hb,b,hw,hbB⟩ := coveredWitnessV13 hB
        obtain ⟨D,hD,hBD⟩ := maxProjectionAboveV13 (W:=W) (Finset.mem_erase.mp hb).2
        have he : D∩W=C∩W := by apply Classical.byContradiction; intro hn; exact h2 ⟨D,hD,hn⟩
        have hh := hBD (Finset.mem_inter.mpr ⟨hbB,hw⟩)
        rw [he] at hh
        exact coveredMemV13 hb (Finset.mem_inter.mpr ⟨hw,(Finset.mem_inter.mp hh).1⟩) hbB
      have h := Finset.card_le_card hs
      have h' := anchor_other_hits_v13 hC.1 hcap hj
      have hc := coverRemoveV13 K {C} W
      have he : K\({C}:Family α)=K.erase C := by ext T; simp [and_comm]
      rw [he,Finset.card_singleton] at hc
      omega
  · have he : K=∅ := Finset.not_nonempty_iff_eq_empty.mp hK
    simp [he,coveredRows]

#print axioms two_hit_crown_support_v13

/-- Two near-full physical anchors consume all but two incidences. Hence at
most four positive physical rows survive in total. -/
theorem two_crownish_anchors_support_v13 {K : Family α} {W X Y : Finset α}
    (hcap : ∀ b∈W, freq K b≤2) (hx : X∈K) (hy : Y∈K) (hxy : X≠Y)
    (hxm : (W\X).card≤1) (hym : (W\Y).card≤1) : (coveredRows K W).card≤4 := by
  classical
  let P := ({X,Y}:Family α)
  let G := K\P
  let U := (W\X)∪(W\Y)
  have hG : G⊆K := fun _ h=>(Finset.mem_sdiff.mp h).1
  have hrow : ∀ T∈G, T≠X ∧ T≠Y := by
    intro T hT
    have h := (Finset.mem_sdiff.mp hT).2
    simpa [P] using h
  have hs : coveredRows G W⊆coveredRows G U := by
    intro T hT
    obtain ⟨ht,b,hb,hbT⟩ := coveredWitnessV13 hT
    have hbU : b∈U := by
      by_contra hn
      have hh : b∈X ∧ b∈Y := by
        simp [U,hb] at hn
        tauto
      rcases hitExhaustV13 (hcap b hb) hx hy (hG ht) hxy hh.1 hh.2 hbT with e|e
      · exact (hrow T ht).1 e
      · exact (hrow T ht).2 e
    exact coveredMemV13 ht hbU hbT
  have hcnt := Finset.card_le_card hs
  have hu : U.card≤2 := by
    have h := Finset.card_union_add_card_inter (W\X) (W\Y)
    change ((W\X)∪(W\Y)).card≤2
    omega
  have hg : (coveredRows G U).card≤2 := by
    by_cases hc : ∃ b∈W, b∉X ∧ b∉Y
    · obtain ⟨b,hb,hbx,hby⟩ := hc
      have heX : W\X={b} := (Finset.eq_of_subset_of_card_le
        (show ({b}:Finset α)⊆W\X by simp [hb,hbx]) (by simpa using hxm)).symm
      have heY : W\Y={b} := (Finset.eq_of_subset_of_card_le
        (show ({b}:Finset α)⊆W\Y by simp [hb,hby]) (by simpa using hym)).symm
      have he : U={b} := by simp [U,heX,heY]
      rw [he]
      have he' : coveredRows G {b}=column G b := by ext T; simp [coveredRows,column]
      rw [he']
      exact le_trans (freq_mono hG b) (hcap b hb)
    · have hsingle : ∀ b∈U, freq G b≤1 := by
        intro b hb
        have hw : b∈W := by simp only [U,Finset.mem_union,Finset.mem_sdiff] at hb; tauto
        have hseen : b∈X ∨ b∈Y := by
          by_contra hn
          push_neg at hn
          exact hc ⟨b,hw,hn⟩
        have hP : P⊆K := by
          intro T ht
          simp only [P,Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with e|e
          · simpa [e] using hx
          · simpa [e] using hy
        have hp : 1≤freq P b := by
          rcases hseen with h|h
          · exact freq_pos_of_active ⟨X,by simp [P],h⟩
          · exact freq_pos_of_active ⟨Y,by simp [P],h⟩
        have h := freq_sdiff_exact_v8 hP b
        have hb' := hcap b hw
        change freq G b+freq P b=freq K b at h
        omega
      exact le_trans (singleton_columns_cover_bound G U hsingle) hu
  have h := coverRemoveV13 K P W
  have hp : P.card=2 := by simp [P,hxy]
  change (coveredRows G W).card≤(coveredRows G U).card at hcnt
  change (coveredRows K W).card ≤ (coveredRows G W).card + P.card at h
  omega

#print axioms two_crownish_anchors_support_v13
end Frankl78
