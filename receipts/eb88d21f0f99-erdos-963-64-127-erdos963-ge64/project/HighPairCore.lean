import MergeNodup
import HighProfiles
open Finset
namespace H17Proof

/-- Check that a list of classes is strictly increasing (hence Nodup). -/
def isAsc : List Class → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.val < b.val) && isAsc (b :: rest)

lemma isAsc_pairwise : ∀ {xs : List Class}, isAsc xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := isAsc_pairwise h.2
    have hlt : a < b := h.1
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hrest⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hlt
    · exact lt_trans hlt ((List.pairwise_cons.mp hrest).1 c hc')

lemma isAsc_nodup {xs : List Class} (h : isAsc xs = true) : xs.Nodup :=
  (isAsc_pairwise h).imp (fun hlt => ne_of_lt hlt)

/-- Choose all sublists of length `k` from `xs`. -/
def chooseK : ℕ → List Class → List (List Class)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (chooseK k xs).map (x :: ·) ++ chooseK (k + 1) xs

lemma chooseK_complete : ∀ (k : ℕ) (xs : List Class) (D : Finset Class),
    xs.Nodup → (∀ i ∈ D, i ∈ xs) → D.card = k →
    ∃ L ∈ chooseK k xs, ∀ i, i ∈ L ↔ i ∈ D
  | 0, xs, D, _, _, hcard => by
    refine ⟨[], by simp [chooseK], fun i => ?_⟩
    simp [card_eq_zero.mp hcard]
  | k + 1, [], D, _, hsub, hcard => by
    have hne : D.Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    exact (List.not_mem_nil (hsub i hi)).elim
  | k + 1, x :: xs, D, hnd, hsub, hcard => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hx : x ∈ D
    · obtain ⟨L, hL, hiff⟩ := chooseK_complete k xs (D.erase x) hnd'.2
        (fun i hi => (List.mem_cons.mp (hsub i (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1)
        (by rw [card_erase_of_mem hx, hcard]; rfl)
      refine ⟨x :: L, List.mem_append_left _ (List.mem_map_of_mem hL), fun i => ?_⟩
      simp only [List.mem_cons, hiff, mem_erase]
      by_cases e : i = x
      · subst e; simp [hx]
      · simp [e]
    · obtain ⟨L, hL, hiff⟩ := chooseK_complete (k + 1) xs D hnd'.2
        (fun i hi => (List.mem_cons.mp (hsub i hi)).resolve_left (fun e => hx (e ▸ hi)))
        hcard
      exact ⟨L, List.mem_append_right _ hL, hiff⟩

def makePairProfile (supp D : List Class) : Profile :=
  supp.map fun i => (representative i, if D.contains i then 2 else 1)

/-- Soundness for a single exception support `supp` with `goods` witnesses and `bads` list. -/
theorem excSupport_sound (supp bads : List Class)
    (goods : List (Class × Class × Class × Class × Class))
    (hsupp_asc : isAsc supp = true)
    (hbads_asc : isAsc bads = true)
    (hgoods_ok : goods.all (fun g =>
      supp.contains g.1 && supp.contains g.2.1 && supp.contains g.2.2.1 &&
      supp.contains g.2.2.2.1 && supp.contains g.2.2.2.2 &&
      fastPair g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2) = true)
    (hcover : supp.all (fun i => bads.contains i || goods.any (fun g => g.1 == i)) = true)
    (hprofs : ∀ L ∈ chooseK (17 - supp.length) bads,
      L.contains 0 = true → Solved (makePairProfile supp L))
    (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17)
    (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2)
    (hocc : occupied (multiplicity A u) = supp.toFinset) : Goal A := by
  set m := multiplicity A u
  have hmem_pos : ∀ i ∈ supp, 0 < m i := by
    intro i hi
    have : i ∈ occupied m := hocc ▸ List.mem_toFinset.mpr hi
    exact (mem_filter.mp this).2
  by_cases hgood_hit : ∃ g ∈ goods, 2 ≤ m g.1
  · obtain ⟨⟨x, y, z, w, v⟩, hg, hx2⟩ := hgood_hit
    have hchk := List.all_eq_true.mp hgoods_ok _ hg
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨_, hy⟩, hz⟩, hw⟩, hv⟩, hfp⟩ := hchk
    exact applyPair hx2 (hmem_pos y hy) (hmem_pos z hz) (hmem_pos w hw) (hmem_pos v hv) hfp
  · push_neg at hgood_hit
    let D : Finset Class := (occupied m).filter (fun i => m i = 2)
    have hD_sub_bads : ∀ i ∈ D, i ∈ bads := by
      intro i hi
      obtain ⟨hio, hi2⟩ := mem_filter.mp hi
      have his : i ∈ supp := List.mem_toFinset.mp (hocc ▸ hio)
      have hc := List.all_eq_true.mp hcover i his
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with hb | ⟨g, hg, hgi⟩
      · exact hb
      · have := hgood_hit g hg
        rw [hgi] at this
        omega
    have hocc_card : (occupied m).card = supp.length := by
      rw [hocc, List.toFinset_card_of_nodup (isAsc_nodup hsupp_asc)]
    have hD_card : D.card = 17 - supp.length := by
      have hsum_occ : ∑ i ∈ occupied m, m i = 17 := by
        rw [← htot]
        exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
      have hsplit : ∑ i ∈ occupied m, m i = (occupied m).card + D.card := by
        have hval : ∀ i ∈ occupied m, m i = 1 + if m i = 2 then 1 else 0 := by
          intro i hi
          have hpos : 0 < m i := (mem_filter.mp hi).2
          have hle := hle2 i
          split <;> omega
        rw [sum_congr rfl hval, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
            sum_boole, Nat.cast_id]
      omega
    obtain ⟨L, hL, hiff⟩ := chooseK_complete (17 - supp.length) bads D (isAsc_nodup hbads_asc) hD_sub_bads hD_card
    have h0D : (0 : Class) ∈ D := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, h0⟩
    have h0L : L.contains 0 = true := by
      simp only [List.contains_eq_mem, decide_eq_true_eq]
      exact (hiff 0).mpr h0D
    apply hprofs L hL h0L A u
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    dsimp only
    by_cases hiL : L.contains i = true
    · simp only [hiL, ↓reduceIte]
      have hiD : i ∈ D := (hiff i).mp (by simpa [List.contains_eq_mem] using hiL)
      have : m i = 2 := (mem_filter.mp hiD).2
      exact this.ge
    · have hiL' : L.contains i = false := Bool.eq_false_iff.mpr hiL
      simp only [hiL', Bool.false_eq_true, ↓reduceIte]
      exact hmem_pos i hi

inductive TreePair where
  | small
  | pair0 (y z w v : Class)
  | pure6 (a b c d e f : Class)
  | tooManyGood (ws : List (Class × Class × Class × Class × Class))
  | exc (idx : ℕ)
  | split (v : Class) (yes no : TreePair)

def checkTreePair (excs : Array (List Class)) : List Class → List Class → TreePair → Bool
  | fixed, avail, .small => decide (fixed.length + avail.length < 9)
  | fixed, _, .pair0 y z w v =>
    fixed.contains y && fixed.contains z && fixed.contains w && fixed.contains v &&
    fastPair 0 y z w v
  | fixed, _, .pure6 a b c d e f =>
    fixed.contains a && fixed.contains b && fixed.contains c &&
    fixed.contains d && fixed.contains e && fixed.contains f &&
    fastPure6 a b c d e f
  | fixed, avail, .tooManyGood ws =>
    decide (2 * (fixed.length + avail.length) < 17 + ws.length) &&
    isAsc (ws.map Prod.fst) &&
    ws.all fun g =>
      fixed.contains g.1 && fixed.contains g.2.1 && fixed.contains g.2.2.1 &&
      fixed.contains g.2.2.2.1 && fixed.contains g.2.2.2.2 &&
      fastPair g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  | fixed, avail, .exc idx =>
    avail.isEmpty &&
    match excs[idx]? with
    | none => false
    | some s => fixed.all (fun i => s.contains i) && s.all (fun i => fixed.contains i)
  | fixed, avail, .split v yes no =>
    avail.contains v &&
    checkTreePair excs (v :: fixed) (avail.erase v) yes &&
    checkTreePair excs fixed (avail.erase v) no

theorem checkTreePair_sound (excs : Array (List Class))
    (hexcs : ∀ (idx : ℕ) (s : List Class), excs[idx]? = some s →
      ∀ (A : Finset ℕ) (u : ℤ),
        (∑ i, multiplicity A u i) = 17 → multiplicity A u 0 = 2 →
        (∀ i, multiplicity A u i ≤ 2) → occupied (multiplicity A u) = s.toFinset → Goal A)
    (t : TreePair) (fixed avail : List Class)
    (ok : checkTreePair excs fixed avail t = true)
    (A : Finset ℕ) (u : ℤ)
    (htot : (∑ i, multiplicity A u i) = 17)
    (h0 : multiplicity A u 0 = 2)
    (hle2 : ∀ i, multiplicity A u i ≤ 2)
    (hcard : 9 ≤ (occupied (multiplicity A u)).card)
    (hfix : ∀ i ∈ fixed, i ∈ occupied (multiplicity A u))
    (hcov : ∀ i ∈ occupied (multiplicity A u), i ∈ fixed ∨ i ∈ avail) : Goal A := by
  set m := multiplicity A u
  induction t generalizing fixed avail with
  | small =>
    have hlt : fixed.length + avail.length < 9 := of_decide_eq_true ok
    have hsub : occupied m ⊆ fixed.toFinset ∪ avail.toFinset := by
      intro i hi
      rcases hcov i hi with hf | ha
      · exact mem_union_left _ (List.mem_toFinset.mpr hf)
      · exact mem_union_right _ (List.mem_toFinset.mpr ha)
    have hb : (occupied m).card ≤ fixed.length + avail.length :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (List.toFinset_card_le fixed) (List.toFinset_card_le avail)))
    omega
  | pair0 y z w v =>
    simp only [checkTreePair, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hy, hz⟩, hw⟩, hv⟩, hfp⟩ := ok
    exact applyPair h0.ge (mem_filter.mp (hfix y hy)).2 (mem_filter.mp (hfix z hz)).2
      (mem_filter.mp (hfix w hw)).2 (mem_filter.mp (hfix v hv)).2 hfp
  | pure6 a b c d e f =>
    simp only [checkTreePair, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hfp⟩ := ok
    exact applyPure6 (mem_filter.mp (hfix a ha)).2 (mem_filter.mp (hfix b hb)).2
      (mem_filter.mp (hfix c hc)).2 (mem_filter.mp (hfix d hd)).2
      (mem_filter.mp (hfix e he)).2 (mem_filter.mp (hfix f hf)).2 hfp
  | tooManyGood ws =>
    simp only [checkTreePair, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hbound, hasc⟩, hall⟩ := ok
    by_cases hhit : ∃ g ∈ ws, 2 ≤ m g.1
    · obtain ⟨⟨x, y, z, w, v⟩, hg, hx2⟩ := hhit
      have hchk := List.all_eq_true.mp hall _ hg
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨_, hy⟩, hz⟩, hw⟩, hv⟩, hfp⟩ := hchk
      exact applyPair hx2 (mem_filter.mp (hfix y hy)).2 (mem_filter.mp (hfix z hz)).2
        (mem_filter.mp (hfix w hw)).2 (mem_filter.mp (hfix v hv)).2 hfp
    · push_neg at hhit
      let G : Finset Class := (ws.map Prod.fst).toFinset
      let D : Finset Class := (occupied m).filter (fun i => m i = 2)
      have hG_sub : G ⊆ occupied m := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        have hchk := List.all_eq_true.mp hall _ hg
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
        exact hfix g.1 hchk.1.1.1.1.1
      have hdisj : Disjoint D G := by
        rw [disjoint_left]
        intro x hxD hxG
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxG)
        have h2 : m g.1 = 2 := (mem_filter.mp hxD).2
        have hlt := hhit g hg
        omega
      have hG_card : G.card = ws.length := by
        rw [List.toFinset_card_of_nodup (isAsc_nodup hasc), List.length_map]
      have hsum_occ : ∑ i ∈ occupied m, m i = 17 := by
        rw [← htot]
        exact sum_subset (subset_univ _) (fun i _ hi => by simpa [occupied] using hi)
      have hsplit : ∑ i ∈ occupied m, m i = (occupied m).card + D.card := by
        have hval : ∀ i ∈ occupied m, m i = 1 + if m i = 2 then 1 else 0 := by
          intro i hi
          have hpos : 0 < m i := (mem_filter.mp hi).2
          have hle := hle2 i
          split <;> omega
        rw [sum_congr rfl hval, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
            sum_boole, Nat.cast_id]
      have hDG_le : D.card + G.card ≤ (occupied m).card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset (filter_subset _ _) hG_sub)
      have hsub : occupied m ⊆ fixed.toFinset ∪ avail.toFinset := by
        intro i hi
        rcases hcov i hi with hf | ha
        · exact mem_union_left _ (List.mem_toFinset.mpr hf)
        · exact mem_union_right _ (List.mem_toFinset.mpr ha)
      have hb : (occupied m).card ≤ fixed.length + avail.length :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add (List.toFinset_card_le fixed) (List.toFinset_card_le avail)))
      omega
  | exc idx =>
    simp only [checkTreePair, Bool.and_eq_true, List.isEmpty_iff] at ok
    obtain ⟨havail, hmatch⟩ := ok
    subst havail
    cases he : excs[idx]? with
    | none => simp [he] at hmatch
    | some s =>
      simp only [he, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmatch
      have hocc : occupied m = s.toFinset := by
        ext i
        simp only [List.mem_toFinset]
        constructor
        · intro hi
          rcases hcov i hi with hf | ha
          · exact hmatch.1 i hf
          · simp at ha
        · intro his
          exact hfix i (hmatch.2 i his)
      exact hexcs idx s he A u htot h0 hle2 hocc
  | split v yes no ihy ihn =>
    simp only [checkTreePair, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨hv, hy⟩, hn⟩ := ok
    by_cases hvs : v ∈ occupied m
    · apply ihy (v :: fixed) (avail.erase v) hy
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hvs
        · exact hfix i hi'
      · intro i hi
        by_cases e : i = v
        · exact Or.inl (e ▸ List.mem_cons_self)
        · rcases hcov i hi with hf | ha
          · exact Or.inl (List.mem_cons_of_mem _ hf)
          · exact Or.inr (List.mem_erase_of_ne e |>.mpr ha)
    · apply ihn fixed (avail.erase v) hn hfix
      intro i hi
      rcases hcov i hi with hf | ha
      · exact Or.inl hf
      · have ne : i ≠ v := fun e => hvs (e ▸ hi)
        exact Or.inr (List.mem_erase_of_ne ne |>.mpr ha)

#print axioms excSupport_sound
#print axioms checkTreePair_sound
end H17Proof
