import SubsetSumCore
import Harper

open Finset BigOperators

namespace SubsetSums153

/-- Elementary floor for bounded nonnegative reals: if `0 ≤ r < N`, there exists `n < N` with `n ≤ r < n + 1`. -/
lemma exists_nat_floor_lt : ∀ (N : Nat) (r : ℝ), 0 ≤ r → r < (N : ℝ) →
    ∃ n : Nat, (n : ℝ) ≤ r ∧ r < (n : ℝ) + 1
  | 0, r, h0, hlt => by simp at hlt; linarith
  | N + 1, r, h0, hlt => by
    by_cases h : r < (N : ℝ)
    · exact exists_nat_floor_lt N r h0 h
    · push_neg at h
      refine ⟨N, h, ?_⟩
      push_cast at hlt
      exact hlt

noncomputable def realFloor (r : ℝ) : Nat :=
  if h : 0 ≤ r ∧ r < 153 then (exists_nat_floor_lt 153 r h.1 h.2).choose else 0

lemma realFloor_le {r : ℝ} (h0 : 0 ≤ r) (h153 : r < 153) : (realFloor r : ℝ) ≤ r := by
  unfold realFloor
  rw [dif_pos ⟨h0, h153⟩]
  exact (exists_nat_floor_lt 153 r h0 h153).choose_spec.1

lemma lt_realFloor_add_one {r : ℝ} (h0 : 0 ≤ r) (h153 : r < 153) : r < (realFloor r : ℝ) + 1 := by
  unfold realFloor
  rw [dif_pos ⟨h0, h153⟩]
  exact (exists_nat_floor_lt 153 r h0 h153).choose_spec.2

lemma realFloor_eq_iff {r : ℝ} (h0 : 0 ≤ r) (h153 : r < 153) (n : Nat) :
    realFloor r = n ↔ (n : ℝ) ≤ r ∧ r < (n : ℝ) + 1 := by
  constructor
  · rintro rfl; exact ⟨realFloor_le h0 h153, lt_realFloor_add_one h0 h153⟩
  · rintro ⟨h1, h2⟩
    have hf1 := realFloor_le h0 h153
    have hf2 := lt_realFloor_add_one h0 h153
    have hlt1 : (realFloor r : ℝ) < (n : ℝ) + 1 := by linarith
    have hlt2 : (n : ℝ) < (realFloor r : ℝ) + 1 := by linarith
    have hn1 : realFloor r < n + 1 := by exact_mod_cast hlt1
    have hn2 : n < realFloor r + 1 := by exact_mod_cast hlt2
    omega

/-! ### Prefix sets, closed neighborhoods on bitmasks, and the Extended Cutoff Lemma -/

/-- The `k`-th prefix of masks ordered by subset sum (`1 ≤ rk T m ≤ k`). -/
noncomputable def prefixSet (T : SepTuple) (k : Nat) : Finset (Fin 512) :=
  Finset.univ.filter (fun m => rk T m ≤ k)

/-- Inverse of `rk T`: for `1 ≤ r ≤ 512`, `rkInv T r` is the unique mask of rank `r`. -/
noncomputable def rkInv (T : SepTuple) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512) : Fin 512 :=
  (rk_surjective T r hr1 hr2).choose

lemma rk_rkInv (T : SepTuple) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512) :
    rk T (rkInv T r hr1 hr2) = r :=
  (rk_surjective T r hr1 hr2).choose_spec

/-- The `r`-th smallest subset sum (`1 ≤ r ≤ 512`). -/
noncomputable def rkVal (T : SepTuple) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512) : ℝ :=
  weight T.x (rkInv T r hr1 hr2)

lemma rkVal_eq_weight_of_rk (T : SepTuple) (m : Fin 512) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512)
    (h : rk T m = r) : rkVal T r hr1 hr2 = weight T.x m :=
  congrArg (weight T.x) (rk_injective T (by rw [rk_rkInv, h]))

lemma rkVal_le_iff (T : SepTuple) {r₁ r₂ : Nat} (h1a : 1 ≤ r₁) (h1b : r₁ ≤ 512)
    (h2a : 1 ≤ r₂) (h2b : r₂ ≤ 512) :
    rkVal T r₁ h1a h1b ≤ rkVal T r₂ h2a h2b ↔ r₁ ≤ r₂ := by
  unfold rkVal
  rw [← rk_le_iff, rk_rkInv, rk_rkInv]

lemma rkVal_diff_ge (T : SepTuple) {r₁ r₂ : Nat} (h1a : 1 ≤ r₁) (h1b : r₁ ≤ 512)
    (h2a : 1 ≤ r₂) (h2b : r₂ ≤ 512) (hle : r₁ ≤ r₂) :
    ((r₂ - r₁ : Nat) : ℝ) ≤ rkVal T r₂ h2a h2b - rkVal T r₁ h1a h1b := by
  have h := weight_diff_ge_rk_diff T (rkInv T r₁ h1a h1b) (rkInv T r₂ h2a h2b)
    (by rw [rk_rkInv, rk_rkInv]; exact hle)
  rw [rk_rkInv, rk_rkInv] at h
  exact h

lemma rkVal_compl (T : SepTuple) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512) :
    rkVal T (513 - r) (by omega) (by omega) = weight T.x ⟨511, by omega⟩ - rkVal T r hr1 hr2 := by
  have hcm : rk T (complMask (rkInv T r hr1 hr2)) = 513 - r := by
    rw [rk_complMask, rk_rkInv]
  rw [rkVal_eq_weight_of_rk T (complMask (rkInv T r hr1 hr2)) (513 - r) (by omega) (by omega) hcm]
  exact weight_complMask T.x _

lemma card_prefixSet (T : SepTuple) (k : Nat) (hk : k ≤ 512) :
    (prefixSet T k).card = k := by
  have himg : (prefixSet T k).image (rk T) = Finset.Icc 1 k := by
    ext r
    simp only [mem_image, prefixSet, mem_filter, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨m, hle, rfl⟩; exact ⟨rk_pos T m, hle⟩
    · rintro ⟨hr1, hr2⟩
      exact ⟨rkInv T r hr1 (le_trans hr2 hk), by rw [rk_rkInv]; exact hr2, rk_rkInv T r hr1 _⟩
  rw [← card_image_of_injective (prefixSet T k) (rk_injective T), himg]
  simp

/-- Closed Hamming-1 neighborhood of a mask `m : Fin 512`. -/
def nbr9 (m : Fin 512) : Finset (Fin 512) :=
  Finset.univ.filter (fun u => u = m ∨ (symmDiff (maskSet m) (maskSet u)).card = 1)

lemma weight_le_of_mem_nbr9 (T : SepTuple) {m u : Fin 512} (hu : u ∈ nbr9 m) :
    weight T.x u ≤ weight T.x m + T.x 8 := by
  simp only [nbr9, mem_filter, mem_univ, true_and] at hu
  rcases hu with rfl | hdist
  · linarith [T.hpos 8]
  · rw [Finset.card_eq_one] at hdist
    obtain ⟨i, hi⟩ := hdist
    have himem : i ∈ symmDiff (maskSet m) (maskSet u) := hi ▸ mem_singleton_self i
    rw [mem_symmDiff] at himem
    rcases himem with ⟨him, hiu⟩ | ⟨hiu, him⟩
    · -- maskSet u = (maskSet m).erase i, so weight u = weight m - x i < weight m + x 8
      have heq : maskSet u = (maskSet m).erase i := by
        ext j
        have hj : j ∈ symmDiff (maskSet m) (maskSet u) ↔ j = i := by rw [hi, mem_singleton]
        rw [mem_symmDiff] at hj
        simp only [mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hiu]
        · simp only [hji, ne_eq, not_false_eq_true, true_and]; tauto
      unfold weight
      rw [heq]
      have hadd := Finset.add_sum_erase (maskSet m) T.x him
      linarith [T.hpos i, T.hpos 8]
    · -- maskSet u = insert i (maskSet m), so weight u = weight m + x i ≤ weight m + x 8
      have heq : maskSet u = insert i (maskSet m) := by
        ext j
        have hj : j ∈ symmDiff (maskSet m) (maskSet u) ↔ j = i := by rw [hi, mem_singleton]
        rw [mem_symmDiff] at hj
        simp only [mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hiu]
        · simp only [hji, false_or]; tauto
      unfold weight
      rw [heq, sum_insert him]
      have hle : T.x i ≤ T.x 8 := by
        rcases eq_or_lt_of_le (Fin.le_last i) with h | h
        · rw [h]; rfl
        · exact le_of_lt (T.hinc h)
      linarith

/-- If `U` is a set of masks each in `nbr9 m` for some `m ∈ P_s` and `|U| ≥ s + q`,
    then `rkVal (s + q) ≤ rkVal s + T.x 8`. -/
lemma rkVal_span_le_M_of_subset (T : SepTuple) {s q : Nat} (hs1 : 1 ≤ s) (hsq : s + q ≤ 512)
    (U : Finset (Fin 512)) (hU : ∀ u ∈ U, ∃ m ∈ prefixSet T s, u ∈ nbr9 m)
    (hcard : s + q ≤ U.card) :
    rkVal T (s + q) (by omega) hsq ≤ rkVal T s hs1 (by omega) + T.x 8 := by
  have hall : ∀ u ∈ U, weight T.x u ≤ rkVal T s hs1 (by omega) + T.x 8 := by
    intro u hu
    obtain ⟨m, hm, hum⟩ := hU u hu
    have hmrk : rk T m ≤ s := (mem_filter.mp hm).2
    have hmw : weight T.x m ≤ rkVal T s hs1 (by omega) := by
      unfold rkVal
      rw [← rk_le_iff, rk_rkInv]
      exact hmrk
    have hun := weight_le_of_mem_nbr9 T hum
    linarith
  have hex : ∃ u ∈ U, s + q ≤ rk T u := by
    by_contra hno
    push_neg at hno
    have hsub : U ⊆ prefixSet T (s + q - 1) := by
      intro u hu
      simp only [prefixSet, mem_filter, mem_univ, true_and]
      have := hno u hu; omega
    have hle := card_le_card hsub
    rw [card_prefixSet T (s + q - 1) (by omega)] at hle
    omega
  obtain ⟨u, huU, hurk⟩ := hex
  have hle1 : rkVal T (s + q) (by omega) hsq ≤ weight T.x u := by
    unfold rkVal
    rw [← rk_le_iff, rk_rkInv]
    exact hurk
  linarith [hall u huU]

/-- Reflected span bound: `rkVal (s + q) ≤ rkVal s + M` implies the same for `s' = 513 - s - q`. -/
lemma rkVal_span_refl (T : SepTuple) {s q : Nat} (hs1 : 1 ≤ s) (hsq : s + q ≤ 512)
    (h : rkVal T (s + q) (by omega) hsq ≤ rkVal T s hs1 (by omega) + T.x 8) :
    rkVal T (513 - s) (by omega) (by omega) ≤
      rkVal T (513 - s - q) (by omega) (by omega) + T.x 8 := by
  have h1 := rkVal_compl T s hs1 (by omega)
  have h2 := rkVal_compl T (s + q) (by omega) hsq
  have h2' : rkVal T (513 - s - q) (by omega) (by omega) =
      weight T.x ⟨511, by omega⟩ - rkVal T (s + q) (by omega) hsq := by
    have hsub : 513 - (s + q) = 513 - s - q := by omega
    rw [← h2]
    exact congrArg (weight T.x) (rk_injective T (by rw [rk_rkInv, rk_rkInv, hsub]))
  linarith

/-- Upper inequality from any span bound `rkVal (s + q) ≤ rkVal s + T.x 8`:
    for any `E, B` with `rk T B ≥ s` and `rk T E ≤ s + q`,
    `w(B) - w(E) + M ≥ q + rk(B) - rk(E)`. -/
lemma upper_row_of_span (T : SepTuple) {s q : Nat} (hs1 : 1 ≤ s) (hsq : s + q ≤ 512)
    (hspan : rkVal T (s + q) (by omega) hsq ≤ rkVal T s hs1 (by omega) + T.x 8)
    (E B : Fin 512) (hB : s ≤ rk T B) (hE : rk T E ≤ s + q) :
    ((q : Int) + (rk T B : Int) - (rk T E : Int) : ℝ) ≤
      weight T.x B - weight T.x E + T.x 8 := by
  have h1 := weight_diff_ge_rk_diff T (rkInv T s hs1 (by omega)) B (by rw [rk_rkInv]; exact hB)
  have h2 := weight_diff_ge_rk_diff T E (rkInv T (s + q) (by omega) hsq) (by rw [rk_rkInv]; exact hE)
  rw [rk_rkInv] at h1 h2
  have h1' : ((rk T B : ℝ) - (s : ℝ)) ≤ weight T.x B - rkVal T s hs1 (by omega) := by
    have : ((rk T B - s : Nat) : ℝ) = (rk T B : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub hB]
    rw [← this]; exact h1
  have h2' : ((s + q : ℝ) - (rk T E : ℝ)) ≤ rkVal T (s + q) (by omega) hsq - weight T.x E := by
    have : ((s + q - rk T E : Nat) : ℝ) = (s + q : ℝ) - (rk T E : ℝ) := by
      rw [Nat.cast_sub hE]; push_cast; ring
    rw [← this]; exact h2
  push_cast
  linarith

/-! ### Base slab connectivity and Extended Cutoff Lemma -/

/-- Weight of a base subset `A : Finset (Fin 8)` using `x 0 .. x 7`. -/
def baseWeight (x : Fin 9 → ℝ) (A : Finset (Fin 8)) : ℝ :=
  A.sum (fun i => x i.castSucc)

/-- Lift a base subset `A : Finset (Fin 8)` to `Finset (Fin 9)` without bit 8. -/
def liftBase0 (A : Finset (Fin 8)) : Finset (Fin 9) :=
  A.image Fin.castSucc

/-- Lift a base subset `A : Finset (Fin 8)` to `Finset (Fin 9)` with bit 8. -/
def liftBase1 (A : Finset (Fin 8)) : Finset (Fin 9) :=
  insert 8 (A.image Fin.castSucc)

lemma sum_liftBase0 (x : Fin 9 → ℝ) (A : Finset (Fin 8)) :
    (liftBase0 A).sum x = baseWeight x A := by
  unfold liftBase0 baseWeight
  rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective 8 h)]

lemma sum_liftBase1 (x : Fin 9 → ℝ) (A : Finset (Fin 8)) :
    (liftBase1 A).sum x = baseWeight x A + x 8 := by
  unfold liftBase1 baseWeight
  rw [sum_insert, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective 8 h), add_comm]
  simp only [mem_image, not_exists, not_and]
  intro i _ h
  have : i.val = 8 := congrArg Fin.val h
  omega

/-- Any two base subsets in the slab `(y - M, y + M]` are connected by single-bit flips inside the slab. -/
lemma slab_connected (T : SepTuple) (y : ℝ)
    (P : Finset (Fin 8) → Prop)
    (hstep : ∀ A : Finset (Fin 8), ∀ i : Fin 8, i ∉ A →
      y - T.x 8 < baseWeight T.x A → baseWeight T.x A ≤ y + T.x 8 →
      y - T.x 8 < baseWeight T.x (insert i A) → baseWeight T.x (insert i A) ≤ y + T.x 8 →
      (P A ↔ P (insert i A)))
    (A B : Finset (Fin 8))
    (hAlo : y - T.x 8 < baseWeight T.x A) (hAhi : baseWeight T.x A ≤ y + T.x 8)
    (hBlo : y - T.x 8 < baseWeight T.x B) (hBhi : baseWeight T.x B ≤ y + T.x 8) :
    P A ↔ P B := by
  induction d : (symmDiff A B).card generalizing A with
  | zero =>
    have heq : A = B := symmDiff_eq_bot.mp (card_eq_zero.mp d)
    subst heq; rfl
  | succ d' ih =>
    have hxi_pos : ∀ i : Fin 8, 0 < T.x i.castSucc := fun i => T.hpos i.castSucc
    have hxi_lt : ∀ i : Fin 8, T.x i.castSucc < T.x 8 := fun i =>
      T.hinc (by simp [Fin.lt_def]; exact i.isLt)
    by_cases hAy : y < baseWeight T.x A
    · by_cases hex : ∃ i ∈ A, i ∉ B
      · obtain ⟨i, hiA, hiB⟩ := hex
        let A' := A.erase i
        have hiA' : i ∉ A' := not_mem_erase i A
        have hins : insert i A' = A := insert_erase hiA
        have hw' : baseWeight T.x A' = baseWeight T.x A - T.x i.castSucc := by
          unfold baseWeight
          have := Finset.add_sum_erase A (fun j : Fin 8 => T.x j.castSucc) hiA
          linarith
        have hA'lo : y - T.x 8 < baseWeight T.x A' := by linarith [hxi_lt i]
        have hA'hi : baseWeight T.x A' ≤ y + T.x 8 := by linarith [hxi_pos i]
        have hsd : symmDiff A' B = (symmDiff A B).erase i := by
          ext j
          simp only [A', mem_symmDiff, mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hiB]
          · simp [hji]
        have himem_sd : i ∈ symmDiff A B := mem_symmDiff.mpr (Or.inl ⟨hiA, hiB⟩)
        have hd' : (symmDiff A' B).card = d' := by
          rw [hsd, card_erase_of_mem himem_sd, d]; omega
        have h1 : P A' ↔ P A := hins ▸ hstep A' i hiA' hA'lo hA'hi (hins ▸ hAlo) (hins ▸ hAhi)
        exact h1.symm.trans (ih A' hA'lo hA'hi hd')
      · push_neg at hex
        -- A ⊆ B, and symmDiff A B is nonempty, so ∃ j ∈ B \ A
        have hne : (symmDiff A B).Nonempty := card_pos.mp (by omega)
        obtain ⟨j, hj⟩ := hne
        rw [mem_symmDiff] at hj
        have hjB : j ∈ B := by rcases hj with ⟨h1, h2⟩ | ⟨h1, _⟩; exact (h2 (hex j h1)).elim; exact h1
        have hjA : j ∉ A := by rcases hj with ⟨h1, h2⟩ | ⟨_, h2⟩; exact (h2 (hex j h1)).elim; exact h2
        let A' := insert j A
        have hsub : A' ⊆ B := insert_subset hjB hex
        have hw_le : baseWeight T.x A' ≤ baseWeight T.x B := by
          unfold baseWeight
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (hxi_pos k))
        have hw' : baseWeight T.x A' = baseWeight T.x A + T.x j.castSucc := by
          unfold baseWeight; rw [sum_insert hjA, add_comm]
        have hA'lo : y - T.x 8 < baseWeight T.x A' := by linarith [hxi_pos j]
        have hA'hi : baseWeight T.x A' ≤ y + T.x 8 := by linarith
        have hsd : symmDiff A' B = (symmDiff A B).erase j := by
          ext k
          simp only [A', mem_symmDiff, mem_insert, mem_erase]
          by_cases hkj : k = j
          · subst hkj; simp [hjB]
          · simp [hkj]
        have hjmem_sd : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inr ⟨hjB, hjA⟩)
        have hd' : (symmDiff A' B).card = d' := by
          rw [hsd, card_erase_of_mem hjmem_sd, d]; omega
        have h1 : P A ↔ P A' := hstep A j hjA hAlo hAhi hA'lo hA'hi
        exact h1.trans (ih A' hA'lo hA'hi hd')
    · push_neg at hAy
      by_cases hex : ∃ j ∈ B, j ∉ A
      · obtain ⟨j, hjB, hjA⟩ := hex
        let A' := insert j A
        have hw' : baseWeight T.x A' = baseWeight T.x A + T.x j.castSucc := by
          unfold baseWeight; rw [sum_insert hjA, add_comm]
        have hA'lo : y - T.x 8 < baseWeight T.x A' := by linarith [hxi_pos j]
        have hA'hi : baseWeight T.x A' ≤ y + T.x 8 := by linarith [hxi_lt j]
        have hsd : symmDiff A' B = (symmDiff A B).erase j := by
          ext k
          simp only [A', mem_symmDiff, mem_insert, mem_erase]
          by_cases hkj : k = j
          · subst hkj; simp [hjB]
          · simp [hkj]
        have hjmem_sd : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inr ⟨hjB, hjA⟩)
        have hd' : (symmDiff A' B).card = d' := by
          rw [hsd, card_erase_of_mem hjmem_sd, d]; omega
        have h1 : P A ↔ P A' := hstep A j hjA hAlo hAhi hA'lo hA'hi
        exact h1.trans (ih A' hA'lo hA'hi hd')
      · push_neg at hex
        -- B ⊆ A, so ∃ i ∈ A \ B
        have hne : (symmDiff A B).Nonempty := card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        rw [mem_symmDiff] at hi
        have hiA : i ∈ A := by rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩; exact h1; exact (h2 (hex i h1)).elim
        have hiB : i ∉ B := by rcases hi with ⟨_, h2⟩ | ⟨h1, h2⟩; exact h2; exact (h2 (hex i h1)).elim
        let A' := A.erase i
        have hsub : B ⊆ A' := fun k hk => mem_erase.mpr ⟨fun h => hiB (h ▸ hk), hex k hk⟩
        have hw_le : baseWeight T.x B ≤ baseWeight T.x A' := by
          unfold baseWeight
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (hxi_pos k))
        have hw' : baseWeight T.x A' = baseWeight T.x A - T.x i.castSucc := by
          unfold baseWeight
          have := Finset.add_sum_erase A (fun j : Fin 8 => T.x j.castSucc) hiA
          linarith
        have hA'lo : y - T.x 8 < baseWeight T.x A' := by linarith
        have hA'hi : baseWeight T.x A' ≤ y + T.x 8 := by linarith [hxi_pos i]
        have hsd : symmDiff A' B = (symmDiff A B).erase i := by
          ext j
          simp only [A', mem_symmDiff, mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hiB]
          · simp [hji]
        have himem_sd : i ∈ symmDiff A B := mem_symmDiff.mpr (Or.inl ⟨hiA, hiB⟩)
        have hd' : (symmDiff A' B).card = d' := by
          rw [hsd, card_erase_of_mem himem_sd, d]; omega
        have hiA' : i ∉ A' := not_mem_erase i A
        have hins : insert i A' = A := insert_erase hiA
        have h1 : P A' ↔ P A := hins ▸ hstep A' i hiA' hA'lo hA'hi (hins ▸ hAlo) (hins ▸ hAhi)
        exact h1.symm.trans (ih A' hA'lo hA'hi hd')

/-- Helper: picking a subset `W ⊆ I` whose weight brings `u` within `M / 2` of `target`. -/
lemma exists_subset_close (T : SepTuple) (I : Finset (Fin 8)) (u target : ℝ)
    (hlo : u ≤ target) (hhi : target ≤ u + baseWeight T.x I) :
    ∃ W : Finset (Fin 8), W ⊆ I ∧ |u + baseWeight T.x W - target| ≤ T.x 8 / 2 := by
  induction I using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨∅, Subset.refl _, ?_⟩
    simp only [baseWeight, sum_empty, add_zero] at hhi ⊢
    have heq : u = target := le_antisymm hlo hhi
    rw [heq, sub_self, abs_zero]
    linarith [T.hpos 8]
  | @insert a s ha ih =>
    have hwa : baseWeight T.x (insert a s) = T.x a.castSucc + baseWeight T.x s := by
      unfold baseWeight; rw [sum_insert ha]
    rw [hwa] at hhi
    by_cases h1 : target ≤ u + baseWeight T.x s
    · obtain ⟨W, hWsub, hWclose⟩ := ih u hlo h1
      exact ⟨W, hWsub.trans (subset_insert a s), hWclose⟩
    · push_neg at h1
      -- u + baseWeight s < target ≤ u + x a + baseWeight s!
      -- Either |u + baseWeight s - target| ≤ M/2, or |u + x a + baseWeight s - target| ≤ M/2!
      have hxa : T.x a.castSucc < T.x 8 := T.hinc (by simp [Fin.lt_def]; exact a.isLt)
      by_cases hmid : target - (u + baseWeight T.x s) ≤ T.x 8 / 2
      · refine ⟨s, subset_insert a s, ?_⟩
        rw [abs_le]; constructor <;> linarith
      · refine ⟨insert a s, Subset.refl _, ?_⟩
        rw [hwa, abs_le]; constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- Extended Cutoff Lemma: for every critical cut `k` with `17 ≤ |2k - 361| ≤ 53` and `k + 152 ≤ 512`,
    every neighbor of a mask in `P_k` has rank `≤ k + 151`. -/
theorem extended_cutoff
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (T : SepTuple) (k : Nat) (hk_lo : 1 ≤ k) (hk_hi : k + 152 ≤ 512)
    (hB_lo : 17 ≤ Int.natAbs ((2 * k : Int) - 361))
    (hB_hi : Int.natAbs ((2 * k : Int) - 361) ≤ 53) :
    ∀ m ∈ prefixSet T k, ∀ u ∈ nbr9 m, rk T u ≤ k + 151 := by
  intro m hm u hu
  by_contra hgt
  push_neg at hgt
  -- Then rk T u ≥ k + 152, so rkVal (k + 152) ≤ weight u ≤ weight m + M ≤ rkVal k + M!
  set M := T.x 8
  set y := rkVal T k hk_lo (by omega)
  have hyL : rkVal T (k + 152) (by omega) hk_hi ≤ y + M := by
    have h1 : rkVal T (k + 152) (by omega) hk_hi ≤ weight T.x u := by
      unfold rkVal; rw [← rk_le_iff, rk_rkInv]; omega
    have h2 : weight T.x u ≤ weight T.x m + M := weight_le_of_mem_nbr9 T hu
    have h3 : weight T.x m ≤ y := by
      unfold y rkVal; rw [← rk_le_iff, rk_rkInv]
      exact (mem_filter.mp hm).2
    linarith
  -- Every mask in the half-open interval (y, y + M] has rank in {k + 1, ..., k + 152}!
  have hslab_rk : ∀ w : Fin 512, y < weight T.x w → weight T.x w ≤ y + M →
      k + 1 ≤ rk T w ∧ rk T w ≤ k + 152 := by
    intro w hlo hhi
    constructor
    · have hlt : rk T (rkInv T k hk_lo (by omega)) < rk T w :=
        (rk_lt_iff T _ w).mpr hlo
      rw [rk_rkInv] at hlt; omega
    · by_contra hgt152
      push_neg at hgt152
      have hdiff := weight_diff_ge_rk_diff T (rkInv T k hk_lo (by omega)) w
        (by rw [rk_rkInv]; omega)
      rw [rk_rkInv] at hdiff
      change ((rk T w - k : Nat) : ℝ) ≤ weight T.x w - y at hdiff
      have hge153 : (153 : ℝ) ≤ ((rk T w - k : Nat) : ℝ) := by
        have : 153 ≤ rk T w - k := by omega
        exact_mod_cast this
      have hM := T.hhi
      linarith
  -- Circular index of any mask in (y, y + M]: φ(w) = (rk T w - (k + 1)) : ZMod 152, or simply Nat mod 152!
  -- Actually, even simpler: define `cidx : Finset (Fin 8) → Nat` directly via `maskSet` bijection!
  have hmask_surj : ∀ S : Finset (Fin 9), ∃ w : Fin 512, maskSet w = S := by
    intro S
    refine ⟨⟨∑ i ∈ S, 2 ^ i.val, ?_⟩, ?_⟩
    · calc ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin 9, 2 ^ i.val :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
        _ < 512 := by decide
    · ext j
      simp only [maskSet, mem_filter, mem_univ, true_and]
      have htb : ∀ (U : Finset (Fin 9)) (j : Fin 9),
          Nat.testBit (∑ i ∈ U, 2 ^ i.val) j.val = decide (j ∈ U) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro j; simp
        | @insert a s ha ih =>
          intro j
          rw [sum_insert ha, add_comm]
          have hfalse : Nat.testBit (∑ i ∈ s, 2 ^ i.val) a.val = false := by
            rw [ih a]; simp [ha]
          rw [testBit_add_two_pow_of_false _ a.val j.val hfalse, ih j]
          by_cases hja : j = a
          · subst hja; simp
          · have hne : j.val ≠ a.val := fun h => hja (Fin.ext h)
            simp [hja, hne]
      rw [htb S j]
      simp
  let toMask (S : Finset (Fin 9)) : Fin 512 := (hmask_surj S).choose
  have htoMask (S : Finset (Fin 9)) : maskSet (toMask S) = S := (hmask_surj S).choose_spec
  have hweight_toMask (S : Finset (Fin 9)) : weight T.x (toMask S) = S.sum T.x := by
    unfold weight; rw [htoMask]
  -- Map any base subset `A` in `(y - M, y + M]` to its unique mask in `(y, y + M]`:
  let slabMask (A : Finset (Fin 8)) : Fin 512 :=
    if y < baseWeight T.x A then toMask (liftBase0 A) else toMask (liftBase1 A)
  have hslabMask_bounds : ∀ A : Finset (Fin 8),
      y - M < baseWeight T.x A → baseWeight T.x A ≤ y + M →
      y < weight T.x (slabMask A) ∧ weight T.x (slabMask A) ≤ y + M := by
    intro A hlo hhi
    unfold slabMask
    split_ifs with h
    · rw [hweight_toMask, sum_liftBase0]; exact ⟨h, hhi⟩
    · push_neg at h
      rw [hweight_toMask, sum_liftBase1]; exact ⟨by linarith, by linarith⟩
  have hslabMask_inj : ∀ A B : Finset (Fin 8),
      y - M < baseWeight T.x A → baseWeight T.x A ≤ y + M →
      y - M < baseWeight T.x B → baseWeight T.x B ≤ y + M →
      slabMask A = slabMask B → A = B := by
    intro A B hAlo hAhi hBlo hBhi heq
    have hset := congrArg maskSet heq
    unfold slabMask at hset
    have hrec : ∀ X : Finset (Fin 8),
        Finset.univ.filter (fun i : Fin 8 => i.castSucc ∈ liftBase0 X) = X := by
      intro X; ext i; simp [liftBase0, (Fin.castSucc_injective 8).eq_iff]
    have hrec1 : ∀ X : Finset (Fin 8),
        Finset.univ.filter (fun i : Fin 8 => i.castSucc ∈ liftBase1 X) = X := by
      intro X; ext i
      have hne : i.castSucc ≠ (8 : Fin 9) := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [liftBase1, hne, (Fin.castSucc_injective 8).eq_iff]
    split_ifs at hset with hA hB hB
    · rw [htoMask, htoMask] at hset
      rw [← hrec A, ← hrec B, hset]
    · rw [htoMask, htoMask] at hset
      rw [← hrec A, ← hrec1 B, hset]
    · rw [htoMask, htoMask] at hset
      rw [← hrec1 A, ← hrec B, hset]
    · rw [htoMask, htoMask] at hset
      rw [← hrec1 A, ← hrec1 B, hset]
  -- Define integer floors `a_i = realFloor (x_i)` for i < 8, and `a_8 = 152`!
  let a : Fin 9 → Nat := fun i => if i.val < 8 then realFloor (T.x i) else 152
  have hx_lt_153 : ∀ i : Fin 9, T.x i < 153 := by
    intro i
    rcases eq_or_lt_of_le (Fin.le_last i) with h | h
    · rw [h]; exact T.hhi
    · have h8 : T.x (Fin.last 8) = T.x 8 := rfl
      linarith [T.hinc h, T.hhi, h8]
  have ha_pos : ∀ i : Fin 9, 0 < a i := by
    intro i
    dsimp only [a]
    split_ifs with h
    · have h1 : (1 : ℝ) ≤ T.x i := by
        have h0 := T.x0_ge_one
        rcases eq_or_lt_of_le (Fin.zero_le i) with h0i | h0i
        · rw [← h0i]; exact h0
        · linarith [T.hinc h0i]
      have hlt := lt_realFloor_add_one (le_of_lt (T.hpos i)) (hx_lt_153 i)
      have : (0 : ℝ) < (realFloor (T.x i) : ℝ) := by linarith
      exact_mod_cast this
    · omega
  have ha_le : ∀ i : Fin 9, a i ≤ 152 := by
    intro i
    dsimp only [a]
    split_ifs with h
    · have hle := realFloor_le (le_of_lt (T.hpos i)) (hx_lt_153 i)
      have hlt : (realFloor (T.x i) : ℝ) < 153 := by linarith [hx_lt_153 i]
      have : realFloor (T.x i) < 153 := by exact_mod_cast hlt
      omega
    · omega
  -- Key circular arc lemma: for any two points `w1, w2` in `(y, y + M]`,
  -- if `weight w2 - weight w1 = D` (with `0 < D < M`), then `rk w2 - rk w1 = ⌊D⌋₊`;
  -- if `weight w2 - weight w1 = D - M` (wrap-around, `0 < D < M`), then `(rk w2 + 152) - rk w1 = ⌊D⌋₊`!
  have hstep_mod : ∀ A : Finset (Fin 8), ∀ i : Fin 8, i ∉ A →
      y - M < baseWeight T.x A → baseWeight T.x A ≤ y + M →
      y - M < baseWeight T.x (insert i A) → baseWeight T.x (insert i A) ≤ y + M →
      (rk T (slabMask (insert i A)) + 152 * (1 + a i.castSucc)) % 152 =
      (rk T (slabMask A) + a i.castSucc) % 152 := by
    intro A i hiA hAlo hAhi hIlo hIhi
    set w1 := slabMask A
    set w2 := slabMask (insert i A)
    have hb1 := hslabMask_bounds A hAlo hAhi
    have hb2 := hslabMask_bounds (insert i A) hIlo hIhi
    have hr1 := hslab_rk w1 hb1.1 hb1.2
    have hr2 := hslab_rk w2 hb2.1 hb2.2
    have hxi_pos : 0 < T.x i.castSucc := T.hpos i.castSucc
    have hxi_lt : T.x i.castSucc < M := T.hinc (by simp [Fin.lt_def]; exact i.isLt)
    have hai : a i.castSucc = realFloor (T.x i.castSucc) := by
      dsimp only [a]; simp [i.isLt]
    have hwi : baseWeight T.x (insert i A) = baseWeight T.x A + T.x i.castSucc := by
      unfold baseWeight; rw [sum_insert hiA, add_comm]
    have hdiff_cases : weight T.x w2 - weight T.x w1 = T.x i.castSucc ∨
                       weight T.x w2 - weight T.x w1 = T.x i.castSucc - M := by
      dsimp only [w1, w2, slabMask]
      split_ifs with h1 h2 h2
      · rw [hweight_toMask, hweight_toMask, sum_liftBase0, sum_liftBase0, hwi]; left; ring
      · rw [hweight_toMask, hweight_toMask, sum_liftBase0, sum_liftBase1, hwi]; right; ring
      · exfalso; linarith
      · rw [hweight_toMask, hweight_toMask, sum_liftBase1, sum_liftBase1, hwi]; left; ring
    have hspan_top : rkVal T (k + 152) (by omega) hk_hi - rkVal T (k + 1) (by omega) (by omega) ≤ M - 1 := by
      have h1 := rkVal_diff_ge T hk_lo (by omega) (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ 512) (by omega)
      simp only [Nat.add_sub_cancel_left, Nat.cast_one] at h1
      linarith
    rcases hdiff_cases with hpos_d | hwrap_d
    · have hlt_rk : rk T w1 < rk T w2 := (rk_lt_iff T w1 w2).mpr (by linarith)
      have hr_le : ((rk T w2 - rk T w1 : Nat) : ℝ) ≤ T.x i.castSucc := by
        have := weight_diff_ge_rk_diff T w1 w2 (le_of_lt hlt_rk)
        linarith
      have hd_top := weight_diff_ge_rk_diff T w2 (rkInv T (k + 152) (by omega) hk_hi) (by rw [rk_rkInv]; exact hr2.2)
      have hd_bot := weight_diff_ge_rk_diff T (rkInv T (k + 1) (by omega) (by omega)) w1 (by rw [rk_rkInv]; exact hr1.1)
      rw [rk_rkInv] at hd_top hd_bot
      change ((k + 152 - rk T w2 : Nat) : ℝ) ≤ rkVal T (k + 152) (by omega) hk_hi - weight T.x w2 at hd_top
      change ((rk T w1 - (k + 1) : Nat) : ℝ) ≤ weight T.x w1 - rkVal T (k + 1) (by omega) (by omega) at hd_bot
      have hsum_nat : (k + 152 - rk T w2) + (rk T w1 - (k + 1)) + (rk T w2 - rk T w1) = 151 := by omega
      have hxi_lt_r1 : T.x i.castSucc < ((rk T w2 - rk T w1 : Nat) : ℝ) + 1 := by
        have hM : M < 153 := T.hhi
        have hc : ((k + 152 - rk T w2 : Nat) : ℝ) + ((rk T w1 - (k + 1) : Nat) : ℝ) +
                  ((rk T w2 - rk T w1 : Nat) : ℝ) = 151 := by exact_mod_cast hsum_nat
        linarith
      have hfl : realFloor (T.x i.castSucc) = rk T w2 - rk T w1 := by
        rw [realFloor_eq_iff (le_of_lt hxi_pos) (hx_lt_153 i.castSucc)]
        exact ⟨hr_le, hxi_lt_r1⟩
      rw [hai, hfl]
      omega
    · have hlt_rk : rk T w2 < rk T w1 := (rk_lt_iff T w2 w1).mpr (by linarith)
      have hdiff12 := weight_diff_ge_rk_diff T w2 w1 (le_of_lt hlt_rk)
      have hM_hi : M < 153 := T.hhi
      have hxi_lt_r1 : T.x i.castSucc < ((rk T w2 + 152 - rk T w1 : Nat) : ℝ) + 1 := by
        have hnat : (rk T w2 + 152 - rk T w1) + (rk T w1 - rk T w2) = 152 := by omega
        have hc : ((rk T w2 + 152 - rk T w1 : Nat) : ℝ) + ((rk T w1 - rk T w2 : Nat) : ℝ) = 152 := by
          exact_mod_cast hnat
        linarith
      have hd_top := weight_diff_ge_rk_diff T w1 (rkInv T (k + 152) (by omega) hk_hi) (by rw [rk_rkInv]; exact hr1.2)
      have hd_bot := weight_diff_ge_rk_diff T (rkInv T (k + 1) (by omega) (by omega)) w2 (by rw [rk_rkInv]; exact hr2.1)
      rw [rk_rkInv] at hd_top hd_bot
      change ((k + 152 - rk T w1 : Nat) : ℝ) ≤ rkVal T (k + 152) (by omega) hk_hi - weight T.x w1 at hd_top
      change ((rk T w2 - (k + 1) : Nat) : ℝ) ≤ weight T.x w2 - rkVal T (k + 1) (by omega) (by omega) at hd_bot
      have hnat2 : (k + 152 - rk T w1) + (rk T w2 - (k + 1)) + 1 = rk T w2 + 152 - rk T w1 := by omega
      have hr_le : ((rk T w2 + 152 - rk T w1 : Nat) : ℝ) ≤ T.x i.castSucc := by
        have hc : ((k + 152 - rk T w1 : Nat) : ℝ) + ((rk T w2 - (k + 1) : Nat) : ℝ) + 1 =
                  ((rk T w2 + 152 - rk T w1 : Nat) : ℝ) := by exact_mod_cast hnat2
        linarith
      have hfl : realFloor (T.x i.castSucc) = rk T w2 + 152 - rk T w1 := by
        rw [realFloor_eq_iff (le_of_lt hxi_pos) (hx_lt_153 i.castSucc)]
        exact ⟨hr_le, hxi_lt_r1⟩
      rw [hai, hfl]
      omega
  -- Hence on the base slab `(y - M, y + M]`, `(rk (slabMask A) - ∑_{i ∈ A} a i) mod 152` is CONSTANT!
  -- Therefore `A ↦ (∑_{i ∈ A} a i) % 152` is INJECTIVE on the base slab `(y - M, y + M]`!
  have hslab_label_inj : ∀ A B : Finset (Fin 8),
      y - M < baseWeight T.x A → baseWeight T.x A ≤ y + M →
      y - M < baseWeight T.x B → baseWeight T.x B ≤ y + M →
      (A.sum (fun i => a i.castSucc)) % 152 = (B.sum (fun i => a i.castSucc)) % 152 →
      A = B := by
    intro A B hAlo hAhi hBlo hBhi hmod_eq
    let c0 := (rk T (slabMask A) + 152 * (1 + A.sum (fun i => a i.castSucc)) -
               A.sum (fun i => a i.castSucc)) % 152
    have hconst : (rk T (slabMask A) + 152 * (1 + A.sum (fun i => a i.castSucc)) -
                   A.sum (fun i => a i.castSucc)) % 152 =
                  (rk T (slabMask B) + 152 * (1 + B.sum (fun i => a i.castSucc)) -
                   B.sum (fun i => a i.castSucc)) % 152 := by
      have hconn := slab_connected T y
        (fun X => (rk T (slabMask X) + 152 * (1 + X.sum (fun i => a i.castSucc)) -
                   X.sum (fun i => a i.castSucc)) % 152 = c0)
        (fun X i hiX hXlo hXhi hIlo hIhi => by
          have hs := hstep_mod X i hiX hXlo hXhi hIlo hIhi
          have hsum : (insert i X).sum (fun j => a j.castSucc) = a i.castSucc + X.sum (fun j => a j.castSucc) :=
            sum_insert hiX
          have heq_mod : (rk T (slabMask (insert i X)) + 152 * (1 + (insert i X).sum (fun j => a j.castSucc)) -
                          (insert i X).sum (fun j => a j.castSucc)) % 152 =
                         (rk T (slabMask X) + 152 * (1 + X.sum (fun j => a j.castSucc)) -
                          X.sum (fun j => a j.castSucc)) % 152 := by
            rw [hsum]; omega
          simp only [heq_mod])
        A B hAlo hAhi hBlo hBhi
      exact (hconn.mp rfl).symm
    have hrk_mod : rk T (slabMask A) % 152 = rk T (slabMask B) % 152 := by omega
    have hrA := hslab_rk (slabMask A) (hslabMask_bounds A hAlo hAhi).1 (hslabMask_bounds A hAlo hAhi).2
    have hrB := hslab_rk (slabMask B) (hslabMask_bounds B hBlo hBhi).1 (hslabMask_bounds B hBlo hBhi).2
    have hrk_eq : rk T (slabMask A) = rk T (slabMask B) := by omega
    exact hslabMask_inj A B hAlo hAhi hBlo hBhi (rk_injective T hrk_eq)
  set S8 := baseWeight T.x Finset.univ
  set y' := S8 - y
  have hy'_def : y' = S8 - y := rfl
  have hrefl_label_inj : ∀ A B : Finset (Fin 8),
      y' - M ≤ baseWeight T.x A → baseWeight T.x A < y' + M →
      y' - M ≤ baseWeight T.x B → baseWeight T.x B < y' + M →
      (A.sum (fun i => a i.castSucc)) % 152 = (B.sum (fun i => a i.castSucc)) % 152 →
      A = B := by
    intro A B hAlo hAhi hBlo hBhi hmod_eq
    have hwc : ∀ X : Finset (Fin 8), baseWeight T.x Xᶜ = S8 - baseWeight T.x X := by
      intro X; unfold S8 baseWeight
      have := Finset.sum_add_sum_compl X (fun i : Fin 8 => T.x i.castSucc)
      linarith
    have hac : ∀ X : Finset (Fin 8), X.sum (fun i => a i.castSucc) + Xᶜ.sum (fun i => a i.castSucc) =
        Finset.univ.sum (fun i : Fin 8 => a i.castSucc) :=
      fun X => Finset.sum_add_sum_compl X (fun i : Fin 8 => a i.castSucc)
    have hAc_mod : (Aᶜ.sum (fun i => a i.castSucc)) % 152 = (Bᶜ.sum (fun i => a i.castSucc)) % 152 := by
      have h1 := hac A; have h2 := hac B; omega
    have hAc_eq := hslab_label_inj Aᶜ Bᶜ
      (by rw [hwc]; linarith) (by rw [hwc]; linarith)
      (by rw [hwc]; linarith) (by rw [hwc]; linarith) hAc_mod
    exact compl_inj_iff.mp hAc_eq
  obtain ⟨S, T', hST_ne, hST_sum⟩ := hBM a ha_pos ha_le
  let S1 := S \ T'
  let T1 := T' \ S
  have hST1_disj : Disjoint S1 T1 := disjoint_sdiff_sdiff
  have hST1_ne : S1 ≠ T1 := by
    intro heq
    have h1 : S1 = ∅ := disjoint_self.mp (by simpa [heq] using hST1_disj)
    have h2 : T1 = ∅ := heq ▸ h1
    exact hST_ne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h1) (sdiff_eq_empty_iff_subset.mp h2))
  have hST1_sum : S1.sum a = T1.sum a := by
    have h1 : S.sum a = S1.sum a + (S ∩ T').sum a := by
      rw [← Finset.sum_union (disjoint_sdiff_inter S T'), sdiff_union_inter]
    have h2 : T'.sum a = T1.sum a + (T' ∩ S).sum a := by
      rw [← Finset.sum_union (disjoint_sdiff_inter T' S), sdiff_union_inter]
    rw [inter_comm] at h2
    omega
  let U : Finset (Fin 8) := Finset.univ.filter (fun i => i.castSucc ∈ S1)
  let V : Finset (Fin 8) := Finset.univ.filter (fun i => i.castSucc ∈ T1)
  have hUV_disj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro i hiU hiV
    exact Finset.disjoint_left.mp hST1_disj (mem_filter.mp hiU).2 (mem_filter.mp hiV).2
  have hproj_sum : ∀ (Z : Finset (Fin 9)),
      Z.sum a = (Finset.univ.filter (fun i : Fin 8 => i.castSucc ∈ Z)).sum (fun i => a i.castSucc) +
                (if (8 : Fin 9) ∈ Z then 152 else 0) := by
    intro Z
    have hsplit := (Finset.sum_filter_add_sum_filter_not Z (fun j : Fin 9 => j ≠ 8) a).symm
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun j hj => ⟨j.val, by
        have := j.isLt
        have hne : j ≠ 8 := (mem_filter.mp hj).2
        have : j.val ≠ 8 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact hj.1
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        refine ⟨i.castSucc, mem_filter.mpr ⟨hi, ?_⟩, by ext; simp⟩
        intro h; have := congrArg Fin.val h; simp at this; omega
      · intro j hj
        exact congrArg a (Fin.ext rfl)
    · by_cases h8 : (8 : Fin 9) ∈ Z
      · have hf : Z.filter (fun j : Fin 9 => ¬ j ≠ 8) = {8} := by
          ext j; simp only [mem_filter, not_not, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ h8, h⟩⟩
        rw [hf, sum_singleton, if_pos h8]; rfl
      · have hf : Z.filter (fun j : Fin 9 => ¬ j ≠ 8) = ∅ := by
          ext j; simp only [mem_filter, not_not, not_mem_empty, iff_false]
          rintro ⟨hj, rfl⟩; exact h8 hj
        rw [hf, sum_empty, if_neg h8]
  have hS1_sum : S1.sum a = U.sum (fun i => a i.castSucc) + (if (8 : Fin 9) ∈ S1 then 152 else 0) :=
    hproj_sum S1
  have hT1_sum : T1.sum a = V.sum (fun i => a i.castSucc) + (if (8 : Fin 9) ∈ T1 then 152 else 0) :=
    hproj_sum T1
  have h8_not_both : ¬ ((8 : Fin 9) ∈ S1 ∧ (8 : Fin 9) ∈ T1) := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.mp hST1_disj h1 h2
  have hUV_ne : U ≠ V := by
    intro heq
    have hU0 : U = ∅ := disjoint_self.mp (by simpa [heq] using hUV_disj)
    have hV0 : V = ∅ := heq ▸ hU0
    have hS1_0 : S1.sum a = if (8 : Fin 9) ∈ S1 then 152 else 0 := by
      rw [hS1_sum, hU0, sum_empty, zero_add]
    have hT1_0 : T1.sum a = if (8 : Fin 9) ∈ T1 then 152 else 0 := by
      rw [hT1_sum, hV0, sum_empty, zero_add]
    by_cases h8S : (8 : Fin 9) ∈ S1
    · by_cases h8T : (8 : Fin 9) ∈ T1
      · exact h8_not_both ⟨h8S, h8T⟩
      · simp only [h8S, h8T, ↓reduceIte] at hS1_0 hT1_0; omega
    · by_cases h8T : (8 : Fin 9) ∈ T1
      · simp only [h8S, h8T, ↓reduceIte] at hS1_0 hT1_0; omega
      · apply hST1_ne
        have hS1e : S1 = ∅ := by
          ext j; simp only [not_mem_empty, iff_false]; intro hj
          by_cases hj8 : j = 8
          · exact h8S (hj8 ▸ hj)
          · have hlt8 : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
            have : (⟨j.val, hlt8⟩ : Fin 8) ∈ U := mem_filter.mpr ⟨mem_univ _, hj⟩
            rw [hU0] at this; exact not_mem_empty _ this
        have hT1e : T1 = ∅ := by
          ext j; simp only [not_mem_empty, iff_false]; intro hj
          by_cases hj8 : j = 8
          · exact h8T (hj8 ▸ hj)
          · have hlt8 : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
            have : (⟨j.val, hlt8⟩ : Fin 8) ∈ V := mem_filter.mpr ⟨mem_univ _, hj⟩
            rw [hV0] at this; exact not_mem_empty _ this
        rw [hS1e, hT1e]
  have hUV_mod : (U.sum (fun i => a i.castSucc)) % 152 = (V.sum (fun i => a i.castSucc)) % 152 := by
    split_ifs at hS1_sum hT1_sum <;> omega
  -- Bound `|baseWeight U - baseWeight V| < 160`!
  have hD_bound : |baseWeight T.x U - baseWeight T.x V| < 160 := by
    have hfl_bound : ∀ X : Finset (Fin 8),
        (X.sum (fun i => a i.castSucc) : ℝ) ≤ baseWeight T.x X ∧
        baseWeight T.x X ≤ (X.sum (fun i => a i.castSucc) : ℝ) + (X.card : ℝ) := by
      intro X
      unfold baseWeight
      constructor
      · push_cast
        apply Finset.sum_le_sum
        intro i _
        have : a i.castSucc = realFloor (T.x i.castSucc) := by dsimp only [a]; simp [i.isLt]
        rw [this]
        exact realFloor_le (le_of_lt (T.hpos i.castSucc)) (hx_lt_153 i.castSucc)
      · have hle1 : ∀ i ∈ X, T.x i.castSucc ≤ (a i.castSucc : ℝ) + 1 := by
          intro i _
          have : a i.castSucc = realFloor (T.x i.castSucc) := by dsimp only [a]; simp [i.isLt]
          rw [this]
          exact le_of_lt (lt_realFloor_add_one (le_of_lt (T.hpos i.castSucc)) (hx_lt_153 i.castSucc))
        calc ∑ i ∈ X, T.x i.castSucc ≤ ∑ i ∈ X, ((a i.castSucc : ℝ) + 1) := Finset.sum_le_sum hle1
          _ = (∑ i ∈ X, (a i.castSucc : ℝ)) + ∑ _i ∈ X, (1 : ℝ) := Finset.sum_add_distrib
          _ = (X.sum (fun i => a i.castSucc) : ℝ) + (X.card : ℝ) := by simp
    -- Note: if X is nonempty, the upper bound is strict! Even simpler: |U| ≤ 8 and |V| ≤ 8,
    -- and since U, V are disjoint, |U| + |V| ≤ 8, and `U ≠ V` so at least one is nonempty,
    -- wait: if `|U| ≤ 7` and `|V| ≤ 7` then strictness isn't even needed, or if `|U| = 8` then `V = ∅`,
    -- and each term has `T.x i < a i + 1` STRICTLY so for nonempty X, `baseWeight X < sum a + |X|`!
    have hfl_strict : ∀ X : Finset (Fin 8), X.Nonempty →
        baseWeight T.x X < (X.sum (fun i => a i.castSucc) : ℝ) + (X.card : ℝ) := by
      intro X hXne
      unfold baseWeight
      have hlt1 : ∀ i ∈ X, T.x i.castSucc < (a i.castSucc : ℝ) + 1 := by
        intro i _
        have : a i.castSucc = realFloor (T.x i.castSucc) := by dsimp only [a]; simp [i.isLt]
        rw [this]; exact lt_realFloor_add_one (le_of_lt (T.hpos i.castSucc)) (hx_lt_153 i.castSucc)
      calc ∑ i ∈ X, T.x i.castSucc < ∑ i ∈ X, ((a i.castSucc : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty hXne hlt1
        _ = (∑ i ∈ X, (a i.castSucc : ℝ)) + ∑ _i ∈ X, (1 : ℝ) := Finset.sum_add_distrib
        _ = (X.sum (fun i => a i.castSucc) : ℝ) + (X.card : ℝ) := by simp
    have hU := hfl_bound U
    have hV := hfl_bound V
    have hUle8 : U.card ≤ 8 := by
      calc U.card ≤ (Finset.univ : Finset (Fin 8)).card := card_le_univ U
        _ = 8 := by simp
    have hVle8 : V.card ≤ 8 := by
      calc V.card ≤ (Finset.univ : Finset (Fin 8)).card := card_le_univ V
        _ = 8 := by simp
    have hsum_diff : ((U.sum (fun i => a i.castSucc) : ℝ) - (V.sum (fun i => a i.castSucc) : ℝ)) ≤ 152 ∧
                     ((V.sum (fun i => a i.castSucc) : ℝ) - (U.sum (fun i => a i.castSucc) : ℝ)) ≤ 152 := by
      have hnat : U.sum (fun i => a i.castSucc) ≤ V.sum (fun i => a i.castSucc) + 152 ∧
                  V.sum (fun i => a i.castSucc) ≤ U.sum (fun i => a i.castSucc) + 152 := by
        split_ifs at hS1_sum hT1_sum <;> omega
      have h1 : (U.sum (fun i => a i.castSucc) : ℝ) ≤ (V.sum (fun i => a i.castSucc) : ℝ) + 152 := by
        exact_mod_cast hnat.1
      have h2 : (V.sum (fun i => a i.castSucc) : ℝ) ≤ (U.sum (fun i => a i.castSucc) : ℝ) + 152 := by
        exact_mod_cast hnat.2
      exact ⟨by linarith, by linarith⟩
    rw [abs_lt]
    constructor
    · by_cases hVne : V.Nonempty
      · have hVs := hfl_strict V hVne
        have hVc : (V.card : ℝ) ≤ 8 := by exact_mod_cast hVle8
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hVne
        have hV0 : baseWeight T.x V = 0 := by rw [hVne]; simp [baseWeight]
        have hVs0 : (∑ i ∈ V, (a i.castSucc : ℝ)) = 0 := by rw [hVne]; simp
        linarith [hU.1, hsum_diff.2]
    · by_cases hUne : U.Nonempty
      · have hUs := hfl_strict U hUne
        have hUc : (U.card : ℝ) ≤ 8 := by exact_mod_cast hUle8
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hUne
        have hU0 : baseWeight T.x U = 0 := by rw [hUne]; simp [baseWeight]
        have hUs0 : (∑ i ∈ U, (a i.castSucc : ℝ)) = 0 := by rw [hUne]; simp
        linarith [hV.1, hsum_diff.1]
  -- Bound `|y - y'|`: `16 ≤ |y - y'|` and `|y - y'| < 55`!
  have hy_y'_bounds : 16 ≤ |y - y'| ∧ |y - y'| < 55 := by
    have hM_lo := T.hlo
    have hM_hi := T.hhi
    have hS8_eq : weight T.x ⟨511, by omega⟩ = S8 + M := by
      have h511 : maskSet ⟨511, by omega⟩ = liftBase1 Finset.univ := by
        rw [maskSet_511]
        ext j
        simp only [mem_univ, liftBase1, mem_insert, mem_image, true_and, true_iff]
        by_cases hj8 : j = 8
        · exact Or.inl hj8
        · have hlt8 : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
          exact Or.inr ⟨⟨j.val, hlt8⟩, rfl⟩
      unfold weight; rw [h511, sum_liftBase1]
    set L := k + 152
    set r_refl := 513 - L
    have hr_refl_lo : 1 ≤ r_refl := by omega
    have hr_refl_hi : r_refl ≤ 512 := by omega
    have hv_refl : rkVal T r_refl hr_refl_lo hr_refl_hi = S8 + M - rkVal T L (by omega) hk_hi := by
      rw [← hS8_eq]; exact rkVal_compl T L (by omega) hk_hi
    have hL_ge : y + 152 ≤ rkVal T L (by omega) hk_hi := by
      have := rkVal_diff_ge T hk_lo (by omega) (by omega : 1 ≤ L) hk_hi (by omega)
      have hsub : L - k = 152 := by omega
      rw [hsub] at this; norm_num at this; linarith
    -- Therefore `y' ≤ rkVal r_refl < y' + 1`!
    have hv_lo : y' ≤ rkVal T r_refl hr_refl_lo hr_refl_hi := by linarith
    have hv_hi : rkVal T r_refl hr_refl_lo hr_refl_hi < y' + 1 := by
      have hM_hi' : M < 153 := hM_hi
      linarith
    -- Compare `k` and `r_refl = 513 - k - 152 = 361 - k`:
    -- `|(2 * k : Int) - 361| = |k - r_refl|` is between 17 and 53!
    by_cases hkr : k ≤ r_refl
    · have hB_eq : r_refl - k = Int.natAbs ((2 * k : Int) - 361) := by omega
      have hB_lo' : 17 ≤ r_refl - k := hB_eq ▸ hB_lo
      have hB_hi' : r_refl - k ≤ 53 := hB_eq ▸ hB_hi
      have hd1 := rkVal_diff_ge T hk_lo (by omega) hr_refl_lo hr_refl_hi hkr
      have hd2 := rkVal_diff_ge T hr_refl_lo hr_refl_hi (by omega : 1 ≤ L) hk_hi (by omega)
      have h17 : (17 : ℝ) ≤ ((r_refl - k : Nat) : ℝ) := by exact_mod_cast hB_lo'
      have h99 : ((L - r_refl : Nat) : ℝ) + ((r_refl - k : Nat) : ℝ) = 152 := by
        have : (L - r_refl) + (r_refl - k) = 152 := by omega
        exact_mod_cast this
      have h53 : ((r_refl - k : Nat) : ℝ) ≤ 53 := by exact_mod_cast hB_hi'
      have hy_lt : y < y' := by linarith
      rw [abs_of_neg (sub_neg.mpr hy_lt)]
      constructor <;> linarith
    · push_neg at hkr
      have hB_eq : k - r_refl = Int.natAbs ((2 * k : Int) - 361) := by omega
      have hB_lo' : 17 ≤ k - r_refl := hB_eq ▸ hB_lo
      have hB_hi' : k - r_refl ≤ 53 := hB_eq ▸ hB_hi
      have hd1 := rkVal_diff_ge T hr_refl_lo hr_refl_hi hk_lo (by omega) (le_of_lt hkr)
      -- Also `rkVal (513 - k) - rkVal r_refl = rkVal L - rkVal k ≤ M`!
      have hd2 := rkVal_diff_ge T hk_lo (by omega) (by omega : 1 ≤ 513 - k) (by omega : 513 - k ≤ 512) (by omega)
      have hspan_refl := rkVal_span_refl T hk_lo hk_hi hyL
      have hsub_eq : 513 - k - 152 = r_refl := by omega
      have hspan_r : rkVal T (513 - k) (by omega) (by omega) ≤
          rkVal T r_refl hr_refl_lo hr_refl_hi + M := by
        have heq_r : rkVal T (513 - k - 152) (by omega) (by omega) =
            rkVal T r_refl hr_refl_lo hr_refl_hi :=
          congrArg (weight T.x) (rk_injective T (by rw [rk_rkInv, rk_rkInv, hsub_eq]))
        linarith
      have h17 : (17 : ℝ) ≤ ((k - r_refl : Nat) : ℝ) := by exact_mod_cast hB_lo'
      have hsum : ((513 - k - k : Nat) : ℝ) + ((k - r_refl : Nat) : ℝ) = 152 := by
        have : (513 - k - k) + (k - r_refl) = 152 := by omega
        exact_mod_cast this
      have h53 : ((k - r_refl : Nat) : ℝ) ≤ 53 := by exact_mod_cast hB_hi'
      have hy_gt : y' < y := by linarith
      rw [abs_of_pos (sub_pos.mpr hy_gt)]
      constructor <;> linarith
  -- Choose `W ⊆ (U ∪ V)ᶜ` bringing midpoint `(w(U) + w(V))/2 + w(W)` within `M/2` of `S8/2`!
  let I := (U ∪ V)ᶜ
  have hpart_w : baseWeight T.x U + baseWeight T.x V + baseWeight T.x I = S8 := by
    unfold S8 baseWeight I
    rw [← Finset.sum_union hUV_disj, Finset.sum_add_sum_compl]
  have hI_nonneg : 0 ≤ baseWeight T.x I :=
    Finset.sum_nonneg (fun i _ => le_of_lt (T.hpos i.castSucc))
  obtain ⟨W, hWsub, hWclose⟩ := exists_subset_close T I
    ((baseWeight T.x U + baseWeight T.x V) / 2) (S8 / 2) (by linarith) (by linarith)
  have hW_disj_U : Disjoint W U := by
    rw [Finset.disjoint_left]; intro i hiW hiU
    have hiI : i ∈ (U ∪ V)ᶜ := hWsub hiW
    exact (mem_compl.mp hiI) (mem_union_left V hiU)
  have hW_disj_V : Disjoint W V := by
    rw [Finset.disjoint_left]; intro i hiW hiV
    have hiI : i ∈ (U ∪ V)ᶜ := hWsub hiW
    exact (mem_compl.mp hiI) (mem_union_right U hiV)
  let U' := U ∪ W
  let V' := V ∪ W
  have hU'w : baseWeight T.x U' = baseWeight T.x U + baseWeight T.x W := by
    unfold U' baseWeight; exact Finset.sum_union hW_disj_U.symm
  have hV'w : baseWeight T.x V' = baseWeight T.x V + baseWeight T.x W := by
    unfold V' baseWeight; exact Finset.sum_union hW_disj_V.symm
  have hU'V'_ne : U' ≠ V' := by
    intro heq
    apply hUV_ne
    ext i
    constructor
    · intro hiU
      have hiU' : i ∈ U' := mem_union_left W hiU
      rw [heq] at hiU'
      exact (mem_union.mp hiU').resolve_right (fun hiW => Finset.disjoint_left.mp hW_disj_U hiW hiU)
    · intro hiV
      have hiV' : i ∈ V' := mem_union_left W hiV
      rw [← heq] at hiV'
      exact (mem_union.mp hiV').resolve_right (fun hiW => Finset.disjoint_left.mp hW_disj_V hiW hiV)
  have hU'V'_mod : (U'.sum (fun i => a i.castSucc)) % 152 = (V'.sum (fun i => a i.castSucc)) % 152 := by
    unfold U' V'
    rw [Finset.sum_union hW_disj_U.symm, Finset.sum_union hW_disj_V.symm]
    omega
  -- Check that either BOTH U', V' lie in `(y - M, y + M)` or BOTH lie in `(y' - M, y' + M)`!
  set μ := (baseWeight T.x U + baseWeight T.x V) / 2 + baseWeight T.x W
  set D := baseWeight T.x U - baseWeight T.x V
  have hU'eq : baseWeight T.x U' = μ + D / 2 := by dsimp only [μ, D]; linarith
  have hV'eq : baseWeight T.x V' = μ - D / 2 := by dsimp only [μ, D]; linarith
  have hM_lo : 152 ≤ M := T.hlo
  have hM_hi : M < 153 := T.hhi
  have hμ_close : |μ - S8 / 2| ≤ M / 2 := hWclose
  rw [abs_le] at hμ_close
  rw [abs_lt] at hD_bound
  have hmid_int : ∀ (m c r d : ℝ), |m - c| < r - |d| / 2 →
      c - r < m + d / 2 ∧ m + d / 2 < c + r ∧ c - r < m - d / 2 ∧ m - d / 2 < c + r := by
    intro m c r d h
    rcases abs_lt.mp h with ⟨h1, h2⟩
    have hd1 : -|d| ≤ d := neg_abs_le d
    have hd2 : d ≤ |d| := le_abs_self d
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  by_cases hside : |μ - y| < M - |D| / 2
  · rcases hmid_int μ y M D hside with ⟨h1, h2, h3, h4⟩
    exact hU'V'_ne (hslab_label_inj U' V'
      (hU'eq ▸ h1) (le_of_lt (hU'eq ▸ h2)) (hV'eq ▸ h3) (le_of_lt (hV'eq ▸ h4)) hU'V'_mod)
  · push_neg at hside
    have hside' : |μ - y'| < M - |D| / 2 := by
      have hD_abs : |D| < 160 := abs_lt.mpr hD_bound
      have hside_cases := le_abs.mp hside
      rcases le_or_gt y y' with hyy' | hyy'
      · rw [abs_of_nonpos (sub_nonpos.mpr hyy')] at hy_y'_bounds
        rw [abs_lt]; rcases hside_cases with h | h <;> constructor <;> linarith
      · rw [abs_of_pos (sub_pos.mpr hyy')] at hy_y'_bounds
        rw [abs_lt]; rcases hside_cases with h | h <;> constructor <;> linarith
    rcases hmid_int μ y' M D hside' with ⟨h1, h2, h3, h4⟩
    exact hU'V'_ne (hrefl_label_inj U' V'
      (le_of_lt (hU'eq ▸ h1)) (hU'eq ▸ h2) (le_of_lt (hV'eq ▸ h3)) (hV'eq ▸ h4) hU'V'_mod)

end SubsetSums153
