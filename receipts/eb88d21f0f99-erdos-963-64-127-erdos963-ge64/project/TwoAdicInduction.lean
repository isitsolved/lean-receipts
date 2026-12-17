import H9
import H17

open Finset

namespace Erdos963

def Dissoc (B : Finset ℕ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T

lemma dissoc_mul {c : ℕ} (hc : 0 < c) {B : Finset ℕ} (hB : Dissoc B) :
    Dissoc (B.image (c * ·)) := by
  intro S T hS hT heq
  have hinj : Function.Injective (fun n : ℕ => c * n) := fun a b h => Nat.eq_of_mul_eq_mul_left hc h
  let S' := B.filter (fun n => c * n ∈ S)
  let T' := B.filter (fun n => c * n ∈ T)
  have hS_img : S'.image (c * ·) = S := by
    ext y; simp only [S', mem_image, mem_filter]
    constructor
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩; exact hn
    · intro hy
      obtain ⟨n, hnB, rfl⟩ := mem_image.mp (hS hy)
      exact ⟨n, ⟨hnB, hy⟩, rfl⟩
  have hT_img : T'.image (c * ·) = T := by
    ext y; simp only [T', mem_image, mem_filter]
    constructor
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩; exact hn
    · intro hy
      obtain ⟨n, hnB, rfl⟩ := mem_image.mp (hT hy)
      exact ⟨n, ⟨hnB, hy⟩, rfl⟩
  have hsum : S'.sum id = T'.sum id := by
    have h1 : S.sum id = c * S'.sum id := by
      rw [← hS_img, sum_image (fun a _ b _ h => hinj h), mul_sum]; rfl
    have h2 : T.sum id = c * T'.sum id := by
      rw [← hT_img, sum_image (fun a _ b _ h => hinj h), mul_sum]; rfl
    rw [h1, h2] at heq
    exact Nat.eq_of_mul_eq_mul_left hc heq
  have heq' : S' = T' := hB S' T' (filter_subset _ B) (filter_subset _ B) hsum
  rw [← hS_img, ← hT_img, heq']

lemma sum_even_mod2 {S : Finset ℕ} (heven : ∀ b ∈ S, b % 2 = 0) : S.sum id % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have ha2 := heven a (mem_insert_self a s)
    have hs2 := ih fun b hb => heven b (mem_insert_of_mem hb)
    change (a + s.sum id) % 2 = 0
    omega

lemma dissoc_insert_odd {B : Finset ℕ} {x : ℕ}
    (heven : ∀ b ∈ B, b % 2 = 0) (hodd : x % 2 = 1) (hB : Dissoc B) :
    Dissoc (insert x B) := by
  have hxB : x ∉ B := fun h => by have := heven x h; omega
  intro S T hS hT heq
  have hmod : ∀ U : Finset ℕ, U ⊆ insert x B → U.sum id % 2 = if x ∈ U then 1 else 0 := by
    intro U hU
    by_cases hxU : x ∈ U
    · have hU' : U.erase x ⊆ B := by
        intro y hy
        obtain ⟨hne, hyU⟩ := mem_erase.mp hy
        exact (mem_insert.mp (hU hyU)).resolve_left hne
      have hsum : (U.erase x).sum id + x = U.sum id := sum_erase_add U id hxU
      have hev := sum_even_mod2 (fun b hb => heven b (hU' hb))
      simp only [hxU, ↓reduceIte]; omega
    · have hU' : U ⊆ B := fun y hy => (mem_insert.mp (hU hy)).resolve_left (fun e => hxU (e ▸ hy))
      have hev := sum_even_mod2 (fun b hb => heven b (hU' hb))
      simp only [hxU, ↓reduceIte]; exact hev
  have hSmod := hmod S hS
  have hTmod := hmod T hT
  rw [heq] at hSmod
  by_cases hxS : x ∈ S
  · have hxT : x ∈ T := by
      by_contra h
      simp only [hxS, h, ↓reduceIte] at hSmod hTmod; omega
    have hS' : S.erase x ⊆ B := fun y hy =>
      (mem_insert.mp (hS (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hT' : T.erase x ⊆ B := fun y hy =>
      (mem_insert.mp (hT (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hsum' : (S.erase x).sum id = (T.erase x).sum id := by
      have h1 : (S.erase x).sum id + x = S.sum id := sum_erase_add S id hxS
      have h2 : (T.erase x).sum id + x = T.sum id := sum_erase_add T id hxT
      omega
    have heq' := hB (S.erase x) (T.erase x) hS' hT' hsum'
    rw [← insert_erase hxS, ← insert_erase hxT, heq']
  · have hxT : x ∉ T := by
      intro h
      simp only [hxS, h, ↓reduceIte] at hSmod hTmod; omega
    have hS' : S ⊆ B := fun y hy => (mem_insert.mp (hS hy)).resolve_left (fun e => hxS (e ▸ hy))
    have hT' : T ⊆ B := fun y hy => (mem_insert.mp (hT hy)).resolve_left (fun e => hxT (e ▸ hy))
    exact hB S T hS' hT' heq

/-- Factor out the largest common power of 2 from a nonempty set of positive naturals. -/
lemma factor_common_pow2 (N : Finset ℕ) (hne : N.Nonempty) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ (c : ℕ) (M : Finset ℕ), 0 < c ∧ N = M.image (c * ·) ∧ M.card = N.card ∧
      (∀ m ∈ M, 0 < m) ∧ (∃ m ∈ M, m % 2 = 1) := by
  -- Strong induction on the sum of elements of N
  suffices ∀ (s : ℕ) (N : Finset ℕ), N.sum id = s → N.Nonempty → (∀ n ∈ N, 0 < n) →
      ∃ (c : ℕ) (M : Finset ℕ), 0 < c ∧ N = M.image (c * ·) ∧ M.card = N.card ∧
        (∀ m ∈ M, 0 < m) ∧ (∃ m ∈ M, m % 2 = 1) from
    this (N.sum id) N rfl hne hpos
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro N hs hne hpos
    by_cases hodd : ∃ n ∈ N, n % 2 = 1
    · exact ⟨1, N, by omega, by simp, rfl, hpos, hodd⟩
    · have heven : ∀ n ∈ N, n % 2 = 0 := by
        intro n hn
        by_contra h
        exact hodd ⟨n, hn, by omega⟩
      let N' := N.image (· / 2)
      have hN_eq : N = N'.image (2 * ·) := by
        ext x; simp only [N', mem_image]
        constructor
        · intro hx; refine ⟨x / 2, ⟨x, hx, rfl⟩, ?_⟩; have := heven x hx; omega
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; have := heven y hy
          have : 2 * (y / 2) = y := by omega
          rwa [this]
      have hpos' : ∀ m ∈ N', 0 < m := by
        intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have := hpos n hn; have := heven n hn; omega
      have hcard' : N'.card = N.card := by
        rw [hN_eq, card_image_of_injective N' (fun a b h => by omega)]
      have hsum' : N'.sum id < s := by
        have h2 : N.sum id = 2 * N'.sum id := by
          rw [hN_eq, sum_image (fun a _ b _ h => by omega), mul_sum]; rfl
        have hpos_sum : 0 < N'.sum id := by
          obtain ⟨n, hn⟩ := hne
          have hm : n / 2 ∈ N' := mem_image_of_mem _ hn
          have h1 : n / 2 ≤ N'.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
          have := hpos' (n / 2) hm; omega
        omega
      obtain ⟨c, M, hc, hN'M, hMcard, hMpos, hModd⟩ := ih (N'.sum id) hsum' N' rfl (hne.image _) hpos'
      refine ⟨2 * c, M, by omega, ?_, hMcard.trans hcard', hMpos, hModd⟩
      rw [hN_eq, hN'M, image_image]
      congr 1; funext x; dsimp [Function.comp]; ring

/-- Any 2 distinct positive naturals are dissociated. -/
lemma dissoc_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : Dissoc {a, b} := by
  intro S T hS hT heq
  let S' := S \ T
  let T' := T \ S
  have hdisj : Disjoint S' T' := disjoint_sdiff_sdiff
  have hsum' : S'.sum id = T'.sum id := by
    have h1 : S.sum id = S'.sum id + (S ∩ T).sum id := by
      rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
    have h2 : T.sum id = T'.sum id + (S ∩ T).sum id := by
      rw [inter_comm S T, ← sum_union (disjoint_sdiff_inter T S), sdiff_union_inter]
    omega
  have hval : ∀ U : Finset ℕ, U ⊆ {a, b} → U.sum id = (if a ∈ U then a else 0) + (if b ∈ U then b else 0) := by
    intro U hU
    have h1 : U.sum id = ∑ x ∈ ({a, b} : Finset ℕ), if x ∈ U then x else 0 := by
      rw [← sum_filter]; congr 1; ext x; simp only [mem_filter]
      exact ⟨fun hx => ⟨hU hx, hx⟩, fun h => h.2⟩
    rw [h1, sum_pair hab]
  have hS'v := hval S' (Subset.trans sdiff_subset hS)
  have hT'v := hval T' (Subset.trans sdiff_subset hT)
  have ha_d : ¬(a ∈ S' ∧ a ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have hb_d : ¬(b ∈ S' ∧ b ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have h0 : a ∉ S' ∧ a ∉ T' ∧ b ∉ S' ∧ b ∉ T' := by
    by_cases haS : a ∈ S' <;> by_cases haT : a ∈ T' <;> by_cases hbS : b ∈ S' <;> by_cases hbT : b ∈ T'
    all_goals simp only [haS, haT, hbS, hbT, ↓reduceIte] at hS'v hT'v
    all_goals try exact (ha_d ⟨haS, haT⟩).elim
    all_goals try exact (hb_d ⟨hbS, hbT⟩).elim
    all_goals try omega
    all_goals exact ⟨haS, haT, hbS, hbT⟩
  have hSe : S' = ∅ := by
    ext x; simp only [not_mem_empty, iff_false]; intro hx
    rcases mem_insert.mp (sdiff_subset hx |> hS) with rfl | hxb
    · exact h0.1 hx
    · rw [mem_singleton.mp hxb] at hx; exact h0.2.2.1 hx
  have hTe : T' = ∅ := by
    ext x; simp only [not_mem_empty, iff_false]; intro hx
    rcases mem_insert.mp (sdiff_subset hx |> hT) with rfl | hxb
    · exact h0.2.1 hx
    · rw [mem_singleton.mp hxb] at hx; exact h0.2.2.2 hx
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hSe) (sdiff_eq_empty_iff_subset.mp hTe)

/-- H3: Any 3 distinct positive odd integers are dissociated. -/
theorem H3 {A : Finset ℕ} (hc : A.card = 3) (hodd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) : Dissoc A := by
  intro S T hS hT heq
  let S' := S \ T
  let T' := T \ S
  have hdisj : Disjoint S' T' := disjoint_sdiff_sdiff
  have hsum' : S'.sum id = T'.sum id := by
    have h1 : S.sum id = S'.sum id + (S ∩ T).sum id := by
      rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
    have h2 : T.sum id = T'.sum id + (S ∩ T).sum id := by
      rw [inter_comm S T, ← sum_union (disjoint_sdiff_inter T S), sdiff_union_inter]
    omega
  have hsubS' : S' ⊆ A := Subset.trans sdiff_subset hS
  have hsubT' : T' ⊆ A := Subset.trans sdiff_subset hT
  have hcard_sum : S'.card + T'.card ≤ 3 := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset hsubS' hsubT')).trans hc.le
  have hmod : ∀ U : Finset ℕ, U ⊆ A → U.sum id % 2 = U.card % 2 := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [sum_insert ha, card_insert_of_not_mem ha]
      have ha1 := (hodd a (hU (mem_insert_self a u))).2
      have hu1 := ih (Subset.trans (subset_insert _ _) hU)
      change (a + u.sum id) % 2 = (u.card + 1) % 2
      omega
  have hpar : S'.card % 2 = T'.card % 2 := by
    rw [← hmod S' hsubS', ← hmod T' hsubT', hsum']
  have hpos_sum : ∀ U : Finset ℕ, U ⊆ A → 0 < U.card → 0 < U.sum id := by
    intro U hU hUc
    obtain ⟨u, hu⟩ := card_pos.mp hUc
    have h1 : u ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
    have h2 := (hodd u (hU hu)).1
    omega
  have h0 : S'.card = 0 ∧ T'.card = 0 := by
    by_cases h1 : S'.card = 1 ∧ T'.card = 1
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1.1
      obtain ⟨b, hb⟩ := card_eq_one.mp h1.2
      rw [ha, hb, sum_singleton, sum_singleton] at hsum'
      simp only [id_eq] at hsum'
      subst hsum'
      exact (disjoint_left.mp hdisj (ha ▸ mem_singleton_self a) (hb ▸ mem_singleton_self a)).elim
    · by_cases hS0 : S'.card = 0
      · have hT0 : T'.card = 0 := by
          by_contra hTne
          have hTpos := hpos_sum T' hsubT' (by omega)
          have hSe : S' = ∅ := card_eq_zero.mp hS0
          rw [hSe, sum_empty] at hsum'; omega
        exact ⟨hS0, hT0⟩
      · have hT0 : T'.card = 0 := by omega
        have hSpos := hpos_sum S' hsubS' (by omega)
        have hTe : T' = ∅ := card_eq_zero.mp hT0
        rw [hTe, sum_empty] at hsum'; omega
  have hSe : S' = ∅ := card_eq_zero.mp h0.1
  have hTe : T' = ∅ := card_eq_zero.mp h0.2
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hSe) (sdiff_eq_empty_iff_subset.mp hTe)

/-- Any 4 distinct positive odd integers `x < y < z < w` fail dissociation only if
    `x + w = y + z` or `x + y + z = w`. -/
lemma not_dissoc_four_odd {x y z w : ℕ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1) (ow : w % 2 = 1)
    (hnd : ¬Dissoc {x, y, z, w}) : x + w = y + z ∨ x + y + z = w := by
  by_contra hneither
  apply hnd
  intro S T hS hT heq
  let A : Finset ℕ := {x, y, z, w}
  have hoddA : ∀ a ∈ A, a % 2 = 1 := by
    intro a ha; simp only [A, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  let S' := S \ T
  let T' := T \ S
  have hdisj : Disjoint S' T' := disjoint_sdiff_sdiff
  have hsum' : S'.sum id = T'.sum id := by
    have h1 : S.sum id = S'.sum id + (S ∩ T).sum id := by
      rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
    have h2 : T.sum id = T'.sum id + (S ∩ T).sum id := by
      rw [inter_comm S T, ← sum_union (disjoint_sdiff_inter T S), sdiff_union_inter]
    omega
  have hsubS' : S' ⊆ A := Subset.trans sdiff_subset hS
  have hsubT' : T' ⊆ A := Subset.trans sdiff_subset hT
  have hmod : ∀ U : Finset ℕ, U ⊆ A → U.sum id % 2 = U.card % 2 := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [sum_insert ha, card_insert_of_not_mem ha]
      have ha1 := hoddA a (hU (mem_insert_self a u))
      have hu1 := ih (Subset.trans (subset_insert _ _) hU)
      change (a + u.sum id) % 2 = (u.card + 1) % 2
      omega
  -- Indicator function on {x, y, z, w}: 0 = neither, 1 = S', 2 = T'
  have hsum_val : ∀ U : Finset ℕ, U ⊆ A →
      U.sum id = (if x ∈ U then x else 0) + (if y ∈ U then y else 0) +
                 (if z ∈ U then z else 0) + (if w ∈ U then w else 0) := by
    intro U hU
    have h1 : U.sum id = ∑ a ∈ A, if a ∈ U then a else 0 := by
      rw [← sum_filter]; congr 1; ext a; simp only [mem_filter]
      exact ⟨fun ha => ⟨hU ha, ha⟩, fun h => h.2⟩
    rw [h1]
    simp only [A, sum_insert (show x ∉ ({y, z, w} : Finset ℕ) by simp; omega),
      sum_insert (show y ∉ ({z, w} : Finset ℕ) by simp; omega),
      sum_pair (show z ≠ w by omega)]
    omega
  have hS'val := hsum_val S' hsubS'
  have hT'val := hsum_val T' hsubT'
  have hx_disj : ¬(x ∈ S' ∧ x ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have hy_disj : ¬(y ∈ S' ∧ y ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have hz_disj : ¬(z ∈ S' ∧ z ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have hw_disj : ¬(w ∈ S' ∧ w ∈ T') := fun h => disjoint_left.mp hdisj h.1 h.2
  have hzero : x ∉ S' ∧ x ∉ T' ∧ y ∉ S' ∧ y ∉ T' ∧ z ∉ S' ∧ z ∉ T' ∧ w ∉ S' ∧ w ∉ T' := by
    by_cases hxS : x ∈ S' <;> by_cases hxT : x ∈ T' <;>
    by_cases hyS : y ∈ S' <;> by_cases hyT : y ∈ T' <;>
    by_cases hzS : z ∈ S' <;> by_cases hzT : z ∈ T' <;>
    by_cases hwS : w ∈ S' <;> by_cases hwT : w ∈ T'
    all_goals simp only [hxS, hxT, hyS, hyT, hzS, hzT, hwS, hwT, ↓reduceIte] at hS'val hT'val
    all_goals try exact (hx_disj ⟨hxS, hxT⟩).elim
    all_goals try exact (hy_disj ⟨hyS, hyT⟩).elim
    all_goals try exact (hz_disj ⟨hzS, hzT⟩).elim
    all_goals try exact (hw_disj ⟨hwS, hwT⟩).elim
    all_goals try omega
    all_goals exact ⟨hxS, hxT, hyS, hyT, hzS, hzT, hwS, hwT⟩
  have hSe : S' = ∅ := by
    ext a; simp only [not_mem_empty, iff_false]; intro ha
    have haA := hsubS' ha; simp only [A, mem_insert, mem_singleton] at haA
    rcases haA with rfl|rfl|rfl|rfl
    · exact hzero.1 ha
    · exact hzero.2.2.1 ha
    · exact hzero.2.2.2.2.1 ha
    · exact hzero.2.2.2.2.2.2.1 ha
  have hTe : T' = ∅ := by
    ext a; simp only [not_mem_empty, iff_false]; intro ha
    have haA := hsubT' ha; simp only [A, mem_insert, mem_singleton] at haA
    rcases haA with rfl|rfl|rfl|rfl
    · exact hzero.2.1 ha
    · exact hzero.2.2.2.1 ha
    · exact hzero.2.2.2.2.2.1 ha
    · exact hzero.2.2.2.2.2.2.2 ha
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hSe) (sdiff_eq_empty_iff_subset.mp hTe)

/-- H5: Any 5 distinct positive odd integers contain a 4-element dissociated subset. -/
theorem H5 {A : Finset ℕ} (hc : A.card = 5) (hodd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 4 ∧ Dissoc B := by
  let L := A.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [length_sort, hc]
  have hsort : L.Pairwise (· < ·) := sort_sorted_lt A
  match hL : L with
  | [a₁, a₂, a₃, a₄, a₅] =>
    have hlt : a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsort
      exact ⟨hsort.1 a₂ (Or.inl rfl), hsort.2.1 a₃ (Or.inl rfl),
             hsort.2.2.1 a₄ (Or.inl rfl), hsort.2.2.2.1 a₅ rfl⟩
    have hmem : ∀ a ∈ ([a₁, a₂, a₃, a₄, a₅] : List ℕ), a ∈ A := by
      intro a ha; rw [← mem_sort (· ≤ ·)]; change a ∈ L; rw [hL]; exact ha
    have ho1 := hodd a₁ (hmem a₁ (by simp))
    have ho2 := hodd a₂ (hmem a₂ (by simp))
    have ho3 := hodd a₃ (hmem a₃ (by simp))
    have ho4 := hodd a₄ (hmem a₄ (by simp))
    have ho5 := hodd a₅ (hmem a₅ (by simp))
    have mk_sub (u v w t : ℕ) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (ht : t ∈ A)
        (h1 : u < v) (h2 : v < w) (h3 : w < t) :
        ({u, v, w, t} : Finset ℕ) ⊆ A ∧ ({u, v, w, t} : Finset ℕ).card = 4 := by
      refine ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption, ?_⟩
      rw [card_insert_of_not_mem (by simp; omega), card_insert_of_not_mem (by simp; omega),
          card_pair (by omega)]
    by_cases d1 : Dissoc {a₁, a₂, a₃, a₅}
    · obtain ⟨hs, hc4⟩ := mk_sub a₁ a₂ a₃ a₅ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))
        hlt.1 hlt.2.1 (lt_trans hlt.2.2.1 hlt.2.2.2)
      exact ⟨{a₁, a₂, a₃, a₅}, hs, hc4, d1⟩
    by_cases d2 : Dissoc {a₁, a₂, a₄, a₅}
    · obtain ⟨hs, hc4⟩ := mk_sub a₁ a₂ a₄ a₅ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))
        hlt.1 (lt_trans hlt.2.1 hlt.2.2.1) hlt.2.2.2
      exact ⟨{a₁, a₂, a₄, a₅}, hs, hc4, d2⟩
    by_cases d3 : Dissoc {a₁, a₃, a₄, a₅}
    · obtain ⟨hs, hc4⟩ := mk_sub a₁ a₃ a₄ a₅ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))
        (lt_trans hlt.1 hlt.2.1) hlt.2.2.1 hlt.2.2.2
      exact ⟨{a₁, a₃, a₄, a₅}, hs, hc4, d3⟩
    have r1 := not_dissoc_four_odd ho1.1 hlt.1 hlt.2.1 (lt_trans hlt.2.2.1 hlt.2.2.2) ho1.2 ho2.2 ho3.2 ho5.2 d1
    have r2 := not_dissoc_four_odd ho1.1 hlt.1 (lt_trans hlt.2.1 hlt.2.2.1) hlt.2.2.2 ho1.2 ho2.2 ho4.2 ho5.2 d2
    have r3 := not_dissoc_four_odd ho1.1 (lt_trans hlt.1 hlt.2.1) hlt.2.2.1 hlt.2.2.2 ho1.2 ho3.2 ho4.2 ho5.2 d3
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- Generic 2-adic step: if every `p`-element odd set has a `(k+1)`-element dissociated subset
    and every `q`-element positive set has a `k`-element dissociated subset,
    then every `(p + q - 1)`-element positive set has a `(k+1)`-element dissociated subset. -/
lemma two_adic_step {k p q : ℕ}
    (hodd_step : ∀ O : Finset ℕ, O.card = p → (∀ a ∈ O, 0 < a ∧ a % 2 = 1) →
      ∃ B : Finset ℕ, B ⊆ O ∧ B.card = k + 1 ∧ Dissoc B)
    (heven_step : ∀ E : Finset ℕ, q ≤ E.card → (∀ a ∈ E, 0 < a) →
      ∃ B : Finset ℕ, B ⊆ E ∧ B.card = k ∧ Dissoc B)
    (N : Finset ℕ) (hcard : p + q - 1 ≤ N.card) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = k + 1 ∧ Dissoc B := by
  have hne : N.Nonempty := card_pos.mp (by omega)
  obtain ⟨c, M, hc, hNM, hMcard, hMpos, x, hxM, hxodd⟩ := factor_common_pow2 N hne hpos
  let O := M.filter (fun m => m % 2 = 1)
  let E := M.filter (fun m => m % 2 = 0)
  have hOE : O.card + E.card = M.card := by
    have hdisj : Disjoint O E := by
      rw [disjoint_left]; intro m hmO hmE
      have := (mem_filter.mp hmO).2; have := (mem_filter.mp hmE).2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext m; simp only [O, E, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h2 : m % 2 = 1
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
  have hlift : ∀ B : Finset ℕ, B ⊆ M → B.card = k + 1 → Dissoc B →
      ∃ B' : Finset ℕ, B' ⊆ N ∧ B'.card = k + 1 ∧ Dissoc B' := by
    intro B hBM hBc hBd
    refine ⟨B.image (c * ·), hNM ▸ image_subset_image hBM, ?_, dissoc_mul hc hBd⟩
    rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hc h), hBc]
  by_cases hO : p ≤ O.card
  · obtain ⟨O', hO'sub, hO'card⟩ := exists_subset_card_eq hO
    obtain ⟨B, hBO', hBc, hBd⟩ := hodd_step O' hO'card fun a ha =>
      ⟨hMpos a (filter_subset _ M (hO'sub ha)), (mem_filter.mp (hO'sub ha)).2⟩
    exact hlift B (Subset.trans hBO' (Subset.trans hO'sub (filter_subset _ M))) hBc hBd
  · have hE : q ≤ E.card := by omega
    obtain ⟨B, hBE, hBc, hBd⟩ := heven_step E hE fun a ha => hMpos a (filter_subset _ M ha)
    have hBeven : ∀ b ∈ B, b % 2 = 0 := fun b hb => (mem_filter.mp (hBE hb)).2
    have hxB : x ∉ B := fun hx => by have := hBeven x hx; omega
    refine hlift (insert x B) (insert_subset hxM (Subset.trans hBE (filter_subset _ M)))
      (by rw [card_insert_of_not_mem hxB, hBc]) (dissoc_insert_odd hBeven hxodd hBd)

theorem nat_ge2 (N : Finset ℕ) (hcard : 2 ≤ N.card) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 2 ∧ Dissoc B := by
  obtain ⟨B, hBN, hBc⟩ := exists_subset_card_eq hcard
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hBc
  exact ⟨{a, b}, hBN, card_pair hab,
    dissoc_pair (hpos a (hBN (mem_insert_self a {b}))) (hpos b (hBN (mem_insert_of_mem (mem_singleton_self b)))) hab⟩

theorem nat_ge4 (N : Finset ℕ) (hcard : 4 ≤ N.card) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 3 ∧ Dissoc B :=
  two_adic_step (k := 2) (p := 3) (q := 2)
    (fun O hO ho => ⟨O, Subset.rfl, hO, H3 hO ho⟩)
    nat_ge2 N (by omega) (by omega) (by omega) hpos

theorem nat_ge8 (N : Finset ℕ) (hcard : 8 ≤ N.card) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 4 ∧ Dissoc B :=
  two_adic_step (k := 3) (p := 5) (q := 4)
    (fun O hO ho => H5 hO ho)
    nat_ge4 N (by omega) (by omega) (by omega) hpos

theorem nat_ge16 (N : Finset ℕ) (hcard : 16 ≤ N.card) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 5 ∧ Dissoc B :=
  two_adic_step (k := 4) (p := 9) (q := 8)
    (fun O hO ho => H17Proof.H9 O hO ho)
    nat_ge8 N (by omega) (by omega) (by omega) hpos

theorem nat_ge32 (N : Finset ℕ) (hcard : 32 ≤ N.card) (hpos : ∀ n ∈ N, 0 < n) :
    ∃ B : Finset ℕ, B ⊆ N ∧ B.card = 6 ∧ Dissoc B :=
  two_adic_step (k := 5) (p := 17) (q := 16)
    (fun O hO ho => H17 O hO ho)
    nat_ge16 N (by omega) (by omega) (by omega) hpos

#print axioms nat_ge32
end Erdos963
