import Mathlib.Data.Real.Basic
import Polynomial

open Finset

namespace Erdos963

/-- Extract 32 nonzero elements with pairwise distinct absolute values from at least 64 reals. -/
theorem real_abs_extract (A : Finset ℝ) (hcard : 64 ≤ A.card) :
    ∃ A₁ : Finset ℝ, A₁ ⊆ A ∧ A₁.card = 32 ∧
      (∀ x ∈ A₁, x ≠ 0) ∧ Set.InjOn abs (A₁ : Set ℝ) := by
  let A₀ := A.erase 0
  have hA₀ : 63 ≤ A₀.card := by
    by_cases h0 : (0 : ℝ) ∈ A
    · have := card_erase_add_one h0
      dsimp [A₀]; omega
    · dsimp [A₀]; rw [erase_eq_of_not_mem h0]; omega
  let S := A₀.image abs
  have hle : A₀.card ≤ 2 * S.card := by
    have heq := card_eq_sum_card_image (abs : ℝ → ℝ) A₀
    have hfib : ∀ y ∈ S, (A₀.filter (fun x => |x| = y)).card ≤ 2 := by
      intro y _
      have hsub : A₀.filter (fun x => |x| = y) ⊆ {y, -y} := by
        intro x hx
        have habs : |x| = y := (mem_filter.mp hx).2
        simp only [mem_insert, mem_singleton]
        rcases eq_or_eq_neg_of_abs_eq habs with h | h
        · exact Or.inl h
        · exact Or.inr h
      exact (card_le_card hsub).trans card_le_two
    calc A₀.card = ∑ y ∈ S, (A₀.filter (fun x => |x| = y)).card := heq
      _ ≤ ∑ _y ∈ S, 2 := sum_le_sum hfib
      _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hS32 : 32 ≤ S.card := by omega
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hS32
  have hex : ∀ y ∈ S', ∃ x ∈ A₀, |x| = y := by
    intro y hy
    exact mem_image.mp (hS'sub hy)
  classical
  let f : ℝ → ℝ := fun y => if h : y ∈ S' then (hex y h).choose else 0
  have hf_mem : ∀ y ∈ S', f y ∈ A₀ := by
    intro y hy; simp only [f, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.1
  have hf_abs : ∀ y ∈ S', |f y| = y := by
    intro y hy; simp only [f, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.2
  have hf_inj : Set.InjOn f (S' : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [← hf_abs y₁ hy₁, ← hf_abs y₂ hy₂, heq]
  refine ⟨S'.image f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact erase_subset 0 A (hf_mem y hy)
  · rw [card_image_of_injOn hf_inj, hS'card]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_erase.mp (hf_mem y hy)).1
  · intro x₁ hx₁ x₂ hx₂ habs
    obtain ⟨y₁, hy₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := mem_image.mp hx₂
    rw [hf_abs y₁ hy₁, hf_abs y₂ hy₂] at habs
    rw [habs]

/-- Any finite set of reals has a finite ℚ-linearly independent spanning set. -/
lemma exists_rat_coords (X : Finset ℝ) :
    ∃ (d : ℕ) (e : Fin d → ℝ) (coord : ℝ → Fin d → ℚ),
      (∀ q : Fin d → ℚ, (∑ j, (q j : ℝ) * e j) = 0 → ∀ j, q j = 0) ∧
      (∀ x ∈ X, x = ∑ j, (coord x j : ℝ) * e j) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ _ j => j.elim0, fun _ hx => by simp at hx⟩
  | @insert a s ha ih =>
    obtain ⟨d, e, coord, hind, hspan⟩ := ih
    by_cases hdep : ∃ q : Fin d → ℚ, a = ∑ j, (q j : ℝ) * e j
    · obtain ⟨q, hq⟩ := hdep
      refine ⟨d, e, fun x => if x = a then q else coord x, hind, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hxs
      · simp [hq]
      · have hne : x ≠ a := fun h => ha (h ▸ hxs)
        simp only [hne, ↓reduceIte]
        exact hspan x hxs
    · refine ⟨d + 1, Fin.cons a e,
        fun x => if x = a then Fin.cons 1 (fun _ => 0) else Fin.cons 0 (coord x), ?_, ?_⟩
      · intro q hsum
        rw [Fin.sum_univ_succ] at hsum
        simp only [Fin.cons_zero, Fin.cons_succ] at hsum
        have hq0 : q 0 = 0 := by
          by_contra hne
          apply hdep
          refine ⟨fun j => -(q j.succ / q 0), ?_⟩
          have hneR : (q 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
          have h1 : (q 0 : ℝ) * a = -(∑ j : Fin d, (q j.succ : ℝ) * e j) :=
            eq_neg_of_add_eq_zero_left hsum
          calc a = (q 0 : ℝ)⁻¹ * ((q 0 : ℝ) * a) := by
                rw [← mul_assoc, inv_mul_cancel₀ hneR, one_mul]
            _ = (q 0 : ℝ)⁻¹ * (-(∑ j : Fin d, (q j.succ : ℝ) * e j)) := by rw [h1]
            _ = ∑ j : Fin d, ((-(q j.succ / q 0) : ℚ) : ℝ) * e j := by
                rw [mul_neg, mul_sum, ← sum_neg_distrib]
                refine sum_congr rfl fun j _ => ?_
                push_cast
                rw [div_eq_mul_inv]; ring
        have hsum' : ∑ j : Fin d, (q j.succ : ℝ) * e j = 0 := by
          rw [hq0, Rat.cast_zero, zero_mul, zero_add] at hsum
          exact hsum
        have htail := hind (fun j => q j.succ) hsum'
        intro j
        refine Fin.cases hq0 htail j
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxs
        · simp [Fin.sum_univ_succ]
        · have hne : x ≠ a := fun h => ha (h ▸ hxs)
          simp only [hne, ↓reduceIte, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Rat.cast_zero, zero_mul, zero_add]
          exact hspan x hxs

/-- Evaluating a nonzero integer vector with entries strictly bounded by `M` in base `M` is nonzero. -/
lemma base_eval_ne_zero {d : ℕ} {M : ℤ} (hM : 0 < M) (v : Fin d → ℤ)
    (hnz : ∃ j, v j ≠ 0) (hbd : ∀ j, |v j| < M) :
    ∑ j : Fin d, v j * M ^ j.val ≠ 0 := by
  classical
  let nz := univ.filter (fun j : Fin d => v j ≠ 0)
  have hne : nz.Nonempty := by
    obtain ⟨j, hj⟩ := hnz
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let j₀ := nz.min' hne
  have hj₀_mem : j₀ ∈ nz := min'_mem nz hne
  have hj₀_nz : v j₀ ≠ 0 := (mem_filter.mp hj₀_mem).2
  have hj₀_min : ∀ j : Fin d, j < j₀ → v j = 0 := by
    intro j hlt
    by_contra h
    have hle : j₀ ≤ j := min'_le nz j (mem_filter.mpr ⟨mem_univ j, h⟩)
    exact not_lt_of_ge hle hlt
  intro hsum
  have hpart : ∑ j : Fin d, v j * M ^ j.val =
      M ^ j₀.val * (v j₀ + M * ∑ j ∈ univ.filter (fun j : Fin d => j₀ < j),
        v j * M ^ (j.val - j₀.val - 1)) := by
    have h1 : ∑ j : Fin d, v j * M ^ j.val =
        v j₀ * M ^ j₀.val + ∑ j ∈ univ.filter (fun j : Fin d => j₀ < j), v j * M ^ j.val := by
      have hsplit : ∑ j : Fin d, v j * M ^ j.val =
          (∑ j ∈ univ.filter (fun j : Fin d => j = j₀), v j * M ^ j.val) +
          (∑ j ∈ univ.filter (fun j : Fin d => j ≠ j₀), v j * M ^ j.val) := by
        rw [← sum_filter_add_sum_filter_not univ (fun j : Fin d => j = j₀)]
      rw [hsplit]
      congr 1
      · rw [filter_eq', if_pos (mem_univ j₀), sum_singleton]
      · refine (sum_subset (fun j hj => by
            have := (mem_filter.mp hj).2
            exact mem_filter.mpr ⟨mem_univ j, ne_of_gt this⟩) (fun j hj hnot => ?_)).symm
        have hne' : j ≠ j₀ := (mem_filter.mp hj).2
        have hlt : j < j₀ := by
          have : ¬(j₀ < j) := fun h => hnot (mem_filter.mpr ⟨mem_univ j, h⟩)
          exact lt_of_le_of_ne (not_lt.mp this) hne'
        rw [hj₀_min j hlt, zero_mul]
    rw [h1, mul_add, mul_comm (M ^ j₀.val) (v j₀), ← mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hlt : j₀.val < j.val := (mem_filter.mp hj).2
    have hexp : j₀.val + 1 + (j.val - j₀.val - 1) = j.val := by omega
    calc v j * M ^ j.val = v j * M ^ (j₀.val + 1 + (j.val - j₀.val - 1)) := by rw [hexp]
      _ = M ^ j₀.val * M * (v j * M ^ (j.val - j₀.val - 1)) := by
          rw [pow_add, pow_add, pow_one]; ring
  rw [hpart] at hsum
  have hpow : M ^ j₀.val ≠ 0 := pow_ne_zero _ (ne_of_gt hM)
  have hfac : v j₀ + M * ∑ j ∈ univ.filter (fun j : Fin d => j₀ < j),
      v j * M ^ (j.val - j₀.val - 1) = 0 := (mul_eq_zero.mp hsum).resolve_left hpow
  have hdvd : M ∣ v j₀ := by
    refine ⟨-(∑ j ∈ univ.filter (fun j : Fin d => j₀ < j), v j * M ^ (j.val - j₀.val - 1)), ?_⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left hfac
  have habs_le : M ≤ |v j₀| :=
    Int.le_of_dvd (abs_pos.mpr hj₀_nz) ((dvd_abs M (v j₀)).mpr hdvd)
  exact not_lt_of_ge habs_le (hbd j₀)

/-- Reduce a finite set of nonzero reals with pairwise distinct absolute values to positive naturals,
    reflecting subset-sum injectivity back to the original real numbers. -/
theorem real_to_pos_nat (A₁ : Finset ℝ)
    (hne0 : ∀ x ∈ A₁, x ≠ 0) (hinj : Set.InjOn abs (A₁ : Set ℝ)) :
    ∃ φ : ℝ → ℕ, Set.InjOn φ (A₁ : Set ℝ) ∧ (∀ x ∈ A₁, 0 < φ x) ∧
      (∀ B : Finset ℝ, B ⊆ A₁ →
        (∀ S T : Finset ℕ, S ⊆ B.image φ → T ⊆ B.image φ → S.sum id = T.sum id → S = T) →
        (∀ S T : Finset ℝ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T)) := by
  classical
  obtain ⟨d, e, coord, hind, hspan⟩ := exists_rat_coords A₁
  let D : ℕ := ∏ x ∈ A₁, ∏ j : Fin d, (coord x j).den
  have nat_prod_pos : ∀ {α : Type} (s : Finset α) (f : α → ℕ), (∀ x ∈ s, 0 < f x) → 0 < ∏ x ∈ s, f x := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [prod_insert hx]
      exact Nat.mul_pos (hf x (mem_insert_self x s)) (ih fun y hy => hf y (mem_insert_of_mem hy))
  have hD_pos : 0 < D := by
    dsimp [D]
    exact nat_prod_pos A₁ (fun x => ∏ j : Fin d, (coord x j).den) fun x _ =>
      nat_prod_pos univ (fun j : Fin d => (coord x j).den) fun j _ => (coord x j).pos
  have hD_dvd : ∀ x ∈ A₁, ∀ j : Fin d, (coord x j).den ∣ D := by
    intro x hx j
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j' : Fin d => (coord x j').den) (mem_univ j))
      (Finset.dvd_prod_of_mem (fun x => ∏ j : Fin d, (coord x j).den) hx)
  let a : ℝ → Fin d → ℤ := fun x j => (coord x j).num * ((D / (coord x j).den : ℕ) : ℤ)
  have ha_eq : ∀ x ∈ A₁, ∀ j : Fin d, (a x j : ℚ) = (D : ℚ) * coord x j := by
    intro x hx j
    have hdvd := hD_dvd x hx j
    have hmul : (coord x j).den * (D / (coord x j).den) = D := Nat.mul_div_cancel' hdvd
    have hden_ne : ((coord x j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (coord x j).pos)
    have hmulQ : ((coord x j).den : ℚ) * ((D / (coord x j).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul
    have hq : ((coord x j).num : ℚ) / ((coord x j).den : ℚ) = coord x j := Rat.num_div_den (coord x j)
    dsimp [a]
    push_cast
    calc ((coord x j).num : ℚ) * ((D / (coord x j).den : ℕ) : ℚ)
        = ((coord x j).num : ℚ) / ((coord x j).den : ℚ) *
            (((coord x j).den : ℚ) * ((D / (coord x j).den : ℕ) : ℚ)) := by
            rw [div_mul_eq_mul_div, mul_comm ((coord x j).den : ℚ), ← mul_assoc,
              mul_div_cancel_right₀ _ hden_ne]
      _ = coord x j * (D : ℚ) := by rw [hq, hmulQ]
      _ = (D : ℚ) * coord x j := mul_comm _ _
  let K : ℕ := ∑ x ∈ A₁, ∑ j : Fin d, (a x j).natAbs
  let M : ℤ := 2 * (K : ℤ) + 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  have ha_bd : ∀ x ∈ A₁, ∀ j : Fin d, |a x j| ≤ (K : ℤ) := by
    intro x hx j
    have h1 : (a x j).natAbs ≤ ∑ j' : Fin d, (a x j').natAbs :=
      Finset.single_le_sum (f := fun j' : Fin d => (a x j').natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : ∑ j' : Fin d, (a x j').natAbs ≤ K :=
      Finset.single_le_sum (f := fun x' : ℝ => ∑ j' : Fin d, (a x' j').natAbs) (fun _ _ => Nat.zero_le _) hx
    have h3 : (a x j).natAbs ≤ K := h1.trans h2
    have habs : |a x j| = ((a x j).natAbs : ℤ) := Int.abs_eq_natAbs (a x j)
    rw [habs]
    exact_mod_cast h3
  let ψ : ℝ → ℤ := fun x => ∑ j : Fin d, a x j * M ^ j.val
  let φ : ℝ → ℕ := fun x => (ψ x).natAbs
  have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hψ_nz : ∀ x ∈ A₁, ψ x ≠ 0 := by
    intro x hx
    apply base_eval_ne_zero hM_pos (a x)
    · apply Classical.byContradiction
      intro hall
      have hall' : ∀ j : Fin d, a x j = 0 := fun j => Classical.byContradiction fun h => hall ⟨j, h⟩
      have h0 : x = 0 := by
        rw [hspan x hx]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hq0 : coord x j = 0 := by
          have := ha_eq x hx j
          rw [hall' j, Int.cast_zero] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hD_neQ
        simp [hq0]
      exact hne0 x hx h0
    · intro j; have := ha_bd x hx j; dsimp [M]; omega
  have hφ_inj : Set.InjOn φ (A₁ : Set ℝ) := by
    intro x hx y hy heq
    apply Classical.byContradiction
    intro hne
    have habs_ne : |x| ≠ |y| := fun h => hne (hinj hx hy h)
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hadd_ne : x + y ≠ 0 := by
      intro h
      have hxy : x = -y := eq_neg_of_add_eq_zero_left h
      exact habs_ne (by rw [hxy, abs_neg])
    have hψ_sub : ψ x - ψ y ≠ 0 := by
      have : ψ x - ψ y = ∑ j : Fin d, (a x j - a y j) * M ^ j.val := by
        dsimp [ψ]; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
      rw [this]
      apply base_eval_ne_zero hM_pos (fun j => a x j - a y j)
      · apply Classical.byContradiction
        intro hall
        have hall' : ∀ j : Fin d, a x j - a y j = 0 := fun j => Classical.byContradiction fun h => hall ⟨j, h⟩
        apply hsub_ne
        rw [hspan x hx, hspan y hy, ← sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hq : coord x j = coord y j := by
          have h1 := ha_eq x hx j
          have h2 := ha_eq y hy j
          have he : a x j = a y j := sub_eq_zero.mp (hall' j)
          rw [he] at h1
          exact mul_left_cancel₀ hD_neQ (h1.symm.trans h2)
        rw [hq, sub_self]
      · intro j
        have h1 := ha_bd x hx j
        have h2 := ha_bd y hy j
        have := abs_sub (a x j) (a y j)
        dsimp [M]; omega
    have hψ_add : ψ x + ψ y ≠ 0 := by
      have : ψ x + ψ y = ∑ j : Fin d, (a x j + a y j) * M ^ j.val := by
        dsimp [ψ]; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by ring
      rw [this]
      apply base_eval_ne_zero hM_pos (fun j => a x j + a y j)
      · apply Classical.byContradiction
        intro hall
        have hall' : ∀ j : Fin d, a x j + a y j = 0 := fun j => Classical.byContradiction fun h => hall ⟨j, h⟩
        apply hadd_ne
        rw [hspan x hx, hspan y hy, ← sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hq : coord x j = -coord y j := by
          have h1 := ha_eq x hx j
          have h2 := ha_eq y hy j
          have he : a x j = -a y j := eq_neg_of_add_eq_zero_left (hall' j)
          rw [he, Int.cast_neg] at h1
          have h3 : (D : ℚ) * coord x j = (D : ℚ) * (-coord y j) := by
            rw [← h1, mul_neg, ← h2]
          exact mul_left_cancel₀ hD_neQ h3
        rw [hq, Rat.cast_neg, neg_mul, neg_add_cancel]
      · intro j
        have h1 := ha_bd x hx j
        have h2 := ha_bd y hy j
        have := abs_add_le (a x j) (a y j)
        dsimp [M]; omega
    have habs_eq : |ψ x| = |ψ y| := by
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast heq
    rcases abs_eq_abs.mp habs_eq with h | h
    · exact hψ_sub (sub_eq_zero.mpr h)
    · exact hψ_add (by omega)
  refine ⟨φ, hφ_inj, fun x hx => Int.natAbs_pos.mpr (hψ_nz x hx), ?_⟩
  intro B hB hfree S T hS hT hsum
  -- Define ternary indicator c x ∈ {-1, 0, 1} on B
  let c : ℝ → ℤ := fun x => (if x ∈ S then 1 else 0) - (if x ∈ T then 1 else 0)
  have hc_real : ∑ x ∈ B, (c x : ℝ) * x = 0 := by
    have h1 : ∑ x ∈ B, (if x ∈ S then (1 : ℝ) else 0) * x = S.sum id := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hS, id_eq]
    have h2 : ∑ x ∈ B, (if x ∈ T then (1 : ℝ) else 0) * x = T.sum id := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hT, id_eq]
    have h3 : ∑ x ∈ B, (c x : ℝ) * x =
        (∑ x ∈ B, (if x ∈ S then (1 : ℝ) else 0) * x) -
        (∑ x ∈ B, (if x ∈ T then (1 : ℝ) else 0) * x) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      dsimp [c]; split <;> split <;> norm_num
    rw [h3, h1, h2, hsum, sub_self]
  have hc_coord : ∀ j : Fin d, ∑ x ∈ B, (c x : ℚ) * coord x j = 0 := by
    apply hind (fun j => ∑ x ∈ B, (c x : ℚ) * coord x j)
    calc ∑ j : Fin d, ((∑ x ∈ B, (c x : ℚ) * coord x j : ℚ) : ℝ) * e j
        = ∑ j : Fin d, ∑ x ∈ B, (c x : ℝ) * ((coord x j : ℝ) * e j) := by
            refine sum_congr rfl fun j _ => ?_
            push_cast
            rw [sum_mul]
            refine sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ B, (c x : ℝ) * ∑ j : Fin d, (coord x j : ℝ) * e j := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => by rw [mul_sum]
      _ = ∑ x ∈ B, (c x : ℝ) * x := by
            refine sum_congr rfl fun x hx => by rw [← hspan x (hB hx)]
      _ = 0 := hc_real
  have hc_a : ∀ j : Fin d, ∑ x ∈ B, c x * a x j = 0 := by
    intro j
    have hQ : ((∑ x ∈ B, c x * a x j : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ x ∈ B, (c x : ℚ) * (a x j : ℚ)
          = ∑ x ∈ B, (c x : ℚ) * ((D : ℚ) * coord x j) := by
              refine sum_congr rfl fun x hx => by rw [ha_eq x (hB hx) j]
        _ = (D : ℚ) * ∑ x ∈ B, (c x : ℚ) * coord x j := by
              rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hc_coord j, mul_zero]
    exact_mod_cast hQ
  have hc_ψ : ∑ x ∈ B, c x * ψ x = 0 := by
    calc ∑ x ∈ B, c x * ψ x
        = ∑ x ∈ B, ∑ j : Fin d, c x * (a x j * M ^ j.val) := by
            refine sum_congr rfl fun x _ => by dsimp [ψ]; rw [mul_sum]
      _ = ∑ j : Fin d, (∑ x ∈ B, c x * a x j) * M ^ j.val := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ => by rw [sum_mul]; refine sum_congr rfl fun x _ => by ring
      _ = 0 := by refine Finset.sum_eq_zero fun j _ => by rw [hc_a j, zero_mul]
  -- Transfer from ψ to φ = |ψ|.natAbs via signs
  let sgn : ℝ → ℤ := fun x => if 0 ≤ ψ x then 1 else -1
  let d' : ℝ → ℤ := fun x => c x * sgn x
  have hd'_sum : ∑ x ∈ B, d' x * (φ x : ℤ) = 0 := by
    rw [← hc_ψ]
    refine sum_congr rfl fun x _ => ?_
    dsimp [d', sgn, φ]
    split
    · rename_i hge
      have : ((ψ x).natAbs : ℤ) = ψ x := Int.natAbs_of_nonneg hge
      rw [this]; ring
    · rename_i hlt
      have : ((ψ x).natAbs : ℤ) = -ψ x := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hlt)
        omega
      rw [this]; ring
  let P := B.filter (fun x => d' x = 1)
  let Q := B.filter (fun x => d' x = -1)
  have hPQ_sum : (P.image φ).sum id = (Q.image φ).sum id := by
    have hinjB : Set.InjOn φ (B : Set ℝ) := hφ_inj.mono (by exact_mod_cast hB)
    have hP : (((P.image φ).sum id : ℕ) : ℤ) = ∑ x ∈ P, (φ x : ℤ) := by
      rw [sum_image (hinjB.mono (by exact_mod_cast filter_subset _ B))]
      push_cast; rfl
    have hQ : (((Q.image φ).sum id : ℕ) : ℤ) = ∑ x ∈ Q, (φ x : ℤ) := by
      rw [sum_image (hinjB.mono (by exact_mod_cast filter_subset _ B))]
      push_cast; rfl
    have hdiff : (∑ x ∈ P, (φ x : ℤ)) - (∑ x ∈ Q, (φ x : ℤ)) = ∑ x ∈ B, d' x * (φ x : ℤ) := by
      have h1 : ∑ x ∈ P, (φ x : ℤ) = ∑ x ∈ B, if d' x = 1 then (φ x : ℤ) else 0 := by
        simp [P, sum_filter]
      have h2 : ∑ x ∈ Q, (φ x : ℤ) = ∑ x ∈ B, if d' x = -1 then (φ x : ℤ) else 0 := by
        simp [Q, sum_filter]
      rw [h1, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hd_cases : d' x = -1 ∨ d' x = 0 ∨ d' x = 1 := by
        dsimp [d', c, sgn]; split <;> split <;> split <;> decide
      rcases hd_cases with h | h | h <;> simp [h]
    have heqZ : (((P.image φ).sum id : ℕ) : ℤ) = (((Q.image φ).sum id : ℕ) : ℤ) := by
      rw [hP, hQ]; omega
    exact_mod_cast heqZ
  have hPQ_img : P.image φ = Q.image φ :=
    hfree (P.image φ) (Q.image φ) (image_subset_image (filter_subset _ B))
      (image_subset_image (filter_subset _ B)) hPQ_sum
  have hc_zero : ∀ x ∈ B, c x = 0 := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    have hcases : c x = 1 ∨ c x = -1 := by
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [c, hxS, hxT] at hne ⊢
    have hd_nz : d' x = 1 ∨ d' x = -1 := by
      dsimp [d', sgn]; rcases hcases with h | h <;> split <;> simp [h]
    rcases hd_nz with hd1 | hdm1
    · have hmem : φ x ∈ Q.image φ := hPQ_img ▸ mem_image_of_mem φ (mem_filter.mpr ⟨hx, hd1⟩)
      obtain ⟨y, hy, heq⟩ := mem_image.mp hmem
      have hxy : y = x := hφ_inj (hB (mem_filter.mp hy).1) (hB hx) heq
      have := (mem_filter.mp hy).2
      rw [hxy, hd1] at this; omega
    · have hmem : φ x ∈ P.image φ := hPQ_img.symm ▸ mem_image_of_mem φ (mem_filter.mpr ⟨hx, hdm1⟩)
      obtain ⟨y, hy, heq⟩ := mem_image.mp hmem
      have hxy : y = x := hφ_inj (hB (mem_filter.mp hy).1) (hB hx) heq
      have := (mem_filter.mp hy).2
      rw [hxy, hdm1] at this; omega
  ext x
  by_cases hxB : x ∈ B
  · have hcx := hc_zero x hxB
    dsimp [c] at hcx
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT] at hcx ⊢
  · exact ⟨fun h => (hxB (hS h)).elim, fun h => (hxB (hT h)).elim⟩

#print axioms real_abs_extract
#print axioms real_to_pos_nat
end Erdos963
