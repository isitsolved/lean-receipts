import A49.Cube
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two weighted bounds for sets in the seven-cube

An edge constraint on nonnegative vertex weights transfers every linear
inequality for independent sets to these weights. The proof below uses
induction on a finite set of thresholds.
-/

namespace A49.Cube
open Finset

def cap7 (t : ℕ) : ℕ :=
  let L : List ℕ := [64, 57, 52, 48, 45, 43, 42, 42, 38, 35, 33, 32, 32, 29, 27, 26, 26,
    24, 23, 23, 22, 22, 22, 19, 17, 16, 16, 14, 13, 13, 12, 12, 12, 10, 9, 9, 8, 8, 8,
    7, 7, 7, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  L.getD t 0

set_option maxHeartbeats 6000000 in
private lemma check7 : ∀ i j : Fin 33,
    min (cap 5 i) (32 - j) + min (cap 5 j) (32 - i) ≤ cap7 (i.val+j.val) := by
  decide +kernel

lemma bound7 {b : Bool} {A B : Finset (Bits 7)}
    (ha : A ⊆ side 7 b) (hb : B ⊆ side 7 (!b)) (h : Apart A B) :
    A.card ≤ cap7 B.card := by
  obtain ⟨ha0,ha1⟩ := split_side ha
  obtain ⟨hb0,hb1⟩ := split_side hb
  rw [Bool.not_not] at hb1
  have h0 := bound (m := 5) (by decide) ha0 hb0 (h.slices false)
  have h1 := bound (m := 5) (by decide) ha1 (by simpa using hb1) (h.slices true)
  have cross (X Y : Finset (Bits 6)) (c : Bool) (hx : X ⊆ side 6 c)
      (hy : Y ⊆ side 6 c) (hd : Disjoint X Y) : X.card + Y.card ≤ 32 := by
    rw [← card_union_of_disjoint hd, show 32 = (side 6 c).card from (card_side 5 c).symm]
    exact card_le_card (union_subset hx hy)
  have h01 := cross _ _ _ ha0 hb1 (h.cross false)
  have h10 := cross _ _ _ ha1 hb0 (h.cross true)
  have ht := check7 ⟨(slice B false).card, by omega⟩ ⟨(slice B true).card, by omega⟩
  rw [card_split A, card_split B]
  exact le_trans (Nat.add_le_add (le_min h0 (Nat.le_sub_of_add_le h01))
    (le_min h1 (Nat.le_sub_of_add_le h10))) ht

def rate (t : ℕ) : ℕ := if t ≤ 16 then 0 else 40

set_option maxHeartbeats 6000000 in
private lemma checks : ∀ t a : Fin 36, a.val ≤ t.val →
    (35 + rate t) * a.val + rate t * min (70 - t.val) (cap7 a) ≤
      35 * t.val + 44 * rate t ∧
    (35 + rate t) * a.val + (42 + rate t) * min (70 - t.val) (cap7 a) + 47 * t.val ≤
      3059 + 56 * rate t := by
  decide +kernel

lemma two_tests (a b t : ℕ) (ht : t ≤ 35) (ha : a ≤ t)
    (hb : b + t ≤ 70) (hc : b ≤ cap7 a) :
    (35 + rate t) * a + rate t * b ≤ 35 * t + 44 * rate t ∧
    (35 + rate t) * a + (42 + rate t) * b + 47 * t ≤ 3059 + 56 * rate t := by
  obtain ⟨h1, h2⟩ := checks ⟨t, by omega⟩ ⟨a, by omega⟩ ha
  have h : b ≤ min (70 - t) (cap7 a) := le_min (by omega) hc
  exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) h1,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _) h2⟩

variable {ι : Type*} [DecidableEq ι]

/-- Finite layer cake with signed coefficients. -/
lemma thresholds (q f : ι → ℝ) (s : Finset ι) (r B : ℝ)
    (hr : 0 ≤ r) (h : ∀ x ∈ s, 0 ≤ q x ∧ q x ≤ r)
    (hb : ∀ u : ℝ, 0 ≤ u → u < r → (∑ x ∈ s, if u < q x then f x else 0) ≤ B) :
    (∑ x ∈ s, q x * f x) ≤ r * B := by
  induction s using Finset.strongInductionOn generalizing r B with
  | _ s ih =>
    have hpos (v : ℝ) (hv : 0 ≤ v) (hvm : ∀ x ∈ s, q x ≤ v) : v * B ≤ r * B ∨ r ≤ v := by
      by_cases he : r ≤ v
      · exact .inr he
      have ht := hb v hv (lt_of_not_ge he)
      have hs : (∑ x ∈ s, if v < q x then f x else 0) = 0 :=
        sum_eq_zero fun x hx => if_neg (not_lt.mpr (hvm _ hx))
      rw [hs] at ht
      exact .inl (mul_le_mul_of_nonneg_right (le_of_not_ge he) ht)
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hm⟩ := s.exists_max_image q hs
      have hx0 := (h x hx).1
      have hsub : s.erase x ⊂ s := erase_ssubset hx
      have hrec := ih _ hsub (q x) (B - f x) hx0
        (fun y hy => ⟨(h y (mem_of_mem_erase hy)).1, hm _ (mem_of_mem_erase hy)⟩)
        (by
          intro u hu hu'
          have hsum := hb _ hu (lt_of_lt_of_le hu' (h x hx).2)
          rw [← add_sum_erase _ _ hx, if_pos hu'] at hsum
          linarith)
      have hmul : q x * B ≤ r * B := by
        rcases hpos (q x) hx0 hm with hp|hp
        · exact hp
        · rw [le_antisymm hp (h x hx).2]
      rw [← add_sum_erase _ _ hx]
      linarith
    · have he := not_nonempty_iff_eq_empty.mp hs
      subst s
      rw [sum_empty]
      rcases hpos 0 le_rfl (by simp) with hp|hp
      · simpa using hp
      · rw [le_antisymm hp hr, zero_mul]

end A49.Cube

noncomputable section
namespace A49.Cube
open Finset

variable {O E : Finset (Bits 7)} {b : Bool}

lemma weighted_bound (ho : O ⊆ side 7 (!b)) (he : E ⊆ side 7 b)
    (v : Bits 7 → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    (hx : ∀ x ∈ E, ∀ y ∈ O, dist x y = 1 → v x + v y ≤ 1)
    (c d L : ℝ)
    (hb : ∀ A ⊆ E, ∀ B ⊆ O, Apart A B → c * B.card + d * A.card ≤ L) :
    c * (∑ x ∈ O, v x) + d * (∑ x ∈ E, v x) ≤ L := by
  have hd : Disjoint O E := by
    rw [disjoint_left]
    intro x hx hy
    have h1 := (in_side _ _).mp (ho hx)
    have h2 := (in_side _ _).mp (he hy)
    cases b <;> simp_all only [Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Bool.false_eq_true]
  let q (x : Bits 7) := if x ∈ O then v x else 1 - v x
  let f (x : Bits 7) := if x ∈ O then c else -d
  have hq (x) (_ : x ∈ O ∪ E) : 0 ≤ q x ∧ q x ≤ 1 := by
    obtain ⟨h1,h2⟩ := hv x
    unfold q
    split <;> constructor <;> linarith
  have hO (x) (h : x ∈ O) : q x = v x ∧ f x = c := by simp [q, f, h]
  have hE (x) (h : x ∈ E) : q x = 1 - v x ∧ f x = -d := by
    have hh : x ∉ O := fun h' => disjoint_left.mp hd h' h
    simp [q, f, hh]
  have hsum : (∑ x ∈ O ∪ E, q x * f x) =
      c * (∑ x ∈ O, v x) + d * (∑ x ∈ E, v x) - d * E.card := by
    rw [sum_union hd]
    have h1 : (∑ x ∈ O, q x * f x) = (∑ x ∈ O, v x * c) :=
      sum_congr rfl fun x hx => by rw [(hO x hx).1, (hO x hx).2]
    have h2 : (∑ x ∈ E, q x * f x) = (∑ x ∈ E, (v x * d - d)) :=
      sum_congr rfl fun x hx => by rw [(hE x hx).1, (hE x hx).2]; ring
    rw [h1,h2, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_const, nsmul_eq_mul]
    ring
  have ht : ∀ u : ℝ, 0 ≤ u → u < 1 →
      (∑ x ∈ O ∪ E, if u < q x then f x else 0) ≤ L - d * E.card := by
    intro u hu hu'
    let A := E.filter fun x => 1 - v x ≤ u
    let B := O.filter fun x => u < v x
    have hA : Apart A B := by
      intro x hx' y hy hh
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx'
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      linarith [hx _ hx1 _ hy1 hh]
    have hh := hb A (filter_subset _ _) B (filter_subset _ _) hA
    have h1 : (∑ x ∈ O, if u < q x then f x else 0) = (B.card : ℝ) * c := by
      calc
        _ = ∑ x ∈ O, if u < v x then c else 0 :=
          sum_congr rfl fun x hx => by rw [(hO x hx).1, (hO x hx).2]
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ E, if u < q x then f x else 0) = (A.card : ℝ) * d - E.card * d := by
      calc
        _ = ∑ x ∈ E, ((if 1 - v x ≤ u then d else 0) - d) := by
          refine sum_congr rfl fun x hx => ?_
          rw [(hE x hx).1, (hE x hx).2]
          by_cases hs : 1 - v x ≤ u
          · simp [hs, not_lt.mpr hs]
          · simp [hs, lt_of_not_ge hs]
        _ = _ := by
          rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    rw [sum_union hd, h1, h2]
    linarith
  have hr := thresholds q f _ 1 (L - d * E.card) zero_le_one hq ht
  rw [hsum, one_mul] at hr
  linarith

/-- The estimate after the two threshold rounds, before taking any code
conditions into account. -/
theorem charge_bound (ho : O ⊆ side 7 (!b)) (he : E ⊆ side 7 b)
    (hcard : E.card + O.card ≤ 70) (hsmall : O.card ≤ 35)
    (p : Bits 7 → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hx : ∀ x y, dist x y = 1 → p x + p y ≤ 1)
    (hs : (∑ x ∈ O, p x) + (∑ x ∈ E, p x) = 50) :
    E.card + 7 * (O.card : ℝ) + 21 * (∑ x ∈ E, min 1 (2*p x)) +
      35 * (∑ x ∈ O, p x) < 1600 := by
  let r : ℝ := rate O.card
  let g (x : Bits 7) := min 1 (2*p x)
  let f (x : Bits 7) := 2*p x - g x
  have fg (x) : (0 ≤ f x ∧ f x ≤ 1) ∧ (0 ≤ g x ∧ g x ≤ 1) := by
    obtain ⟨h1,h2⟩ := hp x
    simp only [f,g,min_def]
    split <;> constructor <;> constructor <;> linarith
  have cross (x y) (h : dist x y = 1) : f x + g y ≤ 1 ∧ g x + f y ≤ 1 := by
    have h1 := hx _ _ h
    have h2 := (fg x).2.2
    have h3 := (fg y).2.2
    have h4 : g x ≤ 2 * p x := min_le_right _ _
    have h5 : g y ≤ 2 * p y := min_le_right _ _
    have case1 : f x = 0 ∨ f x = 2*p x - 1 := by unfold f g; rw [min_def]; split <;> simp
    have case2 : f y = 0 ∨ f y = 2*p y - 1 := by unfold f g; rw [min_def]; split <;> simp
    constructor
    · rcases case1 with h|h <;> linarith
    · rcases case2 with h|h <;> linarith
  have ht (A) (ha : A ⊆ E) (B) (hb : B ⊆ O) (hab : Apart A B) :=
    two_tests B.card A.card O.card hsmall (card_le_card hb)
      ((Nat.add_le_add_right (card_le_card ha) _).trans hcard)
      (bound7 (Subset.trans ha he) (Subset.trans hb ho) hab)
  have apply_both (u v : Bits 7 → ℝ)
      (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
      (huv : ∀ x y, dist x y = 1 → v x + u y ≤ 1)
      (d L : ℝ)
      (hl : ∀ A ⊆ E, ∀ B ⊆ O, Apart A B → (35+r) * B.card + d * A.card ≤ L) :
      (35+r) * (∑ x ∈ O, u x) + d * (∑ x ∈ E, v x) ≤ L := by
    let w (x : Bits 7) := if color x = b then v x else u x
    have hw (x) : 0 ≤ w x ∧ w x ≤ 1 := by unfold w; split; exact hv x; exact hu x
    have wo (x) (h : x ∈ O) : w x = u x := by
      simp [w, (in_side _ _).mp (ho h)]
    have we (x) (h : x ∈ E) : w x = v x := by simp [w, (in_side _ _).mp (he h)]
    have hew (x) (h : x ∈ E) (y) (k : y ∈ O) (h' : dist x y = 1) :
        w x + w y ≤ 1 := by rw [we _ h, wo _ k]; exact huv x y h'
    have hr := weighted_bound ho he w hw hew (35+r) d L hl
    rwa [sum_congr (rfl : O = O) wo, sum_congr (rfl : E = E) we] at hr
  have h1 := apply_both g f (fun x => (fg x).2) (fun x => (fg x).1)
    (fun x y h => (cross x y h).1) r (35 * O.card + 44 * r)
    (by intro A ha B hb hab; unfold r; exact_mod_cast (ht A ha B hb hab).1)
  have h2 := apply_both f g (fun x => (fg x).1) (fun x => (fg x).2)
    (fun x y h => (cross x y h).2) (42+r) (3059 + 56*r - 47 * O.card)
    (by
      intro A ha B hb hab
      apply le_sub_iff_add_le.mpr
      unfold r; exact_mod_cast (ht A ha B hb hab).2)
  simp only [f, sum_sub_distrib, ← mul_sum] at h1 h2
  have h3 : (E.card : ℝ) + O.card ≤ 70 := by exact_mod_cast hcard
  change (E.card : ℝ) + _ + 21 * (∑ x ∈ E, g x) + _ < 1600
  linarith only [h1, h2, h3, congrArg (fun z : ℝ => r * z) hs]

end A49.Cube
end
