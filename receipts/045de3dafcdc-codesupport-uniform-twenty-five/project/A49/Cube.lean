import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Independent sets in the binary six-cube

Splitting an independent set on a bit produces two independent sets
of suffixes. Their suffixes must be disjoint. Keeping the two parity
counts separately gives very small tables for sizes up to six bits.
-/

namespace A49.Cube
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def addBit (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

def dist (x y : Bits n) : ℕ := ∑ i, if x i = y i then 0 else 1
def wt (x : Bits n) : ℕ := ∑ i, if x i then 1 else 0
def color (x : Bits n) : Bool := decide (wt x % 2 = 1)
def side (n : ℕ) (b : Bool) : Finset (Bits n) := univ.filter fun x => color x = b

def slice (F : Finset (Bits (n+1))) (b : Bool) : Finset (Bits n) :=
  univ.filter fun x => addBit b x ∈ F

@[simp] lemma in_side (b : Bool) (x : Bits n) : x ∈ side n b ↔ color x = b := by
  simp [side]
@[simp] lemma in_slice (F : Finset (Bits (n+1))) (b : Bool) (x : Bits n) :
    x ∈ slice F b ↔ addBit b x ∈ F := by simp [slice]

lemma dist_add (b c : Bool) (x y : Bits n) :
    dist (addBit b x) (addBit c y) = (if b = c then 0 else 1) + dist x y := by
  simp [dist, addBit, Fin.sum_univ_succ]

lemma wt_add (b : Bool) (x : Bits n) :
    wt (addBit b x) = (if b then 1 else 0) + wt x := by
  simp [wt, addBit, Fin.sum_univ_succ]

@[simp] lemma color_zero (x : Bits n) : color (addBit false x) = color x := by
  simp [color, wt_add]

@[simp] lemma color_one (x : Bits n) : color (addBit true x) = !color x := by
  simp only [color, wt_add, if_true]
  by_cases h : wt x % 2 = 1
  · simp [h, show (1 + wt x) % 2 ≠ 1 by omega]
  · simp [h, show (1 + wt x) % 2 = 1 by omega]

lemma card_split (F : Finset (Bits (n+1))) :
    F.card = (slice F false).card + (slice F true).card := by
  let f (x : Bits (n+1)) : ℕ := if x ∈ F then 1 else 0
  have h : F.card = ∑ x, f x := by simp [f]
  rw [h, ← (Fin.consEquiv (n := n) fun _ => Bool).sum_comp f, Fintype.sum_prod_type]
  rw [Fintype.sum_bool, add_comm]
  change (∑ x : Bits n, f (addBit false x)) + (∑ x : Bits n, f (addBit true x)) = _
  simp [f, slice]

lemma card_side (m : ℕ) (b : Bool) : (side (m+1) b).card = 2^m := by
  induction m generalizing b with
  | zero => cases b <;> decide
  | succ m ih =>
    have h0 : slice (side (m+1+1) b) false = side (m+1) b := by ext; simp
    have h1 : slice (side (m+1+1) b) true = side (m+1) (!b) := by
      ext x
      simp only [in_slice, in_side, color_one]
      cases b <;> cases color x <;> decide
    rw [card_split, h0, h1, ih, ih, pow_succ, Nat.mul_two]

def Apart (A B : Finset (Bits n)) : Prop := ∀ x ∈ A, ∀ y ∈ B, dist x y ≠ 1

lemma Apart.slices {A B : Finset (Bits (n+1))} (h : Apart A B) (b : Bool) :
    Apart (slice A b) (slice B b) := by
  intro x hx y hy
  have hv := h _ ((in_slice _ _ _).mp hx) _ ((in_slice _ _ _).mp hy)
  simpa [dist_add] using hv

lemma Apart.cross {A B : Finset (Bits (n+1))} (h : Apart A B) (b : Bool) :
    Disjoint (slice A b) (slice B (!b)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  apply h _ ((in_slice _ _ _).mp hx) _ ((in_slice _ _ _).mp hy)
  rw [dist_add]
  cases b <;> simp [dist]

lemma split_side {F : Finset (Bits (n+1))} {b : Bool} (h : F ⊆ side (n+1) b) :
    slice F false ⊆ side n b ∧ slice F true ⊆ side n (!b) := by
  constructor
  · intro x hx
    simpa using h ((in_slice _ _ _).mp hx)
  · intro x hx
    have hw := h ((in_slice _ _ _).mp hx)
    simp only [in_side, color_one] at hw
    rw [in_side]
    cases b <;> cases he : color x <;> simp_all only [Bool.not_false, Bool.not_true,
      Bool.true_eq_false, Bool.false_eq_true]

def cap (m t : ℕ) : ℕ :=
  let L : List ℕ := match m with
    | 0 => [1, 0]
    | 1 => [2, 0, 0]
    | 2 => [4, 1, 0, 0, 0]
    | 3 => [8, 4, 2, 1, 1, 0, 0, 0, 0]
    | 4 => [16, 11, 8, 6, 5, 5, 3, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0]
    | 5 => [32, 26, 22, 19, 17, 16, 16, 13, 11, 10, 10, 8, 7, 7, 6, 6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
    | _ => []
  L.getD t 0

private def Check (m : ℕ) : Prop :=
  ∀ i j : Fin (2^m + 1),
    min (cap m i) (2^m - j) + min (cap m j) (2^m - i) ≤ cap (m+1) (i.val+j.val)

private instance (m : ℕ) : Decidable (Check m) := by unfold Check; infer_instance

set_option maxHeartbeats 3000000 in
private lemma check_table : ∀ m : Fin 5, Check m := by decide +kernel

lemma bound {m : ℕ} (hm : m ≤ 5) {b : Bool} {A B : Finset (Bits (m+1))}
    (ha : A ⊆ side (m+1) b) (hb : B ⊆ side (m+1) (!b))
    (h : Apart A B) : A.card ≤ cap m B.card := by
  induction m generalizing b with
  | zero =>
    by_cases hh : B.Nonempty
    · obtain ⟨y, hy⟩ := hh
      have he : A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := (in_side _ _).mp (ha hx)
        have hy' := (in_side _ _).mp (hb hy)
        apply h x hx y hy
        have hne : x 0 ≠ y 0 := by
          intro he
          have ex : x = y := funext fun i => by rw [show i = 0 by omega]; exact he
          rw [ex, hy'] at hx'
          cases b <;> contradiction
        simp [dist, hne]
      rw [he, card_empty]; exact Nat.zero_le _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh, card_empty]
      exact (card_le_card ha).trans (le_of_eq ((card_side 0 b).trans (by decide)))
  | succ m ih =>
    obtain ⟨ha0,ha1⟩ := split_side ha
    obtain ⟨hb0,hb1⟩ := split_side hb
    rw [Bool.not_not] at hb1
    have h0 := ih (by omega) ha0 hb0 (h.slices false)
    have h1 := ih (by omega) ha1 (by simpa using hb1) (h.slices true)
    have cross (X Y : Finset (Bits (m+1))) (c : Bool) (hx : X ⊆ side (m+1) c)
        (hy : Y ⊆ side (m+1) c) (hd : Disjoint X Y) : X.card + Y.card ≤ 2^m := by
      rw [← card_union_of_disjoint hd, ← card_side m c]
      exact card_le_card (union_subset hx hy)
    have h01 := cross _ _ _ ha0 hb1 (h.cross false)
    have h10 := cross _ _ _ ha1 hb0 (h.cross true)
    have ht := check_table ⟨m, by omega⟩
      ⟨(slice B false).card, by change _ < 2^m+1; omega⟩
      ⟨(slice B true).card, by change _ < 2^m+1; omega⟩
    rw [card_split A, card_split B]
    exact le_trans (Nat.add_le_add (le_min h0 (Nat.le_sub_of_add_le h01))
      (le_min h1 (Nat.le_sub_of_add_le h10))) ht

private lemma imbalance : ∀ i j : Fin 33, 25 ≤ i.val+j.val →
    i.val ≤ cap 5 j.val → j.val ≤ cap 5 i.val → i.val ≤ 1 ∨ j.val ≤ 1 := by
  decide +kernel

/-- At most one vertex can have the minority parity. -/
theorem majority (F : Finset (Bits 6)) (hF : Apart F F) (hs : 25 ≤ F.card) :
    ∃ b, (F \ side 6 b).card ≤ 1 := by
  let A := F ∩ side 6 false
  let B := F ∩ side 6 true
  have ha : A ⊆ side (5+1) false := inter_subset_right
  have hb : B ⊆ side (5+1) true := inter_subset_right
  have ha' : A.card ≤ 32 := (card_le_card ha).trans (by rw [card_side]; decide)
  have hb' : B.card ≤ 32 := (card_le_card hb).trans (by rw [card_side]; decide)
  have h1 : A = F \ side 6 true := by ext x; simp [A]
  have h2 : B = F \ side 6 false := by ext x; simp [B]
  have hsum : F.card = A.card + B.card := by
    rw [h1, add_comm]
    exact (card_inter_add_card_sdiff F (side 6 true)).symm
  have bound1 := bound (m := 5) (by decide) ha hb
    (fun x hx y hy => hF x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  have bound2 := bound (m := 5) (by decide) hb ha
    (fun x hx y hy => hF x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  rw [hsum] at hs
  rcases imbalance ⟨_,Nat.lt_succ_of_le ha'⟩ ⟨_,Nat.lt_succ_of_le hb'⟩ hs bound1 bound2 with h|h
  · exact ⟨true, h1 ▸ h⟩
  · exact ⟨false, h2 ▸ h⟩

end A49.Cube
