
import Hobbs.Layers

/-! Splitting a simple cycle at a chord. All indices refer to the cyclic order. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n : ℕ}

/-- Number of forward steps in the cyclic order, in the range 0 to n−1. -/
def gap (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else n + j.val - i.val

variable {i j x y : Fin n}

@[simp] theorem gap_self (i : Fin n) : gap i i = 0 := by simp [gap]
theorem gap_lt (i j : Fin n) : gap i j < n := by unfold gap; split <;> omega
theorem gap_pos (h : i ≠ j) : 0 < gap i j := by unfold gap; split <;> omega

theorem gap_add (h : i ≠ j) : gap i j + gap j i = n := by
  unfold gap
  split_ifs <;> omega

theorem gap_injective (i : Fin n) : Function.Injective (gap i) := by
  intro a b h
  unfold gap at h
  split_ifs at h <;> omega

theorem gap_at_least_two (h : i ≠ j) (hk : j ≠ nxt i) : 2 ≤ gap i j := by
  have a := gap_pos h
  by_contra! f
  apply hk
  apply Fin.ext
  rw [val_nxt]
  unfold gap at a f
  split_ifs at * <;> omega

theorem gap_compl (h : i ≠ j) (x : Fin n) :
    gap j x < gap j i ↔ ¬gap i x < gap i j := by
  unfold gap
  split_ifs <;> omega

theorem gap_concat (h : gap i j ≤ gap i x) : gap i j + gap j x = gap i x := by
  unfold gap at *
  split_ifs at * <;> omega

theorem gap_nxt (h : gap i x + 1 < n) : gap i (nxt x) = gap i x + 1 := by
  unfold gap at *
  rw [val_nxt]
  split_ifs at * <;> omega

def shift (i : Fin n) (t : ℕ) (h : t < n) : Fin n :=
  if e : i.val + t < n then ⟨i.val + t, e⟩ else ⟨i.val + t - n, by omega⟩

@[simp] theorem gap_shift (i : Fin n) (t : ℕ) (h : t < n) : gap i (shift i t h) = t := by
  unfold shift
  split <;> unfold gap <;> simp only <;> split <;> omega

def seg (i j : Fin n) (t : Fin (gap i j + 1)) : Fin n :=
  shift i t.val (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) (gap_lt i j))

@[simp] theorem gap_seg (i j : Fin n) (t : Fin (gap i j + 1)) :
    gap i (seg i j t) = t.val := by simp [seg]

theorem seg_inj (i j : Fin n) : Function.Injective (seg i j) := by
  intro a b h
  have e := congrArg (gap i) h
  simpa [Fin.ext_iff] using e

theorem seg_last (t : Fin (gap i j + 1)) (e : t.val = gap i j) : seg i j t = j := by
  apply gap_injective i
  rw [gap_seg, e]

theorem seg_first (t : Fin (gap i j + 1)) (e : t.val = 0) : seg i j t = i := by
  apply gap_injective i
  rw [gap_seg, e, gap_self]

theorem seg_nxt (t : Fin (gap i j + 1)) (e : t.val < gap i j) :
    seg i j (nxt t) = nxt (seg i j t) := by
  have := gap_lt i j
  apply gap_injective i
  rw [gap_seg, gap_nxt (by rw [gap_seg]; omega), gap_seg, val_nxt, if_pos (by omega)]

def arcSet (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun t => gap i t < gap i j

@[simp] theorem mem_arcSet : x ∈ arcSet i j ↔ gap i x < gap i j := by simp [arcSet]

namespace Ring
variable (Y : Ring G n) (w : V → V → ℕ)

def edge (x : Fin n) : ℕ := w (Y.v x) (Y.v (nxt x))
def arc (i j : Fin n) : ℕ := ∑ x ∈ arcSet i j, Y.edge w x

theorem arc_add (h : i ≠ j) : Y.arc w i j + Y.arc w j i = Y.mass w := by
  have e : arcSet j i = Finset.univ.filter (fun x => ¬gap i x < gap i j) := by
    ext x
    simp [gap_compl h]
  unfold arc
  rw [e]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The chord closing one directed arc creates a simple cycle. -/
def cut (d : 2 ≤ gap i j) (e : G.Adj (Y.v j) (Y.v i)) : Ring G (gap i j + 1) where
  three := by omega
  v t := Y.v (seg i j t)
  inj := Y.inj.comp (seg_inj i j)
  adj t := by
    by_cases h : t.val < gap i j
    · rw [seg_nxt t h]
      exact Y.adj _
    · rw [seg_last t (by omega), seg_first (nxt t) (by rw [val_nxt, if_neg (by omega)])]
      exact e

theorem mass_cut (d : 2 ≤ gap i j) (e : G.Adj (Y.v j) (Y.v i)) :
    (Y.cut d e).mass w = Y.arc w i j + w (Y.v j) (Y.v i) := by
  let l : Fin (gap i j + 1) := ⟨gap i j, by omega⟩
  have early (t : Fin (gap i j + 1)) (ht : t ∈ Finset.univ.erase l) :
      t.val < gap i j := by
    have ne := (Finset.mem_erase.mp ht).1
    exact lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (fun h => ne (Fin.ext h))
  have total :
      (∑ t ∈ Finset.univ.erase l, (Y.cut d e).edge w t) = Y.arc w i j := by
    unfold arc
    refine Finset.sum_bij (fun t _ => seg i j t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_arcSet, gap_seg]
      exact early t ht
    · intro t _ u _ h
      exact seg_inj i j h
    · intro x hx
      have h := mem_arcSet.mp hx
      let t : Fin (gap i j + 1) := ⟨gap i x, by omega⟩
      refine ⟨t, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro eq
        exact h.ne (congrArg Fin.val eq)
      · apply gap_injective i
        rw [gap_seg]
    · intro t ht
      change w (Y.v (seg i j t)) (Y.v (seg i j (nxt t))) = _
      rw [seg_nxt t (early t ht)]
      rfl
  have last : (Y.cut d e).edge w l = w (Y.v j) (Y.v i) := by
    change w (Y.v (seg i j l)) (Y.v (seg i j (nxt l))) = _
    rw [seg_last l rfl, seg_first (nxt l) (by rw [val_nxt, if_neg (by simp [l])])]
  change (∑ t, (Y.cut d e).edge w t) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), total, last]

variable {w}
theorem split_chord (hw : Weights w) (h : Y.Chord w i j) :
    ∃ (a b : ℕ) (A : Ring G a) (B : Ring G b),
      A.mass w + B.mass w = Y.mass w + 2 ∧
      A.mass w < Y.mass w ∧ B.mass w < Y.mass w := by
  obtain ⟨lt, ne, np, adj, one⟩ := h
  have d := gap_at_least_two lt.ne ne
  have r := gap_at_least_two lt.ne' (fun e => np (by rw [e, prv_nxt]))
  let A := Y.cut d adj.symm
  let B := Y.cut r adj
  have sum : A.mass w + B.mass w = Y.mass w + 2 := by
    unfold A B
    rw [mass_cut, mass_cut, hw.symm (Y.v j) (Y.v i), one]
    have := Y.arc_add w lt.ne
    omega
  have := (A.mass_bounds w hw).1
  have := (B.mass_bounds w hw).1
  exact ⟨_, _, A, B, sum, by omega, by omega⟩

end Ring
end Hobbs
