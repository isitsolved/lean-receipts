
import Hobbs.Statement

/-! An indexed representation of simple cycles and a walk substitution lemma. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

def wrap (hn : 0 < n) (i : ℕ) : Fin n :=
  if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩

abbrev nxt (i : Fin n) := wrap i.pos (i.val + 1)
def prv (i : Fin n) : Fin n := if i.val = 0 then ⟨n - 1, by have := i.pos; omega⟩ else ⟨i.val - 1, by omega⟩

theorem val_nxt (i : Fin n) : (nxt i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold nxt wrap
  split <;> rfl
theorem val_prv (i : Fin n) : (prv i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  unfold prv
  split <;> rfl

@[simp] theorem nxt_prv (i : Fin n) : nxt (prv i) = i := by
  apply Fin.ext
  rw [val_nxt, val_prv]
  split_ifs <;> omega

@[simp] theorem prv_nxt (i : Fin n) : prv (nxt i) = i := by
  apply Fin.ext
  rw [val_prv, val_nxt]
  by_cases h : i.val + 1 < n
  · simp [h]
  · rw [if_neg h, if_pos rfl]
    have := i.isLt
    omega

theorem prv_ne_nxt (h : 3 ≤ n) (i : Fin n) : prv i ≠ nxt i := by
  intro e
  have f := congrArg Fin.val e
  unfold prv nxt wrap at f
  split_ifs at f <;> simp only at f <;> omega

structure Ring (G : SimpleGraph V) (n : ℕ) where
  three : 3 ≤ n
  v : Fin n → V
  inj : Function.Injective v
  adj : ∀ i, G.Adj (v i) (v (nxt i))

namespace Ring

theorem back (Y : Ring G n) (i : Fin n) : G.Adj (Y.v i) (Y.v (prv i)) := by
  have h := (Y.adj (prv i)).symm
  rw [nxt_prv] at h
  exact h

theorem card_le [Fintype V] (Y : Ring G n) : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective Y.v Y.inj

def ofWalk {v : V} {w : G.Walk v v} (hw : w.IsCycle) : Ring G w.length where
  three := hw.three_le_length
  v i := w.getVert i.val
  inj := by
    intro i j h
    apply Fin.ext
    exact hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
  adj i := by
    have a := w.adj_getVert_succ i.isLt
    unfold nxt wrap
    split
    · exact a
    · rw [w.getVert_of_length_le (show w.length ≤ i.val + 1 by omega)] at a
      simpa using a

end Ring

private theorem simple_of_support {v : V} (w : G.Walk v v)
    (hd : w.support.dropLast.Nodup) (hl : 3 ≤ w.length) : w.IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hl⟩
  have nz : ¬w.Nil := by
    intro h
    have := h.length_eq_zero
    omega
  rw [w.support_tail_of_not_nil nz]
  exact w.tail_support_perm_dropLast_support.nodup_iff.mpr hd

private theorem prefix_walk (hn : 0 < n) (v : Fin n → V)
    (p : ∀ i, G.Walk (v i) (v (nxt i)))
    (nd : ∀ i, (p i).support.dropLast.Nodup)
    (disj : ∀ i j, i ≠ j → ∀ x ∈ (p i).support.dropLast, x ∉ (p j).support.dropLast)
    (k : ℕ) (hk : k ≤ n) :
    ∃ w : G.Walk (v (wrap hn 0)) (v (wrap hn k)),
      w.support.dropLast.Nodup ∧
      (∀ x ∈ w.support.dropLast, ∃ i : Fin n, i.val < k ∧ x ∈ (p i).support.dropLast) ∧
      w.length = ∑ i : Fin n with i.val < k, (p i).length := by
  induction k with
  | zero => exact ⟨.nil, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hmem, hwlen⟩ := ih (by omega)
    let j : Fin n := ⟨k, hk⟩
    have e : wrap hn k = j := dif_pos (show k < n from hk)
    let w' := w.copy rfl (congrArg v e)
    have supp : (w'.append (p j)).support.dropLast =
        w.support.dropLast ++ (p j).support.dropLast := by
      rw [Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil (p j).support_ne_nil]
      simp [w']
    refine ⟨w'.append (p j), ?_, ?_, ?_⟩
    · rw [supp, List.nodup_append']
      refine ⟨hw, nd j, ?_⟩
      intro x hx hy
      obtain ⟨i, hi, hxi⟩ := hmem x hx
      exact disj i j (fun e => (Nat.ne_of_lt hi) (congrArg Fin.val e)) x hxi hy
    · rw [supp]
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨i, hi, hxi⟩ := hmem x h
        exact ⟨i, by omega, hxi⟩
      · exact ⟨j, Nat.lt_succ_self k, h⟩
    · have step :
          (Finset.univ.filter (fun i : Fin n => i.val < k + 1)) =
          insert j (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp [Fin.ext_iff, j]
        omega
      rw [Walk.length_append, Walk.length_copy, hwlen, step, Finset.sum_insert (by simp [j])]
      exact Nat.add_comm _ _

/-- Individual walks need only be simple up to their final vertex. The final vertex
of a block is identified with the initial vertex of the next block. -/
theorem cycle_of_blocks (hn : 0 < n) (v : Fin n → V)
    (p : ∀ i, G.Walk (v i) (v (nxt i)))
    (nd : ∀ i, (p i).support.dropLast.Nodup)
    (disj : ∀ i j, i ≠ j → ∀ x ∈ (p i).support.dropLast, x ∉ (p j).support.dropLast)
    (hl : 3 ≤ ∑ i : Fin n, (p i).length) :
    HasLength G (∑ i : Fin n, (p i).length) := by
  obtain ⟨w, hw, _, hlen⟩ := prefix_walk hn v p nd disj n le_rfl
  have e : wrap hn n = wrap hn 0 := by simp [wrap, hn]
  let c := w.copy rfl (congrArg v e)
  have s : c.length = ∑ i : Fin n, (p i).length := by
    simpa [c] using hlen
  refine ⟨_, c, simple_of_support c ?_ (s.symm ▸ hl), s⟩
  simpa [c] using hw

theorem Ring.hasLength (Y : Ring G n) : HasLength G n := by
  have h := Y.three
  have e : (∑ i, (Walk.cons (Y.adj i) .nil).length) = n := by simp
  rw [← e]
  exact cycle_of_blocks (by omega) Y.v (fun i => .cons (Y.adj i) .nil)
    (by simp) (by
      intro i j hij x hxi hxj
      simp at hxi hxj
      exact hij (Y.inj (hxi.symm.trans hxj))) (by omega)

theorem hasLength_iff_ring : HasLength G n ↔ Nonempty (Ring G n) := by
  constructor
  · rintro ⟨v, w, hw, rfl⟩
    exact ⟨Ring.ofWalk hw⟩
  · rintro ⟨Y⟩
    exact Y.hasLength

end Hobbs
