import A49.Cube
import A49.Radius

/-!
# Distance counts and signs for the diagonal witnesses
-/
noncomputable section
namespace A49.Cube
open Finset
variable {n : ℕ}

lemma dist_symm (x y : Bits n) : dist x y = dist y x :=
  sum_congr rfl fun i _ => by cases x i <;> cases y i <;> decide

lemma dist_le (x y : Bits n) : dist x y ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split <;> decide
    _ = n := by simp

lemma dist_one (x y : Bits (n+1)) (h : dist x y = 1) :
    ∃ i : Fin (n+1), x i ≠ y i ∧ i.removeNth x = i.removeNth y := by
  let T := univ.filter fun i => x i ≠ y i
  have he : T.card = 1 := by
    simpa [T, dist, Finset.card_filter, ite_not] using h
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have hu (j) : x j ≠ y j ↔ j = i := by
    have hh : j ∈ T ↔ x j ≠ y j := by simp [T]
    rw [← hh,hi,mem_singleton]
  refine ⟨i,(hu i).mpr rfl,?_⟩
  funext j
  exact of_not_not fun hn => i.succAbove_ne j ((hu _).mp hn)

lemma dist_parity (x y : Bits n) :
    color x = color y ↔ dist x y % 2 = 0 := by
  induction n with
  | zero => simp [dist, color, wt]
  | succ n ih =>
    obtain ⟨a,u,rfl⟩ : ∃ a, ∃ u : Bits n, x = addBit a u := ⟨x 0, Fin.tail x, by simp [addBit]⟩
    obtain ⟨b,v,rfl⟩ : ∃ b, ∃ v : Bits n, y = addBit b v := ⟨y 0, Fin.tail y, by simp [addBit]⟩
    have ht := ih u v
    cases a <;> cases b <;> simp only [color_zero,color_one,dist_add, if_true,
      Bool.false_eq_true,Bool.true_eq_false,if_false, Nat.zero_add]
    all_goals cases hx : color u <;> cases hy : color v <;>
      simp [hx,hy] at ht ⊢ <;> omega

def layer (x : Bits n) (k : ℕ) : Finset (Bits n) :=
  univ.filter fun y => dist x y = k

@[simp] lemma mem_layer (x y : Bits n) (k : ℕ) : y ∈ layer x k ↔ dist x y = k := by
  simp [layer]

lemma layer_count (x : Bits n) (k : ℕ) : (layer x k).card = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [layer,dist]
  | succ n ih =>
    let y := Fin.tail x
    have he : x = addBit (x 0) y := by simp [addBit,y]
    have hslice (b : Bool) : slice (layer x k) b =
        if x 0 = b then layer y k else
          if k = 0 then ∅ else layer y (k-1) := by
      ext u
      rw [in_slice,mem_layer,show dist x (addBit b u) = dist (addBit (x 0) y) (addBit b u)
        from congrArg (fun z => dist z (addBit b u)) he,dist_add]
      by_cases hb : x 0 = b <;> cases k <;> simp [hb]
      omega
    rw [card_split,hslice,hslice]
    cases x 0 <;> cases k <;> simp [ih, Nat.choose_succ_succ, Nat.add_comm]

lemma count_on_side (x : Bits n) (k : ℕ) (b : Bool) :
    ((side n b).filter fun y => dist y x = k).card =
      if (b = color x ↔ k % 2 = 0) then n.choose k else 0 := by
  by_cases h : b = color x ↔ k % 2 = 0
  · rw [if_pos h, ← layer_count x]
    congr 1
    ext y
    rw [mem_filter,in_side,mem_layer,dist_symm x]
    exact ⟨fun t => t.2,fun e => by
      have hh := dist_parity y x
      rw [e] at hh
      have hs : color y = b := by
        cases hy : color y <;> cases hx : color x <;> cases b <;>
          simp [hx,hy] at h hh ⊢ <;> omega
      exact ⟨hs,e⟩⟩
  · rw [if_neg h, card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun y hy => by
      obtain ⟨h1,h2⟩ := mem_filter.mp hy
      have hh := dist_parity y x
      rw [(in_side _ _).mp h1,h2] at hh
      exact h hh

lemma score_dist (z x : Bits 7) :
    score (fun i => signBit (z i)) x = 8 - 2*(dist z x : ℝ) := by
  have hu (u v : Bool) : signBit u * signBit v = 1 - 2 * (↑(if u = v then 0 else 1 : ℕ) : ℝ) := by
    cases u <;> cases v <;> norm_num [signBit]
  simp only [score, hu, sum_sub_distrib, ← mul_sum, dist, Nat.cast_sum, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end A49.Cube
end
