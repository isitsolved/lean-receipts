import CubeSpectrum
import Mathlib.Tactic.IntervalCases

namespace LowCube
open CubeSpectrum
noncomputable section

def D (n j : ℕ) (u : ℝ) : ℝ :=
  (Nat.choose (n-j) 2 : ℝ)*(1-u)^2 +
  ((j*(n-j) : ℕ) : ℝ)*((1-u)*(1+u)) + (Nat.choose j 2 : ℝ)*(1+u)^2

def K (n : ℕ) (u : ℝ) (j : ℕ) := 1 / D n j u

namespace Dim2
private def P (u : ℝ) := D 2 0 u * D 2 1 u * D 2 2 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 2 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 2 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 2 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 2 0 f 0 = (1:ℝ)*f 0 + (2:ℝ)*f 1 + (1:ℝ)*f 2 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 0 (K 2 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 0 (K 2 u) 0 = u^0*(1-u)^1*(4*u^0*(1-u)^1 + 8*u^1*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 1 1 f 0 = (1:ℝ)*f 0 + (-1:ℝ)*f 2 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 1 (K 2 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 1 (K 2 u) 0 = u^1*(1-u)^1*(4*u^0*(1-u)^1 + 8*u^1*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 0 2 f 0 = (1:ℝ)*f 0 + (-2:ℝ)*f 1 + (1:ℝ)*f 2 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 2 (K 2 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 2 (K 2 u) 0 = u^2*(1-u)^1*(4*u^0*(1-u)^1 + 8*u^1*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 2) : 0 < eigen 2 (K 2 u) s := by
  have := weight_le 2 s
  have h : weight 2 s = 0 ∨ weight 2 s = 1 ∨ weight 2 s = 2 := by omega
  rcases h with h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
end Dim2

namespace Dim3
private def P (u : ℝ) := D 3 0 u * D 3 1 u * D 3 2 u * D 3 3 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 3 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 3 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 3 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 3 3 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi)) (d3 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 3 0 f 0 = (1:ℝ)*f 0 + (3:ℝ)*f 1 + (3:ℝ)*f 2 + (1:ℝ)*f 3 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 0 (K 3 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 3 0 (K 3 u) 0 = u^0*(1-u)^1*(216*u^0*(1-u)^5 + 1296*u^1*(1-u)^4 + 2856*u^2*(1-u)^3 + 2784*u^3*(1-u)^2 + 1152*u^4*(1-u)^1 + 192*u^5*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 2 1 f 0 = (1:ℝ)*f 0 + (1:ℝ)*f 1 + (-1:ℝ)*f 2 + (-1:ℝ)*f 3 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 1 (K 3 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 1 (K 3 u) 0 = u^1*(1-u)^1*(144*u^0*(1-u)^3 + 576*u^1*(1-u)^2 + 672*u^2*(1-u)^1 + 192*u^3*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 1 2 f 0 = (1:ℝ)*f 0 + (-1:ℝ)*f 1 + (-1:ℝ)*f 2 + (1:ℝ)*f 3 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 2 (K 3 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 2 (K 3 u) 0 = u^2*(1-u)^1*(120*u^0*(1-u)^3 + 480*u^1*(1-u)^2 + 576*u^2*(1-u)^1 + 192*u^3*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin3 (f : ℕ → ℝ) : layer 0 3 f 0 = (1:ℝ)*f 0 + (-3:ℝ)*f 1 + (3:ℝ)*f 2 + (-1:ℝ)*f 3 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 3 (K 3 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 3 (K 3 u) 0 = u^3*(1-u)^1*(96*u^0*(1-u)^1 + 192*u^1*(1-u)^0) := by
    rw [lin3]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 3) : 0 < eigen 3 (K 3 u) s := by
  have := weight_le 3 s
  have h : weight 3 s = 0 ∨ weight 3 s = 1 ∨ weight 3 s = 2 ∨ weight 3 s = 3 := by omega
  rcases h with h|h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
  · rw [eigen,h]; exact pos3 lo hi
end Dim3

namespace Dim4
private def P (u : ℝ) := D 4 0 u * D 4 1 u * D 4 2 u * D 4 3 u * D 4 4 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 4 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 4 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 4 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 4 3 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 4 4 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi)) (d3 lo hi)) (d4 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 4 0 f 0 = (1:ℝ)*f 0 + (4:ℝ)*f 1 + (6:ℝ)*f 2 + (4:ℝ)*f 3 + (1:ℝ)*f 4 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 4 0 (K 4 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 4 0 (K 4 u) 0 = u^0*(1-u)^1*(20736*u^0*(1-u)^5 + 124416*u^1*(1-u)^4 + 262656*u^2*(1-u)^3 + 221184*u^3*(1-u)^2 + 58752*u^4*(1-u)^1 + 6912*u^5*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 3 1 f 0 = (1:ℝ)*f 0 + (2:ℝ)*f 1 + (-2:ℝ)*f 3 + (-1:ℝ)*f 4 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 1 (K 4 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 3 1 (K 4 u) 0 = u^1*(1-u)^1*(10368*u^0*(1-u)^5 + 62208*u^1*(1-u)^4 + 136512*u^2*(1-u)^3 + 131328*u^3*(1-u)^2 + 51840*u^4*(1-u)^1 + 6912*u^5*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 2 2 f 0 = (1:ℝ)*f 0 + (-2:ℝ)*f 2 + (1:ℝ)*f 4 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 2 (K 4 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 2 (K 4 u) 0 = u^2*(1-u)^1*(6912*u^0*(1-u)^3 + 27648*u^1*(1-u)^2 + 31104*u^2*(1-u)^1 + 6912*u^3*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin3 (f : ℕ → ℝ) : layer 1 3 f 0 = (1:ℝ)*f 0 + (-2:ℝ)*f 1 + (2:ℝ)*f 3 + (-1:ℝ)*f 4 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 3 (K 4 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 3 (K 4 u) 0 = u^3*(1-u)^1*(5184*u^0*(1-u)^3 + 20736*u^1*(1-u)^2 + 24192*u^2*(1-u)^1 + 6912*u^3*(1-u)^0) := by
    rw [lin3]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin4 (f : ℕ → ℝ) : layer 0 4 f 0 = (1:ℝ)*f 0 + (-4:ℝ)*f 1 + (6:ℝ)*f 2 + (-4:ℝ)*f 3 + (1:ℝ)*f 4 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 4 (K 4 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 4 (K 4 u) 0 = u^4*(1-u)^1*(3456*u^0*(1-u)^1 + 6912*u^1*(1-u)^0) := by
    rw [lin4]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 4) : 0 < eigen 4 (K 4 u) s := by
  have := weight_le 4 s
  have h : weight 4 s = 0 ∨ weight 4 s = 1 ∨ weight 4 s = 2 ∨ weight 4 s = 3 ∨ weight 4 s = 4 := by omega
  rcases h with h|h|h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
  · rw [eigen,h]; exact pos3 lo hi
  · rw [eigen,h]; exact pos4 lo hi
end Dim4

namespace Dim5
private def P (u : ℝ) := D 5 0 u * D 5 1 u * D 5 2 u * D 5 3 u * D 5 4 u * D 5 5 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 3 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 4 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 5 5 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi)) (d3 lo hi)) (d4 lo hi)) (d5 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 5 0 f 0 = (1:ℝ)*f 0 + (5:ℝ)*f 1 + (10:ℝ)*f 2 + (10:ℝ)*f 3 + (5:ℝ)*f 4 + (1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 5 0 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 5 0 (K 5 u) 0 = u^0*(1-u)^1*(3200000*u^0*(1-u)^9 + 32000000*u^1*(1-u)^8 + 135040000*u^2*(1-u)^7 + 312320000*u^3*(1-u)^6 + 430036480*u^4*(1-u)^5 + 358138880*u^5*(1-u)^4 + 174970880*u^6*(1-u)^3 + 46264320*u^7*(1-u)^2 + 5836800*u^8*(1-u)^1 + 368640*u^9*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 4 1 f 0 = (1:ℝ)*f 0 + (3:ℝ)*f 1 + (2:ℝ)*f 2 + (-2:ℝ)*f 3 + (-3:ℝ)*f 4 + (-1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 4 1 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 4 1 (K 5 u) 0 = u^1*(1-u)^1*(1280000*u^0*(1-u)^7 + 10240000*u^1*(1-u)^6 + 32870400*u^2*(1-u)^5 + 53862400*u^3*(1-u)^4 + 47375360*u^4*(1-u)^3 + 21565440*u^5*(1-u)^2 + 4546560*u^6*(1-u)^1 + 368640*u^7*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 3 2 f 0 = (1:ℝ)*f 0 + (1:ℝ)*f 1 + (-2:ℝ)*f 2 + (-2:ℝ)*f 3 + (1:ℝ)*f 4 + (1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 2 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 3 2 (K 5 u) 0 = u^2*(1-u)^1*(704000*u^0*(1-u)^7 + 5632000*u^1*(1-u)^6 + 18362880*u^2*(1-u)^5 + 31329280*u^3*(1-u)^4 + 29818880*u^4*(1-u)^3 + 15544320*u^5*(1-u)^2 + 3993600*u^6*(1-u)^1 + 368640*u^7*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin3 (f : ℕ → ℝ) : layer 2 3 f 0 = (1:ℝ)*f 0 + (-1:ℝ)*f 1 + (-2:ℝ)*f 2 + (2:ℝ)*f 3 + (1:ℝ)*f 4 + (-1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 3 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 3 (K 5 u) 0 = u^3*(1-u)^1*(460800*u^0*(1-u)^5 + 2764800*u^1*(1-u)^4 + 6159360*u^2*(1-u)^3 + 6205440*u^3*(1-u)^2 + 2703360*u^4*(1-u)^1 + 368640*u^5*(1-u)^0) := by
    rw [lin3]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin4 (f : ℕ → ℝ) : layer 1 4 f 0 = (1:ℝ)*f 0 + (-3:ℝ)*f 1 + (2:ℝ)*f 2 + (2:ℝ)*f 3 + (-3:ℝ)*f 4 + (1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 4 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 4 (K 5 u) 0 = u^4*(1-u)^1*(314880*u^0*(1-u)^5 + 1889280*u^1*(1-u)^4 + 4270080*u^2*(1-u)^3 + 4485120*u^3*(1-u)^2 + 2150400*u^4*(1-u)^1 + 368640*u^5*(1-u)^0) := by
    rw [lin4]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin5 (f : ℕ → ℝ) : layer 0 5 f 0 = (1:ℝ)*f 0 + (-5:ℝ)*f 1 + (10:ℝ)*f 2 + (-10:ℝ)*f 3 + (5:ℝ)*f 4 + (-1:ℝ)*f 5 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 5 (K 5 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 5 (K 5 u) 0 = u^5*(1-u)^1*(168960*u^0*(1-u)^3 + 675840*u^1*(1-u)^2 + 860160*u^2*(1-u)^1 + 368640*u^3*(1-u)^0) := by
    rw [lin5]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 5) : 0 < eigen 5 (K 5 u) s := by
  have := weight_le 5 s
  have h : weight 5 s = 0 ∨ weight 5 s = 1 ∨ weight 5 s = 2 ∨ weight 5 s = 3 ∨ weight 5 s = 4 ∨ weight 5 s = 5 := by omega
  rcases h with h|h|h|h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
  · rw [eigen,h]; exact pos3 lo hi
  · rw [eigen,h]; exact pos4 lo hi
  · rw [eigen,h]; exact pos5 lo hi
end Dim5

namespace Dim6
private def P (u : ℝ) := D 6 0 u * D 6 1 u * D 6 2 u * D 6 3 u * D 6 4 u * D 6 5 u * D 6 6 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 3 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 4 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 5 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d6 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 6 6 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi)) (d3 lo hi)) (d4 lo hi)) (d5 lo hi)) (d6 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 6 0 f 0 = (1:ℝ)*f 0 + (6:ℝ)*f 1 + (15:ℝ)*f 2 + (20:ℝ)*f 3 + (15:ℝ)*f 4 + (6:ℝ)*f 5 + (1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 6 0 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 6 0 (K 6 u) 0 = u^0*(1-u)^1*(729000000*u^0*(1-u)^11 + 8748000000*u^1*(1-u)^10 + 45765000000*u^2*(1-u)^9 + 136890000000*u^3*(1-u)^8 + 257968080000*u^4*(1-u)^7 + 318032640000*u^5*(1-u)^6 + 257695632000*u^6*(1-u)^5 + 134132832000*u^7*(1-u)^4 + 42425856000*u^8*(1-u)^3 + 7357824000*u^9*(1-u)^2 + 605952000*u^10*(1-u)^1 + 27648000*u^11*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 5 1 f 0 = (1:ℝ)*f 0 + (4:ℝ)*f 1 + (5:ℝ)*f 2 + (-5:ℝ)*f 4 + (-4:ℝ)*f 5 + (-1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 5 1 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 5 1 (K 6 u) 0 = u^1*(1-u)^1*(243000000*u^0*(1-u)^9 + 2430000000*u^1*(1-u)^8 + 10260000000*u^2*(1-u)^7 + 23760000000*u^3*(1-u)^6 + 32805360000*u^4*(1-u)^5 + 27488160000*u^5*(1-u)^4 + 13624704000*u^6*(1-u)^3 + 3724416000*u^7*(1-u)^2 + 495360000*u^8*(1-u)^1 + 27648000*u^9*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 4 2 f 0 = (1:ℝ)*f 0 + (2:ℝ)*f 1 + (-1:ℝ)*f 2 + (-4:ℝ)*f 3 + (-1:ℝ)*f 4 + (2:ℝ)*f 5 + (1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 4 2 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 4 2 (K 6 u) 0 = u^2*(1-u)^1*(113400000*u^0*(1-u)^9 + 1134000000*u^1*(1-u)^8 + 4835520000*u^2*(1-u)^7 + 11468160000*u^3*(1-u)^6 + 16539408000*u^4*(1-u)^5 + 14887008000*u^5*(1-u)^4 + 8246016000*u^6*(1-u)^3 + 2657664000*u^7*(1-u)^2 + 440064000*u^8*(1-u)^1 + 27648000*u^9*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin3 (f : ℕ → ℝ) : layer 3 3 f 0 = (1:ℝ)*f 0 + (-3:ℝ)*f 2 + (3:ℝ)*f 4 + (-1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 3 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 3 3 (K 6 u) 0 = u^3*(1-u)^1*(64800000*u^0*(1-u)^7 + 518400000*u^1*(1-u)^6 + 1684080000*u^2*(1-u)^5 + 2846880000*u^3*(1-u)^4 + 2662272000*u^4*(1-u)^3 + 1346688000*u^5*(1-u)^2 + 329472000*u^6*(1-u)^1 + 27648000*u^7*(1-u)^0) := by
    rw [lin3]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin4 (f : ℕ → ℝ) : layer 2 4 f 0 = (1:ℝ)*f 0 + (-2:ℝ)*f 1 + (-1:ℝ)*f 2 + (4:ℝ)*f 3 + (-1:ℝ)*f 4 + (-2:ℝ)*f 5 + (1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 4 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 4 (K 6 u) 0 = u^4*(1-u)^1*(41040000*u^0*(1-u)^5 + 246240000*u^1*(1-u)^4 + 543744000*u^2*(1-u)^3 + 533376000*u^3*(1-u)^2 + 218880000*u^4*(1-u)^1 + 27648000*u^5*(1-u)^0) := by
    rw [lin4]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin5 (f : ℕ → ℝ) : layer 1 5 f 0 = (1:ℝ)*f 0 + (-4:ℝ)*f 1 + (5:ℝ)*f 2 + (-5:ℝ)*f 4 + (4:ℝ)*f 5 + (-1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 5 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 5 (K 6 u) 0 = u^5*(1-u)^1*(25200000*u^0*(1-u)^5 + 151200000*u^1*(1-u)^4 + 339840000*u^2*(1-u)^3 + 351360000*u^3*(1-u)^2 + 163584000*u^4*(1-u)^1 + 27648000*u^5*(1-u)^0) := by
    rw [lin5]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin6 (f : ℕ → ℝ) : layer 0 6 f 0 = (1:ℝ)*f 0 + (-6:ℝ)*f 1 + (15:ℝ)*f 2 + (-20:ℝ)*f 3 + (15:ℝ)*f 4 + (-6:ℝ)*f 5 + (1:ℝ)*f 6 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos6 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 6 (K 6 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 6 (K 6 u) 0 = u^6*(1-u)^1*(9360000*u^0*(1-u)^5 + 56160000*u^1*(1-u)^4 + 135936000*u^2*(1-u)^3 + 169344000*u^3*(1-u)^2 + 108288000*u^4*(1-u)^1 + 27648000*u^5*(1-u)^0) := by
    rw [lin6]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 6) : 0 < eigen 6 (K 6 u) s := by
  have := weight_le 6 s
  have h : weight 6 s = 0 ∨ weight 6 s = 1 ∨ weight 6 s = 2 ∨ weight 6 s = 3 ∨ weight 6 s = 4 ∨ weight 6 s = 5 ∨ weight 6 s = 6 := by omega
  rcases h with h|h|h|h|h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
  · rw [eigen,h]; exact pos3 lo hi
  · rw [eigen,h]; exact pos4 lo hi
  · rw [eigen,h]; exact pos5 lo hi
  · rw [eigen,h]; exact pos6 lo hi
end Dim6

namespace Dim7
private def P (u : ℝ) := D 7 0 u * D 7 1 u * D 7 2 u * D 7 3 u * D 7 4 u * D 7 5 u * D 7 6 u * D 7 7 u
private lemma d0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 0 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 1 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 2 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 3 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 4 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 5 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d6 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 6 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma d7 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < D 7 7 u := by
  have := sub_pos.mpr hi
  norm_num [D, Nat.choose] <;> positivity
private lemma pp {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < P u := by
  exact (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (d0 lo hi) (d1 lo hi)) (d2 lo hi)) (d3 lo hi)) (d4 lo hi)) (d5 lo hi)) (d6 lo hi)) (d7 lo hi))
private lemma lin0 (f : ℕ → ℝ) : layer 7 0 f 0 = (1:ℝ)*f 0 + (7:ℝ)*f 1 + (21:ℝ)*f 2 + (35:ℝ)*f 3 + (35:ℝ)*f 4 + (21:ℝ)*f 5 + (7:ℝ)*f 6 + (1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos0 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 7 0 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 7 0 (K 7 u) 0 = u^0*(1-u)^1*(230539333248*u^0*(1-u)^13 + 3227550665472*u^1*(1-u)^12 + 20144746500480*u^2*(1-u)^11 + 73904323401216*u^3*(1-u)^10 + 176871240209664*u^4*(1-u)^9 + 289659864485376*u^5*(1-u)^8 + 331058347216128*u^6*(1-u)^7 + 264207037151232*u^7*(1-u)^6 + 144761829101568*u^8*(1-u)^5 + 52424101933056*u^9*(1-u)^4 + 11705468350464*u^10*(1-u)^3 + 1426484183040*u^11*(1-u)^2 + 79984558080*u^12*(1-u)^1 + 2786918400*u^13*(1-u)^0) := by
    rw [lin0]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin1 (f : ℕ → ℝ) : layer 6 1 f 0 = (1:ℝ)*f 0 + (5:ℝ)*f 1 + (9:ℝ)*f 2 + (5:ℝ)*f 3 + (-5:ℝ)*f 4 + (-9:ℝ)*f 5 + (-5:ℝ)*f 6 + (-1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos1 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 6 1 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 6 1 (K 7 u) 0 = u^1*(1-u)^1*(65868380928*u^0*(1-u)^11 + 790420571136*u^1*(1-u)^10 + 4135817387520*u^2*(1-u)^9 + 12376086266880*u^3*(1-u)^8 + 23343974889984*u^4*(1-u)^7 + 28839749234688*u^5*(1-u)^6 + 23484459091968*u^6*(1-u)^5 + 12367180320768*u^7*(1-u)^4 + 4017997799424*u^8*(1-u)^3 + 739230105600*u^9*(1-u)^2 + 67443425280*u^10*(1-u)^1 + 2786918400*u^11*(1-u)^0) := by
    rw [lin1]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin2 (f : ℕ → ℝ) : layer 5 2 f 0 = (1:ℝ)*f 0 + (3:ℝ)*f 1 + (1:ℝ)*f 2 + (-5:ℝ)*f 3 + (-5:ℝ)*f 4 + (1:ℝ)*f 5 + (3:ℝ)*f 6 + (1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos2 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 5 2 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 5 2 (K 7 u) 0 = u^2*(1-u)^1*(26661011328*u^0*(1-u)^11 + 319932135936*u^1*(1-u)^10 + 1685010055680*u^2*(1-u)^9 + 5119255572480*u^3*(1-u)^8 + 9915707176704*u^4*(1-u)^7 + 12771579598848*u^5*(1-u)^6 + 11066177138688*u^6*(1-u)^5 + 6376699219968*u^7*(1-u)^4 + 2357516980224*u^8*(1-u)^3 + 521293086720*u^9*(1-u)^2 + 60476129280*u^10*(1-u)^1 + 2786918400*u^11*(1-u)^0) := by
    rw [lin2]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin3 (f : ℕ → ℝ) : layer 4 3 f 0 = (1:ℝ)*f 0 + (1:ℝ)*f 1 + (-3:ℝ)*f 2 + (-3:ℝ)*f 3 + (3:ℝ)*f 4 + (3:ℝ)*f 5 + (-1:ℝ)*f 6 + (-1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos3 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 4 3 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 4 3 (K 7 u) 0 = u^3*(1-u)^1*(13442526720*u^0*(1-u)^9 + 134425267200*u^1*(1-u)^8 + 572340722688*u^2*(1-u)^7 + 1352519368704*u^3*(1-u)^6 + 1938228590592*u^4*(1-u)^5 + 1727478337536*u^5*(1-u)^4 + 943566962688*u^6*(1-u)^3 + 298339614720*u^7*(1-u)^2 + 47934996480*u^8*(1-u)^1 + 2786918400*u^9*(1-u)^0) := by
    rw [lin3]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin4 (f : ℕ → ℝ) : layer 3 4 f 0 = (1:ℝ)*f 0 + (-1:ℝ)*f 1 + (-3:ℝ)*f 2 + (3:ℝ)*f 3 + (3:ℝ)*f 4 + (-3:ℝ)*f 5 + (-1:ℝ)*f 6 + (1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos4 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 3 4 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 3 4 (K 7 u) 0 = u^4*(1-u)^1*(7745455872*u^0*(1-u)^9 + 77454558720*u^1*(1-u)^8 + 332209817856*u^2*(1-u)^7 + 798769133568*u^3*(1-u)^6 + 1180183302144*u^4*(1-u)^5 + 1103278288896*u^5*(1-u)^4 + 645944979456*u^6*(1-u)^3 + 224764968960*u^7*(1-u)^2 + 40967700480*u^8*(1-u)^1 + 2786918400*u^9*(1-u)^0) := by
    rw [lin4]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin5 (f : ℕ → ℝ) : layer 2 5 f 0 = (1:ℝ)*f 0 + (-3:ℝ)*f 1 + (1:ℝ)*f 2 + (5:ℝ)*f 3 + (-5:ℝ)*f 4 + (-1:ℝ)*f 5 + (3:ℝ)*f 6 + (-1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos5 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 2 5 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 2 5 (K 7 u) 0 = u^5*(1-u)^1*(4663733760*u^0*(1-u)^7 + 37309870080*u^1*(1-u)^6 + 121945098240*u^2*(1-u)^5 + 209332408320*u^3*(1-u)^4 + 201563873280*u^4*(1-u)^3 + 107157012480*u^5*(1-u)^2 + 28426567680*u^6*(1-u)^1 + 2786918400*u^7*(1-u)^0) := by
    rw [lin5]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin6 (f : ℕ → ℝ) : layer 1 6 f 0 = (1:ℝ)*f 0 + (-5:ℝ)*f 1 + (9:ℝ)*f 2 + (-5:ℝ)*f 3 + (-5:ℝ)*f 4 + (9:ℝ)*f 5 + (-5:ℝ)*f 6 + (1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos6 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 1 6 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 1 6 (K 7 u) 0 = u^6*(1-u)^1*(2462503680*u^0*(1-u)^7 + 19700029440*u^1*(1-u)^6 + 65179054080*u^2*(1-u)^5 + 115273912320*u^3*(1-u)^4 + 117364101120*u^4*(1-u)^3 + 68697538560*u^5*(1-u)^2 + 21459271680*u^6*(1-u)^1 + 2786918400*u^7*(1-u)^0) := by
    rw [lin6]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
private lemma lin7 (f : ℕ → ℝ) : layer 0 7 f 0 = (1:ℝ)*f 0 + (-7:ℝ)*f 1 + (21:ℝ)*f 2 + (-35:ℝ)*f 3 + (35:ℝ)*f 4 + (-21:ℝ)*f 5 + (7:ℝ)*f 6 + (-1:ℝ)*f 7 := by
  simp [layer, Function.iterate_succ_apply', plus, minus, Nat.reduceAdd] <;> ring
private lemma pos7 {u : ℝ} (lo : 0 < u) (hi : u < 1) : 0 < layer 0 7 (K 7 u) 0 := by
  apply pos_of_mul_pos_right _ (pp lo hi).le
  have cert : P u * layer 0 7 (K 7 u) 0 = u^7*(1-u)^1*(261273600*u^0*(1-u)^5 + 1567641600*u^1*(1-u)^4 + 5016453120*u^2*(1-u)^3 + 9614868480*u^3*(1-u)^2 + 8918138880*u^4*(1-u)^1 + 2786918400*u^5*(1-u)^0) := by
    rw [lin7]
    unfold P K
    field_simp [(d0 lo hi).ne', (d1 lo hi).ne', (d2 lo hi).ne', (d3 lo hi).ne', (d4 lo hi).ne', (d5 lo hi).ne', (d6 lo hi).ne', (d7 lo hi).ne']
    norm_num [D, Nat.choose] <;> ring
  rw [cert]
  have := sub_pos.mpr hi
  positivity
theorem all_pos {u : ℝ} (lo : 0 < u) (hi : u < 1) (s : Cube 7) : 0 < eigen 7 (K 7 u) s := by
  have := weight_le 7 s
  have h : weight 7 s = 0 ∨ weight 7 s = 1 ∨ weight 7 s = 2 ∨ weight 7 s = 3 ∨ weight 7 s = 4 ∨ weight 7 s = 5 ∨ weight 7 s = 6 ∨ weight 7 s = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h
  · rw [eigen,h]; exact pos0 lo hi
  · rw [eigen,h]; exact pos1 lo hi
  · rw [eigen,h]; exact pos2 lo hi
  · rw [eigen,h]; exact pos3 lo hi
  · rw [eigen,h]; exact pos4 lo hi
  · rw [eigen,h]; exact pos5 lo hi
  · rw [eigen,h]; exact pos6 lo hi
  · rw [eigen,h]; exact pos7 lo hi
end Dim7

theorem definite (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 7) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (w : Cube n → ℝ) (hw : w ≠ 0) : 0 < form n (K n (r^2)) w := by
  have lo := sq_pos_of_pos hr
  have hi : r^2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr hr')]
  have eig (s : Cube n) : 0 < eigen n (K n (r^2)) s := by
    have : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases this with h|h|h|h|h|h <;> subst n
    all_goals first | exact Dim2.all_pos lo hi s | exact Dim3.all_pos lo hi s |
      exact Dim4.all_pos lo hi s | exact Dim5.all_pos lo hi s |
      exact Dim6.all_pos lo hi s | exact Dim7.all_pos lo hi s
  obtain ⟨a,rfl⟩ := onto n w
  have ex : ∃ s, a s ≠ 0 := by
    by_contra! H
    exact hw ((congrArg (W n) (show a=0 from funext H)).trans (W_zero n))
  obtain ⟨s,hs⟩ := ex
  rw [diagonal]
  apply mul_pos (by positivity)
  exact Finset.sum_pos' (fun t _ => mul_nonneg (eig t).le (sq_nonneg _))
    ⟨s, Finset.mem_univ _, mul_pos (eig s) (sq_pos_of_ne_zero hs)⟩

private lemma count_pairs (n j : ℕ) (hn : n ≤ 7) (hj : j ≤ n) (u : ℝ) :
    pairCount (1-u) (1+u) ((n:ℝ)-j) j = 2*D n j u := by
  interval_cases n <;> interval_cases j <;> norm_num [D, pairCount, Nat.choose] <;> ring

def originalForm (n : ℕ) (r : ℝ) (w : Cube n → ℝ) :=
  ∑ x, w x * ∑ y, (1 / (moments (coordinates n r x y)).2) * w y

theorem original_definite (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 7) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1) (w : Cube n → ℝ) (hw : w ≠ 0) :
    0 < originalForm n r w := by
  have entry (x y : Cube n) : 1 / (moments (coordinates n r x y)).2 = K n (r^2) (dist n x y) := by
    have h := (moments_formula n r x y).2
    rw [count_pairs n _ hn' (dist_le ..)] at h
    unfold K
    congr 1
    linarith
  simpa only [originalForm, entry, form] using definite n hn hn' r hr hr' w hw

theorem eight_fails : ∃ w : Cube 8 → ℝ, originalForm 8 (1/2) w < 0 := by
  have h : ¬ PSD ((1/2:ℝ)^2) := by
    rw [psd_iff (by norm_num) (by norm_num)]
    norm_num [cubic]
  unfold PSD at h
  push_neg at h
  simpa only [originalForm, coordinate_entry, form] using h

end
end LowCube
