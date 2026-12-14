import CubeData

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1600000

def diff (A : ℤ[X]) := A.reverse - C (A.coeff 0) * A

lemma leading_conv {T : ℤ[X]} (B : ℤ[X]) {i : ℕ} (hi : ∀ k < i, T.coeff k = 0) :
    (T*B).coeff i = T.coeff i * B.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => T.coeff k * B.coeff l) i]
  rw [sum_eq_single i]
  · simp
  · intro k hk hne
    rw [mem_range] at hk
    rw [hi k (by omega),zero_mul]
  · simp

namespace Data
variable {d q : ℕ} {A B : ℤ[X]} (h : Data d q A B)
include h

lemma sum_coeff : ∑ i ∈ range (3*d+2), (flip A B).coeff i = A.coeff 0 * (8-(q:ℤ)) := by
  simpa using (eval_eq_sum_range' (Nat.lt_succ_of_le h.deg_flip) 1).symm.trans h.at_one

lemma energy_pos :
    ∑ i ∈ (range (3*d+2)).erase 0, (flip A B).coeff i ^ 2 = 20 := by
  have e := sum_erase_add (range (3*d+2)) (fun i => (flip A B).coeff i ^ 2)
    (mem_range.mpr (by omega : 0 < 3*d+2))
  rw [h.coeff_zero,neg_sq,h.energy] at e
  exact add_right_cancel e

lemma bound (hq : 5 ≤ q) (hs : q ≤ 7) {j : ℕ} (hj : 0 < j) (hj' : j ≤ 3*d+1) :
    -3 ≤ (flip A B).coeff j ∧ (flip A B).coeff j ≤ 4 := by
  let w (i : ℕ) := (flip A B).coeff i ^2 - (flip A B).coeff i
  have hw (i : ℕ) : 0 ≤ w i := by
    unfold w
    rcases le_or_gt ((flip A B).coeff i) 0 with e|e
    · nlinarith
    · have : 1 ≤ (flip A B).coeff i := by omega
      nlinarith
  have w0 : w 0 = (q:ℤ)^2 + q := by unfold w; rw [h.coeff_zero]; ring
  have sw : ∑ i ∈ range (3*d+2), w i = 20 + (q:ℤ)^2 - A.coeff 0 * (8-(q:ℤ)) := by
    unfold w
    rw [sum_sub_distrib,h.energy,h.sum_coeff]
  have jm : j ∈ (range (3*d+2)).erase 0 := mem_erase.mpr ⟨hj.ne',mem_range.mpr (by omega)⟩
  have hle := single_le_sum (f := w) (fun i _ => hw i) jm
  have hadd := sum_erase_add (range (3*d+2)) w (mem_range.mpr (by omega : 0 < 3*d+2))
  rw [w0,sw] at hadd
  have q5 : (5:ℤ) ≤ q := by omega
  have e : w j ≤ 18 := by rcases h.hu with u|u <;> rw [u] at hadd <;> linarith
  unfold w at e
  constructor <;> by_contra! hn
  · have : (flip A B).coeff j ≤ -4 := by omega
    nlinarith
  · have : 5 ≤ (flip A B).coeff j := by omega
    nlinarith

lemma edges {i : ℕ} (hi : i ≤ 3*d+1) (hl : ∀ k < i, (diff A).coeff k = 0) :
    (flip A B).coeff i = (tri d q).coeff i - (q:ℤ)*(diff A).coeff i ∧
    (flip A B).coeff (3*d+1-i) = (tri d q).coeff (3*d+1-i) - (diff A).coeff i := by
  have s : C (A.coeff 0) * C (A.coeff 0) = (1 : ℤ[X]) := by rw [← C_mul,h.sign_sq,C_1]
  have hlw : flip A B - tri d q = C (A.coeff 0) * (diff A * B) := by
    rw [h.hf,flip,diff]
    linear_combination A*B*s
  have hr : A.reverse.natDegree ≤ A.natDegree := by
    change (A.reflect A.natDegree).natDegree ≤ _
    simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
  have hhi : (tri d q).reflect (3*d+1) - (flip A B).reflect (3*d+1) = diff A * B.reverse := by
    rw [h.hf,← h.deg,flip,reflect_C_mul,reflect_mul A.reverse B hr le_rfl,
      reflect_mul A B le_rfl le_rfl,diff]
    unfold reverse
    rw [refl_twice]
    ring
  constructor
  · have e := congrArg (fun P : ℤ[X] => P.coeff i) hlw
    simp only [coeff_sub,coeff_C_mul,leading_conv B hl] at e
    linear_combination e + (diff A).coeff i * h.const_prod
  · have e := congrArg (fun P : ℤ[X] => P.coeff i) hhi
    simp only [coeff_sub,coeff_reflect,revAt_le hi,leading_conv B.reverse hl,
      coeff_reverse,revAt_le (Nat.zero_le _),Nat.sub_zero,h.hn.coeff_natDegree,mul_one] at e
    linarith

lemma first (hne : diff A ≠ 0) :
    ∃ j, 0 < j ∧ 2*j ≤ 3*d ∧ (diff A).coeff j ≠ 0 ∧ ∀ i < j, (diff A).coeff i = 0 := by
  have hex : ∃ i, (diff A).coeff i ≠ 0 := by
    by_contra! hh
    apply hne
    ext i
    simp [hh]
  let j := Nat.find hex
  have hj : (diff A).coeff j ≠ 0 := Nat.find_spec hex
  have hm (i : ℕ) (hi : i < j) : (diff A).coeff i = 0 := not_not.mp (Nat.find_min hex hi)
  have hd : j ≤ A.natDegree := by
    by_contra! hg
    have hr : A.reverse.natDegree ≤ A.natDegree := by
      change (A.reflect A.natDegree).natDegree ≤ _
      simpa using (natDegree_reflect_le (N := A.natDegree) (p := A))
    apply hj
    rw [diff,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hg,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hg),mul_zero,sub_zero]
  refine ⟨j,?_,?_,hj,hm⟩
  · by_contra! hz
    apply hj
    rw [show j=0 by omega,diff,coeff_sub,coeff_C_mul,coeff_reverse,
      revAt_le (Nat.zero_le _),Nat.sub_zero,h.hm.coeff_natDegree,h.sign_sq,sub_self]
  · by_contra! hg
    have e := h.deg
    have f := h.hb
    have r := hm (A.natDegree-j) (by omega)
    rw [diff,coeff_sub,coeff_C_mul,coeff_reverse,revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hd] at r
    apply hj
    rw [diff,coeff_sub,coeff_C_mul,coeff_reverse,revAt_le hd]
    rcases h.hu with u|u <;> rw [u] at r ⊢ <;> linarith

end Data
end Trinomial.Cubic
