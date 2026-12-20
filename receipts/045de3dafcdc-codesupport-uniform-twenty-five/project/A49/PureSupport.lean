import A49.Capped
import A49.Slice
import A49.Seven
import A49.Sphere

/-!
# Support of a code with maximally mixed one-qubit marginals
-/

noncomputable section
namespace A49
open OqpA49 Matrix Cube Finset
open scoped ComplexOrder
variable {P : Op 7} {F : Finset (Bits 7)}

def rowWeight (P : Op 7) (x : Bits 7) := 2 * (P x x).re

lemma edge_weight (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (i : Fin 7) (x : Bits 7) : rowWeight P x + rowWeight P (toggle i x) ≤ 1 := by
  have hi := code_detects (n := 6) hp (by decide) i
  rw [h0] at hi
  have h := hi.missing_pos (by simp [gap])
  have hd : (missing i P 0) = 1 - dep i P := by
    simp [missing, gap, erase, adjugate, bias]
  rw [hd] at h
  have ht := (Complex.nonneg_iff.mp (h.diag_nonneg (i := x))).1
  unfold dep gate at ht
  rw [depolarize_eq_tensorId_partialTrace] at ht
  have he (b : Bool) : i.insertNth b (i.removeNth x) =
      (if b = x i then x else toggle i x : Bits 7) := by
    by_cases hb : b = x i
    · rw [if_pos hb,hb,i.insertNth_self_removeNth]
    · rw [if_neg hb,toggle]
      congr 1
      cases b <;> cases hx : x i <;> simp_all
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,tensorId,Matrix.of_apply,if_true,
    scaledPartialTrace, Matrix.smul_apply,smul_eq_mul,partialTrace,Fintype.sum_bool,he] at ht
  unfold rowWeight
  cases hx : x i <;> norm_num [hx] at ht <;> linarith

def charge (p : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) +
  (if k = 2 then min 1 (2*p) else 0) + (if k = 3 then p else 0)

lemma charge_ge (x : ℝ) (k : ℕ) :
    min 1 (max 0 (8 - 2*(k:ℝ)) * x) ≤ charge (2*x) k := by
  by_cases h : 4 ≤ k
  · have h' : 4 ≤ (k:ℝ) := by exact_mod_cast h
    rw [max_eq_left (by linarith : 8 - 2*(k:ℝ) ≤ 0),zero_mul]
    norm_num [charge, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega]
  · interval_cases k <;> norm_num [charge,min_def,max_def] <;> split_ifs <;> linarith

lemma charge_total (x : Bits 7) (p : ℝ) (b : Bool) :
    (∑ z ∈ side 7 b, charge p (dist z x)) =
      if color x = b then 1 + 21 * min 1 (2*p) else 7 + 35*p := by
  simp only [charge,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,count_on_side]
  cases hx : color x <;> cases b <;> norm_num [Nat.choose]

lemma ball_cost (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) (z : Bits 7) :
    25 ≤ ∑ x ∈ F, charge (rowWeight P x) (dist z x) := by
  let d (x : Bits 7) := 8 - 2*(dist z x : ℝ)
  have he : P * diagonal (fun x => (d x : ℂ)) * P = P := by
    have hd : d = score (fun i => signBit (z i)) := funext fun x => (score_dist z x).symm
    have hz (i : Fin 7) : P * gate i 3 * P = 0 := by
      have hh := (code_detects (n := 6) hp (by decide) i).compression 2
      rw [h0] at hh
      simpa using hh
    rw [hd,score_diagonal,mul_add,add_mul,mul_one,hp.idempotent]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hz,
      smul_zero, sum_const_zero, add_zero]
  have ht := capped_test hp.hermitian hp.idempotent d he
  rw [hp.trace_eq,Complex.natCast_re,
    ← sum_subset (subset_univ F) (by
      intro x _ hx
      simp [hF _ hx x])] at ht
  exact le_trans (by simpa using ht) (sum_le_sum fun x _ => charge_ge _ _)

lemma split_color (b : Bool) {n : ℕ} (F : Finset (Bits n)) :
    Disjoint (F ∩ side n b) (F ∩ side n (!b)) ∧
      (F ∩ side n b) ∪ (F ∩ side n (!b)) = F := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (in_side _ _).mp (mem_inter.mp hx).2
    have h2 := (in_side _ _).mp (mem_inter.mp hy).2
    rw [h1] at h2
    cases b <;> contradiction
  · ext x
    cases b <;> cases hx : color x <;> simp [hx]

theorem pure_support (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) : 71 ≤ F.card := by
  by_contra! h
  have hsum (b : Bool) : (F ∩ side 7 b).card + (F ∩ side 7 (!b)).card = F.card := by
    rw [← card_union_of_disjoint (split_color b F).1,(split_color b F).2]
  obtain ⟨b,hb⟩ : ∃ b, (F ∩ side 7 (!b)).card ≤ 35 := by
    have hs := hsum false
    by_cases h1 : (F ∩ side 7 true).card ≤ 35
    · exact ⟨false,h1⟩
    · exact ⟨true, show (F ∩ side 7 false).card ≤ 35 by simp only [Bool.not_false] at hs; omega⟩
  let E := F ∩ side 7 b
  let O := F ∩ side 7 (!b)
  have he : E ⊆ side 7 b := inter_subset_right
  have ho : O ⊆ side 7 (!b) := inter_subset_right
  have hpart : Disjoint E O ∧ E ∪ O = F := split_color b F
  let p := rowWeight P
  have hpos (x) : 0 ≤ p x := mul_nonneg (by norm_num) (diag_pos hp.hermitian hp.idempotent x)
  have hp' (x) : 0 ≤ p x ∧ p x ≤ 1 :=
    ⟨hpos x, le_trans (le_add_of_nonneg_right (hpos _)) (edge_weight hp h0 0 x)⟩
  have hed (x y) (hxy : dist x y = 1) : p x + p y ≤ 1 := by
    obtain ⟨i,hne,heq⟩ := dist_one (n := 6) x y hxy
    rcases same_suffix heq with h'|h'
    · exact (hne (congrFun h' i)).elim
    · rw [← h']; exact edge_weight hp h0 i x
  have htotal : (∑ x ∈ O, p x) + (∑ x ∈ E, p x) = 50 := by
    rw [add_comm, ← sum_union hpart.1, hpart.2,
      sum_subset (subset_univ F) (by intro x _ hx; simp [p,rowWeight,hF _ hx x])]
    have ht := congrArg Complex.re hp.trace_eq
    simp only [Matrix.trace, Matrix.diag_apply,Complex.re_sum,Complex.natCast_re] at ht
    simp only [p,rowWeight, ← mul_sum,ht]
    norm_num
  have hh : E.card + O.card = F.card := hsum b
  have hc := charge_bound ho he (by omega) hb p hp' hed htotal
  have hlow := sum_le_sum (s := side 7 b) fun z _ => ball_cost hp h0 hF z
  rw [sum_comm] at hlow
  have h1 : (∑ z ∈ side 7 b, (25:ℝ)) = 1600 := by
    rw [sum_const,card_side 6]
    norm_num
  rw [h1, ← hpart.2, sum_union hpart.1] at hlow
  have h2 : (∑ x ∈ E, ∑ z ∈ side 7 b, charge (rowWeight P x) (dist z x)) =
      ∑ x ∈ E, (1 + 21 * min 1 (2*p x)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [charge_total, if_pos ((in_side _ _).mp (he hx))]
  have h3 : (∑ x ∈ O, ∑ z ∈ side 7 b, charge (rowWeight P x) (dist z x)) =
      ∑ x ∈ O, (7 + 35*p x) := by
    refine sum_congr rfl fun x hx => ?_
    have hm := (in_side _ _).mp (ho hx)
    have hn : color x ≠ b := by rw [hm]; cases b <;> decide
    rw [charge_total, if_neg hn]
  rw [h2,h3,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at hlow
  linarith

end A49
end
