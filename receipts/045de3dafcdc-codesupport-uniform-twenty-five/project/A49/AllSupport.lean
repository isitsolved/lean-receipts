import A49.Occupied
import A49.Frobenius

/-!
# Support of a rank-25 code in a product basis
-/

/-!
## Counting pairs on a sphere in the seven-cube
-/

namespace A49.Cube
open Finset
variable {n : ℕ}

/-- Number of ways to finish two walks, starting from distances i and j,
with n coordinates remaining, d of which differ at the two endpoints. -/
def completions : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, i, j => if i = 3 ∧ j = 3 then 1 else 0
  | n+1, 0, i, j => completions n 0 i j + completions n 0 (i+1) (j+1)
  | n+1, d+1, i, j => completions n d i (j+1) + completions n d (i+1) j

lemma equal_bit (n d i j : ℕ) (h : d ≤ n) :
    completions (n+1) d i j = completions n d i j + completions n d (i+1) (j+1) := by
  induction n generalizing d i j with
  | zero => simp only [show d = 0 by omega, completions]
  | succ n ih =>
    cases d with
    | zero => rw [completions]
    | succ d =>
      have hd : d ≤ n := by omega
      rw [completions, ih d i (j+1) hd, ih d (i+1) j hd, completions, completions]
      omega

def centers (x y : Bits n) (i j : ℕ) : Finset (Bits n) :=
  univ.filter fun z => i + dist x z = 3 ∧ j + dist y z = 3

lemma count_centers (x y : Bits n) (i j : ℕ) :
    (centers x y i j).card = completions n (dist x y) i j := by
  induction n generalizing i j with
  | zero => simp [centers,dist,completions]; split <;> simp
  | succ n ih =>
    obtain ⟨a,u,rfl⟩ : ∃ a, ∃ u : Bits n, x = addBit a u := ⟨x 0,Fin.tail x,by simp [addBit]⟩
    obtain ⟨b,v,rfl⟩ : ∃ b, ∃ v : Bits n, y = addBit b v := ⟨y 0,Fin.tail y,by simp [addBit]⟩
    have hs (c : Bool) : slice (centers (addBit a u) (addBit b v) i j) c =
        centers u v (i + if a = c then 0 else 1) (j + if b = c then 0 else 1) := by
      ext z
      simp [centers,dist_add,Nat.add_assoc]
    rw [card_split,hs,hs,ih,ih,dist_add]
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, Nat.zero_add,
        Nat.add_zero, Nat.one_add, equal_bit n _ i j (dist_le u v)]
    all_goals try simp only [completions]
    all_goals omega

lemma distance_zero (x y : Bits n) (h : dist x y = 0) : x = y := by
  funext i
  have hh := single_le_sum (f := fun j => if x j = y j then (0:ℕ) else 1)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change (if x i = y i then 0 else 1) ≤ dist x y at hh
  by_contra he
  simp [h,he] at hh

lemma common_three (x y : Bits 7) (h : x ≠ y) :
    (centers x y 0 0).card ≤ 20 := by
  rw [count_centers]
  have ht := dist_le x y
  have hd : 0 < dist x y := Nat.pos_of_ne_zero fun e => h (distance_zero _ _ e)
  generalize dist x y = d at *
  interval_cases d <;> decide

end A49.Cube

/-!
## Coordinate projections and trace identities
-/

noncomputable section
namespace A49.Frob
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mask (T : Finset ι) : Matrix ι ι ℂ := diagonal fun x => if x ∈ T then 1 else 0

def energy (P : Matrix ι ι ℂ) (x y : ι) := (P x y).re ^ 2 + (P x y).im ^ 2

omit [Fintype ι] [DecidableEq ι] in
lemma energy_nonneg (P : Matrix ι ι ℂ) (x y : ι) : 0 ≤ energy P x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
lemma energy_self {P : Matrix ι ι ℂ} (hp : P.IsHermitian) (x : ι) :
    energy P x x = (P x x).re ^ 2 := by
  have he := congrArg (fun Q => (Q x x).im) hp.eq
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_im] at he
  simp [energy,show (P x x).im = 0 by linarith]

lemma is_mask (T : Finset ι) : Projection (mask T) := by
  constructor
  · show (mask T)ᴴ = mask T
    ext x y
    by_cases h : x = y
    · subst y; simp [mask]
    · simp [mask,h,Ne.symm h]
  · unfold mask
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp

lemma pair_mask (P : Matrix ι ι ℂ) (T : Finset ι) :
    pair P (mask T) = ∑ x ∈ T, (P x x).re := by
  simp [pair,mask,Matrix.trace,Complex.re_sum,Matrix.mul_diagonal,mul_ite]

lemma quad_mask {P : Matrix ι ι ℂ} (hp : P.IsHermitian) (T U : Finset ι) :
    quad P (mask T) P (mask U) = ∑ x ∈ T, ∑ y ∈ U, energy P x y := by
  unfold quad
  rw [show (P * mask T * P * mask U).trace.re = pair (P * mask T * P) (mask U) from rfl,
    pair_mask,sum_comm (f := fun x y => energy P x y)]
  refine sum_congr rfl fun y _ => ?_
  have h : (P * mask T * P) y y = ∑ x ∈ T, P y x * P x y := by
    rw [Matrix.mul_apply]
    simp [mask,Matrix.mul_diagonal,mul_ite,ite_mul]
  rw [h,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  have hy : P y x = star (P x y) := by
    simpa only [conjTranspose_apply] using congrArg (fun Q : Matrix ι ι ℂ => Q y x) hp.eq.symm
  rw [hy,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  unfold energy
  ring

lemma compression_trace {P Q : Matrix ι ι ℂ} (hq : Projection Q) (hl : Q * P = Q)
    (hr : P * Q = Q) (d : ι → ℝ)
    (hc : P * diagonal (fun x => (d x : ℂ)) * P = P) :
    Q.trace.re = ∑ x, d x * (Q x x).re := by
  let D : Matrix ι ι ℂ := diagonal fun x => (d x : ℂ)
  have he : Q * D * Q = Q := by
    change P * D * P = P at hc
    calc
      Q * D * Q = Q * P * D * (P * Q) := by rw [hl,hr]
      _ = Q * (P * D * P) * Q := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hc,hl,hq.idem]
  have hu := congrArg Matrix.trace he
  rw [Matrix.trace_mul_cycle,hq.idem,Matrix.trace_mul_comm] at hu
  rw [← hu]
  simp [Matrix.trace, D, Matrix.diagonal_mul, Complex.re_sum]

end A49.Frob
end

/-!
## A quadratic estimate for one color class

Eliminate all occupied coordinates at distance at most two. A dimension
that survives must concentrate on the third sphere, and pays a penalty
for mass at distances five and seven. The same-color pairs on that
sphere are sparse enough to discard the off-diagonal terms after summing.
-/

noncomputable section
namespace A49
open Finset Matrix OqpA49 Cube Frob
variable {P : Op 7} {F O E : Finset (Bits 7)} {b : Bool}

def near (F : Finset (Bits 7)) (z : Bits 7) := F.filter fun x => dist z x ≤ 2
def third (O : Finset (Bits 7)) (z : Bits 7) := O.filter fun x => dist z x = 3

def gain (P : Op 7) (O : Finset (Bits 7)) (z : Bits 7) :=
  (∑ x ∈ third O z, ∑ y ∈ O, ((if dist z y = 3 then 28 else 0) - 16) * energy P x y) +
    16 * (∑ x ∈ third O z, (P x x).re)

lemma trace_gain (hp : P.IsHermitian) (O : Finset (Bits 7)) (z : Bits 7) :
    gain P O z = 12 * quad P (mask (third O z)) P (mask (third O z)) -
      16 * quad P (mask (third O z)) P (mask (O \ third O z)) +
      16 * pair P (mask (third O z)) := by
  rw [quad_mask hp,quad_mask hp,pair_mask,gain]
  congr 1
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sdiff (s₁ := third O z) (s₂ := O) (filter_subset _ _)]
  have ht (y) (h : y ∈ third O z) : dist z y = 3 := (mem_filter.mp h).2
  have hu (y) (h : y ∈ O \ third O z) : dist z y ≠ 3 :=
    fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)
  have h1 : (∑ y ∈ third O z, ((if dist z y = 3 then 28 else 0) - 16) * energy P x y) =
      12 * (∑ y ∈ third O z, energy P x y) := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [if_pos (ht y hy)]; ring
  have h2 : (∑ y ∈ O \ third O z, ((if dist z y = 3 then 28 else 0) - 16) * energy P x y) =
      -(16 * (∑ y ∈ O \ third O z, energy P x y)) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun y hy => by rw [if_neg (hu y hy)]; ring
  rw [h1,h2]
  ring

lemma pure_witness (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (z : Bits 7) :
    P * diagonal (fun x => ((8 - 2*(dist z x : ℝ) : ℝ) : ℂ)) * P = P := by
  let d (x : Bits 7) := 8 - 2*(dist z x : ℝ)
  have hd : d = score (fun i => signBit (z i)) := funext fun x => (score_dist z x).symm
  have hz (i : Fin 7) : P * gate i 3 * P = 0 := by
    have hh := (code_detects (n := 6) hp (by decide) i).compression 2
    rw [h0] at hh
    simpa using hh
  change P * diagonal (fun x => (d x : ℂ)) * P = P
  rw [hd,score_diagonal,mul_add,add_mul,mul_one,hp.idempotent]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hz,
    smul_zero,sum_const_zero,add_zero]

lemma restricted_witness (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) (z : Bits 7) (hz : z ∈ side 7 b)
    (ho : O = F ∩ side 7 (!b))
    {Q : Op 7} (hq : Projection Q) (hl : Q * P = Q) (hr : P * Q = Q)
    (hs : ∀ x ∈ near F z, (Q x x).re = 0) :
    Q.trace.re ≤ 2 * pair Q (mask (third O z)) - 2 * pair Q (mask (O \ third O z)) := by
  rw [compression_trace hq hl hr (fun x => 8 - 2*(dist z x : ℝ)) (pure_witness hp h0 z),
    pair_mask,pair_mask]
  have he (T : Finset (Bits 7)) :
      (∑ x ∈ T, (Q x x).re) = ∑ x, if x ∈ T then (Q x x).re else 0 := by simp
  rw [he (third O z),he (O \ third O z),mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hq0 := diag_pos hq.herm hq.idem x
  by_cases hx : x ∈ F
  · by_cases hd : dist z x ≤ 2
    · simp [hs x (mem_filter.mpr ⟨hx,hd⟩)]
    have he : x ∈ O ↔ dist z x % 2 ≠ 0 := by
      rw [ho,mem_inter,in_side,Ne,← dist_parity,(in_side _ _).mp hz]
      cases b <;> cases h : color x <;> simp [hx]
    have ht : x ∈ third O z ↔ dist z x % 2 ≠ 0 ∧ dist z x = 3 := by
      rw [third,mem_filter,he]
    simp only [mem_sdiff,ht,he]
    have hm := dist_le z x
    generalize dist z x = k at *
    interval_cases k <;> norm_num at hd ⊢ <;> linarith
  · have hq' := diag_mono hp.hermitian hp.idempotent hq.herm hq.idem hl hr x
    rw [hF x hx x,Complex.zero_re] at hq'
    simp [le_antisymm hq' hq0]

lemma gain_lower (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) (z : Bits 7) (hz : z ∈ side 7 b)
    (ho : O = F ∩ side 7 (!b)) :
    11 * 25 ≤ 11 * (near F z).card + gain P O z := by
  obtain ⟨Q,hq,hqq,hl,hr,ht,hs⟩ := eliminate hp.hermitian hp.idempotent (near F z)
  have hh : Projection Q := ⟨hq,hqq⟩
  have ht' := restricted_witness hp h0 hF z hz ho hh hl hr hs
  have hg := Frob.bound ⟨hp.hermitian,hp.idempotent⟩ hh hl hr (is_mask _) (is_mask _) ht'
  rw [trace_gain hp.hermitian]
  rw [hp.trace_eq,Complex.natCast_re] at ht
  push_cast at ht
  linarith

end A49
end

/-!
## Summing the secondary estimate
-/

noncomputable section
namespace A49
open Finset Matrix OqpA49 Cube Frob
variable {P : Op 7} {F O E : Finset (Bits 7)} {b : Bool}

lemma near_count (x : Bits 7) (b : Bool) :
    (∑ z ∈ side 7 b, if dist z x ≤ 2 then (1:ℝ) else 0) =
      if color x = b then 22 else 7 := by
  have hh (d : ℕ) : (if d ≤ 2 then (1:ℝ) else 0) =
      (if d = 0 then 1 else 0) + (if d = 1 then 1 else 0) +
      (if d = 2 then 1 else 0) := by
    by_cases h : d ≤ 2
    · interval_cases d <;> norm_num
    · simp [h,show d ≠ 0 by omega,show d ≠ 1 by omega,show d ≠ 2 by omega]
  simp only [hh,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,count_on_side]
  cases hx : color x <;> cases b <;> norm_num [Nat.choose]

lemma near_total (he : E = F ∩ side 7 b) (ho : O = F ∩ side 7 (!b)) :
    (∑ z ∈ side 7 b, ((near F z).card : ℝ)) = 22 * E.card + 7 * O.card := by
  have h (z : Bits 7) : ((near F z).card : ℝ) = ∑ x ∈ F, if dist z x ≤ 2 then (1:ℝ) else 0 := by
    simp [near]
  have hu : E ∪ O = F := by rw [he,ho,(split_color b F).2]
  have hd : Disjoint E O := by rw [he,ho]; exact (split_color b F).1
  simp_rw [h]
  rw [sum_comm,← hu,sum_union hd]
  have h1 (x) (hx : x ∈ E) :
      (∑ z ∈ side 7 b, if dist z x ≤ 2 then (1:ℝ) else 0) = 22 := by
    rw [he] at hx
    rw [near_count,if_pos ((in_side _ _).mp (mem_inter.mp hx).2)]
  have h2 (x) (hx : x ∈ O) :
      (∑ z ∈ side 7 b, if dist z x ≤ 2 then (1:ℝ) else 0) = 7 := by
    rw [ho] at hx
    rw [near_count,((in_side _ _).mp (mem_inter.mp hx).2)]
    cases b <;> rfl
  rw [sum_congr (rfl : E = E) h1,sum_congr (rfl : O = O) h2,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

def onThree (b : Bool) (x : Bits 7) := (side 7 b).filter fun z => dist z x = 3

lemma onThree_count {x : Bits 7} (hx : x ∈ side 7 (!b)) :
    (onThree b x).card = 35 := by
  rw [onThree,count_on_side,(in_side _ _).mp hx]
  cases b <;> decide

lemma energy_count (hp : P.IsHermitian) (x : Bits 7) (hx : x ∈ side 7 (!b)) (y : Bits 7) :
    (∑ z ∈ onThree b x, ((if dist z y = 3 then 28 else 0) - 16) * energy P x y) ≤
      if y = x then 105 * (rowWeight P x)^2 else 0 := by
  by_cases h : y = x
  · subst y
    have ht (z) (hz : z ∈ onThree b x) :
        ((if dist z x = 3 then 28 else 0) - 16) * energy P x x = 12 * (P x x).re^2 := by
      rw [if_pos (mem_filter.mp hz).2,energy_self hp]
      ring
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,onThree_count hx,if_pos rfl]
    unfold rowWeight
    push_cast
    exact le_of_eq (by ring)
  · rw [if_neg h,← sum_mul, sum_sub_distrib,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,onThree_count hx]
    have hsub : ((onThree b x).filter fun z => dist z y = 3) ⊆ centers x y 0 0 := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
      simp [centers,dist_symm x z,dist_symm y z,(mem_filter.mp hz1).2,hz2]
    have hcard : (((onThree b x).filter fun z => dist z y = 3).card : ℝ) ≤ 20 := by
      exact_mod_cast (card_le_card hsub).trans (common_three _ _ (Ne.symm h))
    exact mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (energy_nonneg _ _ _)

lemma sum_third (O : Finset (Bits 7)) (b : Bool) (f : Bits 7 → Bits 7 → ℝ) :
    (∑ z ∈ side 7 b, ∑ x ∈ third O z, f x z) =
      ∑ x ∈ O, ∑ z ∈ onThree b x, f x z := by
  simp only [third,onThree,sum_filter]
  rw [sum_comm]

lemma gain_upper (hp : P.IsHermitian) (ho : O ⊆ side 7 (!b)) :
    (∑ z ∈ side 7 b, gain P O z) ≤ 105 * (∑ x ∈ O, (rowWeight P x)^2) +
      280 * (∑ x ∈ O, rowWeight P x) := by
  simp only [gain,sum_add_distrib,← mul_sum]
  rw [sum_third O b (fun x z =>
    ∑ y ∈ O, ((if dist z y = 3 then 28 else 0) - 16) * energy P x y),
    sum_third O b (fun x _ => (P x x).re)]
  apply add_le_add
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    have h := sum_le_sum (s := O) fun y _ => energy_count hp x (ho hx) y
    simpa [hx] using h
  · rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sum_const,nsmul_eq_mul,onThree_count (ho hx)]
    unfold rowWeight
    push_cast
    exact le_of_eq (by ring)

theorem quadratic_cost (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) (he : E = F ∩ side 7 b) (ho : O = F ∩ side 7 (!b)) :
    11 * 1600 ≤ 242 * (E.card : ℝ) + 77 * (O.card : ℝ) +
      105 * (∑ x ∈ O, (rowWeight P x)^2) + 280 * (∑ x ∈ O, rowWeight P x) := by
  have h := sum_le_sum (s := side 7 b) fun z hz => gain_lower hp h0 hF z hz ho
  rw [sum_const,nsmul_eq_mul,card_side 6,sum_add_distrib,← mul_sum,near_total he ho] at h
  have ht := gain_upper hp.hermitian (show O ⊆ side 7 (!b) by rw [ho]; exact inter_subset_right)
  push_cast at h
  linarith

end A49
end

/-!
## Combining linear and quadratic bounds on support in the seven-cube

The two rounds of threshold averaging can use different coefficients
on the less populated side. We use this freedom to charge the deficit
p(1-p) in the quadratic estimate.
-/

namespace A49.Cube
open Finset

def factor72 (t : ℕ) : ℕ := if t ≤ 13 then 18 else if t ≤ 17 then 4 else 60
def rate72 (t : ℕ) : ℕ :=
  if t ≤ 13 then 0 else if t ≤ 15 then 620 else if t ≤ 17 then 760 else 4000

def allowance72 (t : ℕ) : ℕ :=
  if t ≤ 13 then 1295 * t else
    [36940,37495,44800,44845,222765,221530,223300,230065,236830,236830,236830,
      236830,239890,239890,241420,248185,250950,257715,264480,264480,266010,272775,
      275540].getD (t-14) 0

def testsOK (t a b : ℕ) : Prop :=
  let j := factor72 t
  let r := rate72 t
  (665+35*j+r)*a + r*b ≤ allowance72 t ∧
  (875+35*j+r)*a + (42*j+r)*b + allowance72 t +
    2*(j+484)*(72-t) + 14*(j+22)*t < 3200*(j+22) + 100*r

instance (t a b : ℕ) : Decidable (testsOK t a b) := by unfold testsOK; infer_instance

set_option maxHeartbeats 8000000 in
private lemma checked72 : ∀ t a : Fin 37, a.val ≤ t.val →
    testsOK t a (min (72 - t.val) (cap7 a)) := by
  decide +kernel

lemma tests72 (a b t : ℕ) (ht : t ≤ 36) (ha : a ≤ t)
    (hb : b + t ≤ 72) (hc : b ≤ cap7 a) : testsOK t a b := by
  obtain ⟨h1,h2⟩ := checked72 ⟨t,by omega⟩ ⟨a,by omega⟩ ha
  have h : b ≤ min (72-t) (cap7 a) := le_min (by omega) hc
  refine ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) h1, ?_⟩
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) _) _) _) h2

noncomputable section
variable {O E : Finset (Bits 7)} {b : Bool}

theorem contradiction72 (ho : O ⊆ side 7 (!b)) (he : E ⊆ side 7 b)
    (hcard : E.card + O.card ≤ 72) (hsmall : O.card ≤ 36)
    (p : Bits 7 → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hx : ∀ x y, dist x y = 1 → p x + p y ≤ 1)
    (hs : (∑ x ∈ O, p x) + (∑ x ∈ E, p x) = 50)
    (ha : 1600 ≤ E.card + 7 * (O.card : ℝ) + 21 * (∑ x ∈ E, min 1 (2*p x)) +
      35 * (∑ x ∈ O, p x))
    (hb : 11 * 1600 ≤ 242 * (E.card : ℝ) + 77 * (O.card : ℝ) +
      105 * (∑ x ∈ O, (p x)^2) + 280 * (∑ x ∈ O, p x)) :
    False := by
  let j : ℝ := factor72 O.card
  let r : ℝ := rate72 O.card
  let L : ℝ := allowance72 O.card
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
    tests72 B.card A.card O.card hsmall (card_le_card hb)
      ((Nat.add_le_add_right (card_le_card ha) _).trans hcard)
      (bound7 (Subset.trans ha he) (Subset.trans hb ho) hab)
  have apply_both (u v : Bits 7 → ℝ)
      (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
      (huv : ∀ x y, dist x y = 1 → v x + u y ≤ 1)
      (c d L : ℝ)
      (hl : ∀ A ⊆ E, ∀ B ⊆ O, Apart A B → c * B.card + d * A.card ≤ L) :
      c * (∑ x ∈ O, u x) + d * (∑ x ∈ E, v x) ≤ L := by
    let w (x : Bits 7) := if color x = b then v x else u x
    have hw (x) : 0 ≤ w x ∧ w x ≤ 1 := by unfold w; split; exact hv x; exact hu x
    have wo (x) (h : x ∈ O) : w x = u x := by
      simp [w, (in_side _ _).mp (ho h)]
    have we (x) (h : x ∈ E) : w x = v x := by simp [w, (in_side _ _).mp (he h)]
    have hew (x) (h : x ∈ E) (y) (k : y ∈ O) (h' : dist x y = 1) :
        w x + w y ≤ 1 := by rw [we _ h, wo _ k]; exact huv x y h'
    have hr := weighted_bound ho he w hw hew c d L hl
    rwa [sum_congr (rfl : O = O) wo, sum_congr (rfl : E = E) we] at hr
  have h1 := apply_both g f (fun x => (fg x).2) (fun x => (fg x).1)
    (fun x y h => (cross x y h).1) (665+35*j+r) r L
    (by intro A hA B hB hab; unfold r j L; exact_mod_cast (ht A hA B hB hab).1)
  have h2 := apply_both f g (fun x => (fg x).1) (fun x => (fg x).2)
    (fun x y h => (cross x y h).2) (875+35*j+r) (42*j+r)
    (3200*(j+22) + 100*r - 14*(j+22)*O.card - 2*(j+484)*(72-O.card) - L - 1)
    (by
      intro A hA B hB hab
      have hs' := (ht A hA B hB hab).2
      have hi : (875+35*j+r)*B.card + (42*j+r)*A.card + L +
          2*(j+484)*((↑(72-O.card : ℕ)):ℝ) + 14*(j+22)*O.card + 1 ≤
          3200*(j+22) + 100*r := by
        unfold j r L
        exact_mod_cast (Nat.succ_le_iff.mpr hs')
      rw [Nat.cast_sub (by omega)] at hi
      push_cast at hi
      linarith)
  have h3 : (E.card : ℝ) + O.card ≤ 72 := by exact_mod_cast hcard
  have h4 : 0 ≤ j := Nat.cast_nonneg _
  have h5 : (∑ x ∈ O, g x) + 2 * (∑ x ∈ O, (p x)^2) ≤ 3 * (∑ x ∈ O, p x) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨h,h'⟩ := hp x
    unfold g
    rw [min_def]
    split <;> nlinarith
  simp only [f, sum_sub_distrib, ← mul_sum] at h1 h2
  change 1600 ≤ _ + _ + 21 * (∑ x ∈ E, g x) + _ at ha
  have hj := mul_le_mul_of_nonneg_left ha h4
  have hk := mul_le_mul_of_nonneg_left h3 (show 0 ≤ j + 484 by linarith)
  linarith only [h1,h2,h5,hj,hk,hb,congrArg (fun z : ℝ => r * z) hs]

end
end A49.Cube

/-!
## Occupied strings in every local basis
-/

noncomputable section
namespace A49
open OqpA49 Matrix Cube Finset
open scoped ComplexOrder
variable {P : Op 7} {F : Finset (Bits 7)}

theorem pure_support73 (hp : IsQuantumCode 7 25 P) (h0 : ∀ i, response P 25 i = 0)
    (hF : ∀ x ∉ F, ∀ y, P x y = 0) : 73 ≤ F.card := by
  by_contra! h
  have hsum (b : Bool) : (F ∩ side 7 b).card + (F ∩ side 7 (!b)).card = F.card := by
    rw [← card_union_of_disjoint (split_color b F).1,(split_color b F).2]
  obtain ⟨b,hb⟩ : ∃ b, (F ∩ side 7 (!b)).card ≤ 36 := by
    have hs := hsum false
    by_cases h1 : (F ∩ side 7 true).card ≤ 36
    · exact ⟨false,h1⟩
    · exact ⟨true, show (F ∩ side 7 false).card ≤ 36 by simp only [Bool.not_false] at hs; omega⟩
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
  refine contradiction72 ho he (by omega) hb p hp' hed htotal ?_
    (quadratic_cost hp h0 hF (b := b) rfl rfl)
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

/-- At least 73 of 128 basis states have a nonzero projection into the code. -/
theorem support_size73 (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0) :
    73 ≤ F.card := by
  by_cases h : ∀ i, response P 25 i = 0
  · exact pure_support73 hp h hF
  · exact biased_support hp hF h

/-- At least 18 occupied endpoints, hence at least nine pairs,
along each single-bit direction. -/
theorem every_direction73 (hp : IsQuantumCode 7 25 P) (hF : ∀ x ∉ F, ∀ y, P x y = 0)
    (i : Fin 7) : 18 ≤ (F ∩ F.image (toggle i)).card := by
  have ht := support_size73 hp hF
  have hu := card_union_add_card_inter F (F.image (toggle i))
  rw [card_image_of_injective _ (toggle_inj _)] at hu
  have hb := card_le_univ (F ∪ F.image (toggle i))
  have hc : Fintype.card (Bits 7) = 128 := by simp [Bits]
  omega

theorem occupied_bounds73 (hp : IsQuantumCode 7 25 P) :
    73 ≤ (occupied P).card ∧
    ∀ i : Fin 7, 18 ≤ (occupied P ∩ (occupied P).image (toggle i)).card :=
  ⟨support_size73 hp (unoccupied hp),
   every_direction73 hp (unoccupied hp)⟩

end A49
end
