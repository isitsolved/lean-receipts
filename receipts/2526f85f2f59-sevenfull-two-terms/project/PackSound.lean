import PackTerms
import PackBits
import Mathlib.Tactic.NormNum

/-!
Correctness of the integer sign certificate. The two exponents are encoded
at positions i + s*j, with 0 ≤ i < s. The digit width is chosen solely from
an upper bound for the sum of absolute values. A negative coefficient would
set the leading bit in its block, even after all lower terms have been added.
-/
namespace Pack
open Finset
variable {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → ℕ)

def truncSum (B : ℤ) (q : ℕ) :=
  ∑ i, if f i ≤ q then c i * B^(f i) else 0

theorem trunc_bound {B R : ℤ} (hb : 1 ≤ B) (hm : ∑ i, |c i| < R) (q : ℕ) :
    |truncSum c f B q| < R * B^q := by
  have bp : 0 < B := by omega
  unfold truncSum
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hm (pow_pos bp q))
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  split
  · rename_i hi
    rw [abs_mul,abs_of_nonneg (pow_nonneg bp.le _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi) (abs_nonneg _)
  · rw [abs_zero]
    positivity

theorem block_nonneg {B R : ℤ} (hb : 1 ≤ B) (hbr : B = 2*R)
    (hm : ∑ i, |c i| < R) (q : ℕ)
    (hsmall : (∑ i, c i * B^(f i)) % B^(q+1) < R * B^q) :
    0 ≤ ∑ i ∈ univ.filter (fun i => f i = q), c i := by
  have bp : 0 < B := by omega
  have lt := abs_lt.mp (trunc_bound c f hb hm q)
  have hp : 0 < B^q := pow_pos bp _
  have hm' : ∑ i, |c i| < B := by omega
  have hp' : B^(q+1) = 2 * (R * B^q) := by rw [pow_succ, mul_comm (B^q),hbr,mul_assoc]
  have decomp : (∑ i, c i * B^(f i)) = truncSum c f B q +
      (∑ i, if f i ≤ q then 0 else c i * B^(f i-(q+1))) * B^(q+1) := by
    unfold truncSum
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split
    · ring
    · rename_i hi
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),zero_add]
  rw [decomp,Int.add_mul_emod_self_right] at hsmall
  have nonneg : 0 ≤ truncSum c f B q := by
    by_contra! hneg
    have hj := Int.emod_eq_of_lt (a:=truncSum c f B q + B^(q+1)) (b:=B^(q+1))
      (by omega) (by omega)
    rw [show truncSum c f B q + B^(q+1) = truncSum c f B q + 1 * B^(q+1) by ring,Int.add_mul_emod_self_right] at hj
    omega
  by_contra! hc
  have h1 : (∑ i ∈ univ.filter (fun i => f i = q), c i) * B^q ≤ -1 * B^q :=
    mul_le_mul_of_nonneg_right (by omega) hp.le
  rcases q with _|n
  · have he : truncSum c f B 0 = ∑ i ∈ univ.filter (fun i => f i = 0), c i := by
      rw [truncSum,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.le_zero]
      split
      · rename_i eq; simp [eq]
      · rfl
    omega
  · have he : truncSum c f B (n+1) = truncSum c f B n +
        (∑ i ∈ univ.filter (fun i => f i = n+1), c i) * B^(n+1) := by
      rw [truncSum,truncSum,sum_filter,sum_mul,←sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> try omega

      rw [show f i = n+1 by omega,zero_add]
    have hl := (abs_lt.mp (trunc_bound c f hb hm' n)).2
    rw [←pow_succ'] at hl
    omega

theorem good_nonneg (e : E) (d : ℕ) (h : good e d = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ val x y e := by
  classical
  let w := (mass e).log2 + 2
  let s := wd e + 1
  let B := 2^w
  have hw : 0 < w := by unfold w; omega
  have hb : (1:ℤ) ≤ B := by exact_mod_cast (show 1 ≤ B from Nat.one_le_pow _ 2 (by decide))
  have hbr : (B:ℤ) = 2 * 2^(w-1) := by
    unfold B
    rw [Nat.cast_pow, Nat.cast_ofNat, ←pow_succ',Nat.sub_add_cancel hw]
  obtain ⟨ι,hι,a,b,c,hwid,hm,he,hv⟩ := terms e x y B s
  have hm' : ∑ i, |c i| < (2:ℤ)^(w-1) := by
    rw [hm]
    exact_mod_cast (show mass e < 2^(w-1) from Nat.lt_log2_self)
  let f (i : ι) := a i+s*b i
  have he' : enc (1 <<< w) (1 <<< (s*w)) e = ∑ i, c i * (B:ℤ)^(f i) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,mul_comm s w,pow_mul]
    exact he.symm
  change (decide (0 ≤ enc (1 <<< w) (1 <<< (s*w)) e) &&
     ((enc (1 <<< w) (1 <<< (s*w)) e).toNat >>> (w*2^d) == 0) &&
     (((enc (1 <<< w) (1 <<< (s*w)) e).toNat &&& mask w d) == 0)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,he'] at h
  have hcoeff (q : ℕ) : 0 ≤ ∑ i ∈ univ.filter (fun i => f i = q), c i := by
    apply block_nonneg c f hb hbr hm' q
    have hh := blocks hw h.1.2 h.2 q
    rw [Int.toNat_of_nonneg h.1.1] at hh
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using hh
  rw [←hv,←sum_fiberwise_of_maps_to (g:=f) (t:=univ.image f)
    (fun i hi => mem_image_of_mem f hi)]
  apply sum_nonneg
  intro q hq
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  have h0 : (0:ℝ) ≤ ∑ i ∈ univ.filter (fun i => f i = f j), (c i:ℝ) := by
    exact_mod_cast hcoeff (f j)
  refine (mul_nonneg (mul_nonneg h0 (pow_nonneg hx (a j))) (pow_nonneg hy (b j))).trans_eq ?_
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_filter.mp hi).2
  unfold f at hi'
  have al : a i < s := Nat.lt_succ_of_le (hwid i)
  have ar : a j < s := Nat.lt_succ_of_le (hwid j)
  have ha := congrArg (fun r : ℕ => r % s) hi'
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt al,Nat.mod_eq_of_lt ar] at ha
  have hbb := Nat.eq_of_mul_eq_mul_left (show 0 < s by omega)
    (show s * b i = s * b j by omega)
  rw [ha,hbb]

end Pack
#print axioms Pack.good_nonneg



