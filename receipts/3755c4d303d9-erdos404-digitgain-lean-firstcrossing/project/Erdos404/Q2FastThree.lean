import Erdos404.Q2Beyond
open scoped Classical
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three.Fast
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1600000

-- Retain the scale dependence when bounding the rounding and cell costs.
lemma scale_slack (n : ℕ) (hn : 32 ≤ n) :
    16000000*(3*n+8) ≤ 2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 32+a-1=31+a by omega]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 31 a 1,pow_succ]
    omega

def rate (k : ℕ) : ℝ := 1/3^(k/4010)

lemma combine {E : Finset ℕ} {f g : ℕ → ℝ} {A B k : ℕ}
    (hf : ∑ w ∈ E, f w ^ 2 ≤ E.card*(3:ℝ)^A)
    (hg : ∑ w ∈ E, g w ≤ E.card/(3:ℝ)^B) (hp : ∀ w, 0 ≤ g w)
    (hd : A+2*(k/4010) ≤ B) :
    ∑ w ∈ E, f w * Real.sqrt (g w) ≤ ∑ _w ∈ E, rate k := by
  rw [sum_const,nsmul_eq_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold rate;positivity)
  have t := sum_mul_sq_le_sq_mul_sq E f (fun w => Real.sqrt (g w))
  simp_rw [Real.sq_sqrt (hp _)] at t
  refine t.trans ((mul_le_mul hf hg (sum_nonneg fun w _ => hp w) (by positivity)).trans ?_)
  have hh : (3:ℝ)^A*(3^(k/4010))^2 ≤ 3^B := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rate
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (E.card:ℝ))]

lemma single_cell {M k n z : ℕ} (hk : k ≤ M) (hn : 32 ≤ n)
    (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : z < 3^(3*n+8)) (hc : Caps 3 z k (3*n+8)) (hd : (z:ℤ) ≡ 6 [ZMOD 9]) :
    let E := cell 3 M (3*n+8) z
    ∑ w ∈ E, Δ M k w ≤ ∑ _w ∈ E, rate k := by
  intro E
  let b := 3*n+8
  have ho : 20000*b*n+50000*b+20000 ≤ k := (overhead n hn).trans lo.le
  have hb : 6 ≤ b := by unfold b;omega
  have t := Nat.mul_le_mul_left (20000*b) hn
  have big : 500000*b+500000 ≤ k := by linarith only [ho,hb,t]
  have bk : 8*b+10 ≤ k := by omega
  have small : k < 3^b := hi.trans_lt ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold b;omega)))
  obtain ⟨j,hj,hl,hu⟩ := cross hc bk (T:=k+b) (by omega) (by omega)
  let L := rowVal 3 z (3*j)+2
  let m := k-L
  have eq : L+m=k := by unfold L m;omega
  have up : L ≤ k/2+4*b+1 := by unfold L;omega
  have low : k+b ≤ 2*L := hl
  have en := decay3 alphabet (T:=M) (by omega) hn lo hi hc
    (show rowVal 3 z (3*j)+2=L from rfl) (by omega) up eq
  have ref := refine_cell lift3 hk hc (show rowVal 3 z (3*j)+2=L from rfl)
    (by omega : 1 ≤ m) (by omega) eq
  dsimp only at ref en
  rw [Nat.mod_eq_of_lt hz] at ref en
  refine ref.trans (combine (A:=budget L b) (B:=87*m/1000) ?_ en (power_pos _ _) ?_)
  · rw [norm_cell (by omega : b ≤ L) (by omega : L ≤ M) hz]
    exact mul_le_mul_of_nonneg_left (moment_bound hc bk hb hz hd hk small hj hl) (by positivity)
  have slack := (scale_slack n hn).trans lo.le
  change 16000000*b ≤ k at slack
  unfold budget
  omega

def reserve (i : ℕ) : ℝ := (8020-(i%4010:ℕ):ℝ)/3^(i/4010)
lemma reserve_step (i : ℕ) : rate (i+1)+reserve (i+1) ≤ reserve i := by
  unfold rate reserve
  by_cases h : i%4010=4009
  · rw [show (i+1)/4010=i/4010+1 by omega,show (i+1)%4010=0 by omega,h,pow_succ]
    push_cast
    field_simp
    norm_num
  rw [show (i+1)/4010=i/4010 by omega,show (i+1)%4010=i%4010+1 by omega]
  push_cast
  exact le_of_eq (by ring)

lemma summable_rate {K : ℕ} (hk : 40100 ≤ K) (M : ℕ) :
    ∑ i ∈ Icc (K+1) M, rate i ≤ 1/4 := by
  by_cases h : K ≤ M
  · have e : ∑ i ∈ Icc (K+1) M, rate i + reserve M ≤ reserve K := by
      induction M,h using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [sum_Icc_succ_top (by omega : K+1 ≤ j+1)]
        linarith only [reserve_step j,ih]
    have hp : 0 ≤ reserve M := by
      have t : ((M%4010:ℕ):ℝ) ≤ 8020 := by exact_mod_cast (by omega : M%4010 ≤ 8020)
      exact div_nonneg (sub_nonneg.mpr t) (by positivity)
    have hu : reserve K ≤ 1/4 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 10 ≤ K/4010)
      unfold reserve
      rw [div_le_iff₀ (by positivity)]
      have n : (0:ℝ) ≤ (K%4010:ℕ) := by positivity
      linarith
    linarith
  rw [Icc_eq_empty_of_lt (by omega : M < K+1),sum_empty]
  norm_num

lemma wide {M k : ℕ} (hk : k ≤ M) (lo : 2147483649 ≤ k) :
    ∑ w ∈ domain M, Δ M k w ≤ rate k * 3^M := by
  classical
  let n := scale k
  have hn : 31 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have h1 : 32 ≤ n := by unfold n scale;omega
  have h2 : 2^(n-1) < k := by unfold n scale;simp;omega
  let b := 3*n+8
  have eq : rate k * 3^M = ∑ _w ∈ range (3^M), rate k := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [eq]
  refine parts (b:=b) (show domain M ⊆ range (3^M) from
    Subset.trans (filter_subset _ _) (filter_subset _ _)) (fun _ => abs_nonneg _)
    (fun _ => by unfold rate;positivity) ?_
  intro w hw
  obtain ⟨hs,hp⟩ := mem_filter.mp hw
  have h := (mem_filter.mp hs).2
  let z := w%3^b
  have he : z ≡ w [MOD 3^b] := Nat.mod_modEq _ _
  have hc : Caps 3 z k b := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have a := h i (mem_Icc.mpr ⟨l,r.trans hk⟩)
    have c := Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right r 1)
    have bound : rowJump 3 w i ≤ b := by unfold b n scale at *;omega
    rw [sameJump he l bound]
    exact bound
  have h9 : z ≡ w [MOD 9] :=
    he.of_dvd (show 3^2 ∣ 3^b from pow_dvd_pow _ (by unfold b;omega))
  have hd := (show (z:ℤ) ≡ (w:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans
        hp
  exact single_cell hk h1 h2 (scale_bound k) (Nat.mod_lt _ (by positivity)) hc hd

theorem strip {N M : ℕ} (hl : 2147483648 ≤ N) (hm : N ≤ M)
    (hu : 4010*(M-N+1)+40100 ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => 0 < rho M M w).card:ℝ)*3^2147483648 := by
  refine Erdos404.Strip.transfer (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
    (rho M) ((filter_subset _ _).trans (filter_subset _ _)) ?_
    (fun _ => rho_mod M (Nat.mod_modEq _ _).symm) (rho_max M _) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hs,h9⟩ := mem_filter.mp hw
    have ha : w%3^N ≡ w [MOD 9] :=
      (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ N))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Erdos404.Strip.closed_range (by decide) hm,?_⟩,
      (show ((w%3^N:ℕ):ℤ) ≡ (w:ℤ) [ZMOD 9] from
        Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp ha)).trans h9⟩
    intro i hi
    have e := (mem_filter.mp hs).2 i hi
    have g := Erdos404.Strip.scale_bound (by omega : 65536 ≤ N)
      (by omega : M ≤ 2*N) (mem_Icc.mp hi).2
    rw [Erdos404.Strip.close_jump hm (mem_Icc.mp hi).1 (e.trans g)]
    exact e
  · have t := retention3 (by omega : 2 ≤ M)
    refine le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 7/8)
      (by positivity : 0 ≤ (3:ℝ)^M)) t) ?_
    unfold domain
    rw [sum_filter]
    refine sum_le_sum fun w _ => ?_
    split
    · exact le_rfl
    next h => exact le_of_not_gt fun e => h (digit_of_pos (by omega) e)
  · refine (Erdos404.Strip.osc_sum (K:=2147483648) (M:=M) (r:=rho M) (S:=domain M) (c:=rate) (B:=(3:ℝ)^M)
      (fun i hi => wide (mem_Icc.mp hi).2 (mem_Icc.mp hi).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (summable_rate (by decide : 40100 ≤ 2147483648) M) (by positivity)
  · refine (Erdos404.Strip.osc_sum (K:=N) (M:=M) (r:=rho M) (S:=domain M) (c:=rate) (B:=(3:ℝ)^M)
      (fun i hi => wide (mem_Icc.mp hi).2 (by have := (mem_Icc.mp hi).1;omega))).trans ?_
    let d := 4010*(M-N+1)
    refine Erdos404.Strip.shifted (p:=3) (d:=d) (J:=N-d)
      (by unfold d;omega) hm rate (fun i => rate i/3) ?_ ?_
    · intro i
      unfold rate d
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4010),pow_add,pow_succ (3:ℝ) (M-N)]
      apply le_of_eq;field_simp;norm_num
    · rw [←sum_div]
      linarith only [summable_rate (by unfold d;omega : 40100 ≤ N-d) (M-d)]

end
end Erdos404.Three.Fast

open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Limits
namespace Erdos404.Strip
noncomputable section
attribute [local instance] Three.prime3
set_option maxHeartbeats 800000

theorem beyond3_fast {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    floorRate 3 2147483648 ≤ freq 3 (Nat.log 3 Y + (Nat.log 3 Y / 4010 - 12)) Y := by
  let N := Nat.log 3 Y - 1
  let M := N + (Nat.log 3 Y / 4010 - 12)
  have hm : N ≤ M := by unfold M;omega
  obtain ⟨a,b⟩ := window (p:=3) (Y:=Y) (by omega)
  rw [show (Nat.log 3 Y + (Nat.log 3 Y / 4010 - 12)) = M+1 by unfold M N;omega]
  refine sample (b:=6) (Three.rho M M) a b (Three.Fast.strip (by omega) hm
    (by omega)) ?_
  intro w hw hr
  have lo : 2 ≤ M := by unfold N at hm;omega
  have ht := Three.transfer lo (hw.trans_le (Nat.pow_le_pow_right (by decide) hm)) hr
  have hd := Three.digit_of_pos lo hr
  rw [Int.modEq_iff_dvd] at hd
  exact ⟨by omega,ht.2⟩

end
end Erdos404.Strip
