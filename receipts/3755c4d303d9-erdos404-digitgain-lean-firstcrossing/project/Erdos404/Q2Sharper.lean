import Erdos404.Q2Choices
open scoped Classical
open Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three.Sharper
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 2000000
theorem cycle_bound : cycleNumerator^ 33 < 3^883 * (576^81)^ 33 := by decide +kernel
theorem cycle_power (y : ℕ) : window y 81 ^ 33 ≤ (3:ℝ)^883 := by
  rw [cycle_shift]
  have h := period_check
  rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range fee] at h
  have he : window 0 81 = (cycleNumerator : ℝ)/576^81 := by
    simp only [window,Nat.zero_add,factor3,prod_div_distrib,prod_const,card_range,← Nat.cast_prod,h]
  rw [he, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast cycle_bound.le

theorem window_power (y r : ℕ) :
    window y r ^ 33 ≤ (3:ℝ)^(883*(r/81+1)) := by
  have full (j : ℕ) : window y (81*j) ^ 33 ≤ (3:ℝ)^(883*j) := by
    induction j with
    | zero => simp [window]
    | succ j ih =>
      rw [Nat.mul_succ, window_add, mul_pow, Nat.mul_succ 883, pow_add]
      exact mul_le_mul ih (cycle_power _) (pow_nonneg (zero_le_one.trans (window_one _ _)) _) (by positivity)
  let t := 81*(r/81+1)
  have ht : r ≤ t := by unfold t;omega
  refine le_trans ?_ (full (r/81+1))
  apply pow_le_pow_left₀ (show 0 ≤ window y r from zero_le_one.trans (window_one _ _))
  change window y r ≤ window y t
  conv_rhs => rw [← Nat.add_sub_of_le ht, window_add]
  exact le_mul_of_one_le_right (zero_le_one.trans (window_one _ _)) (window_one _ _)

theorem chain (y r : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (h0 : 0 ≤ M 0)
    (step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i)) :
    M r ^ 33 ≤ (M 0)^ 33 * (3:ℝ)^(33 * ∑ i ∈ range r, extra i) *
      (3:ℝ)^(883*(r/81+1)) := by
  have h : M r ≤ M 0 * (3:ℝ)^(∑ i ∈ range r, extra i) * window y r := by
    induction r with
    | zero => simp [window]
    | succ r ih =>
      have b := ih fun i hi => step i (by omega)
      refine (step r (by omega)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right b (by positivity))
        (zero_le_one.trans (one_factor _))).trans ?_
      unfold window
      rw [sum_range_succ, prod_range_succ, pow_add]
      exact le_of_eq (by ring)
  have up := (show Odd 33 by decide).pow_le_pow.mpr h
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm _ 33] at up
  exact up.trans (mul_le_mul_of_nonneg_left (window_power y r) (by positivity))

theorem blockChain (y r b L : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (hn : 0 ≤ M r) (h0 : 0 ≤ M 0) (hi : M 0 ≤ 3^(10*b))
    (hlen : 9*r ≤ 2*(L+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b)
    (cells : ∀ i < r, ∃ l : List (Parent (y+i) (extra i)),
      M i = (l.map before).sum ∧ M (i+1) = (l.map after).sum) :
    M r ^ 33000 ≤ (3:ℝ)^(2830*L+396000*b+891000) := by
  have step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i) := by
    intro i hi'
    obtain ⟨l,hl,hr⟩ := cells i hi'
    rw [hl,hr]
    clear hl hr
    induction l with
    | nil => simp
    | cons B l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (localStep B) ih
  have h := chain y r M extra h0 step
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi 33) (by positivity)) (by positivity))
  rw [← pow_mul, ← pow_add, ← pow_add] at h'
  have u := pow_le_pow_left₀ (pow_nonneg hn 33) h' 1000
  rw [← pow_mul,← pow_mul] at u
  exact u.trans (pow_le_pow_right₀ (by norm_num) (by omega))

section
variable {z b s L y : ℕ}
theorem factorialMoment (hz : z < 3^b) (hb : 6 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (r : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i < r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b) :
    moment z b (s+3*r) (l r) ^ 33000 ≤ (3:ℝ)^(2830*l r+396000*b+891000) := by
  let M (i : ℕ) := moment z b (s+3*i) (l i)
  have nn (i : ℕ) : 0 ≤ M i := by unfold M moment;positivity
  refine blockChain y r b (l r) M extra (nn r) (nn 0) (moment_max _ _ _ _ hi) hlen hex ?_
  intro i h
  have cap : Caps 3 z (s+3*i) b := by
    intro j hj'
    obtain ⟨lo,up⟩ := mem_Icc.mp hj'
    exact hc j (mem_Icc.mpr ⟨lo,by omega⟩)
  have align : z+(s+3*i) ≡ 3*(y+i) [MOD 3^6] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  unfold M
  rw [hj i h,show s+3*(i+1)=s+3*i+3 by omega]
  exact represent hz hb (hl i h) hd align cap (hv i h.le) (extra i)

theorem fullMoment (hz : z < 3^b) (hb : 6 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (r R : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i ≤ r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b) :
    moment z b (s+3*r+R) (l r) ^ 33000 ≤ (3:ℝ)^(2830*l r+396000*b+891000) := by
  have align : z+(s+3*r) ≡ 3*(y+r) [MOD 3^6] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  have he : moment z b (s+3*r+R) (l r) = moment z b (s+3*r) (l r) := by
    unfold moment
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [horizon (base_lift hz hb (hl r le_rfl) hd align hc (hv r le_rfl) u) R]
  rw [he]
  exact factorialMoment hz hb hd ha r l extra hc hv (fun i h => hl i h.le) hi hj hlen hex

end
def budget (L b : ℕ) := (2830*L+396000*b+891000)/33000+1

lemma moment_bound {z b k M j : ℕ} (hc : Caps 3 z k b) (hk : 8*b+10 ≤ k)
    (hb : 6 ≤ b) (hz : z < 3^b) (hd : (z:ℤ) ≡ 6 [ZMOD 9])
    (hM : k ≤ M) (hk3 : k < 3^b) (hj : 3*j ≤ k)
    (hl : k+b ≤ 2*(rowVal 3 z (3*j)+2)) :
    let L := rowVal 3 z (3*j)+2
    moment z b M L ≤ (3:ℝ)^budget L b := by
  intro L
  obtain ⟨i,hi,hlo,hhi⟩ := cross (T:=2*b) hc hk (by omega) (by omega)
  have ij : i ≤ j := by
    by_contra! h
    have := rowVal_mono (p:=3) (w:=z) (by omega : 3*j ≤ 3*i)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ij
  have hdiv : 3 ∣ z+3*i := by rw [Int.modEq_iff_dvd] at hd;omega
  obtain ⟨y,hy⟩ := hdiv
  let l := fun t => rowVal 3 z (3*i+3*t)+2
  have endL : l r = L := by unfold l L;rw [mul_add]
  have len := rowFloor (z:=z) (hj.trans_lt hk3)
  have cap : Caps 3 z (3*i+3*r) b := by
    intro n hn
    obtain ⟨a,c⟩ := mem_Icc.mp hn
    exact hc n (mem_Icc.mpr ⟨a,by omega⟩)
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le (by omega : 3*i+3*r ≤ M)
  have t := fullMoment hz hb hd (show z+3*i ≡ 3*y [MOD 3^6] by rw [hy])
    r R l (surplus y) cap (fun _ _ => rfl)
    (fun n _ => by unfold l;have := rowVal_mono (p:=3) (w:=z) (by omega : 3*i ≤ 3*i+3*n);omega)
    (by simp only [l,mul_zero,add_zero];omega)
    (fun n _ => by unfold l;rw [(threeJump hy n).1];omega)
    (by rw [endL];unfold L;omega) (excess hy cap)
  rw [← hr,endL] at t
  apply le_of_pow_le_pow_left₀ (by decide : 33000 ≠ 0) (by positivity)
  rw [← pow_mul]
  exact t.trans (pow_le_pow_right₀ (by norm_num) (by unfold budget;omega))

lemma overhead (n : ℕ) (hn : 32 ≤ n) :
    let b := 3*n+8
    500000*b*n+2000000*b+500000 ≤ 2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  rw [show 32+a-1=31+a by omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 31 a 1,pow_succ]
    nlinarith

lemma margin {m j : ℕ} (h : 485*(m+8727*m/100000) ≤ 791*j) :
    (3:ℝ)^m * 3^(8727*m/100000) ≤ 6^j := by
  rw [← pow_add]
  apply le_of_pow_le_pow_left₀ (by decide : 485 ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm,← pow_mul,mul_comm j]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by decide +kernel : 3^791 ≤ 6^485)) _

lemma numeric {b n k m d v : ℕ} (ho : 500000*(b*n)+2000000*b+500000 ≤ k)
    (hm : k ≤ 2*m+8*b+2) (hv : 2*v ≤ 3*d+2*b) (he : m ≤ v+2*b+1) :
    485*(m+8727*m/100000) ≤ 791*(d-b*n) := by
  have h : 485*(m+8727*m/100000)+791*(b*n) ≤ 791*d := by omega
  omega

open Erdos404.Seven in
theorem decay3 (U : Words 3 6) {T k z n s L m : ℕ}
    (ht : k ≤ T+1) (hn : 32 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 3 z k (3*n+8)) (hs : rowVal 3 z s + 2 = L)
    (hl : k/2 ≤ L) (hu : L ≤ k/2+4*(3*n+8)+1) (hm : L+m=k) :
    let E := cell 3 T (3*n+8) (z%3^(3*n+8))
    meanSum U E s m ≤ (E.card:ℝ) / 3^(8727*m/100000) := by
  intro E
  let b := 3*n+8
  have o := (overhead n hn).trans lo.le
  rw [mul_assoc 500000] at o
  have hc : m ≤ (2*b+1)*2^n := (show m ≤ 2^n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have sv := rowVal_ge_self 3 z s
  have hv := valUpper hz (by omega : s ≤ k)
  have hcap : Caps 3 z (k-2) b := fun i h => hz i (mem_Icc.mpr
    ⟨(mem_Icc.mp h).1,le_trans (mem_Icc.mp h).2 (Nat.sub_le _ _)⟩)
  obtain ⟨t,hst,htk,hd,hj⟩ := iterateJ U (by omega : k-2 ≤ T+1) hcap
    (by unfold b;omega) le_rfl n (s:=s) (k:=m) (by omega) hc (by omega)
  have tv := rowVal_ge_self 3 z t
  have v := valUpper (z:=z+s) (k:=t-s) (b:=b) (i:=t-s) (by
    intro i h
    obtain ⟨l,r⟩ := mem_Icc.mp h
    rw [addJump]
    exact hz _ (mem_Icc.mpr ⟨by omega,by omega⟩)) le_rfl
  have eq := rowVal_add 3 z s (t-s)
  rw [Nat.add_sub_of_le hst] at eq
  dsimp only [b] at *
  refine hj.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact margin (m:=m) (numeric o (by omega) v (by omega))

end
end Erdos404.Three.Sharper
