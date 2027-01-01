import Erdos404.Q2Common
open scoped Classical
open Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three.ZeroLift
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 2000000
open Erdos404.Strip
lemma margin {m j : ℕ} (h : 485*(m+87277*m/1000000) ≤ 791*j) :
    (3:ℝ)^m * 3^(87277*m/1000000) ≤ 6^j := by
  rw [← pow_add]
  apply le_of_pow_le_pow_left₀ (by decide : 485 ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm,← pow_mul,mul_comm j]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by decide +kernel : 3^791 ≤ 6^485)) _

lemma numeric {b n k m d v : ℕ} (ho : 500000*(b*n)+2000000*b+500000 ≤ k)
    (hm : k ≤ 2*m+8*b+2) (hv : 2*v ≤ 3*d+2*b) (he : m ≤ v+2*b+1) :
    485*(m+87277*m/1000000) ≤ 791*(d-b*n) := by
  have h : 485*(m+87277*m/1000000)+791*(b*n) ≤ 791*d := by omega
  omega

open Erdos404.Seven in
theorem decay3 (U : Words 3 6) {T k z n s L m : ℕ}
    (ht : k ≤ T+1) (hn : 32 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 3 z k (3*n+8)) (hs : rowVal 3 z s + 2 = L)
    (hl : k/2 ≤ L) (hu : L ≤ k/2+4*(3*n+8)+1) (hm : L+m=k) :
    let E := cell 3 T (3*n+8) (z%3^(3*n+8))
    meanSum U E s m ≤ (E.card:ℝ) / 3^(87277*m/1000000) := by
  intro E
  let b := 3*n+8
  have o := (Sharper.overhead n hn).trans lo.le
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

def rate (k : ℕ) : ℝ := 1/3^(k/2640)

lemma combine {E : Finset ℕ} {f g : ℕ → ℝ} {A B k : ℕ}
    (hf : ∑ w ∈ E, f w ^ 2 ≤ E.card*(3:ℝ)^A)
    (hg : ∑ w ∈ E, g w ≤ E.card/(3:ℝ)^B) (hp : ∀ w, 0 ≤ g w)
    (hd : A+2*(k/2640) ≤ B) :
    ∑ w ∈ E, f w * Real.sqrt (g w) ≤ ∑ _w ∈ E, rate k := by
  rw [sum_const,nsmul_eq_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold rate;positivity)
  have t := sum_mul_sq_le_sq_mul_sq E f (fun w => Real.sqrt (g w))
  simp_rw [Real.sq_sqrt (hp _)] at t
  refine t.trans ((mul_le_mul hf hg (sum_nonneg fun w _ => hp w) (by positivity)).trans ?_)
  have hh : (3:ℝ)^A*(3^(k/2640))^2 ≤ 3^B := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rate
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (E.card:ℝ))]

def reserve (i : ℕ) : ℝ := (5280-(i%2640:ℕ):ℝ)/3^(i/2640)
lemma reserve_step (i : ℕ) : rate (i+1)+reserve (i+1) ≤ reserve i := by
  unfold rate reserve
  by_cases h : i%2640=2639
  · rw [show (i+1)/2640=i/2640+1 by omega,show (i+1)%2640=0 by omega,h,pow_succ]
    push_cast
    field_simp
    norm_num
  rw [show (i+1)/2640=i/2640 by omega,show (i+1)%2640=i%2640+1 by omega]
  push_cast
  exact le_of_eq (by ring)

lemma summable_rate {K : ℕ} (hk : 26400 ≤ K) (M : ℕ) :
    ∑ i ∈ Icc (K+1) M, rate i ≤ 1/4 := by
  by_cases h : K ≤ M
  · have e : ∑ i ∈ Icc (K+1) M, rate i + reserve M ≤ reserve K := by
      induction M,h using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [sum_Icc_succ_top (by omega : K+1 ≤ j+1)]
        linarith only [reserve_step j,ih]
    have hp : 0 ≤ reserve M := by
      have t : ((M%2640:ℕ):ℝ) ≤ 5280 := by exact_mod_cast (by omega : M%2640 ≤ 5280)
      exact div_nonneg (sub_nonneg.mpr t) (by positivity)
    have hu : reserve K ≤ 1/4 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 10 ≤ K/2640)
      unfold reserve
      rw [div_le_iff₀ (by positivity)]
      have n : (0:ℝ) ≤ (K%2640:ℕ) := by positivity
      linarith
    linarith
  rw [Icc_eq_empty_of_lt (by omega : M < K+1),sum_empty]
  norm_num

lemma single_cell {M k n z : ℕ} {N D : ℕ} (hx : M=N+2*D) (hy : 3*M ≤ 4*N) (hk : k ≤ M) (hn : 32 ≤ n)
    (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : z < 3^(3*n+8)) (hc : Caps 3 z k (3*n+8)) (hd : (z:ℤ) ≡ 6 [ZMOD 9]) :
    let E := cell 3 M (3*n+8) z
    ∑ w ∈ E, Slice.wt N D w * Δ M k w ≤ ∑ _w ∈ E, rate k := by
  intro E
  let b := 3*n+8
  have ho : 20000*b*n+50000*b+20000 ≤ k := (Three.overhead n hn).trans lo.le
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
  have ref := Slice.refine_cell hx (by omega : L ≤ N) hk hc (show rowVal 3 z (3*j)+2=L from rfl)
    (by omega : 1 ≤ m) (by omega) eq
  dsimp only at ref en
  rw [Nat.mod_eq_of_lt hz] at ref en
  refine ref.trans (combine (A:=Sharper.budget L b) (B:=87277*m/1000000) ?_ en (power_pos _ _) ?_)
  · rw [norm_cell (by omega : b ≤ L) (by omega : L ≤ M) hz]
    exact mul_le_mul_of_nonneg_left (Sharper.moment_bound hc bk hb hz hd hk small hj hl) (by positivity)
  have slack := (Fast.scale_slack n hn).trans lo.le
  change 16000000*b ≤ k at slack
  unfold Sharper.budget
  omega

lemma wide {M k : ℕ} {N D : ℕ} (hx : M=N+2*D) (hy : 3*M ≤ 4*N) (hk : k ≤ M) (lo : 2147483649 ≤ k) :
    ∑ w ∈ domain M, Slice.wt N D w * Δ M k w ≤ rate k * 3^M := by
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
    Subset.trans (filter_subset _ _) (filter_subset _ _)) (fun w => mul_nonneg (Slice.pos N D w) (abs_nonneg _))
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
  exact ZeroLift.single_cell hx hy hk h1 h2 (scale_bound k) (Nat.mod_lt _ (by positivity)) hc hd


theorem strip {N M D : ℕ} (hx : M=N+2*D) (hl : 2147483648 ≤ N) (hm : N ≤ M)
    (hu : 2640*(D+1)+26400 ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => w ∈ domain M ∧ 1/4 < rho M M w).card:ℝ)*3^2147483648 := by
  let r := fun i w => rho M i w - 1/4
  have osc_eq (i w) : osc r M i w = osc (rho M) M i w := by
    unfold osc r
    simp only [sub_sub_sub_cancel_right]
  have e (w : ℕ) : 1/4 < rho M M w ↔ 0 < r M w := sub_pos.symm
  simp_rw [e]
  refine Reduced.project (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
    r ((filter_subset _ _).trans (filter_subset _ _)) ?_
    (fun _ => congrArg (fun x : ℝ => x-1/4) (rho_mod M (Nat.mod_modEq _ _).symm)) (fun w => (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/4)).trans (rho_max M _ w)) ?_ ?_ ?_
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
  · unfold r
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have card : ((domain M).card:ℝ) ≤ 3^M := by
      have c := card_le_card (show domain M ⊆ range (3^M) from (filter_subset _ _).trans (filter_subset _ _))
      rw [card_range] at c
      exact_mod_cast c
    have t := retention3 (by omega : 2 ≤ M)
    have hh : (1/2:ℝ)*3^M + (domain M).card*(1/4:ℝ) ≤ ∑ w ∈ safe M, rho M M w := by
      linarith only [card,t,pow_nonneg (by norm_num : (0:ℝ) ≤ 3) M]
    refine le_sub_iff_add_le.mpr (hh.trans ?_)
    unfold domain
    rw [sum_filter]
    refine sum_le_sum fun w _ => ?_
    split
    · exact le_rfl
    next h => exact le_of_not_gt fun e => h (digit_of_pos (by omega) e)
  · simp_rw [osc_eq]
    refine (Erdos404.Strip.osc_sum (K:=2147483648) (M:=M) (r:=rho M) (S:=domain M) (c:=Fast.rate) (B:=(3:ℝ)^M)
      (fun i hi => Fast.wide (mem_Icc.mp hi).2 (mem_Icc.mp hi).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (Fast.summable_rate (by decide : 40100 ≤ 2147483648) M) (by positivity)
  · simp_rw [osc_eq]
    have hy : 3*M ≤ 4*N := by omega
    have bound : (∑ i ∈ Icc (N+1) M, rate i)*(3:ℝ)^D ≤ 1/8 := by
      let d := 2640*(D+1)
      refine Slice.price (p:=3) (d:=d) (J:=N-d) (by unfold d;omega) hm rate (fun i => rate i/3) ?_ ?_
      · intro i
        unfold rate d
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2640),pow_add,pow_succ (3:ℝ) D]
        apply le_of_eq;field_simp;norm_num
      · rw [←sum_div]
        linarith only [summable_rate (by unfold d;omega : 26400 ≤ N-d) (M-d)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^D)
    unfold osc
    rw [sum_comm]
    have h := sum_le_sum (s:=Icc (N+1) M) fun i hi =>
      ZeroLift.wide hx hy (mem_Icc.mp hi).2 (by have := (mem_Icc.mp hi).1;omega)
    simp only [Slice.wt,ite_mul,zero_mul,← sum_filter,← mul_sum] at h
    rw [← sum_mul] at h
    refine h.trans ?_
    rw [show (3:ℝ)^M = 3^D*(3^D*3^N) by rw [← pow_add,← pow_add];congr 1;omega]
    linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (3:ℝ)^D*3^N)]



theorem reduced3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 2640 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Reduced.At M)).card:ℝ)/Y := by
  intro M
  let N := Nat.log 3 Y - 1
  have hm : N ≤ M := by unfold M N;omega
  obtain ⟨a,b⟩ := Erdos404.Strip.window (p:=3) (Y:=Y) (by omega)
  have c := strip (M:=M) (N:=N) (D:=Nat.log 3 Y / 2640-12) rfl (by unfold N;omega) hm (by unfold N;omega)
  let A := (range (3^N)).filter fun w => w ∈ domain M ∧ 1/4 < rho M M w
  let B := (Icc 1 Y).filter (Reduced.At M)
  have ht : 2147483648 ≤ M := by unfold M;omega
  have le : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun w => 3*w-6)
    · intro w hw
      obtain ⟨u,v⟩ := mem_filter.mp hw
      obtain ⟨lo,hit⟩ := Reduced.realize ht v.1 v.2
      have q := Nat.mul_lt_mul_of_pos_left (mem_range.mp u) (by decide : 0 < 3)
      rw [←pow_succ'] at q
      change 3^(N+1) ≤ Y at a
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hit⟩
    · intro i hi j hj eq
      have u := (Reduced.realize ht (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2).1
      have v := (Reduced.realize ht (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2).1
      dsimp at eq
      omega
  have hy := (pow_pos (by decide : 0 < 3) _).trans_le a
  have cb : (1/8:ℝ)*3^N ≤ (B.card:ℝ)*3^2147483648 :=
    c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (A.card:ℝ) ≤ B.card) (by positivity))
  exact Many.convert_bound hy b cb
open Erdos404.Three.Reduced
lemma exponents {M L : ℕ} (lo : 2147483649 ≤ L)
    (eq : M = L-1+2*(L/2640-12)) :
    (M+2)*100000 + (L+1)*8734 ≤ 791*(rows M*100000/485) := by
  have h := cap_small (by omega : 2147483648 ≤ M)
  unfold rows
  omega

lemma power {M L Y C : ℕ} (lo : 2147483649 ≤ L)
    (eq : M = L-1+2*(L/2640-12)) (small : Y < 3^(L+1))
    (h : 2^M < 4*(C * 6^(M-rows M))) :
    Y^8734 < C^100000 := by
  have h6 : 6^(rows M) < 3^(M+2)*C := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (6:ℕ)^(M-rows M) from Nat.zero_le _)
    rw [← pow_add,Nat.add_sub_of_le (by unfold rows;omega : rows M ≤ M)]
    rw [show (6:ℕ)^M=3^M*2^M by rw [← mul_pow];rfl,pow_add]
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 3^M)) ?_
    calc
      _ = (3^M*4*C)*6^(M-rows M) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide : 4 ≤ 3^2)))
  have bound : 3^((M+2)*100000+(L+1)*8734) ≤ (6^rows M)^100000 := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 3) (exponents lo eq)).trans ?_
    rw [pow_mul,← pow_mul (6:ℕ)]
    refine (Nat.pow_le_pow_left (by decide +kernel : 3^791 ≤ 6^485) _).trans ?_
    rw [← pow_mul (6:ℕ)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  have hh := bound.trans_lt (Nat.pow_lt_pow_left h6 (by omega : 100000 ≠ 0))
  rw [pow_add,mul_pow,← pow_mul] at hh
  have ht : 3^((L+1)*8734) < C^100000 := Nat.lt_of_mul_lt_mul_left hh
  rw [pow_mul] at ht
  exact (Nat.pow_le_pow_left small.le _).trans_lt ht

open Erdos404.Three.Sharper in
theorem rich3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 2640 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (Sharper.Rich Y M)).card:ℝ)/Y := by
  intro M
  refine (ZeroLift.reduced3 h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨u,U,c,v⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨u,U,ZeroLift.power h rfl (Nat.lt_pow_succ_log_self (by decide : 1 < 3) Y) c,v⟩

end
end Erdos404.Three.ZeroLift
