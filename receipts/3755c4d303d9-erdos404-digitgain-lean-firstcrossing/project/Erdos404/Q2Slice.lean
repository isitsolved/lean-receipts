import Erdos404.Q2FastThree
open scoped Classical
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three.Slice
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1800000

-- The rescaled indicator has unit mean square on each precision-L cell.
def wt (N D w : ℕ) : ℝ := if w < 3^N then 3^D else 0

lemma pos (N D w) : 0 ≤ wt N D w := by unfold wt; split <;> positivity

lemma norm {M L N D a : ℕ} (hm : M=N+2*D) (hl : L ≤ N) (ha : a < 3^L) :
    ∑ w ∈ cell 3 M L a, (wt N D w)^2 = (3:ℝ)^(M-L) := by
  have sub : ((cell 3 M L a).filter fun w => w < 3^N) = cell 3 N L a := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : N ≤ M)
    ext w
    simp only [cell,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans_le e,h.2⟩,h.1⟩⟩
  unfold wt
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  rw [← sum_filter,sub,cell_sum N L a hl ha,sum_const,card_range,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add]
  congr 1
  omega

lemma block_bound {M L a b s m R N D : ℕ} (hx : M=N+2*D) (hn : L ≤ N) (p : Draw s) (hc : Caps 3 a s b)
    (hs : rowVal 3 a s+2=L) (ha : a < 3^L) (hb : m+1+b ≤ L)
    (hj : L+m+1 ≤ M) (hr : m+1 ≤ R) (hp : (3:ℤ)^L ∣ equation (selected p) a) :
    ∑ w ∈ cell 3 M L a, wt N D w * |block p R (L+m) w| ≤
      (6:ℝ)^R * 3^M * Real.sqrt (power s (m+1) a) := by
  have h := sum_mul_sq_le_sq_mul_sq (cell 3 M L a) (wt N D)
    (fun w => |block p R (L+m) w|)
  simp only [sq_abs] at h
  rw [variance p hc hs ha hb hj hr hp,
    Slice.norm hx hn ha] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans (le_of_eq ?_)
  rw [mul_pow,Real.sq_sqrt (power_pos _ _ _)]
  have e : (3:ℝ)^(M-L)*3^L = 3^M := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  calc
    _ = (6^R:ℝ)^2 * (3^(M-L)*3^L) * 3^M * power s (m+1) a := by ring
    _ = _ := by rw [e];ring
lemma block_all {M L a b s m R N D : ℕ} (hx : M=N+2*D) (hn : L ≤ N) (p : Draw s) (hc : Caps 3 a s b)
    (hs : rowVal 3 a s+2=L) (ha : a < 3^L) (hb : m+1+b ≤ L)
    (hj : L+m+1 ≤ M) (hr : m+1 ≤ R) :
    ∑ w ∈ cell 3 M L a, wt N D w * |block p R (L+m) w| ≤
      (3:ℝ)^(M-L) * (∑ d : Draw R, weight (Fin.append p d) L a) * Real.sqrt (power s (m+1) a) := by
  have h (d : Draw R) : weight (Fin.append p d) L a = weight p L a := by
    unfold weight pulse
    simp only [append_mod p d a hs]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Draw,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hp : (3:ℤ)^L ∣ equation (selected p) a
  · have he : weight p L a = 3^L := if_pos hp
    rw [he,mul_left_comm ((3:ℝ)^(M-L)),← pow_add,Nat.sub_add_cancel (by omega)]
    exact block_bound hx hn p hc hs ha hb hj hr hp
  have he : weight p L a = 0 := if_neg hp
  have hz (w) (hw : w ∈ cell 3 M L a) : |block p R (L+m) w| = 0 := by
    have hv (d : Draw R) (j : ℕ) (hL : L ≤ j) : weight (Fin.append p d) j w = 0 := by
      apply if_neg
      intro hh
      exact hp ((append_mod p d a hs).mp (on_root _ hL (mem_filter.mp hw).2 hh))
    rw [abs_eq_zero]
    apply sum_eq_zero
    intro d _
    rw [inc,hv d _ (by omega),hv d _ (by omega),sub_self]
  rw [sum_eq_zero (fun w hw => by rw [hz w hw,mul_zero]),he,mul_zero,mul_zero,zero_mul]


def Lift (N D : ℕ) := ∀ M k s L m b a : ℕ, M=N+2*D → L ≤ N →
    k ≤ M → 1 ≤ m → m+b ≤ L → L+m=k →
    a < 3^L → Caps 3 a s b → rowVal 3 a s + 2 = L →
    (∑ w ∈ cell 3 M L a, wt N D w * Δ M k w) ≤
      (3:ℝ)^(M-L) * rho M L a * Real.sqrt (power s m a)

theorem lift3 (N D : ℕ) : Lift N D := by
  intro M k s L m b a hx hn hk hm hb eq ha hc hs
  have h := rowVal_ge_self 3 a s
  obtain ⟨R,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ M)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst k
  rw [Nat.succ_eq_add_one,← Nat.add_assoc]
  let B := cell 3 (s+R) L a
  let c := 1/(6:ℝ)^(s+R)
  have he (w : ℕ) : Δ (s+R) (L+m+1) w = c * |∑ p : Draw s, block p R (L+m) w| := by
    unfold Δ
    rw [Nat.add_sub_cancel,rho_sum,rho_sum,← mul_sub,abs_mul,abs_of_nonneg (by positivity),
      ← sum_sub_distrib,split_draw s R]
    rfl
  simp_rw [he, mul_left_comm (wt N D _) c]
  rw [← mul_sum]
  have ht := sum_le_sum (s:=B) (fun w _ => mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs
    (fun p : Draw s => block p R (L+m) w) univ) (pos N D w))
  conv_rhs at ht => simp only [mul_sum]; rw [sum_comm]
  have u := ht.trans (sum_le_sum (fun p _ => block_all hx hn p hc hs ha hb hk (by omega : m+1 ≤ R)))
  refine (mul_le_mul_of_nonneg_left u (by unfold c;positivity : 0 ≤ c)).trans ?_
  rw [← sum_mul,← mul_sum,rho_sum,split_draw s R]
  unfold c
  exact le_of_eq (by ring)

lemma refine_cell {M k z b s L m : ℕ} {N D : ℕ} (hproj : M=N+2*D) (hn : L ≤ N) (hk : k ≤ M)
    (hz : Caps 3 z k b) (hs : rowVal 3 z s + 2 = L)
    (hm : 1 ≤ m) (hb : m+b ≤ L) (eq : L+m=k)
    :
    let E := cell 3 M b (z%3^b)
    ∑ w ∈ E, wt N D w * Δ M k w ≤ ∑ w ∈ E, rho M L w * Real.sqrt (power s m w) := by
  intro E
  have sk := rowVal_ge_self 3 z s
  refine parts (b:=L) (Subset.refl E) (fun w => mul_nonneg (pos N D w) (abs_nonneg _))
    (fun w => mul_nonneg (rho_nonneg _ _ _) (Real.sqrt_nonneg _)) ?_
  intro x hx B
  let a := x%3^L
  have ha : a < 3^L := Nat.mod_lt _ (by positivity)
  have he : a ≡ z [MOD 3^b] := by
    unfold Nat.ModEq a
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : b ≤ L))]
    exact (mem_filter.mp hx).2
  have be : B = cell 3 M L a := by
    ext w
    simp only [B,E,cell,mem_filter,a]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega : b ≤ L))
        (show w ≡ x [MOD 3^L] from h.2)).trans (show x ≡ z [MOD 3^b] from (mem_filter.mp hx).2)⟩,h.2⟩⟩
  have hc : Caps 3 a s b := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have e := hz i (mem_Icc.mpr ⟨l,by omega⟩)
    rw [sameJump he l e]
    exact e
  rw [be]
  refine (lift3 N D M k s L m b a hproj hn hk hm hb eq ha hc (by rw [sameV he (by omega : s ≤ k) hz];exact hs)).trans ?_
  rw [cell_sum _ _ _ (by omega) ha]
  have e (j : ℕ) : a+3^L*j ≡ a [MOD 3^L] := by simp [Nat.ModEq]
  have g (j : ℕ) : rho M L (a+3^L*j) * Real.sqrt (power s m (a+3^L*j)) =
      rho M L a * Real.sqrt (power s m a) := by
    rw [power_eq (by omega : m ≤ L) (show (a+3^L*j)%3^L=a by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]),
      rho_mod M (e j)]
  simp_rw [g]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

end
end Erdos404.Three.Slice
open scoped Classical
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three.Slice
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1800000
open Erdos404.Three.Fast
lemma single_cell {M k n z : ℕ} {N D : ℕ} (hx : M=N+2*D) (hy : 3*M ≤ 4*N) (hk : k ≤ M) (hn : 32 ≤ n)
    (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : z < 3^(3*n+8)) (hc : Caps 3 z k (3*n+8)) (hd : (z:ℤ) ≡ 6 [ZMOD 9]) :
    let E := cell 3 M (3*n+8) z
    ∑ w ∈ E, wt N D w * Δ M k w ≤ ∑ _w ∈ E, Fast.rate k := by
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
  have ref := Slice.refine_cell hx (by omega : L ≤ N) hk hc (show rowVal 3 z (3*j)+2=L from rfl)
    (by omega : 1 ≤ m) (by omega) eq
  dsimp only at ref en
  rw [Nat.mod_eq_of_lt hz] at ref en
  refine ref.trans (Fast.combine (A:=budget L b) (B:=87*m/1000) ?_ en (power_pos _ _) ?_)
  · rw [norm_cell (by omega : b ≤ L) (by omega : L ≤ M) hz]
    exact mul_le_mul_of_nonneg_left (moment_bound hc bk hb hz hd hk small hj hl) (by positivity)
  have slack := (scale_slack n hn).trans lo.le
  change 16000000*b ≤ k at slack
  unfold budget
  omega

lemma wide {M k : ℕ} {N D : ℕ} (hx : M=N+2*D) (hy : 3*M ≤ 4*N) (hk : k ≤ M) (lo : 2147483649 ≤ k) :
    ∑ w ∈ domain M, wt N D w * Δ M k w ≤ Fast.rate k * 3^M := by
  classical
  let n := scale k
  have hn : 31 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have h1 : 32 ≤ n := by unfold n scale;omega
  have h2 : 2^(n-1) < k := by unfold n scale;simp;omega
  let b := 3*n+8
  have eq : Fast.rate k * 3^M = ∑ _w ∈ range (3^M), Fast.rate k := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [eq]
  refine parts (b:=b) (show domain M ⊆ range (3^M) from
    Subset.trans (filter_subset _ _) (filter_subset _ _)) (fun w => mul_nonneg (pos N D w) (abs_nonneg _))
    (fun _ => by unfold Fast.rate;positivity) ?_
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
  exact Slice.single_cell hx hy hk h1 h2 (scale_bound k) (Nat.mod_lt _ (by positivity)) hc hd


open Erdos404.Strip
lemma project {p K N M : ℕ} (hp : 0 < p) (hk : K ≤ N) (hm : N ≤ M)
    (S : Finset ℕ) (r : ℕ → ℕ → ℝ)
    (hs : S ⊆ range (p^M)) (closed : ∀ w ∈ S, w%p^N ∈ S)
    (modulo : ∀ w, r N w = r N (w%p^N))
    (maxr : ∀ w, r K w ≤ (p:ℝ)^K)
    (mass : (1/2:ℝ)*p^M ≤ ∑ w ∈ S, r M w)
    (early : ∑ w ∈ S, osc r M K w ≤ (1/4:ℝ)*p^M)
    (late : ∑ w ∈ (S.filter fun w => w < p^N), osc r M N w ≤ (1/8:ℝ)*p^N) :
    (1/8:ℝ)*p^N ≤ (((range (p^N)).filter fun w => 0 < r M w).card:ℝ)*p^K := by
  let f := fun w => (if 0 < r M w then (p:ℝ)^K else 0) +
    (if w ∈ S then osc r M N w else 0)
  have g (w) : 0 ≤ f w := by
    unfold f osc
    split_ifs <;> positivity
  have a (w) (hw : w ∈ S) : r M w ≤ osc r M K w + f (w%p^N) := by
    unfold f
    rw [if_pos (closed w hw)]
    have ho : 0 ≤ osc r M N (w%p^N) := sum_nonneg fun _ _ => abs_nonneg _
    split
    · linarith only [maxr w,ho,(le_abs_self _).trans (Erdos404.Strip.telescope r (hk.trans hm) w)]
    next he =>
      have sub : osc r M N w ≤ osc r M K w := sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc (by omega) le_rfl) (by intros;exact abs_nonneg _)
      linarith only [he,modulo w,(le_abs_self _).trans ((Erdos404.Strip.telescope r hm w).trans sub),
        (neg_le_abs _).trans (Erdos404.Strip.telescope r hm (w%p^N))]
  have t := sum_le_sum a
  rw [sum_add_distrib] at t
  have u := sum_le_sum_of_subset_of_nonneg (f:=fun w => f (w%p^N)) hs (fun _ _ _ => g _)
  rw [wrap hp hm] at u
  have l : ∑ w ∈ range (p^N), f w ≤
      (((range (p^N)).filter fun w => 0 < r M w).card:ℝ)*p^K + (1/8:ℝ)*p^N := by
    unfold f
    rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul]
    have idS : ((range (p^N)).filter fun w => w ∈ S) = (S.filter fun w => w < p^N) := by
      ext w
      simp only [mem_filter,mem_range,and_comm]
    rw [idS]
    exact add_le_add_right late _
  have e : (p:ℝ)^(M-N)*p^N = p^M := by rw [←pow_add,Nat.sub_add_cancel hm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^(M-N))
  linarith only [mass,t,u,early,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (p:ℝ)^(M-N)),e]

lemma price {p N M d J D : ℕ} (e : J+d = N) (_h : N ≤ M) (c : ℕ → ℝ)
    (c₀ : ℕ → ℝ) (hs : ∀ i, c (i+d)*(p:ℝ)^D ≤ c₀ i)
    (hb : ∑ i ∈ Icc (J+1) (M-d), c₀ i ≤ 1/8) :
    (∑ i ∈ Icc (N+1) M, c i)*(p:ℝ)^D ≤ (1/8:ℝ) := by
  have t : (∑ i ∈ Icc (N+1) M, c i)*(p:ℝ)^D =
      ∑ i ∈ Icc (J+1) (M-d), c (i+d)*(p:ℝ)^D := by
    rw [sum_mul]
    refine sum_bij (fun i _ => i-d) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi ⊢;omega
    · intro i hi j hj g;rw [mem_Icc] at hi hj;omega
    · intro i hi;rw [mem_Icc] at hi;exact ⟨i+d,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi;rw [mem_Icc] at hi;rw [Nat.sub_add_cancel (by omega : d ≤ i)]
  exact t.le.trans ((sum_le_sum fun i _ => hs i).trans hb)
theorem strip {N M D : ℕ} (hx : M=N+2*D) (hl : 2147483648 ≤ N) (hm : N ≤ M)
    (hu : 4010*(D+1)+40100 ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => 0 < rho M M w).card:ℝ)*3^2147483648 := by
  refine project (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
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
  · refine (Erdos404.Strip.osc_sum (K:=2147483648) (M:=M) (r:=rho M) (S:=domain M) (c:=Fast.rate) (B:=(3:ℝ)^M)
      (fun i hi => Fast.wide (mem_Icc.mp hi).2 (mem_Icc.mp hi).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (Fast.summable_rate (by decide : 40100 ≤ 2147483648) M) (by positivity)
  · have hy : 3*M ≤ 4*N := by omega
    have bound : (∑ i ∈ Icc (N+1) M, Fast.rate i)*(3:ℝ)^D ≤ 1/8 := by
      let d := 4010*(D+1)
      refine price (p:=3) (d:=d) (J:=N-d) (by unfold d;omega) hm Fast.rate (fun i => Fast.rate i/3) ?_ ?_
      · intro i
        unfold Fast.rate d
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4010),pow_add,pow_succ (3:ℝ) D]
        apply le_of_eq;field_simp;norm_num
      · rw [←sum_div]
        linarith only [Fast.summable_rate (by unfold d;omega : 40100 ≤ N-d) (M-d)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^D)
    unfold osc
    rw [sum_comm]
    have h := sum_le_sum (s:=Icc (N+1) M) fun i hi =>
      Slice.wide hx hy (mem_Icc.mp hi).2 (by have := (mem_Icc.mp hi).1;omega)
    simp only [wt,ite_mul,zero_mul,← sum_filter,← mul_sum] at h
    rw [← sum_mul] at h
    refine h.trans ?_
    rw [show (3:ℝ)^M = 3^D*(3^D*3^N) by rw [← pow_add,← pow_add];congr 1;omega]
    linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (3:ℝ)^D*3^N)]

end
end Erdos404.Three.Slice
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Limits
namespace Erdos404.Strip
noncomputable section
attribute [local instance] Three.prime3
set_option maxHeartbeats 800000

theorem beyond3_slice {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    floorRate 3 2147483648 ≤ freq 3 (Nat.log 3 Y + 2*(Nat.log 3 Y / 4010 - 12)) Y := by
  let N := Nat.log 3 Y - 1
  let M := N + 2*(Nat.log 3 Y / 4010 - 12)
  have hm : N ≤ M := by unfold M;omega
  obtain ⟨a,b⟩ := window (p:=3) (Y:=Y) (by omega)
  rw [show (Nat.log 3 Y + 2*(Nat.log 3 Y / 4010 - 12)) = M+1 by unfold M N;omega]
  refine sample (b:=6) (Three.rho M M) a b (Three.Slice.strip (D:=Nat.log 3 Y / 4010 - 12) rfl (by omega) hm
    (by omega)) ?_
  intro w hw hr
  have lo : 2 ≤ M := by unfold N at hm;omega
  have ht := Three.transfer lo (hw.trans_le (Nat.pow_le_pow_right (by decide) hm)) hr
  have hd := Three.digit_of_pos lo hr
  rw [Int.modEq_iff_dvd] at hd
  exact ⟨by omega,ht.2⟩

end
end Erdos404.Strip
