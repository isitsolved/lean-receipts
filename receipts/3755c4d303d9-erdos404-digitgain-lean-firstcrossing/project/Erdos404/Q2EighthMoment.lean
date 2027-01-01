import Erdos404.Q2EighthBlock
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three.Eighth
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 2000000
variable {z b s L y e : ℕ}

lemma base_lift (hz : z < 3^b) (hb : 8 ≤ b) (hl : b ≤ L)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^8])
    (hc : Caps 3 z s b) (hv : rowVal 3 z s+2=L) (i : Fin (3^(L-b))) :
    Base (point z b i) s L y := by
  have h := at_point z b i
  refine ⟨?_,hb.trans hl,?_,((h.of_dvd (pow_dvd_pow _ hb)).add_right s).trans ha,?_,?_⟩
  · have t := Nat.mul_le_mul_left (3^b) i.isLt
    rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le hl] at t
    unfold point
    omega
  · have h9 : point z b i ≡ z [MOD 9] :=
      h.of_dvd (show 3^2 ∣ 3^b from pow_dvd_pow _ (by omega))
    exact (show (point z b i:ℤ) ≡ (z:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans hd
  · intro j hj
    rw [sameJump h (mem_Icc.mp hj).1 (hc j hj)]
    exact (hc j hj).trans hl
  · rw [sameV h le_rfl hc,hv]

lemma grid (z : ℕ) (hl : b ≤ L) (Q : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin (3^(L-b)), ∑ u : Fin Q, F (point (point z b i) L u) =
    ∑ j : Fin (Q*3^(L-b)), F (point z b j) := by
  rw [sum_comm,← Equiv.sum_comp finProdFinEquiv (fun j => F (point z b j)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  unfold point
  rw [finProdFinEquiv_apply_val]
  dsimp only
  rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le hl,add_assoc]

lemma split_moment (hl : b ≤ L) (z s y e : ℕ) :
    moment z b (s+3) (L+depth y e) =
    ∑ i : Fin (3^(L-b)), (1/(3:ℝ)^(L-b)) *
      ((∑ u : Fin (children y e), rho (s+3) (L+depth y e) (point (point z b i) L u)^2) /
        (children y e : ℝ)) := by
  let F (a : ℕ) := rho (s+3) (L+depth y e) a ^ 2
  have h : 3^(L+depth y e-b) = children y e * 3^(L-b) := by
    rw [size_child,← pow_add,show L+depth y e-b=depth y e+(L-b) by omega]
  have he : (3:ℝ)^(L+depth y e-b) = (children y e : ℝ)*3^(L-b) := by exact_mod_cast h
  change ((∑ j : Fin (3^(L+depth y e-b)), F (point z b j)) / _) = _
  rw [h,he,← mul_sum,← sum_div,grid z hl (children y e) F]
  rw [div_mul_eq_div_div]
  ring

lemma represent (hz : z < 3^b) (hb : 8 ≤ b) (hl : b ≤ L)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^8])
    (hc : Caps 3 z s b) (hv : rowVal 3 z s+2=L) (e : ℕ) :
    ∃ l : List (Parent y e), moment z b s L = (l.map before).sum ∧
      moment z b (s+3) (L+depth y e) = (l.map after).sum := by
  refine ⟨List.ofFn (fun i => actual (base_lift hz hb hl hd ha hc hv i) e
    (1/(3:ℝ)^(L-b)) (by positivity)),?_,?_⟩
  · simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,before_actual]
    rw [← mul_sum,one_div,mul_comm,← div_eq_mul_inv]
    rfl
  · simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,after_actual]
    exact split_moment hl z s y e

lemma moment_max (z b s L : ℕ) (hl : L ≤ 5*b) : moment z b s L ≤ (3:ℝ)^(10*b) := by
  have bound (a : ℕ) : rho s L a ≤ (3:ℝ)^L := by
    have hc : (good s a L).card ≤ 6^s := by
      refine (card_le_univ _).trans ?_
      simp [Draw,Fintype.card_pi]
    unfold rho
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
  unfold moment
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : Fin (3^(L-b)), (3:ℝ)^(10*b) := by
      refine sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (by unfold rho;positivity) (bound (point z b i)) 2
      rw [← pow_mul] at h
      exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = _ := by simp [mul_comm]

theorem factorialMoment (hz : z < 3^b) (hb : 8 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^8])
    (r : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i < r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 162*(∑ i ∈ range r, extra i) ≤ r+162*b) :
    moment z b (s+3*r) (l r) ^ 30000 ≤ (3:ℝ)^(2541*l r+360000*b+8220000) := by
  let M (i : ℕ) := moment z b (s+3*i) (l i)
  have nn (i : ℕ) : 0 ≤ M i := by unfold M moment;positivity
  refine blockChain y r b (l r) M extra (nn r) (nn 0) (moment_max _ _ _ _ hi) hlen hex ?_
  intro i h
  have cap : Caps 3 z (s+3*i) b := by
    intro j hj'
    obtain ⟨lo,up⟩ := mem_Icc.mp hj'
    exact hc j (mem_Icc.mpr ⟨lo,by omega⟩)
  have align : z+(s+3*i) ≡ 3*(y+i) [MOD 3^8] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  unfold M
  rw [hj i h,show s+3*(i+1)=s+3*i+3 by omega]
  exact represent hz hb (hl i h) hd align cap (hv i h.le) (extra i)

open scoped Classical
lemma horizon {a : ℕ} (B : Base a s L y) (R : ℕ) :
    rho (s+R) L a = rho s L a := by
  let T (d : Draw (s+R)) : ℝ := if passes d a L then 1 else 0
  have h : ((good (s+R) a L).card : ℝ) = ∑ d, T d := by
    unfold T good
    rw [sum_boole]
  rw [← Equiv.sum_comp (Fin.appendEquiv s R) T,Fintype.sum_prod_type] at h
  have k : ((good (s+R) a L).card : ℝ) = (6:ℝ)^R * (good s a L).card := by
    rw [h]
    change (∑ p : Draw s, ∑ d : Draw R, T (Fin.append p d)) = _
    simp only [T,prefix_iff B,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    rw [sum_boole]
    simp [good,Draw,Fintype.card_pi]
  unfold rho
  rw [k,pow_add]
  field_simp

theorem fullMoment (hz : z < 3^b) (hb : 8 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^8])
    (r R : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i ≤ r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 162*(∑ i ∈ range r, extra i) ≤ r+162*b) :
    moment z b (s+3*r+R) (l r) ^ 30000 ≤ (3:ℝ)^(2541*l r+360000*b+8220000) := by
  have align : z+(s+3*r) ≡ 3*(y+r) [MOD 3^8] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  have he : moment z b (s+3*r+R) (l r) = moment z b (s+3*r) (l r) := by
    unfold moment
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [horizon (base_lift hz hb (hl r le_rfl) hd align hc (hv r le_rfl) u) R]
  rw [he]
  exact factorialMoment hz hb hd ha r l extra hc hv (fun i h => hl i h.le) hi hj hlen hex

def surplus (y i : ℕ) := rowJump 3 y (i+1) - 5

lemma band_eq (a : ℕ) : band (a%729) = min 4 (padicValNat 3 (a+1)) := by
  have h := padicValNat_dvd_iff_le (p:=3) (n:=1) (by omega : a+1 ≠ 0)
  have h' := padicValNat_dvd_iff_le (p:=3) (n:=2) (by omega : a+1 ≠ 0)
  have h3 := padicValNat_dvd_iff_le (p:=3) (n:=3) (by omega : a+1 ≠ 0)
  have h4 := padicValNat_dvd_iff_le (p:=3) (n:=4) (by omega : a+1 ≠ 0)
  unfold band
  split_ifs <;> omega

lemma threeJump {z s y : ℕ} (h : z+s=3*y) (i : ℕ) :
    rowVal 3 z (s+3*(i+1)) = rowVal 3 z (s+3*i) + depth (y+i) (surplus y i) ∧
    rowJump 3 z (s+3*i+3) = 1 + rowJump 3 y (i+1) := by
  have a : rowJump 3 z (s+3*i+1) = 1 := by
    unfold rowJump
    rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ z+(s+3*i+1))]
  have b : rowJump 3 z (s+3*i+2) = 1 := by
    unfold rowJump
    rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ z+(s+3*i+2))]
  have c : rowJump 3 z (s+3*i+3) = 1 + rowJump 3 y (i+1) := by
    unfold rowJump
    rw [show z+(s+3*i+3)=3*(y+(i+1)) by omega,padicValNat.mul (by decide) (by omega),
      padicValNat.self (by decide : 1<3)]
  refine ⟨?_,c⟩
  rw [show s+3*(i+1)=s+3*i+2+1 by omega,rowVal_succ,c,
    show s+3*i+2=s+3*i+1+1 by omega,rowVal_succ,b,rowVal_succ,a]
  unfold depth surplus rowJump
  rw [band_eq,add_assoc y i 1]
  omega

lemma excess {z s y b r : ℕ} (h : z+s=3*y) (hc : Caps 3 z (s+3*r) b) :
    162*(∑ i ∈ range r, surplus y i) ≤ r+162*b := by
  have cy : Caps 3 y r b := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have v := hc (s+3*j+3) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [(threeJump h j).2] at v
    change rowJump 3 y (j+1) ≤ b
    omega
  have ht := tight (H:=5) (by decide : 3 ≤ 3) cy le_rfl
  have e : ∑ i ∈ range r, surplus y i = ∑ i ∈ Icc 1 r, (rowJump 3 y i-5) := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp
    · intros;omega
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  rw [← e] at ht
  have h' : 162*((∑ i ∈ range r, surplus y i : ℕ):ℝ) ≤ r+162*(b:ℝ) := by
    norm_num at ht
    push_cast
    linarith
  exact_mod_cast h'

def budget (L b : ℕ) := (2541*L+360000*b+8220000)/30000+1

lemma moment_bound {z b k M j : ℕ} (hc : Caps 3 z k b) (hk : 8*b+10 ≤ k)
    (hb : 8 ≤ b) (hz : z < 3^b) (hd : (z:ℤ) ≡ 6 [ZMOD 9])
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
  have t := fullMoment hz hb hd (show z+3*i ≡ 3*y [MOD 3^8] by rw [hy])
    r R l (surplus y) cap (fun _ _ => rfl)
    (fun n _ => by unfold l;have := rowVal_mono (p:=3) (w:=z) (by omega : 3*i ≤ 3*i+3*n);omega)
    (by simp only [l,mul_zero,add_zero];omega)
    (fun n _ => by unfold l;rw [(threeJump hy n).1];omega)
    (by rw [endL];unfold L;omega) (excess hy cap)
  rw [← hr,endL] at t
  apply le_of_pow_le_pow_left₀ (by decide : 30000 ≠ 0) (by positivity)
  rw [← pow_mul]
  exact t.trans (pow_le_pow_right₀ (by norm_num) (by unfold budget;omega))

end
end Erdos404.Three.Eighth
