import Erdos404.Q2Slice
open scoped Classical
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset Erdos404.Foundations
  Erdos404.MultiRowLifting Erdos404.OddPrimePositiveMeasure
namespace Erdos404.Three.Many
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1800000
open Erdos404.Strip

theorem strip {N M D : ℕ} (hx : M=N+2*D) (hl : 2147483648 ≤ N) (hm : N ≤ M)
    (hu : 4010*(D+1)+40100 ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => 1/4 < rho M M w).card:ℝ)*3^2147483648 := by
  let r := fun i w => rho M i w - 1/4
  have osc_eq (i w) : osc r M i w = osc (rho M) M i w := by
    unfold osc r
    simp only [sub_sub_sub_cancel_right]
  have e (w : ℕ) : 1/4 < rho M M w ↔ 0 < r M w := sub_pos.symm
  simp_rw [e]
  refine Slice.project (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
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
    have bound : (∑ i ∈ Icc (N+1) M, Fast.rate i)*(3:ℝ)^D ≤ 1/8 := by
      let d := 4010*(D+1)
      refine Slice.price (p:=3) (d:=d) (J:=N-d) (by unfold d;omega) hm Fast.rate (fun i => Fast.rate i/3) ?_ ?_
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
    simp only [Slice.wt,ite_mul,zero_mul,← sum_filter,← mul_sum] at h
    rw [← sum_mul] at h
    refine h.trans ?_
    rw [show (3:ℝ)^M = 3^D*(3^D*3^N) by rw [← pow_add,← pow_add];congr 1;omega]
    linarith only [mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (3:ℝ)^D*3^N)]


lemma select_inj {M : ℕ} : Function.Injective (@selected M) := by
  have sub (i : Fin 6) : word i ⊆ range 3 := alphabet.sub i
  have imp (d e : Draw M) (h : selected d = selected e) (j : Fin M) :
      word (d j) ⊆ word (e j) := by
    intro x hx
    have a : j.val*3+x ∈ selected d :=
      mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩
    rw [h] at a
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
    obtain ⟨y,hy,eq⟩ := mem_image.mp hi
    have u := mem_range.mp (sub _ hx)
    have v := mem_range.mp (sub _ hy)
    have ij : i=j := Fin.ext (by omega)
    rwa [← ij,show x=y by omega]
  intro d e h
  funext j
  have E := Subset.antisymm (imp d e h j) (imp e d h.symm j)
  apply sep
  unfold code
  rw [E,sub_self]
  exact dvd_zero _

def indices {M : ℕ} (x : ℕ) (d : Draw M) :=
  (insert 2 (insert 5 ((selected d).image (6+·)))).image (x+·)

lemma inj {M : ℕ} (x : ℕ) : Function.Injective (indices (M:=M) x) := by
  intro d e h
  apply select_inj
  have test (u : Draw M) (i : ℕ) : i ∈ selected u ↔ x+(6+i) ∈ indices x u := by
    constructor
    · intro hi
      exact mem_image.mpr ⟨6+i,mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩)),rfl⟩
    · intro hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hi
      rcases mem_insert.mp hj with h|h
      · omega
      rcases mem_insert.mp h with h|h
      · omega
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      rwa [show i=k by omega]
  ext i
  rw [test d,h,← test e]

def ManyAt (M x : ℕ) := ∃ U : Finset (Finset ℕ), 2^M < 4*U.card ∧
    ∀ S ∈ U, (∀ n ∈ S, x < n ∧ n ≤ x+3*M+5) ∧ 3^(padicValNat 3 x.factorial + (M+1)) ∣
      x.factorial + ∑ n ∈ S, n.factorial

lemma realize {M w : ℕ} (hM : 2 ≤ M) (hr : 1/4 < rho M M w) :
    6 < 3*w ∧ ManyAt M (3*w-6) := by
  have digit := digit_of_pos hM (lt_trans (by norm_num) hr)
  rw [Int.modEq_iff_dvd] at digit
  let x := 3*w-6
  refine ⟨by omega,(fibre M M w).image (indices x),?_,?_⟩
  · rw [card_image_of_injective _ (inj x)]
    rw [rho_fibre] at hr
    rw [show (6:ℝ)^M = 3^M*2^M by rw [← mul_pow];norm_num] at hr
    have t : (2:ℝ)^M < 4*(fibre M M w).card := by
      field_simp at hr
      linarith
    exact_mod_cast t
  intro S hS
  obtain ⟨d,h,rfl⟩ := mem_image.mp hS
  let S := selected d
  have eq := (mem_filter.mp h).2
  have hx : (x:ℤ) = 3*(w:ℤ)-6 := by unfold x;omega
  let T := insert 2 (insert 5 (S.image (6+·)))
  have pos : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · decide
    rcases mem_insert.mp a with rfl|a
    · decide
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    omega
  have ht : (3:ℤ)^(M+1) ∣ 1+∑ i ∈ T, risingProd (x:ℤ) i := by
    have ne : 5 ∉ S.image (6+·) := by simp;intros;omega
    have ne2 : 2 ∉ insert 5 (S.image (6+·)) := by simp;intros;omega
    unfold T
    rw [sum_insert ne2,sum_insert ne,sum_image (by intro a _ b _ he;dsimp at he;omega),← add_assoc,← add_assoc,hx]
    simp_rw [risingProd_add (3*(w:ℤ)-6) 6,Nat.cast_ofNat,sub_add_cancel]
    rw [← mul_sum,normalize,pow_succ']
    exact mul_dvd_mul (dvd_refl _) eq
  have gt : ∀ n ∈ T.image (x+·), x < n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := pos i hi
    omega
  have bounded : ∀ n ∈ T.image (x+·), x < n ∧ n ≤ x+3*M+5 := by
    intro n hn
    refine ⟨gt n hn,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rcases mem_insert.mp hi with rfl|h
    · omega
    rcases mem_insert.mp h with rfl|h
    · omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    have hz' := mem_range.mp (show z ∈ range 3 from alphabet.sub (d u) hz)
    omega
  refine ⟨bounded,(factorial_sum_div_iff (p:=3) x (M+1) _ gt).mpr ?_⟩
  rw [sum_image (by intro a _ b _ he;dsimp at he;omega)]
  simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using ht


lemma convert_bound {K N Y B : ℕ} (hy : 0 < Y) (b : Y < 3^(N+2))
    (cb : (1/8:ℝ)*3^N ≤ (B:ℝ)*3^K) : floorRate 3 K ≤ (B:ℝ)/Y := by
  rw [floorRate, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have upper : (Y:ℝ) ≤ (3:ℝ)^(N+2) := by exact_mod_cast b.le
  refine upper.trans ?_
  rw [Nat.cast_ofNat,pow_add,pow_add]
  linarith only [cb]

theorem many3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 4010 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (ManyAt M)).card:ℝ)/Y := by
  intro M
  let N := Nat.log 3 Y - 1
  have hm : N ≤ M := by unfold M N;omega
  obtain ⟨a,b⟩ := Erdos404.Strip.window (p:=3) (Y:=Y) (by omega)
  have c := strip (M:=M) (N:=N) (D:=Nat.log 3 Y / 4010-12) rfl (by unfold N;omega) hm (by unfold N;omega)
  let A := (range (3^N)).filter fun w => 1/4 < rho M M w
  let B := (Icc 1 Y).filter (ManyAt M)
  have ht : 2 ≤ M := by unfold M;omega
  have le : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun w => 3*w-6)
    · intro w hw
      obtain ⟨u,v⟩ := mem_filter.mp hw
      obtain ⟨lo,hit⟩ := realize ht v
      have q := Nat.mul_lt_mul_of_pos_left (mem_range.mp u) (by decide : 0 < 3)
      rw [←pow_succ'] at q
      change 3^(N+1) ≤ Y at a
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hit⟩
    · intro i hi j hj eq
      have u := (realize ht (mem_filter.mp hi).2).1
      have v := (realize ht (mem_filter.mp hj).2).1
      dsimp at eq
      omega
  have hy := (pow_pos (by decide : 0 < 3) _).trans_le a
  have cb : (1/8:ℝ)*3^N ≤ (B.card:ℝ)*3^2147483648 :=
    c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (A.card:ℝ) ≤ B.card) (by positivity))
  exact convert_bound hy b cb
end
end Erdos404.Three.Many
