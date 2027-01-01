import Erdos404.Q2Many
open scoped Classical
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset Erdos404.Foundations
  Erdos404.MultiRowLifting Erdos404.OddPrimePositiveMeasure
namespace Erdos404.Three.Reduced
noncomputable section
attribute [local instance] prime3
set_option maxHeartbeats 1800000
open Erdos404.Strip

open Erdos404.Three.Many
lemma project {p K N M : ℕ} (hp : 0 < p) (hk : K ≤ N) (hm : N ≤ M)
    (S : Finset ℕ) (r : ℕ → ℕ → ℝ)
    (hs : S ⊆ range (p^M)) (closed : ∀ w ∈ S, w%p^N ∈ S)
    (modulo : ∀ w, r N w = r N (w%p^N))
    (maxr : ∀ w, r K w ≤ (p:ℝ)^K)
    (mass : (1/2:ℝ)*p^M ≤ ∑ w ∈ S, r M w)
    (early : ∑ w ∈ S, osc r M K w ≤ (1/4:ℝ)*p^M)
    (late : ∑ w ∈ (S.filter fun w => w < p^N), osc r M N w ≤ (1/8:ℝ)*p^N) :
    (1/8:ℝ)*p^N ≤ (((range (p^N)).filter fun w => w ∈ S ∧ 0 < r M w).card:ℝ)*p^K := by
  let f := fun w => (if w ∈ S ∧ 0 < r M w then (p:ℝ)^K else 0) +
    (if w ∈ S then osc r M N w else 0)
  have g (w) : 0 ≤ f w := by
    unfold f osc
    split_ifs <;> positivity
  have a (w) (hw : w ∈ S) : r M w ≤ osc r M K w + f (w%p^N) := by
    unfold f
    simp only [closed w hw, true_and, if_true]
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
      (((range (p^N)).filter fun w => w ∈ S ∧ 0 < r M w).card:ℝ)*p^K + (1/8:ℝ)*p^N := by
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

theorem strip {N M D : ℕ} (hx : M=N+2*D) (hl : 2147483648 ≤ N) (hm : N ≤ M)
    (hu : 4010*(D+1)+40100 ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => w ∈ domain M ∧ 1/4 < rho M M w).card:ℝ)*3^2147483648 := by
  let r := fun i w => rho M i w - 1/4
  have osc_eq (i w) : osc r M i w = osc (rho M) M i w := by
    unfold osc r
    simp only [sub_sub_sub_cancel_right]
  have e (w : ℕ) : 1/4 < rho M M w ↔ 0 < r M w := sub_pos.symm
  simp_rw [e]
  refine project (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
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



def cap (M : ℕ) := 3*scale M+8
def rows (M : ℕ) := (2*M-2*cap M-6)/3
def target (M x : ℕ) := 3^(padicValNat 3 x.factorial + (M+1))

lemma cap_small {M : ℕ} (lo : 2147483648 ≤ M) : 16000000*cap M ≤ M := by
  by_cases eq : M=2147483648
  · subst M; decide +kernel
  have hn : 31 ≤ Nat.log 2 (M-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : M-1 ≠ 0)).mpr (by omega)
  have q := Fast.scale_slack (scale M) (by unfold scale;omega)
  have ht := Nat.pow_log_le_self 2 (by omega : M-1 ≠ 0)
  unfold cap scale at *
  simp only [Nat.add_sub_cancel] at q
  omega

lemma active {M w : ℕ} (h : w ∈ domain M) (lo : 2147483648 ≤ M) :
    ¬target M (3*w-6) ∣ ((3*w-6)+(6+rows M*3)).factorial := by
  obtain ⟨hreg,hd⟩ := mem_filter.mp h
  have safeW := (mem_filter.mp hreg).2
  have caps : Caps 3 w M (cap M) := by
    intro i hi
    have hi' := safeW i hi
    have hlog := Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right (mem_Icc.mp hi).2 1)
    unfold cap scale at *
    omega
  have big := cap_small lo
  have ub := valUpper caps (by unfold rows;omega : rows M ≤ M)
  let x := 3*w-6
  let j := 6+rows M*3
  have hx : (x:ℤ)=3*(w:ℤ)-6 := by
    rw [Int.modEq_iff_dvd] at hd
    unfold x
    omega
  have hh : rowVal 3 w (rows M)+4 ≤ M+1 := by unfold rows at *;omega
  obtain ⟨u,hu,nu⟩ := mult_exact (s:=rows M) hd rfl
  have f : (risingProdNat x j:ℤ) = (3:ℤ)^(rowVal 3 w (rows M)+3)*u := by
    rw [← risingProd_of_nat,hx]
    unfold j
    rw [risingProd_add,factor, Nat.cast_ofNat,sub_add_cancel]
    unfold mult at hu
    push_cast at hu
    rw [pow_succ', mul_assoc (3:ℤ) (_ ^ _) u, ← hu]
    ring
  have ne : risingProdNat x j ≠ 0 := by
    intro e
    have := risingProdNat_mul_factorial x j
    rw [e,mul_zero] at this
    exact Nat.factorial_ne_zero _ this.symm
  change ¬3^(padicValNat 3 x.factorial + (M+1)) ∣ (x+j).factorial
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _),← risingProdNat_mul_factorial,
    padicValNat.mul (Nat.factorial_ne_zero _) ne,Nat.add_le_add_iff_left]
  intro hle
  have v := (padicValNat_dvd_iff_le ne).mpr (hh.trans hle)
  have v' : (3:ℤ)^(rowVal 3 w (rows M)+4) ∣ (risingProdNat x j:ℤ) := by exact_mod_cast v
  rw [f,pow_succ] at v'
  obtain ⟨z,hz⟩ := v'
  rw [mul_assoc] at hz
  exact nu ⟨z, mul_left_cancel₀ (by positivity) hz⟩


def trim {M : ℕ} (x : ℕ) (d : Draw M) :=
  (indices x d).filter (fun n => ¬target M x ∣ n.factorial)

def tail {M : ℕ} (d : Draw M) : Draw (M-rows M) :=
  fun j => d ⟨rows M+j.val,by omega⟩

lemma recover {M x : ℕ} (ha : ¬target M x ∣ (x+(6+rows M*3)).factorial) :
    Function.Injective (fun d : Draw M => (trim x d,tail d)) := by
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
  have sub (i : Fin 6) : word i ⊆ range 3 := alphabet.sub i
  have imp (d e : Draw M) (h : trim x d = trim x e) (j : Fin M) (small : j.val < rows M) :
      word (d j) ⊆ word (e j) := by
    intro z hx
    have a : j.val*3+z ∈ selected d :=
      mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨z,hx,rfl⟩⟩
    have hlt := mem_range.mp (sub _ hx)
    have live : x+(6+(j.val*3+z)) ∈ trim x d := by
      refine mem_filter.mpr ⟨(test d _).mp a,fun he => ha (dvd_trans he ?_)⟩
      exact Nat.factorial_dvd_factorial (by omega)
    rw [h] at live
    have a' := (test e _).mpr (mem_filter.mp live).1
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a'
    obtain ⟨y,hy,eq⟩ := mem_image.mp hi
    have u := mem_range.mp (sub _ hx)
    have v := mem_range.mp (sub _ hy)
    have ij : i=j := Fin.ext (by omega)
    rwa [← ij,show z=y by omega]

  intro d e h
  obtain ⟨ht,hs⟩ := Prod.mk.inj h
  funext j
  by_cases hj : j.val < rows M
  · have E := Subset.antisymm (imp d e ht j hj) (imp e d ht.symm j hj)
    apply sep
    unfold code
    rw [E,sub_self]
    exact dvd_zero _
  have a := congrFun hs (⟨j.val-rows M,by omega⟩ : Fin (M-rows M))
  unfold tail at a
  simp only at a
  rwa [show (⟨rows M+(j.val-rows M),by omega⟩ : Fin M) = j by ext; simp;omega] at a

lemma count {M x : ℕ} (ha : ¬target M x ∣ (x+(6+rows M*3)).factorial)
    (F : Finset (Draw M)) :
    F.card ≤ (F.image (trim x)).card * 6^(M-rows M) := by
  have t := card_le_card_of_injOn (s:=F)
    (t:=(F.image (trim x)) ×ˢ (univ : Finset (Draw (M-rows M))))
    (fun d => (trim x d,tail d))
    (fun d h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩) (recover ha).injOn
  simpa only [card_product,card_univ,Draw,Fintype.card_fun,Fintype.card_fin] using t

def At (M x : ℕ) := ∃ U : Finset (Finset ℕ), 2^M < 4*(U.card * 6^(M-rows M)) ∧
    ∀ S ∈ U, (∀ n ∈ S, (x < n ∧ n ≤ x+3*M+5) ∧ ¬target M x ∣ n.factorial) ∧
      target M x ∣ x.factorial + ∑ n ∈ S, n.factorial

lemma realize {M w : ℕ} (hM : 2147483648 ≤ M) (hw : w ∈ domain M)
    (hr : 1/4 < rho M M w) : 6 < 3*w ∧ At M (3*w-6) := by
  have digit := digit_of_pos (by omega : 2 ≤ M) (lt_trans (by norm_num) hr)
  rw [Int.modEq_iff_dvd] at digit
  let x := 3*w-6
  refine ⟨by omega,(fibre M M w).image (trim x),?_,?_⟩
  · refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 4 (count (active hw hM) (fibre M M w)))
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

  let U := T.image (x+·)
  have dv : target M x ∣ x.factorial + ∑ n ∈ U, n.factorial := by
    apply (factorial_sum_div_iff (p:=3) x (M+1) _ gt).mpr
    rw [sum_image (by intro a _ b _ he;dsimp at he;omega)]
    simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using ht
  refine ⟨fun n hn => ⟨bounded n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩,?_⟩
  let P := fun n : ℕ => ¬target M x ∣ n.factorial
  have gone : target M x ∣ ∑ n ∈ U.filter (fun n => ¬P n), n.factorial := by
    refine dvd_sum fun n hn => ?_
    exact not_not.mp (mem_filter.mp hn).2
  rw [← sum_filter_add_sum_filter_not U P Nat.factorial,← add_assoc] at dv
  exact (Nat.dvd_add_left gone).mp dv

theorem reduced3 {Y : ℕ} (h : 2147483649 ≤ Nat.log 3 Y) :
    let M := Nat.log 3 Y - 1 + 2*(Nat.log 3 Y / 4010 - 12)
    floorRate 3 2147483648 ≤ (((Icc 1 Y).filter (At M)).card:ℝ)/Y := by
  intro M
  let N := Nat.log 3 Y - 1
  have hm : N ≤ M := by unfold M N;omega
  obtain ⟨a,b⟩ := Erdos404.Strip.window (p:=3) (Y:=Y) (by omega)
  have c := strip (M:=M) (N:=N) (D:=Nat.log 3 Y / 4010-12) rfl (by unfold N;omega) hm (by unfold N;omega)
  let A := (range (3^N)).filter fun w => w ∈ domain M ∧ 1/4 < rho M M w
  let B := (Icc 1 Y).filter (At M)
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
  exact convert_bound hy b cb
end
end Erdos404.Three.Reduced
