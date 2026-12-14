import RankPeriod8
import ResidueRecoveryGrid
import Mathlib.Data.Nat.Choose.Sum

/-! §10, (23). A separated progression in every class modulo 12.
The sum of the Lagrange weights is bounded with the full factorial gain. -/
noncomputable section
open Finset Polynomial Lagrange Trinomial.ResidueRecovery
namespace Trinomial.PeriodTwelve.RankEight

lemma inverse_sep (r : ℕ) {i : ℕ} (hi : i ∈ range (r+1)) :
    (sep r (fun k => (k:ℝ)) i)⁻¹ = (r.choose i:ℝ)/r.factorial := by
  rw [sep_int r i hi]
  have e : (r.choose i:ℝ) * i.factorial * (r-i).factorial = r.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have hf : (0:ℝ) < i.factorial * (↑(r-i).factorial:ℝ) := by positivity
  have hr : (0:ℝ) < r.factorial := by positivity
  rw [eq_div_iff hr.ne',← div_eq_inv_mul,div_eq_iff hf.ne']
  exact e.symm.trans (by ring)

theorem bounded_grid (P : ℝ[X]) {r : ℕ} (hp : P.natDegree ≤ r) (z M T : ℝ)
    (h : ∀ i ∈ range (r+1), |eval (i:ℝ) P| ≤ M)
    (ht : ∀ i ∈ range (r+1), |z - (i:ℝ)| ≤ T) :
    |eval z P| ≤ M * (T^r / gap r) := by
  let x := fun i : ℕ => (i:ℝ)
  have hinj : Set.InjOn x (range (r+1)) := by
    intro i _ j _ h
    exact_mod_cast (show (i:ℝ)=(j:ℝ) from h)
  have hp' : P.degree < ↑(range (r+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_iff.mpr hp))
  have hm : 0 ≤ M := (abs_nonneg _).trans (h 0 (by simp))
  rw [eq_interpolate hinj hp',interpolate_apply,eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (r+1), (r.choose i:ℝ) * (M * (T^r / r.factorial)) := by
      apply sum_le_sum
      intro i hi
      have hsep : 0 < sep r x i := (gap_pos r).trans_le (gap_le r x (fun _ _ _ _ => le_rfl) hi)
      have hb := bound_basis r x z T _ hsep ht hi le_rfl
      rw [eval_mul,eval_C,abs_mul]
      refine (mul_le_mul (h i hi) hb (abs_nonneg _) hm).trans_eq ?_
      unfold x
      rw [inverse_sep _ hi]
      ring
    _ = _ := by
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,
        gap,div_div_eq_mul_div]
      ring

/-- An explicit progression inside [J/8, J/5] of step at least J/(64r). -/
theorem progression (r J j : ℕ) (hr : 0 < r) (hJ : 768*r ≤ J) (hj : j < 12) :
    ∃ a b : ℕ, 0 < b ∧ J ≤ 64*r*b ∧
      ∀ i, i ≤ r → J ≤ 8*(a+b*i) ∧ 5*(a+b*i) ≤ J ∧ (a+b*i)%12 = j := by
  let m := J/(384*r)
  have h0 : 0 < 384*r := by omega
  have hu : 384*(r*m) ≤ J := by rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have hl : J < 384*(r*m)+384*r := by
    simpa only [m,mul_add,mul_one,mul_assoc] using Nat.lt_mul_div_succ J h0
  have hm : 0 < m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hl
    omega
  refine ⟨12*(J/96+1)+j,12*m,by positivity,?_,?_⟩
  · rw [show 64*r*(12*m)=768*(r*m) by ring]
    omega
  intro i hi
  have hn : 12*m*i ≤ 12*(r*m) := by
    rw [mul_assoc,mul_comm m i]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
  refine ⟨by omega,by omega,?_⟩
  rw [show 12*(J/96+1)+j+12*m*i=j+12*(J/96+1+m*i) by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hj


lemma distance {r J a b i : ℕ} (x : ℝ) (hb : 0 < b) (hJ : 0 < J)
    (hs : J ≤ 64*r*b) (hi : a+b*i ≤ J) :
    |(x-a)/b - (i:ℝ)| ≤ 64*(1+|x|/J)*r := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hi' : ((a:ℝ)+b*i) ≤ J := by exact_mod_cast hi
  have hs' : (J:ℝ) ≤ 64*r*b := by exact_mod_cast hs
  rw [show (x-a)/b - (i:ℝ)=(x-((a:ℝ)+b*i))/b by field_simp;ring,abs_div,
    abs_of_pos hb',div_le_iff₀ hb']
  calc
    _ ≤ |x| + |(a:ℝ)+b*i| := abs_sub _ _
    _ ≤ |x| + J := by rw [abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)+b*i)];gcongr
    _ = (1+|x|/J)*J := by field_simp;ring
    _ ≤ (1+|x|/J)*(64*r*b) := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by ring

theorem formula23 (P : ℝ[X]) {r J j : ℕ} {M : ℝ} (hp : P.natDegree ≤ r)
    (hr : 0 < r) (hJ : 768*r ≤ J) (hj : j < 12)
    (h : ∀ n : ℕ, J ≤ 8*n → 5*n ≤ J → n%12=j → |eval (n:ℝ) P| ≤ M)
    (x : ℝ) :
    |eval x P| ≤ M * (128*Real.exp 1)^r * (1+|x|/J)^r := by
  obtain ⟨a,b,hb,hs,hn⟩ := progression r J j hr hJ hj
  let Q := P.comp (C (a:ℝ)+C (b:ℝ)*X)
  have hq : Q.natDegree ≤ r := by
    apply natDegree_comp_le.trans
    have hlin : (C (a:ℝ)+C (b:ℝ)*X).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)
    exact (Nat.mul_le_mul hp hlin).trans_eq (Nat.mul_one _)
  have hval : ∀ i ∈ range (r+1), |eval (i:ℝ) Q| ≤ M := by
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hn i (Nat.le_of_lt_succ (mem_range.mp hi))
    simpa only [Q,eval_comp,eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_mul]
      using h (a+b*i) h1 h2 h3
  let T := 64*(1+|x|/J)
  have hd : ∀ i ∈ range (r+1), |(x-a)/b - (i:ℝ)| ≤ T*r := by
    intro i hi
    have hu := (hn i (Nat.le_of_lt_succ (mem_range.mp hi))).2.1
    exact distance x hb (by omega) hs (by omega)
  have hm := (abs_nonneg _).trans (hval 0 (by simp))
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have he : eval ((x-a)/b) Q = eval x P := by
    rw [show Q=P.comp (C (a:ℝ)+C (b:ℝ)*X) from rfl,
      eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ hb'.ne',add_sub_cancel]
  rw [← he]
  apply (bounded_grid Q hq _ M _ hval hd).trans
  apply (mul_le_mul_of_nonneg_left (ratio_le r (T*r) T (by unfold T;positivity) le_rfl) hm).trans_eq
  rw [show 2*Real.exp 1*T = 128*Real.exp 1*(1+|x|/J) by unfold T;ring,mul_pow,mul_assoc]

def realPiece (r : ℕ) (P : ℤ[X]) : ℝ[X] :=
  C (den r:ℝ)⁻¹ * P.map (Int.castRingHom ℝ)

lemma realPiece_degree {r : ℕ} {P : ℤ[X]} (hp : P.natDegree ≤ r) :
    (realPiece r P).natDegree ≤ r :=
  (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hp)

lemma realPiece_eval {r : ℕ} {P : ℤ[X]} {n : ℕ} {d : ℤ}
    (h : eval (n:ℤ) P = (den r:ℤ)*d) : eval (n:ℝ) (realPiece r P) = d := by
  have hd : 0 < (den r:ℝ) := by unfold den;positivity
  have he := eval_map_apply (p:=P) (Int.castRingHom ℝ) (n:ℤ)
  rw [h] at he
  simp only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_mul] at he
  rw [realPiece,eval_mul,eval_C,he,inv_mul_cancel_left₀ hd.ne']


/-- A single set of numerator polynomials with all the conclusions of
Lemma 2, including the bound (23) on the entire real axis. -/
structure Pieces (D : ℕ → ℤ) (H A J M : ℕ) (P : ℕ → ℤ[X]) : Prop where
  degree : ∀ j, (P j).natDegree ≤ H+4
  coeff : ∀ j k, ((P j).coeff k).natAbs ≤ height (H+4) (J/4) M
  exactValue : ∀ n : ℕ, 3*A ≤ n → 4*n ≤ J →
    eval (n:ℤ) (P (n%12)) = (den (H+4):ℤ)*D n
  integral : ∀ j : ℕ, j < 12 → ∀ x : ℤ, x%12 = j → (den (H+4):ℤ) ∣ eval x (P j)
  origin : (den (H+4):ℤ) ∣ eval 0 (P 0)
  growth : ∀ j : ℕ, j < 12 → ∀ x : ℝ, |eval x (realPiece (H+4) (P j))| ≤
    M * (128*Real.exp 1)^(H+4) * (1+|x|/J)^(H+4)

theorem lemma_two_full {D : ℕ → ℤ} {H A J M r B : ℕ} {v ε : ℝ}
    (h : Fit (diff 1 (H+1) D) (2*A) (J/3+4) B v ε)
    (hs : 2^r*buffer B < 3^r) (hr : 2+2*r ≤ A)
    (ha : 24*A ≤ J) (hj : 768*(H+4) ≤ J)
    (hd : ∀ i, 2*A ≤ i → 4*i ≤ J → (D i).natAbs ≤ M) :
    ∃ P, Pieces D H A J M P := by
  obtain ⟨P,hp,he,hi,h0,hc⟩ := from_22 D H h hs
  have he' : ∀ n : ℕ, 3*A ≤ n → 4*n ≤ J →
      eval (n:ℤ) (P (n%12)) = (den (H+4):ℤ)*D n :=
    fun n _ _ => he n (by omega) (by omega)
  refine ⟨P,hp,hc (J/4) M (by omega) (fun i _ _ => hd i (by omega) (by omega)),he',hi,h0,?_⟩
  intro j h12 x
  apply formula23 _ (realPiece_degree (hp j)) (by omega) hj h12 _ x
  intro n hn hn' heq
  have e := he' n (by omega) (by omega)
  rw [heq] at e
  rw [realPiece_eval e]
  have hn0 := hd n (by omega) (by omega)
  have hdz : |D n| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs];exact_mod_cast hn0
  exact_mod_cast hdz

lemma diff_one_height {n k B : ℕ} {D : ℕ → ℤ}
    (hb : ∀ i, n ≤ i → i ≤ n+k → (D i).natAbs ≤ B) :
    (diff 1 k D n).natAbs ≤ 2^k * B := by
  induction k generalizing n with
  | zero => simpa [diff] using hb n le_rfl (by omega)
  | succ k ih =>
    rw [diff,pow_succ',mul_assoc,two_mul]
    refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih ?_) (ih ?_))
    · intro i hi hi'; exact hb i (by omega) (by omega)
    · intro i hi hi'; exact hb i hi (by omega)

lemma contraction (t : ℕ) :
    2^(2*(8+3*t))*buffer (2^t) < 3^(2*(8+3*t)) := by
  have hu : K (2^t) ≤ 5*2^t := by
    unfold K
    have : 0 < 2^t := by positivity
    omega
  have hb : buffer (2^t) < 2^(8+3*t) := by
    unfold buffer
    calc
      _ ≤ 6*(5*2^t)*(5*2^t)*2^t := by gcongr
      _ = 150*(2^t)^3 := by ring
      _ < 2^(8+3*t) := by
        rw [pow_add,mul_comm 3 t,pow_mul]
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  calc
    _ < 2^(2*(8+3*t))*2^(8+3*t) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ ≤ 3^(2*(8+3*t)) := by
      rw [pow_mul,pow_mul 3,← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

/-- A concrete threshold for the manuscript scales A=H², J=H⁶.
The margin in Lemma 2 is explicit and linear in H. -/
theorem lemma_two_scales {D : ℕ → ℤ} {H : ℕ} {v ε : ℝ}
    (hH : 32 ≤ H) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (ht : 192*(K (2^(2*H+1)):ℝ)^3*ε < 1)
    (hd : ∀ i, 1 ≤ i → i ≤ H^6 → (D i).natAbs ≤ 2^H)
    (h22 : ∀ i, 2*H^2 ≤ i → i ≤ H^6/3 →
      let Y := diff 1 (H+1) D
      |scaled (first Y i) (second Y i) (third Y i) v| ≤ ε) :
    ∃ P, Pieces D H (H^2) (H^6) (2^H) P := by
  have h1 : 32*H ≤ H^2 := by nlinarith
  have h2 : 1024*H^2 ≤ H^6 := by
    rw [show 6=4+2 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (by exact le_trans (by norm_num : 1024 ≤ 32^4) (Nat.pow_le_pow_left hH _))
  apply lemma_two_full (v:=v) (ε:=ε) _ (contraction (2*H+1)) (by omega)
    (by omega) (by omega) (fun i _ _ => hd i (by omega) (by omega))
  refine ⟨hv,hε,ht,?_,fun i hi hu => h22 i hi (by omega)⟩
  intro i hi hu
  rw [show 2*H+1=H+1+H by omega,pow_add]
  exact diff_one_height (fun i _ _ => hd i (by omega) (by omega))

#print axioms bounded_grid
#print axioms progression
#print axioms formula23
#print axioms lemma_two_full
#print axioms lemma_two_scales
end Trinomial.PeriodTwelve.RankEight

