import RankPeriod8Bound
import VanishingMomentsWindow

/-! §10, the commutation with n and the passage from Lemma 1 and (17)
to (22). All estimates are finite and uniform for v ≥ 0. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial

def delta (h : ℕ) := Trinomial.Residues.diff 1 h
def q (v : ℝ) (a : ℕ → ℝ) (n : ℕ) := (a (n+2) - (2-v)*a (n+1) + a n)/(1+v)
def qDer (v : ℝ) (a : ℕ → ℝ) (n : ℕ) := (2*a (n+2) - (2-v)*a (n+1))/(1+v)
def P (h : ℕ) (v : ℝ) (a : ℕ → ℝ) := q v (delta h a)
def V (h : ℕ) (v : ℝ) (a : ℕ → ℝ) := q v (q v (delta (h+1) a))
def mult (a : ℕ → ℝ) (n : ℕ) := n*a n

lemma delta_succ (h : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    delta (h+1) a n = delta h a (n+1) - delta h a n := rfl

lemma delta_mult (h : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    delta (h+1) (mult a) n = n*delta (h+1) a n + (h+1:ℝ)*delta h a (n+1) := by
  induction h generalizing n with
  | zero =>
    simp only [delta,Trinomial.Residues.diff,mult,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring
  | succ h ih =>
    rw [delta_succ,ih,ih,delta_succ (h+1)]
    simp only [delta_succ,Nat.cast_add,Nat.cast_one]
    ring

lemma v_eq (h : ℕ) (v : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    V h v a n = q v (delta 1 (P h v a)) n := by
  have he (b : ℕ → ℝ) (i : ℕ) : delta 1 b i = b (i+1) - b i := rfl
  simp only [V,q,P,he,delta_succ]
  ring

theorem commutation (h : ℕ) (v : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    V h v (mult a) n =
      n*V h v a n + (h+1:ℝ)*q v (P h v a) (n+1) +
        2*qDer v (delta 1 (P h v a)) n := by
  have he (b : ℕ → ℝ) (i : ℕ) : delta 1 b i = b (i+1) - b i := rfl
  simp only [V,P,q,qDer,he,delta_mult]
  simp only [delta_succ,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

variable {a : ℕ → ℝ} {v E F c t : ℝ} {n h : ℕ} {D : ℕ → ℤ}

lemma q_bound (hv : 0 ≤ v) (ha : ∀ i, n ≤ i → i ≤ n+2 → |a i| ≤ E) :
    |q v a n| ≤ 4*E ∧ |qDer v a n| ≤ 4*E := by
  have h0 := ha n le_rfl (by omega)
  have h1 := ha (n+1) (by omega) (by omega)
  have h2 := ha (n+2) (by omega) le_rfl
  have he := (abs_nonneg _).trans h0
  have hx : |(2-v)*a (n+1)| ≤ (2+v)*E := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) h1 (abs_nonneg _) (by positivity)
  have hx' : |2*a (n+2)| ≤ 2*E := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
  unfold q
  constructor
  · rw [abs_div,abs_of_pos (by positivity : 0<1+v),div_le_iff₀ (by positivity)]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    nlinarith
  · rw [qDer,abs_div,abs_of_pos (by positivity : 0<1+v),div_le_iff₀ (by positivity)]
    exact (abs_sub _ _).trans (by nlinarith)

lemma delta_bound (ha : ∀ i, n ≤ i → i ≤ n+h → |a i| ≤ E) : |delta h a n| ≤ 2^h*E := by
  induction h generalizing n with
  | zero => simpa [delta,Trinomial.Residues.diff] using ha n le_rfl le_rfl
  | succ h ih =>
    rw [delta_succ,pow_succ',mul_assoc,two_mul]
    exact (abs_sub _ _).trans (add_le_add
      (ih (fun i _ _ => ha i (by omega) (by omega))) (ih (fun i _ _ => ha i (by omega) (by omega))))

lemma v_bound (hv : 0 ≤ v) (ha : ∀ i, n ≤ i → i ≤ n+h+5 → |a i| ≤ E) :
    |V h v a n| ≤ 16*2^(h+1)*E := by
  rw [show 16*2^(h+1)*E=4*(4*(2^(h+1)*E)) by ring]
  apply (q_bound hv _).1
  intro i hi hi'
  apply (q_bound hv _).1
  intro j hj hj'
  exact delta_bound (fun k _ _ => ha k (by omega) (by omega))


lemma bound_commutation (hv : 0 ≤ v)
    (hp : ∀ i, n ≤ i → i ≤ n+3 → |P h v a i| ≤ E) :
    |V h v (mult a) n| ≤ (8*(n:ℝ)+4*(h+1:ℝ)+16)*E := by
  have hq := (q_bound (n:=n+1) hv (a:=P h v a) (E:=E)
    (fun i _ _ => hp i (by omega) (by omega))).1
  have hd : ∀ i, n ≤ i → i ≤ n+2 → |delta 1 (P h v a) i| ≤ 2*E := by
    intro i hi hi'
    rw [← pow_one (2:ℝ)]
    exact delta_bound (fun j _ _ => hp j (by omega) (by omega))
  obtain ⟨hu,hw⟩ := q_bound hv hd
  rw [commutation,v_eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_pos (by positivity : 0 < (h:ℝ)+1),abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hq (by positivity)))
    (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq ?_
  ring

def residual (a : ℕ → ℝ) (D : ℕ → ℤ) (c t : ℝ) (n : ℕ) :=
  mult a n - c*((D n:ℝ)-t)

lemma delta_residual (a : ℕ → ℝ) (D : ℕ → ℤ) (c t : ℝ) (h n : ℕ) :
    delta (h+1) (residual a D c t) n =
      delta (h+1) (mult a) n - c*(diff 1 (h+1) D n:ℝ) := by
  induction h generalizing n with
  | zero =>
    simp only [delta,Trinomial.Residues.diff,diff,residual,Int.cast_sub]
    ring
  | succ h ih =>
    rw [delta_succ,ih,ih,delta_succ (h+1),show diff 1 (h+1+1) D n =
      diff 1 (h+1) D (n+1) - diff 1 (h+1) D n by rfl,Int.cast_sub]
    ring

lemma v_residual (a : ℕ → ℝ) (D : ℕ → ℤ) (v c t : ℝ) (h n : ℕ) :
    let Y := diff 1 (h+1) D
    V h v (residual a D c t) n = V h v (mult a) n -
      c*scaled (first Y n) (second Y n) (third Y n) v := by
  dsimp only
  simp only [V,q,delta_residual,scaled,normal,first,second,third,Int.cast_add,Int.cast_mul,
    Int.cast_neg,Int.cast_ofNat,div_eq_mul_inv,← inv_pow]
  ring


def cost22 (h J : ℕ) (E F c : ℝ) :=
  ((8*(J:ℝ)+4*(h+1:ℝ)+16)*E + 16*2^(h+1)*(J*F))/c

theorem formula22 {J : ℕ} (hv : 0 ≤ v) (hc : 0 < c) (he : 0 ≤ E)
    (hn : 1 ≤ n) (hu : n+h+5 ≤ J)
    (hp : ∀ i, n ≤ i → i ≤ n+3 → |P h v a i| ≤ E)
    (h17 : ∀ i, n ≤ i → i ≤ n+h+5 → |a i - c*((D i:ℝ)-t)/i| ≤ F) :
    let Y := diff 1 (h+1) D
    |scaled (first Y n) (second Y n) (third Y n) v| ≤ cost22 h J E F c := by
  intro Y
  have herr : ∀ i, n ≤ i → i ≤ n+h+5 → |residual a D c t i| ≤ (J:ℝ)*F := by
    intro i hi hi'
    have hip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    rw [residual,mult,show i*a i - c*((D i:ℝ)-t) =
      i*(a i - c*((D i:ℝ)-t)/i) by rw [mul_sub (i:ℝ),mul_div_cancel₀ _ hip.ne'],
      abs_mul,abs_of_pos hip]
    exact mul_le_mul (by exact_mod_cast (show i ≤ J by omega)) (h17 i hi hi') (abs_nonneg _) (by positivity)
  have hV := v_bound hv herr
  have hm := bound_commutation hv hp
  have e : c*scaled (first Y n) (second Y n) (third Y n) v =
      V h v (mult a) n - V h v (residual a D c t) n := by
    rw [v_residual,sub_sub_cancel]
  rw [cost22,le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul,e]
  apply (abs_sub _ _).trans
  apply add_le_add _ hV
  apply hm.trans
  have hnj : (n:ℝ) ≤ J := by exact_mod_cast (show n ≤ J by omega)
  gcongr

theorem from_lemma1 {H : ℕ} (hH : 32 ≤ H) (hv : 0 ≤ v)
    (hc : 0 < c) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hd : ∀ i, 1 ≤ i → i ≤ H^6 → (D i).natAbs ≤ 2^H)
    (hp : ∀ i, H^2 ≤ i → 2*i ≤ H^6 → |P H v a i| ≤ E)
    (h17 : ∀ i, 1 ≤ i → i ≤ H^6 → |a i - c*((D i:ℝ)-t)/i| ≤ F)
    (ht : 192*(K (2^(2*H+1)):ℝ)^3*cost22 H (H^6) E F c < 1) :
    ∃ p, Pieces D H (H^2) (H^6) (2^H) p := by
  have hh : 32*H ≤ H^6 := by
    exact le_trans (by nlinarith : 32*H ≤ H^2) (Nat.pow_le_pow_right (by omega) (by decide))
  apply lemma_two_scales hH hv (by unfold cost22;positivity) ht hd
  intro n hn hu
  have h2 : 1 ≤ H^2 := by nlinarith
  exact formula22 hv hc he (by omega) (by omega)
    (fun i _ _ => hp i (by omega) (by omega)) (fun i _ _ => h17 i (by omega) (by omega))


open Trinomial.VanishingMoments Trinomial.RankWindow

def cost1 (H : ℕ) (B C R T ξ : ℝ) :=
  (ξ*C+windowCost (H/2-4) B T*(2/((H^2:ℕ):ℝ))^(H/2-4)*R)*(∑' j, weight j)

/-- Uniformize the bound of §9 at the left endpoint H², and discharge
the hypothesis on P in the derivation of (22) and Lemma 2. -/
theorem from_window {H : ℕ} {B C R T ξ A F₀ μ : ℝ} {G : ℕ → ℝ} {g : ℤ → ℝ}
    (hH : 32 ≤ H) (hv : 0 ≤ v) (hc : 0 < c) (hf : 0 ≤ F)
    (hd : ∀ i, 1 ≤ i → i ≤ H^6 → (D i).natAbs ≤ 2^H)
    (h17 : ∀ i, 1 ≤ i → i ≤ H^6 → |a i - c*((D i:ℝ)-t)/i| ≤ F)
    (hm : moments g (H/2-4)) (hB : 0 ≤ B) (hξ : 0 ≤ ξ) (hR : 0 ≤ R)
    (hC : 0 ≤ C)
    (h2 : ∀ j : ℤ, |g j| ≤ C/(1+|(j:ℝ)|)^2)
    (hh : ∀ j : ℤ, |g j| ≤ R/(1+|(j:ℝ)|)^(H/2))
    (h15 : ∀ i : ℕ, |G i| + |a i| ≤ B*(1+i)^2)
    (h20 : ∀ i : ℕ, 1 ≤ i → i ≤ H^6 → |normalized G a μ i - (A+F₀/i)| ≤ ξ)
    (hAF : |A|+|F₀| ≤ T)
    (hconv : ∀ n, H^2 ≤ n → 2*n ≤ H^6 →
      P H v a n = ∑' j : ℤ, g j * normalized G a μ ((n:ℤ)+j).natAbs)
    (ht : 192*(K (2^(2*H+1)):ℝ)^3*cost22 H (H^6) (cost1 H B C R T ξ) F c < 1) :
    ∃ p, Pieces D H (H^2) (H^6) (2^H) p := by
  have hw : 0 ≤ ∑' j, weight j := tsum_nonneg (fun j => by unfold weight; positivity)
  have hT := (add_nonneg (abs_nonneg A) (abs_nonneg F₀)).trans hAF
  have hW : 0 ≤ windowCost (H/2-4) B T := by unfold windowCost;positivity
  apply from_lemma1 hH hv hc (by unfold cost1;positivity) hf hd _ h17 ht
  intro i hi hi'
  apply (lemma1 (P:=P H v a) (by omega) hi hi' hm hB hξ hR h2 hh h15 h20 hAF (hconv i hi hi')).trans
  unfold cost1
  have hr : ((H^2:ℕ):ℝ) ≤ i := by exact_mod_cast hi
  have hp : 0 < ((H^2:ℕ):ℝ) := by positivity
  gcongr

#print axioms commutation
#print axioms formula22
#print axioms from_lemma1
#print axioms from_window
end Trinomial.PeriodTwelve.RankEight

