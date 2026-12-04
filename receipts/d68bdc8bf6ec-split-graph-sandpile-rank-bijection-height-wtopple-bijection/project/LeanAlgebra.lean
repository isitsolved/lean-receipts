import Mathlib

/-! Gaussian binomial identities and the sandpile edge polynomial. -/
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
namespace SandpileAlgebra

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

lemma tri_add (m n : ℕ) : tri (m+n) = tri m + tri n + m*n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    change tri (m+n) + (m+n) = tri m + (tri n+n) + m*(n+1)
    rw [ih,Nat.mul_succ]
    omega

lemma twice_tri (n : ℕ) : 2 * tri n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,mul_add,ih]
    cases n <;> simp
    ring

/-- The factors q−1 cancel in every Gaussian binomial. -/
def fac (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => fac q n * (q^(n+1)-1)

lemma fac_succ (q : ℝ) (n : ℕ) : fac q (n+1) = fac q n * (q^(n+1)-1) := rfl

def gauss (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then fac q n / (fac q k * fac q (n-k)) else 0

lemma fac_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < fac q n := by
  induction n with
  | zero => norm_num [fac]
  | succ n ih => exact mul_pos ih (sub_pos.mpr (one_lt_pow₀ hq (by omega)))

lemma gzero {q : ℝ} (hq : 1 < q) (n : ℕ) : gauss q n 0 = 1 := by
  simp [gauss, fac, (fac_pos hq n).ne']

lemma gself {q : ℝ} (hq : 1 < q) (n : ℕ) : gauss q n n = 1 := by
  simp [gauss, fac, (fac_pos hq n).ne']

lemma gover {q : ℝ} {n k : ℕ} (hk : n < k) : gauss q n k = 0 := by
  simp [gauss,not_le_of_gt hk]

lemma gsym (q : ℝ) (n k : ℕ) (hk : k ≤ n) : gauss q n (n-k) = gauss q n k := by
  simp [gauss,hk,Nat.sub_sub_self hk,mul_comm]

lemma gpascal {q : ℝ} (hq : 1 < q) (n k : ℕ) :
    gauss q (n+1) (k+1) = gauss q n (k+1) + q^(n-k)*gauss q n k := by
  obtain h | h | h := lt_trichotomy k n
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le' (show k+1 ≤ n by omega)
    subst n
    have S (m : ℕ) : fac q m ≠ 0 := (fac_pos hq m).ne'
    simp only [gauss,if_pos (by omega : k+1 ≤ r+(k+1)+1),
      if_pos (by omega : k+1 ≤ r+(k+1)),if_pos (by omega : k ≤ r+(k+1)),
      show r+(k+1)+1-(k+1) = r+1 by omega,
      show r+(k+1)-(k+1) = r by omega,show r+(k+1)-k=r+1 by omega]
    have A : q^(k+1)-1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq (by omega))).ne'
    have B : q^(r+1)-1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq (by omega))).ne'
    rw [fac_succ q (r+(k+1)),fac_succ q k,fac_succ q r]
    rw [show r+(k+1)+1 = (r+1)+(k+1) by omega, pow_add]
    field_simp [S,A,B]
    ring
  · subst k; simp [gself hq,gover (Nat.lt_succ_self n)]
  · rw [gover (by omega),gover (by omega),gover h]; ring

lemma gnested {q : ℝ} (hq : 1 < q) (n k r : ℕ) (hr : r ≤ k) :
    gauss q n k * gauss q k r = gauss q n r * gauss q (n-r) (k-r) := by
  by_cases hk : k ≤ n
  · have S (m : ℕ) : fac q m ≠ 0 := (fac_pos hq m).ne'
    simp only [gauss,if_pos hk,if_pos hr,if_pos (hr.trans hk),if_pos (by omega : k-r ≤ n-r),
      show n-r-(k-r)=n-k by omega]
    field_simp [S]
  · by_cases hn : r ≤ n
    · rw [gover (by omega : n < k),gover (by omega : n-r < k-r)]; ring
    · rw [gover (by omega : n < k),gover (by omega : n < r)]; ring

def qPoly (q a : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ i ∈ range n, (1 + C (a*q^i)*X)

lemma qPoly_succ (q a : ℝ) (n : ℕ) :
    qPoly q a (n+1) = qPoly q a n + (qPoly q a n*C (a*q^n))*X := by
  rw [qPoly,prod_range_succ]
  unfold qPoly
  ring

lemma qPoly_coeff {q : ℝ} (hq : 1 < q) (a : ℝ) (n k : ℕ) :
    (qPoly q a n).coeff k = a^k*q^(tri k)*gauss q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qPoly,tri,gzero hq]
    | succ k => simp [qPoly,coeff_one,gover (Nat.zero_lt_succ _)]
  | succ n ih =>
    rw [qPoly_succ,coeff_add]
    cases k with
    | zero => simp [ih,tri,gzero hq]
    | succ k =>
      rw [coeff_mul_X,coeff_mul_C,ih,ih,gpascal hq]
      by_cases hk : k ≤ n
      · have H : q^n = q^k*q^(n-k) := by rw [←pow_add]; congr 1; omega
        rw [tri,pow_add,pow_succ,H]
        ring
      · rw [gover (by omega : n < k),gover (by omega : n < k+1)]
        ring

lemma qPoly_add (q a : ℝ) (n m : ℕ) :
    qPoly q a (n+m) = qPoly q a n * qPoly q (a*q^n) m := by
  simp only [qPoly,prod_range_add,pow_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_assoc]

def P (q x : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (1+q^i*x)

def A (q x : ℝ) (u v : ℕ) : ℝ :=
  ∑ p ∈ range v, x^(p+1)*q^(tri (p+1))*gauss q (v-1) p*gauss q (u+p) (p+1)

def B (q x : ℝ) (u v : ℕ) : ℝ :=
  ∑ p ∈ range u, x^(p+1)*q^(tri (p+1))*gauss q u (p+1)*gauss q (p+v) v

lemma qPoly_eval (q x : ℝ) (n : ℕ) : (qPoly q 1 n).eval x = P q x n := by
  simp [qPoly,P,eval_prod]

lemma qNewton {q : ℝ} (hq : 1 < q) (x : ℝ) (n : ℕ) :
    ∑ p ∈ range (n+1), x^p*q^(tri p)*gauss q n p = P q x n := by
  rw [←qPoly_eval]
  have hd : (qPoly q 1 n).natDegree < n+1 := by
    rw [Nat.lt_succ_iff]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    simp [qPoly_coeff hq,gover hm]
  rw [Polynomial.eval_eq_sum_range' hd]
  apply sum_congr rfl
  intro i _
  simp [qPoly_coeff hq]
  ring

lemma vandermonde {q : ℝ} (hq : 1 < q) (u v : ℕ) :
    gauss q (u+v) (v+1) =
      ∑ r ∈ range (v+1), q^(r*(r+1))*gauss q u (r+1)*gauss q v r := by
  apply mul_left_cancel₀ (show q^(tri (v+1)) ≠ 0 from pow_ne_zero _ (by linarith))
  have hsplit : qPoly q 1 (u+v) = qPoly q (q^v) u * qPoly q 1 v := by
    rw [Nat.add_comm, qPoly_add,one_mul,mul_comm]
  calc
    _ = (qPoly q 1 (u+v)).coeff (v+1) := by simp [qPoly_coeff hq]
    _ = ∑ r ∈ range (v+1), (qPoly q (q^v) u).coeff (r+1) * (qPoly q 1 v).coeff (v-r) := by
      rw [hsplit,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ']
      simp [qPoly_coeff hq,gover (Nat.lt_succ_self v)]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      have hrv : r ≤ v := by simpa using hr
      have he : v*(r+1) + tri (r+1) + tri (v-r) = tri (v+1) + r*(r+1) := by
        have H : v+1 = (r+1)+(v-r) := by omega
        rw [H,tri_add (r+1) (v-r)]
        obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hrv
        subst v
        simp; ring
      simp only [qPoly_coeff hq,one_pow,one_mul,gsym q v r hrv,←pow_mul]
      calc
        _ = q^(v*(r+1) + tri (r+1) + tri (v-r))*gauss q u (r+1)*gauss q v r := by
          rw [pow_add,pow_add]; ring
        _ = _ := by rw [he,pow_add]; ring

lemma vandermonde_extend {q : ℝ} (hq : 1 < q) (u v R : ℕ) (hR : v+1 ≤ R) :
    gauss q (u+v) (v+1) =
      ∑ r ∈ range R, q^(r*(r+1))*gauss q u (r+1)*gauss q v r := by
  rw [vandermonde hq]
  apply sum_subset (range_mono hR)
  intro r _ hr
  have h : v < r := by simp at hr; omega
  rw [gover h,mul_zero]

lemma P_add (q x : ℝ) (a b : ℕ) : P q x (a+b) = P q x a * P q (x*q^a) b := by
  simp only [P,prod_range_add,pow_add]
  congr 1
  apply prod_congr rfl
  intro _ _
  ring

lemma weight_split (q x : ℝ) (r t l : ℕ) :
    x^(r+t+l)*q^(tri (r+t+l)) =
    x^(r+l)*q^(tri (r+l))*((x*q^(r+l))^t*q^(tri t)) := by
  rw [show r+t+l = (r+l)+t by omega,tri_add (r+l) t,pow_add x,pow_add q,pow_add q,
    mul_pow, pow_mul]
  ring

lemma moment {q : ℝ} (hq : 1 < q) (x : ℝ) (n r l : ℕ) :
    ∑ k ∈ range (n+1), x^(k+l)*q^(tri (k+l))*gauss q n k*gauss q k r =
      x^(r+l)*q^(tri (r+l))*gauss q n r*P q (x*q^(r+l)) (n-r) := by
  by_cases hrn : r ≤ n
  · let f := fun k ↦ x^(k+l)*q^(tri (k+l))*gauss q n k*gauss q k r
    have hz : ∑ k ∈ range r, f k = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [f,gover (mem_range.mp hk)]
    calc
      _ = ∑ t ∈ range (n-r+1), f (r+t) := by
        change ∑ k ∈ range (n+1), f k = _
        conv_lhs => rw [show n+1 = r+(n-r+1) by omega,sum_range_add,hz,zero_add]
      _ = ∑ t ∈ range (n-r+1), (x^(r+l)*q^(tri (r+l))*gauss q n r) *
            ((x*q^(r+l))^t*q^(tri t)*gauss q (n-r) t) := by
        apply sum_congr rfl
        intro t _
        have H := gnested hq n (r+t) r (by omega)
        simp only [Nat.add_sub_cancel_left] at H
        dsimp only [f]
        rw [weight_split, mul_assoc (x^(r+l)*q^(tri (r+l))*_), H]
        ring
      _ = _ := by rw [←mul_sum,qNewton hq]
  · rw [gover (by omega : n < r)]
    simp only [mul_zero,zero_mul]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [gover (by omega : k < r),mul_zero]

def D (q x : ℝ) (u v r : ℕ) : ℝ :=
  q^(r*(r+1))*x^(r+1)*q^(tri (r+1))*gauss q u (r+1)*gauss q v r

lemma A_expand {q : ℝ} (hq : 1 < q) (x : ℝ) (u v R : ℕ) (hR : v+1 ≤ R) :
    A q x u (v+1) =
      ∑ r ∈ range R, D q x u v r * P q (x*q^(r+1)) (v-r) := by
  calc
    _ = ∑ p ∈ range (v+1), ∑ r ∈ range R, (q^(r*(r+1))*gauss q u (r+1))*
           (x^(p+1)*q^(tri (p+1))*gauss q v p*gauss q p r) := by
      unfold A
      apply sum_congr rfl
      intro p hp
      have h := mem_range.mp hp
      rw [vandermonde_extend hq u p R (by omega),mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [Nat.add_sub_cancel]
      ring
    _ = ∑ r ∈ range R, (q^(r*(r+1))*gauss q u (r+1))*
          (∑ p ∈ range (v+1), x^(p+1)*q^(tri (p+1))*gauss q v p*gauss q p r) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [moment hq x v r 1]
      unfold D
      ring

lemma moment_positive {q : ℝ} (hq : 1 < q) (x : ℝ) (u r : ℕ) :
    ∑ p ∈ range u, x^(p+1)*q^(tri (p+1))*gauss q u (p+1)*gauss q (p+1) (r+1) =
    x^(r+1)*q^(tri (r+1))*gauss q u (r+1)*P q (x*q^(r+1)) (u-(r+1)) := by
  have H := moment hq x u (r+1) 0
  rw [sum_range_succ'] at H
  simpa [gover (Nat.zero_lt_succ r)] using H

lemma B_expand {q : ℝ} (hq : 1 < q) (x : ℝ) (u v R : ℕ) (hR : v+1 ≤ R) :
    B q x u (v+1) =
      ∑ r ∈ range R, D q x u v r * P q (x*q^(r+1)) (u-(r+1)) := by
  calc
    _ = ∑ p ∈ range u, ∑ r ∈ range R, (q^(r*(r+1))*gauss q v r)*
           (x^(p+1)*q^(tri (p+1))*gauss q u (p+1)*gauss q (p+1) (r+1)) := by
      unfold B
      apply sum_congr rfl
      intro p _
      rw [show p+(v+1) = (p+1)+v by omega,vandermonde_extend hq (p+1) v R hR,mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = ∑ r ∈ range R, (q^(r*(r+1))*gauss q v r)*
          (∑ p ∈ range u, x^(p+1)*q^(tri (p+1))*gauss q u (p+1)*gauss q (p+1) (r+1)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [moment_positive hq]
      unfold D
      ring

/-- Edge factor identity for positive second width and arbitrary first width. -/
theorem edge_identity {q : ℝ} (hq : 1 < q) (x : ℝ) (u v : ℕ) (hv : 0 < v) :
    P q x u * A q x u v = P q x v * B q x u v := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  rw [A_expand hq x u v (v+1) le_rfl,B_expand hq x u v (v+1) le_rfl,mul_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  have hrv := mem_range.mp hr
  by_cases hru : r+1 ≤ u
  · have hu : (r+1)+(u-(r+1)) = u := by omega
    have hv' : (r+1)+(v-r) = v+1 := by omega
    have L := P_add q x (r+1) (u-(r+1))
    have R := P_add q x (r+1) (v-r)
    rw [hu] at L
    rw [hv'] at R
    rw [L,R]; ring
  · simp [D,gover (show u < r+1 by omega)]

end SandpileAlgebra
