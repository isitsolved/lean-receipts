import PeriodTwelveNewton
import Mathlib.Data.Real.Basic

/-! §10. From (22) to a coprime integer recurrence with an explicit
height. Project the normal onto the chart |d| ≤ 1 or its reverse.
The conic defect and the three-row determinant are small integers. -/
namespace Trinomial.PeriodTwelve
namespace RankEight
open Polynomial

lemma fraction (x y : ℤ) (hx : x ≠ 0) :
    ∃ f a : ℤ, 0 < f ∧ IsCoprime f a ∧ a*x = f*y ∧
      f.natAbs ≤ x.natAbs ∧ a.natAbs ≤ y.natAbs := by
  let q := (y:ℚ)/x
  let f : ℤ := q.den
  let a := q.num
  have hp : 0 < f := by unfold f; exact_mod_cast q.den_pos
  have hc : IsCoprime f a := by
    rw [Int.isCoprime_iff_nat_coprime]
    unfold f a
    rw [Int.natAbs_natCast]
    exact q.reduced.symm
  have hr : a*x = f*y := by
    apply Int.cast_injective (α:=ℚ)
    unfold a f
    push_cast
    rw [← Rat.mul_den_eq_num]
    have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast hx
    unfold q
    field_simp
  refine ⟨f,a,hp,hc,hr,?_,?_⟩
  · exact Int.natAbs_le_of_dvd_ne_zero
      (hc.dvd_of_dvd_mul_left (by rw [hr]; exact dvd_mul_right _ _ : f ∣ a*x)) hx
  · by_cases hy : y = 0
    · have ha : a = 0 := (mul_eq_zero.mp (hr.trans (by rw [hy,mul_zero]))).resolve_right hx
      simp [ha]
    exact Int.natAbs_le_of_dvd_ne_zero
      (hc.symm.dvd_of_dvd_mul_left (by rw [← hr]; exact dvd_mul_right _ _ : a ∣ f*y)) hy

lemma two_products {a b c d K L : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ L)
    (hc : |c| ≤ K) (hd : |d| ≤ L) :
    |a*b-c*d| ≤ 2*K*L := by
  have ha' := (abs_nonneg a).trans ha
  rw [show 2*K*L = K*L+K*L by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul ha hb (abs_nonneg b) ha'
  · exact mul_le_mul hc hd (abs_nonneg d) ha'

def normal (a b c t : ℝ) := a + b*t + c*t^2

theorem chart {a b c d e f g i j t K δ : ℝ}
    (hk : 1 ≤ K) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hd : |d| ≤ K) (he : |e| ≤ K) (hf : |f| ≤ K)
    (hi : |i| ≤ K) (hj : |j| ≤ K)
    (h₁ : |normal a b c t| ≤ δ) (h₂ : |normal d e f t| ≤ δ)
    (h₃ : |normal g i j t| ≤ δ) :
    let x := b*f-c*e
    let y := c*d-a*f
    let z := a*e-b*d
    |y^2-x*z| ≤ 12*K^3*δ ∧ |x*g+y*i+z*j| ≤ 6*K^2*δ := by
  intro x y z
  have hK : 0 ≤ K := by linarith
  have hx : |x| ≤ 2*K*K := two_products hb hf hc he
  have hy : |y| ≤ 2*K*K := two_products hc hd ha hf
  have hy' : |y-t*x| ≤ 2*K*δ := by
    rw [show y-t*x = c*normal d e f t - f*normal a b c t by unfold normal x y;ring]
    exact two_products hc h₂ hf h₁
  have hz' : |z-t^2*x| ≤ 2*K*δ := by
    rw [show z-t^2*x = e*normal a b c t - b*normal d e f t by unfold normal x z;ring]
    exact two_products he h₁ hb h₂
  have hxy : |y+t*x| ≤ 4*K*K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul ht hx (abs_nonneg x) zero_le_one
    linarith
  constructor
  · rw [show y^2-x*z=(y-t*x)*(y+t*x)-x*(z-t^2*x) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hy' hxy (abs_nonneg _) (by positivity))
      (mul_le_mul hx hz' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  · rw [show x*g+y*i+z*j=x*normal g i j t + i*(y-t*x) + j*(z-t^2*x) by unfold normal;ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    exact (add_le_add (add_le_add (mul_le_mul hx h₃ (abs_nonneg _) (by positivity))
      (mul_le_mul hi hy' (abs_nonneg _) hK)) (mul_le_mul hj hz' (abs_nonneg _) hK)).trans_eq (by ring)

noncomputable def scaled (a b c v : ℝ) := normal a b c (2-v) / (1+v)^2

lemma normal_estimate {a b c v ε : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (ht : |2-v| ≤ 1) (h : |scaled a b c v| ≤ ε) :
    |normal a b c (2-v)| ≤ 16*ε := by
  rw [scaled,abs_div,abs_of_pos (by positivity : 0 < (1+v)^2),div_le_iff₀ (by positivity)] at h
  have h1 := abs_le.mp ht
  have h2 : (1+v)^2 ≤ 16 := by nlinarith
  exact h.trans ((mul_le_mul_of_nonneg_left h2 hε).trans_eq (by ring))

lemma reverse_estimate {a b c v ε : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (ht : 1 < |2-v|) (h : |scaled a b c v| ≤ ε) :
    |normal c b a (2-v)⁻¹| ≤ 16*ε := by
  have ht0 := abs_pos.mp (lt_trans zero_lt_one ht)
  have h1 : 1+v ≤ 4*|2-v| := by linarith [neg_le_abs (2-v)]
  have h2 := pow_le_pow_left₀ (show 0 ≤ 1+v by positivity) h1 2
  rw [mul_pow,sq_abs] at h2
  rw [scaled,abs_div,abs_of_pos (by positivity : 0 < (1+v)^2),div_le_iff₀ (by positivity)] at h
  rw [show normal c b a (2-v)⁻¹=normal a b c (2-v)/(2-v)^2 by
    unfold normal;field_simp;ring,abs_div,abs_of_pos (sq_pos_of_ne_zero ht0),
    div_le_iff₀ (sq_pos_of_ne_zero ht0)]
  exact h.trans ((mul_le_mul_of_nonneg_left h2 hε).trans_eq (by ring))



theorem both_charts {a b c d e f g i j v K ε : ℝ}
    (hk : 1 ≤ K) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hd : |d| ≤ K) (he : |e| ≤ K) (hf : |f| ≤ K)
    (hg : |g| ≤ K) (hi : |i| ≤ K) (hj : |j| ≤ K)
    (h₁ : |scaled a b c v| ≤ ε) (h₂ : |scaled d e f v| ≤ ε)
    (h₃ : |scaled g i j v| ≤ ε) :
    |(c*d-a*f)^2-(b*f-c*e)*(a*e-b*d)| ≤ 12*K^3*(16*ε) ∧
      |(b*f-c*e)*g+(c*d-a*f)*i+(a*e-b*d)*j| ≤ 6*K^2*(16*ε) := by
  rcases le_or_gt |2-v| 1 with ht|ht
  · exact chart hk ht (by positivity) ha hb hc hd he hf hi hj
      (normal_estimate hv hε ht h₁) (normal_estimate hv hε ht h₂) (normal_estimate hv hε ht h₃)
  · have ht' : |(2-v)⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ ht.le
    have h := chart hk ht' (by positivity : 0 ≤ 16*ε) hc hb ha hf he hd hi hg
      (reverse_estimate hv hε ht h₁) (reverse_estimate hv hε ht h₂) (reverse_estimate hv hε ht h₃)
    constructor
    · exact (congrArg abs (show (c*d-a*f)^2-(b*f-c*e)*(a*e-b*d) =
        (a*f-c*d)^2-(b*d-a*e)*(c*e-b*f) by ring)).le.trans h.1
    · rw [show (b*f-c*e)*g+(c*d-a*f)*i+(a*e-b*d)*j =
        -((b*d-a*e)*j+(a*f-c*d)*i+(c*e-b*f)*g) by ring,abs_neg]
      exact h.2

def first (Y : ℕ → ℤ) (n : ℕ) := Y (n+4)+2*Y (n+2)+Y n
def second (Y : ℕ → ℤ) (n : ℕ) := -2*(Y (n+3)+Y (n+1))
def third (Y : ℕ → ℤ) (n : ℕ) := Y (n+2)
def cx (Y : ℕ → ℤ) (m n : ℕ) := second Y m*third Y n - third Y m*second Y n
def cy (Y : ℕ → ℤ) (m n : ℕ) := third Y m*first Y n - first Y m*third Y n
def cz (Y : ℕ → ℤ) (m n : ℕ) := first Y m*second Y n - second Y m*first Y n
def K (B : ℕ) := 4*B+1

variable {L U B : ℕ} {Y : ℕ → ℤ} {ε v : ℝ}

structure Fit (Y : ℕ → ℤ) (L U B : ℕ) (v ε : ℝ) : Prop where
  hv : 0 ≤ v
  he : 0 ≤ ε
  tiny : 192*(K B:ℝ)^3*ε < 1
  height : ∀ n, L ≤ n → n ≤ U → (Y n).natAbs ≤ B
  eq22 : ∀ n, L ≤ n → n+4 ≤ U →
    |scaled (first Y n) (second Y n) (third Y n) v| ≤ ε

lemma row_bounds (h : Fit Y L U B v ε) {n : ℕ} (hn : L ≤ n) (hu : n+4 ≤ U) :
    |(first Y n:ℝ)| ≤ K B ∧ |(second Y n:ℝ)| ≤ K B ∧ |(third Y n:ℝ)| ≤ K B := by
  have h0 := h.height n hn (by omega)
  have h1 := h.height (n+1) (by omega) (by omega)
  have h2 := h.height (n+2) (by omega) (by omega)
  have h3 := h.height (n+3) (by omega) (by omega)
  have h4 := h.height (n+4) (by omega) hu
  suffices |first Y n| ≤ (K B:ℤ) ∧ |second Y n| ≤ (K B:ℤ) ∧ |third Y n| ≤ (K B:ℤ) by
    exact_mod_cast this
  simp only [first,second,third,K,abs_le]
  omega

lemma int_zero (x : ℤ) (h : |(x:ℝ)| < 1) : x=0 := by
  have hh : |x| < 1 := by exact_mod_cast h
  have := abs_lt.mp hh
  omega

theorem exact_cross (h : Fit Y L U B v ε) {m n l : ℕ}
    (hm : L ≤ m) (hm' : m+4 ≤ U) (hn : L ≤ n) (hn' : n+4 ≤ U)
    (hl : L ≤ l) (hl' : l+4 ≤ U) :
    cy Y m n ^2 = cx Y m n * cz Y m n ∧ relation (cx Y m n) (cy Y m n) (cz Y m n) Y l = 0 := by
  obtain ⟨ha,hb,hc⟩ := row_bounds h hm hm'
  obtain ⟨hd,he,hf⟩ := row_bounds h hn hn'
  obtain ⟨hg,hi,hj⟩ := row_bounds h hl hl'
  have hk : 1 ≤ (K B:ℝ) := by unfold K;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) B]
  obtain ⟨hQ,hD⟩ := both_charts hk h.hv h.he ha hb hc hd he hf hg hi hj
    (h.eq22 _ hm hm') (h.eq22 _ hn hn') (h.eq22 _ hl hl')
  have hq : 12*(K B:ℝ)^3*(16*ε) < 1 := by linarith [h.tiny]
  have hd' : 6*(K B:ℝ)^2*(16*ε) < 1 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by decide : 2 ≤ 3)) h.he
    linarith [h.tiny,mul_nonneg (sq_nonneg (K B:ℝ)) h.he]
  constructor
  · apply sub_eq_zero.mp
    apply int_zero
    simp only [cy,cx,cz,Int.cast_sub,Int.cast_mul,Int.cast_pow]
    exact hQ.trans_lt hq
  · rw [show relation (cx Y m n) (cy Y m n) (cz Y m n) Y l =
        cx Y m n * first Y l + cy Y m n * second Y l + cz Y m n * third Y l by
      unfold relation first second third;ring]
    apply int_zero
    simp only [cy,cx,cz,Int.cast_add,Int.cast_sub,Int.cast_mul]
    exact hD.trans_lt hd'

lemma cross_height (h : Fit Y L U B v ε) {m n : ℕ}
    (hm : L ≤ m) (hm' : m+4 ≤ U) (hn : L ≤ n) (hn' : n+4 ≤ U) :
    (cx Y m n).natAbs ≤ 2*K B*K B ∧ (cy Y m n).natAbs ≤ 2*K B*K B := by
  obtain ⟨ha,hb,hc⟩ := row_bounds h hm hm'
  obtain ⟨hd,he,hf⟩ := row_bounds h hn hn'
  have aux (x : ℤ) (hx : |(x:ℝ)| ≤ 2*K B*K B) : x.natAbs ≤ 2*K B*K B := by
    have : |x| ≤ (↑(2*K B*K B:ℕ):ℤ) := by exact_mod_cast hx
    rwa [← Int.natCast_natAbs,Int.ofNat_le] at this
  constructor <;> apply aux
  · simp only [cx,Int.cast_sub,Int.cast_mul]
    exact two_products hb hf hc he
  · simp only [cy,Int.cast_sub,Int.cast_mul]
    exact two_products hc hd ha hf


/-- Rank two is detected by a minor of just the last two columns.
When all such minors vanish, a nonzero final coordinate is enough to
obtain the single recurrence. The zero-column case needs no division. -/
theorem rational_recurrence (h : Fit Y L U B v ε) :
    ∃ f a : ℤ, 0 < f ∧ IsCoprime f a ∧
      f.natAbs ≤ 2*K B*K B ∧ a.natAbs ≤ 2*K B*K B ∧
      ∀ i, L+2 ≤ i → i+4 ≤ U-2 → row f a (row f a Y) i = 0 := by
  by_cases h2 : ∃ m n, L ≤ m ∧ m+4 ≤ U ∧ L ≤ n ∧ n+4 ≤ U ∧ cx Y m n ≠ 0
  · obtain ⟨m,n,hm,hm',hn,hn',hx⟩ := h2
    obtain ⟨f,a,hf,hc,hr,hfx,hay⟩ := fraction _ (cy Y m n) hx
    obtain ⟨hu,hv⟩ := cross_height h hm hm' hn hn'
    refine ⟨f,a,hf,hc,hfx.trans hu,hay.trans hv,?_⟩
    intro i hi hi'
    obtain ⟨hq,ht⟩ := exact_cross h hm hm' hn hn' (l:=i) (by omega) (by omega)
    exact row_of_conic hx hq hr ht
  have hz : ∀ i j, L ≤ i → i+4 ≤ U → L ≤ j → j+4 ≤ U → cx Y i j = 0 := by
    intro i j hi hi' hj hj'
    exact by_contra fun he => h2 ⟨i,j,hi,hi',hj,hj',he⟩
  have hK : 1 ≤ K B := by unfold K;omega
  have hh : 2*K B ≤ 2*K B*K B := Nat.le_mul_of_pos_right _ hK
  by_cases h3 : ∃ m, L ≤ m ∧ m+4 ≤ U ∧ third Y m ≠ 0
  · obtain ⟨m,hm,hm',ht⟩ := h3
    have hx : 2 * third Y m ≠ 0 := mul_ne_zero (by norm_num) ht
    obtain ⟨f,a,hf,hc,hr,hfx,hay⟩ := fraction _ (-(second Y m)) hx
    obtain ⟨_,hb,hd⟩ := row_bounds h hm hm'
    have hd' : |third Y m| ≤ (K B:ℤ) := by exact_mod_cast hd
    have hb' : |second Y m| ≤ (K B:ℤ) := by exact_mod_cast hb
    rw [Int.natAbs_mul] at hfx
    rw [Int.natAbs_neg] at hay
    norm_num at hfx
    rw [← Int.natCast_natAbs] at hd' hb'
    refine ⟨f,a,hf,hc,by omega,by omega,?_⟩
    apply row_of_single
    intro i hi hi'
    have he := hz (i-1) m (by omega) (by omega) hm hm'
    rw [cx,second,show third Y (i-1) = Y (i-1+2) by rfl,show i-1+3=i+2 by omega,show i-1+1=i by omega,
      show i-1+2=i+1 by omega] at he
    apply mul_left_cancel₀ hx
    unfold row
    linear_combination -f*he - Y (i+1)*hr
  have h0 : ∀ j, L+2 ≤ j → j ≤ U-2 → Y j = 0 := by
    intro j hj hj'
    by_contra hn
    apply h3
    refine ⟨j-2,by omega,by omega,?_⟩
    rwa [third,Nat.sub_add_cancel (by omega)]
  refine ⟨1,0,by norm_num,isCoprime_one_left,by norm_num;omega,by simp,?_⟩
  apply row_of_single
  intro i hi hi'
  rw [row,h0 i hi (by omega),h0 (i+2) (by omega) hi']
  ring

def buffer (B : ℕ) := 6*K B*K B*B

/-- Quantitative Lemma 2 starting with approximate rather than exact
annihilation. A common denominator works on the whole integer lattice. -/
theorem from_22 (D : ℕ → ℤ) (H : ℕ) {r : ℕ}
    (h : Fit (diff 1 (H+1) D) L U B v ε) (hs : 2^r*buffer B < 3^r) :
    ∃ P : ℕ → ℤ[X], (∀ j, (P j).natDegree ≤ H+4) ∧
      (∀ n : ℕ, L+2+2*r ≤ n → n+2*r ≤ U-2+(H+1) →
        eval (n:ℤ) (P (n%12)) = (den (H+4):ℤ)*D n) ∧
      (∀ j : ℕ, j < 12 → ∀ x : ℤ, x%12 = j → (den (H+4):ℤ) ∣ eval x (P j)) ∧
      (den (H+4):ℤ) ∣ eval 0 (P 0) ∧
      (∀ T M : ℕ, L+2+2*r+11+12*(H+4) ≤ T →
        (∀ i, L+2+2*r ≤ i → i ≤ T → (D i).natAbs ≤ M) →
        ∀ j m, ((P j).coeff m).natAbs ≤ height (H+4) T M) := by
  obtain ⟨f,a,hf,hc,hfx,hay,hr⟩ := rational_recurrence h
  apply lemma_two D H hf hc hr (B:=B)
  · intro i hi hi'; exact h.height _ (by omega) (by omega)
  · apply lt_of_le_of_lt _ hs
    unfold buffer
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    have he : 2*(2*K B*K B)+2*K B*K B=6*K B*K B := by ring
    omega

#print axioms exact_cross
#print axioms rational_recurrence
#print axioms from_22
end RankEight
end Trinomial.PeriodTwelve

