import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Unitary-primitive pairs with equal divisor sums

The maximum-coordinate counting exponent for all coprime equal-divisor-sum
pairs equals that for pairs admitting no nontrivial unitary divisor collision.
Theorem `upper_exponents_equal` compares the upper counting exponents.
Theorem `eventually_superpolylog_primitive` gives a uniform lower bound under
a uniform near-quadratic hypothesis. Both work in any divisor-closed class of
integers, including squarefree integers.
-/

namespace Erdos824Primitive

open ArithmeticFunction

def EqualPair (a b : ℕ) : Prop :=
  1 < a ∧ 1 < b ∧ a.Coprime b ∧ sigma 1 a = sigma 1 b

/-- A nontrivial unitary divisor in each coordinate, with equal divisor sums. -/
def Splits (a b : ℕ) : Prop :=
  ∃ u v c d : ℕ, 1 < u ∧ 1 < v ∧ 1 < c ∧ 1 < d ∧ a = u*c ∧ b = v*d ∧
    u.Coprime c ∧ v.Coprime d ∧ sigma 1 u = sigma 1 v

theorem splits_iff_unitary_divisors (a b : ℕ) :
    Splits a b ↔ ∃ u v : ℕ, 1 < u ∧ u < a ∧ u ∣ a ∧ 1 < v ∧ v < b ∧ v ∣ b ∧
      u.Coprime (a/u) ∧ v.Coprime (b/v) ∧ sigma 1 u = sigma 1 v := by
  constructor
  · rintro ⟨u, v, c, d, hu, hv, hc, hd, rfl, rfl, huc, hvd, hsig⟩
    refine ⟨u, v, hu, by nlinarith, dvd_mul_right _ _, hv, by nlinarith,
      dvd_mul_right _ _, ?_, ?_, hsig⟩
    · simpa [Nat.mul_div_cancel_left _ (by omega : 0 < u)] using huc
    · simpa [Nat.mul_div_cancel_left _ (by omega : 0 < v)] using hvd
  · rintro ⟨u, v, hu, hua, ⟨c, rfl⟩, hv, hvb, ⟨d, rfl⟩, huc, hvd, hsig⟩
    have hc : 1 < c := by by_contra! h; interval_cases c <;> simp_all
    have hd : 1 < d := by by_contra! h; interval_cases d <;> simp_all
    refine ⟨u, v, c, d, hu, hv, hc, hd, rfl, rfl, ?_, ?_, hsig⟩
    · simpa [Nat.mul_div_cancel_left _ (by omega : 0 < u)] using huc
    · simpa [Nat.mul_div_cancel_left _ (by omega : 0 < v)] using hvd

def Primitive (p : ℕ × ℕ) : Prop :=
  EqualPair p.1 p.2 ∧ ¬ Splits p.1 p.2

abbrev AtomFamily (A : ℕ → Prop) :=
  {p : ℕ × ℕ // Primitive p ∧ A p.1 ∧ A p.2}

abbrev PairFamily (A : ℕ → Prop) :=
  {p : ℕ × ℕ // EqualPair p.1 p.2 ∧ A p.1 ∧ A p.2}

theorem factorization (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    (a b : ℕ) (hit : EqualPair a b) (ha : A a) (hb : A b) :
    ∃ S : Finset (AtomFamily A), (∏ p ∈ S, p.val.1) = a ∧ (∏ p ∈ S, p.val.2) = b := by
  classical
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hs : Splits a b
    · obtain ⟨u, v, c, d, hu, hv, hc, hd, rfl, rfl, huc, hvd, huv⟩ := hs
      obtain ⟨_, _, hcop, heq⟩ := hit
      have hcu : 0 < sigma 1 u := sigma_pos_iff.mpr (by omega)
      rw [isMultiplicative_sigma.map_mul_of_coprime huc,
        isMultiplicative_sigma.map_mul_of_coprime hvd, ← huv] at heq
      have hcd : sigma 1 c = sigma 1 d := Nat.eq_of_mul_eq_mul_left hcu heq
      have hu_lt : u < u*c := by nlinarith
      have hc_lt : c < u*c := by nlinarith
      have hu_dvd : u ∣ u*c := dvd_mul_right _ _
      have hv_dvd : v ∣ v*d := dvd_mul_right _ _
      have hc_dvd : c ∣ u*c := dvd_mul_left _ _
      have hd_dvd : d ∣ v*d := dvd_mul_left _ _
      obtain ⟨L, hL, hLp⟩ := ih u hu_lt v
        ⟨hu, hv, Nat.Coprime.of_dvd hu_dvd hv_dvd hcop, huv⟩
        (closed hu_dvd ha) (closed hv_dvd hb)
      obtain ⟨R, hR, hRp⟩ := ih c hc_lt d
        ⟨hc, hd, Nat.Coprime.of_dvd hc_dvd hd_dvd hcop, hcd⟩
        (closed hc_dvd ha) (closed hd_dvd hb)
      have hdis : Disjoint L R := by
        apply Finset.disjoint_left.mpr
        intro p hpL hpR
        have hpu := Finset.dvd_prod_of_mem (fun q : AtomFamily A ↦ q.val.1) hpL
        have hpc := Finset.dvd_prod_of_mem (fun q : AtomFamily A ↦ q.val.1) hpR
        rw [hL] at hpu
        rw [hR] at hpc
        exact p.property.1.1.1.ne' (Nat.eq_one_of_dvd_coprimes huc hpu hpc)
      exact ⟨L ∪ R, by rw [Finset.prod_union hdis, hL, hR],
        by rw [Finset.prod_union hdis, hLp, hRp]⟩
    · let q : AtomFamily A := ⟨(a,b), ⟨hit, hs⟩, ha, hb⟩
      exact ⟨{q}, by simp [q], by simp [q]⟩

/-- The positive Dirichlet weight at exponent s, using the product of the two coordinates. -/
noncomputable def weight (s : ℝ) (p : ℕ × ℕ) : ℝ := ((p.1 * p.2 : ℕ) : ℝ) ^ (-s)

private theorem weight_prod (A : ℕ → Prop) (s : ℝ) (S : Finset (AtomFamily A)) :
    (∏ p ∈ S, weight s p.val) = weight s ((∏ p ∈ S, p.val.1), (∏ p ∈ S, p.val.2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | insert p S hp ih =>
    simp only [Finset.prod_insert hp]
    rw [ih]
    simp only [weight, Nat.cast_mul]
    rw [← Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    congr 1
    ring

private theorem representations (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u) :
    ∃ rep : PairFamily A → Finset (AtomFamily A), Function.Injective rep ∧
      (∀ p, (∏ q ∈ rep p, q.val.1) = p.val.1) ∧ (∀ p, (∏ q ∈ rep p, q.val.2) = p.val.2) := by
  classical
  have reps (p : PairFamily A) := factorization A closed p.val.1 p.val.2
    p.property.1 p.property.2.1 p.property.2.2
  choose rep hfst hsnd using reps
  have hinj : Function.Injective rep := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · rw [← hfst p, hpq, hfst q]
    · rw [← hsnd p, hpq, hsnd q]
  exact ⟨rep, hinj, hfst, hsnd⟩

set_option maxHeartbeats 600000 in
/-- Primitive pairs and all admissible pairs have the same Dirichlet convergence set. -/
theorem summable_iff_primitive (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u) (s : ℝ) :
    Summable (fun p : PairFamily A ↦ weight s p.val) ↔
      Summable (fun p : AtomFamily A ↦ weight s p.val) := by
  classical
  constructor
  · intro hs
    let incl : AtomFamily A → PairFamily A := fun p ↦ ⟨p.val, p.property.1.1, p.property.2⟩
    have hi : Function.Injective incl := fun _ _ h ↦
      Subtype.ext (congrArg (fun q : PairFamily A ↦ q.val) h)
    have hiSum := hs.comp_injective hi
    exact hiSum
  · intro hs
    obtain ⟨rep, hinj, hfst, hsnd⟩ := representations A closed
    have hn (p : AtomFamily A) : 0 ≤ weight s p.val := by unfold weight; positivity
    have hh := (summable_finsetProd_of_summable_nonneg hn hs).comp_injective hinj
    apply hh.congr
    intro p
    change (∏ q ∈ rep p, weight s q.val) = weight s p.val
    rw [weight_prod, hfst, hsnd]

private theorem sigma_le (n : ℕ) :
    (sigma 1 n : ℝ) ≤ n * (1 + Real.log n) := by
  calc
    (sigma 1 n : ℝ) = ∑ d ∈ n.divisors, (↑(n / d) : ℝ) := by
      simp only [sigma_eq_sum_div, pow_one, Nat.cast_sum]
    _ = ∑ d ∈ n.divisors, (n : ℝ) * (d : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]
    _ = n * (∑ d ∈ n.divisors, (d : ℝ)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ n * (harmonic n : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro d hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
    _ ≤ n * (1 + Real.log n) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (Nat.cast_nonneg _)

private theorem self_le_sigma (n : ℕ) (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- Converting between the maximum-coordinate and product cutoffs costs only a logarithm. -/
theorem height_bound (a b : ℕ) (hit : EqualPair a b) :
    (max (a : ℝ) b)^2 ≤ (a*b : ℕ) * (1 + Real.log (max (a : ℝ) b)) := by
  obtain ⟨ha, hb, _, hsig⟩ := hit
  have aux (u v : ℕ) (hv : 0 < v) (hu : 0 < u) (huv : u ≤ v) (hσ : sigma 1 u = sigma 1 v) :
      (v : ℝ)^2 ≤ ((u*v : ℕ) : ℝ) * (1 + Real.log v) := by
    have hlog := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv : (u : ℝ) ≤ v)
    have h1 : (v : ℝ) ≤ (u : ℝ) * (1 + Real.log v) := by
      calc (v : ℝ) ≤ sigma 1 v := by exact_mod_cast self_le_sigma v hv
        _ = (sigma 1 u : ℝ) := by rw [hσ]
        _ ≤ _ := (sigma_le u).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg u))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)]
  rcases le_total a b with hab | hba
  · rw [max_eq_right (by exact_mod_cast hab)]
    exact aux a b (by omega) (by omega) hab hsig
  · rw [max_eq_left (by exact_mod_cast hba), Nat.mul_comm a b]
    exact aux b a (by omega) (by omega) hba hsig.symm

noncomputable def high (p : ℕ × ℕ) : ℝ := max (p.1 : ℝ) p.2

private theorem high_weight_le (t : ℝ) (ht : 0 ≤ t) (p : ℕ × ℕ) (hp : EqualPair p.1 p.2) :
    high p ^ (-(2*t)) ≤ weight t p := by
  let m := high p
  have hm : 0 < m := lt_of_lt_of_le (by exact_mod_cast (show 0 < p.1 by have := hp.1; omega))
    (le_max_left _ _)
  have hw : 0 < ((p.1*p.2 : ℕ) : ℝ) := by
    have := hp.1; have := hp.2.1; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hwm : ((p.1*p.2 : ℕ) : ℝ) ≤ m^2 := by
    rw [Nat.cast_mul, sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hm.le
  change m ^ (-(2*t)) ≤ _
  rw [show -(2*t) = 2 * (-t) by ring, Real.rpow_mul hm.le]
  simpa only [Real.rpow_two, weight] using Real.rpow_le_rpow_of_nonpos hw hwm (neg_nonpos.mpr ht)

private theorem weight_domination (t r : ℝ) (ht : 0 < t) (hr : r < 2*t) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ × ℕ, EqualPair p.1 p.2 →
      weight t p ≤ C * high p ^ (-r) := by
  let δ := (2*t-r)/t
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) ht
  let K := 1 + 1/δ
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^t, Real.rpow_pos_of_pos hK _, ?_⟩
  intro p hp
  let m := high p
  let w : ℝ := (p.1*p.2 : ℕ)
  have hm1 : 1 ≤ m := le_trans (by exact_mod_cast hp.1.le) (le_max_left _ _)
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have hw : 0 < w := by
    dsimp [w]
    have := hp.1; have := hp.2.1; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hδm : 1 ≤ m^δ := Real.one_le_rpow hm1 hδ.le
  have hlog : 1 + Real.log m ≤ K * m^δ := by
    calc 1 + Real.log m ≤ m^δ + m^δ / δ := add_le_add hδm (Real.log_le_rpow_div hm.le hδ)
      _ = K * m^δ := by dsimp [K]; ring
  have hbound : m^(2-δ) ≤ w*K := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hm δ)).mp
    calc m^(2-δ) * m^δ = m^2 := by rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_two]
      _ ≤ w * (1 + Real.log m) := height_bound _ _ hp
      _ ≤ w * (K * m^δ) := mul_le_mul_of_nonneg_left hlog hw.le
      _ = _ := by ring
  have hexp : (2-δ)*t = r := by dsimp [δ]; field_simp; ring
  have hkey := Real.rpow_le_rpow (Real.rpow_nonneg hm.le _) hbound ht.le
  rw [← Real.rpow_mul hm.le, hexp, Real.mul_rpow hw.le hK.le] at hkey
  change w^(-t) ≤ K^t * m^(-r)
  rw [Real.rpow_neg hw.le, Real.rpow_neg hm.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hw _)]
  linarith only [hkey, mul_comm (w^t) (K^t)]

/-- Convergence at one maximum-coordinate exponent for primitive pairs implies
convergence at every larger positive exponent for all pairs. -/
theorem high_summable_transfer (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    {r s : ℝ} (hs : 0 < s) (hrs : r < s)
    (h : Summable (fun p : AtomFamily A ↦ high p.val ^ (-r))) :
    Summable (fun p : PairFamily A ↦ high p.val ^ (-s)) := by
  let t := s/2
  have ht : 0 < t := half_pos hs
  have htwo : 2*t = s := by dsimp [t]; ring
  obtain ⟨C, _, hC⟩ := weight_domination t r ht (by simpa only [htwo] using hrs)
  have hatom : Summable (fun p : AtomFamily A ↦ weight t p.val) :=
    (h.mul_left C).of_nonneg_of_le (by intro p; unfold weight; positivity)
      (fun p ↦ hC p.val p.property.1.1)
  have hall := (summable_iff_primitive A closed t).mpr hatom
  apply hall.of_nonneg_of_le
  · intro p; apply Real.rpow_nonneg; exact (Nat.cast_nonneg p.val.1).trans (le_max_left _ _)
  · intro p; simpa only [htwo] using high_weight_le t ht.le p.val p.property.1


/-- Uniform polynomial bound on all finite subsets of a height cutoff. -/
def PowerBound {ι : Type*} (M : ι → ℕ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ T : Finset ι,
    (∀ p ∈ T, M p ≤ X) → (T.card : ℝ) ≤ C * (X : ℝ)^r

theorem powerBound_of_summable {ι : Type*} (M : ι → ℕ) (pos : ∀ p, 0 < M p)
    {s : ℝ} (hs : 0 ≤ s) (h : Summable (fun p ↦ (M p : ℝ)^(-s))) : PowerBound M s := by
  let C := max 1 (∑' p, (M p : ℝ)^(-s))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro X hX T hT
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have bound : (T.card : ℝ) * (X : ℝ)^(-s) ≤ C := by
    calc _ = ∑ _p ∈ T, (X : ℝ)^(-s) := by simp
      _ ≤ ∑ p ∈ T, (M p : ℝ)^(-s) := by
        apply Finset.sum_le_sum
        intro p hp
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast pos p) (by exact_mod_cast hT p hp) (by linarith)
      _ ≤ _ := (h.sum_le_tsum T (by intro i _; positivity)).trans (le_max_right _ _)
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv] at bound
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp bound

private lemma dyadic_rpow (k : ℕ) (r : ℝ) : ((2 : ℝ)^k)^r = ((2 : ℝ)^r)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

theorem summable_of_powerBound {ι : Type*} (M : ι → ℕ) (pos : ∀ p, 0 < M p)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) (h : PowerBound M r) :
    Summable (fun p ↦ (M p : ℝ)^(-t)) := by
  classical
  obtain ⟨C, hC, hcount⟩ := h
  let band (p : ι) := Nat.log 2 (M p)
  let q := (2 : ℝ)^(r-t)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hrt)
  have hseries : Summable (fun k : ℕ ↦ (C * (2 : ℝ)^r) * q^k) :=
    (summable_geometric_of_lt_one hq.le hq1).mul_left _
  apply summable_of_sum_le (c := ∑' k : ℕ, (C * (2 : ℝ)^r)*q^k) (by intro p; positivity)
  intro S
  calc ∑ p ∈ S, (M p : ℝ)^(-t)
      = ∑ k ∈ S.image band, ∑ p ∈ S.filter (fun p ↦ band p = k), (M p : ℝ)^(-t) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem band hp) _).symm
    _ ≤ ∑ k ∈ S.image band, (C * (2 : ℝ)^r)*q^k := by
      apply Finset.sum_le_sum
      intro k _
      let V := S.filter (fun p ↦ band p = k)
      have hk (p : ι) (hp : p ∈ V) : Nat.log 2 (M p) = k := (Finset.mem_filter.mp hp).2
      have hN := hcount (2^(k+1)) (by positivity) V (fun p hp ↦ by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M p)
        rw [hk p hp] at hlt
        exact hlt.le)
      change ∑ p ∈ V, (M p : ℝ)^(-t) ≤ _
      calc ∑ p ∈ V, (M p : ℝ)^(-t) ≤ ∑ _p ∈ V, ((2 : ℝ)^k)^(-t) := by
              apply Finset.sum_le_sum
              intro p hp
              have hlow := Nat.pow_log_le_self 2 (pos p).ne'
              rw [hk p hp] at hlow
              exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hlow) (by linarith)
        _ = (V.card : ℝ) * ((2 : ℝ)^k)^(-t) := by simp
        _ ≤ (C * ((2 : ℝ)^(k+1))^r) * ((2 : ℝ)^k)^(-t) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
        _ = _ := by
          rw [dyadic_rpow (k+1) r, dyadic_rpow k (-t), pow_succ]
          dsimp [q]
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_pow]
          ring
    _ ≤ _ := hseries.sum_le_tsum _ (by intro k _; positivity)


def maxCoordinate (p : ℕ × ℕ) : ℕ := max p.1 p.2

private theorem cast_maxCoordinate (p : ℕ × ℕ) : (maxCoordinate p : ℝ) = high p :=
  Nat.cast_max _ _

private theorem maxCoordinate_pos {p : ℕ × ℕ} (h : EqualPair p.1 p.2) : 0 < maxCoordinate p :=
  (zero_lt_one.trans h.1).trans_le (le_max_left _ _)

/-- A polynomial bound for primitive pairs gives every strictly weaker polynomial
bound for all pairs. The cutoff is the maximum of the two coordinates. -/
theorem powerBound_transfer (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (h : PowerBound (fun p : AtomFamily A ↦ maxCoordinate p.val) r) :
    PowerBound (fun p : PairFamily A ↦ maxCoordinate p.val) s := by
  let t := (r+s)/2
  have hrt : r < t := by dsimp [t]; linarith
  have hts : t < s := by dsimp [t]; linarith
  have hA := summable_of_powerBound _ (fun p ↦ maxCoordinate_pos p.property.1.1) hr hrt h
  simp only [cast_maxCoordinate] at hA
  have hP := high_summable_transfer A closed (hr.trans_lt hrs) hts hA
  apply powerBound_of_summable _ (fun p ↦ maxCoordinate_pos p.property.1) (hr.trans hrs.le)
  simpa only [cast_maxCoordinate] using hP

/-- The nonnegative upper counting exponents, expressed by uniform polynomial
bounds at every strictly larger exponent, agree for primitive and all pairs. -/
theorem upper_exponents_equal (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u) :
    {r : ℝ | 0 ≤ r ∧ ∀ s, r < s → PowerBound (fun p : PairFamily A ↦ maxCoordinate p.val) s} =
    {r : ℝ | 0 ≤ r ∧ ∀ s, r < s → PowerBound (fun p : AtomFamily A ↦ maxCoordinate p.val) s} := by
  classical
  ext r
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun s hs ↦ ?_⟩
    obtain ⟨C, hC, hc⟩ := h s hs
    let incl : AtomFamily A → PairFamily A := fun p ↦ ⟨p.val, p.property.1.1, p.property.2⟩
    have hi : Function.Injective incl := fun _ _ he ↦ Subtype.ext (congrArg (fun q : PairFamily A ↦ q.val) he)
    refine ⟨C, hC, ?_⟩
    intro X hX T hT
    have hinc (p : PairFamily A) (hp : p ∈ T.image incl) : maxCoordinate p.val ≤ X := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact hT a ha
    simpa only [Finset.card_image_of_injective _ hi] using hc X hX (T.image incl) hinc
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun s hs ↦ ?_⟩
    let t := (r+s)/2
    have hrt : r < t := by dsimp [t]; linarith
    have hts : t < s := by dsimp [t]; linarith
    exact powerBound_transfer A closed (hr.trans hrt.le) hts (h t hrt)

/-- For either orientation there are at most (X+1)^2 pairs below a cutoff. -/
private theorem cutoff_bound (A : ℕ → Prop) (T : Finset (AtomFamily A)) (X : ℕ)
    (hX : ∀ p ∈ T, maxCoordinate p.val ≤ X) : T.card ≤ (X+1)^2 := by
  classical
  have hh : T.image Subtype.val ⊆ (Finset.range (X+1)) ×ˢ (Finset.range (X+1)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hu := le_max_left q.val.1 q.val.2
    have hv := le_max_right q.val.1 q.val.2
    have h := hX q hq
    change max q.val.1 q.val.2 ≤ X at h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  simpa only [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_product,
    Finset.card_range, sq] using Finset.card_le_card hh

/-- If all coprime equal-divisor-sum pairs have no uniform polynomial bound at
exponent s, then arbitrarily large maximum-coordinate cutoffs admit more than
X^r primitive pairs for each nonnegative r strictly below s. Both orientations
are counted. The result also applies inside any divisor-closed class A. -/
theorem frequently_many_primitive (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (large : ¬ PowerBound (fun p : PairFamily A ↦ maxCoordinate p.val) s) (N : ℕ) :
    ∃ X : ℕ, N ≤ X ∧ ∃ T : Finset (AtomFamily A),
      (∀ p ∈ T, maxCoordinate p.val ≤ X) ∧ (X : ℝ)^r < T.card := by
  classical
  by_contra! h
  apply large
  apply powerBound_transfer A closed hr hrs
  let C : ℝ := ((N+1 : ℕ) : ℝ)^2
  have hc : 1 ≤ C := by dsimp [C]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro X hX T hT
  have hx : 1 ≤ (X : ℝ)^r := Real.one_le_rpow (by exact_mod_cast hX) hr
  by_cases hn : N ≤ X
  · exact (h X hn T hT).trans (le_mul_of_one_le_left (zero_le_one.trans hx) hc)
  · have hh : (T.card : ℝ) ≤ C := by
      dsimp [C]
      exact_mod_cast (cutoff_bound A T X hT).trans (Nat.pow_le_pow_left (by omega : X+1 ≤ N+1) 2)
    exact hh.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hx)

private theorem primitive_high_series (A : ℕ → Prop) {t : ℝ} (ht : 1 < t) :
    Summable (fun p : AtomFamily A ↦ weight t p.val) := by
  have hn := Real.summable_nat_rpow.mpr (by linarith : -t < -1)
  have hp := hn.mul_of_nonneg hn (fun i ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _)
    (fun i ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _)
  have hu := hp.comp_injective (Subtype.coe_injective (p := fun p : ℕ × ℕ ↦ Primitive p ∧ A p.1 ∧ A p.2))
  apply hu.congr
  intro p
  simp only [Function.comp_apply, weight, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private theorem finite_weight_bound (A : ℕ → Prop) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : 1 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (AtomFamily A),
      ∑ a ∈ S, weight s a.val ≤ C * (S.card : ℝ)^(t-s) := by
  classical
  have hsum := primitive_high_series A ht
  let Z := ∑' a : AtomFamily A, weight t a.val
  have hz : 0 ≤ Z := tsum_nonneg (fun a ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨Z+1, by linarith, ?_⟩
  intro S
  by_cases hempty : S = ∅
  · subst S; simp [show t-s ≠ 0 by linarith]
  let n : ℝ := S.card
  have hn1 : 1 ≤ n := by
    dsimp [n]; exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))
  have hn : 0 < n := zero_lt_one.trans_le hn1
  have point (p : AtomFamily A) : weight s p.val ≤ n^(t-s)*weight t p.val + n^(-s) := by
    let w : ℝ := (p.val.1 * p.val.2 : ℕ)
    have hw : 0 < w := by
      dsimp [w]; have h1 := p.property.1.1.1; have h2 := p.property.1.1.2.1
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    change w^(-s) ≤ n^(t-s) * w^(-t) + n^(-s)
    by_cases h : w ≤ n
    · have hfac : w^(-s) = w^(t-s)*w^(-t) := by rw [← Real.rpow_add hw]; congr 1; ring
      rw [hfac]
      apply le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw.le h (by linarith)) (Real.rpow_nonneg hw.le _))
      exact le_add_of_nonneg_right (Real.rpow_nonneg hn.le _)
    · apply (Real.rpow_le_rpow_of_nonpos hn (le_of_not_ge h) (neg_nonpos.mpr hs.le)).trans
      exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hw.le _))
  calc ∑ a ∈ S, weight s a.val ≤ ∑ a ∈ S, (n^(t-s)*weight t a.val + n^(-s)) :=
          Finset.sum_le_sum (fun a _ ↦ point a)
    _ = n^(t-s)*(∑ a ∈ S, weight t a.val) + n*n^(-s) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, n]
    _ ≤ n^(t-s)*Z + n^(1-s) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (by intro a _; unfold weight; positivity)) (Real.rpow_nonneg hn.le _)
          · rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]
    _ ≤ n^(t-s)*Z + n^(t-s) := add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hn1 (show 1-s ≤ t-s by linarith))
    _ = _ := by change _ = (Z+1)*n^(t-s); ring

/-- At each cutoff a sufficiently large collection of equal-sum pairs forces
many primitive pairs at the very same cutoff. -/
theorem finite_count_bound (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : 1 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ T : Finset (PairFamily A),
      (∀ p ∈ T, maxCoordinate p.val ≤ X) → ∃ S : Finset (AtomFamily A),
        (∀ p ∈ S, maxCoordinate p.val ≤ X) ∧
        (T.card : ℝ) ≤ (X : ℝ)^(2*s) * Real.exp (C * (S.card : ℝ)^(t-s)) := by
  classical
  obtain ⟨C, hC, hsum⟩ := finite_weight_bound A hs hst ht
  obtain ⟨rep, hinj, hfst, hsnd⟩ := representations A closed
  refine ⟨C, hC, ?_⟩
  intro X hX T hT
  let S := T.biUnion rep
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hn (p : AtomFamily A) : 0 ≤ weight s p.val := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
    have hu := Finset.dvd_prod_of_mem (fun a : AtomFamily A ↦ a.val.1) hpq
    have hv := Finset.dvd_prod_of_mem (fun a : AtomFamily A ↦ a.val.2) hpq
    rw [hfst] at hu
    rw [hsnd] at hv
    have h1 := q.property.1.1; have h2 := q.property.1.2.1
    exact (max_le_max (Nat.le_of_dvd (by omega) hu) (Nat.le_of_dvd (by omega) hv)).trans (hT q hq)
  · have hEuler : (T.card : ℝ) * (X : ℝ)^(-(2*s)) ≤ Real.exp (C*(S.card : ℝ)^(t-s)) := by
      calc _ = ∑ _p ∈ T, (X : ℝ)^(-(2*s)) := by simp
        _ ≤ ∑ p ∈ T, weight s p.val := by
          apply Finset.sum_le_sum
          intro p hp
          have hm := maxCoordinate_pos p.property.1
          have hmR : 0 < high p.val := by rw [← cast_maxCoordinate]; exact_mod_cast hm
          apply (Real.rpow_le_rpow_of_nonpos hmR _ (by linarith : -(2*s) ≤ 0)).trans
            (high_weight_le s hs.le p.val p.property.1)
          rw [← cast_maxCoordinate]; exact_mod_cast hT p hp
        _ = ∑ R ∈ T.image rep, ∏ a ∈ R, weight s a.val := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
          apply Finset.sum_congr rfl
          intro p _
          rw [weight_prod, hfst, hsnd]
        _ ≤ ∑ R ∈ S.powerset, ∏ a ∈ R, weight s a.val := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intro R _ _; exact Finset.prod_nonneg (fun a _ ↦ hn a))
          intro R hR
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hR
          exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem rep hp)
        _ = ∏ a ∈ S, (1 + weight s a.val) := (Finset.prod_one_add _).symm
        _ ≤ Real.exp (∑ a ∈ S, weight s a.val) := Real.prod_one_add_le_exp_sum _ hn
        _ ≤ _ := Real.exp_le_exp.mpr (hsum S)
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx _)] at hEuler
    simpa only [mul_comm] using hEuler

open Filter in
/-- A near-quadratic lower bound at every large cutoff for all pairs gives
more than every fixed power of the logarithm in primitive pairs at every
large cutoff. The hypothesis and conclusion use the same height. -/
theorem eventually_superpolylog_primitive (A : ℕ → Prop) (closed : ∀ ⦃u n⦄, u ∣ n → A n → A u)
    (dense : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ T : Finset (PairFamily A),
      (∀ p ∈ T, maxCoordinate p.val ≤ X) ∧ (X : ℝ)^(2-ε) < T.card)
    (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset (AtomFamily A),
      (∀ p ∈ S, maxCoordinate p.val ≤ X) ∧ (Real.log X)^K < S.card := by
  let δ := 1 / (4*(K+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  let s := 1-δ
  let t := 1+δ
  have hs : 0 < s := by dsimp [s]; linarith
  have hst : s < t := by dsimp [s,t]; linarith
  have ht : 1 < t := by dsimp [t]; linarith
  have hex : K*(t-s) ≤ 1/2 := by
    dsimp [s,t,δ]
    field_simp
    linarith
  obtain ⟨C,hC,hbound⟩ := finite_count_bound A closed hs hst ht
  have hlarge : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [dense δ hd, hlarge.eventually_ge_atTop (max 1 ((C/δ)^2+1)), eventually_ge_atTop 1] with X hT hL hX
  obtain ⟨T, hm, hcard⟩ := hT
  obtain ⟨S, hS, hCS⟩ := hbound X hX T hm
  refine ⟨S,hS,?_⟩
  let L := Real.log (X : ℝ)
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hLbig : (C/δ)^2 < L := by
    have := (le_max_right _ _).trans hL
    dsimp [L]; linarith
  have hsqrt := (Real.lt_sqrt (div_nonneg hC.le hd.le)).mpr hLbig
  have hroot : C < Real.sqrt L * δ := (div_lt_iff₀ hd).mp hsqrt
  have hsqrtpos := Real.sqrt_pos.mpr hLpos
  have hstrict : C * Real.sqrt L < δ*L := by
    have h := mul_lt_mul_of_pos_right hroot hsqrtpos
    nlinarith [Real.sq_sqrt hLpos.le]
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hlogs := Real.log_lt_log (Real.rpow_pos_of_pos hx _) (hcard.trans_le hCS)
  rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hx, Real.log_rpow hx, Real.log_exp] at hlogs
  have hgain : δ*L < C*(S.card : ℝ)^(t-s) := by
    dsimp [s,L] at hlogs ⊢
    linarith
  by_contra! hsmall
  have hsml : (S.card : ℝ)^(t-s) ≤ Real.sqrt L := by
    calc _ ≤ (L^K)^(t-s) := Real.rpow_le_rpow (Nat.cast_nonneg _) hsmall (sub_pos.mpr hst).le
      _ = L^(K*(t-s)) := (Real.rpow_mul hLpos.le _ _).symm
      _ ≤ L^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hex
      _ = _ := (Real.sqrt_eq_rpow L).symm
  linarith [mul_le_mul_of_nonneg_left hsml hC.le]

#print axioms eventually_superpolylog_primitive

#print axioms finite_count_bound
#print axioms frequently_many_primitive

#print axioms upper_exponents_equal
end Erdos824Primitive
