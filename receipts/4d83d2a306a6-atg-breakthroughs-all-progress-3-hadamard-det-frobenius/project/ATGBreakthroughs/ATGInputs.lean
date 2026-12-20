import Mathlib

/-!
# Arithmetic Tensor Geometry (ATG) Input Interfaces

Concrete, audit-proof interfaces for the December 11–12, 2026 Arithmetic Tensor
Geometry (ATG) theorems, using concrete Mathlib definitions (`Nat.primeFactors`,
`Polynomial ℤ`, `Finset.Icc`, `Nat.totient`, explicit Weierstrass equations,
and explicit projective heights).

All theorems proved in `Path1`–`Path5` are strictly conditional on these
structures and introduce zero custom axioms and zero `sorry`s.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs

/-- The radical of a natural number: product of its distinct prime divisors.
Matches `OAI.NumberTheory.ABC.radical` verbatim. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The radical of an integer, via its absolute value. -/
def intRadical (z : ℤ) : ℕ := radical z.natAbs

/-- A positive integer is powerful (2-full) if every prime dividing it does so
with multiplicity at least 2. -/
def IsPowerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- A nonzero integer is `S₀`-powerful if every prime divisor outside `S₀`
divides it with multiplicity at least 2. -/
def IsSPowerful (S₀ : Finset ℕ) (z : ℤ) : Prop :=
  z ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ S₀ → p ∣ z.natAbs → p ^ 2 ∣ z.natAbs

/-- Naive coefficient supremum of an integer polynomial. -/
def polyMaxCoeff (g : Polynomial ℤ) : ℕ :=
  g.support.sup (fun i => (g.coeff i).natAbs)

/-- Logarithmic naive coefficient height `log(1 + max_i |c_i|)` of `g ∈ ℤ[X]`. -/
noncomputable def polyCoeffHeight (g : Polynomial ℤ) : ℝ :=
  Real.log (1 + (polyMaxCoeff g : ℝ))

/-- Homogenized evaluation `F(a, b) = ∑_{i=0}^d c_i a^i b^{d - i}` of `f ∈ ℤ[X]`
of degree `d = f.natDegree`. -/
def evalHomog (f : Polynomial ℤ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

/-- Discrete logarithmic integral `Li(X) = ∑_{2 ≤ n ≤ X} 1 / log n`. -/
noncomputable def discreteLi (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, (Real.log (n : ℝ))⁻¹

/-- Count of primes `p ≤ X` with `p ≡ a (mod q)`. -/
def piAP (X q a : ℕ) : ℕ :=
  ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ p % q = a % q)).card

/-- Concrete integral Weierstrass model `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`
normalized with `a₁, a₃ ∈ {0, 1}` and `a₂ ∈ {-1, 0, 1}`. -/
structure WeierstrassModel : Type where
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  a₄ : ℤ
  a₆ : ℤ
  ha₁ : a₁ = 0 ∨ a₁ = 1
  ha₂ : a₂ = -1 ∨ a₂ = 0 ∨ a₂ = 1
  ha₃ : a₃ = 0 ∨ a₃ = 1

namespace WeierstrassModel

def b₂ (E : WeierstrassModel) : ℤ := E.a₁ ^ 2 + 4 * E.a₂
def b₄ (E : WeierstrassModel) : ℤ := 2 * E.a₄ + E.a₁ * E.a₃
def b₆ (E : WeierstrassModel) : ℤ := E.a₃ ^ 2 + 4 * E.a₆
def b₈ (E : WeierstrassModel) : ℤ :=
  E.a₁ ^ 2 * E.a₆ + 4 * E.a₂ * E.a₆ - E.a₁ * E.a₃ * E.a₄ + E.a₂ * E.a₃ ^ 2 - E.a₄ ^ 2
def c₄ (E : WeierstrassModel) : ℤ := E.b₂ ^ 2 - 24 * E.b₄
def c₆ (E : WeierstrassModel) : ℤ := -(E.b₂ ^ 3) + 36 * E.b₂ * E.b₄ - 216 * E.b₆
def disc (E : WeierstrassModel) : ℤ :=
  -(E.b₂ ^ 2) * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 + 9 * E.b₂ * E.b₄ * E.b₆

/-- Fundamental Weierstrass invariant identity `c₄³ - c₆² = 1728 · Δ`. -/
lemma c4_cube_sub_c6_sq (E : WeierstrassModel) :
    E.c₄ ^ 3 - E.c₆ ^ 2 = 1728 * E.disc := by
  unfold c₄ c₆ disc b₂ b₄ b₆ b₈
  ring

/-- Model coefficient height `H(E) = 1 + log max(1, |a₁|, |a₂|, |a₃|, |a₄|, |a₆|)`. -/
noncomputable def modelHeight (E : WeierstrassModel) : ℝ :=
  1 + Real.log (max 1 (max (max (E.a₁.natAbs : ℝ) (E.a₂.natAbs : ℝ))
    (max (E.a₃.natAbs : ℝ) (max (E.a₄.natAbs : ℝ) (E.a₆.natAbs : ℝ)))))

lemma one_le_modelHeight (E : WeierstrassModel) : 1 ≤ E.modelHeight := by
  unfold modelHeight
  exact le_add_of_nonneg_right (Real.log_nonneg (le_max_left 1 _))

/-- A rational point `Q = (A/B², C/B³) ∈ E(ℚ)` in reduced form
(`B ≥ 1`, `gcd(|A|, B) = gcd(|C|, B) = 1`). -/
structure RatPoint (E : WeierstrassModel) : Type where
  A : ℤ
  B : ℕ
  C : ℤ
  B_pos : 1 ≤ B
  cop_AB : Nat.Coprime A.natAbs B
  cop_CB : Nat.Coprime C.natAbs B
  on_curve :
    C ^ 2 + E.a₁ * A * (B : ℤ) * C + E.a₃ * (B : ℤ) ^ 3 * C =
      A ^ 3 + E.a₂ * A ^ 2 * (B : ℤ) ^ 2 + E.a₄ * A * (B : ℤ) ^ 4 + E.a₆ * (B : ℤ) ^ 6

/-- Projective height `h_{ℙ²}(Q) = log max(|A·B|, |C|, B³)` of `Q = (AB : C : B³)`. -/
noncomputable def RatPoint.projHeight {E : WeierstrassModel} (Q : E.RatPoint) : ℝ :=
  Real.log (max ((Q.A * (Q.B : ℤ)).natAbs : ℝ) (max (Q.C.natAbs : ℝ) ((Q.B : ℝ) ^ 3)))

/-- `x`-coordinate Weil height `h_x(Q) = log max(|A|, B²)`. -/
noncomputable def RatPoint.xHeight {E : WeierstrassModel} (Q : E.RatPoint) : ℝ :=
  Real.log (max (Q.A.natAbs : ℝ) ((Q.B : ℝ) ^ 2))

end WeierstrassModel

/-! ## Elementary Radical & Powerfulness Lemmas -/

lemma finset_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  unfold radical
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha
    have hb : 1 ≤ radical b := radical_pos b
    simpa [radical] using hb
  by_cases hb : b = 0
  · subst hb
    have ha' : 1 ≤ radical a := radical_pos a
    simpa [radical] using ha'
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have hsub : (a.primeFactors ∪ b.primeFactors).prod id *
      (a.primeFactors ∩ b.primeFactors).prod id =
      a.primeFactors.prod id * b.primeFactors.prod id :=
    Finset.prod_union_inter
  have hpos : 0 < (a.primeFactors ∩ b.primeFactors).prod id :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos)
  calc
    (a.primeFactors ∪ b.primeFactors).prod id
        ≤ (a.primeFactors ∪ b.primeFactors).prod id *
          (a.primeFactors ∩ b.primeFactors).prod id := Nat.le_mul_of_pos_right _ hpos
    _ = a.primeFactors.prod id * b.primeFactors.prod id := hsub

/-- If `q` is prime and `q^2 ∣ n` with `n > 0`, then `radical n * q ≤ n`. -/
lemma radical_mul_le_of_sq_dvd {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (hsq : q ^ 2 ∣ n) :
    radical n * q ≤ n := by
  have hq_mem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hq, dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hsq, hn.ne'⟩
  have hdiv : radical n * q ∣ n := by
    unfold radical
    rw [← Finset.mul_prod_erase n.primeFactors id hq_mem]
    have hcop : Nat.Coprime (q ^ 2) ((n.primeFactors.erase q).prod id) := by
      refine Nat.Coprime.pow_left 2 ?_
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hne : q ≠ p := (Finset.ne_of_mem_erase hp).symm
      exact (hq.coprime_iff_not_dvd).2 fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hq hp').1 hdvd)
    have hprod_dvd : (n.primeFactors.erase q).prod id ∣ n := by
      have : (n.primeFactors.erase q).prod id ∣ n.primeFactors.prod id :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset q n.primeFactors)
      exact dvd_trans this (Nat.prod_primeFactors_dvd n)
    have hmul : q ^ 2 * (n.primeFactors.erase q).prod id ∣ n :=
      hcop.mul_dvd_of_dvd_of_dvd hsq hprod_dvd
    simpa [id, pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
  exact Nat.le_of_dvd hn hdiv

/-- If `s` is a finite set of primes each satisfying `p^k ∣ n`, then `(∏ p ∈ s, p)^k ∣ n`. -/
lemma finset_prod_pow_dvd_of_prime {s : Finset ℕ} {n k : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ^ k ∣ n) :
    (s.prod id) ^ k ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp_not ih =>
    rw [Finset.prod_insert hp_not, mul_pow]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p t)
    have ht_prime : ∀ q ∈ t, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have ht_dvd : (t.prod id) ^ k ∣ n :=
      ih ht_prime (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime (p ^ k) ((t.prod id) ^ k) := by
      refine (Nat.Coprime.prod_right fun q hq => ?_).pow k k
      have hq' := ht_prime q hq
      have hne : p ≠ q := fun h => hp_not (h ▸ hq)
      exact hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq').mp h)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p t)) ht_dvd

/-- For any powerful `n > 0`, `(radical n)^2 ≤ n`. -/
lemma radical_sq_le_of_powerful {n : ℕ} (hpow : IsPowerful n) :
    (radical n) ^ 2 ≤ n := by
  have hdiv : (radical n) ^ 2 ∣ n :=
    finset_prod_pow_dvd_of_prime
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => hpow.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  exact Nat.le_of_dvd hpow.1 hdiv

/-- If `n = y^m` with `n > 0` and `m ≥ 1`, then `(radical n)^m ≤ n`. -/
lemma radical_pow_le_of_eq_pow {n y m : ℕ} (hn : 0 < n) (hm : 0 < m) (heq : n = y ^ m) :
    (radical n) ^ m ≤ n := by
  have hy : 0 < y := by
    by_contra hy0
    have hy' : y = 0 := Nat.eq_zero_of_not_pos hy0
    rw [hy', zero_pow hm.ne'] at heq
    exact hn.ne' heq
  have hpf : n.primeFactors = y.primeFactors := by
    rw [heq, Nat.primeFactors_pow y hm.ne']
  have hrad : radical n = radical y := by
    unfold radical
    rw [hpf]
  rw [hrad, heq]
  exact Nat.pow_le_pow_left (radical_le_self hy) m

/-- If every prime `p ∣ n` satisfies `p^k ∣ n` (with `n > 0`), then `(radical n)^k ≤ n`. -/
lemma radical_pow_le_of_prime_pow_dvd {n k : ℕ} (hn : 0 < n)
    (hk : ∀ p : ℕ, p.Prime → p ∣ n → p ^ k ∣ n) :
    (radical n) ^ k ≤ n := by
  have hdiv : (radical n) ^ k ∣ n :=
    finset_prod_pow_dvd_of_prime
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => hk p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  exact Nat.le_of_dvd hn hdiv

/-! ## Concrete ATG Theorem Interfaces -/

/-- **ATG Theorem A** (Effective rational *abc*, `The-abc-conjecture-December-11-2026`, Theorem A). -/
structure ATGTheoremA : Type where
  K : ℝ → ℝ
  K_pos : ∀ ε : ℝ, 0 < ε → 0 < K ε
  bound : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K ε * (radical (a * b * c) : ℝ) ^ (1 + ε)

/-- **ATG Theorem B (Affine Specialization over `ℚ`)**:
Moving squarefree binary forms (`The-abc-conjecture-December-11-2026`, Theorem B)
applied to `F(U, V) = V · V^{deg g} g(U/V)` of degree `r = deg g + 1` at `P = (n : 1)`. -/
structure ATGTheoremB_Affine : Type where
  C : ℕ → ℝ → ℝ
  C_pos : ∀ r₀ : ℕ, ∀ η : ℝ, 0 < η → 0 < C r₀ η
  bound : ∀ r₀ : ℕ, 2 ≤ r₀ → ∀ η : ℝ, 0 < η →
    ∀ g : Polynomial ℤ, g.natDegree = r₀ →
      Squarefree (g.map (Int.castRingHom ℚ)) →
      ∀ n : ℕ, 1 ≤ n → g.eval (n : ℤ) ≠ 0 →
      ((r₀ : ℝ) - 1 - η) * Real.log (n : ℝ) ≤
        Real.log (intRadical (g.eval (n : ℤ)) : ℝ) +
          C r₀ η * (1 + polyCoeffHeight g)

/-- **ATG Theorem B (Projective Specialization over `ℚ`)**:
Moving squarefree binary forms applied to `F_∞(U, V) = V · V^{deg f} f(U/V)`
of degree `r = deg f + 1` at a primitive projective point `P = (a : b)`. -/
structure ATGTheoremB_Proj : Type where
  C : ℕ → ℝ → ℝ
  C_pos : ∀ d : ℕ, ∀ η : ℝ, 0 < η → 0 < C d η
  bound : ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η →
    ∀ f : Polynomial ℤ, f.natDegree = d →
      Squarefree (f.map (Int.castRingHom ℚ)) →
      ∀ (a : ℤ) (b : ℕ), 1 ≤ b → Nat.Coprime a.natAbs b →
      evalHomog f a (b : ℤ) ≠ 0 →
      ((d : ℝ) - 1 - η) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
        Real.log (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) +
          C d η * (1 + polyCoeffHeight f)

/-- **ATG Theorem C (Marked Minimal Elliptic Curves `(E, [O]) ⊂ ℙ²`)**:
Uniform truncated height inequality (`The-abc-conjecture-December-11-2026`, Theorem C)
for smooth plane cubic curves `E ⊂ ℙ²` of degree `N = 3`, genus `g = 1`, marked at
`D = {O}` (`#D = 1`). By `Path3_EllipticDivisibility.naive_reduction_at_O_iff`,
the exact truncated contact count `N_{{O},ℚ}(Q)` equals `log(radical Q.B)`. -/
structure ATGTheoremC_Elliptic : Type where
  C : ℝ → ℝ
  C_pos : ∀ η : ℝ, 0 < η → 0 < C η
  bound : ∀ η : ℝ, 0 < η →
    ∀ (E : WeierstrassModel), E.disc ≠ 0 →
    ∀ (Q : E.RatPoint),
    (1 / 3 - η) * Q.projHeight ≤
      Real.log (radical Q.B : ℝ) + C η * E.modelHeight

/-- **ATG ERH for Dirichlet Progressions**:
Concrete prime-counting bound in arithmetic progressions deduced from
ATG ERH for cyclotomic Dedekind zeta functions `ζ_{ℚ(ζ_q)}(s)`. -/
structure ATGERH_Dirichlet : Type where
  C : ℝ
  C_pos : 0 < C
  primeAP_bound : ∀ (X q a : ℕ), 2 ≤ X → 1 ≤ q → Nat.Coprime a q →
    |(piAP X q a : ℝ) - discreteLi X / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2)

/-- **ATG Effective Truncated Vojta on `(ℙ², L₀ + L₁ + L₂ + L₃)`**:
Effective truncated Vojta inequality over any number field `K` for the 4-line
configuration `L₀ = {X₀ = 0}`, `L₁ = {X₁ = 0}`, `L₂ = {X₂ = 0}`,
`L₃ = {X₀ + X₁ + X₂ = 0}` in `ℙ²_K`. For any finite set `S` of finite places of `K`
and any `ε > 0`, there exist an effective constant `C` and a finite set `exceptional`
of nonzero homogeneous polynomials in `K[X₀, X₁, X₂]` such that every `S`-unit triple
`x : Fin 3 → K` with nonzero integer coordinate sum `u = x 0 + x 1 + x 2 ∈ ℤ \ {0}`
avoiding every exceptional curve satisfies
`(1 - ε) · (Height.logHeight x / [K : ℚ]) ≤ log(intRadical u) + C`. -/
structure ATGTheoremVojtaP2 : Type 1 where
  exceptional : ∀ (K : Type) [Field K] [NumberField K],
    Finset (NumberField.FinitePlace K) → ℝ → Finset (MvPolynomial (Fin 3) K)
  exceptional_spec : ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) (ε : ℝ), 0 < ε →
    ∀ F ∈ exceptional K S ε, F ≠ 0 ∧ ∃ d : ℕ, MvPolynomial.IsHomogeneous F d
  C : ∀ (K : Type) [Field K] [NumberField K],
    Finset (NumberField.FinitePlace K) → ℝ → ℝ
  bound : ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (NumberField.FinitePlace K)) (ε : ℝ), 0 < ε →
    ∀ (x : Fin 3 → K) (u : ℤ),
      (∀ i : Fin 3, x i ≠ 0) →
      (∀ v : NumberField.FinitePlace K, v ∉ S → ∀ i : Fin 3, v (x i) = 1) →
      u ≠ 0 →
      x 0 + x 1 + x 2 = (u : K) →
      (∀ F ∈ exceptional K S ε, MvPolynomial.eval x F ≠ 0) →
      (1 - ε) * (Height.logHeight x / (Module.finrank ℚ K : ℝ)) ≤
        Real.log (intRadical u : ℝ) + C K S ε

end ATGBreakthroughs
