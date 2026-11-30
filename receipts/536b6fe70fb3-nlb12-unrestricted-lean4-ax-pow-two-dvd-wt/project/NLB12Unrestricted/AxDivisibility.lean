import E9Elimination.Walsh

/-!
# Balanced Ax–McEliece Divisibility and Nonlinearity Bound (Theorem 1)

This module gives a completely elementary, self-contained proof of Ax's divisibility theorem
for Boolean functions on `𝔽₂ᵐ` (via finset inclusion–exclusion over monomial products,
with zero Galois-field machinery), and applies it to balanced even-variable Boolean functions:

- `ax_pow_two_dvd_wt`: For any `f : Vec m → ZMod 2` with `AlgDegLe d f` (`1 ≤ d`) and
  `r * d < m`, we have `2 ^ r ∣ wt f`.
- `ax_four_dvd_wt`: Specialization `2 * d < m → 4 ∣ wt f`.
- `balanced_ax_sixteen_dvd_W`: For every `n ≥ 4` and balanced `f : Vec (2*n) → ZMod 2`
  with `AlgDegLe (n - 1) f`, `16 ∣ W f ω` for all `ω`.
- `balanced_ax_nonlinearity_bound`: For every `n ≥ 4` and balanced `f : Vec (2*n) → ZMod 2`
  with `AlgDegLe (n - 1) f`, `∃ ω, 2^n + 16 ≤ |W f ω|`
  (equivalently `NL(f) ≤ 2^{2n-1} - 2^{n-1} - 8`).
- `balanced_12var_deg5_distH_bound`: At `2n = 12`, every balanced 12-variable Boolean function
  of algebraic degree `≤ 5` has Hamming distance `≤ 2008` to some affine function
  (strictly below Dobbertin's conjectured bound `2010`).
-/

open Finset BigOperators
open E9Elimination

namespace NLB12Unrestricted

/-- Monomial `∏ i ∈ S, x i` evaluated on `x : Vec m`. -/
def monomial {m : ℕ} (S : Finset (Fin m)) (x : Vec m) : ZMod 2 :=
  ∏ i ∈ S, x i

/-- A Boolean function `f : Vec m → ZMod 2` has algebraic degree at most `d` iff it is an
    𝔽₂-linear combination of monomials of cardinality at most `d`. -/
def AlgDegLe {m : ℕ} (d : ℕ) (f : Vec m → ZMod 2) : Prop :=
  ∃ coeffs : Finset (Fin m) → ZMod 2,
    (∀ S : Finset (Fin m), d < S.card → coeffs S = 0) ∧
    ∀ x : Vec m, f x = ∑ S : Finset (Fin m), coeffs S * monomial S x

/-! ### Closure properties of `AlgDegLe` and linear-map pullback -/

lemma monomial_mul {m : ℕ} (S T : Finset (Fin m)) (x : Vec m) :
    monomial S x * monomial T x = monomial (S ∪ T) x := by
  classical
  simp only [monomial]
  rw [← Finset.prod_union_inter]
  have hinter : ∏ i ∈ S ∩ T, x i = ∏ i ∈ S ∩ T, (x i * x i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases zmod2_cases (x i) with h | h <;> rw [h] <;> decide
  have hsq : (∏ i ∈ S ∪ T, x i) * (∏ i ∈ S ∩ T, x i) = ∏ i ∈ S ∪ T, x i := by
    have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
    rw [← Finset.prod_sdiff hsub]
    have hmul : (∏ i ∈ S ∩ T, x i) * (∏ i ∈ S ∩ T, x i) = ∏ i ∈ S ∩ T, x i := by
      rw [← Finset.prod_mul_distrib, ← hinter]
    calc (∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * (∏ i ∈ S ∩ T, x i) * (∏ i ∈ S ∩ T, x i)
        = (∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * ((∏ i ∈ S ∩ T, x i) * (∏ i ∈ S ∩ T, x i)) := by ring
      _ = (∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * (∏ i ∈ S ∩ T, x i) := by rw [hmul]
  exact hsq

lemma algDegLe_zero_fn {m d : ℕ} : AlgDegLe d (fun _ : Vec m => (0 : ZMod 2)) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

lemma algDegLe_const {m d : ℕ} (c : ZMod 2) : AlgDegLe d (fun _ : Vec m => c) := by
  classical
  refine ⟨fun S => if S = ∅ then c else 0, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ ∅ := by intro h; subst h; simp at hS
    simp [hne]
  · intro x
    simp [monomial]

lemma algDegLe_coord {m d : ℕ} (hd : 1 ≤ d) (i : Fin m) :
    AlgDegLe d (fun x : Vec m => x i) := by
  classical
  refine ⟨fun S => if S = {i} then 1 else 0, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ {i} := by intro h; subst h; simp at hS; omega
    simp [hne]
  · intro x
    simp [monomial]

lemma algDegLe_add {m d : ℕ} {f g : Vec m → ZMod 2}
    (hf : AlgDegLe d f) (hg : AlgDegLe d g) : AlgDegLe d (fun x => f x + g x) := by
  rcases hf with ⟨cf, hcf_deg, hcf_eq⟩
  rcases hg with ⟨cg, hcg_deg, hcg_eq⟩
  refine ⟨fun S => cf S + cg S, ?_, ?_⟩
  · intro S hS; dsimp only; rw [hcf_deg S hS, hcg_deg S hS, add_zero]
  · intro x; dsimp only; rw [hcf_eq x, hcg_eq x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring

lemma algDegLe_smul {m d : ℕ} (c : ZMod 2) {f : Vec m → ZMod 2} (hf : AlgDegLe d f) :
    AlgDegLe d (fun x => c * f x) := by
  rcases hf with ⟨cf, hcf_deg, hcf_eq⟩
  refine ⟨fun S => c * cf S, ?_, ?_⟩
  · intro S hS; dsimp only; rw [hcf_deg S hS, mul_zero]
  · intro x; dsimp only; rw [hcf_eq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring

lemma algDegLe_sum {ι : Type*} {m d : ℕ} (s : Finset ι) (F : ι → Vec m → ZMod 2)
    (hF : ∀ i ∈ s, AlgDegLe d (F i)) :
    AlgDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algDegLe_zero_fn
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = (fun x => F a x + ∑ i ∈ s, F i x) := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact algDegLe_add h1 h2

lemma algDegLe_mono {m d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {f : Vec m → ZMod 2} (hf : AlgDegLe d₁ f) :
    AlgDegLe d₂ f := by
  rcases hf with ⟨cf, hcf_deg, hcf_eq⟩
  exact ⟨cf, fun S hS => hcf_deg S (by omega), hcf_eq⟩

lemma algDegLe_mul {m d₁ d₂ : ℕ} {f g : Vec m → ZMod 2}
    (hf : AlgDegLe d₁ f) (hg : AlgDegLe d₂ g) :
    AlgDegLe (d₁ + d₂) (fun x => f x * g x) := by
  classical
  rcases hf with ⟨cf, hcf_deg, hcf_eq⟩
  rcases hg with ⟨cg, hcg_deg, hcg_eq⟩
  refine ⟨fun U => ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
      if S ∪ T = U then cf S * cg T else 0, ?_, ?_⟩
  · intro U hU
    refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
    split_ifs with hST
    · by_cases hS : d₁ < S.card
      · rw [hcf_deg S hS, zero_mul]
      · have hT : d₂ < T.card := by
          have hu := Finset.card_union_le S T
          rw [hST] at hu
          omega
        rw [hcg_deg T hT, mul_zero]
    · rfl
  · intro x
    dsimp only
    rw [hcf_eq x, hcg_eq x, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    calc ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            (cf S * monomial S x) * (cg T * monomial T x)
        = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
            ∑ U : Finset (Fin m), (if S ∪ T = U then cf S * cg T else 0) * monomial U x := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_eq_single (S ∪ T)]
          · simp only [↓reduceIte, ← monomial_mul]; ring
          · intro U _ hne; simp [Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = ∑ U : Finset (Fin m),
            (∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
              if S ∪ T = U then cf S * cg T else 0) * monomial U x := by
          have hswap1 :
              (∑ S : Finset (Fin m), ∑ T : Finset (Fin m), ∑ U : Finset (Fin m),
                (if S ∪ T = U then cf S * cg T else 0) * monomial U x) =
              ∑ S : Finset (Fin m), ∑ U : Finset (Fin m), ∑ T : Finset (Fin m),
                (if S ∪ T = U then cf S * cg T else 0) * monomial U x :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hswap1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp_rw [Finset.sum_mul]

lemma algDegLe_prod {ι : Type*} {m : ℕ} (s : Finset ι) (F : ι → Vec m → ZMod 2)
    (hF : ∀ i ∈ s, AlgDegLe 1 (F i)) :
    AlgDegLe s.card (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algDegLe_const (1 : ZMod 2)
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∏ i ∈ insert a s, F i x) = (fun x => F a x * ∏ i ∈ s, F i x) := by
      ext x; exact Finset.prod_insert ha
    rw [heq, Finset.card_insert_of_notMem ha, add_comm]
    exact algDegLe_mul h1 h2

/-- Precomposing any Boolean function of algebraic degree `≤ d` with any linear map preserves
    `AlgDegLe d`. -/
lemma algDegLe_comp_linearMap {k m d : ℕ} {f : Vec m → ZMod 2} (hf : AlgDegLe d f)
    (L : Vec k →ₗ[ZMod 2] Vec m) :
    AlgDegLe d (fun y => f (L y)) := by
  rcases hf with ⟨cf, hcf_deg, hcf_eq⟩
  have hcoord : ∀ i : Fin m, AlgDegLe 1 (fun y : Vec k => L y i) := by
    intro i
    have hlin : ∀ y : Vec k, L y i = ∑ j : Fin k, (L (Pi.single j 1) i) * y j := by
      intro y
      have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : ZMod 2) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hfun : (fun y : Vec k => L y i) = (fun y => ∑ j : Fin k, (L (Pi.single j 1) i) * y j) :=
      funext hlin
    rw [hfun]
    exact algDegLe_sum Finset.univ _ fun j _ => algDegLe_smul _ (algDegLe_coord le_rfl j)
  have hfn : (fun y => f (L y)) =
      (fun y => ∑ S : Finset (Fin m), cf S * monomial S (L y)) := by
    ext y; exact hcf_eq (L y)
  rw [hfn]
  refine algDegLe_sum Finset.univ _ fun S _ => ?_
  by_cases hS : d < S.card
  · have h0 : (fun y => cf S * monomial S (L y)) = (fun _ => 0) := by
      ext y; rw [hcf_deg S hS, zero_mul]
    rw [h0]; exact algDegLe_zero_fn
  · have hle : S.card ≤ d := Nat.le_of_not_lt hS
    exact algDegLe_smul _ (algDegLe_mono hle (algDegLe_prod S (fun i y => L y i) (fun i _ => hcoord i)))

/-! ### Elementary Inclusion–Exclusion Proof of Ax's Theorem -/

/-- Integer indicator `1` iff `x i = 1` for all `i ∈ A`, else `0`. -/
private def indAllOne {m : ℕ} (A : Finset (Fin m)) (x : Vec m) : ℤ :=
  if ∀ i ∈ A, x i = 1 then 1 else 0

private lemma sgn_monomial_eq {m : ℕ} (S : Finset (Fin m)) (x : Vec m) :
    sgn (monomial S x) = 1 + (-2 : ℤ) * indAllOne S x := by
  by_cases hall : ∀ i ∈ S, x i = 1
  · have hm : monomial S x = 1 := by
      simp only [monomial]
      exact Finset.prod_eq_one hall
    simp only [hm, indAllOne, sgn_one]
    rw [if_pos hall]
    norm_num
  · push Not at hall
    rcases hall with ⟨i, hiS, hne⟩
    have hxi0 : x i = 0 := by
      rcases zmod2_cases (x i) with h | h
      · exact h
      · exact absurd h hne
    have hm : monomial S x = 0 := Finset.prod_eq_zero hiS hxi0
    have hnot : ¬ ∀ j ∈ S, x j = 1 := fun h => hne (h i hiS)
    simp [hm, indAllOne, hnot, sgn_zero]

private lemma prod_indAllOne {m : ℕ} (U : Finset (Finset (Fin m))) (x : Vec m) :
    (∏ S ∈ U, indAllOne S x) = indAllOne (U.biUnion id) x := by
  by_cases hall : ∀ i ∈ U.biUnion id, x i = 1
  · have h1 : ∀ S ∈ U, indAllOne S x = 1 := by
      intro S hS
      simp only [indAllOne]
      rw [if_pos]
      intro i hi
      exact hall i (Finset.mem_biUnion.mpr ⟨S, hS, hi⟩)
    rw [Finset.prod_eq_one h1]
    simp only [indAllOne]
    rw [if_pos hall]
  · push Not at hall
    rcases hall with ⟨i, hiU, hne⟩
    rcases Finset.mem_biUnion.mp hiU with ⟨S, hSU, hiS⟩
    have hS0 : indAllOne S x = 0 := by
      simp only [indAllOne]
      rw [if_neg]
      intro h; exact hne (h i hiS)
    rw [Finset.prod_eq_zero hSU hS0]
    simp only [indAllOne]
    rw [if_neg]
    intro h; exact hne (h i hiU)

private lemma sum_indAllOne {m : ℕ} (A : Finset (Fin m)) :
    (∑ x : Vec m, indAllOne A x) = (2 : ℤ) ^ (m - A.card) := by
  classical
  simp only [indAllOne, Finset.sum_boole]
  -- Count `x : Vec m` with `∀ i ∈ A, x i = 1`: bijection with `({i : Fin m // i ∉ A} → ZMod 2)`!
  let e : {x : Vec m // ∀ i ∈ A, x i = 1} ≃ ({i : Fin m // i ∉ A} → ZMod 2) :=
    { toFun := fun x j => x.1 j.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ A then 1 else y ⟨i, hi⟩,
         fun i hi => by simp [hi]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; ext i
        by_cases hi : i ∈ A
        · simp [hi, hx i hi]
        · simp [hi]
      right_inv := fun y => by
        ext ⟨i, hi⟩; simp [hi] }
  have hcard : (Finset.univ.filter (fun x : Vec m => ∀ i ∈ A, x i = 1)).card =
      Fintype.card {x : Vec m // ∀ i ∈ A, x i = 1} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin]
  norm_cast

private lemma sgn_sum_finset {α : Type*} (T : Finset α) (g : α → ZMod 2) :
    sgn (∑ a ∈ T, g a) = ∏ a ∈ T, sgn (g a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sgn_add, Finset.prod_insert ha, ih]

/-- **Ax's Divisibility Theorem (elementary inclusion–exclusion proof)**:
    For every Boolean function `f : Vec m → ZMod 2` of algebraic degree at most `d` (`1 ≤ d`)
    and every `r : ℕ` with `r * d < m`, `2 ^ r ∣ wt f`. -/
theorem ax_pow_two_dvd_wt {m d r : ℕ} (hd : 1 ≤ d) (hr : r * d < m)
    (f : Vec m → ZMod 2) (hdeg : AlgDegLe d f) :
    (2 : ℕ) ^ r ∣ wt f := by
  classical
  rcases hdeg with ⟨coeffs, hcoeffs_deg, hf_eq⟩
  let T : Finset (Finset (Fin m)) := Finset.univ.filter (fun S => coeffs S = 1)
  have hT_card : ∀ S ∈ T, S.card ≤ d := by
    intro S hS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_contra hlt
    have h0 := hcoeffs_deg S (Nat.lt_of_not_ge hlt)
    rw [h0] at hS
    exact absurd hS (by decide)
  have hf_sumT : ∀ x : Vec m, f x = ∑ S ∈ T, monomial S x := by
    intro x
    rw [hf_eq x, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => coeffs S = 1)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S => ¬ coeffs S = 1), coeffs S * monomial S x = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases zmod2_cases (coeffs S) with hc | hc
      · rw [hc, zero_mul]
      · exact absurd hc hS
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [hS, one_mul]
  -- Expand `W f 0 = ∑ x, sgn (f x) = ∑ U ∈ T.powerset, (-2)^|U| * 2^(m - |⋃_{S ∈ U} S|)`!
  have hW0_exp :
      W f 0 = ∑ U ∈ T.powerset, (-2 : ℤ) ^ U.card * (2 : ℤ) ^ (m - (U.biUnion id).card) := by
    have hpt : ∀ x : Vec m,
        sgn (f x) = ∑ U ∈ T.powerset, (-2 : ℤ) ^ U.card * indAllOne (U.biUnion id) x := by
      intro x
      rw [hf_sumT x, sgn_sum_finset]
      simp_rw [sgn_monomial_eq, add_comm (1 : ℤ)]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
        prod_indAllOne]
    simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.mul_sum, sum_indAllOne]
  -- Split off `U = ∅` (which equals `2^m`) so `2 * wt f = - ∑_{U ≠ ∅} (-2)^|U| * 2^(m - |⋃ U|)`!
  have hsplit :
      (2 : ℤ) * (wt f : ℤ) =
        -(∑ U ∈ T.powerset.erase ∅, (-2 : ℤ) ^ U.card * (2 : ℤ) ^ (m - (U.biUnion id).card)) := by
    have h0 := W_zero_eq f
    have hempty : (∅ : Finset (Finset (Fin m))) ∈ T.powerset := Finset.empty_mem_powerset T
    have hadd := (Finset.add_sum_erase T.powerset
      (fun U => (-2 : ℤ) ^ U.card * (2 : ℤ) ^ (m - (U.biUnion id).card)) hempty).symm
    rw [hW0_exp] at h0
    rw [hadd] at h0
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.biUnion_empty, Nat.sub_zero] at h0
    linarith
  -- Every nonempty `U ⊆ T` has `2^(r + 1) ∣ (-2)^|U| * 2^(m - |⋃ U|)`!
  have hdvd_sum : (2 : ℤ) ^ (r + 1) ∣ (2 : ℤ) * (wt f : ℤ) := by
    rw [hsplit]
    refine dvd_neg.mpr (Finset.dvd_sum fun U hU => ?_)
    have hU_ne : U ≠ ∅ := (Finset.mem_erase.mp hU).1
    have hU_sub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    have hk_pos : 1 ≤ U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hU_ne)
    have hcard_union : (U.biUnion id).card ≤ U.card * d := by
      calc (U.biUnion id).card ≤ ∑ S ∈ U, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ U, d := Finset.sum_le_sum fun S hS => hT_card S (hU_sub hS)
        _ = U.card * d := by simp
    have hexp : r + 1 ≤ U.card + (m - (U.biUnion id).card) := by
      by_cases hkr : U.card ≤ r
      · have h1 : (U.biUnion id).card ≤ r * d := by nlinarith
        have h2 : (r - U.card) * d + U.card * d = r * d := by
          rw [← add_mul, Nat.sub_add_cancel hkr]
        have h3 : r - U.card ≤ (r - U.card) * d := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · omega
    have hfac : (-2 : ℤ) ^ U.card * (2 : ℤ) ^ (m - (U.biUnion id).card) =
        (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card + (m - (U.biUnion id).card)) := by
      rw [show (-2 : ℤ) = (-1) * 2 by norm_num, mul_pow, mul_assoc, ← pow_add]
    rw [hfac]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hexp) _
  -- Cancel one factor of 2 to conclude `2^r ∣ wt f`!
  rcases hdvd_sum with ⟨q, hq⟩
  have h2r : (2 : ℤ) ^ r ∣ (wt f : ℤ) := by
    refine ⟨q, ?_⟩
    rw [pow_succ'] at hq
    linarith
  exact_mod_cast h2r

/-- Specialization of Ax's theorem: `AlgDegLe d f` with `1 ≤ d` and `2 * d < m` implies `4 ∣ wt f`. -/
theorem ax_four_dvd_wt {m d : ℕ} (hd : 1 ≤ d) (hm : 2 * d < m)
    (f : Vec m → ZMod 2) (hdeg : AlgDegLe d f) :
    4 ∣ wt f := by
  simpa using ax_pow_two_dvd_wt (r := 2) hd hm f hdeg

/-! ### Balanced Walsh Divisibility and Nonlinearity Bound (Theorem 1) -/

/-- **Theorem 1a (Balanced Ax Walsh Divisibility)**:
    For every `n ≥ 4` and every balanced Boolean function `f : Vec (2*n) → ZMod 2` of
    algebraic degree at most `n - 1`, `16 ∣ W f ω` for all `ω : Vec (2*n)`. -/
theorem balanced_ax_sixteen_dvd_W {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f) (hdeg : AlgDegLe (n - 1) f) :
    ∀ ω : Vec (2 * n), (16 : ℤ) ∣ W f ω := by
  intro ω
  by_cases hω : ω = 0
  · subst hω; rw [show W f 0 = 0 from hbal]; exact dvd_zero 16
  · -- Pick a coordinate `i₀` where `ω i₀ = 1` and parameterize the hyperplane `H₀ = {ω · x = 0}`!
    have hex : ∃ i : Fin (2 * n), ω i = 1 := by
      by_contra hall; push Not at hall; apply hω; ext i
      rcases zmod2_cases (ω i) with h | h
      · exact h
      · exact absurd h (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    -- Bijection `e : Vec (2*n - 1) × ZMod 2 ≃ₗ Vec (2*n)` such that `ω · e (y, b) = b`!
    -- Build directly via `i₀`: embed `Fin (2*n - 1)` into `{j : Fin (2*n) // j ≠ i₀}`!
    have hcard_ne : Fintype.card {j : Fin (2 * n) // j ≠ i₀} = 2 * n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    let eIdx : Fin (2 * n - 1) ≃ {j : Fin (2 * n) // j ≠ i₀} :=
      (Fintype.equivFinOfCardEq hcard_ne).symm
    let eH : (Vec (2 * n - 1) × ZMod 2) →ₗ[ZMod 2] Vec (2 * n) :=
      { toFun := fun p j =>
          if hj : j = i₀ then p.2 + ∑ k : Fin (2 * n - 1), ω (eIdx k).1 * p.1 k
          else p.1 (eIdx.symm ⟨j, hj⟩)
        map_add' := fun p q => by
          ext j
          by_cases hj : j = i₀
          · simp only [hj, ↓reduceDIte, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add,
              Finset.sum_add_distrib]
            ring
          · simp [hj]
        map_smul' := fun c p => by
          ext j
          by_cases hj : j = i₀
          · simp only [hj, ↓reduceDIte, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, RingHom.id_apply]
            rw [mul_add, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
          · simp [hj] }
    have heH_dot : ∀ (y : Vec (2 * n - 1)) (b : ZMod 2), dotProduct ω (eH (y, b)) = b := by
      intro y b
      simp only [dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hterm0 : ω i₀ * eH (y, b) i₀ = b + ∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k := by
        simp [eH, hi₀]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, ω j * eH (y, b) j =
          ∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k := by
        have hsub : ∑ j ∈ Finset.univ.erase i₀, ω j * eH (y, b) j =
            ∑ j : {j : Fin (2 * n) // j ≠ i₀}, ω j.1 * eH (y, b) j.1 := by
          exact Finset.sum_subtype (Finset.univ.erase i₀)
            (p := fun j => j ≠ i₀) (fun j => by simp) (fun j => ω j * eH (y, b) j)
        rw [hsub, ← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : (eIdx k).1 ≠ i₀ := (eIdx k).2
        simp [eH, hne]
      rw [hterm0, hrest]
      calc b + (∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k) +
            ∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k
          = b + ((∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k) +
              ∑ k : Fin (2 * n - 1), ω (eIdx k).1 * y k) := by ring
        _ = b + 0 := by rw [zmod2_add_self]
        _ = b := add_zero b
    have heH_bij : Function.Bijective eH := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        rintro ⟨y, b⟩ h0
        have hb : b = 0 := by
          have := heH_dot y b
          rw [h0, dotProduct_zero] at this
          exact this.symm
        have hy : y = 0 := by
          ext k
          have hj := congrFun h0 (eIdx k).1
          have hne : (eIdx k).1 ≠ i₀ := (eIdx k).2
          simpa [eH, hne] using hj
        ext
        · exact congrFun hy _
        · exact hb
      · simp only [Fintype.card_prod, card_vec, ZMod.card]
        rw [← pow_succ]; congr 1; omega
    let eEquiv : (Vec (2 * n - 1) × ZMod 2) ≃ Vec (2 * n) := Equiv.ofBijective eH heH_bij
    -- Define `g : Vec (2*n - 1) → ZMod 2` by `g y = f (eH (y, 0))`!
    let L0 : Vec (2 * n - 1) →ₗ[ZMod 2] Vec (2 * n) :=
      eH.comp (LinearMap.inl (ZMod 2) (Vec (2 * n - 1)) (ZMod 2))
    let g : Vec (2 * n - 1) → ZMod 2 := fun y => f (L0 y)
    have hg_deg : AlgDegLe (n - 1) g := algDegLe_comp_linearMap hdeg L0
    have h4_wt : 4 ∣ wt g := ax_four_dvd_wt (by omega) (by omega) g hg_deg
    -- Express `W f 0` and `W f ω` via `eEquiv`:
    -- `W f 0 = S₀ + S₁ = 0` and `W f ω = S₀ - S₁ = 2 * S₀ = 2 * W g 0 = 2^{2n} - 4 * wt g`!
    let S0 : ℤ := ∑ y : Vec (2 * n - 1), sgn (f (eH (y, 0)))
    let S1 : ℤ := ∑ y : Vec (2 * n - 1), sgn (f (eH (y, 1)))
    have hW0_split : W f 0 = S0 + S1 := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
      rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type]
      simp_rw [sum_zmod2, Finset.sum_add_distrib]
      rfl
    have hWω_split : W f ω = S0 - S1 := by
      simp only [W, walsh]
      rw [← Equiv.sum_comp eEquiv, Fintype.sum_prod_type]
      have hpair : ∀ y : Vec (2 * n - 1),
          (∑ b : ZMod 2, sgn (f (eEquiv (y, b))) * sgn (dotProduct ω (eEquiv (y, b)))) =
          sgn (f (eH (y, 0))) - sgn (f (eH (y, 1))) := by
        intro y
        rw [sum_zmod2]
        change sgn (f (eH (y, 0))) * sgn (dotProduct ω (eH (y, 0))) +
            sgn (f (eH (y, 1))) * sgn (dotProduct ω (eH (y, 1))) = _
        rw [heH_dot, heH_dot, sgn_zero, sgn_one]; ring
      simp_rw [hpair, Finset.sum_sub_distrib]
      rfl
    have hS0_eq : S0 = W g 0 := by
      simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one, g, L0, S0]
      rfl
    have hWω_eq : W f ω = (2 : ℤ) ^ (2 * n) - 4 * (wt g : ℤ) := by
      have hbal0 : S0 + S1 = 0 := by rw [← hW0_split]; exact hbal
      have hWg0 : W g 0 = (2 : ℤ) ^ (2 * n - 1) - 2 * (wt g : ℤ) := W_zero_eq g
      have hpow : 2 * (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (2 * n) := by
        rw [← pow_succ']; congr 1; omega
      linarith
    rw [hWω_eq]
    have h16_pow : (16 : ℤ) ∣ (2 : ℤ) ^ (2 * n) := by
      have : (2 : ℤ) ^ (2 * n) = 16 * (2 : ℤ) ^ (2 * n - 4) := by
        calc (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ (4 + (2 * n - 4)) := by rw [Nat.add_sub_of_le (by omega)]
          _ = 16 * (2 : ℤ) ^ (2 * n - 4) := by rw [pow_add]; norm_num
      exact ⟨(2 : ℤ) ^ (2 * n - 4), this⟩
    have h16_wt : (16 : ℤ) ∣ 4 * (wt g : ℤ) := by
      rcases h4_wt with ⟨q, hq⟩
      exact ⟨(q : ℤ), by push_cast [hq]; ring⟩
    exact dvd_sub h16_pow h16_wt

/-- **Theorem 1 (Universal Balanced Ax Nonlinearity Bound, ALL `n ≥ 4`, unrestricted)**:
    Every balanced Boolean function `f : Vec (2*n) → ZMod 2` of algebraic degree at most `n - 1`
    satisfies `∃ ω, 2^n + 16 ≤ |W f ω|` (equivalently `NL(f) ≤ 2^{2n-1} - 2^{n-1} - 8`). -/
theorem balanced_ax_nonlinearity_bound {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f) (hdeg : AlgDegLe (n - 1) f) :
    ∃ ω : Vec (2 * n), (2 : ℤ) ^ n + 16 ≤ |W f ω| := by
  by_contra hno
  push Not at hno
  have h16W := balanced_ax_sixteen_dvd_W hn f hbal hdeg
  have h16_2n : (16 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  have hle : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n := by
    intro ω
    have hlt := hno ω
    rcases h16W ω with ⟨k, hk⟩
    rcases h16_2n with ⟨q, hq⟩
    rw [hk, hq] at hlt ⊢
    rw [abs_mul, show |(16 : ℤ)| = 16 by decide] at hlt ⊢
    omega
  have hsum_le : ∑ ω : Vec (2 * n), (W f ω) ^ 2 ≤ ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
    have hsplit : ∑ ω : Vec (2 * n), (W f ω) ^ 2 =
        (W f 0) ^ 2 + ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun ω => (W f ω) ^ 2) (Finset.mem_univ 0)).symm
    rw [hsplit, show W f 0 = 0 from hbal, zero_pow (by decide), zero_add]
    calc ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2
        ≤ ∑ _ω ∈ Finset.univ.erase (0 : Vec (2 * n)), (2 : ℤ) ^ (2 * n) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [← sq_abs]
          calc |W f ω| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hle ω) 2
            _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ = ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, card_vec, nsmul_eq_mul]
          have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by decide)
          rw [Nat.cast_sub h1]; simp
  have hp := parseval_W f
  have h4n : (2 : ℤ) ^ (2 * (2 * n)) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  nlinarith

/-- Helper: convert `|W f ω| ≥ B` directly into Hamming distance to an affine function! -/
lemma distH_affine_of_walsh_ge {m : ℕ} (f : Vec m → ZMod 2) (ω : Vec m) {B : ℤ}
    (hB : B ≤ |W f ω|) :
    ∃ c : ZMod 2, 2 * (distH f (fun x => dotProduct ω x + c) : ℤ) ≤ (2 : ℤ) ^ m - B := by
  have h0 : W f ω = (2 : ℤ) ^ m - 2 * (distH f (fun x => dotProduct ω x + 0) : ℤ) := by
    have := sum_sgn_mul_sgn_eq_distH f (fun x => dotProduct ω x + 0)
    simpa [W, walsh] using this
  have h1 : -W f ω = (2 : ℤ) ^ m - 2 * (distH f (fun x => dotProduct ω x + 1) : ℤ) := by
    have := sum_sgn_mul_sgn_eq_distH f (fun x => dotProduct ω x + 1)
    have hneg : ∑ x : Vec m, sgn (f x) * sgn (dotProduct ω x + 1) = -W f ω := by
      simp only [W, walsh, sgn_add, sgn_one, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  rcases le_or_gt 0 (W f ω) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hB
    exact ⟨0, by linarith⟩
  · rw [abs_of_neg hneg] at hB
    exact ⟨1, by linarith⟩

/-- **Explicit `2n = 12` Hamming-Distance Corollary**:
    Every balanced 12-variable Boolean function `f : Vec 12 → ZMod 2` of algebraic degree `≤ 5`
    has Hamming distance at most `2008` to some affine function (strictly below Dobbertin's `2010`). -/
theorem balanced_12var_deg5_distH_bound (f : Vec 12 → ZMod 2)
    (hbal : IsBalanced f) (hdeg : AlgDegLe 5 f) :
    ∃ (ω : Vec 12) (c : ZMod 2), distH f (fun x => dotProduct ω x + c) ≤ 2008 := by
  have hW := balanced_ax_nonlinearity_bound (n := 6) (by decide) f hbal hdeg
  rcases hW with ⟨ω, hω⟩
  rcases distH_affine_of_walsh_ge f ω hω with ⟨c, hc⟩
  refine ⟨ω, c, ?_⟩
  norm_num at hc
  omega

end NLB12Unrestricted
