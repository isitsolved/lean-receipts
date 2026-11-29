import E9Elimination.Uncertainty
import E9Elimination.E9Tools

/-!
# Exact Maiorana–McFarland `(n + d)`-Flat Reduction in Lean 4

This module closes the formalization bridge between Boolean functions in `2n` variables and
the balanced bounded-spectrum polytope `𝒫_d(K, Δ)` on `𝔽₂^{2d}`:

1. **Maiorana–McFarland bent functions (`maioranaMcFarland`, `maioranaMcFarland_isBent`):**
   For any bijection `π : Vec n → Vec n` and arbitrary `h : Vec n → ZMod 2`, the function
   `B(x, y) = x · π(y) + h(y)` on `Vec (2 * n)` is bent (`|W B ω| = 2^n` everywhere).
2. **Exact Fiber-Aligned `(n + d)`-Flat Reduction (`maiorana_mcfarland_flat_reduction`):**
   Let `W_d = y₀ + im(L_Y) ⊆ 𝔽₂^n` be an affine `d`-flat (`d < n`) whose image `π(W_d)` is
   an affine `d`-flat `a₀ + im(L_X) ⊆ 𝔽₂^n` (automatic for every affine bijection `π`, and
   also valid for nonlinear `π` linearizable on `W_d`). Let `f : Vec (2*n) → ZMod 2` be ANY
   balanced Boolean function agreeing with `B` outside the fiber-aligned `(n + d)`-flat
   `E_{n+d} = 𝔽₂^n × W_d`. If `∀ ω, |W f ω| ≤ 2^n + Δ` (`0 ≤ Δ < 2^n`), then:
   - `0 ∈ π(W_d)` (otherwise `∃ b, |W f (0, b)| = 2^{n+1} > 2^n + Δ`), and
   - summing `(-1)^f` over cosets of `(im L_X)⊥` defines an even-integer vector
     `w ∈ 𝒫_d(2^{n-d}, Δ) ∩ (2ℤ)^{2^{2d}}` with
       `∑ z : Vec (2*d), ((2^{n-d})^2 - (w z)^2) ≤ (2^{n-d} - 1) * Δ^2`.
3. **Hamming-Distance / Nonlinearity Conversion (`walsh_lb_implies_affine_distH`):**
   Converts `|W f ω| ≥ 2^n + 12` directly into an explicit affine function `ω · z + c` at
   Hamming distance `distH f (fun z => dotProduct ω z + c) ≤ 2^{2n - 1} - 2^{n - 1} - 6`
   (which equals `2010 = NLB₁₂` at `n = 6`).
-/

open Finset BigOperators E9Elimination

namespace E2nMinus3

/-! ### Splitting `Vec (2 * m)` into `Vec m × Vec m` -/

/-- Left `m` coordinates of `z : Vec (2 * m)`. -/
def vecLeft {m : ℕ} (z : Vec (2 * m)) : Vec m :=
  fun i => z ⟨i.1, by omega⟩

/-- Right `m` coordinates of `z : Vec (2 * m)`. -/
def vecRight {m : ℕ} (z : Vec (2 * m)) : Vec m :=
  fun i => z ⟨m + i.1, by omega⟩

/-- Join `x, y : Vec m` into `Vec (2 * m)`. -/
def vecJoin {m : ℕ} (x y : Vec m) : Vec (2 * m) :=
  fun i => if h : i.1 < m then x ⟨i.1, h⟩ else y ⟨i.1 - m, by omega⟩

@[simp] lemma vecLeft_vecJoin {m : ℕ} (x y : Vec m) :
    vecLeft (vecJoin x y) = x := by
  ext i
  simp [vecLeft, vecJoin, i.2]

@[simp] lemma vecRight_vecJoin {m : ℕ} (x y : Vec m) :
    vecRight (vecJoin x y) = y := by
  ext i
  have hnot : ¬ (m + i.1 < m) := by omega
  simp [vecRight, vecJoin, hnot]

@[simp] lemma vecJoin_vecLeft_vecRight {m : ℕ} (z : Vec (2 * m)) :
    vecJoin (vecLeft z) (vecRight z) = z := by
  ext i
  dsimp [vecJoin, vecLeft, vecRight]
  split_ifs with h
  · rfl
  · congr 1
    ext
    dsimp
    omega

lemma vecJoin_zero_zero (m : ℕ) : vecJoin (0 : Vec m) (0 : Vec m) = 0 := by
  ext i
  simp [vecJoin]

/-- Canonical equivalence `Vec m × Vec m ≃ Vec (2 * m)`. -/
def vecPairEquiv (m : ℕ) : Vec m × Vec m ≃ Vec (2 * m) where
  toFun p := vecJoin p.1 p.2
  invFun z := (vecLeft z, vecRight z)
  left_inv := fun ⟨x, y⟩ => by simp
  right_inv := vecJoin_vecLeft_vecRight

lemma sum_vec2 {m : ℕ} {α : Type*} [AddCommMonoid α] (F : Vec (2 * m) → α) :
    (∑ z : Vec (2 * m), F z) = ∑ x : Vec m, ∑ y : Vec m, F (vecJoin x y) := by
  rw [← Equiv.sum_comp (vecPairEquiv m) F, Fintype.sum_prod_type]
  rfl

lemma dotProduct_vecJoin {m : ℕ} (a b x y : Vec m) :
    dotProduct (vecJoin a b) (vecJoin x y) = dotProduct a x + dotProduct b y := by
  simp only [dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * m)))
    (fun i => i.1 < m)]
  congr 1
  · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩
    · intro i hi
      have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
      simp [vecJoin, hlt]
  · refine Finset.sum_bij
      (fun i hi => ⟨i.1 - m, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : ¬ i₁.1 < m := (Finset.mem_filter.mp hi₁).2
      have h2 : ¬ i₂.1 < m := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.1 - m = i₂.1 - m := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨m + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hge : ¬ i.1 < m := (Finset.mem_filter.mp hi).2
      simp [vecJoin, hge]

/-! ### Maiorana–McFarland Bent Functions and Affine Flats -/

/-- Standard Maiorana–McFarland bent function `B(x, y) = x · π(y) + h(y)` on `𝔽₂^{2n}`. -/
def maioranaMcFarland {n : ℕ} (π : Vec n → Vec n) (h : Vec n → ZMod 2) :
    Vec (2 * n) → ZMod 2 :=
  fun z => dotProduct (vecLeft z) (π (vecRight z)) + h (vecRight z)

/-- Membership in the affine `d`-flat `y₀ + im(L) ⊆ 𝔽₂^n`. -/
def inAffineFlat {n d : ℕ} (y₀ : Vec n) (L : Vec d →ₗ[ZMod 2] Vec n) (y : Vec n) : Prop :=
  ∃ u : Vec d, y = y₀ + L u

lemma vec_add_eq_zero_iff {m : ℕ} (u v : Vec m) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    calc u = u + (v + v) := by rw [vec_add_self, add_zero]
      _ = (u + v) + v := by rw [add_assoc]
      _ = v := by rw [h, zero_add]
  · intro h; rw [h, vec_add_self]

/-- Exact Walsh–Hadamard formula for a Maiorana–McFarland bent function `B(x, y) = x · π(y) + h(y)`. -/
lemma W_maioranaMcFarland {n : ℕ} (π : Vec n → Vec n) (hπ : Function.Bijective π)
    (h : Vec n → ZMod 2) (a b : Vec n) :
    W (maioranaMcFarland π h) (vecJoin a b) =
      (2 : ℤ) ^ n * sgn (h ((Equiv.ofBijective π hπ).symm a) +
        dotProduct b ((Equiv.ofBijective π hπ).symm a)) := by
  let e := Equiv.ofBijective π hπ
  simp only [W, walsh]
  rw [sum_vec2]
  have hterm : ∀ x y : Vec n,
      sgn (maioranaMcFarland π h (vecJoin x y)) * sgn (dotProduct (vecJoin a b) (vecJoin x y)) =
        sgn (h y + dotProduct b y) * sgn (dotProduct x (π y + a)) := by
    intro x y
    simp only [maioranaMcFarland, vecLeft_vecJoin, vecRight_vecJoin, dotProduct_vecJoin,
      dotProduct_add, sgn_add]
    rw [dotProduct_comm_vec a x]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Vec n,
      (∑ x : Vec n, sgn (h y + dotProduct b y) * sgn (dotProduct x (π y + a))) =
        sgn (h y + dotProduct b y) * (if π y + a = 0 then (2 : ℤ) ^ n else 0) := by
    intro y
    rw [← Finset.mul_sum, sum_sgn_dotProduct]
  simp_rw [hinner]
  have hiff : ∀ y : Vec n, (π y + a = 0) ↔ (y = e.symm a) := by
    intro y
    rw [vec_add_eq_zero_iff]
    exact ⟨fun hy => by simpa [e] using congrArg e.symm hy,
      fun hy => by rw [hy]; exact e.apply_symm_apply a⟩
  simp_rw [hiff]
  simp [e, mul_comm]

/-- Every Maiorana–McFarland function with bijective `π` is bent on `𝔽₂^{2n}`. -/
theorem maioranaMcFarland_isBent {n : ℕ} (π : Vec n → Vec n) (hπ : Function.Bijective π)
    (h : Vec n → ZMod 2) : IsBent (maioranaMcFarland π h) := by
  intro ω
  rw [← vecJoin_vecLeft_vecRight ω, W_maioranaMcFarland π hπ h, abs_mul, abs_sgn, mul_one,
    abs_of_nonneg (by positivity)]

/-! ### Linear-Algebraic Fiber & Orthogonality Lemmas via Fourier Double Counting -/

/-- Every fiber of `linAdjoint L : Vec n →ₗ Vec d` (`L` injective, `d ≤ n`) has cardinality `2^{n-d}`. -/
lemma card_fiber_linAdjoint {n d : ℕ} (hdn : d ≤ n)
    (L : Vec d →ₗ[ZMod 2] Vec n) (hL : Function.Injective L) (u : Vec d) :
    (Finset.univ.filter (fun x : Vec n => linAdjoint L x = u)).card = 2 ^ (n - d) := by
  have hlhs :
      (∑ x : Vec n, ∑ v : Vec d, sgn (dotProduct v (linAdjoint L x + u))) =
        (2 : ℤ) ^ d * ((Finset.univ.filter (fun x : Vec n => linAdjoint L x = u)).card : ℤ) := by
    simp_rw [sum_sgn_dotProduct, vec_add_eq_zero_iff, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hrhs :
      (∑ x : Vec n, ∑ v : Vec d, sgn (dotProduct v (linAdjoint L x + u))) = (2 : ℤ) ^ n := by
    rw [Finset.sum_comm]
    have hsplit : ∀ v : Vec d,
        (∑ x : Vec n, sgn (dotProduct v (linAdjoint L x + u))) =
          sgn (dotProduct v u) * (if L v = 0 then (2 : ℤ) ^ n else 0) := by
      intro v
      have hterm : ∀ x : Vec n,
          sgn (dotProduct v (linAdjoint L x + u)) =
            sgn (dotProduct v u) * sgn (dotProduct x (L v)) := by
        intro x
        rw [dotProduct_add, sgn_add, dotProduct_comm_vec v (linAdjoint L x),
          dotProduct_linAdjoint, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum, sum_sgn_dotProduct]
    simp_rw [hsplit]
    have hinj : ∀ v : Vec d, (L v = 0) ↔ (v = 0) := fun v =>
      ⟨fun hv => hL (by rw [hv, map_zero]), fun hv => by rw [hv, map_zero]⟩
    simp_rw [hinj]
    simp [sgn_zero]
  have hpow : (2 : ℤ) ^ n = (2 : ℤ) ^ d * (2 : ℤ) ^ (n - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdn]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hcard : ((Finset.univ.filter (fun x : Vec n => linAdjoint L x = u)).card : ℤ) =
      (2 : ℤ) ^ (n - d) := by
    nlinarith
  exact_mod_cast hcard

/-- `linAdjoint L : Vec n →ₗ Vec d` is surjective whenever `L` is injective and `d ≤ n`. -/
lemma linAdjoint_surjective {n d : ℕ} (hdn : d ≤ n)
    (L : Vec d →ₗ[ZMod 2] Vec n) (hL : Function.Injective L) (u : Vec d) :
    ∃ x : Vec n, linAdjoint L x = u := by
  have hcard := card_fiber_linAdjoint hdn L hL u
  have hpos : 0 < (Finset.univ.filter (fun x : Vec n => linAdjoint L x = u)).card := by
    rw [hcard]; positivity
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- If `δ ∉ im(L)`, then there exists `b₁ ∈ ker(Lᵀ)` with `b₁ · δ = 1`. -/
lemma exists_ker_linAdjoint_dot_one {n d : ℕ} (hdn : d ≤ n)
    (L : Vec d →ₗ[ZMod 2] Vec n) (hL : Function.Injective L)
    (δ : Vec n) (hδ : ∀ u : Vec d, L u ≠ δ) :
    ∃ b₁ : Vec n, linAdjoint L b₁ = 0 ∧ dotProduct b₁ δ = 1 := by
  set K := Finset.univ.filter (fun b : Vec n => linAdjoint L b = 0)
  have hsum0 : (2 : ℤ) ^ d * ∑ b ∈ K, sgn (dotProduct b δ) = 0 := by
    have h1 : (2 : ℤ) ^ d * ∑ b ∈ K, sgn (dotProduct b δ) =
        ∑ b : Vec n, (∑ v : Vec d, sgn (dotProduct v (linAdjoint L b))) * sgn (dotProduct b δ) := by
      have hfilt : ∀ b : Vec n,
          (∑ v : Vec d, sgn (dotProduct v (linAdjoint L b))) * sgn (dotProduct b δ) =
            if b ∈ K then (2 : ℤ) ^ d * sgn (dotProduct b δ) else 0 := by
        intro b
        rw [sum_sgn_dotProduct]
        by_cases hb : linAdjoint L b = 0
        · simp [K, hb]
        · simp [K, hb]
      simp_rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
      have hKeq : Finset.univ.filter (fun b : Vec n => b ∈ K) = K := by ext b; simp
      rw [hKeq]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hterm : ∀ b : Vec n,
        sgn (dotProduct v (linAdjoint L b)) * sgn (dotProduct b δ) =
          sgn (dotProduct b (L v + δ)) := by
      intro b
      rw [dotProduct_add, sgn_add, dotProduct_comm_vec v (linAdjoint L b), dotProduct_linAdjoint]
    simp_rw [hterm, sum_sgn_dotProduct]
    have hne : L v + δ ≠ 0 := fun h => hδ v ((vec_add_eq_zero_iff (L v) δ).mp h)
    simp [hne]
  have hpos2d : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  have hsumK : ∑ b ∈ K, sgn (dotProduct b δ) = 0 := by nlinarith
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ b ∈ K, dotProduct b δ = 0 := by
    intro b hb
    rcases zmod2_cases (dotProduct b δ) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone b (Finset.mem_filter.mp hb).2)
  have hposK : ∑ b ∈ K, sgn (dotProduct b δ) = (K.card : ℤ) := by
    calc ∑ b ∈ K, sgn (dotProduct b δ)
        = ∑ _b ∈ K, (1 : ℤ) := Finset.sum_congr rfl fun b hb => by rw [hall0 b hb, sgn_zero]
      _ = (K.card : ℤ) := by simp
  have hKcard : K.card = 2 ^ (n - d) := card_fiber_linAdjoint hdn L hL 0
  have hKpos : (0 : ℤ) < (K.card : ℤ) := by rw [hKcard]; positivity
  linarith

/-! ### Exact Maiorana–McFarland `(n + d)`-Flat Reduction Theorem -/

/-- Exact Walsh decomposition of a modification `f` of `B = maioranaMcFarland π h`
    on `E_{n+d} = 𝔽₂^n × (y₀ + im L_Y)`. -/
private lemma W_modified_flat_aux {n d : ℕ}
    (π : Vec n → Vec n) (hπ : Function.Bijective π) (h : Vec n → ZMod 2)
    (y₀ : Vec n) (LY : Vec d →ₗ[ZMod 2] Vec n) (hLY : Function.Injective LY)
    (f : Vec (2 * n) → ZMod 2)
    (hf_out : ∀ z : Vec (2 * n), ¬ inAffineFlat y₀ LY (vecRight z) →
      f z = maioranaMcFarland π h z)
    (a b : Vec n) :
    (inAffineFlat y₀ LY ((Equiv.ofBijective π hπ).symm a) →
      W f (vecJoin a b) =
        sgn (dotProduct b y₀) *
          ∑ x : Vec n, ∑ v : Vec d,
            sgn (f (vecJoin x (y₀ + LY v))) * sgn (dotProduct a x + dotProduct (linAdjoint LY b) v)) ∧
    (¬ inAffineFlat y₀ LY ((Equiv.ofBijective π hπ).symm a) →
      W f (vecJoin a b) =
        (2 : ℤ) ^ n * sgn (h ((Equiv.ofBijective π hπ).symm a) +
          dotProduct b ((Equiv.ofBijective π hπ).symm a)) +
        sgn (dotProduct b y₀) *
          ∑ x : Vec n, ∑ v : Vec d,
            sgn (f (vecJoin x (y₀ + LY v))) * sgn (dotProduct a x + dotProduct (linAdjoint LY b) v)) := by
  classical
  let e := Equiv.ofBijective π hπ
  let B := maioranaMcFarland π h
  -- Split `W f (vecJoin a b) - W B (vecJoin a b)` onto the flat `y ∈ W_d`!
  have hdiff :
      W f (vecJoin a b) - W B (vecJoin a b) =
        ∑ y : Vec n, if inAffineFlat y₀ LY y then
          ∑ x : Vec n, (sgn (f (vecJoin x y)) - sgn (B (vecJoin x y))) *
            sgn (dotProduct a x + dotProduct b y)
        else 0 := by
    simp only [W, walsh]
    rw [sum_vec2, sum_vec2, Finset.sum_comm,
      show (∑ x : Vec n, ∑ y : Vec n, sgn (B (vecJoin x y)) * sgn (dotProduct (vecJoin a b) (vecJoin x y))) =
        ∑ y : Vec n, ∑ x : Vec n, sgn (B (vecJoin x y)) * sgn (dotProduct (vecJoin a b) (vecJoin x y))
        from Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    by_cases hy : inAffineFlat y₀ LY y
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_vecJoin]; ring
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hfeq : f (vecJoin x y) = B (vecJoin x y) := by
        apply hf_out (vecJoin x y)
        simpa [vecRight_vecJoin] using hy
      rw [hfeq]; ring
  -- Reindex the `y ∈ W_d` sum by `v : Vec d ↦ y₀ + LY v`!
  have hreindex : ∀ G : Vec n → ℤ,
      (∑ y : Vec n, if inAffineFlat y₀ LY y then G y else 0) =
        ∑ v : Vec d, G (y₀ + LY v) := by
    intro G
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun v _ => y₀ + LY v) ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩
    · intro v₁ _ v₂ _ heq
      have hsub : LY v₁ = LY v₂ := by
        have h1 := congrArg (fun t => y₀ + t) heq
        simpa [add_assoc, vec_add_self] using h1
      exact hLY hsub
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨v, rfl⟩
      exact ⟨v, Finset.mem_univ v, rfl⟩
    · intro _ _; rfl
  -- Evaluate the `f` part and the `B` part on the flat!
  have hf_flat :
      (∑ v : Vec d, ∑ x : Vec n,
        sgn (f (vecJoin x (y₀ + LY v))) * sgn (dotProduct a x + dotProduct b (y₀ + LY v))) =
      sgn (dotProduct b y₀) *
        ∑ x : Vec n, ∑ v : Vec d,
          sgn (f (vecJoin x (y₀ + LY v))) * sgn (dotProduct a x + dotProduct (linAdjoint LY b) v) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dotProduct_add, dotProduct_linAdjoint, sgn_add, sgn_add, sgn_add]
    ring
  have hB_flat :
      (∑ y : Vec n, if inAffineFlat y₀ LY y then
        ∑ x : Vec n, sgn (B (vecJoin x y)) * sgn (dotProduct a x + dotProduct b y) else 0) =
      if inAffineFlat y₀ LY (e.symm a) then W B (vecJoin a b) else 0 := by
    have hinner : ∀ y : Vec n,
        (∑ x : Vec n, sgn (B (vecJoin x y)) * sgn (dotProduct a x + dotProduct b y)) =
          sgn (h y + dotProduct b y) * (if π y + a = 0 then (2 : ℤ) ^ n else 0) := by
      intro y
      have ht : ∀ x : Vec n,
          sgn (B (vecJoin x y)) * sgn (dotProduct a x + dotProduct b y) =
            sgn (h y + dotProduct b y) * sgn (dotProduct x (π y + a)) := by
        intro x
        simp only [B, maioranaMcFarland, vecLeft_vecJoin, vecRight_vecJoin,
          dotProduct_add, sgn_add]
        rw [dotProduct_comm_vec a x]
        ring
      simp_rw [ht, ← Finset.mul_sum, sum_sgn_dotProduct]
    simp_rw [hinner]
    have hiff : ∀ y : Vec n, (π y + a = 0) ↔ (y = e.symm a) := fun y => by
      rw [vec_add_eq_zero_iff]
      exact ⟨fun hy => by simpa [e] using congrArg e.symm hy,
        fun hy => by rw [hy]; exact e.apply_symm_apply a⟩
    simp_rw [hiff]
    have hterm2 : ∀ y : Vec n,
        (if inAffineFlat y₀ LY y then
          sgn (h y + dotProduct b y) * (if y = e.symm a then (2 : ℤ) ^ n else 0) else 0) =
        if y = e.symm a then
          (if inAffineFlat y₀ LY (e.symm a) then
            (2 : ℤ) ^ n * sgn (h (e.symm a) + dotProduct b (e.symm a)) else 0)
        else 0 := by
      intro y
      by_cases hy : y = e.symm a
      · subst hy; by_cases hf : inAffineFlat y₀ LY (e.symm a) <;> simp [hf, mul_comm]
      · simp [hy]
    simp_rw [hterm2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [W_maioranaMcFarland π hπ h a b]
  have hsplit_diff :
      (∑ y : Vec n, if inAffineFlat y₀ LY y then
        ∑ x : Vec n, (sgn (f (vecJoin x y)) - sgn (B (vecJoin x y))) *
          sgn (dotProduct a x + dotProduct b y) else 0) =
      (∑ y : Vec n, if inAffineFlat y₀ LY y then
        ∑ x : Vec n, sgn (f (vecJoin x y)) * sgn (dotProduct a x + dotProduct b y) else 0) -
      (∑ y : Vec n, if inAffineFlat y₀ LY y then
        ∑ x : Vec n, sgn (B (vecJoin x y)) * sgn (dotProduct a x + dotProduct b y) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : inAffineFlat y₀ LY y
    · simp only [hy, ↓reduceIte, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp [hy]
  rw [hsplit_diff, hreindex, hf_flat, hB_flat] at hdiff
  have hWB := W_maioranaMcFarland π hπ h a b
  constructor
  · intro hin
    simp only [show inAffineFlat y₀ LY (e.symm a) from hin, ↓reduceIte] at hdiff
    linarith
  · intro hout
    simp only [show ¬ inAffineFlat y₀ LY (e.symm a) from hout, ↓reduceIte, sub_zero] at hdiff
    have hWB' : W B (vecJoin a b) = (2 : ℤ) ^ n * sgn (h ((Equiv.ofBijective π hπ).symm a) +
        dotProduct b ((Equiv.ofBijective π hπ).symm a)) := hWB
    linarith

/-- **Exact Maiorana–McFarland `(n + d)`-Flat Reduction (Proposition 1)**:
    Let `B(x, y) = x · π(y) + h(y)` be a Maiorana–McFarland bent function on `𝔽₂^{2n}` (`d < n`),
    let `W_d = y₀ + im(L_Y)` be an affine `d`-flat whose image `π(W_d) = a₀ + im(L_X)` is an affine
    `d`-flat, and let `f : Vec (2*n) → ZMod 2` be ANY balanced Boolean function agreeing with `B`
    outside `E_{n+d} = 𝔽₂^n × W_d`. If `∀ ω, |W f ω| ≤ 2^n + Δ` (`0 ≤ Δ < 2^n`), then there exists
    an even-integer vector `w ∈ 𝒫_d(2^{n-d}, Δ) ∩ (2ℤ)^{2^{2d}}` whose `L²` deficit is at most
    `(2^{n-d} - 1) * Δ²`. -/
theorem maiorana_mcfarland_flat_reduction
    {n d : ℕ} (hdn : d < n)
    (π : Vec n → Vec n) (hπ : Function.Bijective π) (h : Vec n → ZMod 2)
    (y₀ : Vec n) (LY : Vec d →ₗ[ZMod 2] Vec n) (hLY : Function.Injective LY)
    (a₀ : Vec n) (LX : Vec d →ₗ[ZMod 2] Vec n) (hLX : Function.Injective LX)
    (hπ_flat : ∀ y : Vec n, inAffineFlat y₀ LY y ↔ inAffineFlat a₀ LX (π y))
    (f : Vec (2 * n) → ZMod 2) (hf_bal : IsBalanced f)
    (hf_out : ∀ z : Vec (2 * n), ¬ inAffineFlat y₀ LY (vecRight z) →
      f z = maioranaMcFarland π h z)
    (Δ : ℤ) (hΔ0 : 0 ≤ Δ) (hΔlt : Δ < (2 : ℤ) ^ n)
    (hf_spec : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + Δ) :
    ∃ w : Vec (2 * d) → ℝ,
      InPolytope d ((2 : ℝ) ^ (n - d)) (Δ : ℝ) w ∧
      IsEvenInt w ∧
      ∑ z : Vec (2 * d), (((2 : ℝ) ^ (n - d)) ^ 2 - (w z) ^ 2) ≤
        ((2 : ℝ) ^ (n - d) - 1) * (Δ : ℝ) ^ 2 := by
  classical
  let e := Equiv.ofBijective π hπ
  -- Partial Walsh transform `Wg a u` on the flat `E_{n+d}`:
  let Wg : Vec n → Vec d → ℤ := fun a u =>
    ∑ x : Vec n, ∑ v : Vec d,
      sgn (f (vecJoin x (y₀ + LY v))) * sgn (dotProduct a x + dotProduct u v)
  -- Step 1: Prove `e.symm 0 ∈ W_d` (otherwise `∃ b₁, |W f (0, b₁)| = 2^{n+1} > 2^n + Δ`)!
  have h0_in : inAffineFlat y₀ LY (e.symm 0) := by
    by_contra h0_out
    -- From balance `W f 0 = 0`, deduce `Wg 0 0 = -2^n * sgn (h (e.symm 0))`:
    have hW0 := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out 0 0).2 h0_out
    have hW0' : (0 : ℤ) = (2 : ℤ) ^ n * sgn (h (e.symm 0)) + Wg 0 0 := by
      rw [vecJoin_zero_zero, hf_bal] at hW0
      simpa only [Wg, e, zero_dotProduct, add_zero, sgn_zero, one_mul, map_zero] using hW0
    have hWg0 : Wg 0 0 = -((2 : ℤ) ^ n * sgn (h (e.symm 0))) := by linarith
    -- Since `e.symm 0 ∉ y₀ + im(LY)`, `δ := e.symm 0 + y₀ ∉ im(LY)`:
    have hδ : ∀ u : Vec d, LY u ≠ e.symm 0 + y₀ := fun u hu => by
      apply h0_out
      refine ⟨u, ?_⟩
      calc e.symm 0 = y₀ + (e.symm 0 + y₀) := by rw [add_comm (e.symm 0), ← add_assoc, vec_add_self, zero_add]
        _ = y₀ + LY u := by rw [hu]
    rcases exists_ker_linAdjoint_dot_one (le_of_lt hdn) LY hLY (e.symm 0 + y₀) hδ with
      ⟨b₁, hb₁_ker, hb₁_dot⟩
    -- Evaluate `W f (vecJoin 0 b₁)`:
    have hWb1 := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out 0 b₁).2 h0_out
    rw [hb₁_ker] at hWb1
    have hflip : sgn (dotProduct b₁ (e.symm 0)) = -sgn (dotProduct b₁ y₀) := by
      have h1 : dotProduct b₁ (e.symm 0) + dotProduct b₁ y₀ = 1 := by
        rw [← dotProduct_add]; exact hb₁_dot
      rcases zmod2_cases (dotProduct b₁ (e.symm 0)) with ha | ha <;>
        rcases zmod2_cases (dotProduct b₁ y₀) with hb | hb <;>
        (rw [ha, hb] at h1 ⊢; revert h1; decide)
    have hval : W f (vecJoin 0 b₁) =
        2 * (2 : ℤ) ^ n * (sgn (h (e.symm 0)) * sgn (dotProduct b₁ (e.symm 0))) := by
      change W f (vecJoin 0 b₁) =
        (2 : ℤ) ^ n * sgn (h (e.symm 0) + dotProduct b₁ (e.symm 0)) +
          sgn (dotProduct b₁ y₀) * Wg 0 0 at hWb1
      rw [hWb1, hWg0, sgn_add, hflip]
      ring
    have habs : |W f (vecJoin 0 b₁)| = 2 * (2 : ℤ) ^ n := by
      rw [hval, abs_mul, abs_mul, abs_mul, abs_sgn, abs_sgn, mul_one, mul_one,
        abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ n)]
    have hbd := hf_spec (vecJoin 0 b₁)
    linarith
  -- Step 2: Since `0 ∈ π(W_d) = a₀ + im(LX)`, we have `π(W_d) = im(LX)` (linear `d`-subspace)!
  have h0_LX : inAffineFlat a₀ LX 0 := by
    have h1 := (hπ_flat (e.symm 0)).mp h0_in
    have hπ0 : π (e.symm 0) = 0 := e.apply_symm_apply 0
    rw [hπ0] at h1
    exact h1
  rcases h0_LX with ⟨u₀, hu₀⟩
  have ha₀ : a₀ = LX u₀ := (vec_add_eq_zero_iff a₀ (LX u₀)).mp hu₀.symm
  have hflat_iff : ∀ a : Vec n, inAffineFlat y₀ LY (e.symm a) ↔ ∃ u : Vec d, a = LX u := by
    intro a
    rw [hπ_flat (e.symm a)]
    have he : π (e.symm a) = a := e.apply_symm_apply a
    rw [he]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u₀ + u, by rw [map_add, ha₀]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨u₀ + u, ?_⟩
      rw [ha₀, map_add, ← add_assoc, vec_add_self, zero_add]
  -- Step 3: Off-image bound `|Wg a u| ≤ Δ` for all `a ∉ im(LX)` and all `u : Vec d`!
  have hoff_bd : ∀ a : Vec n, (¬ ∃ u : Vec d, a = LX u) → ∀ u : Vec d, |Wg a u| ≤ Δ := by
    intro a ha_out u
    have hy_out : ¬ inAffineFlat y₀ LY (e.symm a) := fun h1 => ha_out ((hflat_iff a).mp h1)
    rcases linAdjoint_surjective (le_of_lt hdn) LY hLY u with ⟨b₀, hb₀⟩
    have hδ : ∀ v : Vec d, LY v ≠ e.symm a + y₀ := fun v hv => by
      apply hy_out
      refine ⟨v, ?_⟩
      calc e.symm a = y₀ + (e.symm a + y₀) := by rw [add_comm (e.symm a), ← add_assoc, vec_add_self, zero_add]
        _ = y₀ + LY v := by rw [hv]
    rcases exists_ker_linAdjoint_dot_one (le_of_lt hdn) LY hLY (e.symm a + y₀) hδ with
      ⟨b₁, hb₁_ker, hb₁_dot⟩
    have hW0 := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out a b₀).2 hy_out
    have hW1 := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out a (b₀ + b₁)).2 hy_out
    rw [hb₀] at hW0
    rw [map_add, hb₀, hb₁_ker, add_zero] at hW1
    set X : ℤ := (2 : ℤ) ^ n * sgn (h (e.symm a) + dotProduct b₀ (e.symm a))
    set Y : ℤ := sgn (dotProduct b₀ y₀) * Wg a u
    have hXabs : |X| = (2 : ℤ) ^ n := by
      simp [X, abs_mul, abs_sgn, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ n)]
    have hYabs : |Y| = |Wg a u| := by simp [Y, abs_mul, abs_sgn]
    have hflip : sgn (dotProduct b₁ (e.symm a)) = -sgn (dotProduct b₁ y₀) := by
      have h1 : dotProduct b₁ (e.symm a) + dotProduct b₁ y₀ = 1 := by
        rw [← dotProduct_add]; exact hb₁_dot
      rcases zmod2_cases (dotProduct b₁ (e.symm a)) with ha | ha <;>
        rcases zmod2_cases (dotProduct b₁ y₀) with hb | hb <;>
        (rw [ha, hb] at h1 ⊢; revert h1; decide)
    have heq0 : W f (vecJoin a b₀) = X + Y := hW0
    have heq1 : W f (vecJoin a (b₀ + b₁)) = sgn (dotProduct b₁ y₀) * (Y - X) := by
      change W f (vecJoin a (b₀ + b₁)) =
        (2 : ℤ) ^ n * sgn (h (e.symm a) + dotProduct (b₀ + b₁) (e.symm a)) +
          sgn (dotProduct (b₀ + b₁) y₀) * Wg a u at hW1
      rw [hW1, add_dotProduct, add_dotProduct, ← add_assoc]
      simp only [X, Y, sgn_add, hflip]
      ring
    have hbd0 : |X + Y| ≤ (2 : ℤ) ^ n + Δ := by rw [← heq0]; exact hf_spec (vecJoin a b₀)
    have hbd1 : |Y - X| ≤ (2 : ℤ) ^ n + Δ := by
      have h1 := hf_spec (vecJoin a (b₀ + b₁))
      rw [heq1, abs_mul, abs_sgn, one_mul] at h1
      exact h1
    -- For any integers `X, Y`, `|X| + |Y| = max(|X + Y|, |Y - X|) ≤ 2^n + Δ`:
    have hXY : |X| + |Y| ≤ (2 : ℤ) ^ n + Δ := by
      rcases le_or_gt 0 X with hXp | hXn <;> rcases le_or_gt 0 Y with hYp | hYn
      · rw [abs_of_nonneg hXp, abs_of_nonneg hYp]
        have := (abs_le.mp hbd0).2; linarith
      · rw [abs_of_nonneg hXp, abs_of_neg hYn]
        have := (abs_le.mp hbd1).1; linarith
      · rw [abs_of_neg hXn, abs_of_nonneg hYp]
        have := (abs_le.mp hbd1).2; linarith
      · rw [abs_of_neg hXn, abs_of_neg hYn]
        have := (abs_le.mp hbd0).1; linarith
    linarith
  -- Step 4: On-image bound `|Wg (LX u) v| ≤ 2^n + Δ` and `Wg 0 0 = 0`!
  have hon_bd : ∀ u v : Vec d, |Wg (LX u) v| ≤ (2 : ℤ) ^ n + Δ := by
    intro u v
    rcases linAdjoint_surjective (le_of_lt hdn) LY hLY v with ⟨b, hb⟩
    have hin : inAffineFlat y₀ LY (e.symm (LX u)) := (hflat_iff (LX u)).mpr ⟨u, rfl⟩
    have hW := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out (LX u) b).1 hin
    rw [hb] at hW
    have h1 := hf_spec (vecJoin (LX u) b)
    rw [hW, abs_mul, abs_sgn, one_mul] at h1
    exact h1
  have hWg00 : Wg 0 0 = 0 := by
    have hW := (W_modified_flat_aux π hπ h y₀ LY hLY f hf_out 0 0).1 h0_in
    rw [vecJoin_zero_zero, hf_bal, zero_dotProduct, sgn_zero, one_mul, map_zero] at hW
    exact hW.symm
  -- Step 5: Define the collapsed integer vector `wZ : Vec (2*d) → ℤ` and real vector `w`!
  let wZ : Vec (2 * d) → ℤ := fun z =>
    ∑ x ∈ Finset.univ.filter (fun x : Vec n => linAdjoint LX x = vecLeft z),
      sgn (f (vecJoin x (y₀ + LY (vecRight z))))
  let w : Vec (2 * d) → ℝ := fun z => (wZ z : ℝ)
  -- (5a) Pointwise bound `|w z| ≤ 2^{n-d}` and even integrality `IsEvenInt w`:
  have hw_bd : ∀ z : Vec (2 * d), |w z| ≤ (2 : ℝ) ^ (n - d) := by
    intro z
    have hZ : |wZ z| ≤ (2 : ℤ) ^ (n - d) := by
      calc |wZ z|
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Vec n => linAdjoint LX x = vecLeft z),
              |sgn (f (vecJoin x (y₀ + LY (vecRight z))))| := Finset.abs_sum_le_sum_abs _ _
        _ = ((Finset.univ.filter (fun x : Vec n => linAdjoint LX x = vecLeft z)).card : ℤ) := by
            simp [abs_sgn]
        _ = (2 : ℤ) ^ (n - d) := by rw [card_fiber_linAdjoint (le_of_lt hdn) LX hLX (vecLeft z)]; simp
    rw [show |w z| = ((|wZ z| : ℤ) : ℝ) by simp [w]]
    exact_mod_cast hZ
  have hw_even : IsEvenInt w := by
    intro z
    set S := Finset.univ.filter (fun x : Vec n => linAdjoint LX x = vecLeft z)
    have hScard : S.card = 2 ^ (n - d) := card_fiber_linAdjoint (le_of_lt hdn) LX hLX (vecLeft z)
    have h2S : (2 : ℤ) ∣ (S.card : ℤ) := by
      rw [hScard]
      have hpos : 1 ≤ n - d := by omega
      have : (2 : ℤ) ^ (n - d) = 2 * (2 : ℤ) ^ (n - d - 1) := by
        calc (2 : ℤ) ^ (n - d) = (2 : ℤ) ^ (1 + (n - d - 1)) := by rw [Nat.add_sub_of_le hpos]
          _ = 2 * (2 : ℤ) ^ (n - d - 1) := by rw [pow_add]; ring
      exact ⟨(2 : ℤ) ^ (n - d - 1), by exact_mod_cast this⟩
    have h2wZ : (2 : ℤ) ∣ wZ z := by
      have hrew : wZ z = (S.card : ℤ) - 2 * ∑ x ∈ S, ((f (vecJoin x (y₀ + LY (vecRight z)))).val : ℤ) := by
        simp only [wZ, S]
        simp_rw [sgn_eq_one_sub_two_val]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hrew]
      exact dvd_sub h2S (dvd_mul_right 2 _)
    rcases h2wZ with ⟨k, hk⟩
    exact ⟨k, by simp [w, hk]⟩
  -- (5b) Exact Walsh identity `walsh wZ (vecJoin u v) = Wg (LX u) v`:
  have hwalsh_wZ : ∀ u v : Vec d, walsh wZ (vecJoin u v) = Wg (LX u) v := by
    intro u v
    simp only [walsh]
    rw [sum_vec2]
    have hinner : ∀ y'' : Vec d,
        (∑ x'' : Vec d, wZ (vecJoin x'' y'') * sgn (dotProduct (vecJoin u v) (vecJoin x'' y''))) =
          ∑ x : Vec n, sgn (f (vecJoin x (y₀ + LY y''))) *
            sgn (dotProduct (LX u) x + dotProduct v y'') := by
      intro y''
      simp only [wZ, vecLeft_vecJoin, vecRight_vecJoin, dotProduct_vecJoin, Finset.sum_mul]
      have hpart :
          (∑ x'' : Vec d, ∑ x ∈ Finset.univ.filter (fun x : Vec n => linAdjoint LX x = x''),
            sgn (f (vecJoin x (y₀ + LY y''))) * sgn (dotProduct u x'' + dotProduct v y'')) =
          ∑ x'' : Vec d, ∑ x ∈ Finset.univ.filter (fun x : Vec n => linAdjoint LX x = x''),
            sgn (f (vecJoin x (y₀ + LY y''))) * sgn (dotProduct (LX u) x + dotProduct v y'') := by
        refine Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun x hx => ?_
        have hfx : linAdjoint LX x = x'' := (Finset.mem_filter.mp hx).2
        rw [← hfx, dotProduct_comm_vec u (linAdjoint LX x), dotProduct_linAdjoint,
          dotProduct_comm_vec x (LX u)]
      rw [hpart]
      -- Collapse the partition `∑ x'', ∑_{L_Xᵀ x = x''}` into `∑ x : Vec n`!
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Vec n => linAdjoint LX x)
        (t := (Finset.univ : Finset (Vec d))) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
  -- (5c) Zero mean `∑ z, w z = 0` and spectrum bound `|walshR w ω| ≤ 2^d * 2^{n-d} + Δ`:
  have hw_sum0 : ∑ z : Vec (2 * d), w z = 0 := by
    have h1 : walsh wZ 0 = 0 := by
      rw [← vecJoin_zero_zero d, hwalsh_wZ, map_zero, hWg00]
    have h2 : walshR w 0 = 0 := by
      rw [show walshR w 0 = (walsh wZ 0 : ℝ) from walshR_int wZ 0, h1]; simp
    simpa [walshR_zero] using h2
  have hw_spec : ∀ ω : Vec (2 * d), ω ≠ 0 →
      |walshR w ω| ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (n - d) + (Δ : ℝ) := by
    intro ω _
    rw [show walshR w ω = (walsh wZ ω : ℝ) from walshR_int wZ ω,
      ← vecJoin_vecLeft_vecRight ω, hwalsh_wZ]
    have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ (n - d) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdn)]
    rw [hpow, ← Int.cast_abs]
    exact_mod_cast hon_bd (vecLeft ω) (vecRight ω)
  -- (5d) Parseval on `E_{n+d}`: `2^{2d} ∑ wZ^2 ≥ 2^{2(n+d)} - (2^n - 2^d) * 2^d * Δ^2`!
  have hparseval_Wg :
      (∑ a : Vec n, ∑ v : Vec d, (Wg a v) ^ 2) = (2 : ℤ) ^ (2 * n + 2 * d) := by
    -- Direct 2-variable Parseval via orthogonality:
    have hsq : ∀ a : Vec n, ∀ v : Vec d,
        (Wg a v) ^ 2 =
          ∑ x₁ : Vec n, ∑ v₁ : Vec d, ∑ x₂ : Vec n, ∑ v₂ : Vec d,
            (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
              sgn (dotProduct a (x₁ + x₂)) * sgn (dotProduct v (v₁ + v₂)) := by
      intro a v
      simp only [Wg, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun v₁ _ =>
        Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      rw [dotProduct_add, dotProduct_add, sgn_add, sgn_add, sgn_add, sgn_add]
      ring
    simp_rw [hsq]
    -- Move `∑ a, ∑ v` inside the four spatial sums!
    calc (∑ a : Vec n, ∑ v : Vec d, ∑ x₁ : Vec n, ∑ v₁ : Vec d, ∑ x₂ : Vec n, ∑ v₂ : Vec d,
            (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
              sgn (dotProduct a (x₁ + x₂)) * sgn (dotProduct v (v₁ + v₂)))
        = ∑ x₁ : Vec n, ∑ v₁ : Vec d, ∑ x₂ : Vec n, ∑ v₂ : Vec d,
            (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
              (∑ a : Vec n, sgn (dotProduct a (x₁ + x₂))) *
              (∑ v : Vec d, sgn (dotProduct v (v₁ + v₂))) := by
          -- Swap `a` and `v` past `x₁, v₁, x₂, v₂` cleanly:
          have swap_v : ∀ a : Vec n,
              (∑ v : Vec d, ∑ x₁ : Vec n, ∑ v₁ : Vec d, ∑ x₂ : Vec n, ∑ v₂ : Vec d,
                (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
                  sgn (dotProduct a (x₁ + x₂)) * sgn (dotProduct v (v₁ + v₂))) =
              ∑ x₁ : Vec n, ∑ v₁ : Vec d, ∑ x₂ : Vec n, ∑ v₂ : Vec d,
                (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
                  sgn (dotProduct a (x₁ + x₂)) * (∑ v : Vec d, sgn (dotProduct v (v₁ + v₂))) := by
            intro a
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ => ?_
            rw [← Finset.mul_sum]
          simp_rw [swap_v]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v₂ _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ x₁ : Vec n, ∑ v₁ : Vec d, (2 : ℤ) ^ n * (2 : ℤ) ^ d := by
          simp_rw [sum_sgn_dotProduct, vec_add_eq_zero_iff]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
          have hx : ∀ x₂ : Vec n,
              (∑ v₂ : Vec d,
                (sgn (f (vecJoin x₁ (y₀ + LY v₁))) * sgn (f (vecJoin x₂ (y₀ + LY v₂)))) *
                  (if x₁ = x₂ then (2 : ℤ) ^ n else 0) * (if v₁ = v₂ then (2 : ℤ) ^ d else 0)) =
              if x₁ = x₂ then (2 : ℤ) ^ n * (2 : ℤ) ^ d else 0 := by
            intro x₂
            by_cases hxeq : x₁ = x₂
            · subst hxeq
              simp only [↓reduceIte, mul_ite, mul_zero]
              rw [Finset.sum_ite_eq]
              simp [sgn_mul_self]
            · simp [hxeq]
          simp_rw [hx]
          rw [Finset.sum_ite_eq]
          simp
      _ = (2 : ℤ) ^ (2 * n + 2 * d) := by
          simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; omega
  -- Split `∑ a, ∑ v, (Wg a v)^2` into `a ∈ im(LX)` and `a ∉ im(LX)`:
  have him_sum :
      (∑ a ∈ Finset.univ.filter (fun a : Vec n => ∃ u : Vec d, a = LX u),
        ∑ v : Vec d, (Wg a v) ^ 2) =
      (2 : ℤ) ^ (2 * d) * ∑ z : Vec (2 * d), (wZ z) ^ 2 := by
    have hbij :
        (∑ a ∈ Finset.univ.filter (fun a : Vec n => ∃ u : Vec d, a = LX u),
          ∑ v : Vec d, (Wg a v) ^ 2) =
        ∑ u : Vec d, ∑ v : Vec d, (Wg (LX u) v) ^ 2 := by
      symm
      refine Finset.sum_bij (fun u _ => LX u) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
      · intro u₁ _ u₂ _ h; exact hLX h
      · intro a ha; rcases (Finset.mem_filter.mp ha).2 with ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ u, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    simp_rw [← hwalsh_wZ]
    rw [← sum_vec2 (fun ω => (walsh wZ ω) ^ 2), parseval]
  have hoff_card :
      (Finset.univ.filter (fun a : Vec n => ¬ ∃ u : Vec d, a = LX u)).card = 2 ^ n - 2 ^ d := by
    have him_card : (Finset.univ.filter (fun a : Vec n => ∃ u : Vec d, a = LX u)).card = 2 ^ d := by
      have h1 : Finset.univ.filter (fun a : Vec n => ∃ u : Vec d, a = LX u) =
          Finset.univ.image LX := by
        ext a; simp [eq_comm]
      rw [h1, Finset.card_image_of_injective _ hLX, Finset.card_univ, card_vec]
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec n))
      (fun a : Vec n => ∃ u : Vec d, a = LX u) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, card_vec] at htot
    omega
  have hoff_sum :
      (∑ a ∈ Finset.univ.filter (fun a : Vec n => ¬ ∃ u : Vec d, a = LX u),
        ∑ v : Vec d, (Wg a v) ^ 2) ≤
      ((2 : ℤ) ^ n - (2 : ℤ) ^ d) * (2 : ℤ) ^ d * Δ ^ 2 := by
    calc (∑ a ∈ Finset.univ.filter (fun a : Vec n => ¬ ∃ u : Vec d, a = LX u),
            ∑ v : Vec d, (Wg a v) ^ 2)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Vec n => ¬ ∃ u : Vec d, a = LX u),
            ∑ _v : Vec d, Δ ^ 2 := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun v _ => ?_
          have h1 := hoff_bd a (Finset.mem_filter.mp ha).2 v
          have hsq : |Wg a v| ^ 2 ≤ Δ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (Wg a v)]) h1
          simpa [sq_abs] using hsq
      _ = ((Finset.univ.filter (fun a : Vec n => ¬ ∃ u : Vec d, a = LX u)).card : ℤ) *
            ((2 : ℤ) ^ d * Δ ^ 2) := by
          simp [Finset.sum_const]
      _ = ((2 : ℤ) ^ n - (2 : ℤ) ^ d) * (2 : ℤ) ^ d * Δ ^ 2 := by
          rw [hoff_card, Nat.cast_sub (Nat.pow_le_pow_right (by decide) (le_of_lt hdn))]
          push_cast; ring
  have hsplit_parseval :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec n))
      (fun a : Vec n => ∃ u : Vec d, a = LX u) (fun a => ∑ v : Vec d, (Wg a v) ^ 2)
  rw [hparseval_Wg, him_sum] at hsplit_parseval
  have hdefZ :
      (2 : ℤ) ^ (2 * d) * ∑ z : Vec (2 * d), (((2 : ℤ) ^ (n - d)) ^ 2 - (wZ z) ^ 2) ≤
        (2 : ℤ) ^ (2 * d) * (((2 : ℤ) ^ (n - d) - 1) * Δ ^ 2) := by
    have hconst :
        (2 : ℤ) ^ (2 * d) * ∑ _z : Vec (2 * d), ((2 : ℤ) ^ (n - d)) ^ 2 = (2 : ℤ) ^ (2 * n + 2 * d) := by
      simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; omega
    have hrhs_eq :
        ((2 : ℤ) ^ n - (2 : ℤ) ^ d) * (2 : ℤ) ^ d * Δ ^ 2 =
          (2 : ℤ) ^ (2 * d) * (((2 : ℤ) ^ (n - d) - 1) * Δ ^ 2) := by
      have hpow : (2 : ℤ) ^ n = (2 : ℤ) ^ d * (2 : ℤ) ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdn)]
      have h2d : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by rw [← pow_add, two_mul]
      rw [hpow, h2d]; ring
    rw [Finset.sum_sub_distrib, mul_sub, hconst]
    linarith
  have hpos2d : (0 : ℤ) < (2 : ℤ) ^ (2 * d) := by positivity
  have hdefZ' :
      ∑ z : Vec (2 * d), (((2 : ℤ) ^ (n - d)) ^ 2 - (wZ z) ^ 2) ≤
        ((2 : ℤ) ^ (n - d) - 1) * Δ ^ 2 := by
    nlinarith
  refine ⟨w, ⟨hw_bd, hw_sum0, hw_spec⟩, hw_even, ?_⟩
  have hcast :
      (∑ z : Vec (2 * d), (((2 : ℝ) ^ (n - d)) ^ 2 - (w z) ^ 2)) =
        ((∑ z : Vec (2 * d), (((2 : ℤ) ^ (n - d)) ^ 2 - (wZ z) ^ 2) : ℤ) : ℝ) := by
    simp [w]
  rw [hcast]
  exact_mod_cast hdefZ'

/-! ### Converting Walsh Peaks to Explicit Affine Hamming Distance -/

/-- A Walsh peak `|W f ω| ≥ 2^n + 12` produces an explicit affine function `ω · z + c` at
    Hamming distance `≤ 2^{2n - 1} - 2^{n - 1} - 6`. -/
lemma walsh_lb_implies_affine_distH {n : ℕ} (hn : 1 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (ω : Vec (2 * n)) (hW : (2 : ℤ) ^ n + 12 ≤ |W f ω|) :
    ∃ c : ZMod 2, distH f (fun z => dotProduct ω z + c) ≤ 2 ^ (2 * n - 1) - 2 ^ (n - 1) - 6 := by
  have h2n : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    calc 2 ^ (2 * n) = 2 ^ (1 + (2 * n - 1)) := by congr 1; omega
      _ = 2 * 2 ^ (2 * n - 1) := by rw [pow_add]; ring
  have hn1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ (1 + (n - 1)) := by congr 1; omega
      _ = 2 * 2 ^ (n - 1) := by rw [pow_add]; ring
  rcases le_or_gt 0 (W f ω) with hpos | hneg
  · refine ⟨0, ?_⟩
    have hEq := sum_sgn_mul_sgn_eq_distH f (fun z => dotProduct ω z + 0)
    have hW_eq : W f ω = ∑ z : Vec (2 * n), sgn (f z) * sgn (dotProduct ω z + 0) := by
      simp [W, walsh]
    rw [← hW_eq] at hEq
    rw [abs_of_nonneg hpos] at hW
    have h2dist : 2 * (distH f (fun z => dotProduct ω z + 0) : ℤ) ≤
        (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 12 := by linarith
    have hnat : 2 * distH f (fun z => dotProduct ω z + 0) + 2 ^ n + 12 ≤ 2 ^ (2 * n) := by
      zify; linarith
    omega
  · refine ⟨1, ?_⟩
    have hEq := sum_sgn_mul_sgn_eq_distH f (fun z => dotProduct ω z + 1)
    have hW_eq : -W f ω = ∑ z : Vec (2 * n), sgn (f z) * sgn (dotProduct ω z + 1) := by
      simp only [W, walsh, sgn_add, sgn_one]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [← hW_eq] at hEq
    rw [abs_of_neg hneg] at hW
    have h2dist : 2 * (distH f (fun z => dotProduct ω z + 1) : ℤ) ≤
        (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 12 := by linarith
    have hnat : 2 * distH f (fun z => dotProduct ω z + 1) + 2 ^ n + 12 ≤ 2 ^ (2 * n) := by
      zify; linarith
    omega

end E2nMinus3
