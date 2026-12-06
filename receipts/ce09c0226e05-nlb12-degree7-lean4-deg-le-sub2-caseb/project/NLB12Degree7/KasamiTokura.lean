import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.AxDivisibility
import NLB12Unrestricted.PoissonRM
import NLB12Unrestricted.Mod32Shifted

/-!
# Minimum-Weight Affine Flat Characterization, Kasami–Tokura Weight Gap, and Shifted-Spectrum Induction

This module gives completely elementary, self-contained proofs (zero external coding-theory
machinery) of:
1. **`wt_min_is_flat_of_even_on_flats`**: For every `1 ≤ d ≤ m` and `h : Vec m → ZMod 2` with
   `EvenOnFlats d h` and `wt h = 2^(m - d + 1)`, `supp(h)` is an `(m - d + 1)`-dimensional
   affine flat (`IsAffineFlat (m - d + 1) h`).
2. **`wt_gap_of_even_on_flats` (Kasami–Tokura Second-Weight Gap)**: For every `1 ≤ d ≤ m` and
   nonzero `h : Vec m → ZMod 2` with `EvenOnFlats d h`,
   `wt h = 2^(m - d + 1) ∨ 3 * 2^(m - d) ≤ wt h`.
3. **`ternary_deficit_gap`**: For every `n ≥ 2` and every ternary `u : Vec (2*n - 1) → {-1, 0, +1}`
   with `walsh u 0 = 0` and `∀ a, |walsh u a| ≤ 2^(n - 1)`, the deficit `k = 2^(2n-2) - |supp(u)|`
   satisfies EITHER `k = 2^(n - 1)` (with `2^(n-1) ∣ walsh u` everywhere AND the zero set is an
   `n`-dimensional linear subspace) OR `3 * 2^(n - 2) ≤ k` (closing `33 ≤ k ≤ 47` at `2n = 12`).
4. **`shifted_two_pow_and_zero_flat`**: Universal `2^j`-divisibility induction (`j = 5 .. n`)
   and `Z1 ∈ {∅, 5-flat}` classification on `{Q_B = 1}` whenever shifted slack `S < 48 * 2^(2n)`.
-/

open Finset BigOperators
open E9Elimination NLB12Unrestricted

namespace NLB12Degree7

/-! ### Part 1: Affine Flats and Pairwise Intersection Cardinality Dichotomy -/

/-- `h : Vec m → ZMod 2` is the indicator of a `k`-dimensional affine flat in `𝔽₂ᵐ`. -/
def IsAffineFlat {m : ℕ} (k : ℕ) (h : Vec m → ZMod 2) : Prop :=
  ∃ (a₀ : Vec m) (V : Submodule (ZMod 2) (Vec m)),
    Module.finrank (ZMod 2) V = k ∧ ∀ x : Vec m, h x = 1 ↔ x + a₀ ∈ V

/-- Helper: cardinality of a finite-dimensional `ZMod 2`-submodule is `2 ^ finrank`. -/
lemma card_submodule_zmod2 {m : ℕ} (V : Submodule (ZMod 2) (Vec m)) [DecidablePred (· ∈ V)] :
    (Finset.univ.filter (fun x : Vec m => x ∈ V)).card = 2 ^ Module.finrank (ZMod 2) V := by
  have h1 : (Finset.univ.filter (fun x : Vec m => x ∈ V)).card = Fintype.card V :=
    (Fintype.card_subtype (fun x : Vec m => x ∈ V)).symm
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- Any `k`-dimensional affine flat has Hamming weight `2 ^ k`. -/
lemma wt_of_isAffineFlat {m k : ℕ} {h : Vec m → ZMod 2} (hf : IsAffineFlat k h) :
    wt h = 2 ^ k := by
  classical
  rcases hf with ⟨a₀, V, hdim, hiff⟩
  have hbij : (Finset.univ.filter (fun x : Vec m => h x = 1)).card =
      (Finset.univ.filter (fun y : Vec m => y ∈ V)).card := by
    refine Finset.card_bij (fun x _ => x + a₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hiff x).mp hx
    · intro x₁ _ x₂ _ heq
      calc x₁ = (x₁ + a₀) + a₀ := by rw [add_assoc, vec_add_self, add_zero]
        _ = (x₂ + a₀) + a₀ := by rw [heq]
        _ = x₂ := by rw [add_assoc, vec_add_self, add_zero]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + a₀, ?_, by rw [add_assoc, vec_add_self, add_zero]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hiff (y + a₀)).mpr (by rw [add_assoc, vec_add_self, add_zero]; exact hy)
  change (Finset.univ.filter (fun x : Vec m => h x = 1)).card = 2 ^ k
  rw [hbij, card_submodule_zmod2 V, hdim]

/-- **Affine-Flat Intersection Dichotomy**:
    The intersection of a `k`-flat `h₁` with any `k'`-flat `h₂` has cardinality `I`
    satisfying EITHER `I = 2^k` OR `2 * I ≤ 2^k`. -/
lemma affineFlat_inter_dichotomy {m k k' : ℕ} {h₁ h₂ : Vec m → ZMod 2}
    (hf₁ : IsAffineFlat k h₁) (hf₂ : IsAffineFlat k' h₂) :
    let I := (Finset.univ.filter (fun x : Vec m => h₁ x = 1 ∧ h₂ x = 1)).card
    I = 2 ^ k ∨ 2 * I ≤ 2 ^ k := by
  classical
  intro I
  by_cases hI0 : I = 0
  · right; rw [hI0, mul_zero]; exact Nat.zero_le _
  · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hI0) with ⟨p, hp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hf₁ with ⟨a₁, V₁, hdim₁, hiff₁⟩
    rcases hf₂ with ⟨a₂, V₂, _, hiff₂⟩
    have hp₁ : p + a₁ ∈ V₁ := (hiff₁ p).mp hp.1
    have hp₂ : p + a₂ ∈ V₂ := (hiff₂ p).mp hp.2
    -- Recenter both flats at `p`: `hᵢ x = 1 ↔ x + p ∈ Vᵢ`!
    have hre₁ : ∀ x : Vec m, h₁ x = 1 ↔ x + p ∈ V₁ := by
      intro x
      rw [hiff₁ x]
      have hdecomp : x + a₁ = (x + p) + (p + a₁) := by
        calc x + a₁ = x + (p + p) + a₁ := by rw [vec_add_self, add_zero]
          _ = (x + p) + (p + a₁) := by abel
      rw [hdecomp]
      exact ⟨fun h => by
        have hsub := V₁.add_mem h hp₁
        have : (x + p) + (p + a₁) + (p + a₁) = x + p := by
          rw [add_assoc, vec_add_self, add_zero]
        rwa [this] at hsub,
        fun h => V₁.add_mem h hp₁⟩
    have hre₂ : ∀ x : Vec m, h₂ x = 1 ↔ x + p ∈ V₂ := by
      intro x
      rw [hiff₂ x]
      have hdecomp : x + a₂ = (x + p) + (p + a₂) := by
        calc x + a₂ = x + (p + p) + a₂ := by rw [vec_add_self, add_zero]
          _ = (x + p) + (p + a₂) := by abel
      rw [hdecomp]
      exact ⟨fun h => by
        have hsub := V₂.add_mem h hp₂
        have : (x + p) + (p + a₂) + (p + a₂) = x + p := by
          rw [add_assoc, vec_add_self, add_zero]
        rwa [this] at hsub,
        fun h => V₂.add_mem h hp₂⟩
    -- Bijection between `inter` and `V₁ ⊓ V₂`:
    let W : Submodule (ZMod 2) (Vec m) := V₁ ⊓ V₂
    have hI_eq : I = 2 ^ Module.finrank (ZMod 2) W := by
      have hbij : I = (Finset.univ.filter (fun y : Vec m => y ∈ W)).card := by
        refine Finset.card_bij (fun x _ => x + p) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨(hre₁ x).mp hx.1, (hre₂ x).mp hx.2⟩
        · intro x₁ _ x₂ _ heq
          calc x₁ = (x₁ + p) + p := by rw [add_assoc, vec_add_self, add_zero]
            _ = (x₂ + p) + p := by rw [heq]
            _ = x₂ := by rw [add_assoc, vec_add_self, add_zero]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y + p, ?_, by rw [add_assoc, vec_add_self, add_zero]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcancel : y + p + p = y := by rw [add_assoc, vec_add_self, add_zero]
          exact ⟨(hre₁ (y + p)).mpr (by rw [hcancel]; exact hy.1),
                 (hre₂ (y + p)).mpr (by rw [hcancel]; exact hy.2)⟩
      rw [hbij, card_submodule_zmod2]
    have hle : Module.finrank (ZMod 2) W ≤ k := by
      rw [← hdim₁]
      exact Submodule.finrank_mono inf_le_left
    by_cases heq : Module.finrank (ZMod 2) W = k
    · left; rw [hI_eq, heq]
    · right
      have hlt : Module.finrank (ZMod 2) W + 1 ≤ k := by omega
      rw [hI_eq, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hlt

/-! ### Part 2: Coordinate-Splitting Helpers for `EvenOnFlats` -/

private lemma wt_snoc {m : ℕ} (h : Vec (m + 1) → ZMod 2) :
    wt h = wt (fun y => h (snocEquiv m (y, 0))) + wt (fun y => h (snocEquiv m (y, 1))) := by
  have hcast : (wt h : ℤ) =
      (wt (fun y => h (snocEquiv m (y, 0))) : ℤ) +
      (wt (fun y => h (snocEquiv m (y, 1))) : ℤ) := by
    have hsum : ∀ {k : ℕ} (g : Vec k → ZMod 2),
        (wt g : ℤ) = ∑ x : Vec k, if g x = 1 then (1 : ℤ) else 0 := fun g => by
      simp [wt, Finset.sum_boole]
    rw [hsum, hsum, hsum]
    rw [← Equiv.sum_comp (snocEquiv m).toEquiv, Fintype.sum_prod_type]
    simp_rw [sum_zmod2, Finset.sum_add_distrib]
    rfl
  omega

private lemma evenOnFlats_snoc_slice {m d : ℕ} {h : Vec (m + 1) → ZMod 2}
    (heven : EvenOnFlats d h) (b : ZMod 2) :
    EvenOnFlats d (fun y => h (snocEquiv m (y, b))) := by
  intro a₀ L hL
  let L' : Vec d →ₗ[ZMod 2] Vec (m + 1) :=
    (snocEquiv m).toLinearMap.comp ((LinearMap.inl (ZMod 2) (Vec m) (ZMod 2)).comp L)
  have hL' : Function.Injective L' :=
    (snocEquiv m).injective.comp (LinearMap.inl_injective.comp hL)
  have h1 := heven (snocEquiv m (a₀, b)) L' hL'
  convert h1 using 2 with u
  simp only [L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
    ← map_add, Prod.mk_add_mk, add_zero]

private lemma evenOnFlats_snoc_xor {m d : ℕ} (hd : 2 ≤ d) {h : Vec (m + 1) → ZMod 2}
    (heven : EvenOnFlats d h) :
    EvenOnFlats (d - 1) (fun y => h (snocEquiv m (y, 0)) + h (snocEquiv m (y, 1))) := by
  intro a₀ L hL
  have hcast : (d - 1) + 1 = d := by omega
  let eD : Vec d ≃ₗ[ZMod 2] (Vec (d - 1) × ZMod 2) :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast)).trans (snocEquiv (d - 1)).symm
  let L' : Vec d →ₗ[ZMod 2] Vec (m + 1) :=
    { toFun := fun w => snocEquiv m (L (eD w).1, (eD w).2)
      map_add' := fun w₁ w₂ => by rw [map_add, ← map_add (snocEquiv m)]; simp [map_add]
      map_smul' := fun c w => by rw [map_smul, ← map_smul (snocEquiv m)]; simp [map_smul] }
  have hL' : Function.Injective L' := by
    intro w₁ w₂ hw
    have h1 := (snocEquiv m).injective hw
    have hf : (eD w₁).1 = (eD w₂).1 := hL (Prod.mk.inj h1).1
    have hs : (eD w₁).2 = (eD w₂).2 := (Prod.mk.inj h1).2
    exact eD.injective (Prod.ext hf hs)
  have htot := heven (snocEquiv m (a₀, 0)) L' hL'
  rw [← Equiv.sum_comp eD.symm.toEquiv, Fintype.sum_prod_type] at htot
  simp_rw [sum_zmod2] at htot
  convert htot using 2 with u
  simp only [L', LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toEquiv,
    LinearEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk, zero_add]

/-- Exact XOR Hamming weight formula:
    `wt (a + b) + 2 * #{x : a x = 1 ∧ b x = 1} = wt a + wt b`. -/
lemma wt_xor_add_two_inter {m : ℕ} (a b : Vec m → ZMod 2) :
    wt (fun x => a x + b x) +
      2 * (Finset.univ.filter (fun x : Vec m => a x = 1 ∧ b x = 1)).card =
    wt a + wt b := by
  have hcast :
      ((wt (fun x => a x + b x) : ℕ) : ℤ) +
        2 * ((Finset.univ.filter (fun x : Vec m => a x = 1 ∧ b x = 1)).card : ℤ) =
      (wt a : ℤ) + (wt b : ℤ) := by
    have hcard : ∀ (p : Vec m → Prop) [DecidablePred p],
        ((Finset.univ.filter p).card : ℤ) = ∑ x : Vec m, if p x then (1 : ℤ) else 0 :=
      fun p _ => by simp [Finset.sum_boole]
    simp only [wt]
    rw [hcard, hcard, hcard, hcard, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases zmod2_cases (a x) with ha | ha <;> rcases zmod2_cases (b x) with hb | hb <;>
      rw [ha, hb] <;> decide
  omega

/-- Embedding a `k`-flat in `Vec m` into `Vec (m + 1)` at fixed last coordinate `b` gives a `k`-flat. -/
private lemma isAffineFlat_lift_const {m k : ℕ} {h : Vec (m + 1) → ZMod 2} {b : ZMod 2}
    (hother : ∀ y : Vec m, h (snocEquiv m (y, b + 1)) = 0)
    (hflat : IsAffineFlat k (fun y => h (snocEquiv m (y, b)))) :
    IsAffineFlat k h := by
  rcases hflat with ⟨a₀, V, hdim, hiff⟩
  let fInl : Vec m →ₗ[ZMod 2] Vec (m + 1) :=
    (snocEquiv m).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m) (ZMod 2))
  have hfInl_inj : Function.Injective fInl :=
    (snocEquiv m).injective.comp LinearMap.inl_injective
  let V' : Submodule (ZMod 2) (Vec (m + 1)) := V.map fInl
  refine ⟨snocEquiv m (a₀, b), V', ?_, ?_⟩
  · rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective fInl hfInl_inj V), hdim]
  · intro x
    rcases (snocEquiv m).surjective x with ⟨⟨y, c⟩, rfl⟩
    rw [← map_add, Prod.mk_add_mk]
    constructor
    · intro hx
      have hcb : c = b := by
        rcases zmod2_cases (c + b) with h0 | h1
        · calc c = (c + b) + b := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = b := by rw [h0, zero_add]
        · exfalso
          have hc : c = b + 1 := by
            calc c = (c + b) + b := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = 1 + b := by rw [h1]
              _ = b + 1 := by ring
          rw [hc, hother y] at hx
          exact absurd hx (by decide)
      subst hcb
      rw [zmod2_add_self]
      exact ⟨y + a₀, (hiff y).mp hx, rfl⟩
    · rintro ⟨v, hv, heq⟩
      have hpair := (snocEquiv m).injective heq
      have h1 : v = y + a₀ := congrArg Prod.fst hpair
      have h2 : (0 : ZMod 2) = c + b := congrArg Prod.snd hpair
      have hcb : c = b := by
        calc c = (c + b) + b := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = 0 + b := by rw [← h2]
          _ = b := zero_add b
      subst hcb
      exact (hiff y).mpr (h1 ▸ hv)

/-- Lifting an identical `k`-flat on both slices `b = 0` and `b = 1` gives a `(k + 1)`-flat. -/
private lemma isAffineFlat_lift_double {m k : ℕ} {h : Vec (m + 1) → ZMod 2}
    (heq : ∀ y : Vec m, h (snocEquiv m (y, 0)) = h (snocEquiv m (y, 1)))
    (hflat : IsAffineFlat k (fun y => h (snocEquiv m (y, 0)))) :
    IsAffineFlat (k + 1) h := by
  classical
  rcases hflat with ⟨a₀, V, hdim, hiff⟩
  let fInl : Vec m →ₗ[ZMod 2] Vec (m + 1) :=
    (snocEquiv m).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m) (ZMod 2))
  let eLast : Vec (m + 1) := snocEquiv m (0, 1)
  let V' : Submodule (ZMod 2) (Vec (m + 1)) :=
    V.map fInl ⊔ Submodule.span (ZMod 2) {eLast}
  have hiff' : ∀ x : Vec (m + 1), h x = 1 ↔ x + snocEquiv m (a₀, 0) ∈ V' := by
    intro x
    rcases (snocEquiv m).surjective x with ⟨⟨y, c⟩, rfl⟩
    rw [← map_add, Prod.mk_add_mk, add_zero]
    have hval : h (snocEquiv m (y, c)) = h (snocEquiv m (y, 0)) := by
      rcases zmod2_cases c with rfl | rfl
      · rfl
      · exact (heq y).symm
    rw [hval, hiff y]
    constructor
    · intro hy
      have hdecomp : snocEquiv m (y + a₀, c) = fInl (y + a₀) + c • eLast := by
        simp only [fInl, eLast, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.inl_apply, ← map_smul, ← map_add, Prod.smul_mk, smul_zero, smul_eq_mul,
          mul_one, Prod.mk_add_mk, add_zero, zero_add]
      rw [hdecomp]
      exact Submodule.add_mem V'
        (Submodule.mem_sup_left ⟨y + a₀, hy, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))))
    · intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, hsum⟩
      rcases hu with ⟨v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
      have hpair : snocEquiv m (v, t) = snocEquiv m (y + a₀, c) := by
        simpa [fInl, eLast, ← map_smul, ← map_add, Prod.smul_mk, smul_zero, smul_eq_mul,
          mul_one, Prod.mk_add_mk, add_zero, zero_add] using hsum
      have hv_eq : v = y + a₀ := congrArg Prod.fst ((snocEquiv m).injective hpair)
      rwa [← hv_eq]
  -- Compute `finrank V' = k + 1` via cardinality (`wt h = 2 * wt h0 = 2^(k + 1)`)!
  have hwt_eq : wt h = 2 ^ (k + 1) := by
    rw [wt_snoc]
    have hwt0 : wt (fun y => h (snocEquiv m (y, 0))) = 2 ^ k := wt_of_isAffineFlat ⟨a₀, V, hdim, hiff⟩
    have hwt1 : wt (fun y => h (snocEquiv m (y, 1))) = 2 ^ k := by
      have : (fun y => h (snocEquiv m (y, 1))) = (fun y => h (snocEquiv m (y, 0))) :=
        funext fun y => (heq y).symm
      rw [this, hwt0]
    rw [hwt0, hwt1, pow_succ']; ring
  have hdim' : Module.finrank (ZMod 2) V' = k + 1 := by
    have hcard : wt h = 2 ^ Module.finrank (ZMod 2) V' := by
      have := wt_of_isAffineFlat (k := Module.finrank (ZMod 2) V')
        (h := h) ⟨snocEquiv m (a₀, 0), V', rfl, hiff'⟩
      exact this
    rw [hwt_eq] at hcard
    exact (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm
  exact ⟨snocEquiv m (a₀, 0), V', hdim', hiff'⟩

/-- Lifting two complementary `k`-flats (`supp(h0) ⊔ supp(h1) = (k+1)-flat`) into `Vec (m + 1)`. -/
private lemma isAffineFlat_lift_coset {m k : ℕ} {h : Vec (m + 1) → ZMod 2}
    (hdisj : ∀ y : Vec m, ¬ (h (snocEquiv m (y, 0)) = 1 ∧ h (snocEquiv m (y, 1)) = 1))
    (hflat0 : IsAffineFlat k (fun y => h (snocEquiv m (y, 0))))
    (hflatW : IsAffineFlat (k + 1) (fun y => h (snocEquiv m (y, 0)) + h (snocEquiv m (y, 1)))) :
    IsAffineFlat (k + 1) h := by
  classical
  -- Pick `a₀` in `supp(h0)` and `b₀` in `supp(h1)`!
  have hwt0 : wt (fun y => h (snocEquiv m (y, 0))) = 2 ^ k := wt_of_isAffineFlat hflat0
  have hwtW : wt (fun y => h (snocEquiv m (y, 0)) + h (snocEquiv m (y, 1))) = 2 ^ (k + 1) :=
    wt_of_isAffineFlat hflatW
  have hpos0 : 0 < wt (fun y => h (snocEquiv m (y, 0))) := by rw [hwt0]; positivity
  rcases Finset.card_pos.mp hpos0 with ⟨a₀, ha₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
  have hwt1 : wt (fun y => h (snocEquiv m (y, 1))) = 2 ^ k := by
    have hxor := wt_xor_add_two_inter (fun y => h (snocEquiv m (y, 0))) (fun y => h (snocEquiv m (y, 1)))
    have hinter0 : (Finset.univ.filter (fun y : Vec m =>
        h (snocEquiv m (y, 0)) = 1 ∧ h (snocEquiv m (y, 1)) = 1)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => hdisj y)
    rw [hinter0, hwtW, hwt0, pow_succ'] at hxor
    omega
  have hpos1 : 0 < wt (fun y => h (snocEquiv m (y, 1))) := by rw [hwt1]; positivity
  rcases Finset.card_pos.mp hpos1 with ⟨b₀, hb₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₀
  -- Recenter `hflat0` and `hflatW` at `a₀`!
  rcases hflat0 with ⟨c₀, V₀, hdim0, hiff0⟩
  rcases hflatW with ⟨cW, W, hdimW, hiffW⟩
  have ha₀_V : a₀ + c₀ ∈ V₀ := (hiff0 a₀).mp ha₀
  have ha₀_W : a₀ + cW ∈ W := (hiffW a₀).mp (by
    have h1 : h (snocEquiv m (a₀, 1)) = 0 := by
      rcases zmod2_cases (h (snocEquiv m (a₀, 1))) with h0 | h1
      · exact h0
      · exact absurd ⟨ha₀, h1⟩ (hdisj a₀)
    simp [ha₀, h1])
  have hre0 : ∀ y : Vec m, h (snocEquiv m (y, 0)) = 1 ↔ y + a₀ ∈ V₀ := by
    intro y; rw [hiff0 y]
    have hd : y + c₀ = (y + a₀) + (a₀ + c₀) := by
      calc y + c₀ = y + (a₀ + a₀) + c₀ := by rw [vec_add_self, add_zero]
        _ = (y + a₀) + (a₀ + c₀) := by abel
    rw [hd]
    exact ⟨fun hm => by
      have hs := V₀.add_mem hm ha₀_V
      rwa [add_assoc, vec_add_self, add_zero] at hs, fun hm => V₀.add_mem hm ha₀_V⟩
  have hreW : ∀ y : Vec m,
      h (snocEquiv m (y, 0)) + h (snocEquiv m (y, 1)) = 1 ↔ y + a₀ ∈ W := by
    intro y; rw [hiffW y]
    have hd : y + cW = (y + a₀) + (a₀ + cW) := by
      calc y + cW = y + (a₀ + a₀) + cW := by rw [vec_add_self, add_zero]
        _ = (y + a₀) + (a₀ + cW) := by abel
    rw [hd]
    exact ⟨fun hm => by
      have hs := W.add_mem hm ha₀_W
      rwa [add_assoc, vec_add_self, add_zero] at hs, fun hm => W.add_mem hm ha₀_W⟩
  -- `V₀ ≤ W` and `w₀ := b₀ + a₀ ∈ W \ V₀`, so `W = V₀ ⊔ span {w₀}`!
  have hV_le_W : V₀ ≤ W := by
    intro v hv
    have hy0 : h (snocEquiv m (v + a₀, 0)) = 1 :=
      (hre0 (v + a₀)).mpr (by rwa [add_assoc, vec_add_self, add_zero])
    have hy1 : h (snocEquiv m (v + a₀, 1)) = 0 := by
      rcases zmod2_cases (h (snocEquiv m (v + a₀, 1))) with h0 | h1
      · exact h0
      · exact absurd ⟨hy0, h1⟩ (hdisj (v + a₀))
    have hmemW := (hreW (v + a₀)).mp (by simp [hy0, hy1])
    rwa [add_assoc, vec_add_self, add_zero] at hmemW
  let w₀ : Vec m := b₀ + a₀
  have hw₀_W : w₀ ∈ W := (hreW b₀).mp (by
    have h0 : h (snocEquiv m (b₀, 0)) = 0 := by
      rcases zmod2_cases (h (snocEquiv m (b₀, 0))) with h0 | h1
      · exact h0
      · exact absurd ⟨h1, hb₀⟩ (hdisj b₀)
    simp [h0, hb₀])
  have hw₀_notV : w₀ ∉ V₀ := by
    intro hmem
    have h0 := (hre0 b₀).mpr hmem
    exact hdisj b₀ ⟨h0, hb₀⟩
  -- Every `w ∈ W` lies in `V₀` or `w₀ + V₀` (because `V₀ ⊔ span {w₀} = W` by finrank)!
  let Wsub : Submodule (ZMod 2) (Vec m) := V₀ ⊔ Submodule.span (ZMod 2) {w₀}
  have hW_eq : Wsub = W := by
    have hle : Wsub ≤ W :=
      sup_le hV_le_W (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_W))
    have hlt : Module.finrank (ZMod 2) V₀ < Module.finrank (ZMod 2) Wsub := by
      refine Submodule.finrank_lt_finrank_of_lt ?_
      rw [lt_iff_le_and_ne]
      refine ⟨le_sup_left, fun heq => hw₀_notV ?_⟩
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hfin_le : Module.finrank (ZMod 2) Wsub ≤ Module.finrank (ZMod 2) W :=
      Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  -- Define `V' := V₀.map fInl ⊔ span {snocEquiv m (w₀, 1)}`!
  let fInl : Vec m →ₗ[ZMod 2] Vec (m + 1) :=
    (snocEquiv m).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m) (ZMod 2))
  let g₁ : Vec (m + 1) := snocEquiv m (w₀, 1)
  let V' : Submodule (ZMod 2) (Vec (m + 1)) := V₀.map fInl ⊔ Submodule.span (ZMod 2) {g₁}
  have hiff' : ∀ x : Vec (m + 1), h x = 1 ↔ x + snocEquiv m (a₀, 0) ∈ V' := by
    intro x
    rcases (snocEquiv m).surjective x with ⟨⟨y, c⟩, rfl⟩
    rw [← map_add, Prod.mk_add_mk, add_zero]
    rcases zmod2_cases c with rfl | rfl
    · -- `c = 0`: `h(y, 0) = 1 ↔ y + a₀ ∈ V₀ ↔ (y + a₀, 0) ∈ V'`!
      rw [hre0 y]
      constructor
      · intro hy; exact Submodule.mem_sup_left ⟨y + a₀, hy, rfl⟩
      · intro hmem
        rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, hsum⟩
        rcases hu with ⟨v, hv, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        have hpair : snocEquiv m (v + t • w₀, t) = snocEquiv m (y + a₀, 0) := by
          simpa [fInl, g₁, ← map_smul, ← map_add, Prod.smul_mk, smul_eq_mul, mul_one,
            Prod.mk_add_mk, zero_add] using hsum
        have ht : t = 0 := congrArg Prod.snd ((snocEquiv m).injective hpair)
        have hv_eq : v = y + a₀ := by
          have := congrArg Prod.fst ((snocEquiv m).injective hpair)
          simpa [ht] using this
        rwa [← hv_eq]
    · -- `c = 1`: `h(y, 1) = 1 ↔ y + a₀ ∈ W \ V₀ ↔ y + a₀ ∈ w₀ + V₀ ↔ (y + a₀, 1) ∈ V'`!
      constructor
      · intro hy1
        have hy0 : h (snocEquiv m (y, 0)) = 0 := by
          rcases zmod2_cases (h (snocEquiv m (y, 0))) with h0 | h1
          · exact h0
          · exact absurd ⟨h1, hy1⟩ (hdisj y)
        have hWmem : y + a₀ ∈ W := (hreW y).mp (by simp [hy0, hy1])
        have hnotV : y + a₀ ∉ V₀ := fun hv => by rw [(hre0 y).mpr hv] at hy0; exact absurd hy0 (by decide)
        rw [← hW_eq] at hWmem
        rcases Submodule.mem_sup.mp hWmem with ⟨v, hv, w, hw, hsum⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        have ht1 : t = 1 := by
          rcases zmod2_cases t with rfl | rfl
          · exfalso; simp only [zero_smul, add_zero] at hsum; exact hnotV (hsum ▸ hv)
          · rfl
        rw [ht1, one_smul] at hsum
        have hdecomp : snocEquiv m (y + a₀, 1) = fInl v + g₁ := by
          rw [← hsum]
          simp [fInl, g₁, ← map_add, Prod.mk_add_mk]
        rw [hdecomp]
        exact Submodule.add_mem V'
          (Submodule.mem_sup_left ⟨v, hv, rfl⟩)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      · intro hmem
        rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, hsum⟩
        rcases hu with ⟨v, hv, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        have hpair : snocEquiv m (v + t • w₀, t) = snocEquiv m (y + a₀, 1) := by
          simpa [fInl, g₁, ← map_smul, ← map_add, Prod.smul_mk, smul_eq_mul, mul_one,
            Prod.mk_add_mk, zero_add] using hsum
        have ht : t = 1 := congrArg Prod.snd ((snocEquiv m).injective hpair)
        have hya : y + a₀ = v + w₀ := by
          have := congrArg Prod.fst ((snocEquiv m).injective hpair)
          simpa [ht] using this.symm
        have hWmem : y + a₀ ∈ W := by rw [hya]; exact W.add_mem (hV_le_W hv) hw₀_W
        have hnotV : y + a₀ ∉ V₀ := by
          intro hV
          apply hw₀_notV
          have hs := V₀.add_mem hV hv
          rw [hya] at hs
          have hc : v + w₀ + v = w₀ := by
            calc v + w₀ + v = w₀ + (v + v) := by abel
              _ = w₀ := by rw [vec_add_self, add_zero]
          rwa [hc] at hs
        have hxor1 := (hreW y).mpr hWmem
        have hy0 : h (snocEquiv m (y, 0)) = 0 := by
          rcases zmod2_cases (h (snocEquiv m (y, 0))) with h0 | h1
          · exact h0
          · exact absurd ((hre0 y).mp h1) hnotV
        simpa [hy0] using hxor1
  have hwt_eq : wt h = 2 ^ (k + 1) := by rw [wt_snoc, hwt0, hwt1, pow_succ']; ring
  have hdim' : Module.finrank (ZMod 2) V' = k + 1 := by
    have hcard : wt h = 2 ^ Module.finrank (ZMod 2) V' :=
      wt_of_isAffineFlat (k := Module.finrank (ZMod 2) V') (h := h)
        ⟨snocEquiv m (a₀, 0), V', rfl, hiff'⟩
    rw [hwt_eq] at hcard
    exact (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm
  exact ⟨snocEquiv m (a₀, 0), V', hdim', hiff'⟩

/-! ### Part 3: Minimum-Weight Flat Characterization & Kasami–Tokura Second-Weight Gap -/

/-- **Theorem 2a (`wt_min_is_flat_of_even_on_flats`)**:
    For every `1 ≤ d ≤ m` and every `h : Vec m → ZMod 2` summing to `0` on all `d`-flats,
    if `wt h = 2^(m - d + 1)` then `supp(h)` is an `(m - d + 1)`-dimensional affine flat! -/
theorem wt_min_is_flat_of_even_on_flats :
    ∀ (m d : ℕ), 1 ≤ d → d ≤ m → ∀ (h : Vec m → ZMod 2),
      EvenOnFlats d h → wt h = 2 ^ (m - d + 1) → IsAffineFlat (m - d + 1) h := by
  intro m
  induction m with
  | zero => intro d hd hdm; omega
  | succ m' ih =>
    intro d hd hdm h heven hwt
    by_cases hd1 : d = 1
    · subst hd1
      have hsub : m' + 1 - 1 + 1 = m' + 1 := by omega
      rw [hsub] at hwt ⊢
      have hall : ∀ x : Vec (m' + 1), h x = 1 := by
        have hcard : (Finset.univ.filter (fun x : Vec (m' + 1) => h x = 1)).card =
            (Finset.univ : Finset (Vec (m' + 1))).card := by
          rw [Finset.card_univ, card_vec]; exact hwt
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
        intro x
        have hx : x ∈ Finset.univ.filter (fun x : Vec (m' + 1) => h x = 1) := by
          rw [heq]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      refine ⟨0, ⊤, ?_, fun x => by simp [hall x]⟩
      rw [finrank_top]; simp [Vec]
    · by_cases hdm_eq : d = m' + 1
      · subst hdm_eq
        have hsub : m' + 1 - (m' + 1) + 1 = 1 := by omega
        rw [hsub] at hwt ⊢
        simp only [pow_one] at hwt
        rcases Finset.card_eq_two.mp hwt with ⟨x₀, x₁, hne, hpair⟩
        let v : Vec (m' + 1) := x₁ + x₀
        have hv_ne : v ≠ 0 := by
          intro hv0; apply hne
          calc x₀ = 0 + x₀ := (zero_add x₀).symm
            _ = (x₁ + x₀) + x₀ := by rw [← hv0]
            _ = x₁ := by rw [add_assoc, vec_add_self, add_zero]
        let V : Submodule (ZMod 2) (Vec (m' + 1)) := Submodule.span (ZMod 2) {v}
        refine ⟨x₀, V, finrank_span_singleton hv_ne, fun x => ?_⟩
        have hx_mem : h x = 1 ↔ x ∈ ({x₀, x₁} : Finset (Vec (m' + 1))) := by
          rw [← hpair]; simp
        rw [hx_mem, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · rw [vec_add_self]; exact V.zero_mem
          · exact Submodule.subset_span (Set.mem_singleton _)
        · intro hmem
          rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
          rcases zmod2_cases c with rfl | rfl
          · left
            simp only [zero_smul] at hc
            calc x = (x + x₀) + x₀ := by rw [add_assoc, vec_add_self, add_zero]
              _ = 0 + x₀ := by rw [← hc]
              _ = x₀ := zero_add x₀
          · right
            simp only [one_smul, v] at hc
            calc x = (x + x₀) + x₀ := by rw [add_assoc, vec_add_self, add_zero]
              _ = (x₁ + x₀) + x₀ := by rw [← hc]
              _ = x₁ := by rw [add_assoc, vec_add_self, add_zero]
      · -- Inductive case: `2 ≤ d ≤ m'`!
        have hd_ge2 : 2 ≤ d := by omega
        have hd_le_m' : d ≤ m' := by omega
        let h0 : Vec m' → ZMod 2 := fun y => h (snocEquiv m' (y, 0))
        let h1 : Vec m' → ZMod 2 := fun y => h (snocEquiv m' (y, 1))
        have hwt_sum : wt h = wt h0 + wt h1 := wt_snoc h
        have heven0 : EvenOnFlats d h0 := evenOnFlats_snoc_slice heven 0
        have heven1 : EvenOnFlats d h1 := evenOnFlats_snoc_slice heven 1
        have heven_xor : EvenOnFlats (d - 1) (fun y => h0 y + h1 y) :=
          evenOnFlats_snoc_xor hd_ge2 heven
        have hdim_eq : m' + 1 - d + 1 = m' - (d - 1) + 1 := by omega
        have hdim_succ : m' + 1 - d + 1 = (m' - d + 1) + 1 := by omega
        by_cases h1_zero : ∀ y : Vec m', h1 y = 0
        · -- Case 1: `h1 ≡ 0`, so `h0 + h1 = h0` has `EvenOnFlats (d - 1)`!
          have hwt1 : wt h1 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => by
            rw [h1_zero y]; decide)
          have hev0' : EvenOnFlats (d - 1) h0 := by
            convert heven_xor using 1; ext y; simp [h1_zero y]
          have hflat0 := ih (d - 1) (by omega) (by omega) h0 hev0' (by rw [← hdim_eq]; omega)
          rw [hdim_eq]
          exact isAffineFlat_lift_const (b := 0) (by simpa [h1] using h1_zero) hflat0
        · by_cases h0_zero : ∀ y : Vec m', h0 y = 0
          · -- Case 2: `h0 ≡ 0`, so `h0 + h1 = h1` has `EvenOnFlats (d - 1)`!
            have hwt0 : wt h0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => by
              rw [h0_zero y]; decide)
            have hev1' : EvenOnFlats (d - 1) h1 := by
              convert heven_xor using 1; ext y; simp [h0_zero y]
            have hflat1 := ih (d - 1) (by omega) (by omega) h1 hev1' (by rw [← hdim_eq]; omega)
            rw [hdim_eq]
            exact isAffineFlat_lift_const (b := 1)
              (by simpa [show (1 : ZMod 2) + 1 = 0 by decide, h0] using h0_zero) hflat1
          · -- Case 3: BOTH `h0 ≠ 0` and `h1 ≠ 0`!
            have hex0 : ∃ y : Vec m', h0 y = 1 := by
              push Not at h0_zero; rcases h0_zero with ⟨y, hy⟩
              exact ⟨y, by rcases zmod2_cases (h0 y) with h | h <;> simp_all⟩
            have hex1 : ∃ y : Vec m', h1 y = 1 := by
              push Not at h1_zero; rcases h1_zero with ⟨y, hy⟩
              exact ⟨y, by rcases zmod2_cases (h1 y) with h | h <;> simp_all⟩
            have hge0 := wt_ge_of_even_on_flats m' d (by omega) hd_le_m' h0 heven0 hex0
            have hge1 := wt_ge_of_even_on_flats m' d (by omega) hd_le_m' h1 heven1 hex1
            have hpow2 : 2 ^ (m' + 1 - d + 1) = 2 * 2 ^ (m' - d + 1) := by
              rw [hdim_succ, pow_succ']
            have hwt0_eq : wt h0 = 2 ^ (m' - d + 1) := by omega
            have hwt1_eq : wt h1 = 2 ^ (m' - d + 1) := by omega
            have hflat0 := ih d (by omega) hd_le_m' h0 heven0 hwt0_eq
            by_cases hxor_zero : ∀ y : Vec m', h0 y + h1 y = 0
            · -- Subcase 3a: `h0 = h1`!
              have heq01 : ∀ y : Vec m', h0 y = h1 y := fun y => by
                have hxy := hxor_zero y
                rcases zmod2_cases (h0 y) with a | a <;> rcases zmod2_cases (h1 y) with b | b <;>
                  simp_all
              rw [hdim_succ]
              exact isAffineFlat_lift_double heq01 hflat0
            · -- Subcase 3b: `h0 + h1 ≠ 0`, so `wt(h0 + h1) = 2^(m' - d + 2)` and supports disjoint!
              have hex_xor : ∃ y : Vec m', h0 y + h1 y = 1 := by
                push Not at hxor_zero; rcases hxor_zero with ⟨y, hy⟩
                exact ⟨y, by rcases zmod2_cases (h0 y + h1 y) with h | h <;> simp_all⟩
              have hge_xor := wt_ge_of_even_on_flats m' (d - 1) (by omega) (by omega)
                (fun y => h0 y + h1 y) heven_xor hex_xor
              have hxor_id := wt_xor_add_two_inter h0 h1
              have hpow_xor : 2 ^ (m' - (d - 1) + 1) = 2 * 2 ^ (m' - d + 1) := by
                rw [← hdim_eq, hpow2]
              have hwt_xor_eq : wt (fun y => h0 y + h1 y) = 2 ^ (m' - (d - 1) + 1) := by omega
              have hinter0 : (Finset.univ.filter (fun y : Vec m' => h0 y = 1 ∧ h1 y = 1)).card = 0 := by
                omega
              have hdisj : ∀ y : Vec m', ¬ (h0 y = 1 ∧ h1 y = 1) := by
                intro y hy
                have hmem : y ∈ Finset.univ.filter (fun y : Vec m' => h0 y = 1 ∧ h1 y = 1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
                have hpos := Finset.card_pos.mpr ⟨y, hmem⟩
                omega
              have hflatW := ih (d - 1) (by omega) (by omega) (fun y => h0 y + h1 y) heven_xor hwt_xor_eq
              rw [hdim_succ]
              rw [show m' - (d - 1) + 1 = (m' - d + 1) + 1 by omega] at hflatW
              exact isAffineFlat_lift_coset hdisj hflat0 hflatW

/-- **Theorem 2b (`wt_gap_of_even_on_flats` — Kasami–Tokura Second-Weight Gap)**:
    For every `1 ≤ d ≤ m` and every nonzero `h : Vec m → ZMod 2` with `EvenOnFlats d h`:
    EITHER `wt h = 2^(m - d + 1)` OR `3 * 2^(m - d) ≤ wt h`! -/
theorem wt_gap_of_even_on_flats :
    ∀ (m d : ℕ), 1 ≤ d → d ≤ m → ∀ (h : Vec m → ZMod 2),
      EvenOnFlats d h → (∃ x : Vec m, h x = 1) →
      wt h = 2 ^ (m - d + 1) ∨ 3 * 2 ^ (m - d) ≤ wt h := by
  intro m
  induction m with
  | zero => intro d hd hdm; omega
  | succ m' ih =>
    intro d hd hdm h heven ⟨x₀, hx₀⟩
    by_cases hd1 : d = 1
    · subst hd1
      have hge := wt_ge_of_even_on_flats (m' + 1) 1 le_rfl (by omega) h heven ⟨x₀, hx₀⟩
      have hle : wt h ≤ 2 ^ (m' + 1) := by
        calc wt h ≤ (Finset.univ : Finset (Vec (m' + 1))).card := Finset.card_filter_le _ _
          _ = 2 ^ (m' + 1) := by rw [Finset.card_univ, card_vec]
      left; have hsub1 : m' + 1 - 1 + 1 = m' + 1 := by omega
      rw [hsub1] at hge; rw [hsub1]; omega
    · by_cases hdm_eq : d = m' + 1
      · subst hdm_eq
        have hge := wt_ge_of_even_on_flats (m' + 1) (m' + 1) (by omega) le_rfl h heven ⟨x₀, hx₀⟩
        have htot := heven 0 LinearMap.id Function.injective_id
        simp only [zero_add, LinearMap.id_apply] at htot
        have hdvd2 : 2 ∣ wt h := by
          apply (ZMod.natCast_eq_zero_iff (wt h) 2).mp
          have hval : ∀ x : Vec (m' + 1), h x = if h x = 1 then (1 : ZMod 2) else 0 := fun x => by
            rcases zmod2_cases (h x) with h0 | h1
            · rw [h0]; decide
            · rw [h1]; rfl
          rw [← htot]; simp only [wt, ← Finset.sum_boole]
          exact Finset.sum_congr rfl fun x _ => (hval x).symm
        have hs1 : m' + 1 - (m' + 1) + 1 = 1 := by omega
        have hs0 : m' + 1 - (m' + 1) = 0 := by omega
        rw [hs1] at hge
        rw [hs1, hs0]
        rcases hdvd2 with ⟨t, ht⟩
        norm_num at hge ⊢
        omega
      · -- Inductive case: `2 ≤ d ≤ m'`!
        have hd_ge2 : 2 ≤ d := by omega
        have hd_le_m' : d ≤ m' := by omega
        let h0 : Vec m' → ZMod 2 := fun y => h (snocEquiv m' (y, 0))
        let h1 : Vec m' → ZMod 2 := fun y => h (snocEquiv m' (y, 1))
        have hwt_sum : wt h = wt h0 + wt h1 := wt_snoc h
        have heven0 : EvenOnFlats d h0 := evenOnFlats_snoc_slice heven 0
        have heven1 : EvenOnFlats d h1 := evenOnFlats_snoc_slice heven 1
        have heven_xor : EvenOnFlats (d - 1) (fun y => h0 y + h1 y) :=
          evenOnFlats_snoc_xor hd_ge2 heven
        have hsub1 : m' + 1 - d + 1 = m' - (d - 1) + 1 := by omega
        have hsub0 : m' + 1 - d = m' - (d - 1) := by omega
        by_cases h1_zero : ∀ y : Vec m', h1 y = 0
        · have hwt1 : wt h1 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => by
            rw [h1_zero y]; decide)
          have hev0' : EvenOnFlats (d - 1) h0 := by
            convert heven_xor using 1; ext y; simp [h1_zero y]
          have hex0 : ∃ y : Vec m', h0 y = 1 := by
            rcases (snocEquiv m').surjective x₀ with ⟨⟨y₀, c₀⟩, hy₀⟩
            rw [← hy₀] at hx₀
            rcases zmod2_cases c₀ with rfl | rfl
            · exact ⟨y₀, hx₀⟩
            · exfalso; have := h1_zero y₀; rw [show h1 y₀ = h (snocEquiv m' (y₀, 1)) from rfl] at this
              rw [this] at hx₀; exact absurd hx₀ (by decide)
          have hih := ih (d - 1) (by omega) (by omega) h0 hev0' hex0
          rw [hsub1, hsub0, hwt_sum, hwt1, add_zero]; exact hih
        · by_cases h0_zero : ∀ y : Vec m', h0 y = 0
          · have hwt0 : wt h0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ => by
              rw [h0_zero y]; decide)
            have hev1' : EvenOnFlats (d - 1) h1 := by
              convert heven_xor using 1; ext y; simp [h0_zero y]
            have hex1 : ∃ y : Vec m', h1 y = 1 := by
              rcases (snocEquiv m').surjective x₀ with ⟨⟨y₀, c₀⟩, hy₀⟩
              rw [← hy₀] at hx₀
              rcases zmod2_cases c₀ with rfl | rfl
              · exfalso; have := h0_zero y₀; rw [show h0 y₀ = h (snocEquiv m' (y₀, 0)) from rfl] at this
                rw [this] at hx₀; exact absurd hx₀ (by decide)
              · exact ⟨y₀, hx₀⟩
            have hih := ih (d - 1) (by omega) (by omega) h1 hev1' hex1
            rw [hsub1, hsub0, hwt_sum, hwt0, zero_add]; exact hih
          · -- BOTH `h0 ≠ 0` and `h1 ≠ 0`!
            have hex0 : ∃ y : Vec m', h0 y = 1 := by
              push Not at h0_zero; rcases h0_zero with ⟨y, hy⟩
              exact ⟨y, by rcases zmod2_cases (h0 y) with h | h <;> simp_all⟩
            have hex1 : ∃ y : Vec m', h1 y = 1 := by
              push Not at h1_zero; rcases h1_zero with ⟨y, hy⟩
              exact ⟨y, by rcases zmod2_cases (h1 y) with h | h <;> simp_all⟩
            have hih0 := ih d (by omega) hd_le_m' h0 heven0 hex0
            have hih1 := ih d (by omega) hd_le_m' h1 heven1 hex1
            let K := 2 ^ (m' - d + 1)
            have h2K : 2 ^ (m' + 1 - d + 1) = 2 * K := by
              have : m' + 1 - d + 1 = (m' - d + 1) + 1 := by omega
              rw [this, pow_succ']
            have h3K : 3 * 2 ^ (m' + 1 - d) = 3 * K := by
              have : m' + 1 - d = m' - d + 1 := by omega
              rw [this]
            have hK2 : K = 2 * 2 ^ (m' - d) := by
              have : m' - d + 1 = (m' - d) + 1 := rfl
              rw [← pow_succ']
            rw [h2K, h3K]
            -- Helper for the asymmetric case `wt a = K` and `wt b ≥ 3 * 2^(m'-d)`!
            have hasym : ∀ (a b : Vec m' → ZMod 2),
                EvenOnFlats d a → EvenOnFlats (d - 1) (fun y => a y + b y) →
                wt a = K → 3 * 2 ^ (m' - d) ≤ wt b → 3 * K ≤ wt a + wt b := by
              intro a b hea heab hwa hwb
              have hKpos : 0 < 2 ^ (m' - d) := by positivity
              have hlt : wt a < wt b := by omega
              -- Hence `g := a + b` is nonzero!
              let g : Vec m' → ZMod 2 := fun y => a y + b y
              have hex_g : ∃ y : Vec m', g y = 1 := by
                by_contra hall; push Not at hall
                have heqab : a = b := funext fun y => by
                  have hne1 := hall y
                  have hg0 : a y + b y = 0 := by
                    rcases zmod2_cases (a y + b y) with h | h
                    · exact h
                    · exact absurd h hne1
                  rcases zmod2_cases (a y) with ha | ha <;> rcases zmod2_cases (b y) with hb | hb <;>
                    simp_all
                rw [heqab] at hlt; omega
              have hih_g := ih (d - 1) (by omega) (by omega) g heab hex_g
              have hg_2K : 2 ^ (m' - (d - 1) + 1) = 2 * K := by rw [← hsub1, h2K]
              have hg_3K : 3 * 2 ^ (m' - (d - 1)) = 3 * K := by rw [← hsub0, h3K]
              rw [hg_2K, hg_3K] at hih_g
              rcases hih_g with hwg2 | hwg3
              · -- `wt g = 2 * K`: BOTH `a` and `g` are affine flats! Apply intersection dichotomy!
                have hflat_a : IsAffineFlat (m' - d + 1) a :=
                  wt_min_is_flat_of_even_on_flats m' d (by omega) hd_le_m' a hea hwa
                have hflat_g : IsAffineFlat (m' - (d - 1) + 1) g :=
                  wt_min_is_flat_of_even_on_flats m' (d - 1) (by omega) (by omega) g heab (by rw [hg_2K]; exact hwg2)
                have hdich := affineFlat_inter_dichotomy hflat_a hflat_g
                -- Note `b = a + g`!
                have hbag : wt b + 2 * (Finset.univ.filter (fun y : Vec m' => a y = 1 ∧ g y = 1)).card =
                    wt a + wt g := by
                  have hrew : (fun y => a y + g y) = b := funext fun y => by
                    simp only [g]; rw [← add_assoc, zmod2_add_self, zero_add]
                  have := wt_xor_add_two_inter a g
                  rwa [hrew] at this
                rcases hdich with hI_eq | hI_le
                · -- `I = K` gives `wt b = K`, contradicting `wt a < wt b`!
                  omega
                · -- `2 * I ≤ K` gives `wt b ≥ 2 * K`, so `wt a + wt b ≥ 3 * K`!
                  omega
              · -- `wt g ≥ 3 * K`: since `wt g ≤ wt a + wt b`, immediate!
                have hxor := wt_xor_add_two_inter a b
                change wt g + _ = _ at hxor
                omega
            rcases hih0 with h0K | h0big <;> rcases hih1 with h1K | h1big
            · left; omega
            · right; rw [hwt_sum]; exact hasym h0 h1 heven0 heven_xor h0K h1big
            · right
              have heven_xor' : EvenOnFlats (d - 1) (fun y => h1 y + h0 y) := by
                convert heven_xor using 1; ext y; ring
              have := hasym h1 h0 heven1 heven_xor' h1K h0big
              omega
            · right; omega

/-! ### Part 4: Sharp Ternary Deficit Gap (Closing `33 ≤ k ≤ 47` at `2n = 12`) -/

/-- **Theorem 2c (`ternary_deficit_gap` — Sharp Ternary Deficit Gap, ALL `n ≥ 2`)**:
    For ANY `n ≥ 2` and ANY ternary `u : Vec (2*n - 1) → {-1, 0, +1}` with `walsh u 0 = 0`
    and `∀ a, |walsh u a| ≤ 2^(n - 1)`, let `k := 2^(2*n - 2) - |supp(u)|`. Then EITHER:
    1. `k = 2^(n - 1)`, `∀ a, 2^(n - 1) ∣ walsh u a` (purely plateaued), AND
       the zero set `{a : walsh u a = 0}` is an `n`-dimensional linear subspace (affine flat through `0`), OR
    2. `3 * 2^(n - 2) ≤ k` (at `2n = 12`, `k = 32` OR `k ≥ 48`, eliminating ALL `33 ≤ k ≤ 47`!). -/
theorem ternary_deficit_gap {n : ℕ} (hn : 2 ≤ n)
    (u : Vec (2 * n - 1) → ℤ)
    (hu_vals : ∀ x : Vec (2 * n - 1), u x = -1 ∨ u x = 0 ∨ u x = 1)
    (hu0 : walsh u 0 = 0)
    (hubd : ∀ a : Vec (2 * n - 1), |walsh u a| ≤ (2 : ℤ) ^ (n - 1)) :
    let k : ℤ := (2 : ℤ) ^ (2 * n - 2) -
      ((Finset.univ.filter (fun x : Vec (2 * n - 1) => u x ≠ 0)).card : ℤ)
    (k = (2 : ℤ) ^ (n - 1) ∧
      (∀ a : Vec (2 * n - 1), (2 : ℤ) ^ (n - 1) ∣ walsh u a) ∧
      IsAffineFlat n (fun a => if walsh u a = 0 then (1 : ZMod 2) else 0)) ∨
    3 * (2 : ℤ) ^ (n - 2) ≤ k := by
  intro k
  by_cases hplat : ∀ a : Vec (2 * n - 1), (2 : ℤ) ^ (n - 1) ∣ walsh u a
  · -- Plateaued case: every `walsh u a ∈ {-2^(n-1), 0, +2^(n-1)}`!
    let m := 2 * n - 1
    let Z : Vec m → ZMod 2 := fun a => if walsh u a = 0 then 1 else 0
    have hZ0 : Z 0 = 1 := by simp [Z, hu0]
    -- Compute `wt Z = 2 * k` via Parseval!
    have hwtZ_eq : (wt Z : ℤ) = 2 * k := by
      have hsq_u : (∑ x : Vec m, (u x) ^ 2) =
          ((Finset.univ.filter (fun x : Vec m => u x ≠ 0)).card : ℤ) := by
        have hpt : ∀ x : Vec m, (u x) ^ 2 = if u x ≠ 0 then (1 : ℤ) else 0 := fun x => by
          rcases hu_vals x with h | h | h <;> rw [h] <;> decide
        simp_rw [hpt, Finset.sum_boole]
      have hsq_walsh : ∀ a : Vec m,
          (2 : ℤ) ^ (2 * (n - 1)) - (walsh u a) ^ 2 =
          if walsh u a = 0 then (2 : ℤ) ^ (2 * (n - 1)) else 0 := by
        intro a
        rcases hplat a with ⟨q, hq⟩
        have hbd := hubd a
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n - 1))] at hbd
        have hqle : |q| ≤ 1 := by
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (n - 1) := by positivity
          nlinarith
        have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hqle; omega
        have hpow2 : (2 : ℤ) ^ (2 * (n - 1)) = ((2 : ℤ) ^ (n - 1)) ^ 2 := by
          rw [← pow_mul, mul_comm]
        rcases hq_cases with rfl | rfl | rfl
        · simp [hq, hpow2]
        · simp [hq]
        · simp [hq, hpow2]
      have hsum_def :
          ∑ a : Vec m, ((2 : ℤ) ^ (2 * (n - 1)) - (walsh u a) ^ 2) =
          (2 : ℤ) ^ (2 * (n - 1)) * (wt Z : ℤ) := by
        simp_rw [hsq_walsh]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hfilt : Finset.univ.filter (fun a : Vec m => walsh u a = 0) =
            Finset.univ.filter (fun a : Vec m => Z a = 1) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
          split_ifs with h <;> simp [h]
        rw [hfilt]; rfl
      have hsum_pars :
          ∑ a : Vec m, ((2 : ℤ) ^ (2 * (n - 1)) - (walsh u a) ^ 2) =
          (2 : ℤ) ^ (2 * (n - 1)) * (2 * k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, parseval, hsq_u]
        have hpow_m : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (2 * (n - 1)) := by
          rw [← pow_succ']; congr 1; omega
        have hpow_m2 : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (2 * n - 2) := by
          rw [← pow_succ']; congr 1; omega
        simp only [k]
        rw [hpow_m2]
        have h2eq : (2 : ℤ) ^ (2 * n - 2) = (2 : ℤ) ^ (2 * (n - 1)) := by congr 1; omega
        rw [h2eq]; ring
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * (n - 1)) := by positivity
      nlinarith
    -- Show `EvenOnFlats n Z` using Poisson summation (`walsh_sum_over_flat`)!
    have hevenZ : EvenOnFlats n Z := by
      intro a₀ L hL
      have hpoiss := walsh_sum_over_flat (by omega : n ≤ m) (walsh u) a₀ L hL
      have h2m : ∀ y : Vec m, (2 : ℤ) ^ m ∣ walsh (walsh u) y := fun y => by
        rw [walsh_walsh]; exact dvd_mul_right _ _
      have hrhs_dvd : (2 : ℤ) ^ m ∣
          ∑ y ∈ Finset.univ.filter (fun y : Vec m => y ∈ annihilator L),
            sgn (dotProduct y a₀) * walsh (walsh u) y :=
        Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (h2m y) _
      rw [← hpoiss] at hrhs_dvd
      -- Factor out `2^(n - 1)` from `walsh u`:
      let s : Vec m → ℤ := fun a => walsh u a / (2 : ℤ) ^ (n - 1)
      have hs_eq : ∀ a : Vec m, (2 : ℤ) ^ (n - 1) * s a = walsh u a := fun a =>
        Int.mul_ediv_cancel' (hplat a)
      have hs_mod2 : ∀ a : Vec m, (s a : ZMod 2) = 1 + Z a := by
        intro a
        rcases hplat a with ⟨q, hq⟩
        have hbd := hubd a
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (n - 1))] at hbd
        have hqle : |q| ≤ 1 := by
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (n - 1) := by positivity
          nlinarith
        have hsq : s a = q := by
          have h1 := hs_eq a; rw [hq] at h1
          have hpos : (0 : ℤ) < (2 : ℤ) ^ (n - 1) := by positivity
          nlinarith
        have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hqle; omega
        rcases hq_cases with rfl | rfl | rfl
        · simp [hsq, Z, hq]
        · simp [hsq, Z, hq]; decide
        · simp [hsq, Z, hq]
      have h2sum : (2 : ℤ) ∣ ∑ v : Vec n, s (a₀ + L v) := by
        rcases hrhs_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hfac : (2 : ℤ) ^ (m - n) * ∑ v : Vec n, walsh u (a₀ + L v) =
            (2 : ℤ) ^ (m - 1) * ∑ v : Vec n, s (a₀ + L v) := by
          have hmul : ∑ v : Vec n, walsh u (a₀ + L v) =
              (2 : ℤ) ^ (n - 1) * ∑ v : Vec n, s (a₀ + L v) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => (hs_eq _).symm
          rw [hmul, ← mul_assoc, ← pow_add]; congr 2; omega
        have hm_eq : (2 : ℤ) ^ m = (2 : ℤ) ^ (m - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (m - 1) := by positivity
        rw [ht, hm_eq] at hfac
        nlinarith
      have hsum_s0 : ((∑ v : Vec n, s (a₀ + L v) : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2sum
      rw [Int.cast_sum] at hsum_s0
      simp_rw [hs_mod2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, mul_one] at hsum_s0
      have h2n_zmod : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
      simpa [h2n_zmod] using hsum_s0
    -- Apply Kasami–Tokura `wt_gap_of_even_on_flats` AND `wt_min_is_flat_of_even_on_flats`!
    have hgap := wt_gap_of_even_on_flats m n (by omega) (by omega) Z hevenZ ⟨0, hZ0⟩
    have hsub1 : m - n + 1 = n := by omega
    have hsub0 : m - n = n - 1 := by omega
    rw [hsub1, hsub0] at hgap
    rcases hgap with hwt_min | hwt_big
    · left
      have hflat := wt_min_is_flat_of_even_on_flats m n (by omega) (by omega) Z hevenZ
        (by rw [hsub1]; exact hwt_min)
      rw [hsub1] at hflat
      have hk_eq : k = (2 : ℤ) ^ (n - 1) := by
        have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have hwt_int : (wt Z : ℤ) = (2 : ℤ) ^ n := by exact_mod_cast hwt_min
        linarith
      exact ⟨hk_eq, hplat, hflat⟩
    · right
      have hwt_int : 3 * (2 : ℤ) ^ (n - 1) ≤ (wt Z : ℤ) := by exact_mod_cast hwt_big
      have hpow : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
      linarith
  · -- Non-plateaued case: Paper 10's `ternary_half_spectrum_deficit` already gives `k ≥ 3 * 2^(n-2) + 1`!
    right
    have h2 := (ternary_half_spectrum_deficit hn u hu_vals hu0 hubd).2 hplat
    linarith

/-! ### Part 5: Universal `2^j` Shifted-Spectrum Induction and `Z₁` Flat Classification -/

/-- Every quadratic Boolean function (`IsQuadratic q`) has `AlgDegLe 2 q`. -/
lemma algDegLe_two_of_isQuadratic {m : ℕ} (q : Vec m → ZMod 2) (hq : IsQuadratic q) :
    AlgDegLe 2 q := by
  let q0 : Vec m → ZMod 2 := fun x => q x + q 0
  have hq0_quad : IsQuadratic q0 := by
    intro a u₁ u₂ u₃
    have h := hq a u₁ u₂ u₃
    simp_rw [q0, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    simp [h, show (2 : ZMod 2) = 0 by decide]
  have hq0_zero : q0 0 = 0 := by simp [q0, zmod2_add_self]
  rcases quadratic_normal_form m q0 hq0_quad hq0_zero with ⟨r, hr, e, α, β, γ, hnf⟩
  -- Pull back `q0 x = q0 (e (e.symm x))` via linear coordinates!
  let Lx : Vec m →ₗ[ZMod 2] Vec r := (LinearMap.fst (ZMod 2) (Vec r) _).comp e.symm.toLinearMap
  let Ly : Vec m →ₗ[ZMod 2] Vec r :=
    (LinearMap.fst (ZMod 2) (Vec r) _).comp
      ((LinearMap.snd (ZMod 2) (Vec r) _).comp e.symm.toLinearMap)
  let Lz : Vec m →ₗ[ZMod 2] Vec (m - 2 * r) :=
    (LinearMap.snd (ZMod 2) (Vec r) _).comp
      ((LinearMap.snd (ZMod 2) (Vec r) _).comp e.symm.toLinearMap)
  have hcoord_lin : ∀ {k : ℕ} (L : Vec m →ₗ[ZMod 2] Vec k) (i : Fin k),
      AlgDegLe 1 (fun x : Vec m => L x i) := by
    intro k L i
    have h1 : AlgDegLe 1 (fun y : Vec k => y i) := algDegLe_coord le_rfl i
    exact algDegLe_comp_linearMap h1 L
  have hq0_eq : q0 = fun x =>
      (∑ i : Fin r, Lx x i * Ly x i) + (∑ i : Fin r, α i * Lx x i) +
      (∑ i : Fin r, β i * Ly x i) + (∑ j : Fin (m - 2 * r), γ j * Lz x j) := by
    ext x
    have hx := hnf (Lx x) (Ly x) (Lz x)
    have hrec : e (Lx x, Ly x, Lz x) = x := e.apply_symm_apply x
    rw [hrec] at hx
    simpa [dotProduct] using hx
  have hdeg_q0 : AlgDegLe 2 q0 := by
    rw [hq0_eq]
    refine algDegLe_add (algDegLe_add (algDegLe_add ?_ ?_) ?_) ?_
    · exact algDegLe_sum Finset.univ _ fun i _ =>
        algDegLe_mul (hcoord_lin Lx i) (hcoord_lin Ly i)
    · exact algDegLe_mono (by decide : 1 ≤ 2)
        (algDegLe_sum Finset.univ _ fun i _ => algDegLe_smul (α i) (hcoord_lin Lx i))
    · exact algDegLe_mono (by decide : 1 ≤ 2)
        (algDegLe_sum Finset.univ _ fun i _ => algDegLe_smul (β i) (hcoord_lin Ly i))
    · exact algDegLe_mono (by decide : 1 ≤ 2)
        (algDegLe_sum Finset.univ _ fun j _ => algDegLe_smul (γ j) (hcoord_lin Lz j))
  have hq_eq : q = fun x => q0 x + q 0 := funext fun x => by
    simp only [q0, add_assoc, zmod2_add_self, add_zero]
  rw [hq_eq]
  exact algDegLe_add hdeg_q0 (algDegLe_const (q 0))

/-- Helper: on any `d`-flat in `Vec (2*n - 1)`, `2^(d + 1) ∣ ∑ u, W f (e_lin (a₀ + L u, 1))`. -/
lemma walsh_flat_sum_dvd_on_slice {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ 2 * n - 1)
    (f : Vec (2 * n) → ZMod 2)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (a₀ : Vec (2 * n - 1)) (L : Vec d →ₗ[ZMod 2] Vec (2 * n - 1)) (hL : Function.Injective L) :
    (2 : ℤ) ^ (d + 1) ∣ ∑ u : Vec d, W f (e_lin (a₀ + L u, 1)) := by
  let L' : Vec d →ₗ[ZMod 2] Vec (2 * n) :=
    e_lin.toLinearMap.comp ((LinearMap.inl (ZMod 2) (Vec (2 * n - 1)) (ZMod 2)).comp L)
  have hL' : Function.Injective L' :=
    e_lin.injective.comp (LinearMap.inl_injective.comp hL)
  have hpoiss := walsh_sum_over_flat (by omega : d ≤ 2 * n) (W f) (e_lin (a₀, 1)) L' hL'
  have harg : ∀ u : Vec d, e_lin (a₀, 1) + L' u = e_lin (a₀ + L u, 1) := fun u => by
    simp only [L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.inl_apply,
      ← map_add, Prod.mk_add_mk, add_zero]
  simp_rw [harg] at hpoiss
  have hwalsh_Wf : ∀ x : Vec (2 * n), walsh (W f) x = (2 : ℤ) ^ (2 * n) * sgn (f x) :=
    fun x => walsh_walsh (fun z => sgn (f z)) x
  simp_rw [hwalsh_Wf] at hpoiss
  -- Count `annihilator L'` has even cardinality `2^(2n - d)` (since `2n - d ≥ 1`)!
  have hcard_ann : (Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L')).card =
      2 ^ (2 * n - d) := by
    have hp2 := walsh_sum_over_flat (by omega : d ≤ 2 * n)
      (fun z : Vec (2 * n) => if z = 0 then (1 : ℤ) else 0) 0 L' hL'
    have hwd : ∀ x : Vec (2 * n), walsh (fun z : Vec (2 * n) => if z = 0 then (1 : ℤ) else 0) x = 1 :=
      fun x => by simp [walsh, sgn_zero]
    simp_rw [hwd, dotProduct_zero, sgn_zero, mul_one] at hp2
    have hlhs : ∑ u : Vec d, (if (0 : Vec (2 * n)) + L' u = 0 then (1 : ℤ) else 0) = 1 := by
      have hiff : ∀ u : Vec d, ((0 : Vec (2 * n)) + L' u = 0) ↔ u = 0 := fun u => by
        rw [zero_add]; exact ⟨fun h => hL' (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
      simp_rw [hiff]; simp
    rw [hlhs, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hp2
    exact_mod_cast hp2.symm
  have heven_sum : (2 : ℤ) ∣
      ∑ x ∈ Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L'),
        sgn (f x) * sgn (dotProduct (e_lin (a₀, 1)) x) := by
    have hsub : (2 : ℤ) ∣
        ∑ x ∈ Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L'),
          (sgn (f x) * sgn (dotProduct (e_lin (a₀, 1)) x) - 1) := by
      refine Finset.dvd_sum fun x _ => ?_
      rcases zmod2_cases (f x) with hf | hf <;>
      rcases zmod2_cases (dotProduct (e_lin (a₀, 1)) x) with hd' | hd' <;>
        rw [hf, hd'] <;> decide
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_ann] at hsub
    have h2ann : (2 : ℤ) ∣ ((2 ^ (2 * n - d) : ℕ) : ℤ) := by
      have : 2 ∣ 2 ^ (2 * n - d) := dvd_pow_self 2 (by omega : 2 * n - d ≠ 0)
      exact_mod_cast this
    have := dvd_add hsub h2ann
    simpa using this
  rcases heven_sum with ⟨q, hq⟩
  have hrhs_rew :
      (∑ x ∈ Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L'),
        sgn (dotProduct x (e_lin (a₀, 1))) * ((2 : ℤ) ^ (2 * n) * sgn (f x))) =
      (2 : ℤ) ^ (2 * n) * (2 * q) := by
    rw [← hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]; ring
  rw [hrhs_rew] at hpoiss
  refine ⟨q, ?_⟩
  have hpow : (2 : ℤ) ^ (2 * n) * (2 * q) = (2 : ℤ) ^ (2 * n - d) * ((2 : ℤ) ^ (d + 1) * q) := by
    have h1 : (2 : ℤ) ^ (2 * n) * 2 = (2 : ℤ) ^ (2 * n - d) * (2 : ℤ) ^ (d + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc (2 : ℤ) ^ (2 * n) * (2 * q) = ((2 : ℤ) ^ (2 * n) * 2) * q := by ring
      _ = ((2 : ℤ) ^ (2 * n - d) * (2 : ℤ) ^ (d + 1)) * q := by rw [h1]
      _ = (2 : ℤ) ^ (2 * n - d) * ((2 : ℤ) ^ (d + 1) * q) := by ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n - d) := by positivity
  nlinarith

/-- Helper: on any `(2*j - 5)`-flat in `Vec (2*n - 1)` (`5 ≤ j ≤ n`), if `q1` is quadratic,
    then `2^(j + 1) ∣ ∑ u, (W f (e_lin (a₀ + L u, 1)) - 8 * sgn (q1 (a₀ + L u)))`. -/
lemma shifted_flat_sum_dvd {n j : ℕ} (hj5 : 5 ≤ j) (hjn : j ≤ n)
    (f : Vec (2 * n) → ZMod 2)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (q1 : Vec (2 * n - 1) → ZMod 2) (hq1 : IsQuadratic q1)
    (a₀ : Vec (2 * n - 1)) (L : Vec (2 * j - 5) →ₗ[ZMod 2] Vec (2 * n - 1))
    (hL : Function.Injective L) :
    (2 : ℤ) ^ (j + 1) ∣
      ∑ u : Vec (2 * j - 5),
        (W f (e_lin (a₀ + L u, 1)) - 8 * sgn (q1 (a₀ + L u))) := by
  have hd_le : 2 * j - 5 ≤ 2 * n - 1 := by omega
  have hW_dvd : (2 : ℤ) ^ (j + 1) ∣ ∑ u : Vec (2 * j - 5), W f (e_lin (a₀ + L u, 1)) := by
    have h1 := walsh_flat_sum_dvd_on_slice (by omega : 1 ≤ n) hd_le f e_lin a₀ L hL
    have hpow : (2 : ℤ) ^ (j + 1) ∣ (2 : ℤ) ^ (2 * j - 5 + 1) :=
      pow_dvd_pow 2 (by omega)
    exact dvd_trans hpow h1
  -- Express `8 * sgn (q1 x) = 8 - 16 * (q1 x).val`!
  have hsgn_eq : ∀ b : ZMod 2, 8 * sgn b = 8 - 16 * (b.val : ℤ) := fun b => by
    rcases zmod2_cases b with rfl | rfl <;> decide
  have hsum_8sgn :
      ∑ u : Vec (2 * j - 5), 8 * sgn (q1 (a₀ + L u)) =
      (2 : ℤ) ^ (2 * j - 2) - 16 * (wt (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) : ℤ) := by
    simp_rw [hsgn_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℤ) ^ (2 * j - 5) * 8 = (2 : ℤ) ^ (2 * j - 2) := by
      have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      rw [h8, ← pow_add]; congr 1; omega
    have h2 : ∑ u : Vec (2 * j - 5), ((q1 (a₀ + L u)).val : ℤ) =
        (wt (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) : ℤ) := by
      have hcard : (wt (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) : ℤ) =
          ∑ u : Vec (2 * j - 5), if q1 (a₀ + L u) = 1 then (1 : ℤ) else 0 := by
        simp [wt, Finset.sum_boole]
      rw [hcard]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases zmod2_cases (q1 (a₀ + L u)) with h | h <;> rw [h] <;> decide
    rw [h1, h2]
  -- Show `AlgDegLe 2 (fun u => q1 (a₀ + L u))` and apply `ax_pow_two_dvd_wt` with `r = j - 3`!
  have hq1_aff_quad : IsQuadratic (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) := by
    intro b v₁ v₂ v₃
    have h := hq1 (a₀ + L b) (L v₁) (L v₂) (L v₃)
    convert h using 2 with c₁
    congr 1; ext c₂; congr 1; ext c₃
    simp [map_add, map_smul, add_assoc]
  have hwt_dvd_nat : (2 : ℕ) ^ (j - 3) ∣ wt (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) :=
    ax_pow_two_dvd_wt (by decide : 1 ≤ 2) (by omega : (j - 3) * 2 < 2 * j - 5)
      _ (algDegLe_two_of_isQuadratic _ hq1_aff_quad)
  have h8sgn_dvd : (2 : ℤ) ^ (j + 1) ∣ ∑ u : Vec (2 * j - 5), 8 * sgn (q1 (a₀ + L u)) := by
    rw [hsum_8sgn]
    refine dvd_sub (pow_dvd_pow 2 (by omega)) ?_
    rcases hwt_dvd_nat with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have ht_int : (wt (fun u : Vec (2 * j - 5) => q1 (a₀ + L u)) : ℤ) = (2 : ℤ) ^ (j - 3) * t := by
      exact_mod_cast ht
    rw [ht_int]
    have hpow16 : (16 : ℤ) * (2 : ℤ) ^ (j - 3) = (2 : ℤ) ^ (j + 1) := by
      have h16 : (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
      rw [h16, ← pow_add]; congr 1; omega
    calc (16 : ℤ) * ((2 : ℤ) ^ (j - 3) * t) = (16 * (2 : ℤ) ^ (j - 3)) * t := by ring
      _ = (2 : ℤ) ^ (j + 1) * t := by rw [hpow16]
  rw [Finset.sum_sub_distrib]
  exact dvd_sub hW_dvd h8sgn_dvd

/-- **Theorem 2d (`shifted_two_pow_and_zero_flat`)**:
    For EVERY `n ≥ 6` and EVERY balanced `f : Vec (2*n) → ZMod 2` in Case B (`8 ∣ W f`,
    `|W f| ≤ 2^n + 8`) with linear `Q_B f (e_lin (a, c)) = c` and quadratic
    `q1(a) = R3_B f (e_lin (a, 1))`:
    let `G(a) := W f (e_lin (a, 1)) - 8 * sgn (q1 a)` and
    `S := ∑ a, (2^(2n) - (G a)^2)`.
    1. If `S < 96 * 2^(2n)`, then **`2^n ∣ G a` EVERYWHERE** (in particular `64 ∣ G a`!).
    2. If `S < 48 * 2^(2n)`, then letting `Z1(a) := if G a = 0 then 1 else 0`,
       EITHER `∀ a, Z1 a = 0` (`S = 0`) OR `wt Z1 = 32 ∧ IsAffineFlat 5 Z1`! -/
theorem shifted_two_pow_and_zero_flat {n : ℕ} (hn : 6 ≤ n)
    (f : Vec (2 * n) → ZMod 2)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hq1_quad : IsQuadratic (fun a => R3_B f (e_lin (a, 1))))
    (hS_lt96 : ∑ a : Vec (2 * n - 1),
      ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 1)) - 8 * sgn (R3_B f (e_lin (a, 1)))) ^ 2) <
      96 * (2 : ℤ) ^ (2 * n)) :
    let q1 : Vec (2 * n - 1) → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
    let G : Vec (2 * n - 1) → ℤ := fun a => W f (e_lin (a, 1)) - 8 * sgn (q1 a)
    (∀ a : Vec (2 * n - 1), (2 : ℤ) ^ n ∣ G a) ∧
    ((∑ a : Vec (2 * n - 1), ((2 : ℤ) ^ (2 * n) - (G a) ^ 2)) < 48 * (2 : ℤ) ^ (2 * n) →
      let Z1 : Vec (2 * n - 1) → ZMod 2 := fun a => if G a = 0 then 1 else 0
      (∀ a : Vec (2 * n - 1), Z1 a = 0) ∨ (wt Z1 = 32 ∧ IsAffineFlat 5 Z1)) := by
  let m1 := 2 * n - 1
  let q1 : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  let G : Vec m1 → ℤ := fun a => W f (e_lin (a, 1)) - 8 * sgn (q1 a)
  have hG_bd : ∀ a : Vec m1, |G a| ≤ (2 : ℤ) ^ n := by
    intro a
    have hpt := (caseB_mod32_pointwise (by omega) f h8 hbd (e_lin (a, 1))).2 (he_Q a 1)
    have hsM1 : sM n = 1 := by simp [sM, show n ≠ 4 by omega]
    simpa [G, q1, hsM1] using hpt
  have hG_term_nn : ∀ a : Vec m1, 0 ≤ (2 : ℤ) ^ (2 * n) - (G a) ^ 2 := by
    intro a
    have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2n, ← sq_abs (G a)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hG_bd a) 2
    linarith
  -- Base case `j = 5`: `32 ∣ G a` everywhere!
  have h32_G : ∀ a : Vec m1, (2 : ℤ) ^ 5 ∣ G a := by
    intro a
    have hdiv8 := Int.mul_ediv_cancel' (h8 (e_lin (a, 1)))
    have hQ1 : Q_B f (e_lin (a, 1)) = 1 := he_Q a 1
    set k8 := W f (e_lin (a, 1)) / 8
    have hk8_odd : (2 : ℤ) ∣ (k8 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k8 - 1) 2).mp
      push_cast; have : (k8 : ZMod 2) = 1 := hQ1; rw [this]; decide
    set b := (k8 - 1) / 2
    have hb_eq : k8 = 2 * b + 1 := by have := Int.mul_ediv_cancel' hk8_odd; linarith
    have hW_eq : W f (e_lin (a, 1)) = 16 * b + 8 := by linarith
    have hq1_eq : q1 a = (b : ZMod 2) := by
      simp only [q1, R3_B, hQ1, ZMod.val_one, Nat.cast_one]; rfl
    rw [show G a = 16 * b + 8 - 8 * sgn (b : ZMod 2) by rw [← hW_eq, ← hq1_eq]]
    rcases zmod2_cases (b : ZMod 2) with hb0 | hb1
    · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb0 with ⟨t, ht⟩
      rw [hb0, sgn_zero, ht]; exact ⟨t, by ring⟩
    · have h2b : (2 : ℤ) ∣ (b - 1) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 1) 2).mp
        push_cast; rw [hb1]; decide
      rcases h2b with ⟨t, ht⟩
      rw [hb1, sgn_one]; exact ⟨t + 1, by linarith⟩
  -- Inductive step: for `5 ≤ j ≤ n - 1`, `2^j ∣ G` implies `2^(j + 1) ∣ G`!
  have hind : ∀ j : ℕ, 5 ≤ j → j ≤ n → ∀ a : Vec m1, (2 : ℤ) ^ j ∣ G a := by
    intro j hj5 hjn
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases hj'4 : j' = 4
      · subst hj'4; exact h32_G
      · have hj'5 : 5 ≤ j' := by omega
        have hj'lt : j' ≤ n - 1 := by omega
        have hdiv_j' : ∀ a : Vec m1, (2 : ℤ) ^ j' ∣ G a := ih hj'5 (by omega)
        let mj : Vec m1 → ZMod 2 := fun a => ((G a / (2 : ℤ) ^ j' : ℤ) : ZMod 2)
        have heven_mj : EvenOnFlats (2 * j' - 5) mj := by
          intro a₀ L hL
          have hdvd := shifted_flat_sum_dvd hj'5 (by omega) f e_lin q1 hq1_quad a₀ L hL
          have hmul : ∀ u : Vec (2 * j' - 5),
              (2 : ℤ) ^ j' * (G (a₀ + L u) / (2 : ℤ) ^ j') = G (a₀ + L u) :=
            fun u => Int.mul_ediv_cancel' (hdiv_j' (a₀ + L u))
          have h2dvd : (2 : ℤ) ∣ ∑ u : Vec (2 * j' - 5), (G (a₀ + L u) / (2 : ℤ) ^ j') := by
            rcases hdvd with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have hfac : (2 : ℤ) ^ j' * ∑ u : Vec (2 * j' - 5), (G (a₀ + L u) / (2 : ℤ) ^ j') =
                ∑ u : Vec (2 * j' - 5), G (a₀ + L u) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hmul u
            have hpow : (2 : ℤ) ^ (j' + 1) = (2 : ℤ) ^ j' * 2 := pow_succ 2 j'
            have hpos : (0 : ℤ) < (2 : ℤ) ^ j' := by positivity
            change ∑ u : Vec (2 * j' - 5), G (a₀ + L u) = (2 : ℤ) ^ (j' + 1) * t at ht
            rw [ht, hpow] at hfac
            nlinarith
          simp only [mj, ← Int.cast_sum]
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact_mod_cast h2dvd
        -- Show `mj ≡ 0` by contradiction against `hS_lt96`!
        have hmj_zero : ∀ a : Vec m1, mj a = 0 := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨a₁, ha₁⟩
          have ha₁_one : mj a₁ = 1 := by
            rcases zmod2_cases (mj a₁) with h | h
            · exact absurd h ha₁
            · exact h
          have hwt_mj : 2 ^ (m1 - (2 * j' - 5) + 1) ≤ wt mj :=
            wt_ge_of_even_on_flats m1 (2 * j' - 5) (by omega) (by omega) mj heven_mj ⟨a₁, ha₁_one⟩
          -- For every `a` with `mj a = 1`, `|G a| ≤ 2^n - 2^j'`!
          have hbd_odd : ∀ a : Vec m1, mj a = 1 → |G a| ≤ (2 : ℤ) ^ n - (2 : ℤ) ^ j' := by
            intro a ha
            have hmul := Int.mul_ediv_cancel' (hdiv_j' a)
            set q := G a / (2 : ℤ) ^ j'
            have hq_odd : ¬ (2 : ℤ) ∣ q := by
              intro h2; have : mj a = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mpr h2
              rw [this] at ha; exact absurd ha (by decide)
            have h2n_eq : (2 : ℤ) ^ n = (2 : ℤ) ^ j' * (2 : ℤ) ^ (n - j') := by
              rw [← pow_add]; congr 1; omega
            have hposj : (0 : ℤ) < (2 : ℤ) ^ j' := by positivity
            have hq_le : |q| ≤ (2 : ℤ) ^ (n - j') := by
              have h1 := hG_bd a
              rw [← hmul, h2n_eq, abs_mul, abs_of_pos hposj] at h1
              nlinarith
            have hq_ne : |q| ≠ (2 : ℤ) ^ (n - j') := by
              intro heq; apply hq_odd
              have h2abs : (2 : ℤ) ∣ |q| := by rw [heq]; exact dvd_pow_self 2 (by omega)
              rcases abs_cases q with ⟨h, _⟩ | ⟨h, _⟩
              · rwa [← h]
              · exact dvd_neg.mp (by rwa [← h])
            have hq_str : |q| ≤ (2 : ℤ) ^ (n - j') - 1 := by omega
            calc |G a| = |(2 : ℤ) ^ j' * q| := by rw [hmul]
              _ = (2 : ℤ) ^ j' * |q| := by rw [abs_mul, abs_of_pos hposj]
              _ ≤ (2 : ℤ) ^ j' * ((2 : ℤ) ^ (n - j') - 1) := by nlinarith
              _ = (2 : ℤ) ^ n - (2 : ℤ) ^ j' := by rw [mul_sub, mul_one, ← h2n_eq]
          -- Sum deficit over `{mj = 1}` gives `S ≥ 96 * 2^(2n)`!
          let T := Finset.univ.filter (fun a : Vec m1 => mj a = 1)
          have hS_lb1 :
              (wt mj : ℤ) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) ≤
              ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (G a) ^ 2) := by
            have hsub := Finset.sum_le_univ_sum_of_nonneg (s := T) hG_term_nn
            have hT_lb :
                (wt mj : ℤ) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) ≤
                ∑ a ∈ T, ((2 : ℤ) ^ (2 * n) - (G a) ^ 2) := by
              calc (wt mj : ℤ) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j'))
                  = ∑ _a ∈ T, ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) := by
                    rw [Finset.sum_const, nsmul_eq_mul, wt]
                _ ≤ ∑ a ∈ T, ((2 : ℤ) ^ (2 * n) - (G a) ^ 2) := by
                    refine Finset.sum_le_sum fun a ha => ?_
                    have h1 := hbd_odd a (Finset.mem_filter.mp ha).2
                    have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
                    rw [h2n, ← sq_abs (G a)]
                    have hsq : |G a| ^ 2 ≤ ((2 : ℤ) ^ n - (2 : ℤ) ^ j') ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) h1 2
                    have hexp : ((2 : ℤ) ^ n - (2 : ℤ) ^ j') ^ 2 =
                        ((2 : ℤ) ^ n) ^ 2 - (2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j') := by ring
                    linarith
            linarith
          have hwt_int : (2 : ℤ) ^ (2 * n - 2 * j' + 5) ≤ (wt mj : ℤ) := by
            have heq : m1 - (2 * j' - 5) + 1 = 2 * n - 2 * j' + 5 := by omega
            rw [heq] at hwt_mj; exact_mod_cast hwt_mj
          have h2j_le : (2 : ℤ) ^ j' ≤ (2 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by decide) hj'lt
          have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
          have hbrack : 3 * (2 : ℤ) ^ (n - 1) ≤ 2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j' := by linarith
          have h96 : 96 * (2 : ℤ) ^ (2 * n) ≤
              (2 : ℤ) ^ (2 * n - 2 * j' + 5) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) := by
            have hstep1 :
                (2 : ℤ) ^ (2 * n - 2 * j' + 5) * ((2 : ℤ) ^ j' * (3 * (2 : ℤ) ^ (n - 1))) ≤
                (2 : ℤ) ^ (2 * n - 2 * j' + 5) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbrack (by positivity)) (by positivity)
            have hpow_comb :
                (2 : ℤ) ^ (2 * n - 2 * j' + 5) * ((2 : ℤ) ^ j' * (3 * (2 : ℤ) ^ (n - 1))) =
                3 * (2 : ℤ) ^ (n - j' + 4) * (2 : ℤ) ^ (2 * n) := by
              have h1 : (2 : ℤ) ^ (2 * n - 2 * j' + 5) * (2 : ℤ) ^ j' * (2 : ℤ) ^ (n - 1) =
                  (2 : ℤ) ^ (n - j' + 4) * (2 : ℤ) ^ (2 * n) := by
                rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
              linarith
            have h32_le : (32 : ℤ) ≤ (2 : ℤ) ^ (n - j' + 4) := by
              calc (32 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
                _ ≤ (2 : ℤ) ^ (n - j' + 4) := pow_le_pow_right₀ (by decide) (by omega)
            have hposN : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by positivity
            nlinarith
          have hmul_wt :
              (2 : ℤ) ^ (2 * n - 2 * j' + 5) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) ≤
              (wt mj : ℤ) * ((2 : ℤ) ^ j' * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j')) :=
            mul_le_mul_of_nonneg_right hwt_int (mul_nonneg (by positivity) (by linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ (n - 1) by positivity]))
          linarith
        -- Hence `2 ∣ G a / 2^j'`, so `2^(j' + 1) ∣ G a`!
        intro a
        have h2q : (2 : ℤ) ∣ (G a / (2 : ℤ) ^ j') :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hmj_zero a)
        rcases h2q with ⟨t, ht⟩
        have hmul := Int.mul_ediv_cancel' (hdiv_j' a)
        refine ⟨t, ?_⟩
        rw [pow_succ, ← hmul, ht]; ring
  have h2n_G : ∀ a : Vec m1, (2 : ℤ) ^ n ∣ G a := hind n (by omega) le_rfl
  refine ⟨h2n_G, fun hS_lt48 => ?_⟩
  let Z1 : Vec m1 → ZMod 2 := fun a => if G a = 0 then 1 else 0
  -- Exact identity `S = 2^(2n) * wt Z1`!
  have hS_eq_wt : ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (G a) ^ 2) = (2 : ℤ) ^ (2 * n) * (wt Z1 : ℤ) := by
    have hpt : ∀ a : Vec m1, (2 : ℤ) ^ (2 * n) - (G a) ^ 2 =
        if Z1 a = 1 then (2 : ℤ) ^ (2 * n) else 0 := by
      intro a
      rcases h2n_G a with ⟨q, hq⟩
      have hbd := hG_bd a
      have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      rw [hq, abs_mul, abs_of_pos hpos] at hbd
      have hqle : |q| ≤ 1 := by nlinarith
      have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hqle; omega
      have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      rcases hq_cases with rfl | rfl | rfl
      · simp [Z1, hq, h2n]
      · simp [Z1, hq]
      · simp [Z1, hq, h2n]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, wt]
  -- Show `EvenOnFlats (2 * n - 5) Z1` using `shifted_flat_sum_dvd` at `j = n`!
  have heven_Z1 : EvenOnFlats (2 * n - 5) Z1 := by
    intro a₀ L hL
    have hdvd := shifted_flat_sum_dvd (by omega : 5 ≤ n) le_rfl f e_lin q1 hq1_quad a₀ L hL
    let s : Vec m1 → ℤ := fun a => G a / (2 : ℤ) ^ n
    have hs_mul : ∀ a : Vec m1, (2 : ℤ) ^ n * s a = G a := fun a => Int.mul_ediv_cancel' (h2n_G a)
    have hs_mod2 : ∀ a : Vec m1, (s a : ZMod 2) = 1 + Z1 a := by
      intro a
      rcases h2n_G a with ⟨q, hq⟩
      have hbd := hG_bd a
      have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      rw [hq, abs_mul, abs_of_pos hpos] at hbd
      have hqle : |q| ≤ 1 := by nlinarith
      have hsq : s a = q := by have := hs_mul a; rw [hq] at this; nlinarith
      have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hqle; omega
      rcases hq_cases with rfl | rfl | rfl
      · simp [hsq, Z1, hq]
      · simp [hsq, Z1, hq]; decide
      · simp [hsq, Z1, hq]
    have h2sum : (2 : ℤ) ∣ ∑ u : Vec (2 * n - 5), s (a₀ + L u) := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hfac : (2 : ℤ) ^ n * ∑ u : Vec (2 * n - 5), s (a₀ + L u) =
          ∑ u : Vec (2 * n - 5), G (a₀ + L u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => hs_mul _
      have hpow : (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ n * 2 := pow_succ 2 n
      have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
      change ∑ u : Vec (2 * n - 5), G (a₀ + L u) = (2 : ℤ) ^ (n + 1) * t at ht
      rw [ht, hpow] at hfac
      nlinarith
    have hs0 : ((∑ u : Vec (2 * n - 5), s (a₀ + L u) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2sum
    rw [Int.cast_sum] at hs0
    simp_rw [hs_mod2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one] at hs0
    have h2pow : ((2 ^ (2 * n - 5) : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
    simpa [h2pow] using hs0
  -- Apply Kasami–Tokura `wt_gap_of_even_on_flats` + `wt_min_is_flat_of_even_on_flats`!
  by_cases hZ1_zero : ∀ a : Vec m1, Z1 a = 0
  · left; exact hZ1_zero
  · right
    push Not at hZ1_zero
    rcases hZ1_zero with ⟨a₁, ha₁⟩
    have ha₁_one : Z1 a₁ = 1 := by
      rcases zmod2_cases (Z1 a₁) with h | h
      · exact absurd h ha₁
      · exact h
    have hgap := wt_gap_of_even_on_flats m1 (2 * n - 5) (by omega) (by omega) Z1 heven_Z1 ⟨a₁, ha₁_one⟩
    have hsub1 : m1 - (2 * n - 5) + 1 = 5 := by omega
    have hsub0 : m1 - (2 * n - 5) = 4 := by omega
    rw [hsub1, hsub0] at hgap
    norm_num at hgap
    have hwt_lt48 : wt Z1 < 48 := by
      rw [hS_eq_wt] at hS_lt48
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
      have hlt : (wt Z1 : ℤ) < 48 := by nlinarith
      exact_mod_cast hlt
    rcases hgap with hwt32 | hwt48
    · have hflat := wt_min_is_flat_of_even_on_flats m1 (2 * n - 5) (by omega) (by omega) Z1 heven_Z1
        (by rw [hsub1]; exact hwt32)
      rw [hsub1] at hflat
      exact ⟨hwt32, hflat⟩
    · omega

end NLB12Degree7
