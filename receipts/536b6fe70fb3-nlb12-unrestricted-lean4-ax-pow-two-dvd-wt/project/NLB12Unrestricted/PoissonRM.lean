import E9Elimination.Walsh

/-!
# Flat-Parity Reed–Muller Bound, Subspace Poisson Summation, and Universal Deficit Theorems (Theorem 2)

This module proves:
1. `wt_ge_of_even_on_flats`: Completely elementary 10-line induction proof of the flat-parity
   Reed–Muller minimum-weight theorem: if `h : Vec m → ZMod 2` is nonzero and sums to `0` on
   every `d`-dimensional affine flat (`1 ≤ d ≤ m`), then `2 ^ (m - d + 1) ≤ wt h`.
2. `walsh_sum_over_flat`: Exact Poisson summation identity over any `d`-dimensional affine flat.
3. `div_walsh_deficit_bound`: Unified master theorem: if `F : Vec m → ℤ` (`2 ≤ n ≤ m`) satisfies
   `F 0 = 0`, `∀ a, |F a| ≤ 2^n`, `∀ a, 2 ∣ F a`, and `∀ y, 2^(m+1) ∣ walsh F y`, then
   - always `2^(m - n + 1) * 2^(2*n) ≤ ∑ a, (2^(2*n) - (F a)^2)`, and
   - if `¬ ∀ a, 2^n ∣ F a`, then `2^(2*n) + 3 * 2^(m - n) * 2^(2*n) ≤ ∑ a, (2^(2*n) - (F a)^2)`.
4. **Theorem 2A (`ternary_half_spectrum_deficit`)**: For EVERY `n ≥ 2` and EVERY ternary function
   `u : Vec (2*n - 1) → {-1, 0, +1}` with `walsh u 0 = 0` and `∀ a, |walsh u a| ≤ 2^(n-1)`,
   the support deficit `k = 2^(2*n - 2) - |supp(u)|` satisfies `k ≥ 2^(n - 1)` (sharp: attained by
   Dobbertin's functions at `2n = 8, 10`), and if `¬ ∀ a, 2^(n-1) ∣ walsh u a` then `k ≥ 3 * 2^(n - 2) + 1`.
5. **Theorem 2B (`caseB_subspace_deficit`)**: For EVERY `n ≥ 2`, `1 ≤ r ≤ n`, balanced
   `f : Vec (2*n) → ZMod 2`, and injective linear embedding `L : Vec (2*n - r) →ₗ Vec (2*n)`
   on whose image `|W f| ≤ 2^n`, we have
   `2^(n - r + 1) * 2^(2*n) ≤ ∑ u, (2^(2*n) - (W f (L u))^2)`.
-/

open Finset BigOperators
open E9Elimination

namespace NLB12Unrestricted

/-! ### Part 1: Flat-Parity Reed–Muller Minimum-Weight Theorem -/

/-- `h : Vec m → ZMod 2` has even weight on every `d`-dimensional affine flat. -/
def EvenOnFlats {m : ℕ} (d : ℕ) (h : Vec m → ZMod 2) : Prop :=
  ∀ (a₀ : Vec m) (L : Vec d →ₗ[ZMod 2] Vec m), Function.Injective L →
    (∑ u : Vec d, h (a₀ + L u)) = 0

/-- Helper: split `Vec (m + 1)` via last coordinate (`snocEquiv`-style). -/
private def splitLastEquiv (m : ℕ) : (Vec m × ZMod 2) ≃ₗ[ZMod 2] Vec (m + 1) where
  toFun p i := if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2
  invFun v := (fun i => v ⟨i.1, by omega⟩, v ⟨m, by omega⟩)
  left_inv p := by
    rcases p with ⟨u, b⟩
    apply Prod.ext
    · ext i; simp [i.2]
    · simp
  right_inv v := by
    ext i
    by_cases h : i.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  map_add' p q := by ext i; by_cases h : i.1 < m <;> simp [h]
  map_smul' c p := by ext i; by_cases h : i.1 < m <;> simp [h]

private lemma wt_splitLast {m : ℕ} (h : Vec (m + 1) → ZMod 2) :
    wt h = wt (fun y => h (splitLastEquiv m (y, 0))) + wt (fun y => h (splitLastEquiv m (y, 1))) := by
  have hcast : (wt h : ℤ) =
      (wt (fun y => h (splitLastEquiv m (y, 0))) : ℤ) +
      (wt (fun y => h (splitLastEquiv m (y, 1))) : ℤ) := by
    have hsum : ∀ {k : ℕ} (g : Vec k → ZMod 2),
        (wt g : ℤ) = ∑ x : Vec k, if g x = 1 then (1 : ℤ) else 0 := fun g => by
      simp [wt, Finset.sum_boole]
    rw [hsum, hsum, hsum]
    rw [← Equiv.sum_comp (splitLastEquiv m).toEquiv, Fintype.sum_prod_type]
    simp_rw [sum_zmod2, Finset.sum_add_distrib]
    rfl
  omega

/-- **Flat-Parity Reed–Muller Minimum-Weight Theorem**:
    Any nonzero `h : Vec m → ZMod 2` summing to `0` on every `d`-dimensional affine flat
    (`1 ≤ d ≤ m`) satisfies `2 ^ (m - d + 1) ≤ wt h`. -/
theorem wt_ge_of_even_on_flats :
    ∀ (m d : ℕ), 1 ≤ d → d ≤ m → ∀ (h : Vec m → ZMod 2),
      EvenOnFlats d h → (∃ x : Vec m, h x = 1) → 2 ^ (m - d + 1) ≤ wt h := by
  intro m
  induction m with
  | zero =>
    intro d hd hdm; omega
  | succ m' ih =>
    intro d hd hdm h heven ⟨x₀, hx₀⟩
    by_cases hd1 : d = 1
    · -- `d = 1`: every pair `{x₀, x}` has even sum, so `h ≡ 1` and `wt h = 2^(m' + 1)`!
      subst hd1
      have hall : ∀ x : Vec (m' + 1), h x = 1 := by
        intro x
        by_cases hxx : x = x₀
        · rw [hxx]; exact hx₀
        · let L : Vec 1 →ₗ[ZMod 2] Vec (m' + 1) :=
            { toFun := fun u => (u 0) • (x + x₀)
              map_add' := fun u v => by simp only [Pi.add_apply, add_smul, smul_add]; abel
              map_smul' := fun c u => by simp [mul_smul] }
          have hL_inj : Function.Injective L := by
            rw [injective_iff_map_eq_zero]
            intro u hu
            ext i
            have hi0 : i = 0 := Fin.eq_zero i
            subst hi0
            rcases zmod2_cases (u 0) with h0 | h1
            · exact h0
            · exfalso
              have hxne : x + x₀ ≠ 0 := by
                intro hsum
                apply hxx
                calc x = x + (x₀ + x₀) := by rw [vec_add_self, add_zero]
                  _ = (x + x₀) + x₀ := by rw [add_assoc]
                  _ = x₀ := by rw [hsum, zero_add]
              simp only [L, LinearMap.coe_mk, AddHom.coe_mk, h1, one_smul] at hu
              exact hxne hu
          have hpair := heven x₀ L hL_inj
          have hvec1 : (Finset.univ : Finset (Vec 1)) = {0, fun _ => 1} := by
            ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            rcases zmod2_cases (u 0) with h0 | h1
            · left; ext i; rw [Fin.eq_zero i]; exact h0
            · right; ext i; rw [Fin.eq_zero i]; exact h1
          have hne01 : (0 : Vec 1) ≠ (fun _ => 1) := by
            intro h01; have := congrFun h01 0; exact absurd this (by decide)
          rw [hvec1, Finset.sum_pair hne01] at hpair
          have hL0 : L 0 = 0 := map_zero L
          have hL1 : L (fun _ => 1) = x + x₀ := by simp [L]
          rw [hL0, hL1, add_zero] at hpair
          have hcancel : x₀ + (x + x₀) = x := by
            calc x₀ + (x + x₀) = x + (x₀ + x₀) := by abel
              _ = x := by rw [vec_add_self, add_zero]
          rw [hcancel, hx₀] at hpair
          rcases zmod2_cases (h x) with hx0 | hx1
          · rw [hx0] at hpair; exact absurd hpair (by decide)
          · exact hx1
      have hwt : wt h = 2 ^ (m' + 1) := by
        simp [wt, hall]
      rw [hwt]; simp
    · by_cases hdm_eq : d = m' + 1
      · -- `d = m' + 1`: `∑ x, h x = 0` in `ZMod 2`, so `wt h` is even and positive, hence `≥ 2`!
        subst hdm_eq
        have htot := heven 0 LinearMap.id Function.injective_id
        simp only [zero_add, LinearMap.id_apply] at htot
        have hwt_mod2 : ((wt h : ℕ) : ZMod 2) = 0 := by
          have hval : ∀ x : Vec (m' + 1), h x = if h x = 1 then (1 : ZMod 2) else 0 := by
            intro x
            rcases zmod2_cases (h x) with hx0 | hx1
            · rw [hx0]; decide
            · rw [hx1]; rfl
          rw [← htot]
          simp only [wt]
          rw [← Finset.sum_boole]
          exact Finset.sum_congr rfl fun x _ => (hval x).symm
        have hdvd2 : 2 ∣ wt h := (ZMod.natCast_eq_zero_iff (wt h) 2).mp hwt_mod2
        have hpos : 1 ≤ wt h := Finset.one_le_card.mpr ⟨x₀, by simp [hx₀]⟩
        rcases hdvd2 with ⟨k, hk⟩
        have hsub : m' + 1 - (m' + 1) + 1 = 1 := by omega
        rw [hsub]; norm_num; omega
      · -- Inductive case: `2 ≤ d ≤ m'`. Split along the last coordinate!
        have hd_ge2 : 2 ≤ d := by omega
        have hd_le_m' : d ≤ m' := by omega
        let h0 : Vec m' → ZMod 2 := fun y => h (splitLastEquiv m' (y, 0))
        let h1 : Vec m' → ZMod 2 := fun y => h (splitLastEquiv m' (y, 1))
        have hwt_sum : wt h = wt h0 + wt h1 := wt_splitLast h
        have heven_slice : ∀ b : ZMod 2, EvenOnFlats d (fun y => h (splitLastEquiv m' (y, b))) := by
          intro b a₀ L hL
          let L' : Vec d →ₗ[ZMod 2] Vec (m' + 1) :=
            (splitLastEquiv m').toLinearMap.comp
              ((LinearMap.inl (ZMod 2) (Vec m') (ZMod 2)).comp L)
          have hL'_inj : Function.Injective L' := by
            intro u v huv
            have h1 := (splitLastEquiv m').injective huv
            exact hL (congrArg Prod.fst h1)
          have hres := heven (splitLastEquiv m' (a₀, b)) L' hL'_inj
          refine Eq.trans ?_ hres
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only
          congr 1
          simp only [L', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
            LinearMap.inl_apply, ← map_add]
          simp
        by_cases hex0 : ∃ y : Vec m', h0 y = 1
        · by_cases hex1 : ∃ y : Vec m', h1 y = 1
          · -- Both slices nonzero: apply IH at `(m', d)` to each!
            have hb0 := ih d hd hd_le_m' h0 (heven_slice 0) hex0
            have hb1 := ih d hd hd_le_m' h1 (heven_slice 1) hex1
            have hexp : m' + 1 - d + 1 = (m' - d + 1) + 1 := by omega
            rw [hexp, pow_succ, hwt_sum]; omega
          · -- `h1 ≡ 0`: show `EvenOnFlats (d - 1) h0` and apply IH at `(m', d - 1)`!
            push Not at hex1
            have hh1_0 : ∀ y : Vec m', h1 y = 0 := fun y => by
              rcases zmod2_cases (h1 y) with h' | h'
              · exact h'
              · exact absurd h' (hex1 y)
            have heven0 : EvenOnFlats (d - 1) h0 := by
              intro a₀ L hL
              let eCast : Vec d ≃ₗ[ZMod 2] Vec ((d - 1) + 1) :=
                LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (by omega))
              let eD : Vec d ≃ₗ[ZMod 2] (Vec (d - 1) × ZMod 2) :=
                eCast.trans (splitLastEquiv (d - 1)).symm
              let L' : Vec d →ₗ[ZMod 2] Vec (m' + 1) :=
                { toFun := fun u => splitLastEquiv m' (L (eD u).1, (eD u).2)
                  map_add' := fun u v => by
                    rw [← map_add]; congr 1; ext <;> simp [map_add]
                  map_smul' := fun c u => by
                    rw [← map_smul]; congr 1; ext <;> simp [map_smul] }
              have hL'_inj : Function.Injective L' := by
                intro u v huv
                have hpair := (splitLastEquiv m').injective huv
                apply eD.injective
                apply Prod.ext
                · exact hL (congrArg Prod.fst hpair)
                · exact (Prod.mk.inj hpair).2
              have htot := heven (splitLastEquiv m' (a₀, 0)) L' hL'_inj
              rw [← Equiv.sum_comp eD.symm.toEquiv, Fintype.sum_prod_type] at htot
              simp_rw [sum_zmod2] at htot
              have hterm : ∀ u : Vec (d - 1),
                  h (splitLastEquiv m' (a₀, 0) + L' (eD.symm (u, 0))) +
                  h (splitLastEquiv m' (a₀, 0) + L' (eD.symm (u, 1))) = h0 (a₀ + L u) := by
                intro u
                have he0 : eD (eD.symm (u, 0)) = (u, 0) := eD.apply_symm_apply (u, 0)
                have he1 : eD (eD.symm (u, 1)) = (u, 1) := eD.apply_symm_apply (u, 1)
                have hadd0 : splitLastEquiv m' (a₀, 0) + L' (eD.symm (u, 0)) =
                    splitLastEquiv m' (a₀ + L u, 0) := by
                  simp only [L', LinearMap.coe_mk, AddHom.coe_mk, he0, ← map_add]; simp
                have hadd1 : splitLastEquiv m' (a₀, 0) + L' (eD.symm (u, 1)) =
                    splitLastEquiv m' (a₀ + L u, 1) := by
                  simp only [L', LinearMap.coe_mk, AddHom.coe_mk, he1, ← map_add]; simp
                rw [hadd0, hadd1]
                change h0 (a₀ + L u) + h1 (a₀ + L u) = h0 (a₀ + L u)
                rw [hh1_0, add_zero]
              rw [← htot]
              exact Finset.sum_congr rfl fun u _ => (hterm u).symm
            have hb0 := ih (d - 1) (by omega) (by omega) h0 heven0 hex0
            have hexp : m' + 1 - d + 1 = m' - (d - 1) + 1 := by omega
            rw [hexp, hwt_sum]; omega
        · -- `h0 ≡ 0`, so `h1` must be nonzero! Symmetric argument shifting by `splitLastEquiv m' (a₀, 1)`!
          push Not at hex0
          have hh0_0 : ∀ y : Vec m', h0 y = 0 := fun y => by
            rcases zmod2_cases (h0 y) with h' | h'
            · exact h'
            · exact absurd h' (hex0 y)
          have hex1 : ∃ y : Vec m', h1 y = 1 := by
            rcases hp : (splitLastEquiv m').symm x₀ with ⟨y₀, b₀⟩
            have hx0_eq : x₀ = splitLastEquiv m' (y₀, b₀) := by
              rw [← hp, LinearEquiv.apply_symm_apply]
            rcases zmod2_cases b₀ with rfl | rfl
            · exfalso
              have : h0 y₀ = 1 := by simpa [h0, hx0_eq] using hx₀
              rw [hh0_0 y₀] at this; exact absurd this (by decide)
            · exact ⟨y₀, by simpa [h1, hx0_eq] using hx₀⟩
          have heven1 : EvenOnFlats (d - 1) h1 := by
            intro a₀ L hL
            let eCast : Vec d ≃ₗ[ZMod 2] Vec ((d - 1) + 1) :=
              LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (by omega))
            let eD : Vec d ≃ₗ[ZMod 2] (Vec (d - 1) × ZMod 2) :=
              eCast.trans (splitLastEquiv (d - 1)).symm
            let L' : Vec d →ₗ[ZMod 2] Vec (m' + 1) :=
              { toFun := fun u => splitLastEquiv m' (L (eD u).1, (eD u).2)
                map_add' := fun u v => by
                  rw [← map_add]; congr 1; ext <;> simp [map_add]
                map_smul' := fun c u => by
                  rw [← map_smul]; congr 1; ext <;> simp [map_smul] }
            have hL'_inj : Function.Injective L' := by
              intro u v huv
              have hpair := (splitLastEquiv m').injective huv
              apply eD.injective
              apply Prod.ext
              · exact hL (congrArg Prod.fst hpair)
              · exact (Prod.mk.inj hpair).2
            have htot := heven (splitLastEquiv m' (a₀, 1)) L' hL'_inj
            rw [← Equiv.sum_comp eD.symm.toEquiv, Fintype.sum_prod_type] at htot
            simp_rw [sum_zmod2] at htot
            have hterm : ∀ u : Vec (d - 1),
                h (splitLastEquiv m' (a₀, 1) + L' (eD.symm (u, 0))) +
                h (splitLastEquiv m' (a₀, 1) + L' (eD.symm (u, 1))) = h1 (a₀ + L u) := by
              intro u
              have he0 : eD (eD.symm (u, 0)) = (u, 0) := eD.apply_symm_apply (u, 0)
              have he1 : eD (eD.symm (u, 1)) = (u, 1) := eD.apply_symm_apply (u, 1)
              have hadd0 : splitLastEquiv m' (a₀, 1) + L' (eD.symm (u, 0)) =
                  splitLastEquiv m' (a₀ + L u, 1) := by
                simp only [L', LinearMap.coe_mk, AddHom.coe_mk, he0, ← map_add]; simp
              have hadd1 : splitLastEquiv m' (a₀, 1) + L' (eD.symm (u, 1)) =
                  splitLastEquiv m' (a₀ + L u, 0) := by
                simp only [L', LinearMap.coe_mk, AddHom.coe_mk, he1, ← map_add]
                congr 1
              rw [hadd0, hadd1]
              change h1 (a₀ + L u) + h0 (a₀ + L u) = h1 (a₀ + L u)
              rw [hh0_0, add_zero]
            rw [← htot]
            exact Finset.sum_congr rfl fun u _ => (hterm u).symm
          have hb1 := ih (d - 1) (by omega) (by omega) h1 heven1 hex1
          have hexp : m' + 1 - d + 1 = m' - (d - 1) + 1 := by omega
          rw [hexp, hwt_sum]; omega

/-! ### Part 2: Exact Subspace Poisson Summation -/

/-- Dual annihilator of a linear map `L : Vec d →ₗ[ZMod 2] Vec m`:
    vectors `y : Vec m` orthogonal to `range L`. -/
def annihilator {m d : ℕ} (L : Vec d →ₗ[ZMod 2] Vec m) : Submodule (ZMod 2) (Vec m) :=
  LinearMap.ker (
    { toFun := fun y u => dotProduct y (L u)
      map_add' := fun y₁ y₂ => by ext u; simp [add_dotProduct]
      map_smul' := fun c y => by ext u; simp [smul_dotProduct] } : Vec m →ₗ[ZMod 2] (Vec d → ZMod 2))

/-- Clean coordinate form of the annihilator: `y ∈ annihilator L ↔ ∀ u, dotProduct y (L u) = 0`. -/
lemma mem_annihilator_iff {m d : ℕ} (L : Vec d →ₗ[ZMod 2] Vec m) (y : Vec m) :
    y ∈ annihilator L ↔ ∀ u : Vec d, dotProduct y (L u) = 0 := by
  simp [annihilator, funext_iff]

/-- Decidability of membership in `annihilator L` over the finite space `Vec d`. -/
instance instDecidableMemAnnihilator {m d : ℕ} (L : Vec d →ₗ[ZMod 2] Vec m) :
    DecidablePred (· ∈ annihilator L) :=
  fun y => decidable_of_iff (∀ u : Vec d, dotProduct y (L u) = 0) (mem_annihilator_iff L y).symm

/-- Exact Poisson summation over an injective `d`-dimensional affine flat `a₀ + L(Vec d)` in `Vec m`:
    `2^(m - d) * ∑ u, F (a₀ + L u) = ∑ y ∈ annihilator L, sgn (y · a₀) * walsh F y`. -/
theorem walsh_sum_over_flat {m d : ℕ} (hdm : d ≤ m) (F : Vec m → ℤ) (a₀ : Vec m)
    (L : Vec d →ₗ[ZMod 2] Vec m) (hL : Function.Injective L) :
    (2 : ℤ) ^ (m - d) * (∑ u : Vec d, F (a₀ + L u)) =
      ∑ y ∈ (Finset.univ.filter (fun y : Vec m => y ∈ annihilator L)),
        sgn (dotProduct y a₀) * walsh F y := by
  classical
  -- Construct a linear equivalence `e : (Vec d × Vec (m - d)) ≃ₗ[ZMod 2] Vec m` extending `L`!
  let R : Submodule (ZMod 2) (Vec m) := LinearMap.range L
  have hdimR : Module.finrank (ZMod 2) R = d := by
    rw [LinearMap.finrank_range_of_inj hL]; simp [Vec]
  rcases Submodule.exists_isCompl R with ⟨C, hC⟩
  have hdimC : Module.finrank (ZMod 2) C = m - d := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hC
    have htot : Module.finrank (ZMod 2) (Vec m) = m := by simp [Vec]
    omega
  let eC : Vec (m - d) ≃ₗ[ZMod 2] C :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hdimC])
  let eMap : (Vec d × Vec (m - d)) →ₗ[ZMod 2] Vec m :=
    { toFun := fun p => L p.1 + (eC p.2 : Vec m)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, smul_add,
          RingHom.id_apply] }
  have heMap_inj : Function.Injective eMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h0
    have h0' : L u + (eC v : Vec m) = 0 := h0
    have hmem : L u ∈ R ⊓ C := by
      refine ⟨⟨u, rfl⟩, ?_⟩
      have heq : L u = (eC v : Vec m) := by
        calc L u = L u + ((eC v : Vec m) + (eC v : Vec m)) := by rw [vec_add_self, add_zero]
          _ = (L u + (eC v : Vec m)) + (eC v : Vec m) := by abel
          _ = (eC v : Vec m) := by rw [h0', zero_add]
      rw [heq]; exact (eC v).2
    rw [hC.inf_eq_bot] at hmem
    have hLu0 : L u = 0 := by simpa using hmem
    have hu0 : u = 0 := hL (by rw [hLu0, map_zero])
    have heCv0 : (eC v : Vec m) = 0 := by simpa [eMap, hLu0] using h0
    have hv0 : v = 0 := eC.injective (by apply Subtype.ext; simpa using heCv0)
    ext
    · exact congrFun hu0 _
    · exact congrFun hv0 _
  have heMap_bij : Function.Bijective eMap := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨heMap_inj, ?_⟩
    simp only [Fintype.card_prod, card_vec]
    rw [← pow_add, Nat.add_sub_of_le hdm]
  let e : (Vec d × Vec (m - d)) ≃ₗ[ZMod 2] Vec m := LinearEquiv.ofBijective eMap heMap_bij
  -- Dual adjoint map `adj : Vec m ≃ₗ[ZMod 2] (Vec d × Vec (m - d))`!
  let adj : Vec m →ₗ[ZMod 2] (Vec d × Vec (m - d)) :=
    { toFun := fun y =>
        (fun i => dotProduct y (e (Pi.single i 1, 0)),
         fun j => dotProduct y (e (0, Pi.single j 1)))
      map_add' := fun y₁ y₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c y => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (y : Vec m) (u : Vec d) (v : Vec (m - d)),
      dotProduct y (e (u, v)) = dotProduct (adj y).1 u + dotProduct (adj y).2 v := by
    intro y u v
    have hsplit : (u, v) = (u, 0) + (0, v) := by ext <;> simp
    have h1 : dotProduct y (e (u, 0)) = dotProduct (adj y).1 u := by
      have hu : (u, (0 : Vec (m - d))) = ∑ i : Fin d, u i • (Pi.single i (1 : ZMod 2), (0 : Vec (m - d))) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hu, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct y (e (0, v)) = dotProduct (adj y).2 v := by
      have hv : ((0 : Vec d), v) = ∑ j : Fin (m - d), v j • ((0 : Vec d), Pi.single j (1 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsplit, map_add, dotProduct_add, h1, h2]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro y hy
      ext i
      have hdot : dotProduct y (Pi.single i 1) = 0 := by
        rcases e.surjective (Pi.single i 1) with ⟨⟨u, v⟩, huv⟩
        rw [← huv, hadj_dot, hy]; simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, Nat.add_sub_of_le hdm]
  let eAdj : Vec m ≃ (Vec d × Vec (m - d)) := Equiv.ofBijective adj hadj_bij
  -- `y ∈ annihilator L ↔ (adj y).1 = 0`!
  have hann_iff : ∀ y : Vec m, y ∈ annihilator L ↔ (adj y).1 = 0 := by
    intro y
    rw [mem_annihilator_iff]
    constructor
    · intro h
      ext i
      have he1 : e (Pi.single i 1, 0) = L (Pi.single i 1) := by
        simp [e, eMap]
      simpa [adj, he1] using h (Pi.single i 1)
    · intro h u
      have heu : L u = e (u, 0) := by simp [e, eMap]
      rw [heu, hadj_dot, h, zero_dotProduct, dotProduct_zero, add_zero]
  -- Evaluate the RHS by expanding `walsh F y` and summing over `y` via `eAdj.symm (0, w)`!
  have hrhs :
      (∑ y ∈ Finset.univ.filter (fun y : Vec m => y ∈ annihilator L),
        sgn (dotProduct y a₀) * walsh F y) =
      ∑ w : Vec (m - d), sgn (dotProduct (eAdj.symm (0, w)) a₀) * walsh F (eAdj.symm (0, w)) := by
    refine Finset.sum_bij (fun y _ => (eAdj y).2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h1 : (adj y₁).1 = 0 := (hann_iff y₁).mp (Finset.mem_filter.mp hy₁).2
      have h2 : (adj y₂).1 = 0 := (hann_iff y₂).mp (Finset.mem_filter.mp hy₂).2
      apply eAdj.injective
      ext
      · exact congrFun (h1.trans h2.symm) _
      · exact congrFun hEq _
    · intro w _
      refine ⟨eAdj.symm (0, w), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hann_iff]
        have happ : adj (eAdj.symm (0, w)) = (0, w) := eAdj.apply_symm_apply (0, w)
        exact congrArg Prod.fst happ
      · have happ : eAdj (eAdj.symm (0, w)) = (0, w) := eAdj.apply_symm_apply (0, w)
        exact congrArg Prod.snd happ
    · intro y hy
      have h1 : (adj y).1 = 0 := (hann_iff y).mp (Finset.mem_filter.mp hy).2
      have heq_y : eAdj.symm (0, (eAdj y).2) = y := by
        have hp : ((0 : Vec d), (eAdj y).2) = eAdj y := by
          ext
          · exact congrFun h1.symm _
          · rfl
        rw [hp, Equiv.symm_apply_apply]
      rw [heq_y]
  rw [hrhs]
  -- Now reindex `x = a₀ + e (u, v)` inside `walsh F` and use orthogonality on `w : Vec (m - d)`!
  simp only [walsh, Finset.mul_sum]
  rw [Finset.sum_comm]
  let eShift : (Vec d × Vec (m - d)) ≃ Vec m := e.toEquiv.trans (Equiv.addLeft a₀)
  rw [← Equiv.sum_comp eShift, Fintype.sum_prod_type]
  have hinner : ∀ (u : Vec d) (v : Vec (m - d)),
      (∑ w : Vec (m - d),
        sgn (dotProduct (eAdj.symm (0, w)) a₀) *
          (F (eShift (u, v)) * sgn (dotProduct (eAdj.symm (0, w)) (eShift (u, v))))) =
      F (a₀ + e (u, v)) * if v = 0 then (2 : ℤ) ^ (m - d) else 0 := by
    intro u v
    have hterm : ∀ w : Vec (m - d),
        sgn (dotProduct (eAdj.symm (0, w)) a₀) *
          (F (eShift (u, v)) * sgn (dotProduct (eAdj.symm (0, w)) (eShift (u, v)))) =
        F (a₀ + e (u, v)) * sgn (dotProduct w v) := by
      intro w
      have hsh : eShift (u, v) = a₀ + e (u, v) := rfl
      rw [hsh, dotProduct_add, sgn_add]
      have hdot : dotProduct (eAdj.symm (0, w)) (e (u, v)) = dotProduct w v := by
        rw [hadj_dot]
        have happ : adj (eAdj.symm (0, w)) = (0, w) := eAdj.apply_symm_apply (0, w)
        rw [happ]; simp
      rw [hdot]
      have hsq := sgn_mul_self (dotProduct (eAdj.symm (0, w)) a₀)
      linear_combination (F (a₀ + e (u, v)) * sgn (dotProduct w v)) * hsq
    simp_rw [hterm, ← Finset.mul_sum, sum_sgn_dotProduct]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun u _ => ?_
  have heu : e (u, 0) = L u := by simp [e, eMap]
  rw [heu, mul_comm]

/-! ### Part 3: Unified Master Deficit Theorem (`div_walsh_deficit_bound`) -/

/-- **Unified Poisson–RM Deficit Master Theorem**:
    Suppose `2 ≤ n ≤ m` and `F : Vec m → ℤ` satisfies `F 0 = 0`, `∀ a, |F a| ≤ 2^n`,
    `∀ a, 2 ∣ F a`, and `∀ y, 2^(m + 1) ∣ walsh F y`. Then:
    1. Always `2^(m - n + 1) * 2^(2*n) ≤ ∑ a, (2^(2*n) - (F a)^2)`.
    2. If `¬ ∀ a, 2^n ∣ F a`, then
       `2^(2*n) + 3 * 2^(m - n) * 2^(2*n) ≤ ∑ a, (2^(2*n) - (F a)^2)`. -/
theorem div_walsh_deficit_bound {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (F : Vec m → ℤ) (hF0 : F 0 = 0) (hFbd : ∀ a : Vec m, |F a| ≤ (2 : ℤ) ^ n)
    (hF2 : ∀ a : Vec m, (2 : ℤ) ∣ F a)
    (hWdiv : ∀ y : Vec m, (2 : ℤ) ^ (m + 1) ∣ walsh F y) :
    (2 : ℤ) ^ (m - n + 1) * (2 : ℤ) ^ (2 * n) ≤ ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) ∧
    ((¬ ∀ a : Vec m, (2 : ℤ) ^ n ∣ F a) →
      (2 : ℤ) ^ (2 * n) + 3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) ≤
        ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2)) := by
  classical
  have hterm_nn : ∀ a : Vec m, 0 ≤ (2 : ℤ) ^ (2 * n) - (F a) ^ 2 := by
    intro a
    rw [← sq_abs (F a)]
    have h1 := hFbd a
    have h2 : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2]
    nlinarith [abs_nonneg (F a)]
  by_cases hall : ∀ a : Vec m, (2 : ℤ) ^ n ∣ F a
  · -- Plateaued case (`2^n ∣ F a` everywhere): `F a ∈ {-2^n, 0, +2^n}`, zero set `Z` satisfies `EvenOnFlats n 1_Z`!
    refine ⟨?_, fun hnot => absurd hall hnot⟩
    let Z : Vec m → ZMod 2 := fun a => if F a = 0 then 1 else 0
    have hZ0 : Z 0 = 1 := by simp [Z, hF0]
    have hZ_even : EvenOnFlats n Z := by
      intro a₀ L hL
      have hpoiss := walsh_sum_over_flat hnm F a₀ L hL
      -- RHS is divisible by `2^(m + 1)`!
      have hdvd_rhs : (2 : ℤ) ^ (m + 1) ∣
          (2 : ℤ) ^ (m - n) * (∑ u : Vec n, F (a₀ + L u)) := by
        rw [hpoiss]
        exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (hWdiv y) _
      -- Divide out `2^(m - n) * 2^n = 2^m`, leaving `2 ∣ ∑ u, (F (a₀ + L u) / 2^n)`!
      have hdiv_F : ∀ a : Vec m, (2 : ℤ) ^ n * (F a / (2 : ℤ) ^ n) = F a :=
        fun a => Int.mul_ediv_cancel' (hall a)
      have h2dvd : (2 : ℤ) ∣ ∑ u : Vec n, (F (a₀ + L u) / (2 : ℤ) ^ n) := by
        rcases hdvd_rhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul : (2 : ℤ) ^ (m - n) * (∑ u : Vec n, F (a₀ + L u)) =
            (2 : ℤ) ^ m * (∑ u : Vec n, (F (a₀ + L u) / (2 : ℤ) ^ n)) := by
          have h1 : ∑ u : Vec n, F (a₀ + L u) =
              (2 : ℤ) ^ n * ∑ u : Vec n, (F (a₀ + L u) / (2 : ℤ) ^ n) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => (hdiv_F _).symm
          rw [h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
        rw [hmul, pow_succ] at hq
        have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
        nlinarith
      -- Relate `(F a / 2^n : ZMod 2)` to `1 + Z a`!
      have hmod2 : ∀ a : Vec m, ((F a / (2 : ℤ) ^ n : ℤ) : ZMod 2) = 1 + Z a := by
        intro a
        have hmul := hdiv_F a
        have hbd := hFbd a
        have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
        set q := F a / (2 : ℤ) ^ n
        have hqbd : |q| ≤ 1 := by
          have h1 : |(2 : ℤ) ^ n| * |q| ≤ (2 : ℤ) ^ n := by
            rw [← abs_mul, hmul]; exact hbd
          rw [abs_of_pos hpos] at h1
          nlinarith
        have hqcases : q = -1 ∨ q = 0 ∨ q = 1 := by rw [abs_le] at hqbd; omega
        rcases hqcases with h | h | h
        · have hne : F a ≠ 0 := by rw [← hmul, h]; linarith
          simp [Z, hne, h]
        · have h0 : F a = 0 := by rw [← hmul, h, mul_zero]
          simp [Z, h0, h]; decide
        · have hne : F a ≠ 0 := by rw [← hmul, h]; linarith
          simp [Z, hne, h]
      have hsum_zmod : (∑ u : Vec n, (1 + Z (a₀ + L u))) = (0 : ZMod 2) := by
        simp_rw [← hmod2, ← Int.cast_sum]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast h2dvd
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        mul_one] at hsum_zmod
      have h2n0 : ((2 ^ n : ℕ) : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_pow_self 2 (by omega)
      rw [h2n0, zero_add] at hsum_zmod
      exact hsum_zmod
    have hwtZ : 2 ^ (m - n + 1) ≤ wt Z :=
      wt_ge_of_even_on_flats m n (by omega) hnm Z hZ_even ⟨0, hZ0⟩
    -- Sum `2^(2n) - (F a)^2` over `Z a = 1` (i.e. `F a = 0`)!
    have hle_sum :
        ∑ a ∈ Finset.univ.filter (fun a : Vec m => Z a = 1), ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) ≤
        ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) :=
      Finset.sum_le_univ_sum_of_nonneg hterm_nn
    have hfilt_eq :
        ∑ a ∈ Finset.univ.filter (fun a : Vec m => Z a = 1), ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) =
        (wt Z : ℤ) * (2 : ℤ) ^ (2 * n) := by
      have hcongr : ∑ a ∈ Finset.univ.filter (fun a : Vec m => Z a = 1), ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) =
          ∑ _a ∈ Finset.univ.filter (fun a : Vec m => Z a = 1), (2 : ℤ) ^ (2 * n) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z] at ha
        have hFa0 : F a = 0 := by by_contra hne; simp [hne] at ha
        rw [hFa0]; ring
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, wt]
    have hwtZ_int : (2 : ℤ) ^ (m - n + 1) ≤ (wt Z : ℤ) := by exact_mod_cast hwtZ
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by positivity
    nlinarith
  · -- Non-plateaued case (`∃ a, ¬ 2^n ∣ F a`): find largest `j ∈ [1, n - 1]` with `∀ a, 2^j ∣ F a`!
    -- Equivalently, take the smallest `k ≤ n` with `¬ ∀ a, 2^k ∣ F a` (`k ≥ 2`) and set `j = k - 1`!
    have hex_k : ∃ k : ℕ, ¬ ∀ a : Vec m, (2 : ℤ) ^ k ∣ F a := ⟨n, hall⟩
    let k : ℕ := Nat.find hex_k
    have hk_spec : ¬ ∀ a : Vec m, (2 : ℤ) ^ k ∣ F a := Nat.find_spec hex_k
    have hk_le_n : k ≤ n := Nat.find_min' hex_k hall
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with h0 | h1
      · apply hk_spec; intro a; rw [h0, pow_zero]; exact one_dvd _
      · apply hk_spec; intro a; rw [h1, pow_one]; exact hF2 a
    let j : ℕ := k - 1
    have hj_ge1 : 1 ≤ j := by omega
    have hj_lt_n : j < n := by omega
    have hj_le_m : j ≤ m := by omega
    have h2j_dvd : ∀ a : Vec m, (2 : ℤ) ^ j ∣ F a :=
      not_not.mp (Nat.find_min hex_k (m := j) (by omega))
    have h2j1_not : ¬ ∀ a : Vec m, (2 : ℤ) ^ (j + 1) ∣ F a := by
      simpa [j, Nat.sub_add_cancel (by omega : 1 ≤ k)] using hk_spec
    let h : Vec m → ZMod 2 := fun a => ((F a / (2 : ℤ) ^ j : ℤ) : ZMod 2)
    have hh0 : h 0 = 0 := by simp [h, hF0]
    have hex_h1 : ∃ a : Vec m, h a = 1 := by
      push Not at h2j1_not
      rcases h2j1_not with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rcases zmod2_cases (h a) with h0 | h1
      · exfalso
        have h2q : (2 : ℤ) ∣ (F a / (2 : ℤ) ^ j) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
        rcases h2q with ⟨q, hq⟩
        have hmul := Int.mul_ediv_cancel' (h2j_dvd a)
        apply ha
        refine ⟨q, ?_⟩
        rw [hq] at hmul
        rw [pow_succ]; linarith
      · exact h1
    have hh_even : EvenOnFlats j h := by
      intro a₀ L hL
      have hpoiss := walsh_sum_over_flat hj_le_m F a₀ L hL
      have hdvd_rhs : (2 : ℤ) ^ (m + 1) ∣
          (2 : ℤ) ^ (m - j) * (∑ u : Vec j, F (a₀ + L u)) := by
        rw [hpoiss]
        exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_right (hWdiv y) _
      have hdiv_F : ∀ a : Vec m, (2 : ℤ) ^ j * (F a / (2 : ℤ) ^ j) = F a :=
        fun a => Int.mul_ediv_cancel' (h2j_dvd a)
      have h2dvd : (2 : ℤ) ∣ ∑ u : Vec j, (F (a₀ + L u) / (2 : ℤ) ^ j) := by
        rcases hdvd_rhs with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hmul : (2 : ℤ) ^ (m - j) * (∑ u : Vec j, F (a₀ + L u)) =
            (2 : ℤ) ^ m * (∑ u : Vec j, (F (a₀ + L u) / (2 : ℤ) ^ j)) := by
          have h1 : ∑ u : Vec j, F (a₀ + L u) =
              (2 : ℤ) ^ j * ∑ u : Vec j, (F (a₀ + L u) / (2 : ℤ) ^ j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => (hdiv_F _).symm
          rw [h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj_le_m]
        rw [hmul, pow_succ] at hq
        have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
        nlinarith
      simp only [h, ← Int.cast_sum]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h2dvd
    have hwth : 2 ^ (m - j + 1) ≤ wt h :=
      wt_ge_of_even_on_flats m j hj_ge1 hj_le_m h hh_even hex_h1
    -- Every `a` with `h a = 1` has `|F a| ≤ 2^n - 2^j`, AND `0 ∉ {h a = 1}` contributes `2^(2n)`!
    have hbd_h1 : ∀ a : Vec m, h a = 1 → |F a| ≤ (2 : ℤ) ^ n - (2 : ℤ) ^ j := by
      intro a ha
      have hmul := Int.mul_ediv_cancel' (h2j_dvd a)
      have hbd := hFbd a
      have h2j_pos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
      have h2n_eq : (2 : ℤ) ^ n = (2 : ℤ) ^ j * (2 : ℤ) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      set q := F a / (2 : ℤ) ^ j
      have hq_odd : ¬ (2 : ℤ) ∣ q := by
        intro h2
        have h0 : h a = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mpr h2
        rw [h0] at ha; exact absurd ha (by decide)
      have hpow_even : (2 : ℤ) ∣ (2 : ℤ) ^ (n - j) := dvd_pow_self 2 (by omega)
      have hq_le : |q| ≤ (2 : ℤ) ^ (n - j) := by
        have h1 : |(2 : ℤ) ^ j| * |q| ≤ (2 : ℤ) ^ j * (2 : ℤ) ^ (n - j) := by
          rw [← abs_mul, hmul, ← h2n_eq]; exact hbd
        rw [abs_of_pos h2j_pos] at h1
        nlinarith
      have hq_ne : |q| ≠ (2 : ℤ) ^ (n - j) := by
        intro heq
        apply hq_odd
        have h2abs : (2 : ℤ) ∣ |q| := by rw [heq]; exact hpow_even
        rcases abs_cases q with ⟨hq', _⟩ | ⟨hq', _⟩
        · rwa [← hq']
        · have hneg : (2 : ℤ) ∣ -q := by rwa [← hq']
          exact dvd_neg.mp hneg
      have hq_strict : |q| ≤ (2 : ℤ) ^ (n - j) - 1 := by omega
      calc |F a| = |(2 : ℤ) ^ j * q| := by rw [hmul]
        _ = (2 : ℤ) ^ j * |q| := by rw [abs_mul, abs_of_pos h2j_pos]
        _ ≤ (2 : ℤ) ^ j * ((2 : ℤ) ^ (n - j) - 1) := by nlinarith
        _ = (2 : ℤ) ^ n - (2 : ℤ) ^ j := by rw [mul_sub, mul_one, ← h2n_eq]
    -- Sum lower bound over `insert 0 (univ.filter (h · = 1))`!
    let S := Finset.univ.filter (fun a : Vec m => h a = 1)
    have h0not : (0 : Vec m) ∉ S := by simp [S, hh0]
    have hsum_lb :
        (2 : ℤ) ^ (2 * n) + (wt h : ℤ) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) ≤
        ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) := by
      have hsub := Finset.sum_le_univ_sum_of_nonneg (s := insert 0 S) hterm_nn
      rw [Finset.sum_insert h0not, hF0, zero_pow (by decide), sub_zero] at hsub
      have hS_lb :
          (wt h : ℤ) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) ≤
          ∑ a ∈ S, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) := by
        calc (wt h : ℤ) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2)
            = ∑ _a ∈ S, ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, wt]
          _ ≤ ∑ a ∈ S, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have h1 := hbd_h1 a (Finset.mem_filter.mp ha).2
              have hnn : 0 ≤ (2 : ℤ) ^ n - (2 : ℤ) ^ j := by
                have : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) (by omega)
                linarith
              rw [← sq_abs (F a)]
              have hsq : |F a| ^ 2 ≤ ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
              linarith
      linarith
    have hstrong :
        (2 : ℤ) ^ (2 * n) + 3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) ≤
        ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) := by
      have hwth_int : (2 : ℤ) ^ (m - j + 1) ≤ (wt h : ℤ) := by exact_mod_cast hwth
      have hdiff_eq : (2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2 =
          (2 : ℤ) ^ j * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j) := by
        have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [h2n]; ring
      have h2j_le : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
      have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hbrack : 3 * (2 : ℤ) ^ (n - 1) ≤ 2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j := by linarith
      have hdiff_nn : 0 ≤ (2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2 := by
        rw [hdiff_eq]
        have hpos1 : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
        have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by positivity
        exact mul_nonneg hpos1 (by linarith)
      have hprod : 3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) ≤
          (2 : ℤ) ^ (m - j + 1) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) := by
        rw [hdiff_eq]
        have hpow1 : (2 : ℤ) ^ (m - j + 1) * (2 : ℤ) ^ j = (2 : ℤ) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (2 : ℤ) ^ (m + 1) * (3 * (2 : ℤ) ^ (n - 1)) =
            3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) := by
          have : (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          linarith
        calc 3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n)
            = (2 : ℤ) ^ (m + 1) * (3 * (2 : ℤ) ^ (n - 1)) := hpow2.symm
          _ ≤ (2 : ℤ) ^ (m + 1) * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j) :=
              mul_le_mul_of_nonneg_left hbrack (by positivity)
          _ = (2 : ℤ) ^ (m - j + 1) * ((2 : ℤ) ^ j * (2 * (2 : ℤ) ^ n - (2 : ℤ) ^ j)) := by
              rw [← mul_assoc, hpow1]
      have hmul_wt :
          (2 : ℤ) ^ (m - j + 1) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) ≤
          (wt h : ℤ) * ((2 : ℤ) ^ (2 * n) - ((2 : ℤ) ^ n - (2 : ℤ) ^ j) ^ 2) :=
        mul_le_mul_of_nonneg_right hwth_int hdiff_nn
      linarith
    have hweak :
        (2 : ℤ) ^ (m - n + 1) * (2 : ℤ) ^ (2 * n) ≤
        (2 : ℤ) ^ (2 * n) + 3 * (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) := by
      have hpow : (2 : ℤ) ^ (m - n + 1) = 2 * (2 : ℤ) ^ (m - n) := by rw [pow_succ']
      rw [hpow]
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (m - n) * (2 : ℤ) ^ (2 * n) := by positivity
      have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by positivity
      linarith
    exact ⟨le_trans hweak hstrong, fun _ => hstrong⟩

/-! ### Part 4: Theorem 2A (Universal Ternary Half-Spectrum Deficit) -/

/-- **Theorem 2A (Universal Ternary Half-Spectrum Deficit, ALL `n ≥ 2`, zero degree assumptions)**:
    For ANY ternary function `u : Vec (2*n - 1) → {-1, 0, +1}` with `walsh u 0 = 0` and
    `∀ a, |walsh u a| ≤ 2^(n - 1)`:
    1. Always `2^(n - 1) ≤ 2^(2*n - 2) - |supp(u)|` (sharp: attained at `2n = 8, 10`), and
    2. If `¬ ∀ a, 2^(n - 1) ∣ walsh u a`, then `3 * 2^(n - 2) + 1 ≤ 2^(2*n - 2) - |supp(u)|`. -/
theorem ternary_half_spectrum_deficit {n : ℕ} (hn : 2 ≤ n)
    (u : Vec (2 * n - 1) → ℤ)
    (hu_vals : ∀ x : Vec (2 * n - 1), u x = -1 ∨ u x = 0 ∨ u x = 1)
    (hu0 : walsh u 0 = 0)
    (hubd : ∀ a : Vec (2 * n - 1), |walsh u a| ≤ (2 : ℤ) ^ (n - 1)) :
    (2 : ℤ) ^ (n - 1) ≤ (2 : ℤ) ^ (2 * n - 2) -
      ((Finset.univ.filter (fun x : Vec (2 * n - 1) => u x ≠ 0)).card : ℤ) ∧
    ((¬ ∀ a : Vec (2 * n - 1), (2 : ℤ) ^ (n - 1) ∣ walsh u a) →
      3 * (2 : ℤ) ^ (n - 2) + 1 ≤ (2 : ℤ) ^ (2 * n - 2) -
        ((Finset.univ.filter (fun x : Vec (2 * n - 1) => u x ≠ 0)).card : ℤ)) := by
  let m := 2 * n - 1
  let F : Vec m → ℤ := fun a => 2 * walsh u a
  have hF0 : F 0 = 0 := by simp [F, hu0]
  have hFbd : ∀ a : Vec m, |F a| ≤ (2 : ℤ) ^ n := by
    intro a
    simp only [F, abs_mul, show |(2 : ℤ)| = 2 by decide]
    have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    linarith [hubd a]
  have hF2 : ∀ a : Vec m, (2 : ℤ) ∣ F a := fun a => ⟨walsh u a, rfl⟩
  have hWdiv : ∀ y : Vec m, (2 : ℤ) ^ (m + 1) ∣ walsh F y := by
    intro y
    have hlin : walsh F y = 2 * walsh (walsh u) y := by
      rw [walsh, walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp only [F]; ring
    rw [hlin, walsh_walsh, ← mul_assoc, ← pow_succ']
    exact dvd_mul_right _ _
  have hmaster := div_walsh_deficit_bound hn (by omega : n ≤ m) F hF0 hFbd hF2 hWdiv
  -- Relate `∑ a, (2^(2n) - (F a)^2)` to `2 * 2^(2n) * k` via Parseval!
  let supp_u : ℤ := ((Finset.univ.filter (fun x : Vec m => u x ≠ 0)).card : ℤ)
  let k : ℤ := (2 : ℤ) ^ (2 * n - 2) - supp_u
  have hsum_eq : ∑ a : Vec m, ((2 : ℤ) ^ (2 * n) - (F a) ^ 2) = 2 * (2 : ℤ) ^ (2 * n) * k := by
    have hsq_u : (∑ x : Vec m, (u x) ^ 2) = supp_u := by
      have hpt : ∀ x : Vec m, (u x) ^ 2 = if u x ≠ 0 then (1 : ℤ) else 0 := fun x => by
        rcases hu_vals x with h | h | h <;> rw [h] <;> decide
      simp_rw [hpt, Finset.sum_boole]
      rfl
    have hF_sq : ∑ a : Vec m, (F a) ^ 2 = 2 * (2 : ℤ) ^ (2 * n) * supp_u := by
      have h4 : ∑ a : Vec m, (F a) ^ 2 = 4 * ∑ a : Vec m, (walsh u a) ^ 2 := by
        simp only [F, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [h4, parseval, hsq_u]
      have hpow : (4 : ℤ) * (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (2 * n) := by
        have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [h4eq, ← pow_add, ← pow_succ']; congr 1; omega
      rw [← mul_assoc, hpow]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, hF_sq]
    have htot : (2 : ℤ) ^ m * (2 : ℤ) ^ (2 * n) = 2 * (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n - 2) := by
      have : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (2 * n - 2) := by rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    simp only [k]; linarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  constructor
  · have h1 := hmaster.1
    rw [hsum_eq] at h1
    have hpow : (2 : ℤ) ^ (m - n + 1) = 2 * (2 : ℤ) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at h1
    nlinarith
  · intro hnot
    have hnotF : ¬ ∀ a : Vec m, (2 : ℤ) ^ n ∣ F a := by
      intro hF
      apply hnot
      intro a
      rcases hF a with ⟨q, hq⟩
      have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      refine ⟨q, ?_⟩
      simp only [F] at hq
      rw [hpow] at hq
      linarith
    have h2 := hmaster.2 hnotF
    rw [hsum_eq] at h2
    have hpow : (2 : ℤ) ^ (m - n) = 2 * (2 : ℤ) ^ (n - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at h2
    -- `2^(2n) + 6 * 2^(n-2) * 2^(2n) ≤ 2 * 2^(2n) * k`, so `2 * k ≥ 6 * 2^(n-2) + 1`, hence `k ≥ 3 * 2^(n-2) + 1`!
    have h2k : 6 * (2 : ℤ) ^ (n - 2) + 1 ≤ 2 * k := by nlinarith
    change 3 * (2 : ℤ) ^ (n - 2) + 1 ≤ k
    omega

/-! ### Part 5: Theorem 2B (General Case B Isotropic Subspace Deficit) -/

/-- **Theorem 2B (General Case B Isotropic Subspace Deficit, ALL `n ≥ 2`, `1 ≤ r ≤ n`)**:
    For ANY balanced Boolean function `f : Vec (2*n) → ZMod 2` and ANY injective linear
    subspace embedding `L : Vec (2*n - r) →ₗ[ZMod 2] Vec (2*n)` (`1 ≤ r ≤ n`) on whose
    image `|W f (L u)| ≤ 2^n`, the energy deficit on `range L` satisfies
    `2^(n - r + 1) * 2^(2*n) ≤ ∑ u, (2^(2*n) - (W f (L u))^2)`. -/
theorem caseB_subspace_deficit {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (L : Vec (2 * n - r) →ₗ[ZMod 2] Vec (2 * n)) (hL : Function.Injective L)
    (hbd : ∀ u : Vec (2 * n - r), |W f (L u)| ≤ (2 : ℤ) ^ n) :
    (2 : ℤ) ^ (n - r + 1) * (2 : ℤ) ^ (2 * n) ≤
      ∑ u : Vec (2 * n - r), ((2 : ℤ) ^ (2 * n) - (W f (L u)) ^ 2) := by
  classical
  let m := 2 * n - r
  let F : Vec m → ℤ := fun u => W f (L u)
  have hF0 : F 0 = 0 := by simp [F, map_zero, show W f 0 = 0 from hbal]
  have hF2 : ∀ u : Vec m, (2 : ℤ) ∣ F u := fun u =>
    dvd_trans (by decide) (four_dvd_W_of_balanced (by omega) f hbal (L u))
  -- Compute `walsh F y` and show `2^(m + 1) ∣ walsh F y` via `walsh_sum_over_flat`!
  have hWdiv : ∀ y : Vec m, (2 : ℤ) ^ (m + 1) ∣ walsh F y := by
    intro y
    -- Since `L` is injective, there exists `x₀ : Vec (2*n)` with `dotProduct x₀ (L u) = dotProduct y u`!
    -- Build `x₀` by extending `L` or via linear surjectivity of `L^T`:
    let LT : Vec (2 * n) →ₗ[ZMod 2] Vec m :=
      { toFun := fun x i => dotProduct x (L (Pi.single i 1))
        map_add' := fun x₁ x₂ => by ext i; simp [add_dotProduct]
        map_smul' := fun c x => by ext i; simp [smul_dotProduct] }
    have hLT_dot : ∀ (x : Vec (2 * n)) (u : Vec m), dotProduct (LT x) u = dotProduct x (L u) := by
      intro x u
      have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, LT, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- Prove `LT` is surjective by rank-nullity (since `ker LT = annihilator L` has dim `r`)!
    have hLT_ker : LinearMap.ker LT = annihilator L := by
      ext x
      rw [LinearMap.mem_ker, mem_annihilator_iff]
      constructor
      · intro h u; rw [← hLT_dot, h, zero_dotProduct]
      · intro h; ext i; simpa [LT] using h (Pi.single i 1)
    -- Compute `card (annihilator L) = 2^r` using `walsh_sum_over_flat` on `delta_0`!
    have hcard_ann : (Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L)).card = 2 ^ r := by
      have hp2 := walsh_sum_over_flat (by omega : m ≤ 2 * n)
        (fun z : Vec (2 * n) => if z = 0 then (1 : ℤ) else 0) 0 L hL
      have hwalsh_d0 : ∀ x : Vec (2 * n),
          walsh (fun z : Vec (2 * n) => if z = 0 then (1 : ℤ) else 0) x = 1 := by
        intro x; simp [walsh, sgn_zero]
      simp_rw [hwalsh_d0, dotProduct_zero, sgn_zero, mul_one] at hp2
      have hlhs : ∑ u : Vec m, (if (0 : Vec (2 * n)) + L u = 0 then (1 : ℤ) else 0) = 1 := by
        have hiff : ∀ u : Vec m, ((0 : Vec (2 * n)) + L u = 0) ↔ u = 0 := fun u => by
          rw [zero_add]
          exact ⟨fun h => hL (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
        simp_rw [hiff]
        simp
      rw [hlhs, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hp2
      have hsub : 2 * n - m = r := by omega
      rw [hsub] at hp2
      exact_mod_cast hp2.symm
    have hLT_surj : Function.Surjective LT := by
      have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker LT) = r := by
        have hcard_ker : Fintype.card (LinearMap.ker LT) = 2 ^ r := by
          rw [hLT_ker, ← hcard_ann, Fintype.card_subtype]
        have hpow : Fintype.card (LinearMap.ker LT) =
            (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (LinearMap.ker LT) :=
          Module.card_eq_pow_finrank (K := ZMod 2)
        rw [ZMod.card, hcard_ker] at hpow
        exact (Nat.pow_right_injective (by decide : 1 < 2) hpow).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker LT
      have hfin_dom : Module.finrank (ZMod 2) (Vec (2 * n)) = 2 * n := by simp [Vec]
      have hfin_cod : Module.finrank (ZMod 2) (Vec m) = m := by simp [Vec]
      rw [hfin_ker, hfin_dom] at hrn
      have hfin_rng : Module.finrank (ZMod 2) (LinearMap.range LT) = Module.finrank (ZMod 2) (Vec m) := by
        omega
      have htop : LinearMap.range LT = ⊤ :=
        Submodule.eq_top_of_finrank_eq hfin_rng
      exact LinearMap.range_eq_top.mp htop
    rcases hLT_surj y with ⟨x₀, hx₀⟩
    -- Now express `walsh F y = ∑ u, W f (L u) * sgn (x₀ · L u) = ∑ u, W (f(· + x₀)) (L u)`!
    let f' : Vec (2 * n) → ZMod 2 := fun z => f (z + x₀)
    have hwalshF_eq : walsh F y = ∑ u : Vec m, W f' (L u) := by
      simp only [walsh, F]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hx₀, hLT_dot, dotProduct_comm, W_translate, mul_comm]
    -- Apply `walsh_sum_over_flat` to `W f'` on `0 + L(Vec m)`!
    have hpoiss := walsh_sum_over_flat (by omega : m ≤ 2 * n) (W f') 0 L hL
    simp only [zero_add, dotProduct_zero, sgn_zero, one_mul] at hpoiss
    have hwalsh_Wf' : ∀ x : Vec (2 * n), walsh (W f') x = (2 : ℤ) ^ (2 * n) * sgn (f' x) :=
      fun x => walsh_walsh (fun z => sgn (f' z)) x
    simp_rw [hwalsh_Wf', ← Finset.mul_sum] at hpoiss
    rw [← hwalshF_eq] at hpoiss
    -- `2^r * walsh F y = 2^(2n) * ∑_{x ∈ ann} sgn (f' x)`!
    -- Since `card ann = 2^r` is EVEN (`r ≥ 1`), `∑_{x ∈ ann} sgn (f' x)` is EVEN!
    have heven_sum : (2 : ℤ) ∣ ∑ x ∈ Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L), sgn (f' x) := by
      have hsub : (2 : ℤ) ∣ ∑ x ∈ Finset.univ.filter (fun x : Vec (2 * n) => x ∈ annihilator L), (sgn (f' x) - 1) := by
        refine Finset.dvd_sum fun x _ => ?_
        rcases zmod2_cases (f' x) with h | h <;> rw [h] <;> decide
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_ann] at hsub
      have h2r : (2 : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
        have : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
        exact_mod_cast this
      have := dvd_add hsub h2r
      simpa using this
    rcases heven_sum with ⟨q, hq⟩
    rw [hq] at hpoiss
    have hsub : 2 * n - m = r := by omega
    rw [hsub] at hpoiss
    refine ⟨q, ?_⟩
    have hpow_r : (2 : ℤ) ^ (2 * n) * (2 * q) = (2 : ℤ) ^ r * ((2 : ℤ) ^ (m + 1) * q) := by
      have h2 : (2 : ℤ) ^ (2 * n) * 2 = (2 : ℤ) ^ r * (2 : ℤ) ^ (m + 1) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      calc (2 : ℤ) ^ (2 * n) * (2 * q)
          = ((2 : ℤ) ^ (2 * n) * 2) * q := by ring
        _ = ((2 : ℤ) ^ r * (2 : ℤ) ^ (m + 1)) * q := by rw [h2]
        _ = (2 : ℤ) ^ r * ((2 : ℤ) ^ (m + 1) * q) := by ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
    nlinarith
  have hmaster := div_walsh_deficit_bound hn (by omega : n ≤ m) F hF0 hbd hF2 hWdiv
  have hexp : m - n + 1 = n - r + 1 := by omega
  rw [hexp] at hmaster
  exact hmaster.1

end NLB12Unrestricted
