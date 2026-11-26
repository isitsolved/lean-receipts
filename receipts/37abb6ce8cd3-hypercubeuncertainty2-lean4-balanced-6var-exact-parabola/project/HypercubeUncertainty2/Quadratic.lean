import HypercubeUncertainty2.Walsh

/-!
# Quadratic Boolean Functions on `𝔽₂ᵐ`: Symplectic Normal Form and Walsh Spectrum

Formalizes all quadratic-form properties needed in Sections 3.2–3.4 of `iis:2611.00032`:
- `IsQuadratic Q`: all third finite differences of `Q : Vec m → ZMod 2` vanish.
- `quadratic_normal_form`: explicit symplectic splitting
  `(Vec r × Vec r × Vec (m - 2*r)) ≃ₗ[ZMod 2] Vec m`
  putting `Q(e(x, y, z)) = x·y + α·x + β·y + γ·z`.
- `quadratic_walsh_l1`: exact L¹ norm `∑ ω, |W Q ω| = 2^{m + r}`.
- `quadratic_wt_rank`: exact weight dichotomy `W Q 0 ∈ {0, ±2^{m-r}}`, giving both
  the exact rank-dependent bound `2 * wt Q ≥ 2^m - 2^{m-r}` (for `r ≥ 1`) and the
  `r = n - 1` radical splitting `Q(e'(a, j)) = p(a) + lam * j` with `p` bent!
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-- A Boolean function `Q : Vec m → ZMod 2` is quadratic iff all its 3rd finite differences vanish. -/
def IsQuadratic {m : ℕ} (Q : Vec m → ZMod 2) : Prop :=
  ∀ a u₁ u₂ u₃ : Vec m,
    (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
      Q (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃)) = 0

/-- The polar bilinear form `B_Q(x, y) = Q(x + y) + Q(x) + Q(y)` (when `Q 0 = 0`). -/
def polar {m : ℕ} (Q : Vec m → ZMod 2) (x y : Vec m) : ZMod 2 :=
  Q (x + y) + Q x + Q y

lemma polar_comm {m : ℕ} (Q : Vec m → ZMod 2) (x y : Vec m) :
    polar Q x y = polar Q y x := by
  simp only [polar, add_comm x y]
  ring

lemma polar_self {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0) (x : Vec m) :
    polar Q x x = 0 := by
  simp only [polar, vec_add_self, h0, zero_add, zmod2_add_self]

lemma polar_zero_right {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0) (x : Vec m) :
    polar Q x 0 = 0 := by
  simp only [polar, add_zero, h0, zmod2_add_self]

lemma polar_zero_left {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0) (x : Vec m) :
    polar Q 0 x = 0 := by
  rw [polar_comm, polar_zero_right h0]

lemma polar_add_right {m : ℕ} {Q : Vec m → ZMod 2} (hQ : IsQuadratic Q) (h0 : Q 0 = 0)
    (x y z : Vec m) :
    polar Q x (y + z) = polar Q x y + polar Q x z := by
  have h := hQ 0 x y z
  simp_rw [sum_zmod2, zero_smul, one_smul, zero_add, add_zero] at h
  -- h says: Q 0 + Q z + Q y + Q (y + z) + Q x + Q (x + z) + Q (x + y) + Q (x + y + z) = 0
  have hxyz : Q (x + (y + z)) = Q (x + y + z) := by rw [add_assoc]
  simp only [polar, hxyz]
  rw [h0, zero_add] at h
  -- In ZMod 2, a = b ↔ a + b = 0
  have hdiff : Q (x + y + z) + Q x + Q (y + z) + (Q (x + y) + Q x + Q y + (Q (x + z) + Q x + Q z)) = 0 := by
    have h2 : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
    calc Q (x + y + z) + Q x + Q (y + z) + (Q (x + y) + Q x + Q y + (Q (x + z) + Q x + Q z))
        = (Q z + Q y + Q (y + z) + Q x + Q (x + z) + Q (x + y) + Q (x + y + z)) + (Q x + Q x) := by ring
      _ = (Q z + (Q y + Q (y + z)) + (Q x + Q (x + z) + (Q (x + y) + Q (x + y + z)))) + (Q x + Q x) := by ring
      _ = 0 + 0 := by rw [h, h2]
      _ = 0 := by ring
  rcases zmod2_cases (Q (x + y + z) + Q x + Q (y + z)) with ha | ha<;>
  rcases zmod2_cases (Q (x + y) + Q x + Q y + (Q (x + z) + Q x + Q z)) with hb | hb<;>
  simp_all

lemma polar_add_left {m : ℕ} {Q : Vec m → ZMod 2} (hQ : IsQuadratic Q) (h0 : Q 0 = 0)
    (x y z : Vec m) :
    polar Q (x + y) z = polar Q x z + polar Q y z := by
  rw [polar_comm, polar_add_right hQ h0, polar_comm Q z x, polar_comm Q z y]

lemma polar_smul_right {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0)
    (c : ZMod 2) (x y : Vec m) :
    polar Q x (c • y) = c * polar Q x y := by
  rcases zmod2_cases c with rfl | rfl
  · simp [polar_zero_right h0]
  · simp

lemma polar_smul_left {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0)
    (c : ZMod 2) (x y : Vec m) :
    polar Q (c • x) y = c * polar Q x y := by
  rw [polar_comm, polar_smul_right h0, polar_comm]

lemma Q_add {m : ℕ} (Q : Vec m → ZMod 2) (x y : Vec m) :
    Q (x + y) = Q x + Q y + polar Q x y := by
  simp only [polar]
  calc Q (x + y) = Q (x + y) + (Q x + Q x) + (Q y + Q y) := by
        rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    _ = Q x + Q y + (Q (x + y) + Q x + Q y) := by ring

lemma Q_smul {m : ℕ} {Q : Vec m → ZMod 2} (h0 : Q 0 = 0) (c : ZMod 2) (x : Vec m) :
    Q (c • x) = c * Q x := by
  rcases zmod2_cases c with rfl | rfl <;> simp [h0]

lemma isQuadratic_comp_linearMap {m k : ℕ} {Q : Vec m → ZMod 2} (hQ : IsQuadratic Q)
    (T : Vec k →ₗ[ZMod 2] Vec m) :
    IsQuadratic (fun x => Q (T x)) := by
  intro a u₁ u₂ u₃
  have h := hQ (T a) (T u₁) (T u₂) (T u₃)
  convert h using 2 with c₁
  congr 1; ext c₂
  congr 1; ext c₃
  simp [map_add, map_smul]

/-- Helper: prepend one coordinate to `Vec r` to get `Vec (r + 1)`. -/
def consEquiv (r : ℕ) : (ZMod 2 × Vec r) ≃ₗ[ZMod 2] Vec (r + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by ext <;> simp
  right_inv v := by ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  map_add' p q := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ ?_ i <;> simp

lemma dotProduct_cons {r : ℕ} (a b : ZMod 2) (x y : Vec r) :
    dotProduct (Fin.cons a x) (Fin.cons b y) = a * b + dotProduct x y := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- Symplectic normal form for any quadratic Boolean function `Q` on `𝔽₂ᵐ` with `Q 0 = 0`. -/
theorem quadratic_normal_form :
    ∀ (m : ℕ) (Q : Vec m → ZMod 2), IsQuadratic Q → Q 0 = 0 →
      ∃ (r : ℕ) (_hr : 2 * r ≤ m)
        (e : (Vec r × Vec r × Vec (m - 2 * r)) ≃ₗ[ZMod 2] Vec m)
        (α β : Vec r) (γ : Vec (m - 2 * r)),
        ∀ (x y : Vec r) (z : Vec (m - 2 * r)),
          Q (e (x, y, z)) = dotProduct x y + dotProduct α x + dotProduct β y + dotProduct γ z := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Q hQ h0
    by_cases hlin : ∀ u v : Vec m, polar Q u v = 0
    · -- Polar form vanishes identically: Q is linear (rank r = 0)!
      let e0 : (Vec 0 × Vec 0 × Vec (m - 2 * 0)) ≃ₗ[ZMod 2] Vec m :=
        { toFun := fun p => p.2.2
          invFun := fun v => (0, 0, v)
          left_inv := fun ⟨x, y, z⟩ => by
            ext i
            · exact Fin.elim0 i
            · exact Fin.elim0 i
            · rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let γ : Vec (m - 2 * 0) := fun i => Q (Pi.single i 1)
      refine ⟨0, Nat.zero_le m, e0, 0, 0, γ, fun x y z => ?_⟩
      have hQadd : ∀ u v : Vec m, Q (u + v) = Q u + Q v := fun u v => by
        rw [Q_add Q, hlin u v, add_zero]
      have hz : z = ∑ i : Fin m, z i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hsum : ∀ s : Finset (Fin m),
          Q (∑ i ∈ s, z i • Pi.single i (1 : ZMod 2)) = ∑ i ∈ s, z i * γ i := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [h0]
        | insert i s hi ihs =>
          rw [Finset.sum_insert hi, hQadd, ihs, Finset.sum_insert hi, Q_smul h0]
      have hQz : Q z = dotProduct γ z := by
        conv_lhs => rw [hz]
        rw [hsum, dotProduct]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp [e0, hQz, dotProduct]
    · -- There exist u, v with polar Q u v = 1!
      push Not at hlin
      rcases hlin with ⟨u, v, huv_ne⟩
      have huv : polar Q u v = 1 := by
        rcases zmod2_cases (polar Q u v) with h | h
        · exact absurd h huv_ne
        · exact h
      have hvu : polar Q v u = 1 := by rw [polar_comm, huv]
      -- Define linear map Φ : Vec m → (ZMod 2 × ZMod 2), w ↦ (polar Q v w, polar Q u w)
      let Φ : Vec m →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (polar Q v w, polar Q u w)
          map_add' := fun w₁ w₂ => by
            ext <;> simp [polar_add_right hQ h0]
          map_smul' := fun c w => by
            ext <;> simp [polar_smul_right h0] }
      have hΦu : Φ u = (1, 0) := by
        ext <;> simp [Φ, hvu, polar_self h0]
      have hΦv : Φ v = (0, 1) := by
        ext <;> simp [Φ, huv, polar_self h0]
      have hΦ_surj : Function.Surjective Φ := by
        rintro ⟨a, b⟩
        refine ⟨a • u + b • v, ?_⟩
        rw [map_add, map_smul, map_smul, hΦu, hΦv]
        ext <;> simp
      let K : Submodule (ZMod 2) (Vec m) := LinearMap.ker Φ
      have hrank_K : Module.finrank (ZMod 2) K + 2 = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Φ
        have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
        rw [hrange, finrank_top] at hrn
        have hfin2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
          rw [Module.finrank_prod, Module.finrank_self]
        have hfinm : Module.finrank (ZMod 2) (Vec m) = m := by simp [Vec]
        change Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) + Module.finrank (ZMod 2) K =
          Module.finrank (ZMod 2) (Vec m) at hrn
        rw [hfin2, hfinm] at hrn
        omega
      have hm2 : 2 ≤ m := by omega
      have hdim_eq : Module.finrank (ZMod 2) (Vec (m - 2)) = Module.finrank (ZMod 2) K := by
        have h1 : Module.finrank (ZMod 2) (Vec (m - 2)) = m - 2 := by simp [Vec]
        omega
      let eK : Vec (m - 2) ≃ₗ[ZMod 2] K := LinearEquiv.ofFinrankEq _ _ hdim_eq
      -- Explicit direct-sum equivalence: (ZMod 2 × ZMod 2 × Vec (m - 2)) ≃ₗ Vec m
      let proj : Vec m → K := fun w =>
        ⟨w + polar Q v w • u + polar Q u w • v, by
          rw [LinearMap.mem_ker, map_add, map_add, map_smul, map_smul, hΦu, hΦv]
          ext <;> simp [Φ, zmod2_add_self]⟩
      let eSplit : (ZMod 2 × ZMod 2 × Vec (m - 2)) ≃ₗ[ZMod 2] Vec m :=
        { toFun := fun p => p.1 • u + p.2.1 • v + (eK p.2.2 : Vec m)
          invFun := fun w => (polar Q v w, polar Q u w, eK.symm (proj w))
          left_inv := fun ⟨a, b, t⟩ => by
            have htK : Φ (eK t : Vec m) = 0 := (eK t).2
            have htv : polar Q v (eK t : Vec m) = 0 := congrArg Prod.fst htK
            have htu : polar Q u (eK t : Vec m) = 0 := congrArg Prod.snd htK
            have hp1 : polar Q v (a • u + b • v + (eK t : Vec m)) = a := by
              simp [polar_add_right hQ h0, polar_smul_right h0, hvu, polar_self h0, htv]
            have hp2 : polar Q u (a • u + b • v + (eK t : Vec m)) = b := by
              simp [polar_add_right hQ h0, polar_smul_right h0, huv, polar_self h0, htu]
            have hproj : proj (a • u + b • v + (eK t : Vec m)) = eK t := by
              apply Subtype.ext
              simp only [proj, hp1, hp2]
              calc a • u + b • v + (eK t : Vec m) + a • u + b • v
                  = (eK t : Vec m) + (a • u + a • u) + (b • v + b • v) := by abel
                _ = (eK t : Vec m) := by rw [vec_add_self, vec_add_self, add_zero, add_zero]
            ext
            · exact hp1
            · exact hp2
            · simp [hproj]
          right_inv := fun w => by
            simp only [LinearEquiv.apply_symm_apply, proj]
            calc polar Q v w • u + polar Q u w • v + (w + polar Q v w • u + polar Q u w • v)
                = w + (polar Q v w • u + polar Q v w • u) + (polar Q u w • v + polar Q u w • v) := by abel
              _ = w := by rw [vec_add_self, vec_add_self, add_zero, add_zero]
          map_add' := fun ⟨a₁, b₁, t₁⟩ ⟨a₂, b₂, t₂⟩ => by
            simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Submodule.coe_add]
            abel
          map_smul' := fun c ⟨a, b, t⟩ => by
            simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul,
              smul_eq_mul, map_smul, Submodule.coe_smul] }
      -- Evaluate Q on eSplit (a, b, t):
      have hQ_split : ∀ (a b : ZMod 2) (t : Vec (m - 2)),
          Q (eSplit (a, b, t)) = a * b + Q u * a + Q v * b + Q (eK t : Vec m) := by
        intro a b t
        have htK : Φ (eK t : Vec m) = 0 := (eK t).2
        have htv : polar Q v (eK t : Vec m) = 0 := congrArg Prod.fst htK
        have htu : polar Q u (eK t : Vec m) = 0 := congrArg Prod.snd htK
        simp only [eSplit, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Q_add Q, Q_add Q, Q_smul h0, Q_smul h0, polar_smul_left h0, polar_smul_right h0, huv,
          polar_add_left hQ h0, polar_smul_left h0, polar_smul_left h0, htu, htv]
        ring
      -- Apply strong IH to Q'(t) = Q(eK t) on Vec (m - 2)!
      let Q' : Vec (m - 2) → ZMod 2 := fun t => Q (eK t : Vec m)
      have hQ'_quad : IsQuadratic Q' :=
        isQuadratic_comp_linearMap hQ (K.subtype.comp eK.toLinearMap)
      have hQ'_zero : Q' 0 = 0 := by simp [Q', h0]
      rcases ih (m - 2) (by omega) Q' hQ'_quad hQ'_zero with
        ⟨r', hr', e', α', β', γ', hQ'_eq⟩
      have hsub_eq : m - 2 - 2 * r' = m - 2 * (r' + 1) := by omega
      let eZ : Vec (m - 2 * (r' + 1)) ≃ₗ[ZMod 2] Vec (m - 2 - 2 * r') :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hsub_eq)
      -- Assemble the full equivalence (Vec (r'+1) × Vec (r'+1) × Vec (m - 2*(r'+1))) ≃ₗ Vec m
      let eStep1 : (Vec (r' + 1) × Vec (r' + 1) × Vec (m - 2 * (r' + 1))) ≃ₗ[ZMod 2]
          (ZMod 2 × ZMod 2 × (Vec r' × Vec r' × Vec (m - 2 - 2 * r'))) :=
        { toFun := fun ⟨x, y, z⟩ => (x 0, y 0, (Fin.tail x, Fin.tail y, eZ z))
          invFun := fun ⟨a, b, x', y', z'⟩ => (Fin.cons a x', Fin.cons b y', eZ.symm z')
          left_inv := fun ⟨x, y, z⟩ => by
            ext i
            · refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
            · refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
            · simp
          right_inv := fun ⟨a, b, x', y', z'⟩ => by
            ext <;> simp
          map_add' := fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ => by
            ext <;> simp [Fin.tail]
          map_smul' := fun c ⟨x, y, z⟩ => by
            ext <;> simp [Fin.tail] }
      let eStep2 : (ZMod 2 × ZMod 2 × (Vec r' × Vec r' × Vec (m - 2 - 2 * r'))) ≃ₗ[ZMod 2]
          (ZMod 2 × ZMod 2 × Vec (m - 2)) :=
        LinearEquiv.prodCongr (LinearEquiv.refl _ _)
          (LinearEquiv.prodCongr (LinearEquiv.refl _ _) e')
      let eFull := (eStep1.trans eStep2).trans eSplit
      let α : Vec (r' + 1) := Fin.cons (Q u) α'
      let β : Vec (r' + 1) := Fin.cons (Q v) β'
      let γ : Vec (m - 2 * (r' + 1)) := fun i => γ' (finCongr hsub_eq.symm i)
      refine ⟨r' + 1, by omega, eFull, α, β, γ, fun x y z => ?_⟩
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
      have heval : eFull (x, y, z) = eSplit (x 0, y 0, e' (Fin.tail x, Fin.tail y, eZ z)) := rfl
      rw [heval, hQ_split]
      have hq' := hQ'_eq (Fin.tail x) (Fin.tail y) (eZ z)
      simp only [Q'] at hq'
      rw [hq']
      conv_rhs => rw [hx, hy]
      simp only [α, β, dotProduct_cons]
      have hγz : dotProduct γ' (eZ z) = dotProduct γ z := by
        simp only [dotProduct, eZ, γ, LinearEquiv.funCongrLeft_apply]
        exact (Equiv.sum_comp (finCongr hsub_eq) (fun i => γ' (finCongr hsub_eq.symm i) * z i)).trans
          (Finset.sum_congr rfl fun j _ => by simp)
      rw [hγz]
      ring

/-! ### Exact Walsh Transform and Weight Bounds from Symplectic Normal Form -/

/-- The 2-variable hyperbolic block sum `∑_{x,y ∈ 𝔽₂} (-1)^{xy + a x + b y} = 2 (-1)^{ab}`. -/
lemma sum_hyperbolic_block (a b : ZMod 2) :
    (∑ x : ZMod 2, ∑ y : ZMod 2, sgn (x * y + a * x + b * y)) = 2 * sgn (a * b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Exact Walsh value of a standard hyperbolic quadratic form `x·y + α·x + β·y` on `Vec r × Vec r`. -/
lemma sum_sgn_hyperbolic {r : ℕ} (a b : Vec r) :
    (∑ x : Vec r, ∑ y : Vec r, sgn (dotProduct x y + dotProduct a x + dotProduct b y)) =
      (2 : ℤ) ^ r * sgn (dotProduct a b) := by
  induction r with
  | zero =>
    simp [Vec, dotProduct, sgn_zero]
  | succ r ih =>
    let e := consEquiv r
    have hsplit :
        (∑ x : Vec (r + 1), ∑ y : Vec (r + 1),
          sgn (dotProduct x y + dotProduct a x + dotProduct b y)) =
        (∑ x0 : ZMod 2, ∑ y0 : ZMod 2, sgn (x0 * y0 + a 0 * x0 + b 0 * y0)) *
        (∑ x' : Vec r, ∑ y' : Vec r,
          sgn (dotProduct x' y' + dotProduct (Fin.tail a) x' + dotProduct (Fin.tail b) y')) := by
      rw [← Equiv.sum_comp e.toEquiv]
      simp_rw [← Equiv.sum_comp e.toEquiv]
      simp only [e, consEquiv, LinearEquiv.coe_toEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_prod_type]
      have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
      have hb : b = Fin.cons (b 0) (Fin.tail b) := (Fin.cons_self_tail b).symm
      have hterm : ∀ (x0 : ZMod 2) (x' : Vec r) (y0 : ZMod 2) (y' : Vec r),
          sgn (dotProduct (Fin.cons x0 x') (Fin.cons y0 y') +
            dotProduct a (Fin.cons x0 x') + dotProduct b (Fin.cons y0 y')) =
          sgn (x0 * y0 + a 0 * x0 + b 0 * y0) *
            sgn (dotProduct x' y' + dotProduct (Fin.tail a) x' + dotProduct (Fin.tail b) y') := by
        intro x0 x' y0 y'
        conv_lhs => rw [ha, hb]
        simp only [dotProduct_cons]
        rw [← sgn_add]
        congr 1; ring
      simp_rw [hterm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      -- Reorder sums cleanly:
      calc ∑ x0 : ZMod 2, ∑ x' : Vec r, ∑ y0 : ZMod 2, ∑ y' : Vec r,
            sgn (x0 * y0 + a 0 * x0 + b 0 * y0) *
              sgn (dotProduct x' y' + dotProduct (Fin.tail a) x' + dotProduct (Fin.tail b) y')
          = ∑ x0 : ZMod 2, ∑ y0 : ZMod 2, ∑ x' : Vec r, ∑ y' : Vec r,
              sgn (x0 * y0 + a 0 * x0 + b 0 * y0) *
                sgn (dotProduct x' y' + dotProduct (Fin.tail a) x' + dotProduct (Fin.tail b) y') := by
            refine Finset.sum_congr rfl fun x0 _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
              Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => rfl
    rw [hsplit, sum_hyperbolic_block, ih (Fin.tail a) (Fin.tail b)]
    conv_rhs => rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, dotProduct_cons, sgn_add]
    rw [pow_succ]
    ring

/-- Master spectral summary for any quadratic `Q : Vec m → ZMod 2` with `Q 0 = 0`:
    returns its half-rank `r` (`2*r ≤ m`), exact Walsh L¹ norm `2^{m+r}`,
    and exact zero-frequency dichotomy `|W Q 0| = 0` or `2^{m-r}`! -/
theorem quadratic_spectral_summary {m : ℕ} (Q : Vec m → ZMod 2)
    (hQ : IsQuadratic Q) (h0 : Q 0 = 0) :
    ∃ r : ℕ, 2 * r ≤ m ∧
      (∑ ω : Vec m, |W Q ω|) = (2 : ℤ) ^ (m + r) ∧
      (W Q 0 = 0 ∨ |W Q 0| = (2 : ℤ) ^ (m - r)) := by
  rcases quadratic_normal_form m Q hQ h0 with ⟨r, hr, e, α, β, γ, hQ_eq⟩
  -- Pull back `W Q` via `e`: `W Q ω = ∑ x,y,z sgn(Q(e(x,y,z)) + ω·e(x,y,z))`
  -- Let `e_inv` map `ω : Vec m` to `(a, b, c) : Vec r × Vec r × Vec (m - 2*r)` such that
  -- `dotProduct ω (e (x, y, z)) = a·x + b·y + c·z`.
  let adj : Vec m →ₗ[ZMod 2] (Vec r × Vec r × Vec (m - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec m) (x y : Vec r) (z : Vec (m - 2 * r)),
      dotProduct ω (e (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ i : Fin r, y i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hz : z = ∑ i : Fin (m - 2 * r), z i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : dotProduct ω (e (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (m - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ω hω
      ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]
        simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, ← pow_add]
      congr 1; omega
  let eAdj : Vec m ≃ (Vec r × Vec r × Vec (m - 2 * r)) := Equiv.ofBijective adj hadj_bij
  -- Exact closed-form evaluation of `W Q ω` in terms of `(a, b, c) = adj ω`!
  have hWQ_eval : ∀ ω : Vec m,
      W Q ω =
        (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
          (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (m - 2 * r) else 0) := by
    intro ω
    simp only [W, walsh]
    rw [← Equiv.sum_comp e.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (m - 2 * r)),
        sgn (Q (e (x, y, z))) * sgn (dotProduct ω (e (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := by
      intro x y z
      rw [hQ_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1
      simp only [add_dotProduct]
      ring
    simp_rw [hterm]
    -- Factor z-sum out of (x, y)-sum
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (m - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (m - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  refine ⟨r, hr, ?_, ?_⟩
  · -- Compute `∑ ω, |W Q ω| = 2^{m + r}`:
    have habs : ∀ ω : Vec m,
        |W Q ω| = if (adj ω).2.2 = γ then (2 : ℤ) ^ (m - r) else 0 := by
      intro ω
      rw [hWQ_eval]
      have hiff : (γ + (adj ω).2.2 = 0) ↔ ((adj ω).2.2 = γ) := by
        constructor
        · intro h
          calc (adj ω).2.2 = (γ + γ) + (adj ω).2.2 := by rw [vec_add_self, zero_add]
            _ = γ + (γ + (adj ω).2.2) := by rw [add_assoc]
            _ = γ := by rw [h, add_zero]
        · intro h; rw [h, vec_add_self]
      simp only [hiff]
      split_ifs
      · rw [abs_mul, abs_mul, abs_sgn, mul_one,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
        congr 1; omega
      · simp
    simp_rw [habs]
    rw [← Equiv.sum_comp eAdj.symm]
    have hsymm : ∀ p : Vec r × Vec r × Vec (m - 2 * r), adj (eAdj.symm p) = p :=
      eAdj.apply_symm_apply
    simp_rw [hsymm, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  · -- Compute `W Q 0`:
    have h0eval := hWQ_eval 0
    have hadj0 : adj 0 = (0, 0, 0) := map_zero adj
    rw [hadj0] at h0eval
    simp only [add_zero] at h0eval
    by_cases hγ : γ = 0
    · right
      rw [h0eval, if_pos hγ, abs_mul, abs_mul, abs_sgn, mul_one,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
      congr 1; omega
    · left
      rw [h0eval, if_neg hγ, mul_zero]

/-- Helper: canonical linear equivalence `Vec (2 * r) ≃ₗ[ZMod 2] (Vec r × Vec r)`. -/
def splitTwoMulEquiv (r : ℕ) : Vec (2 * r) ≃ₗ[ZMod 2] (Vec r × Vec r) where
  toFun v :=
    (fun i => v ⟨i.1, by omega⟩,
     fun i => v ⟨r + i.1, by omega⟩)
  invFun p i :=
    if h : i.1 < r then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - r, by omega⟩
  left_inv v := by
    ext i
    by_cases h : i.1 < r
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (r + i.1 < r) := by omega
      simp [hnot]
  map_add' v₁ v₂ := by ext i <;> rfl
  map_smul' c v := by ext i <;> rfl

/-- Any hyperbolic quadratic form `p(x, y) = x·y + α·x + β·y` on `Vec (2*r)` is bent! -/
lemma isBent_hyperbolic {r : ℕ} (α β : Vec r) :
    IsBent (fun v : Vec (2 * r) =>
      let xy := splitTwoMulEquiv r v
      dotProduct xy.1 xy.2 + dotProduct α xy.1 + dotProduct β xy.2) := by
  intro ω
  let e := (splitTwoMulEquiv r).symm
  have hdot : ∀ (x y : Vec r),
      dotProduct ω (e (x, y)) =
        dotProduct (splitTwoMulEquiv r ω).1 x + dotProduct (splitTwoMulEquiv r ω).2 y := by
    intro x y
    simp only [dotProduct, e, splitTwoMulEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (∑ i : Fin (2 * r), ω i * if h : i.1 < r then x ⟨i.1, h⟩ else y ⟨i.1 - r, by omega⟩) =
        (∑ i : Fin r, ω ⟨i.1, by omega⟩ * x i) + (∑ i : Fin r, ω ⟨r + i.1, by omega⟩ * y i) by
      have hcast : ∀ f : Fin (2 * r) → ZMod 2,
          (∑ i : Fin (2 * r), f i) = ∑ i : Fin (r + r), f (finCongr (two_mul r).symm i) := fun f =>
        (Equiv.sum_comp (finCongr (two_mul r).symm) f).symm
      rw [hcast, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [finCongr, Fin.castAdd, i.2]; left; rfl
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ (r + i.1 < r) := by omega
        simp [finCongr, Fin.natAdd, hnot]]
  simp only [W, walsh]
  rw [← Equiv.sum_comp e.toEquiv]
  simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
  have hterm : ∀ x y : Vec r,
      sgn (dotProduct (splitTwoMulEquiv r (e (x, y))).1 (splitTwoMulEquiv r (e (x, y))).2 +
        dotProduct α (splitTwoMulEquiv r (e (x, y))).1 +
        dotProduct β (splitTwoMulEquiv r (e (x, y))).2) * sgn (dotProduct ω (e (x, y))) =
      sgn (dotProduct x y + dotProduct (α + (splitTwoMulEquiv r ω).1) x +
        dotProduct (β + (splitTwoMulEquiv r ω).2) y) := by
    intro x y
    have hinv : splitTwoMulEquiv r (e (x, y)) = (x, y) := (splitTwoMulEquiv r).apply_symm_apply (x, y)
    rw [hinv, hdot, ← sgn_add]
    congr 1
    simp only [add_dotProduct]
    ring
  simp_rw [hterm, sum_sgn_hyperbolic]
  rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity)]

/-- Combined spectral and top-rank splitting theorem for any quadratic `Q : Vec (2*n - 1) → ZMod 2`
    with `Q 0 = 0`: returns its half-rank `r ≤ n - 1`, exact Walsh L¹ norm `2^{2n-1+r}`,
    exact zero-frequency dichotomy, AND (when `r = n - 1`) the explicit radical splitting
    `Q(e'(a, j)) = p(a) + lam * j` with `p 0 = 0` and `IsBent p`! -/
theorem quadratic_classify_odd {n : ℕ} (hn : 2 ≤ n) (Q : Vec (2 * n - 1) → ZMod 2)
    (hQ : IsQuadratic Q) (h0 : Q 0 = 0) :
    ∃ r : ℕ, r ≤ n - 1 ∧
      (∑ ω : Vec (2 * n - 1), |W Q ω|) = (2 : ℤ) ^ (2 * n - 1 + r) ∧
      (W Q 0 = 0 ∨ |W Q 0| = (2 : ℤ) ^ (2 * n - 1 - r)) ∧
      (r = n - 1 →
        ∃ (e : (Vec (2 * (n - 1)) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n - 1))
          (p : Vec (2 * (n - 1)) → ZMod 2) (lam : ZMod 2),
          p 0 = 0 ∧ IsBent p ∧
          (∀ a j, Q (e (a, j)) = p a + lam * j)) := by
  rcases quadratic_normal_form (2 * n - 1) Q hQ h0 with ⟨r, hr, e0, α, β, γ, hQ_eq⟩
  have hr_le : r ≤ n - 1 := by omega
  -- Reuse the exact adjoint calculation from `quadratic_spectral_summary`:
  let m := 2 * n - 1
  let adj : Vec m →ₗ[ZMod 2] (Vec r × Vec r × Vec (m - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e0 (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e0 (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e0 (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec m) (x y : Vec r) (z : Vec (m - 2 * r)),
      dotProduct ω (e0 (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e0 (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e0 (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e0 (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (m - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ω hω
      ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e0.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]
        simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, ← pow_add]
      congr 1; omega
  let eAdj : Vec m ≃ (Vec r × Vec r × Vec (m - 2 * r)) := Equiv.ofBijective adj hadj_bij
  have hWQ_eval : ∀ ω : Vec m,
      W Q ω =
        (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
          (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (m - 2 * r) else 0) := by
    intro ω
    simp only [W, walsh]
    rw [← Equiv.sum_comp e0.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (m - 2 * r)),
        sgn (Q (e0 (x, y, z))) * sgn (dotProduct ω (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := by
      intro x y z
      rw [hQ_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1; simp only [add_dotProduct]; ring
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (m - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (m - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  refine ⟨r, hr_le, ?_, ?_, ?_⟩
  · -- L¹ norm
    have habs : ∀ ω : Vec m,
        |W Q ω| = if (adj ω).2.2 = γ then (2 : ℤ) ^ (m - r) else 0 := by
      intro ω
      rw [hWQ_eval]
      have hiff : (γ + (adj ω).2.2 = 0) ↔ ((adj ω).2.2 = γ) := by
        constructor
        · intro h
          calc (adj ω).2.2 = (γ + γ) + (adj ω).2.2 := by rw [vec_add_self, zero_add]
            _ = γ + (γ + (adj ω).2.2) := by rw [add_assoc]
            _ = γ := by rw [h, add_zero]
        · intro h; rw [h, vec_add_self]
      simp only [hiff]
      split_ifs
      · rw [abs_mul, abs_mul, abs_sgn, mul_one,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
        congr 1; omega
      · simp
    simp_rw [habs]
    rw [← Equiv.sum_comp eAdj.symm]
    have hsymm : ∀ p : Vec r × Vec r × Vec (m - 2 * r), adj (eAdj.symm p) = p :=
      eAdj.apply_symm_apply
    simp_rw [hsymm, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  · -- Zero frequency dichotomy
    have h0eval := hWQ_eval 0
    have hadj0 : adj 0 = (0, 0, 0) := map_zero adj
    rw [hadj0] at h0eval
    simp only [add_zero] at h0eval
    by_cases hγ : γ = 0
    · right
      rw [h0eval, if_pos hγ, abs_mul, abs_mul, abs_sgn, mul_one,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
      congr 1; omega
    · left
      rw [h0eval, if_neg hγ, mul_zero]
  · -- Top-rank splitting when `r = n - 1` (`m - 2*r = 1`):
    intro hreq
    subst hreq
    have h1eq : 2 * n - 1 - 2 * (n - 1) = 1 := by omega
    let eOne : ZMod 2 ≃ₗ[ZMod 2] Vec (2 * n - 1 - 2 * (n - 1)) :=
      { toFun := fun j _ => j
        invFun := fun z => z ⟨0, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun z => by
          ext i
          have hi : i = ⟨0, by omega⟩ := by ext; dsimp; omega
          rw [hi]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ePair : (Vec (2 * (n - 1)) × ZMod 2) ≃ₗ[ZMod 2]
        (Vec (n - 1) × Vec (n - 1) × Vec (2 * n - 1 - 2 * (n - 1))) :=
      { toFun := fun ⟨a, j⟩ =>
          ((splitTwoMulEquiv (n - 1) a).1, (splitTwoMulEquiv (n - 1) a).2, eOne j)
        invFun := fun ⟨x, y, z⟩ => ((splitTwoMulEquiv (n - 1)).symm (x, y), eOne.symm z)
        left_inv := fun ⟨a, j⟩ => by ext <;> simp
        right_inv := fun ⟨x, y, z⟩ => by ext <;> simp
        map_add' := fun ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ => by ext <;> simp
        map_smul' := fun c ⟨a, j⟩ => by ext <;> simp [eOne] }
    let eFull := ePair.trans e0
    let p : Vec (2 * (n - 1)) → ZMod 2 := fun a =>
      let xy := splitTwoMulEquiv (n - 1) a
      dotProduct xy.1 xy.2 + dotProduct α xy.1 + dotProduct β xy.2
    let lam : ZMod 2 := γ ⟨0, by omega⟩
    refine ⟨eFull, p, lam, ?_, isBent_hyperbolic α β, fun a j => ?_⟩
    · simp [p, splitTwoMulEquiv, dotProduct]
    · have heval : eFull (a, j) =
          e0 ((splitTwoMulEquiv (n - 1) a).1, (splitTwoMulEquiv (n - 1) a).2, eOne j) := rfl
      rw [heval, hQ_eq]
      have hγj : dotProduct γ (eOne j) = lam * j := by
        have huniv : (Finset.univ : Finset (Fin (2 * n - 1 - 2 * (n - 1)))) = {⟨0, by omega⟩} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext; dsimp; omega
        simp only [dotProduct, huniv, Finset.sum_singleton, eOne, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, lam]
      rw [hγj]

/-- Pointwise Walsh supremum bound and `r = 0` linearity characterization for any quadratic
    function `Q : Vec m → ZMod 2` with `Q 0 = 0`. -/
theorem quadratic_walsh_bound {m : ℕ} (Q : Vec m → ZMod 2)
    (hQ : IsQuadratic Q) (h0 : Q 0 = 0) :
    ∃ r : ℕ, 2 * r ≤ m ∧
      (∀ ω : Vec m, |W Q ω| ≤ (2 : ℤ) ^ (m - r)) ∧
      (W Q 0 = 0 ∨ |W Q 0| = (2 : ℤ) ^ (m - r)) ∧
      (r = 0 → ∃ γ : Vec m, ∀ x : Vec m, Q x = dotProduct γ x) := by
  rcases quadratic_normal_form m Q hQ h0 with ⟨r, hr, e0, α, β, γ, hQ_eq⟩
  let adj : Vec m →ₗ[ZMod 2] (Vec r × Vec r × Vec (m - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e0 (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e0 (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e0 (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec m) (x y : Vec r) (z : Vec (m - 2 * r)),
      dotProduct ω (e0 (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e0 (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e0 (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e0 (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (m - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hWQ_eval : ∀ ω : Vec m,
      W Q ω =
        (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
          (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (m - 2 * r) else 0) := by
    intro ω
    simp only [W, walsh]
    rw [← Equiv.sum_comp e0.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (m - 2 * r)),
        sgn (Q (e0 (x, y, z))) * sgn (dotProduct ω (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := by
      intro x y z
      rw [hQ_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1; simp only [add_dotProduct]; ring
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (m - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (m - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro ω
    rw [hWQ_eval ω]
    split_ifs
    · rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), ← pow_add]
      have : r + (m - 2 * r) = m - r := by omega
      rw [this]
    · rw [mul_zero, abs_zero]; positivity
  · have h0eval := hWQ_eval 0
    have hadj0 : adj 0 = (0, 0, 0) := map_zero adj
    rw [hadj0] at h0eval
    simp only [add_zero] at h0eval
    by_cases hγ : γ = 0
    · right
      rw [h0eval, if_pos hγ, abs_mul, abs_mul, abs_sgn, mul_one,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
      congr 1; omega
    · left; rw [h0eval, if_neg hγ, mul_zero]
  · intro hr0
    subst hr0
    let γ' : Vec m := fun i => dotProduct γ (e0.symm (Pi.single i 1)).2.2
    refine ⟨γ', fun x => ?_⟩
    have hx : x = e0 (e0.symm x) := (e0.apply_symm_apply x).symm
    rcases hp : e0.symm x with ⟨x1, x2, x3⟩
    have hx1 : x1 = 0 := by ext i; exact Fin.elim0 i
    have hx2 : x2 = 0 := by ext i; exact Fin.elim0 i
    have hQx : Q x = dotProduct γ x3 := by
      rw [hx, hp, hQ_eq, hx1, hx2]; simp
    rw [hQx]
    have hx_sum : x = ∑ i : Fin m, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hx3_eq : x3 = ∑ i : Fin m, x i • (e0.symm (Pi.single i (1 : ZMod 2))).2.2 := by
      have h1 : (e0.symm x).2.2 = x3 := by rw [hp]
      rw [← h1]
      conv_lhs => rw [hx_sum, map_sum]
      ext j; simp [Prod.snd_sum, Finset.sum_apply]
    rw [hx3_eq, dotProduct_sum]
    simp_rw [dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, γ']
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _

end HypercubeUncertainty2
