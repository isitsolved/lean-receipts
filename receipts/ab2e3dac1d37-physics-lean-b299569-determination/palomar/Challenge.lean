module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ab2e3dac1d37; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Physics.Result
--   Physics.nearby
--   Physics.SignedSpin.normal
--   Limits.Spherical.q
--   Limits.Spherical.f
--   Limits.Spherical.angular
--   Limits.Static.deSitter
--   Limits.Static.Lapse
--   Limits.Static.Weak
--   Limits.Static.Twice
--   Limits.Static.Geodesic
--   Limits.Static.fraction
--   Limits.Static.velocity
--   Limits.Static.errSq
--   Limits.Static.acceleration
--   Physics.AllScales
--   Physics.Consequences
--   Physics.Tree.reading
--   Limits.Particle.Site
--   Limits.Particle.SmoothAlong
--   Limits.Particle.Hamilton
--   Limits.Particle.model
--   Limits.Particle.Mechanical
--   Limits.Slow.Solves
--   Limits.Slow.Graph
--   Physics.Pairing.Statement
--   Physics.Mass.level
--   Limits.Slow.times

theorem Physics.determination :
    Physics.Result := by
  sorry

theorem Limits.right_limit :
    (∀ (u : Dynamics.SolutionLaw.Curve),
        Physics.nearby 0 u ↔ ∀ (ε : ℝ), 0 < ε → ∃ h, 0 < h ∧ h < ε ∧ Physics.SignedSpin.normal h u) ∧
      ∀ (F : Dynamics.SolutionLaw.Velocity), Dynamics.SolutionLaw.fits (Physics.nearby 0) F ↔ F = Dynamics.SolutionLaw.weyl := by
  sorry

theorem Limits.Spherical.mass :
    ∀ (H M : ℝ),
      (∀ (r : ℝ),
          0 < r →
            have u := Limits.Spherical.q H M r;
            have g := Limits.Spherical.f H M r * deriv (Limits.Spherical.q H M) r ^ 2;
            have k := H ^ 2 + 2 * u + g / (9 * u ^ 2);
            u ≠ 0 → k = (r ^ 2)⁻¹ ∧ r = (√k)⁻¹ ∧ M = u * (√k)⁻¹ ^ 3) ∧
        ((∃ B, ∀ᶠ (r : ℝ) in nhdsWithin 0 (Set.Ioi 0), |Limits.Spherical.angular H M r| ≤ B) ↔ M = 0) := by
  sorry

theorem Limits.Static.deSitter_lap :
    ∀ (β c r : ℝ),
      0 < c →
        ∀ (hr : (β / c * r) ^ 2 < 1),
          have J := Limits.Static.deSitter (β / c) r hr;
          J.ricci00 = -3 * (β / c) ^ 2 * J.N ^ 2 ∧
            J.potential (1 / c ^ 2) = -(β ^ 2 * r ^ 2) / 2 ∧ J.lap (1 / c ^ 2) = -3 * β ^ 2 + 4 * β ^ 4 * r ^ 2 / c ^ 2 := by
  sorry

theorem Limits.Static.criteria :
    ∀ {ι : Type u_1} [inst : Fintype ι] {α : Type u_2} {l : Filter α} {d s w b : α → ℝ}
      {J : α → Limits.Static.Lapse ι},
      Limits.Static.Weak l d s w J →
        (∀ᶠ (x : α) in l, (J x).Source (d x) (s x) (w x) (b x)) →
          (Filter.Tendsto (fun x => (J x).lap (d x) + (J x).N ^ 2 * (b x / d x) - s x) l (nhds 0) ↔
              Filter.Tendsto w l (nhds 0)) ∧
            (Filter.Tendsto (fun x => (J x).lap (d x) + b x / d x - s x) l (nhds 0) ↔
                Filter.Tendsto (fun x => w x - 2 * (J x).potential (d x) * b x) l (nhds 0)) ∧
              (Filter.Tendsto (fun x => (J x).lap (d x) - s x) l (nhds 0) ↔
                Filter.Tendsto (fun x => w x - (J x).N ^ 2 * (b x / d x)) l (nhds 0)) := by
  sorry

theorem Limits.Static.slow_limit :
    ∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] {l : Filter α}
      {J : α → Limits.Static.Lapse ι} {d u : α → ℝ} {x : α → ι → ℝ → ℝ} {t : α → ℝ → ℝ},
      (∀ᶠ (z : α) in l,
          0 < d z ∧
            Limits.Static.Twice (t z) (u z) ∧
              deriv (t z) (u z) ≠ 0 ∧
                (∀ (i : ι), Limits.Static.Twice (x z i) (t z (u z))) ∧
                  Limits.Static.Geodesic (J z) (d z) (x z) (t z) (u z)) →
        Filter.Tendsto (fun z => Limits.Static.fraction (J z) (d z) (Limits.Static.velocity (x z) (t z (u z)))) l (nhds 0) →
          (∃ M, ∀ᶠ (z : α) in l, (J z).gradSq (d z) ≤ M) →
            Filter.Tendsto (fun z => Limits.Static.errSq (J z) (d z) (Limits.Static.acceleration (x z) (t z (u z)))) l
              (nhds 0) := by
  sorry

theorem Limits.Static.poisson_from_tree :
    ∀ (z : Physics.AllScales),
      Physics.Consequences z →
        ∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] {l : Filter α} {d s w h : α → ℝ} {J : α → Limits.Static.Lapse ι},
          Limits.Static.Weak l d s w J →
            (∀ᶠ (i : α) in l, (J i).Source (d i) (s i) (w i) (3 * h i ^ 2)) →
              (Filter.Tendsto
                  (fun i =>
                    (J i).lap (d i) +
                        (J i).N ^ 2 * ((√((9 * Physics.Tree.reading (z.1 (h i)).coefficient - 3) / 2) - 3) / d i) -
                      s i)
                  l (nhds 0) ↔
                Filter.Tendsto w l (nhds 0)) := by
  sorry

theorem Limits.Static.vacuum_lap :
    ∀ (z : Physics.AllScales),
      Physics.Consequences z →
        ∀ {α : Type u_1} {l : Filter α} {d h : α → ℝ} {J : α → Limits.Static.Lapse (Fin 3)} {β : ℝ},
          Limits.Static.Weak l d 0 0 J →
            (∀ᶠ (i : α) in l,
                ∃ v ∈ (z.1 (h i)).patches,
                  ∃ x ∈ v.U,
                    (J i).ricci00 =
                      (J i).N ^ 2 *
                        FieldTheory.Cartan.curvatureRicci (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) 0 0) →
              (Filter.Tendsto (fun i => (J i).lap (d i)) l (nhds (-3 * β ^ 2)) ↔
                Filter.Tendsto (fun i => h i ^ 2 / d i) l (nhds (β ^ 2))) := by
  sorry

theorem Limits.Particle.trajectory_iff :
    ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
      {m q : ℝ} {A : Limits.Particle.Site V → V} {U φ : Limits.Particle.Site V → ℝ} {x v p : ℝ → V},
      0 < m →
        Limits.Particle.SmoothAlong A U φ x →
          (Limits.Particle.Hamilton (Limits.Particle.model m q U) A φ x v p ↔
            Limits.Particle.Mechanical A U φ m q x v ∧ ∀ (t : ℝ), p t = m • v t + q • A (t, x t)) := by
  sorry

theorem Limits.Slow.solution_iff :
    ∀ {ι : Type u_1} {e : ι → ℝ} (ψ : ℝ → ↥(lp (fun x => ℂ) 2)),
      Limits.Slow.Solves e ψ ↔
        (∃ g, Limits.Slow.Graph e (ψ 0) g) ∧ ∀ (t : ℝ), ψ t = FieldTheory.Vacuum.Evolution.act e t (ψ 0) := by
  sorry

theorem Limits.Slow.spin_to_slow :
    ∀ (z : Physics.AllScales),
      Physics.Consequences z →
        ∀ (H : ℝ),
          ∀ C ∈ (z.1 H).scalars,
            ∃! p,
              Equilibrium.Round.readsPair C p ∧
                Physics.Pairing.Statement ↑p.2 ∧
                  ∀ (f : ↥(lp (fun x => ℂ) 2)) (T : ℝ),
                    have m := √↑p.2;
                    TendstoUniformlyOn
                      (fun c t =>
                        FieldTheory.Vacuum.Evolution.phase (-(m * c ^ 2)) t •
                          FieldTheory.Vacuum.Evolution.act (fun k => √(Physics.Mass.level k (m * c))) (c * t) f)
                      (fun t =>
                        FieldTheory.Vacuum.Evolution.act (fun k => FieldTheory.Vacuum.WeylBasis.omega k ^ 2 / (2 * m)) t f)
                      Filter.atTop (Limits.Slow.times T) := by
  sorry

end