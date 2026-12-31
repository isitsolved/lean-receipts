import Limits
import Lean

/- Independent consumers of the determination and its limiting equations. -/
open Physics Single Equilibrium.Heat Foundation.Root
universe u v

example (z : AllScales) : z ∈ models raw ↔ z = determinedLaw :=
  Physics.determination.{0,0}.direct.answer z

example {L : Type u} {G : Type v} (S : Consequence L G) :
    Determination (source S) (rows S) ↔ ∃ x : G × L, S.consistent x.1 ∧ S.valid x.1 x.2 :=
  (Physics.determination.{u,v}.systems S).1

example : ∃! law : Candidate, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Candidate), z ∈ physicalModels S ↔ S.MU ∧ z = law :=
  Physics.determination.{u,v}.oneLaw

example : ∃! law : AllScales, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : AllScales), z ∈ models (rows S) ↔ S.MU ∧ z = law :=
  Physics.determination.{u,v}.continuedLaw

example (h : ℝ) : (∃! H : Cal, (fixedLaw.1 H, fixedLaw.2 H) = (atScale h, resolved)) ↔ h ≠ 0 :=
  (Physics.determination.{0,0}.intrinsic h).representative

example {L G : Type} (S : Consequence L G) (T x y : ℝ) :
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y :=
  Physics.determination.{0,0}.threeReadings S T x y

open Limits.Static in
example (β c r : ℝ) (hc : 0 < c) (hr : (β/c*r)^2 < 1) :
    (deSitter (β/c) r hr).lap (1/c^2) = -3*β^2 + 4*β^4*r^2/c^2 :=
  (deSitter_lap β c r hc hr).2.2

open Limits.Slow FieldTheory.Vacuum.Evolution in
open scoped lp in
example {ι : Type} (e : ι → ℝ) (ψ : ℝ → ℓ²(ι, ℂ)) :
    Solves e ψ ↔ (∃ g, Graph e (ψ 0) g) ∧ ∀ t, ψ t = act e t (ψ 0) :=
  solution_iff ψ

example : Set.BijOn Pairing.exchange Rotation.clockGrade Rotation.wordGrade :=
  Physics.determination.{0,0}.rotation.grades

open Physics.Response Real in
example (b : Temp) {z} (h : Gauge.unitPoint z) :
    changeOfMean resolved b z π π = -32 * (contrast b : ℂ)/54 :=
  (Physics.determination.{0,0}.pulse.readings b h).2.2.2

open Physics.FreeFall Real in
example (H T : ℝ) : Temperature H T ↔ 0 < H ∧ T = H/(2*π) :=
  Physics.determination.{0,0}.freeFall.temperature H T

example : Transfer.Law := Physics.determination.{0,0}.transfer

example (x : FieldTheory.Vacuum.PolynomialDensity.Round 4 1) (n : ℕ) :
    Set.BijOn (Affine.frameJet x) (Affine.segment n) Set.univ ↔ n = 1 :=
  ((Physics.determination.{0,0}.direct.physics _
    ((Physics.determination.{0,0}.direct.answer _).mpr rfl)).affine.cutoff).2.2 x n

example : Closure.GaugeLift 3 := Physics.determination.{0,0}.gaugeLift

open Lean in
run_cmd do
  let axioms ← collectAxioms `Physics.determination
  unless axioms.qsort Name.lt == #[`propext, `Classical.choice, `Quot.sound].qsort Name.lt do
    throwError "Unexpected determination axioms {axioms}"
  IO.println s!"Determination axioms {axioms}"

  for n in #[
    `Limits.right_limit, `Limits.Spherical.mass,
    `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
    `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
    `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow] do
    let deps ← collectAxioms n
    unless deps.all (fun a => axioms.contains a) do
      throwError "Unexpected axioms for {n} {deps}"
    IO.println s!"{n} axioms {deps}"
