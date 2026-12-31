import Physics.Dimension.Uniqueness

section
/-!
One structure for the entire marked comparison, simultaneously at all scales.

The question is the existing reference dimension test and the four original
report tests. The latter already use five-label coordinates. We check the
dimension independently, then identify the vacuum of the successful comparison
with the patches of this very same report.

An answer is a function with no cross-scale invariance built into its type.
Equality retains *all* scalar covariances and vacuum patches. The proposed
product representation must hold in both directions on every original tuple.
Nothing in the definition of Exact mentions the proposed solution.
-/
namespace Dynamics.OneStructure
noncomputable section
open Single Single.Dimension FieldTheory.Vacuum.FieldEvolution

/-- All fields are free. In particular a candidate can propose empty sets. -/
@[ext] structure Form where
  labels : ℕ
  pair : Mat × Mat
  scalars : Set Cov
  coefficient : ℝ
  planes : Planes
  patches : Set Patch
  output : Output

def Form.admits (s : Form) (n : ℕ) (r : Result) : Prop :=
  n = s.labels ∧ r.1 = s.pair ∧ r.2.1 ∈ s.scalars ∧
  r.2.2.1.coefficient = s.coefficient ∧ r.2.2.1.planes = s.planes ∧
  r.2.2.1.patch ∈ s.patches ∧ r.2.2.2 = s.output

/-- d counts dimensions above two. The dimension test is independent of
the type of the report. Both comparisons keep the same scale. -/
def joint (h : Cal) (n : ℕ) (r : Result) : Prop :=
  (∃ d : ℕ, n = d + 3 ∧ Pass (reference h d)) ∧ r ∈ tests h

def Exact (L : Cal → Form) : Prop :=
  ∀ h n r, joint h n r ↔ (L h).admits n r

/-- A concrete answer, introduced only after specifying the question. -/
def explicitLaw (h : Cal) : Form where
  labels := 5
  pair := ground
  scalars := Observables.massiveCovariances 5
  coefficient := -(h.val ^ 2)
  planes := standard
  patches := {v | einstein ground (-(h.val ^ 2)) v}
  output := (fieldEvolution, Observables.spectralPrediction)

theorem label_iff (h : Cal) (n : ℕ) :
    (∃ d : ℕ, n = d + 3 ∧ Pass (reference h d)) ↔ n = 5 := by
  constructor
  · rintro ⟨d, hn, hd⟩
    exact hn.trans ((reference_dimension h d).mp hd)
  · intro hn
    exact ⟨2, hn, (reference_dimension h 2).mpr rfl⟩

theorem explicit_exact : Exact explicitLaw := by
  rintro h n ⟨p, C, ⟨a, R, v⟩, y⟩
  rw [joint, label_iff, Single.equality]
  change (n = 5 ∧ p = ground ∧ family h C ∧
    (a = -(h.val ^ 2) ∧ R = standard ∧ einstein p a v) ∧
    y = (fieldEvolution, Observables.spectralPrediction)) ↔
    (n = 5 ∧ p = ground ∧ C ∈ Observables.massiveCovariances 5 ∧
    a = -(h.val ^ 2) ∧ R = standard ∧ einstein ground (-(h.val ^ 2)) v ∧
    y = (fieldEvolution, Observables.spectralPrediction))
  rw [family_iff]
  constructor
  · rintro ⟨hn, rfl, hc, ⟨rfl, hr, hv⟩, hy⟩
    exact ⟨hn, rfl, hc, rfl, hr, hv, hy⟩
  · rintro ⟨hn, rfl, hc, rfl, hr, hv, hy⟩
    exact ⟨hn, rfl, hc, ⟨rfl, hr, hv⟩, hy⟩

/-- Nonemptiness is proved from the original tests before comparing any
two proposed laws. -/
theorem attained (h : Cal) : ∃ n r, joint h n r := by
  obtain ⟨r, hr⟩ := (Single.determination h).2.1
  exact ⟨5, r, (label_iff h 5).mpr rfl, hr⟩

/-- A nonempty product determines its factors. Recover each proposed set
by varying that coordinate alone, with an actual witness for all others. -/
theorem recover {s t : Form} (same : ∀ n r, s.admits n r ↔ t.admits n r)
    (witness : ∃ n r, s.admits n r) : s = t := by
  obtain ⟨n, ⟨p, C, ⟨a, R, v⟩, y⟩, hs⟩ := witness
  have ht := (same n (p, C, ⟨a, R, v⟩, y)).mp hs
  obtain ⟨ns, ps, cs, as', rs, vs, ys⟩ := hs
  obtain ⟨nt, pt, ct, at', rt, vt, yt⟩ := ht
  refine Form.ext (ns.symm.trans nt) (ps.symm.trans pt) ?_
    (as'.symm.trans at') (rs.symm.trans rt) ?_ (ys.symm.trans yt)
  · apply Set.ext
    intro B
    have h := same n (p, B, ⟨a, R, v⟩, y)
    exact ⟨fun hb => (h.mp ⟨ns, ps, hb, as', rs, vs, ys⟩).2.2.1,
      fun hb => (h.mpr ⟨nt, pt, hb, at', rt, vt, yt⟩).2.2.1⟩
  · apply Set.ext
    intro u
    have h := same n (p, C, ⟨a, R, u⟩, y)
    exact ⟨fun hu => (h.mp ⟨ns, ps, cs, as', rs, hu, ys⟩).2.2.2.2.2.1,
      fun hu => (h.mpr ⟨nt, pt, ct, at', rt, hu, yt⟩).2.2.2.2.2.1⟩

theorem exact_iff (L : Cal → Form) : Exact L ↔ L = explicitLaw := by
  constructor
  · intro e
    funext h
    apply recover (fun n r => (e h n r).symm.trans (explicit_exact h n r))
    obtain ⟨n, r, hr⟩ := attained h
    exact ⟨n, r, (e h n r).mp hr⟩
  · rintro rfl
    exact explicit_exact

end
end Dynamics.OneStructure
end

section
/-!
From dimension-dependent data to one exact law.

Before dimension selection the matrices have size d+3, the scalar covariance
lives on its own sphere, and the field belongs to that dimension's reference
comparison. One admissible response must accept that field. No hypothesis
selects a dimension, a distinguished response, a matrix or a covariance.

The comparison theorem supplies the change of type. Only after this step do
we use the five-label operators of the original question. This reordering
preserves every passing tuple in both directions.
-/
namespace Dynamics.OneStructure
noncomputable section
open Single Single.Dimension MeasureTheory FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Foundation

abbrev Index (d : ℕ) := Fin (d+3)
abbrev M (d : ℕ) := Matrix (Index d) (Index d) ℝ
abbrev Waves (d : ℕ) := Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Index d)))
abbrev Operator (d : ℕ) := Waves d →L[ℂ] Waves d
abbrev Start (h : Cal) (d : ℕ) :=
  (M d × M d) × Operator d × (reference h d).Field

def readings (h : Cal) (d : ℕ) (p : M d × M d) : Prop :=
  ((∀ i, 0 < p.1 i i) ∧ ∀ i j, (p.1 i j)^2 = if i = j then 1 else 0) ∧
  PermInvariant (m := d) p.2 ∧ Function.Involutive (euclideanAction (m := d) p.2) ∧
  twoComponents (Metric.sphere (0 : EuclideanSpace ℝ (Index d)) h.val⁻¹ ∩
    (fixed (euclideanAction (m := d) p.2) : Set (EuclideanSpace ℝ (Index d)))ᶜ)

theorem readings_iff (h : Cal) (d : ℕ) (p : M d × M d) :
    readings h d p ↔ p = (1, thetaMatrix (m := d)) := by
  have t := Set.ext_iff.mp (reflection_determination (m := d) (inv_pos.mpr h.property)) p.2
  change _ ↔ p.2 = thetaMatrix (m := d) at t
  unfold readings
  rw [gram_identity, Prod.ext_iff]
  exact and_congr_right fun _ => t

/-- The field and the tested response belong to the same comparison. -/
def begins (h : Cal) (d : ℕ) (x : Start h d) : Prop :=
  readings h d x.1 ∧ x.2.1 ∈ Observables.acceptedCovariances (0 : Index d) ∧
    ∃ b : (reference h d).Response,
      (reference h d).admissible b ∧ (reference h d).vacuum b x.2.2

theorem selected (h : Cal) (d : ℕ) (hd : Pass (reference h d)) : d = 2 :=
  Nat.add_right_cancel (show d+3 = 2+3 from (reference_dimension h d).mp hd)

/-- Cast the actual matrices, covariance and field together. -/
def transport (h : Cal) (d : ℕ) (hd : Pass (reference h d)) : Start h d ≃ Start h 2 :=
  Equiv.cast (congrArg (Start h) (selected h d hd))

theorem starts_iff (h : Cal) (x : Start h 2) :
    begins h 2 x ↔ seed h x.1 ∧ ScalarTest x.1 x.2.1 ∧ vacuum h x.2.2.val := by
  obtain ⟨p,C,v⟩ := x
  change (readings h 2 p ∧ C ∈ Observables.acceptedCovariances (0 : Ix) ∧
    ∃ b : (four h).Response, (four h).admissible b ∧ (four h).vacuum b v) ↔
    (seed h p ∧ ScalarTest p C ∧ vacuum h v.val)
  rw [readings_iff, seed_iff, vacuum_iff]
  change (p = ground ∧ _) ↔ (p = ground ∧ _)
  apply and_congr_right
  rintro rfl
  rw [scalar_iff h C, family_iff h C, Observables.scalarCovarianceFibre (0 : Ix) (by decide)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,hb,hv⟩
    exact (fourVacuum h b hb v).mp hv
  · intro hv
    obtain ⟨b,hb⟩ := (fourPass h).1
    exact ⟨b,hb,(fourVacuum h b hb v).mpr hv⟩

/-- The remaining tests read the transported objects directly. -/
def finishes (h : Cal) (x : Start h 2) (r : Result) : Prop :=
  r.1 = x.1 ∧ r.2.1 = x.2.1 ∧ r.2.2.1.patch = x.2.2.val ∧
  readCoefficient h x.2.1 r.2.2.1.coefficient ∧
  readPlanes x.1 x.2.1 r.2.2.1.planes ∧ dynamics r.2.2.1.planes r.2.2.2

def cascade (h : Cal) (n : ℕ) (r : Result) : Prop :=
  ∃ (d : ℕ) (x : Start h d) (hd : Pass (reference h d)),
    n = d+3 ∧ begins h d x ∧ finishes h (transport h d hd x) r

/-- No reports lost or added by performing the comparison first. -/
theorem cascade_iff (h : Cal) (n : ℕ) (r : Result) : cascade h n r ↔ joint h n r := by
  obtain ⟨p,C,⟨a,R,v⟩,y⟩ := r
  rw [joint, label_iff]
  change _ ↔ (n = 5 ∧ seed h p ∧ ScalarTest p C ∧
    (readCoefficient h C a ∧ readPlanes p C R ∧ vacuum h v) ∧ dynamics R y)
  constructor
  · rintro ⟨d,x,hd,hn,hx,hf⟩
    have e := selected h d hd
    subst d
    change finishes h x (p,C,⟨a,R,v⟩,y) at hf
    obtain ⟨hs,hc,hv⟩ := (starts_iff h x).mp hx
    change p = x.1 ∧ C = x.2.1 ∧ v = x.2.2.val ∧ readCoefficient h x.2.1 a ∧
      readPlanes x.1 x.2.1 R ∧ dynamics R y at hf
    obtain ⟨rfl,rfl,rfl,ha,hR,hy⟩ := hf
    exact ⟨hn,hs,hc,⟨ha,hR,hv⟩,hy⟩
  · rintro ⟨hn,hs,hc,⟨ha,hR,hv⟩,hy⟩
    let x : Start h 2 := (p,C,⟨v,hv.1⟩)
    exact ⟨2,x,fourPass h,hn,(starts_iff h x).mpr ⟨hs,hc,hv⟩,rfl,rfl,rfl,ha,hR,hy⟩

/-- The same single law, with no fixed dimension as an input to the
initial tests. All scales and all original tuples are quantified. -/
def Describes (L : Cal → Form) : Prop :=
  ∀ h n r, cascade h n r ↔ (L h).admits n r

theorem identifies (L : Cal → Form) : Describes L ↔ L = explicitLaw := by
  rw [← exact_iff]
  exact ⟨fun e h n r => (cascade_iff h n r).symm.trans (e h n r),
         fun e h n r => (cascade_iff h n r).trans (e h n r)⟩

theorem one_cascade :
    (∃! L : Cal → Form, Describes L) ∧
    (∀ h, ∃ n r, cascade h n r) := by
  refine ⟨⟨explicitLaw, (identifies _).mpr rfl, fun L e => (identifies L).mp e⟩, ?_⟩
  intro h
  obtain ⟨n,r,hr⟩ := attained h
  exact ⟨n,r,(cascade_iff h n r).mpr hr⟩

end
end Dynamics.OneStructure
end

section
namespace Dynamics.Opening
noncomputable section
open FieldTheory.Foundation
open scoped BigOperators Matrix

variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "Mat" => Matrix I I ℝ

/-- A canonical numerical encoding on formal labels. The average is
normalized counting over *all* binary truth tables. This is an explicit
construction of the readings, with no choice of an inference witness. -/
def sign (f : I → Bool) (i : I) : ℝ := if f i then 1 else -1

def toggle (i : I) (f : I → Bool) : I → Bool :=
  fun k => if k = i then !(f k) else f k

def toggleAt (i : I) : Equiv.Perm (I → Bool) :=
  let inv : Function.Involutive (toggle i) := by
    intro f
    funext j
    by_cases h : j = i <;> simp [toggle, h]
  ⟨toggle i, toggle i, inv, inv⟩

def reading (i j : I) : ℝ :=
  (∑ f : I → Bool, sign f i * sign f j) / (Fintype.card (I → Bool) : ℝ)

theorem reading_delta (i j : I) : reading i j = if i = j then 1 else 0 := by
  unfold reading
  by_cases e : i = j
  · subst j
    have sq (f : I → Bool) : sign f i * sign f i = 1 := by
      unfold sign
      split <;> norm_num
    simp [sq]
  · have flip (f : I → Bool) :
        sign (toggleAt i f) i * sign (toggleAt i f) j = -(sign f i * sign f j) := by
      change sign (toggle i f) i * sign (toggle i f) j = _
      cases h : f i <;> cases k : f j <;> simp [sign, toggle, Ne.symm e, h, k]
    have sum := Equiv.sum_comp (toggleAt i) (fun f => sign f i * sign f j)
    simp only [flip, Finset.sum_neg_distrib] at sum
    have zero : (∑ f : I → Bool, sign f i * sign f j) = 0 := by linarith
    rw [zero, zero_div, ite_eq_right e]

end
end Dynamics.Opening
end

section
namespace Dynamics.SignedExtension
noncomputable section
open FrameBoost FrameBoost.Slice FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Single Single.Dimension Dynamics.OneStructure
open scoped ComplexOrder

abbrev FieldState := State FieldAlgebra

def signed (φ : FieldState) : Prop :=
  φ 1 = 1 ∧ ∀ k (z : ℂ),
    φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
      if 0 < omega k then ((‖z • completedBasis k‖ ^ 2 : ℝ) : ℂ) else 0

theorem original : ∃! φ : FieldState, signed φ :=
  FieldTheory.Vacuum.ModeReadings.completed_signed_determination

/-- The candidate state itself is retained, even before imposing any test. -/
def predictionOf (φ : FieldState) : Observables.Prediction :=
  ⟨fun _ => dirac, φ, fun u => φ (field u * star (field u))⟩

theorem core_exact (φ : FieldState) (p : Observables.Prediction) :
    (Observables.consistent p ∧ p.state = φ) ↔ signed φ ∧ p = predictionOf φ := by
  constructor
  · rintro ⟨hp, rfl⟩
    have lifted : Observables.consistent (predictionOf p.state) :=
      ⟨fun _ => (instant _ _).mpr rfl, hp.2.1, fun _ => rfl⟩
    exact ⟨hp.2.1, ((Observables.predictionFibre.1 p).mp hp).trans
      ((Observables.predictionFibre.1 _).mp lifted).symm⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨⟨fun _ => (instant _ _).mpr rfl, hs, fun _ => rfl⟩, rfl⟩

theorem dynamics_iff (y : Output) :
    dynamics standard y ↔ Observables.consistent y.2 ∧ y.1 = fieldEvolution := by
  obtain ⟨α,p⟩ := y
  change dynamics standard (α,p) ↔ Observables.consistent p ∧ α = fieldEvolution
  constructor
  · rintro ⟨ht,hc,ho,hw⟩
    have sl (t : strip) := (test_iff _ _).mp (ht t)
    have he : α = fieldEvolution := (carries_iff p.evolution sl α).mp hc
    change oneSided α p.state at ho
    rw [he] at ho
    exact ⟨⟨sl, (ground_iff _).mp ho, hw⟩, he⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨fun t => (test_iff _ _).mpr (hp.1 t),
      (carries_iff p.evolution hp.1 _).mpr rfl, (ground_iff _).mpr hp.2.1, hp.2.2⟩

def extend (φ : FieldState) : Output := (fieldEvolution, predictionOf φ)

theorem full_exact (φ : FieldState) (y : Output) :
    (dynamics standard y ∧ y.2.state = φ) ↔ signed φ ∧ y = extend φ := by
  rw [dynamics_iff]
  constructor
  · rintro ⟨⟨hp,ha⟩,he⟩
    obtain ⟨hs,hp'⟩ := (core_exact φ _).mp ⟨hp,he⟩
    exact ⟨hs,Prod.ext ha hp'⟩
  · rintro ⟨hs,rfl⟩
    exact ⟨⟨((core_exact φ _).mpr ⟨hs,rfl⟩).1,rfl⟩,rfl⟩

def kinematics (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry) : Prop :=
  (∃ d : ℕ, n = d+3 ∧ Pass (reference h d)) ∧
    seed h p ∧ ScalarTest p C ∧ compareGeometry h p C g

theorem joint_exact (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (φ : FieldState) (y : Output) :
    (cascade h n (p,C,g,y) ∧ y.2.state = φ) ↔
    (kinematics h n p C g ∧ signed φ ∧ y = extend φ) := by
  rw [cascade_iff, Dynamics.OneStructure.joint]
  change (((∃ d : ℕ, n = d+3 ∧ Pass (reference h d)) ∧
      seed h p ∧ ScalarTest p C ∧ compareGeometry h p C g ∧ dynamics g.planes y) ∧
      y.2.state = φ) ↔ _
  have planes (hp : seed h p) (hc : ScalarTest p C) (hg : compareGeometry h p C g) :
      g.planes = standard := by
    rw [(seed_iff h p).mp hp] at hc hg
    exact ((geometry_iff h C g ((scalar_iff h C).mp hc)).mp hg).2.1
  constructor
  · rintro ⟨⟨hn,hp,hc,hg,hy⟩,he⟩
    rw [planes hp hc hg] at hy
    exact ⟨⟨hn,hp,hc,hg⟩, (full_exact φ y).mp ⟨hy,he⟩⟩
  · rintro ⟨⟨hn,hp,hc,hg⟩,hs,eq⟩
    obtain ⟨hy,he⟩ := (full_exact φ y).mpr ⟨hs,eq⟩
    rw [← planes hp hc hg] at hy
    exact ⟨⟨hn,hp,hc,hg,hy⟩,he⟩

/-- Both directions, including all choices of covariance and vacuum patch. -/
theorem conservative (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (φ : FieldState) :
    (kinematics h n p C g ∧ signed φ) ↔
    ∃! y : Output, cascade h n (p,C,g,y) ∧ y.2.state = φ := by
  have e := joint_exact h n p C g φ
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨extend φ, (e _).mpr ⟨hp,hs,rfl⟩, fun y hy => ((e y).mp hy).2.2⟩
  · rintro ⟨y,hy,_⟩
    obtain ⟨hp,hs,_⟩ := (e y).mp hy
    exact ⟨hp,hs⟩

/-- No vacuity on any scale. -/
theorem realized (h : Cal) : ∃ n p C g φ, kinematics h n p C g ∧ signed φ := by
  obtain ⟨n,⟨p,C,g,y⟩,hy⟩ := one_cascade.2 h
  obtain ⟨hp,hs,_⟩ := (joint_exact h n p C g y.2.state y).mp ⟨hy,rfl⟩
  exact ⟨n,p,C,g,y.2.state,hp,hs⟩

end
end Dynamics.SignedExtension
end

section
namespace Dynamics.SolutionLaw
noncomputable section
open FrameBoost FrameBoost.Slice FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Evolution
open FieldTheory.Vacuum.WeylBridge FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.WeylOccupation
open Single Dynamics.SignedExtension
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

abbrev Curve := ℝ → Spinor
abbrev Velocity := strip → Spinor → Spinor

def solution (h : Cal) (u : Curve) : Prop :=
  let w := fun t => (1 / (h.val * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    geometricCauchy (h.val * Real.cos t.val : ℝ) (h.val * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0

/-- Inclusion of solution curves suffices. We do not require equality
of the candidate's solution set with the geometric solution set. -/
def fits (P : Curve → Prop) (F : Velocity) : Prop :=
  ∀ u, P u → ∀ t : strip, HasDerivAt u (F t (u t.val)) t.val

def reaches (P : Curve → Prop) : Prop :=
  ∀ (t : strip) (x : Spinor), ∃ u, P u ∧ u t.val = x

def weyl : Velocity := fun _ x => (-Complex.I) • dirac x

theorem transport (h : Cal) (u : Curve) :
    solution h u ↔ ∀ t : strip, HasDerivAt u (weyl t (u t.val)) t.val := by
  constructor
  · intro g t
    obtain ⟨a,b,du,dv,eq⟩ := g t
    obtain ⟨z,dz,e⟩ := deSitter_cauchy_equivalence h.property
      (Real.cos_pos_of_mem_Ioo t.property) du
    rw [dz.unique dv] at e
    have step : a = weyl t (u t.val) := by
      unfold weyl
      exact (eq_neg_of_add_eq_zero_left (e.mp eq)).trans (neg_smul Complex.I (dirac (u t.val))).symm
    rwa [← step]
  · intro g t
    obtain ⟨z,dz,e⟩ := deSitter_cauchy_equivalence h.property
      (Real.cos_pos_of_mem_Ioo t.property) (g t)
    refine ⟨_,_,g t,dz,e.mpr ?_⟩
    exact (congrArg (fun a => a + Complex.I • dirac (u t.val))
      (neg_smul Complex.I (dirac (u t.val)))).trans (neg_add_cancel _)

/-- Algebraic span, not a density argument. No continuity of an unknown
velocity is used. The translated phase starts from any requested slice. -/
theorem through (τ : ℝ) (x : Spinor) :
    ∃ u : Curve, u τ = x ∧ ∀ t : ℝ, HasDerivAt u ((-Complex.I) • dirac (u t)) t := by
  have hx : x ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k,rfl⟩ := h
    refine ⟨fun t => (phase (omega k) t * phase (omega k) (-τ)) • coreMode k,?_,?_⟩
    · change (phase (omega k) τ * phase (omega k) (-τ)) • coreMode k = _
      rw [← phase_add,add_neg_cancel,phase_zero]
      exact one_smul ℂ (coreMode k)
    · intro t
      rw [map_smul,coreMode_frequency,smul_smul,smul_smul]
      have a := (mode_derivative (omega k) t (phase (omega k) (-τ))).smul_const (coreMode k)
      convert a using 1
      congr 1
      ring
  | zero =>
    refine ⟨fun _ => 0,rfl,fun t => ?_⟩
    rw [map_zero,smul_zero (A:=Spinor) (-Complex.I)]
    exact hasDerivAt_const _ _
  | add x y _ _ a b =>
    obtain ⟨u,hu,du⟩ := a
    obtain ⟨v,hv,dv⟩ := b
    refine ⟨fun t => u t + v t,by simp only [hu,hv],fun t => ?_⟩
    rw [map_add,smul_add]
    exact (du t).add (dv t)
  | smul c x _ a =>
    obtain ⟨u,hu,du⟩ := a
    refine ⟨fun t => c • u t,by simp only [hu],fun t => ?_⟩
    rw [map_smul,smul_comm]
    exact (du t).const_smul c

theorem coverage (h : Cal) : reaches (solution h) := by
  intro t x
  obtain ⟨u,e,d⟩ := through t.val x
  exact ⟨u,(transport h u).mpr (fun s => d s.val),e⟩

theorem determined (h : Cal) (F : Velocity) :
    fits (solution h) F ↔ F = weyl := by
  constructor
  · intro pass
    funext t x
    obtain ⟨u,hu,rfl⟩ := coverage h t x
    exact (pass u hu t).unique ((transport h u).mp hu t)
  · rintro rfl u hu
    exact (transport h u).mp hu

theorem boost (h : Cal) (G : strip → Op) :
    fits (solution h) (fun t x => (-Complex.I) • G t x) ↔
      ∀ t, SliceTest (G t) (slope t.val) := by
  rw [determined]
  constructor
  · intro e t
    apply (instant _ _).mpr
    apply LinearMap.ext
    intro x
    exact smul_right_injective Spinor (neg_ne_zero.mpr Complex.I_ne_zero)
      (congrFun (congrFun e t) x)
  · intro g
    funext t x
    rw [(instant _ _).mp (g t)]
    rfl

abbrev Report := Velocity × FieldState × (FullSpinor → ℂ)

def agrees (h : Cal) (r : Report) : Prop :=
  fits (solution h) r.1 ∧ signed r.2.1 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def underlying (p : Observables.Prediction) : Report :=
  (fun t x => (-Complex.I) • p.evolution t x, p.state, p.weight)

theorem same_test (h : Cal) (p : Observables.Prediction) :
    agrees h (underlying p) ↔ Observables.consistent p := by
  change (fits (solution h) (fun t x => (-Complex.I) • p.evolution t x) ∧
    signed p.state ∧ ∀ u, p.weight u = p.state (field u * star (field u))) ↔ _
  rw [boost]
  exact Iff.rfl

theorem all_reports (h : Cal) (r : Report) :
    agrees h r ↔ r = underlying Observables.spectralPrediction := by
  constructor
  · rintro ⟨a,b,c⟩
    let p : Observables.Prediction := ⟨fun _ => dirac,r.2.1,r.2.2⟩
    have good : Observables.consistent p := ⟨fun _ => (instant _ _).mpr rfl,b,c⟩
    rw [← (Observables.predictionFibre.1 p).mp good]
    exact Prod.ext ((determined h r.1).mp a) rfl
  · rintro rfl
    exact (same_test h _).mpr ((Observables.predictionFibre.1 _).mpr rfl)

end
end Dynamics.SolutionLaw
end

section
namespace Equilibrium
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SignedExtension Dynamics.SolutionLaw
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

/-- K specifies which normalized single-mode readings are retained. -/
def reads (K : Set Mode) (φ : FieldState) : Prop :=
  φ 1 = 1 ∧ ∀ k ∈ K, φ (algebraMode k * star (algebraMode k)) =
    if 0 < omega k then 1 else 0

def passes (P : Curve → Prop) (K : Set Mode) (r : Report) : Prop :=
  fits P r.1 ∧ reads K r.2.1 ∧ ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

theorem original_readings (φ : FieldState) : reads Set.univ φ ↔ signed φ := by
  unfold reads signed
  simp only [Set.mem_univ, forall_true_left, normalized_iff_scaled]

theorem full (h : Cal) (r : Report) :
    passes (solution h) Set.univ r ↔ agrees h r := by
  rw [passes, original_readings, agrees]

/-- One actual answer. Introduced separately from the candidate test. -/
def answer : Report := underlying Observables.spectralPrediction

theorem complete (h : Cal) (r : Report) :
    passes (solution h) Set.univ r ↔ r = answer :=
  (full h r).trans (all_reports h r)

/-- Exact extension: keep the very state and add only its velocity and weights. -/
theorem extend (h : Cal) (φ : FieldState) :
    signed φ ↔ ∃! r : Report, passes (solution h) Set.univ r ∧ r.2.1 = φ := by
  have ha := (complete h answer).mpr rfl
  constructor
  · intro hs
    obtain ⟨_,_,uniq⟩ := original
    have he := (uniq _ ((original_readings _).mp ha.2.1)).trans (uniq _ hs).symm
    exact ⟨answer,⟨ha,he⟩,fun r hr => (complete h r).mp hr.1⟩
  · rintro ⟨r,⟨hr,rfl⟩,_⟩
    exact (original_readings _).mp hr.2.1

def accepts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) : Prop :=
  kinematics h n p C g ∧ passes (solution h) Set.univ r

theorem joint_iff (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) :
    accepts h n p C g r ↔
      ∃! y : Output, cascade h n (p,C,g,y) ∧ underlying y.2 = r := by
  have shape (y : Output) (hy : cascade h n (p,C,g,y)) :
      y = (fieldEvolution,Observables.spectralPrediction) :=
    (((identifies explicitLaw).mpr rfl h n (p,C,g,y)).mp hy).2.2.2.2.2.2
  constructor
  · rintro ⟨he,hp⟩
    obtain ⟨y,⟨hy,_⟩,_⟩ := (conservative h n p C g r.2.1).mp
      ⟨he,(original_readings _).mp hp.2.1⟩
    refine ⟨y,⟨hy,?_⟩,fun z hz => (shape z hz.1).trans (shape y hy).symm⟩
    rw [shape y hy,(complete h r).mp hp]
    rfl
  · rintro ⟨y,⟨hy,rfl⟩,_⟩
    refine ⟨((joint_exact h n p C g y.2.state y).mp ⟨hy,rfl⟩).1,
      (complete h _).mpr ?_⟩
    rw [shape y hy]
    rfl

/-- Each entry of a proposed law is unrestricted, including the two
sets and the raw velocity. There is no proposed answer in describes. -/
@[ext] structure Law where
  labels : ℕ
  pair : Mat × Mat
  scalars : Set Cov
  coefficient : ℝ
  planes : Planes
  patches : Set Patch
  report : Report

def Law.covers (s : Law) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) : Prop :=
  n = s.labels ∧ p = s.pair ∧ C ∈ s.scalars ∧ g.coefficient = s.coefficient ∧
    g.planes = s.planes ∧ g.patch ∈ s.patches ∧ r = s.report

def describes (L : Cal → Law) : Prop :=
  ∀ h n p C g r, accepts h n p C g r ↔ (L h).covers n p C g r

def selectedLaw (h : Cal) : Law :=
  ⟨5, ground, Observables.massiveCovariances 5, -(h.val ^ 2), standard,
   {v | einstein ground (-(h.val ^ 2)) v}, answer⟩

theorem attained_everywhere (h : Cal) : ∃ n p C g r, accepts h n p C g r := by
  obtain ⟨n,p,C,g,φ,he,hs⟩ := realized h
  obtain ⟨r,⟨hr,_⟩,_⟩ := (extend h φ).mp hs
  exact ⟨n,p,C,g,r,he,hr⟩

theorem exact_law : describes selectedLaw := by
  intro h n p C g r
  have original := (identifies explicitLaw).mpr rfl h n (p,C,g,(fieldEvolution,Observables.spectralPrediction))
  constructor
  · intro ha
    obtain ⟨y,⟨hy,_⟩,_⟩ := (joint_iff h n p C g r).mp ha
    obtain ⟨hn,hp,hc,ja,jb,jc,_⟩ := ((identifies explicitLaw).mpr rfl h n (p,C,g,y)).mp hy
    exact ⟨hn,hp,hc,ja,jb,jc,(complete h r).mp ha.2⟩
  · rintro ⟨hn,hp,hc,ja,jb,jc,hr⟩
    have hy := original.mpr ⟨hn,hp,hc,ja,jb,jc,rfl⟩
    have he := ((joint_exact h n p C g Observables.spectralPrediction.state
      (fieldEvolution,Observables.spectralPrediction)).mp ⟨hy,rfl⟩).1
    exact ⟨he,(complete h r).mpr hr⟩

/-- Recover the actual factors from the inhabited set of tuples.
Each set is identified by varying just one argument. -/
theorem describes_iff (L : Cal → Law) :
    describes L ↔ L = selectedLaw := by
  constructor
  · intro e
    funext h
    obtain ⟨n,p,C,⟨a,R,v⟩,r,ha⟩ := attained_everywhere h
    obtain ⟨ns,ps,cs,as',rs,vs,ys⟩ := (e h n p C ⟨a,R,v⟩ r).mp ha
    obtain ⟨nt,pt,ct,at',rt,vt,yt⟩ := (exact_law h n p C ⟨a,R,v⟩ r).mp ha
    refine Law.ext (ns.symm.trans nt) (ps.symm.trans pt) ?_
      (as'.symm.trans at') (rs.symm.trans rt) ?_ (ys.symm.trans yt)
    · apply Set.ext
      intro B
      have eq := (e h n p B ⟨a,R,v⟩ r).symm.trans (exact_law h n p B ⟨a,R,v⟩ r)
      exact ⟨fun hb => (eq.mp ⟨ns,ps,hb,as',rs,vs,ys⟩).2.2.1,
        fun hb => (eq.mpr ⟨nt,pt,hb,at',rt,vt,yt⟩).2.2.1⟩
    · apply Set.ext
      intro u
      have eq := (e h n p C ⟨a,R,u⟩ r).symm.trans (exact_law h n p C ⟨a,R,u⟩ r)
      exact ⟨fun hu => (eq.mp ⟨ns,ps,cs,as',rs,hu,ys⟩).2.2.2.2.2.1,
        fun hu => (eq.mpr ⟨nt,pt,ct,at',rt,hu,yt⟩).2.2.2.2.2.1⟩
  · rintro rfl
    exact exact_law

end
end Equilibrium
end
