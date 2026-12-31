import Physics.Frame.Configuration

section
namespace AtTheRecord

def Complete {X G : Type} (q : X → G) (T : X → X) : Prop :=
  ∀ x y, Iff (Exists fun z => And (Eq (q z) (q x)) (Eq z y)) (Or (Eq y x) (Eq y (T x)))

theorem agree {X G : Type} {q : X → G} {F K : X → X}
    (hf : Complete q F) (hk : Complete q K) (x : X) : Eq (F x) (K x) :=
  Or.elim ((hk x (F x)).mp ((hf x (F x)).mpr (Or.inr (Eq.refl _))))
    (fun e => Or.elim ((hf x (K x)).mp ((hk x (K x)).mpr (Or.inr (Eq.refl _))))
      (fun h => Eq.trans e (Eq.symm h)) (fun h => Eq.symm h))
    (fun e => e)

end AtTheRecord

namespace Compatibility
open AtTheRecord FieldTheory.Foundation
open scoped Matrix BigOperators
noncomputable section
variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def contrast (x : V) (i j : I) := x i - x j
/-- The second moment of the signed probes over all binary truth tables. -/
def power (x : V) := ∑ i, ∑ j, x i * x j * Dynamics.Opening.reading i j

theorem power_eq (x : V) : power x = euclidean x x := by
  simp [power, Dynamics.Opening.reading_delta, euclidean, mul_ite]

def observe (x : V) := (contrast x, power x)

/-- Exhaust *all* completions of the record. -/
theorem record_iff (x y : V) :
    observe y = observe x ↔ y = x ∨ y = theta x := by
  constructor
  · intro h
    obtain ⟨hc,he⟩ := Prod.mk.inj h
    let t := y 0 - x 0
    have shift (i : I) : y i = x i + t := by
      have hi := congrFun (congrFun hc i) 0
      change y i - y 0 = x i - x 0 at hi
      dsimp [t]
      linarith
    have squares (i : I) : y i * y i = x i * x i + (2*t)*x i + t*t := by
      rw [shift i]
      ring
    change power y = power x at he
    rw [power_eq,power_eq] at he
    change (∑ i, y i * y i) = ∑ i, x i * x i at he
    simp only [squares, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
    have hz : t * (2 * (∑ i, x i) + ((d+3 : ℕ) : ℝ)*t) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | ht
    · exact .inl (funext fun i => by rw [shift i,h0,add_zero])
    · have neg : t = -(2 * mean x) := by
        have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
        unfold mean
        field_simp
        linarith
      right
      funext i
      rw [shift i,neg,theta,sub_eq_add_neg]
  · rintro (rfl | rfl)
    · rfl
    · apply Prod.ext
      · change contrast (theta x) = contrast x
        funext i j
        unfold contrast theta
        ring
      · change power (theta x) = power x
        rw [power_eq,power_eq,theta_isometry]

theorem completeTheta : Complete observe (theta (m:=d)) := by
  intro x y
  rw [← record_iff]
  constructor
  · rintro ⟨z,hz,h⟩
    exact (congrArg observe h.symm).trans hz
  · exact fun h => ⟨y,h,rfl⟩

/-- The competing maps are literally all functions on the label space. -/
theorem unique_companion (F : V → V) :
    Complete observe F ↔ F = theta := by
  exact ⟨fun hf => funext (agree hf completeTheta),fun h => h.symm ▸ completeTheta⟩

/- Same vector space and same output type. Here the retained information is
the signed mean and all products of deviations from that mean. -/

/-- Feed the exact report into the actual dimension-dependent entry.
The right side expresses the same condition through the reflection topology. -/
def first (p : M × M) : Prop :=
  (∀ i j, p.1 i j = Dynamics.Opening.reading i j) ∧
  Complete observe (fun x => p.2 *ᵥ x)

theorem matrix_iff (T : M) :
    Complete observe (fun x => T *ᵥ x) ↔ T = thetaMatrix := by
  rw [unique_companion]
  constructor
  · intro h
    ext i j
    have col := congrFun ((congrFun h (Pi.single j 1)).trans
      (thetaMatrix_action (Pi.single j 1)).symm) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using col
  · rintro rfl
    exact funext thetaMatrix_action

theorem same_start (h : Single.Cal) (p : M × M) :
    first p ↔ Dynamics.OneStructure.readings h d p := by
  have gram : (∀ i j, p.1 i j = Dynamics.Opening.reading i j) ↔ p.1 = 1 := by
    constructor
    · intro e
      ext i j
      rw [e i j,Dynamics.Opening.reading_delta,Matrix.one_apply]
    · intro e i j
      rw [e,Matrix.one_apply,Dynamics.Opening.reading_delta]
  rw [first, gram, matrix_iff, Dynamics.OneStructure.readings_iff, Prod.ext_iff]

open Single hiding Report
open Single.Dimension Dynamics.OneStructure Dynamics.SignedExtension

/-- All data live on their proposed dimension before transport. -/
def beginAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  first x.1 ∧ x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

theorem same_beginning (h : Cal) (k : ℕ) (x : Start h k) :
    beginAt h k x ↔ begins h k x := by
  rw [beginAt, begins, same_start h x.1]

/-- Preserve the paired matrices, covariance and local patch simultaneously.
No label count or calibrating value is selected here. -/
def fromRecords (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginAt h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

theorem fromRecords_iff (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) :
    fromRecords h n p C v ↔
    (∃ k : ℕ, n = k+3 ∧ Pass (reference h k)) ∧
      seed h p ∧ ScalarTest p C ∧ vacuum h v := by
  constructor
  · rintro ⟨k,x,hd,hn,hb,hp,hC,hv⟩
    have hk := selected h k hd
    subst k
    change p = x.1 at hp
    change C = x.2.1 at hC
    change v = x.2.2.val at hv
    rw [hp,hC,hv]
    exact ⟨⟨2,hn,hd⟩,(starts_iff h x).mp ((same_beginning h 2 x).mp hb)⟩
  · rintro ⟨hn,hp,hC,hv⟩
    let x : Start h 2 := (p,C,⟨v,hv.1⟩)
    exact ⟨2,x,fourPass h,(label_iff h n).mp hn,
      (same_beginning h 2 x).mpr ((starts_iff h x).mpr ⟨hp,hC,hv⟩),rfl,rfl,rfl⟩

/-- The record and configuration comparisons select identical tuples. -/
theorem same_question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry) :
    (fromRecords h n p C g.patch ∧ readCoefficient h C g.coefficient ∧
       readPlanes p C g.planes) ↔ kinematics h n p C g := by
  rw [fromRecords_iff, kinematics, compareGeometry]
  exact ⟨fun ⟨⟨a,b,c,d⟩,e,f⟩ => ⟨a,b,c,e,f,d⟩,
         fun ⟨a,b,c,e,f,d⟩ => ⟨⟨a,b,c,d⟩,e,f⟩⟩

end
end Compatibility
end

section
namespace BinaryComparison
open FieldTheory.Foundation AtTheRecord Compatibility
open scoped Matrix BigOperators
noncomputable section

variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def label (i : I) : V := fun j => if j = i then 1 else 0

/-- The table. Only addition, multiplication and normalized counting. -/
def score (z : V) (i : I) : ℝ :=
  (∑ f : I → Bool, ((∑ j, z j * Dynamics.Opening.sign f j) - Dynamics.Opening.sign f i)^2) /
    (Fintype.card (I → Bool) : ℝ)

/-- Write the argument relative to the average label rather than zero. -/
def profile (x : V) : V :=
  score (fun j => x j + 1 / ((d + 3 : ℕ) : ℝ))

/-- Every function on coordinate displacements is a candidate. -/
def Fits (R : V → ℝ) : Prop :=
  ∀ z i, R (z - label i) = score z i

/-- No positivity, scalar linearity, continuity or normalization is imposed. -/
def Represents (B : V → V → ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x y z, B (x + y) z = B x z + B y z) ∧
    Fits (fun x => B x x)

def matchesTable (p : M × M) : Prop :=
  (∃ B : V → V → ℝ, Represents B ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
    Complete profile (fun x => p.2 *ᵥ x)

private theorem square_average (x : V) :
    (∑ f : I → Bool, (∑ i, x i * Dynamics.Opening.sign f i)^2) /
      (Fintype.card (I → Bool) : ℝ) = power x := by
  have expand (f : I → Bool) :
      (∑ i, x i * Dynamics.Opening.sign f i)^2 =
        ∑ i, ∑ j, x i * x j * (Dynamics.Opening.sign f i * Dynamics.Opening.sign f j) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [expand]
  rw [Finset.sum_comm, Finset.sum_div]
  unfold power
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem score_eq (z : V) (i : I) :
    score z i = euclidean (z - label i) (z - label i) := by
  have row (f : I → Bool) :
      (∑ j, (z - label i) j * Dynamics.Opening.sign f j) =
        (∑ j, z j * Dynamics.Opening.sign f j) - Dynamics.Opening.sign f i := by
    simp [label, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [← power_eq, ← square_average]
  simp only [row, score]

private theorem fits_iff (R : V → ℝ) :
    Fits R ↔ R = fun x => euclidean x x := by
  constructor
  · intro h
    funext x
    have a := h (x + label 0) 0
    rwa [score_eq, add_sub_cancel_right] at a
  · rintro rfl z i
    exact (score_eq z i).symm

private theorem represents_iff (B : V → V → ℝ) :
    Represents B ↔ B = euclidean := by
  constructor
  · rintro ⟨sym, add, fit⟩
    have q (x : V) : B x x = euclidean x x := congrFun ((fits_iff _).mp fit) x
    funext x y
    have z := q (x+y)
    rw [add x y, sym x (x+y), sym y (x+y), add x y x, add x y y, sym y x, q x, q y] at z
    have plus : euclidean (x+y) (x+y) =
        euclidean x x + euclidean y y + 2 * euclidean x y := by
      have term (i : I) : (x+y) i * (x+y) i =
          x i * x i + y i * y i + 2 * (x i * y i) := by
        simp only [Pi.add_apply]
        ring
      simp only [euclidean, term, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · rintro rfl
    exact ⟨fun x y => by simp [euclidean, mul_comm],
      fun x y z => by simp [euclidean, add_mul, Finset.sum_add_distrib],
      (fits_iff _).mpr rfl⟩

private theorem strict (x : V) (hx : x ≠ 0) : 0 < euclidean x x := by
  have ex : ∃ i, x i ≠ 0 := by
    by_contra! allzero
    exact hx (funext allzero)
  obtain ⟨i, hi⟩ := ex
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, by simpa only [sq] using sq_pos_of_ne_zero hi⟩

private theorem expanded (z : V) (i : I) :
    score z i = euclidean z z + 1 - 2 * z i := by
  have term (j : I) :
      (z - label i) j * (z - label i) j =
        z j * z j + (if j = i then 1 - 2*z j else 0) := by
    simp only [Pi.sub_apply, label]
    split <;> ring
  rw [score_eq]
  simp only [euclidean, term, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private theorem profile_eq (x : V) (i : I) :
    profile x i = power x + (1 - 1 / ((d+3 : ℕ) : ℝ)) - 2 * (x i - mean x) := by
  have term (j : I) (c : ℝ) :
      (x j + c) * (x j + c) = x j * x j + (2*c)*x j + c*c := by ring
  have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [profile, expanded, power_eq]
  simp only [euclidean, term, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp
  ring

private theorem same_centres (x y : V) (h : contrast y = contrast x) (i : I) :
    y i - mean y = x i - mean x := by
  have e : (∑ j, (y i - y j)) = ∑ j, (x i - x j) :=
    Finset.sum_congr rfl (fun j _ => congrFun (congrFun h i) j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at e
  have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold mean
  field_simp
  linarith

private theorem same_info (x y : V) :
    profile y = profile x ↔ observe y = observe x := by
  constructor
  · intro h
    have a (i : I) := congrFun h i
    simp only [profile_eq] at a
    have hc : contrast y = contrast x := by
      funext i j
      unfold contrast
      linarith [a i, a j]
    exact Prod.ext hc (show power y = power x by linarith [a 0, same_centres x y hc 0])
  · intro h
    obtain ⟨hc, hp⟩ := Prod.mk.inj h
    funext i
    rw [profile_eq, profile_eq, same_centres x y hc i, hp]

private theorem same_maps (F : V → V) :
    Complete profile F ↔ Complete observe F := by
  unfold Complete
  simp only [same_info]

private theorem same_matrices (p : M × M) :
    matchesTable p ↔ Compatibility.first p := by
  have entry (i j : I) : euclidean (label i) (label j) = Dynamics.Opening.reading i j := by
    rw [Dynamics.Opening.reading_delta]
    simp [euclidean, label]
    by_cases h : i = j
    · subst j
      rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  unfold matchesTable Compatibility.first
  refine and_congr ?_ (same_maps _)
  constructor
  · rintro ⟨B, hB, he⟩ i j
    rw [he i j, (represents_iff B).mp hB, entry]
  · intro he
    exact ⟨euclidean, (represents_iff _).mpr rfl, fun i j => (he i j).trans (entry i j).symm⟩

theorem determination :
    {p : (V → ℝ) × (V → V → ℝ) × (V → V) |
      Fits p.1 ∧ Represents p.2.1 ∧ Complete profile p.2.2} =
      {((fun x => euclidean x x), euclidean, theta)} ∧
    (∀ x : V, x ≠ 0 → 0 < euclidean x x) ∧
    (∀ x y : V, profile y = profile x ↔ observe y = observe x) ∧
    (∀ p : M × M, matchesTable p ↔ Compatibility.first p) := by
  refine ⟨?_, strict, same_info, same_matrices⟩
  ext ⟨R,B,F⟩
  change (Fits R ∧ Represents B ∧ Complete profile F) ↔
    (R,B,F) = ((fun x => euclidean x x), euclidean, theta)
  rw [fits_iff, represents_iff, same_maps, unique_companion, Prod.mk.injEq, Prod.mk.injEq]

end
end BinaryComparison
end

section
namespace Equilibrium
open Single hiding Report
open Compatibility Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings
open scoped ComplexOrder

/-- All the marked tests, before specifying an answer. The last line
names the observable. No spectral formula is put into the test. -/
def question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) : Prop :=
  (fromRecords h n p C g.patch ∧
    readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ reads Set.univ r.2.1 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

/-- For any question Q, retain every law that describes exactly its
full set of completions, with a witness at every scale. -/
def answersTo (Q : Cal → ℕ → (Mat × Mat) → Cov → Geometry → Report → Prop) :
    Set (Cal → Law) :=
  {L | (∀ h, ∃ n p C g r, Q h n p C g r) ∧
       (∀ h n p C g r, Q h n p C g r ↔ (L h).covers n p C g r)}

/-- The full answer is a singleton. The coordinates are the label count,
pairing and reflection, all scalar covariances, bracket coefficient,
rotation planes, all vacuum patches, and the free chiral triple. -/
theorem lawOfPhysics :
    answersTo question =
      {fun h : Cal => (⟨5, ground, Observables.massiveCovariances 5, -(h.val ^ 2),
        standard, {v | einstein ground (-(h.val ^ 2)) v}, answer⟩ : Law)} := by
  have eq : question = accepts := by
    funext h n p C g r
    exact propext (and_congr (same_question h n p C g) Iff.rfl)
  rw [eq]
  apply Set.ext
  intro L
  change ((∀ h, ∃ n p C g r, accepts h n p C g r) ∧ describes L) ↔ L = selectedLaw
  exact ⟨fun e => (describes_iff L).mp e.2,
    fun e => ⟨attained_everywhere, (describes_iff L).mpr e⟩⟩

end Equilibrium
end

section
namespace InferenceOpening
noncomputable section
open FieldTheory.Foundation AtTheRecord
open Single hiding Report
open Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings
open scoped Matrix BigOperators

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

/-- All sound partial tests, all input pairs, no selected inference witness.
A false bit means the test does not flag the pair. -/
def attainable {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∃ (a b : S) (T : Fin n → S → S → Prop),
    (∀ i x y, T i x y → valid x ∧ entails x y) ∧
    (∀ i, f i = true ↔ T i a b)

/-- A single successful step suffices for every pattern, including when the
carrier is a singleton. Conversely any flag already witnesses success. -/
private theorem support :
    (∀ n (f : Fin n → Bool), attainable valid entails f) ↔ MU valid entails :=
  ⟨fun all =>
    Exists.elim (all 1 (fun _ => true)) fun a h₁ =>
    Exists.elim h₁ fun b h₂ => Exists.elim h₂ fun _T h =>
      let i : Fin 1 := ⟨0,Nat.zero_lt_succ 0⟩
      ⟨a,b,h.1 i a b ((h.2 i).mp rfl)⟩,
   fun mu _n f =>
    Exists.elim mu fun a h₁ => Exists.elim h₁ fun b h =>
      ⟨a,b,fun i x y => f i = true ∧ valid x ∧ entails x y,
        fun _ _ _ t => t.2, fun _ => ⟨fun eq => ⟨eq,h⟩,fun t => t.1⟩⟩⟩

/-- Count distinct answers once each. No measure on the space of tests. -/
def patterns (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (attainable valid entails)

private theorem occurs {n : ℕ} (f : Fin n → Bool) :
    f ∈ patterns valid entails n ↔ attainable valid entails f := by
  classical
  simp [patterns]

variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "Mtx" => Matrix I I ℝ
open Dynamics.Opening (sign)
open BinaryComparison (label)

def score (A : Finset (I → Bool)) (z : V) (i : I) : ℝ :=
  (∑ f ∈ A, ((∑ j, z j * sign f j) - sign f i)^2) / (A.card : ℝ)

def profile (A : Finset (I → Bool)) (x : V) : V :=
  score A (fun i => x i + 1 / ((d+3 : ℕ) : ℝ))

def matchesScores (A : Finset (I → Bool)) (p : Mtx × Mtx) : Prop :=
  (∃ B : V → V → ℝ,
    ((∀ x y, B x y = B y x) ∧ (∀ x y z, B (x+y) z = B x z + B y z) ∧
      (∀ z i, B (z - label i) (z - label i) = score A z i)) ∧
    ∀ i j, p.1 i j = B (label i) (label j)) ∧
  Complete (profile A) (fun x => p.2 *ᵥ x)

/-- With no valid step all flags are off. At least three different points
then have the same profile, even if the system itself is empty. -/
private theorem collapsed (none : ¬ MU valid entails) (i j : I) :
    profile (patterns valid entails (d+3)) (label i) =
      profile (patterns valid entails (d+3)) (label j) := by
  funext k
  unfold profile score
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨a,b,T,sound,bits⟩ := (occurs valid entails f).mp hf
  have neg (l : I) : sign f l = -1 := by
    have no : ¬ f l = true := fun h => none ⟨a,b,sound l a b ((bits l).mp h)⟩
    exact ite_eq_right no
  simp only [neg, add_mul, Finset.sum_add_distrib]
  simp [label]

private theorem distinct {i j : I} (ne : i ≠ j) : label i ≠ label j := by
  intro h
  have at_i := congrFun h i
  simp [label,ne] at at_i

private theorem impossible (none : ¬ MU valid entails) (p : Mtx × Mtx) :
    ¬ matchesScores (patterns valid entails (d+3)) p := by
  intro ok
  let a : I := ⟨0,by omega⟩
  let b : I := ⟨1,by omega⟩
  let c : I := ⟨2,by omega⟩
  have eq (i : I) (ne : i ≠ a) : label i = p.2 *ᵥ label a :=
    ((ok.2 (label a) (label i)).mp
       ⟨label i,collapsed valid entails none i a,rfl⟩).resolve_left (distinct ne)
  have ba : b ≠ a := fun h => Nat.noConfusion (congrArg Fin.val h)
  have ca : c ≠ a := fun h => Nat.noConfusion (congrArg Fin.val h)
  have bc : b ≠ c := fun h => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h : 1 = 2))
  exact distinct bc ((eq b ba).trans (eq c ca).symm)

/-- Comparison before dimension selection, for every matrix pair. -/
private theorem entry (p : Mtx × Mtx) :
    matchesScores (patterns valid entails (d+3)) p ↔
      MU valid entails ∧ Compatibility.first p := by
  by_cases h : MU valid entails
  · have all : patterns valid entails (d+3) = Finset.univ :=
      Finset.eq_univ_of_forall fun f =>
        (occurs valid entails f).mpr ((support valid entails).mpr h _ f)
    rw [all, and_iff_right h]
    exact (BinaryComparison.determination (d := d)).2.2.2 p
  · exact ⟨fun hp => False.elim (impossible valid entails h p hp),fun e => False.elim (h e.1)⟩

def beginAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  matchesScores (patterns valid entails (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginAt valid entails h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

def question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) : Prop :=
  (starts valid entails h n p C g.patch ∧
    readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Equilibrium.reads Set.univ r.2.1 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

/-- The complete comparison is pointwise exact, also when MU fails. -/
private theorem same (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) :
    question valid entails h n p C g r ↔
      MU valid entails ∧ Equilibrium.question h n p C g r := by
  constructor
  · rintro ⟨⟨⟨k,x,hd,hn,⟨hpair,rest⟩,tr⟩,reads⟩,free⟩
    obtain ⟨mu,first⟩ := (entry valid entails x.1).mp hpair
    exact ⟨mu,⟨⟨k,x,hd,hn,⟨first,rest⟩,tr⟩,reads⟩,free⟩
  · rintro ⟨mu,⟨⟨k,x,hd,hn,⟨first,rest⟩,tr⟩,reads⟩,free⟩
    exact ⟨⟨⟨k,x,hd,hn,⟨(entry valid entails x.1).mpr ⟨mu,first⟩,rest⟩,tr⟩,reads⟩,free⟩

private theorem exact_answer (L : Cal → Equilibrium.Law) :
    L ∈ Equilibrium.answersTo (question valid entails) ↔ MU valid entails ∧ L = Equilibrium.selectedLaw := by
  have eq (mu : MU valid entails) : question valid entails = Equilibrium.question := by
    funext h n p C g r
    exact propext ((same valid entails h n p C g r).trans (and_iff_right mu))
  have baseReport : L ∈ Equilibrium.answersTo Equilibrium.question ↔ L = Equilibrium.selectedLaw := by
    rw [Equilibrium.lawOfPhysics]
    exact Set.mem_singleton_iff
  constructor
  · intro hl
    let h : Cal := ⟨1,zero_lt_one⟩
    obtain ⟨n,p,C,g,r,good⟩ := hl.1 h
    have mu := ((same valid entails h n p C g r).mp good).1
    exact ⟨mu,baseReport.mp (eq mu ▸ hl)⟩
  · rintro ⟨mu,e⟩
    rw [eq mu]
    exact baseReport.mpr e

/-- One successful inference. All systems. All candidate laws. One answer
to the displayed question. No model of inference is privileged. -/
theorem determination (mu : MU valid entails) :
    Equilibrium.answersTo (question valid entails) = {Equilibrium.selectedLaw} := by
  ext L
  rw [exact_answer]
  exact ⟨fun h => h.2,fun e => ⟨mu,e⟩⟩

end
end InferenceOpening
end
