import Physics.Dimension.Uniqueness
import Physics.Scalar.HeatFlow

section
namespace Foundation.Root

universe u v

structure Consequence (L : Type u) (Ctx : Type v) where
  singleton : L → Ctx
  consistent : Ctx → Prop
  valid : Ctx → L → Prop

namespace Consequence

variable {L : Type u} {Ctx : Type v} (S : Consequence L Ctx)

def CI (instance_ : Ctx × L) : Prop :=
  S.consistent instance_.1 ∧ S.valid instance_.1 instance_.2

def MU : Prop := ∃ instance_, S.CI instance_

end Consequence

end Foundation.Root
end

section
namespace Equilibrium.Context
open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def Attainable {n : Nat} (f : Fin n → Bool) : Prop :=
  ∃ (g : G) (c : L) (T : Fin n → G → L → Prop),
    (∀ i a b, T i a b → S.CI (a,b)) ∧ (∀ i, f i = true ↔ T i g c)

theorem all_of_mu (m : S.MU) {n} (f : Fin n → Bool) : Attainable S f := by
  obtain ⟨⟨g,c⟩,h⟩ := m
  exact ⟨g,c,fun i a b => f i = true ∧ S.CI (a,b),fun _ _ _ t => t.2,
    fun _ => ⟨fun e => ⟨e,h⟩,fun t => t.1⟩⟩

/-- Encoding on pairs is total even if one sort is empty. -/
def premise (x : G × L) : Prop := S.consistent x.1
def step (x y : G × L) : Prop := S.valid x.1 y.2

end Equilibrium.Context
end

section
/-! Equality of pattern sets, including empty carriers, before any scoring.
The public comparison itself uses contextual tests. -/
namespace Equilibrium.Context
noncomputable section
open Foundation.Root Single Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ModeReadings
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)
set_option maxHeartbeats 1500000

theorem bridge_mu : FieldTheory.Foundation.MU (premise S) (step S) ↔ S.MU := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨(x.1,y.2),h⟩
  · rintro ⟨x,h⟩
    exact ⟨x,x,h⟩

theorem bridge_flags {n} (f : Fin n → Bool) :
    InferenceOpening.attainable (premise S) (step S) f ↔ Attainable S f := by
  constructor
  · rintro ⟨x,y,T,ok,bits⟩
    exact ⟨x.1,y.2,fun i a b => T i (a,x.2) (y.1,b),
      fun i a b h => ok i (a,x.2) (y.1,b) h,bits⟩
  · rintro ⟨g,c,T,ok,bits⟩
    exact ⟨(g,c),(g,c),fun i x y => T i x.1 y.2,
      fun i x y h => ok i x.1 y.2 h,bits⟩

def patterns (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (Attainable S)

theorem bridge_patterns (n : ℕ) :
    patterns S n = InferenceOpening.patterns (premise S) (step S) n := by
  classical
  ext f
  simp only [patterns,InferenceOpening.patterns,Finset.mem_filter,bridge_flags]

def beginsAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  InferenceOpening.matchesScores (patterns S (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginsAt S h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

def comparison (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Dynamics.SolutionLaw.Report) (a : Profile) : Prop :=
  (starts S h n p C g.patch ∧ readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

theorem bridge_comparison (h n p C g r a) :
    comparison S h n p C g r a ↔ Heat.comparison (premise S) (step S) h n p C g r a := by
  simp only [comparison,Heat.comparison,starts,InferenceOpening.starts,beginsAt,
    InferenceOpening.beginAt,bridge_patterns]

theorem case_iff (h n p C g r a) :
    comparison S h n p C g r a ↔
      S.MU ∧ (Equilibrium.selectedLaw h).covers n p C g r ∧ a = resolved := by
  rw [bridge_comparison,Heat.case_iff,bridge_mu]

end
end Equilibrium.Context
end

section
/-! Transport the actual joint test before projecting the answer. No
candidate coordinate or thermal predicate is changed in this comparison. -/
namespace Equilibrium.Wide
noncomputable section
open Foundation.Root Single Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ModeReadings
set_option maxHeartbeats 2000000
variable {L G : Type*} (S : Consequence L G)
variable (D : Cal → ℕ → Comparison) (cov : ∀ h, Coverage h (D h))

abbrev Input (h : Cal) (k : ℕ) :=
  (M k × M k) × Operator k × (D h k).Field

def carry (h : Cal) (k : ℕ) (hd : Pass (D h k)) (x : Input D h k) : Start h 2 :=
  let eq : k = 2 := Nat.add_right_cancel (show k+3 = 2+3 from (dimension (cov h) k).mp hd)
  let y : Input D h 2 := Equiv.cast (congrArg (Input D h) eq) x
  (y.1,y.2.1,(cov h).atFour.patch y.2.2)

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Input D h k) (hd : Pass (D h k)),
    n = k+3 ∧ InferenceOpening.matchesScores (Context.patterns S (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    (∃ r, (D h k).admissible r ∧ (D h k).vacuum r x.2.2) ∧
    p = (carry D cov h k hd x).1 ∧ C = (carry D cov h k hd x).2.1 ∧
    v = (carry D cov h k hd x).2.2.val

theorem accepts (h : Cal) (f : (D h 2).Field) :
    (∃ r, (D h 2).admissible r ∧ (D h 2).vacuum r f) ↔
    ∃ r, (four h).admissible r ∧ (four h).vacuum r ((cov h).atFour.patch f) := by
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨b,hb⟩ := (fourPass h).1
    exact ⟨b,hb,(fourVacuum h b hb _).mpr (((cov h).atFour.represented r hr f).mp e)⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨r,hr⟩ := (cov h).atFour.live
    exact ⟨r,hr,((cov h).atFour.represented r hr f).mpr ((fourVacuum h b hb _).mp e)⟩

theorem starts_iff (h n p C v) :
    starts S D cov h n p C v ↔ Context.starts S h n p C v := by
  constructor
  · rintro ⟨k,x,hd,hn,sc,mass,a,eq⟩
    have e : k = 2 := Nat.add_right_cancel (show k+3 = 2+3 from (dimension (cov h) k).mp hd)
    subst k
    exact ⟨2,(x.1,x.2.1,(cov h).atFour.patch x.2.2),fourPass h,hn,
      ⟨sc,mass,(accepts D cov h _).mp a⟩,eq⟩
  · rintro ⟨k,x,hd,hn,⟨sc,mass,a⟩,eq⟩
    have e := selected h k hd
    subst k
    obtain ⟨m,c,w⟩ := x
    obtain ⟨f,hf⟩ := (cov h).atFour.patch.surjective w
    subst w
    exact ⟨2,(m,c,f),four_pass (cov h).atFour,hn,sc,mass,(accepts D cov h f).mpr a,eq⟩

def comparison (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Dynamics.SolutionLaw.Report) (a : Profile) : Prop :=
  (starts S D cov h n p C g.patch ∧ readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

theorem cases_iff (h n p C g r a) :
    comparison S D cov h n p C g r a ↔ Context.comparison S h n p C g r a := by
  rw [comparison,Context.comparison,starts_iff]

end
end Equilibrium.Wide
end
