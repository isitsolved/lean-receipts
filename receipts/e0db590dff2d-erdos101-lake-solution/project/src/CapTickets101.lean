import CapRankTape101

namespace CapTickets101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 CapFrameTape101 CapLattice101 CapRankTape101 CapDefects101 CapRoutes101 CapLinked101 CapFoot101 CapDensity101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r d b D c p₀ m : ℕ} {k : IntermediateField ℚ G}


def lines (q : ℕ) (e : Ref) (ν : Code) := localL ν (Lines q ν) (Marks q ν) e
def marks (q : ℕ) (e : Ref) (ν : Code) := localM ν (Marks q ν) e
def near (D : ℕ) (a : Ref) (ν : Code) := ∃ y : Ref, same ν a y ∧ delta D y.1

theorem mark_meas_local (q : ℕ) (e p : Ref) : Measurable (fun ν => marks q e ν p) :=
  (mark_meas q p).and (Measurable.exists (fun a =>
    (CapRoutes101.query_meas (4,[a,p])).and (route_meas (mark_meas q) e a)))

theorem near_meas (D : ℕ) (a : Ref) : Measurable (near D a) :=
  Measurable.exists (fun y => (CapRoutes101.query_meas (3,[a,y])).and measurable_const)

theorem path_meas_local (q : ℕ) (e a : Ref) (w : Word) (t : List Ref) :
    Measurable (fun ν => CapCircuit101.Path ν (marks q e ν) a e w t) := by
  induction w generalizing a t with
  | nil => cases t <;> exact measurable_const
  | cons u w ih =>
    cases t with
    | nil => exact measurable_const
    | cons p t =>
      exact (mark_meas_local q e p).and ((here_meas a p u.1).and
        (Measurable.and measurable_const (Measurable.and measurable_const
          (Measurable.exists (fun x => (here_meas x p u.2.1).and (ih x t))))))

theorem vertex_meas (p : Ref) (i : Role) (a : Ref) :
    Measurable (fun ν => Vertex ν p i a) :=
  Measurable.and measurable_const (here_meas a p i)

theorem goes_meas_local (q : ℕ) (e a : Ref) (u : Address) :
    Measurable (fun ν => Goes ν (marks q e ν) a e u) :=
  (mark_meas_local q e u.1).and ((vertex_meas u.1 (head u) a).and
    (path_meas_local q e a u.2.2.1 u.2.2.2))

variable [NumberField k] (P : ℕ → Place k → Prop)
def Ticket (q r c p₀ D : ℕ) (e p : Ref) (ν : Code) :=
  ∃ A : Finset Ref, D≤c*A.card ∧ (∀ a : A,near D a ν) ∧
    ∃ z : Role → A, (∀ i,Vertex ν p i (z i)) ∧
    ∃ w : Fin r → Address, (∀ i,∃ a,Goes ν (marks q e ν) a e (w i)) ∧ Free ν k w ∧
    ∃ X : A → Fin r → k,(∀ a,X a≠0) ∧
      (∀ a : A,∃ u,Goes ν (marks q e ν) a e u ∧ Represents ν (X a) w u) ∧
      ∀ l≥p₀,∀ v,P l v → Clear v X Finset.univ 2 z

def Event (q r c m p₀ : ℕ) (e p : Ref) (ν : Code) :=
  marks q e ν p ∧ Vertex ν p .A e ∧ ∀ D : ℕ, m≤D → Ticket P q r c p₀ D e p ν

theorem ticket_meas (q r c p₀ D : ℕ) (e p : Ref) :
    Measurable (Ticket P q r c p₀ D e p) := by
  let _ := field_countable k
  have hr : Finite Role := by
    let f : Fin 4 → Role := ![.A,.B,.C,.D]
    apply Finite.of_surjective f
    intro i
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  apply Measurable.exists
  intro A
  apply Measurable.and measurable_const
  apply Measurable.and (Measurable.forall (fun a : A => near_meas D a))
  apply Measurable.exists
  intro z
  apply Measurable.and (Measurable.forall (fun i => vertex_meas p i (z i)))
  apply Measurable.exists
  intro w
  apply Measurable.and (Measurable.forall (fun i =>
    Measurable.exists (fun a => goes_meas_local q e a (w i))))
  apply Measurable.and (free_meas k w)
  apply Measurable.exists
  intro X
  apply Measurable.and measurable_const
  apply Measurable.and _ measurable_const
  exact Measurable.forall (fun a => Measurable.exists (fun u => (goes_meas_local q e a u).and
    (CapLinearTape101.measurable (diff (X a) w u))))

theorem event_meas (q r c m p₀ : ℕ) (e p : Ref) :
    Measurable (Event P q r c m p₀ e p) :=
  (mark_meas_local q e p).and ((vertex_meas p .A e).and
    (Measurable.forall (fun D => Measurable.imp measurable_const (ticket_meas P q r c p₀ D e p))))

variable {e p : Ref} (T : Model F (observer F) ν (lines q e ν) (marks q e ν))
  (H : Paths ν (lines q e ν) (marks q e ν))

omit [NumberField k] in
theorem bij_val (A : Finset Ref) :
    Set.BijOn (fun a : A => a.1) (Finset.univ : Finset A) A :=
  ⟨fun a _ => a.2,fun _ _ _ _ h => Subtype.ext h,fun a ha => ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩⟩

theorem issued (B : CapFieldList101.Table T H r)
    (C : Core ν (lines q e ν) (marks q e ν) b) (hr : H.root=e)
    {R : ℕ → Place (coeff T) → Prop}
    (he : Eligible R B.frame.X ν (lines q e ν) 2 c m p₀ p)
    (hp : marks q e ν p) (hv : Vertex ν p .A e) :
    @Event (coeff T) (number T) R q r c m p₀ e p ν := by
  let _ := number T
  refine ⟨hp,hv,?_⟩
  intro D hD
  obtain ⟨hl,hi,hh⟩ := he D hD
  let S := carriers ν (lines q e ν) D
  simp only [CapChosen101.A,Finset.length_toList,Finset.mem_toList] at hl hi
  let z : Role → S := fun i => ⟨_,hi i⟩
  obtain ⟨w,hw,hw',hf⟩ := list_basis T C H B
  let X : S → Fin r → coeff T := fun a => B.frame.X a.val
  have hs (a : S) := (mem_carriers C.lim).mp a.2
  have hn (a : S) : X a ≠ 0 := B.frame.nonzero a ⟨(hs a).1,(hs a).2.1⟩
  refine ⟨S,hl,fun a => (hs a).2.2,z,fun i => corner_spec C.lim (C.mark _ hp) i,
    w,fun i => ⟨_,hr ▸ hw i⟩,hf,X,hn,?_,?_⟩
  · intro a
    obtain ⟨u,hu,hx⟩ := list_row T C H B (fun i => (hw i).valid) hw' ⟨(hs a).1,(hs a).2.1⟩
    rw [hr] at hu
    exact ⟨u,hu,hx⟩
  intro l hl v hR
  exact ((FiniteMap.equal (Y:=B.frame.X) (X:=X) (e:=fun a : S => a.1) (fun _ _ => rfl)).clear_iff
    (bij_val S) (fun a _ => hn a) (fun _ => Finset.mem_univ _) (fun _ => rfl)).mpr (hh l hl v hR)

end
end CapTickets101

#print axioms CapTickets101.mark_meas_local
#print axioms CapTickets101.path_meas_local
#print axioms CapTickets101.goes_meas_local
#print axioms CapTickets101.ticket_meas
#print axioms CapTickets101.event_meas
#print axioms CapTickets101.issued
