import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Factors
import HeZhangSphere.WalkPlaneInput

namespace HeZhang.FacialMap.GraphModel

open Equiv.Perm

variable {V : Type*} {H : SimpleGraph V}

/-- Reverse an incoming dart and turn to the next neighbor in the local
cyclic order. Its orbits are the oriented facial walks. -/
def faceTurn (rot : ∀ v, Equiv.Perm (H.neighborSet v)) : Equiv.Perm H.Dart where
  toFun d := H.dartOfNeighborSet d.snd (rot d.snd ⟨d.fst,d.adj.symm⟩)
  invFun d := (H.dartOfNeighborSet d.fst ((rot d.fst).symm ⟨d.snd,d.adj⟩)).symm
  left_inv d := by
    apply SimpleGraph.Dart.ext
    change (((rot d.snd).symm (rot d.snd ⟨d.fst,d.adj.symm⟩)).val,d.snd) = d.toProd
    rw [Equiv.symm_apply_apply]
  right_inv d := by
    apply SimpleGraph.Dart.ext
    change (d.fst,(rot d.fst ((rot d.fst).symm ⟨d.snd,d.adj⟩)).val) = d.toProd
    rw [Equiv.apply_symm_apply]

@[simp] theorem faceTurn_fst (rot : ∀ v, Equiv.Perm (H.neighborSet v)) (d : H.Dart) :
    (faceTurn rot d).fst = d.snd := rfl

theorem faceTurn_ne (rot : ∀ v, Equiv.Perm (H.neighborSet v)) (d : H.Dart) :
    faceTurn rot d ≠ d := fun eq => d.snd_ne_fst (congrArg (fun a : H.Dart => a.fst) eq)

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

/-- A cellular sphere rotation on the given graph. The edge count uses
the underlying graph and the face count uses the actual dart orbits. -/
structure RotationPlaneInput (H : SimpleGraph V) [DecidableRel H.Adj] where
  order : 4 ≤ Fintype.card V
  cubic : ∀ x, H.degree x = 3
  connected : ∀ S : Finset V, S.card ≤ 2 → (H.induce ((↑S : Set V)ᶜ)).Preconnected
  rotate : ∀ v, Equiv.Perm (H.neighborSet v)
  cyclic : ∀ v, (rotate v).IsCycleOn Set.univ
  facialLength : ∀ f ∈ (faceTurn rotate).cycleFactorsFinset,
    f.support.card = 4 ∨ f.support.card = 6
  euler : Fintype.card V + (faceTurn rotate).cycleFactorsFinset.card = H.edgeFinset.card + 2

namespace RotationPlaneInput

variable (R : RotationPlaneInput H)

private abbrev FaceOrbit := ↥(faceTurn R.rotate).cycleFactorsFinset

private noncomputable def origin (c : R.FaceOrbit) : H.Dart :=
  ((mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support).choose

private theorem origin_mem (c : R.FaceOrbit) : R.origin c ∈ c.val.support :=
  ((mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support).choose_spec

private noncomputable def orbit (c : R.FaceOrbit) : List H.Dart :=
  List.ofFn (fun i : Fin c.val.support.card => (faceTurn R.rotate ^ i.val) (R.origin c))

private theorem orbit_support (c : R.FaceOrbit) (d : H.Dart) :
    d ∈ R.orbit c ↔ d ∈ c.val.support := by
  let p := faceTurn R.rotate
  have eq : c.val = p.cycleOf (R.origin c) := cycle_is_cycleOf (R.origin_mem c) c.property
  have origin : R.origin c ∈ p.support := mem_support.mpr (faceTurn_ne R.rotate _)
  rw [eq,mem_support_cycleOf_iff, and_iff_left origin]
  constructor
  · intro member
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp member
    exact ⟨i.val,by simpa using hi⟩
  · intro cycle
    obtain ⟨i,small,e⟩ := cycle.exists_pow_eq_of_mem_support origin
    exact List.mem_ofFn.mpr ⟨⟨i,eq.symm ▸ small⟩,e⟩

private theorem orbit_length (c : R.FaceOrbit) : (R.orbit c).length = c.val.support.card := by
  simp [orbit]

private theorem orbit_nodup (c : R.FaceOrbit) : (R.orbit c).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j eq
  simp only [orbit,List.getElem_ofFn] at eq
  let p := faceTurn R.rotate
  have on := p.isCycleOn_support_cycleOf (R.origin c)
  have mem := (cycle_is_cycleOf (R.origin_mem c) c.property) ▸ R.origin_mem c
  have periodic := (on.pow_apply_eq_pow_apply mem).mp eq
  change i.val % (p.cycleOf (R.origin c)).support.card =
    j.val % (p.cycleOf (R.origin c)).support.card at periodic
  rw [←cycle_is_cycleOf (R.origin_mem c) c.property] at periodic
  have hi := lt_of_lt_of_eq i.isLt (R.orbit_length c)
  have hj := lt_of_lt_of_eq j.isLt (R.orbit_length c)
  exact Fin.ext (by simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using periodic)

private theorem turn_orbit (c : R.FaceOrbit) :
    (R.orbit c).map (faceTurn R.rotate) = (R.orbit c).rotate 1 := by
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    rw [List.getElem_map,List.getElem_rotate]
    simp only [orbit,List.getElem_ofFn,List.length_ofFn]
    rw [cycle_is_cycleOf (R.origin_mem c) c.property, pow_mod_card_support_cycleOf_self_apply,
      pow_succ',mul_apply]

private theorem rotateLeft_one {X : Type*} (xs : List X) : xs.rotateLeft 1 = xs.rotate 1 := by
  cases xs with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => simp [List.rotateLeft]
    | cons b rest => simp [List.rotateLeft]

private theorem map_rotateLeft_one {X Y : Type*} (f : X → Y) (xs : List X) :
    (xs.map f).rotateLeft 1 = (xs.rotateLeft 1).map f := by
  by_cases short : xs.length ≤ 1 <;> simp [List.rotateLeft,short,List.map_drop,List.map_take]

private noncomputable def faceBoundary (c : R.FaceOrbit) : List V := (R.orbit c).map (fun d => d.fst)

private theorem darts_of_faceBoundary (c : R.FaceOrbit) :
    boundaryDarts (R.faceBoundary c) = (R.orbit c).map SimpleGraph.Dart.toProd := by
  unfold boundaryDarts faceBoundary
  rw [map_rotateLeft_one,rotateLeft_one,←R.turn_orbit]
  have hs : ((R.orbit c).map (faceTurn R.rotate)).map (fun d => d.fst) =
      (R.orbit c).map (fun d => d.snd) := by rw [List.map_map]; rfl
  rw [hs]
  rw [List.zip_map]
  induction R.orbit c with
  | nil => rfl
  | cons d tail ind => exact congrArg (List.cons d.toProd) ind

private noncomputable def orbitList : List R.FaceOrbit := (faceTurn R.rotate).cycleFactorsFinset.attach.toList

private theorem mem_orbitList (c : R.FaceOrbit) : c ∈ R.orbitList := by simp [orbitList]

private theorem all_darts_once : (R.orbitList.flatMap R.orbit).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun c _ => R.orbit_nodup c,?_⟩
  apply (Finset.nodup_toList _).imp
  intro c q ne d dc e eq de
  subst e
  have different : c.val ≠ q.val := fun same => ne (Subtype.ext same)
  have disjoint := (cycleFactorsFinset_pairwise_disjoint (faceTurn R.rotate) c.property q.property
    different).disjoint_support
  exact Finset.disjoint_left.mp disjoint (R.orbit_support c d |>.mp dc) (R.orbit_support q d |>.mp eq)

private theorem dart_has_orbit (d : H.Dart) : ∃ c : R.FaceOrbit, d ∈ R.orbit c := by
  have hit : d ∈ (faceTurn R.rotate).support := mem_support.mpr (faceTurn_ne R.rotate d)
  obtain ⟨c,hc,hd⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hit
  exact ⟨⟨c,hc⟩,(R.orbit_support ⟨c,hc⟩ d).mpr hd⟩

private theorem same_orbit_turn (c : R.FaceOrbit) {d : H.Dart} (hd : d ∈ R.orbit c) :
    faceTurn R.rotate d ∈ R.orbit c := by
  have h := (R.orbit_support c d).mp hd
  have turn := (mem_cycleFactorsFinset_iff.mp c.property).2 d h
  exact (R.orbit_support c _).mpr (turn ▸ apply_mem_support.mpr h)

/-- The oriented polygon boundaries obtained by reading the cyclic dart
orbits. The walk adapter proves that each of these boundaries is simple. -/
noncomputable def faces : List (List V) := R.orbitList.map R.faceBoundary

private theorem faceDarts : R.faces.flatMap boundaryDarts =
    (R.orbitList.flatMap R.orbit).map SimpleGraph.Dart.toProd := by
  simp only [faces,List.flatMap_map,List.map_flatMap,Function.comp_def]
  exact List.flatMap_congr (fun c _ => R.darts_of_faceBoundary c)

/-- A sphere rotation system produces the closed-walk input directly
from its dart orbits on the same underlying graph. -/
noncomputable def toWalkPlaneInput : WalkPlaneInput H where
  order := R.order
  cubic := R.cubic
  connected := R.connected
  faces := R.faces
  facialLength f hf := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    simpa only [faceBoundary,List.length_map,R.orbit_length] using R.facialLength c.val c.property
  uniqueDarts := by
    rw [R.faceDarts]
    exact R.all_darts_once.map SimpleGraph.Dart.toProd_injective
  incidence x y := by
    rw [R.faceDarts]
    constructor
    · intro hd
      obtain ⟨d,_,hd⟩ := List.mem_map.mp hd
      have hit : H.Adj d.toProd.1 d.toProd.2 := d.adj
      simpa only [hd] using hit
    · intro adj
      let d : H.Dart := ⟨(x,y),adj⟩
      obtain ⟨c,hd⟩ := R.dart_has_orbit d
      exact List.mem_map.mpr ⟨d,List.mem_flatMap.mpr ⟨c,R.mem_orbitList c,hd⟩,rfl⟩
  euler := by simpa [faces,orbitList] using R.euler
  turn x y adj := by
    let d : H.Dart := ⟨(y,x),adj.symm⟩
    let q := faceTurn R.rotate d
    let vx : H.neighborSet x := ⟨y,adj⟩
    have card := (H.card_neighborSet_eq_degree x).trans (R.cubic x)
    have nontrivial : (Set.univ : Set (H.neighborSet x)).Nontrivial :=
      Set.nontrivial_univ_iff.mpr (Fintype.one_lt_card_iff_nontrivial.mp (by omega))
    have n := (R.cyclic x).apply_ne nontrivial (Set.mem_univ vx)
    have ne : q.snd ≠ y := fun eq => n (Subtype.ext eq)
    obtain ⟨c,hd⟩ := R.dart_has_orbit d
    refine ⟨q.snd, q.adj, ne, R.faceBoundary c, List.mem_map.mpr ⟨c,R.mem_orbitList c,rfl⟩, ?_,?_⟩
    · rw [R.darts_of_faceBoundary]
      exact List.mem_map.mpr ⟨d,hd,rfl⟩
    · rw [R.darts_of_faceBoundary]
      exact List.mem_map.mpr ⟨q,R.same_orbit_turn c hd,rfl⟩

/-- The original numerical input for a cellular sphere rotation. -/
noncomputable def toPlaneInput : PlaneInput H := R.toWalkPlaneInput.toPlaneInput

@[simp] theorem toPlaneInput_faces : R.toPlaneInput.faces = R.faces := rfl

end RotationPlaneInput
end HeZhang.FacialMap.GraphModel

#print axioms HeZhang.FacialMap.GraphModel.RotationPlaneInput.toWalkPlaneInput
#print axioms HeZhang.FacialMap.GraphModel.RotationPlaneInput.toPlaneInput
#print axioms HeZhang.FacialMap.GraphModel.RotationPlaneInput.toPlaneInput_faces
