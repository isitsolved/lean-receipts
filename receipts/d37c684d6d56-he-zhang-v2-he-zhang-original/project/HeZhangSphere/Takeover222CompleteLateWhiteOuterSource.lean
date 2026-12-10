import HeZhangSphere.Takeover222CompleteLateWhiteInner

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem GuardedRelayResidual.late_source_old_index
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {e : Edge G} {j : ℕ} (on : e ∈ cut.ca) (old : selected P r e) (layer : oldEdgeLayer P r e = j) :
    j > 0 ∧ ∃ a b : Face G, cut.vc.reverse[2*j-1]? = some a ∧ cut.vc.reverse[2*j]? = some b ∧
      sides e = {a,b} := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr on)
  have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
      List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
  obtain ⟨a,b,atA,atB,side,kind⟩ := source_edge_slot P r (by decide) (cut.walkC.reverse P r) order atI
  obtain ⟨_,odd,idx⟩ := kind.resolve_left (fun new => new.1 old)
  change oldEdgeLayer P r e = (i+1)/2 at idx
  have key : i = 2*j-1 ∧ i+1 = 2*j ∧ 0 < j := by omega
  exact ⟨key.2.2,a,b,key.1 ▸ atA,key.2.1 ▸ atB,side⟩

/-- The last low source withdrawal has the root corner behind it.
Its actual new departure puts the seed on the opposite shore. -/
theorem GuardedRelayResidual.late_source_crossing_seed
    {A B C : List (List (Fin n))} {u v w base : Fin n} {p t h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (entry : RelayNight222SourcePortOnWalk P r base v h cut.vc.reverse cut.ca.reverse)
    (late : cut.bond.firstLayer = level P r v)
    {d : Edge G} (on : d ∈ cut.ca) (old : selected P r d) (layer : oldEdgeLayer P r d = cut.bond.firstLayer)
    (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d)) :
    cut.bond.shore h = !cut.bond.shore r := by
  obtain ⟨q,e,eOn,side,new,qh,atQ,geom⟩ := entry
  obtain ⟨pos,a,b,atA,atB,dSides⟩ := cut.late_source_old_index P r on old (layer.trans late)
  have rootA := cut.late_source_prefix_root P r (by omega) atA
  have qEq := Option.some.inj (atB.symm.trans atQ)
  have opposite := (incident_pair_crossing dSides).mp cross
  rw [rootA,qEq] at opposite
  have same : cut.bond.shore q = cut.bond.shore h := by
    by_contra diff
    exact new ((relay_crossing P cut.loads cut.bond.flat e ((incident_pair_crossing side).mpr diff)).mpr
      (.inr (.inr (List.mem_reverse.mp eOn))))
  cases root : cut.bond.shore r <;> cases qSide : cut.bond.shore q <;> simp_all

/-- An old successor withdrawal on the late source walk leaves its
actual first high seed, whose occurrence immediately follows the entry. -/
theorem GuardedRelayResidual.late_source_successor_on_seed
    {A B C : List (List (Fin n))} {u v w base : Fin n} {p t h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (entry : RelayNight222SourcePortOnWalk P r base v h cut.vc.reverse cut.ca.reverse)
    (hColor : classColor A B h = 2)
    {d : Edge G} (on : d ∈ cut.ca) (old : selected P r d) (layer : oldEdgeLayer P r d = level P r v+1) :
    h ∈ sides d := by
  let c := classColor (G := G) A B
  obtain ⟨q,e,eOn,eSide,eNew,qHeight,qAt,_⟩ := entry
  obtain ⟨_,a,b,aAt,bAt,dSide⟩ := cut.late_source_old_index P r on old layer
  obtain ⟨i,eAt⟩ := List.mem_iff_getElem?.mp eOn
  obtain ⟨q0,q1,pos0,pos1,pair,step⟩ := (cut.walkC.reverse P r).edge_slot P r eAt
  obtain ⟨col0,col1,_⟩ := step.resolve_right (fun old => eNew old.2.2)
  have q0Eq : q0 = q := by
    have has : q0 ∈ sides e := by simp [pair]
    rw [eSide,Finset.mem_insert,Finset.mem_singleton] at has
    exact has.resolve_right (fun eq => (by decide : (0 : ZMod 3) ≠ 2)
      (col0.symm.trans ((congrArg c eq).trans hColor)))
  have q1Eq : q1 = h := by
    have atH : h ∈ sides e := by simp [eSide]
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at atH
    exact (atH.resolve_left (fun eq => (by decide : (0 : ZMod 3) ≠ 2)
      (col0.symm.trans ((congrArg c eq).symm.trans hColor)))).symm
  have nd : cut.vc.reverse.Nodup := by simpa using cut.simpleC
  have sameIndex : i = 2*level P r v := by
    obtain ⟨il,atI⟩ := List.getElem?_eq_some_iff.mp (q0Eq ▸ pos0)
    obtain ⟨kl,atK⟩ := List.getElem?_eq_some_iff.mp qAt
    exact nd.getElem_inj_iff.mp (atI.trans atK.symm)
  have aEq : a = h := by
    rw [sameIndex,q1Eq] at pos1
    rw [show 2*(level P r v+1)-1 = 2*level P r v+1 by omega] at aAt
    exact Option.some.inj (aAt.symm.trans pos1)
  simp [dSide,aEq]

#print axioms GuardedRelayResidual.late_source_crossing_seed
#print axioms GuardedRelayResidual.late_source_successor_on_seed

end HeZhang.FacialMap.Sphere.Branch222
