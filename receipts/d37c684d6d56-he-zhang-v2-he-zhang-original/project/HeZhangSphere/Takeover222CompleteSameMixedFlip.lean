import HeZhangSphere.Takeover222CompleteSameMixedNext
import HeZhangSphere.BondCycle

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private regular_selected_rim_exhaust from HeZhangSphere.Takeover222CompleteLateWhiteRelabel

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Flipping the unique successor seed removes its paired crossings
regardless of which shore initially contains it. -/
theorem RelayBond.flip_one_paired_successor_seed
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    {h : Face G} {x : Fin n} (reg : arity P r h = 1) (wedge : HighWedge P r h x)
    (hHeight : height P r (corner h) = 6*(bond.firstLayer+1))
    {d f : Edge G} (df : d ≠ f) (xd : atVertex x d) (xf : atVertex x f)
    (hd : h ∈ sides d) (hf : h ∈ sides f) (dOld : selected P r d) (fOld : selected P r f)
    (dCross : BondEdge bond.shore d) (fCross : BondEdge bond.shore f)
    (locate : ∀ e : Edge G, BondEdge bond.shore e → selected P r e → bond.firstLayer < oldEdgeLayer P r e →
      oldEdgeLayer P r e = bond.firstLayer+1 ∧ h ∈ sides e) :
    let S (g : Face G) := if g = h then !bond.shore h else bond.shore g
    ∀ e : Edge G, BondEdge S e →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer := by
  classical
  let k := bond.firstLayer
  let j := k+1
  let s := bond.shore
  let S (g : Face G) := if g = h then !s h else s g
  have upper (e : Edge G) (cross : BondEdge s e) :
      level P r (src G e) ≤ j ∧ level P r (dst G e) ≤ j := by
    have noHigher (a : Edge G) (cross : BondEdge s a) (old : selected P r a) :
        oldEdgeLayer P r a ≠ k+2 := by
      intro eq
      have same := (locate a cross old (by omega)).1
      change oldEdgeLayer P r a = k+1 at same
      omega
    obtain ⟨left,right⟩ := bond.bound_of_no_old_at P r (show k < k+2 by omega) noHigher cross
    change level P r (src G e) < k+2 at left
    change level P r (dst G e) < k+2 at right
    dsimp [j]
    omega
  have noFlat {e : Edge G} (cross : BondEdge s e)
      (srcHigh : j ≤ level P r (src G e)) (dstHigh : j ≤ level P r (dst G e)) : False := by
    apply bond.no_flat_crossing_at_paired_last_layer P r (Nat.lt_succ_self k) upper _ cross srcHigh dstHigh
    intro a cross old layer
    have atH := (locate a cross old (by change oldEdgeLayer P r a = k+1 at layer; omega)).2
    rcases regular_selected_rim_exhaust P r reg hHeight df dOld fOld hd hf old atH with rfl|rfl
    · exact ⟨x,f,wedge.black,xd,xf,df,fOld,fCross⟩
    · exact ⟨x,d,wedge.black,xf,xd,df.symm,dOld,dCross⟩
  change ∀ e : Edge G, BondEdge S e → _
  intro e newCross
  apply Classical.byContradiction
  intro tooHigh
  have high : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e) := by
    by_contra! low
    exact tooHigh ⟨by dsimp [j] at low; omega,by dsimp [j] at low; omega⟩
  have incidentCross (hit : h ∈ sides e) : BondEdge s e := by
    have old := (relayNight222_successor_seed_high_edge P r reg wedge hHeight hit high).1
    rcases regular_selected_rim_exhaust P r reg hHeight df dOld fOld hd hf old hit with rfl|rfl
    · exact dCross
    · exact fCross
  have cross : BondEdge s e := by
    by_cases left : left G e = h
    · exact incidentCross (by simp [sides,left])
    by_cases right : right G e = h
    · exact incidentCross (by simp [sides,right])
    simpa [BondEdge,S,left,right] using newCross
  have old : selected P r e := fun eq => by
    have srcHigh := high.elim id (fun dstHigh => eq ▸ dstHigh)
    exact noFlat cross srcHigh (eq ▸ srcHigh)
  have bound := upper e cross
  have atH := (locate e cross old (by unfold oldEdgeLayer; dsimp [j] at high; omega)).2
  change s (left G e) ≠ s (right G e) at cross
  change S (left G e) ≠ S (right G e) at newCross
  rw [sides,Finset.mem_insert,Finset.mem_singleton] at atH
  rcases atH with eh|eh
  · have other : right G e ≠ h := fun eq => cross (congrArg s (eh.symm.trans eq.symm))
    have mark : s (right G e) = !s h :=
      (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ (eh ▸ cross)
    apply newCross
    simp [S,←eh,other,mark]
  · have other : left G e ≠ h := fun eq => cross (congrArg s (eq.trans eh))
    have mark : s (left G e) = !s h :=
      (by decide : ∀ a b : Bool, b ≠ a → b = !a) _ _ (eh ▸ cross)
    apply newCross
    simp [S,←eh,other,mark]

#print axioms RelayBond.flip_one_paired_successor_seed

end HeZhang.FacialMap.Sphere.Branch222
