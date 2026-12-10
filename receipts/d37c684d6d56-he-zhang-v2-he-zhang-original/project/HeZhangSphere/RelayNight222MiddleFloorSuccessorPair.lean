import HeZhangSphere.RelayNight222MiddleFloorWhiteUpper
import HeZhangSphere.Assembly222HeightBound
import HeZhangSphere.BondCycle

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private old_selected_sides_joined from HeZhangSphere.Split222RelayAbove
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At any old layer, an opposite crossing can be chosen in the same
original strict high component. -/
theorem relayNight222_component_opposite
    {s : Face G → Bool} {j H : ℕ} (high : H < 6*j)
    {e : Edge G} (old : selected P r e) (layer : oldEdgeLayer P r e = j)
    (cross : s (tail P e) ≠ s (head P e)) :
    ∃ d : Edge G, s (tail P d) = s (head P e) ∧ s (head P d) = s (tail P e) ∧
      selected P r d ∧ oldEdgeLayer P r d = j ∧
      Via (fun z => H < height P r z) (corner (tail P e)) (corner (tail P d)) := by
  classical
  let D (z : Site G) := H < height P r z
  let U (q : Face G) := Via D (corner (tail P e)) (corner q)
  let q (g : Face G) := decide (U g ∧ s g = s (head P e))
  have nn (d : Edge G) : 0 ≤ load P (layerPotential P r j) d := by
    rw [layer_load]
    split <;> norm_num
  have ends := old_selected_sides_joined P r old (layer.symm ▸ high)
  by_contra! missing
  have closed (d : Edge G) (live : 0 < load P (layerPotential P r j) d)
      (start : q (tail P d) = true) : q (head P d) = true := by
    obtain ⟨ds,dk⟩ := (old_layer_positive_iff P r j d).mp live
    change oldEdgeLayer P r d = j at dk
    obtain ⟨ut,st⟩ := of_decide_eq_true start
    have both := old_selected_sides_joined P r ds (dk.symm ▸ high)
    have uh : U (head P d) := ⟨ut.1,ut.2.trans both.2⟩
    apply decide_eq_true
    refine ⟨uh,?_⟩
    by_contra diff
    have dh : s (head P d) = s (tail P e) :=
      (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ diff cross
    exact missing d st dh ds dk ut
  have same := constant_on_support P (layerPotential P r j) nn q closed e
    ((old_layer_positive_iff P r j e).mpr ⟨old,layer⟩)
  have op : q (head P e) = true := decide_eq_true ⟨ends,rfl⟩
  exact cross (of_decide_eq_true (same.trans op)).2

/-- Equal-height departure and seed coincide on the actual original strand. -/
theorem RelayNight222StrandOrigin.departure_eq_seed
    {dest : Site G} {a g seed : Face G} {b x : Fin n} {move : Inward P r a g b x}
    (origin : RelayNight222StrandOrigin P r dest move seed)
    (height' : height P r (corner a) = height P r (corner seed)) : a = seed := by
  cases origin with
  | atSeed => rfl
  | after move rest =>
    have rise := move.rise
    have later := rest.seed_height_le P r
    omega

/-- If all old crossings in the last layer occur in pairs at their
black endpoints, a crossing cannot join two vertices of that layer. -/
theorem RelayBond.no_flat_crossing_at_paired_last_layer
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    {j : ℕ} (earlier : bond.firstLayer < j)
    (upper : ∀ e : Edge G, BondEdge bond.shore e →
      level P r (src G e) ≤ j ∧ level P r (dst G e) ≤ j)
    (pair : ∀ e : Edge G, BondEdge bond.shore e → selected P r e → oldEdgeLayer P r e = j →
      ∃ b d, P.part b = false ∧ atVertex b e ∧ atVertex b d ∧ e ≠ d ∧
        selected P r d ∧ BondEdge bond.shore d)
    {e : Edge G} (cross : BondEdge bond.shore e)
    (srcHigh : j ≤ level P r (src G e)) (dstHigh : j ≤ level P r (dst G e)) : False := by
  classical
  let s := bond.shore
  let good (x : Fin n) := j ≤ level P r x ∧
    ∃ a : Edge G, BondEdge s a ∧ atVertex x a ∧ ¬selected P r a
  have notOld {x : Fin n} (here : good x) {d : Edge G} (dCross : BondEdge s d)
      (dx : atVertex x d) : ¬selected P r d := by
    intro old
    obtain ⟨xHigh,a,aCross,ax,aNew⟩ := here
    have bound := upper d dCross
    have dLayer : oldEdgeLayer P r d = j := by
      rcases dx with eq|eq <;> unfold oldEdgeLayer <;> rw [←eq] at xHigh <;> omega
    obtain ⟨b,f,black,bd,bf,df,fOld,fCross⟩ := pair d dCross old dLayer
    have bHigh : level P r b = j := (selected_layer_at_black P r old bd black).symm.trans dLayer
    have same : b = x := by
      have st : level P r (src G d) ≠ level P r (dst G d) := old
      rcases dx with dx|dx <;> rcases bd with bd|bd
      · exact bd.symm.trans dx
      · rw [←dx] at xHigh
        rw [←bd] at bHigh
        omega
      · rw [←dx] at xHigh
        rw [←bd] at bHigh
        omega
      · exact bd.symm.trans dx
    subst b
    let E := ({a,d,f} : Finset (Edge G))
    have ad : a ≠ d := fun eq => aNew (eq.symm ▸ old)
    have af : a ≠ f := fun eq => aNew (eq.symm ▸ fOld)
    change BondEdge s f at fCross
    have sub : E ⊆ incidentBondEdges s x := by
      intro z zIn
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at zIn
      rcases zIn with rfl|rfl|rfl <;> simp [incidentBondEdges,aCross,ax,dCross,dx,fCross,bf]
    have count : E.card = 3 := by simp [E,ad,af,df]
    have card := Finset.card_le_card sub
    rw [count] at card
    rcases even_boundary_degree s x with z|z <;> omega
  have walkStep {x y : Fin n} (here : good x) (step : BoundaryAdjacent s x y) : good y := by
    obtain ⟨f,fc,ends⟩ := step
    have atX : atVertex x f := ends.elim (fun eq => .inl eq.1) (fun eq => .inr eq.2)
    have atY : atVertex y f := ends.elim (fun eq => .inr eq.2) (fun eq => .inl eq.1)
    have fNew := notOld here fc atX
    have flat : level P r (src G f) = level P r (dst G f) := not_ne_iff.mp fNew
    have hi := here.1
    refine ⟨?_,f,fc,atY,fNew⟩
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · rw [←r,←flat,l]
      exact hi
    · rw [←l,flat,r]
      exact hi
  obtain ⟨a,atA,ah,aOld,aLayer,_⟩ := bond.firstCrossings true
  have aCross : BondEdge s a := by
    have directed : s (tail P a) ≠ s (head P a) := by simp [s,atA,ah]
    cases col : P.part (src G a) <;> simpa [BondEdge,tail,head,col,ne_comm] using directed
  have base : good (src G e) := by
    have max' := upper e cross
    refine ⟨srcHigh,e,cross,.inl rfl,?_⟩
    intro old
    exact old (by omega)
  have reached := (bond_boundary_connected s bond.insideConnected bond.outsideConnected cross a aCross).1
  have carry {y : Fin n} (path : Reach (BoundaryAdjacent s) [] (src G e) y) : good y := by
    induction path with
    | start => exact base
    | step _ adj _ ih => exact walkStep ih adj
  have impossible := (carry reached).1
  unfold oldEdgeLayer at aLayer
  omega

#print axioms relayNight222_component_opposite
#print axioms RelayBond.no_flat_crossing_at_paired_last_layer

end HeZhang.FacialMap.Sphere.Branch222
