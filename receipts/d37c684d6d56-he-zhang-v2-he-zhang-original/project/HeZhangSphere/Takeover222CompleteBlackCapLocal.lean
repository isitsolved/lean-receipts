import HeZhangSphere.Takeover222CompleteBlackCapGeometry

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private side_load from HeZhangSphere.Branch222Toggle
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem RelayBond.nonroot_faces_of_live_edge {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {e : Edge G} (pos : 0 < load P F e)
    {g : Face G} (gSide : g ∈ sides e) (gn : bond.shore g = !bond.shore r) :
    ∀ q ∈ sides e, bond.shore q = !bond.shore r := by
  have noCross : bond.shore (left G e) = bond.shore (right G e) := by
    by_contra neq
    obtain ⟨a,b⟩ := bond.flat e neq
    simp [load,a,b] at pos
  intro q qSide
  rw [sides,Finset.mem_insert,Finset.mem_singleton] at gSide qSide
  rcases gSide with rfl|rfl <;> rcases qSide with rfl|rfl <;> simp_all

theorem RelayBond.live_edge_has_strict_endpoint {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {e : Edge G} (pos : 0 < load P F e)
    {g : Face G} (gSide : g ∈ sides e) (gn : bond.shore g = !bond.shore r) :
    Strict bond.shore (!bond.shore r) (src G e) ∨ Strict bond.shore (!bond.shore r) (dst G e) := by
  obtain ⟨sg,dg⟩ := side_contains gSide
  by_cases src : F (src G e) = bond.band
  · have dst : F (dst G e) ≠ bond.band := by intro eq; simp [load,src,eq] at pos
    exact .inr (gn ▸ bond.strict_of_off_band P r dg dst)
  · exact .inl (gn ▸ bond.strict_of_off_band P r sg src)

theorem face_no_three_live {F : Fin n → ℚ} (bin : Binary P F) {q : Face G}
    (unit : occupancyQ P F q = 1) {a b d : Edge G}
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (as : q ∈ sides a) (bs : q ∈ sides b) (ds : q ∈ sides d)
    (al : load P F a = 1) (bl : load P F b = 1) (dl : load P F d = 1) : False := by
  classical
  let term (e : Edge G) := if q ∈ sides e then load P F e else 0
  have nonneg (e : Edge G) : 0 ≤ term e := by
    by_cases on : q ∈ sides e
    · rcases bin e with h|h <;> simp [term,on,h]
    · simp [term,on]
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b,d} : Finset (Edge G)) ⊆ Finset.univ by simp)
    (fun e _ _ => nonneg e)
  have total := side_load P F q
  change (∑ e : Edge G, term e) = _ at total
  rw [unit] at total
  have sum : (∑ e ∈ ({a,b,d} : Finset (Edge G)), term e) = 3 := by
    norm_num [Finset.sum_insert,ab,ad,bd,term,as,bs,ds,al,bl,dl]
  linarith

theorem cap_move_on_both_high_sides {a q f : Face G} {b w : Fin n}
    (move : Inward P r a q b w) {e : Edge G} (we : atVertex w e)
    (qe : q ∈ sides e) (fe : f ∈ sides e)
    (eqHeight : height P r (corner f) = height P r (corner q)) : f = q := by
  by_contra diff
  have wf := endpoints_on_face we fe
  have out := ((move.tips P r q).2.mpr rfl).2
  have bf := other_corners_shared (G.symmetric _ _ move.across) move.target out wf diff
  have same := wedge_corners P r move.start bf
  have rise := move.rise
  omega

theorem GuardedRelayResidual.arrival_white_not_strict
    {A B C : List (List (Fin n))} (proper : ∀ e : Edge G, classColor (G := G) A B (left G e) ≠
      classColor A B (right G e))
    {u v w : Fin n} {p t a q : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {b z : Fin n} (move : Inward P r a q b z)
    {f : Edge G} (old : selected P r f) (on : f ∈ cut.bt)
    (atB : atVertex b f) (side : a ∈ sides f)
    (cross : cut.bond.shore (left G f) ≠ cut.bond.shore (right G f))
    (only : ∀ e, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e = oldEdgeLayer P r f → e ∈ cut.bt) :
    ¬Strict cut.bond.shore (!cut.bond.shore r) z := by
  let s := cut.bond.shore
  intro strict
  have out := ((move.tips P r a).1.mpr rfl).2
  have other {g : Face G} (bg : b ∈ g.val) (ga : g ≠ a) : s g = !s r := by
    have inside : z ∈ g.val := other_corners_shared move.across move.start.onFace out bg ga
    exact strict g inside
  obtain ⟨g,gSide,ag⟩ : ∃ g ∈ sides f, g ≠ a := by
    have ne := fun h : left G f = right G f => proper f (congrArg (classColor A B) h)
    rcases Finset.mem_insert.mp side with eq|eq
    · exact ⟨right G f,by simp [sides],fun h => ne (eq.symm.trans h.symm)⟩
    · have h := Finset.mem_singleton.mp eq
      exact ⟨left G f,by simp [sides],fun e => ne (e.trans h)⟩
  have bg := endpoints_on_face atB gSide
  have gn := other bg ag
  have root : s a = s r := by
    have diff := (by
      intro agree
      have equal : ∀ l ∈ sides f, s l = s g := by
        intro l ls
        have asides : sides f = {a,g} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro k hk
            rw [Finset.mem_insert,Finset.mem_singleton] at hk
            exact hk.elim (fun eq => eq.symm ▸ side) (fun eq => eq.symm ▸ gSide)
          · have ne := fun h : left G f = right G f => proper f (congrArg (classColor A B) h)
            rw [sides,Finset.card_pair ne,Finset.card_pair ag.symm]
        rw [asides,Finset.mem_insert,Finset.mem_singleton] at ls
        exact ls.elim (fun e => e.symm ▸ agree) (fun e => e.symm ▸ rfl)
      exact cross ((equal (left G f) (by simp [sides])).trans (equal (right G f) (by simp [sides])).symm)
      : s a ≠ s g)
    have h : s a ≠ !s r := fun h => diff (h.trans gn.symm)
    exact (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ h
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,ai⟩ := L.corners a move.start.onFace
  obtain ⟨j,gj⟩ := L.corners g bg
  obtain ⟨h,hi,hj⟩ := (by decide : ∀ i j : Fin 3, ∃ h, h ≠ i ∧ h ≠ j) i j
  let l := L.face h
  have la : l ≠ a := fun e => hi (L.faces (e.trans ai.symm))
  have lg : l ≠ g := fun e => hj (L.faces (e.trans gj.symm))
  obtain ⟨d,atD,ds⟩ := incident_dual_edge move.start.onFace (L.incident h) la.symm
  obtain ⟨x,adj,atX,test⟩ := edge_at P r atD
  have notZ : x ≠ z := fun eq => out (endpoints_on_face (eq ▸ atX) (by simp [ds]))
  have leg := move.blackLegs x adj notZ
  have do' := test.mpr (by omega)
  have oldLayer : oldEdgeLayer P r d = oldEdgeLayer P r f := by
    have aHeight := selected_at_height P r old side
    have aHeight' := selected_at_height P r do' (by simp [ds] : a ∈ sides d)
    change height P r (corner a) = 6*oldEdgeLayer P r f at aHeight
    change height P r (corner a) = 6*oldEdgeLayer P r d at aHeight'
    omega
  have cutD : s (left G d) ≠ s (right G d) := by
    intro same
    have hl := other (L.incident h) la
    have al' : s a = s l := by
      have ac : a ∈ sides d := by simp [ds]
      have lc : l ∈ sides d := by simp [ds,l]
      rw [sides,Finset.mem_insert,Finset.mem_singleton] at ac lc
      rcases ac with x|x <;> rcases lc with y|y <;> rw [x,y] <;> simp [same]
    have impossible := root.symm.trans (al'.trans hl)
    cases c : s r <;> simp [c] at impossible
  have dOn := only d cutD do' oldLayer
  have same := local_color_pair_unique P r (classColor A B) proper atD atB
    (cut.walkB.edge_colors P r dOn) (cut.walkB.edge_colors P r on)
  have belongs : g ∈ ({a,l} : Finset (Face G)) := (same ▸ ds) ▸ gSide
  have gl : g = l := Finset.mem_singleton.mp ((Finset.mem_insert.mp belongs).resolve_left ag)
  exact lg gl.symm

#print axioms GuardedRelayResidual.arrival_white_not_strict

end HeZhang.FacialMap.Sphere.Branch222
