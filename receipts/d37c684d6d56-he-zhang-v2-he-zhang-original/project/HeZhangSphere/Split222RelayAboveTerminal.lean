import HeZhangSphere.Split222RelayAbove
import HeZhangSphere.Branch222FractionalCutLowTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (saddles link_exists)

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem source_selected_before_peak
    {c : Face G → ZMod 3} {j : ZMod 3} (different : (0 : ZMod 3) ≠ j)
    {p : Face G} (cp : c p = j) {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c 0 j r p vs es)
    (slots : vs.map (relayRank P r c j) = List.range' 1 (es.length+1))
    {e : Edge G} (on : e ∈ es) (old : selected P r e) :
    6*oldEdgeLayer P r e < height P r (corner p) := by
  obtain ⟨i,inside,there⟩ := List.mem_iff_getElem.mp on
  have hit : es[i]? = some e := (List.getElem?_eq_getElem inside).trans (congrArg some there)
  obtain ⟨_,_,_,_,_,tag⟩ := source_edge_slot P r different walk slots hit
  have layer := ((tag.resolve_left (fun h => h.1 old))).2.2
  have endRank := walk.end_rank P r slots
  simp [relayRank,cp] at endRank
  unfold oldEdgeLayer
  omega

include P r in
private theorem local_color_pair_unique
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {w : Fin n} {e d : Edge G} (ew : atVertex w e) (dw : atVertex w d)
    (ec : (∃ a ∈ sides e, c a = 1) ∧ (∃ b ∈ sides e, c b = 2))
    (dc : (∃ a ∈ sides d, c a = 1) ∧ (∃ b ∈ sides d, c b = 2)) : e = d := by
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨⟨a,ae,ac⟩,⟨b,be,bc⟩⟩ := ec
  obtain ⟨⟨a',ad,ac'⟩,⟨b',bd,bc'⟩⟩ := dc
  have aa : a = a' := around_distinct G c proper (endpoints_on_face ew ae)
    (endpoints_on_face dw ad) (ac.trans ac'.symm)
  have bb : b = b' := around_distinct G c proper (endpoints_on_face ew be)
    (endpoints_on_face dw bd) (bc.trans bc'.symm)
  subst a'
  subst b'
  obtain ⟨i,ia⟩ := L.corners a (endpoints_on_face ew ae)
  obtain ⟨j,jb⟩ := L.corners b (endpoints_on_face ew be)
  have ij : i ≠ j := by
    intro eq
    have colors := (congrArg c (ia.symm.trans ((congrArg L.face eq).trans jb))).symm.trans ac
    rw [bc] at colors
    exact (by decide : (2 : ZMod 3) ≠ 1) colors
  obtain ⟨x,xw,xe,_⟩ := edge_at P r ew
  obtain ⟨y,yw,yd,_⟩ := edge_at P r dw
  obtain ⟨s,sx⟩ := L.neighbors x xw
  obtain ⟨t,ty⟩ := L.neighbors y yw
  have is : i ≠ s := (neighbor_on_corner L i s).mp (ia.symm ▸ sx.symm ▸ endpoints_on_face xe ae)
  have js : j ≠ s := (neighbor_on_corner L j s).mp (jb.symm ▸ sx.symm ▸ endpoints_on_face xe be)
  have it : i ≠ t := (neighbor_on_corner L i t).mp (ia.symm ▸ ty.symm ▸ endpoints_on_face yd ad)
  have jt : j ≠ t := (neighbor_on_corner L j t).mp (jb.symm ▸ ty.symm ▸ endpoints_on_face yd bd)
  have eq : s = t := by omega
  have xy : x = y := sx.symm.trans ((congrArg L.nbr eq).trans ty)
  have xd : atVertex x d := xy.symm ▸ yd
  have wx : w ≠ x := fun eq => (G.simple w).2 (eq.symm ▸ xw)
  have ordered {a : Edge G} : src G a < dst G a := a.property
  have endpoints {a : Edge G} (aw : atVertex w a) (ax : atVertex x a) :
      (src G a,dst G a) = edge w x := by
    rcases aw with h|h <;> rcases ax with l|l
    · exact (wx (h.symm.trans l)).elim
    · have lt := ordered (a := a)
      rw [h,l] at lt
      simp [h,l,edge,le_of_lt lt]
    · have lt := ordered (a := a)
      rw [l,h] at lt
      simp [h,l,edge,not_le_of_gt lt]
    · exact (wx (h.symm.trans l)).elim
  exact Subtype.ext (Subtype.ext ((endpoints ew xe).trans (endpoints dw xd).symm))

/-- With the ordered source walks retained, there is no missed bond
in the last band of a black shared peak once both integer peaks have
been reached. The two required old crossings would have to use the
same BC edge at the shared peak. -/
theorem no_mixed_relay_black_terminal_bond_of_ordered_sources
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (cp : c p = 1) (ct : c t = 2)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab)
    (walkB : RelayWalk P r c 1 2 p t vb bt)
    (walkC : RelayWalk P r c 2 0 t r vc ca)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    (bond : RelayBond P r A B C F ab bt ca floor)
    (above : max (level P r u) (level P r v) < bond.firstLayer)
    (pastB : height P r (corner p) ≤ 6*bond.firstLayer)
    (pastC : height P r (corner t) ≤ 6*bond.firstLayer)
    (terminal : height P r (center w) = 6*bond.firstLayer+2) : False := by
  have walkCr := walkC.reverse P r
  have orderCr : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.reverse.length+1) := by
    simpa using orderC
  have onBC {e : Edge G} (old : selected P r e) (layer : oldEdgeLayer P r e = bond.firstLayer)
      (on : e ∈ ab ∨ e ∈ bt ∨ e ∈ ca) : e ∈ bt := by
    rcases on with a|b|d
    · have h := source_selected_before_peak P r (by decide) cp walkA orderA a old
      rw [layer] at h
      exact (not_lt_of_ge pastB h).elim
    · exact b
    · have rev : e ∈ ca.reverse := List.mem_reverse.mpr d
      have h := source_selected_before_peak P r (by decide) ct walkCr orderCr rev old
      rw [layer] at h
      exact (not_lt_of_ge pastC h).elim
  obtain ⟨e,et,_,eo,el,eon⟩ := bond.firstCrossings true
  obtain ⟨d,dt,_,do',dl,don⟩ := bond.firstCrossings false
  have terminal_edge {a : Edge G} (old : selected P r a) (layer : oldEdgeLayer P r a = bond.firstLayer) :=
    mixed_relay_black_terminal_old_edges P r part ac bc cc qa qb qc ra sq none
      pb tc first second uv above pastB pastC terminal old layer
  have eq := local_color_pair_unique P r c proper (terminal_edge eo el) (terminal_edge do' dl)
    (walkB.edge_colors P r (onBC eo el eon)) (walkB.edge_colors P r (onBC do' dl don))
  rw [eq,dt] at et
  contradiction

/-- A high missed bond of the ordered relay needs a higher integer peak,
a shared peak in a later band, or the white shared terminal in this band. -/
theorem mixed_relay_above_remaining_bands_of_ordered_sources
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (cp : c p = 1) (ct : c t = 2)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    {va vb vc : List (Face G)}
    (walkA : RelayWalk P r c 0 1 r p va ab)
    (walkB : RelayWalk P r c 1 2 p t vb bt)
    (walkC : RelayWalk P r c 2 0 t r vc ca)
    (orderA : va.map (relayRank P r c 1) = List.range' 1 (ab.length+1))
    (orderC : vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1))
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (Branch600.initial P r) e +
      toggle P r ab e + toggle P r bt e + toggle P r ca e)
    (above : max (level P r u) (level P r v) < bond.firstLayer) :
    6*bond.firstLayer < height P r (corner p) ∨ 6*bond.firstLayer < height P r (corner t) ∨
      bond.firstLayer < level P r w ∨ (bond.firstLayer = level P r w ∧ P.part w = true) := by
  by_cases peakB : 6*bond.firstLayer < height P r (corner p)
  · exact .inl peakB
  by_cases peakC : 6*bond.firstLayer < height P r (corner t)
  · exact .inr (.inl peakC)
  have shared : bond.firstLayer ≤ level P r w := by
    by_contra! pastShared
    exact no_mixed_relay_bond_above_peaks P r part ac bc cc qa qb qc ra sq none
      pb tc first second uv bond loads above (not_lt.mp peakB) (not_lt.mp peakC) pastShared
  rcases lt_or_eq_of_le shared with below|terminal
  · exact .inr (.inr (.inl below))
  cases color : P.part w
  · have mod := height_mod P r (center w)
    simp [phase,color] at mod
    have wh : height P r (center w) = 6*bond.firstLayer+2 := by
      unfold level at terminal
      omega
    exact (no_mixed_relay_black_terminal_bond_of_ordered_sources P r part ac bc cc qa qb qc
      ra sq none pb tc first second uv c proper cp ct walkA walkB walkC orderA orderC
      bond above (not_lt.mp peakB) (not_lt.mp peakC) wh).elim
  · exact .inr (.inr (.inr ⟨terminal,rfl⟩))

#print axioms no_mixed_relay_black_terminal_bond_of_ordered_sources
#print axioms mixed_relay_above_remaining_bands_of_ordered_sources
end HeZhang.FacialMap.Sphere.Branch222
