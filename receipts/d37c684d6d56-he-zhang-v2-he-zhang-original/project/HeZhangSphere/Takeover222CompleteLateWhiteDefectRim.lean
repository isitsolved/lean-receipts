import HeZhangSphere.Takeover222CompleteLateWhiteRelabel

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private white_late_high_face_flanks from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private regular_selected_rim_exhaust from HeZhangSphere.Takeover222CompleteLateWhiteRelabel
open private white_contact_unique edge_at_white_rim edge_at_dart_source_eq edge_at_dart_target_eq
  from HeZhangSphere.Takeover222CompleteBlackTerminal
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem late_white_seed_white_touches_wedge
    {v y b x : Fin n} {q a h : Face G}
    (two : TwoThirds P r q b v a) (hHeight : height P r (corner h) = 6*(level P r v+1))
    (vh : v ∈ h.val) (yh : y ∈ h.val) (whiteY : P.part y = true) (yv : y ≠ v)
    (wedge : HighWedge P r h x) : Touch h.val x y := by
  have whiteV : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
  have rim := List.mem_toFinset.mp h.property
  have flank := white_late_high_face_flanks P r two rfl vh hHeight
  have notV : ¬Touch h.val x v := fun on => Nat.lt_asymm wedge.high (flank x on.symm)
  obtain ⟨d,f,df,td,tf⟩ := two_neighbors rim wedge.onFace
  have dWhite : P.part d = true := by simp [P.cross _ _ (touch_adj rim td),wedge.black]
  have fWhite : P.part f = true := by simp [P.cross _ _ (touch_adj rim tf),wedge.black]
  by_contra! noY
  have distinct : [d,f,v,y].Nodup := by
    have dv : d ≠ v := fun eq => notV (eq ▸ td)
    have fv : f ≠ v := fun eq => notV (eq ▸ tf)
    have dy : d ≠ y := fun eq => noY (eq ▸ td)
    have fy : f ≠ y := fun eq => noY (eq ▸ tf)
    simp [df,dv,fv,dy,fy,Ne.symm yv]
  have count := packing_length [d,f,v,y] (h.val.filter P.part) distinct
    (by simp [(touch_ends td).2,(touch_ends tf).2,vh,yh,dWhite,fWhite,whiteV,whiteY])
  have whites := face_whites P h
  have bound := (G.facial _ rim).2
  simp only [List.length_cons,List.length_nil] at count
  omega

private theorem late_white_seed_white_old_crossing
    {s : Face G → Bool} {v b x y : Fin n} {q a h : Face G}
    (two : TwoThirds P r q b v a) (hHeight : height P r (corner h) = 6*(level P r v+1))
    (vh : v ∈ h.val) (yh : y ∈ h.val) (whiteY : P.part y = true) (yv : y ≠ v)
    (reg : arity P r h = 1) (wedge : HighWedge P r h x)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      s (left G z) ≠ s (right G z)) :
    ∃ z, atVertex y z ∧ s (left G z) ≠ s (right G z) ∧ selected P r z ∧ h ∈ sides z := by
  classical
  have touch := late_white_seed_white_touches_wedge P r two hHeight vh yh whiteY yv wedge
  let xy := touch_adj (List.mem_toFinset.mp h.property) touch
  let z := undirected (dartOf G xy)
  have hz : h ∈ sides z := edge_at_white_rim touch
  have hy : y ≠ x := fun eq => by simp [eq,wedge.black] at whiteY
  have yLow := regular_wedge_only_high P r wedge reg y yh hy
  have xHigh := wedge.high
  have zOld : selected P r z := by
    have eAt := edge_at_dart_source_eq xy
    obtain ⟨u,xu,atU,sel⟩ := edge_at P r eAt
    have uy : u = y := by
      have xAt := edge_at_dart_target_eq xy
      have flip := P.cross _ _ xu
      have uWhite : P.part u = true := by simpa [wedge.black] using flip
      exact white_contact_unique P atU xAt uWhite whiteY
    apply sel.mpr
    rw [uy]
    unfold level
    omega
  have zCross : s (left G z) ≠ s (right G z) := by
    rcases regular_selected_rim_exhaust P r reg hHeight df (both d (by simp)).1 (both f (by simp)).1 hd hf zOld hz with eq|eq
    · exact eq.symm ▸ (both d (by simp)).2.2
    · exact eq.symm ▸ (both f (by simp)).2.2
  exact ⟨z,edge_at_dart_target_eq xy,zCross,zOld,hz⟩

/-- The two cleared exterior withdrawals already put each of the
exterior seed's other white corners into contact with the root side. -/
private theorem late_white_exterior_rim_after_clear
    {s : Face G → Bool} {v b x y : Fin n} {q a h : Face G}
    (two : TwoThirds P r q b v a) (qHeight : height P r (corner q) = 6*level P r v)
    (hHeight : height P r (corner h) = 6*(level P r v+1)) (reg : arity P r h = 1)
    (wedge : HighWedge P r h x) (hSide : s h = !s r)
    (vh : v ∈ h.val) (yq : y ∈ q.val) (yh : y ∈ h.val) (whiteY : P.part y = true)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r v+1 ∧
      s (left G z) ≠ s (right G z))
    {l : Face G} (yl : y ∈ l.val) (lHigh : 6*level P r v < height P r (corner l)) :
    (if l = h then s r else s l) = s r := by
  classical
  have yv : y ≠ v := fun eq => two.outside (eq ▸ yq)
  obtain ⟨z,yz,zCross,zOld,hz⟩ := late_white_seed_white_old_crossing P r two hHeight vh yh whiteY yv
    reg wedge df hd hf both
  have other : ∃ e ∈ sides z, e ≠ h ∧ s e = s r := by
    rw [sides,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with eq|eq
    · have ne : right G z ≠ h := fun ne => zCross (congrArg s (eq.symm.trans ne.symm))
      refine ⟨right G z,by simp [sides],ne,?_⟩
      rw [←eq,hSide] at zCross
      exact (by decide : ∀ a b : Bool, (!a) ≠ b → b = a) _ _ zCross
    · have ne : left G z ≠ h := fun ne => zCross (congrArg s (ne.trans eq))
      refine ⟨left G z,by simp [sides],ne,?_⟩
      rw [←eq,hSide] at zCross
      exact (by decide : ∀ a b : Bool, b ≠ (!a) → b = a) _ _ zCross
  obtain ⟨e,ez,eh,er⟩ := other
  have ye := endpoints_on_face yz ez
  have qe : q ≠ e := by
    intro eq
    have eHeight := selected_at_height P r zOld ez
    have hHeight' := selected_at_height P r zOld hz
    rw [←eq,qHeight] at eHeight
    omega
  have qh : q ≠ h := by intro eq; rw [eq,hHeight] at qHeight; omega
  rcases triangle_faces yq yh ye qh qe eh.symm yl with lq|lh|le
  · rw [lq,qHeight] at lHigh
    omega
  · simp [lh]
  · simp [le,eh,er]

end HeZhang.FacialMap.Sphere.Branch222
