import HeZhangSphere.Branch411NearCone
import HeZhangSphere.Branch330MainPathRise

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At height one, any two distinct lower black centroids of a face
would be black vertices of both that face and the root. The unique
shared dual edge forbids two such vertices. -/
private theorem first_low_black_le_one {q : Face G}
    (atOne : height P r (corner q) = 6) : (lows P r q false).length ≤ 1 := by
  classical
  have qr : q ≠ r := by intro e; rw [e,root_height] at atOne; omega
  let L := lows P r q false
  have nodup : L.Nodup := (G.facial _ (List.mem_toFinset.mp q.property)).1.filter _
  have root {v : Fin n} (vL : v ∈ L) : v ∈ q.val ∧ v ∈ r.val ∧ P.part v = false := by
    have data : v ∈ q.val ∧ P.part v = false ∧
        height P r (center v) < height P r (corner q) := by
      simpa [L,lows,below,and_assoc] using vL
    obtain ⟨p,vp,ht⟩ := black_has_low_corner P r data.2.1
    have mod := height_mod P r (corner p)
    simp only [phase] at mod
    have zero : height P r (corner p) = 0 := by have := data.2.2; omega
    have pr : p = r := by
      by_contra ne
      obtain ⟨_,_,lo⟩ := lower_incident_center P r ne
      omega
    exact ⟨data.1,pr ▸ vp,data.2.1⟩
  apply Nat.le_of_not_gt
  intro large
  have two : 1 < L.toFinset.card := by
    rwa [List.toFinset_card_of_nodup nodup]
  obtain ⟨u,um,v,vm,uv⟩ := Finset.one_lt_card.mp two
  obtain ⟨uq,ur,ub⟩ := root (List.mem_toFinset.mp um)
  obtain ⟨vq,vr,vb⟩ := root (List.mem_toFinset.mp vm)
  obtain ⟨e,ue,es⟩ := incident_dual_edge uq ur qr
  obtain ⟨d,vd,ds⟩ := incident_dual_edge vq vr qr
  have ed := sides_injective (es.trans ds.symm)
  subst d
  have cross := P.cross _ _ (adjacent G e.val)
  change P.part (dst G e) = !P.part (src G e) at cross
  rcases ue with u|u <;> rcases vd with v|v
  · exact uv (u.symm.trans v)
  · simp [u,v,ub,vb] at cross
  · simp [u,v,ub,vb] at cross
  · exact uv (u.symm.trans v)

/-- A regular first-layer high wedge in a color different from the root
comes from an actual square adjacent to the root. -/
theorem first_high_wedge_adjacent_square
    (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {q : Face G} {b : Fin n} (atOne : height P r (corner q) = 6)
    (different : c q ≠ c r) (unit : arity P r q = 1)
    (wedge : HighWedge P r q b) :
    q.val.length = 4 ∧ ∃ x ∈ r.val, x ∈ q.val := by
  classical
  have highW : ∀ w, ¬w ∈ highs P r q true := by
    intro w wm
    obtain ⟨wq,ww,wh⟩ := (high_mem P r).mp wm
    have one : (highs P r q true).length ≤ 1 := by
      let W := highs P r q true
      have nd : W.Nodup := (G.facial _ (List.mem_toFinset.mp q.property)).1.filter _
      by_contra! large
      have size : 1 < W.toFinset.card := by rwa [List.toFinset_card_of_nodup nd]
      obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp size
      obtain ⟨xq,xw,xh⟩ := (high_mem P r).mp (List.mem_toFinset.mp xm)
      obtain ⟨yq,yw,yh⟩ := (high_mem P r).mp (List.mem_toFinset.mp ym)
      exact different (two_high_color P r c proper xq yq xy xw yw xh yh)
    have cap := caps P r q
    unfold arity at unit
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) wq
    have high {v : Fin n} (t : Touch q.val w v) : v ∈ highs P r q false := by
      have vq := (touch_ends t).2
      have adj := touch_adj (List.mem_toFinset.mp q.property) t
      have vb : P.part v = false := by simp [P.cross _ _ adj,ww]
      exact (high_mem P r).mpr ⟨vq,vb,white_high_black_high P r (G.symmetric _ _ adj) vb wh vq wq⟩
    have away {v : Fin n} (t : Touch q.val w v) : v ≠ b := by
      intro e
      have low := wedge.low w (e ▸ t.symm)
      omega
    have bm : b ∈ highs P r q false := (high_mem P r).mpr ⟨wedge.onFace,wedge.black,wedge.high⟩
    have packed := packing_length [x,y,b] (highs P r q false)
      (by simp [xy,away tx,away ty]) (by simp [high tx,high ty,bm])
    simp at packed
    omega
  have blackCount := first_low_black_le_one P r atOne
  have cap := caps P r q
  unfold arity at unit
  have whiteCount : (q.val.filter P.part).length = (lows P r q true).length := by
    apply congrArg List.length
    apply List.filter_congr
    intro w wq
    have no := highW w
    have ne := radial_ne P r wq
    cases ww : P.part w
    · simp [lows,below,ww]
    · have lo : height P r (center w) < height P r (corner q) := by
        by_contra! high
        exact no ((high_mem P r).mpr ⟨wq,ww,by omega⟩)
      simp [lows,below,ww,lo]
  have whites := face_whites P q
  have flen := (G.facial _ (List.mem_toFinset.mp q.property)).2
  exact ⟨by omega,Branch411.adjacent_at_distance_one P r c proper atOne different⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.first_high_wedge_adjacent_square
