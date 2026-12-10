import HeZhangSphere.Parallel330AdjacentPorts

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable (white : P.part o = true) {i j : Face G}
variable (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include white oi oj ij si sj

omit white oi oj ij si sj in
private theorem marked_black_corner_height {b : Fin n} (black : P.part b = false)
    {q : Face G} (bq : b ∈ q.val) (hi : dist P o (corner q) < dist P o (center b)) :
    dist P o (center b) = dist P o (corner q) + 2 := by
  have r := triangle_radius P o bq
  simp [phase,black] at r
  omega

/-- At a black defect the three incident corners have the same height.
A hypothetical unmarked corner would force degree zero, and the other
two corners would each have a low wedge at the same height. -/
theorem adjacent_black_defect_plateau {b : Fin n} (defect : b ∈ faceDefects P o)
    (stop : BlackFaceStop P o b) {q : Face G}
    (bq : b ∈ q.val) (pos : 0 < dist P o (corner q))
    (hi : dist P o (corner q) < dist P o (center b)) :
    ∀ g : Face G, b ∈ g.val → dist P o (corner g) = dist P o (corner q) := by
  classical
  let M := Finset.univ.filter (fun g : Face G => b ∈ g.val ∧ faceMark P o g b)
  have defect' : faceSelectedDegree P o b + 1 < M.card := (Finset.mem_filter.mp defect).2
  have hq := marked_black_corner_height P o stop.black bq hi
  intro g bg
  by_contra ne
  have ng : g ∉ M := by
    intro gm
    have h : dist P o (corner g) < dist P o (center b) :=
      by simpa [M,faceMark,stop.black,bg] using gm
    have := marked_black_corner_height P o stop.black bg h
    omega
  have gp : g ∈ starFaces (G := G) b := by simp [starFaces,bg]
  have sub : M ⊆ (starFaces (G := G) b).erase g := by
    intro f fm
    apply Finset.mem_erase.mpr
    exact ⟨fun eq => ng (eq ▸ fm),by simpa [starFaces] using (Finset.mem_filter.mp fm).2.1⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem gp,starFaces_card] at cap
  have zero : faceSelectedDegree P o b = 0 := by omega
  have flatEdge {w : Fin n} (adj : w ∈ G.neighbors b) : triangleLevel P o b = triangleLevel P o w := by
    let e := undirected (dartOf G adj)
    have ends : (src G e = b ∧ dst G e = w) ∨ (src G e = w ∧ dst G e = b) := by
      unfold src dst
      rw [show e.val.val = edge b w from edge_pair _]
      unfold edge
      split <;> simp
    by_contra h
    have em : e ∈ Finset.univ.filter (fun e : Edge G => atVertex b e ∧ faceSelected P o e) := by
      rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> simp [atVertex,faceSelected,l,r,h,Ne.symm h]
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e,em⟩)) zero
  have whiteHigh {w : Fin n} (adj : w ∈ G.neighbors b) :
      P.part w = true ∧ dist P o (center w) = dist P o (center b) + 2 := by
    have wb : P.part w = true := by simp [P.cross _ _ adj,stop.black]
    have bo : b ≠ o := fun eq => by simpa [eq,white] using stop.black
    have eq := flatEdge adj
    have wo : w ≠ o := by
      intro eq'
      simp [eq',triangleLevel,bo] at eq
    have bm := residue P o (center b)
    have wm := residue P o (center w)
    simp [phase,stop.black,wb] at bm wm
    simp [triangleLevel,bo,wo] at eq
    exact ⟨wb,by omega⟩
  have wedge {f : Face G} (fm : f ∈ M) :
      dist P o (corner f) = dist P o (corner q) ∧ ∃ w, faceLowWedge P o f w := by
    obtain ⟨bf,mf⟩ := (Finset.mem_filter.mp fm).2
    have fh : dist P o (corner f) < dist P o (center b) := by
      simpa [faceMark,stop.black] using mf
    have eq : dist P o (corner f) = dist P o (corner q) :=
      Nat.add_right_cancel ((marked_black_corner_height P o stop.black bf fh).symm.trans hq)
    have no : o ∉ f.val := fun of' => (Nat.ne_of_gt pos) (eq.symm.trans (at_corner P o of'))
    have fm' := List.mem_toFinset.mp f.property
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors fm' bf
    obtain ⟨xw,xh⟩ := whiteHigh (touch_adj fm' tx)
    obtain ⟨yw,yh⟩ := whiteHigh (touch_adj fm' ty)
    exact ⟨eq,two_high_face_wedge P o no (Fold.touch_ends tx).2 (Fold.touch_ends ty).2 xy xw yw
      (by omega) (by omega)⟩
  obtain ⟨f,fm,k,km,fk⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
  obtain ⟨fh,x,xw⟩ := wedge fm
  obtain ⟨kh,y,yw⟩ := wedge km
  exact fk (one_face_wedge_at_height P o white oi oj ij si sj xw yw (fh.trans kh.symm)).1

omit oi oj ij si sj in
private theorem adjacent_third_arm (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o)
    {q : Face G} {b w : Fin n} (black : P.part b = false)
    (flat : ∀ g : Face G, b ∈ g.val → dist P o (corner g) = dist P o (corner q))
    (pos : 0 < dist P o (corner q)) (touch : Touch q.val b w)
    (hi : dist P o (corner q) < dist P o (center w)) :
    ∃ g a : Face G, w ∈ g.val ∧ b ∉ g.val ∧
      dist P o (corner g) = dist P o (corner q) + 6 ∧ FaceStrand P o g a := by
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have ww : P.part w = true := by simp [P.cross _ _ adj,black]
  have h := triangle_radius P o (Fold.touch_ends touch).2
  simp [phase,ww] at h
  obtain ⟨l,r,lr,bl,wl,br,wr⟩ := Fold.edge_faces adj
  have lowNbr {u} (uw : u ∈ G.neighbors w) : P.part u = false ∧
      dist P o (center u) < dist P o (center w) := by
    have bu : P.part u = false := by simp [P.cross _ _ uw,ww]
    refine ⟨bu,?_⟩
    obtain ⟨a,c,ac,wa,ua,wc,uc⟩ := Fold.edge_faces uw
    have meet : a = l ∨ a = r ∨ c = l ∨ c = r := by
      by_contra! no
      rcases Fold.triangle_faces wa wl wr no.1 no.2.1 lr wc with e|e|e
      · exact ac e.symm
      · exact no.2.2.1 e
      · exact no.2.2.2 e
    have bound {g : Face G} (ug : u ∈ g.val) (bg : b ∈ g.val) :
        dist P o (center u) < dist P o (center w) := by
      have rad := triangle_radius P o ug
      rw [flat g bg] at rad
      simp [phase,bu] at rad
      omega
    rcases meet with e|e|e|e
    · exact bound ua (e.symm ▸ bl)
    · exact bound ua (e.symm ▸ br)
    · exact bound uc (e.symm ▸ bl)
    · exact bound uc (e.symm ▸ br)
  have wo : w ≠ o := fun e => (Nat.ne_of_gt pos) (at_corner P o (e ▸ (Fold.touch_ends touch).2))
  have someHigh : ∃ g : Face G, w ∈ g.val ∧ dist P o (center w) ≤ dist P o (corner g) := by
    by_contra! allLow
    exact wo (onlyRoot w ⟨allLow,fun _ uw => (lowNbr uw).2⟩)
  obtain ⟨g,wg,wh⟩ := someHigh
  have rad := triangle_radius P o wg
  simp [phase,ww] at rad
  have rise : dist P o (corner g) = dist P o (corner q) + 6 := by omega
  have off : b ∉ g.val := fun bg => by have old := flat g bg; omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
  have low {z} (tz : Touch g.val w z) : z ∈ faceLows P o g false := by
    obtain ⟨zb,zl⟩ := lowNbr (touch_adj (List.mem_toFinset.mp g.property) tz)
    exact (face_low_mem P o).mpr ⟨(Fold.touch_ends tz).2,zb,by omega⟩
  obtain ⟨a,route⟩ := face_route_of_two_low_blacks P o onlyRoot (by omega) xy (low tx) (low ty) white
  exact ⟨g,a,wg,off,rise,route⟩

/-- A black index stop in a regular adjacent root provides the residue-one
ports and two inward strands in the actual map. -/
theorem adjacent_one_third_ports (regular : ∀ g, faceDegree P o g ≤ 2)
    (onlyRoot : ∀ v, FaceCenterPeak P o v → v = o)
    {b : Fin n} (defect : b ∈ faceDefects P o) (stop : BlackFaceStop P o b) :
    ∃ (p q gx gy a t : Face G) (u z x y : Fin n), FaceArrival P o p q u z ∧
      b ∈ q.val ∧ (∀ g : Face G, b ∈ g.val → dist P o (corner g) = dist P o (corner q)) ∧
      x ≠ y ∧ Touch q.val b x ∧ Touch q.val b y ∧
      x ∈ gx.val ∧ y ∈ gy.val ∧ b ∉ gx.val ∧ b ∉ gy.val ∧
      dist P o (corner gx) = dist P o (corner q) + 6 ∧
      dist P o (corner gy) = dist P o (corner q) + 6 ∧
      FaceStrand P o gx a ∧ FaceStrand P o gy t := by
  obtain ⟨p,q,u,z,arrival,_,bq,bz,allBlack⟩ := stop.terminal
  have rise := arrival.rise
  have pos : 0 < dist P o (corner q) := by omega
  have flat := adjacent_black_defect_plateau P o white oi oj ij si sj defect stop bq pos (allBlack b bq stop.black)
  have noRoot : o ∉ q.val := fun h => (Nat.ne_of_gt pos) (at_corner P o h)
  have diff := face_degree_low_difference P o white q
  simp only [if_neg noRoot,add_zero] at diff
  have none : faceLows P o q false = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro v vm
    obtain ⟨vq,vb,vl⟩ := (face_low_mem P o).mp vm
    exact Nat.lt_asymm vl (allBlack v vq vb)
  rw [none,Finset.card_empty] at diff
  have cap := regular q
  have zm : z ∈ faceLows P o q true :=
    (face_low_mem P o).mpr ⟨arrival.wedge.1,arrival.wedge.2.1,arrival.wedge.2.2.1⟩
  have one : faceLows P o q true = {z} := by
    have positive : 0 < (faceLows P o q true).card := Finset.card_pos.mpr ⟨z,zm⟩
    apply Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_singleton]; omega)
    intro w wm
    by_cases e : w = z
    · exact Finset.mem_singleton.mpr e
    · have two := Finset.one_lt_card.mpr ⟨w,wm,z,zm,e⟩
      omega
  have hi {w} (hit : Touch q.val b w) : dist P o (corner q) < dist P o (center w) := by
    have wq := (Fold.touch_ends hit).2
    have adj := touch_adj (List.mem_toFinset.mp q.property) hit
    have ww : P.part w = true := by simp [P.cross _ _ adj,stop.black]
    have low : ¬dist P o (center w) < dist P o (corner q) := by
      intro h
      have wm := (face_low_mem P o).mpr ⟨wq,ww,h⟩
      have wz := Finset.mem_singleton.mp (one ▸ wm)
      exact bz (wz ▸ G.symmetric _ _ adj)
    have r := triangle_radius P o wq
    simp [phase,ww] at r
    omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) bq
  obtain ⟨gx,a,xg,bx,hx,ax⟩ := adjacent_third_arm P o white onlyRoot stop.black flat pos tx (hi tx)
  obtain ⟨gy,t,yg,by',hy,ay⟩ := adjacent_third_arm P o white onlyRoot stop.black flat pos ty (hi ty)
  exact ⟨p,q,gx,gy,a,t,u,z,x,y,arrival,bq,flat,xy,tx,ty,xg,yg,bx,by',hx,hy,ax,ay⟩

#print axioms adjacent_black_defect_plateau
#print axioms adjacent_one_third_ports
end HeZhang.FacialMap.Sphere.Branch330
