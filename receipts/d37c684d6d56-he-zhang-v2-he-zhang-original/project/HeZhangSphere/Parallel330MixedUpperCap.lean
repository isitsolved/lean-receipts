import HeZhangSphere.Branch330FractionalBondsShrink

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private two_inward_degree from HeZhangSphere.Branch330FractionalBondsShrink
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two inward ears in the same band cannot enclose a balanced six-edge
high shore on a separated map when the two repairs use distinct colors. -/
theorem no_six_two_inward_of_separation {p : Fin n → ℕ} {d : Face G → Bool} {k : ℕ}
    (cut : BoundaryAt d p k)
    (six : boundaryLength (G := G) (highPart p d (!d r) k) = 6)
    (sq : r.val.length = 4)
    (low : ∀ v, Strict d (!d r) v → k ≤ p v)
    (root : ∀ v ∈ r.val, P.part v = true → Strict d (d r) v)
    {a a' b b' : Face G} {x w y v : Fin n}
    (am : Inward P r a a' x w) (bm : Inward P r b b' y v)
    (wv : w ≠ v) (lx : level P r x = k+1) (ly : level P r y = k+1)
    (px : p x = k) (pw : p w = k) (py : p y = k) (pv : p v = k)
    (plateau : ∀ u, p u = k → (Strict d (!d r) u ↔ u = w ∨ u = v))
    (unchanged : ∀ u, level P r u = k+1 → u ≠ x → u ≠ w → u ≠ y → u ≠ v → p u = k+1)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (different : c a ≠ c b) (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun u => !S u)) : False := by
  classical
  let R := highPart p d (!d r) k
  let S := Disk.adjoin R w
  let T := Disk.adjoin S v
  have ws := (plateau w pw).mpr (.inl rfl)
  have vs := (plateau v pv).mpr (.inr rfl)
  have bw {u z : Fin n} (ub : P.part u = false) (zw : P.part z = true) : u ≠ z := by
    rintro rfl
    simp [zw] at ub
  have xoff : ¬Strict d (!d r) x := fun hx => ((plateau x px).mp hx).elim
    (bw am.start.black am.white) (bw am.start.black bm.white)
  have yoff : ¬Strict d (!d r) y := fun hy => ((plateau y py).mp hy).elim
    (bw bm.start.black am.white) (bw bm.start.black bm.white)
  have rw' : R w = false := by simp [R,highPart,pw]
  have rv' : R v = false := by simp [R,highPart,pv]
  have gates {a a' b b' : Face G} {x w y v : Fin n}
      (am : Inward P r a a' x w) (bm : Inward P r b b' y v) (wv : w ≠ v)
      (lx : level P r x = k+1) (ly : level P r y = k+1)
      (ws : Strict d (!d r) w) (xoff : ¬Strict d (!d r) x)
      (same : ∀ u, level P r u = k+1 → u ≠ x → u ≠ w → u ≠ y → u ≠ v → p u = k+1) :
      Disk.inwardDegree G R w = 2 := by
    apply two_inward_degree (G.symmetric _ _ am.across) (by simp [R,highPart,xoff])
    intro u uw ux
    have lu := (am.whiteLegs u uw ux).trans (am.flat.symm.trans lx)
    have black : P.part u = false := by simp [P.cross _ _ uw,am.white]
    have uy : u ≠ y := by
      intro h
      subst u
      have leg := bm.blackLegs w (G.symmetric _ _ uw) wv
      have lw := am.flat.symm.trans lx
      omega
    have high : k < p u := by rw [same u lu ux (bw black am.white) uy (bw black bm.white)]; omega
    obtain ⟨g,_,_,wg,ug,_,_⟩ := edge_faces uw
    exact decide_eq_true ⟨high,(ws g wg) ▸ strict_off_level cut high.ne' ug⟩
  have wDegree := gates am bm wv lx ly ws xoff unchanged
  have vDegree := gates bm am wv.symm ly lx vs yoff (fun u hu uy uv ux uw => unchanged u hu ux uw uy uv)
  have vS : S v = false := by simp [S,Disk.adjoin,rv',wv.symm]
  have noAdj : w ∉ G.neighbors v := by
    intro h
    have col := P.cross _ _ h
    simp [am.white,bm.white] at col
  have one := Disk.adjoin_perimeter (G := G) R w rw'
  have two := Disk.adjoin_perimeter (G := G) S v vS
  change boundaryLength (G := G) S + _ = _ at one
  change boundaryLength (G := G) T + _ = _ at two
  have four : boundaryLength (G := G) T = 4 := by
    rw [wDegree,show boundaryLength (G := G) R = 6 from six] at one
    rw [Disk.adjoin_degree_same noAdj,vDegree] at two
    omega
  have room : 2 ≤ (vertices R).card := by
    rw [←wDegree]
    exact Finset.card_le_card (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩)
  have countS : (vertices S).card = (vertices R).card + 1 := Disk.adjoin_vertices rw'
  have countT : (vertices T).card = (vertices S).card + 1 := Disk.adjoin_vertices vS
  have pureEq : pureShore d (!d r) = T := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [pureShore,decide_eq_true_eq,T,S,Disk.adjoin,Bool.or_eq_true]
    constructor
    · intro hu
      rcases eq_or_lt_of_le (low u hu) with eq|high
      · rcases (plateau u eq.symm).mp hu with rfl|rfl <;> simp
      · exact .inl (.inl (decide_eq_true ⟨high,hu⟩))
    · rintro ((hi|uw)|uv)
      · exact (of_decide_eq_true hi).2
      · exact uw ▸ ws
      · exact uv ▸ vs
  have whites := face_whites P r
  obtain ⟨q,hq⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
  obtain ⟨qr,qw⟩ := List.mem_filter.mp hq
  have outT : 4 < (vertices (fun u => !T u)).card := by
    rw [←pureEq]
    exact Branch411.root_anchor_outside P r sq qr qw (root q qr qw)
  obtain ⟨cap,capLen,inside|outside⟩ :=
    Disk.square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
  · have inCap {u : Fin n} (ut : T u = true) : u ∈ cap.val := by
      apply List.mem_toFinset.mp
      rw [←inside]
      simp [vertices,ut]
    have outCap {u : Fin n} (hu : ¬Strict d (!d r) u) : u ∉ cap.val := by
      intro hit
      have hi := List.mem_toFinset.mpr hit
      rw [←inside,←pureEq] at hi
      exact hu (of_decide_eq_true (Finset.mem_filter.mp hi).2)
    have ca := Disk.opposite_corner_color c proper am.across am.start.onFace
      ((am.tips P r a).1.mpr rfl).2 (inCap (by simp [T,S,Disk.adjoin])) (outCap xoff)
    have cb := Disk.opposite_corner_color c proper bm.across bm.start.onFace
      ((bm.tips P r b).1.mpr rfl).2 (inCap (by simp [T,Disk.adjoin])) (outCap yoff)
    exact different (ca.trans cb.symm)
  · rw [outside,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp cap.property)).1,capLen] at outT
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_six_two_inward_of_separation
