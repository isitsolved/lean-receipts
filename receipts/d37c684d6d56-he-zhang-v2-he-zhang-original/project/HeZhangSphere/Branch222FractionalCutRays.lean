import HeZhangSphere.Branch222FractionalCutTrace

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem color_cap (q : Face G) (b : Bool) : (q.val.filter (fun x => P.part x == b)).length ≤ 3 := by
  have white := face_whites P q
  have f := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have total := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at total
  cases b with
  | false =>
    have eq : q.val.filter (fun x => P.part x == false) = q.val.filter (fun x => !P.part x) := by
      apply List.filter_congr
      intro x _
      cases P.part x <;> rfl
    rw [eq]
    omega
  | true =>
    have eq : q.val.filter (fun x => P.part x == true) = q.val.filter P.part := by
      apply List.filter_congr
      intro x _
      cases P.part x <;> rfl
    rw [eq]
    omega

private theorem low_of_fan {q : Face G} {b : Fin n} (fan : Fan P r q b) (qr : q ≠ r) :
    ∃ x ∈ q.val, P.part x = true ∧ height P r (center x) < height P r (corner q) := by
  obtain ⟨x,xq,h⟩ := lower_incident_center P r qr
  have sides : P.part x = true := by
    cases co : P.part x
    · exact False.elim (Nat.lt_asymm h (fan_black_high P r fan x xq co))
    · rfl
  exact ⟨x,xq,sides,h⟩

private theorem fan_unique_of_low {q : Face G} {b d z : Fin n} (fan : Fan P r q b) (fan' : Fan P r q d)
    (zq : z ∈ q.val) (wz : P.part z = true) (low : height P r (center z) < height P r (corner q)) : b = d := by
  have qf := List.mem_toFinset.mp q.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors qf zq
  have black {v : Fin n} (t : Touch q.val z v) : P.part v = false := by simp [P.cross _ _ (touch_adj qf t),wz]
  have noTouch {u : Fin n} (f : Fan P r q u) : ¬Touch q.val z u := fun t =>
    Nat.lt_asymm low (fan_neighbor_high P r f zq (touch_adj qf t.symm))
  by_contra ne
  have m : ∀ v ∈ [x,y,b,d], v ∈ q.val.filter (fun x => P.part x == false) := by
    simp [(touch_ends tx).2,(touch_ends ty).2,black tx,black ty,fan.2.1,fan.1,fan'.2.1,fan'.1]
  have nd : [x,y,b,d].Nodup := by
    simp [xy,ne,show x ≠ b from fun e => noTouch fan (e ▸ tx),
      show y ≠ b from fun e => noTouch fan (e ▸ ty),show x ≠ d from fun e => noTouch fan' (e ▸ tx),
      show y ≠ d from fun e => noTouch fan' (e ▸ ty)]
  have le := packing_length _ _ nd m
  have cap := color_cap P q false
  simp only [List.length_cons,List.length_nil] at le
  omega

private theorem low_white_unique_of_fan {q : Face G} {b x y : Fin n} (fan : Fan P r q b)
    (xq : x ∈ q.val) (yq : y ∈ q.val) (wx : P.part x = true) (wy : P.part y = true)
    (xlow : height P r (center x) < height P r (corner q))
    (ylow : height P r (center y) < height P r (corner q)) : x = y := by
  have qf := List.mem_toFinset.mp q.property
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors qf fan.2.1
  have white {w : Fin n} (t : Touch q.val b w) : P.part w = true := by simp [P.cross _ _ (touch_adj qf t),fan.1]
  have high {w : Fin n} (t : Touch q.val b w) : height P r (corner q) < height P r (center w) :=
    fan_neighbor_high P r fan (touch_ends t).2 (touch_adj qf t)
  by_contra xy
  have m : ∀ z ∈ [u,v,x,y], z ∈ q.val.filter (fun w => P.part w == true) := by
    simp [(touch_ends tu).2,(touch_ends tv).2,white tu,white tv,xq,yq,wx,wy]
  have nd : [u,v,x,y].Nodup := by
    simp [uv,xy,show u ≠ x from fun eq => Nat.lt_asymm xlow (eq ▸ high tu),
      show v ≠ x from fun eq => Nat.lt_asymm xlow (eq ▸ high tv),
      show u ≠ y from fun eq => Nat.lt_asymm ylow (eq ▸ high tu),
      show v ≠ y from fun eq => Nat.lt_asymm ylow (eq ▸ high tv)]
  have le := packing_length _ _ nd m
  have cap := color_cap P q true
  simp only [List.length_cons,List.length_nil] at le
  omega

private theorem unique_previous_fan {q p s : Face G} {b d u v : Fin n}
    (fan : Fan P r q b) (a : Follows P r p u q b) (e : Follows P r s v q d)
    (prev : Fan P r p u) (prev' : Fan P r s v) : p = s ∧ u = v := by
  obtain ⟨x,xq,xu,xp,uq,white,lo,_⟩ := a.witness
  obtain ⟨y,yq,yv,ys,vq,white',lo',_⟩ := e.witness
  obtain rfl := low_white_unique_of_fan P r fan xq yq white white' lo lo'
  have uv : u = v := next_white_unique xq (G.symmetric _ _ xu) (G.symmetric _ _ yv) uq vq
  subst v
  obtain ⟨l,m,lm,ul,xl,um,xm⟩ := edge_faces xu
  have pl : p ≠ l := fun eq => xp (eq ▸ xl)
  have pm : p ≠ m := fun eq => xp (eq ▸ xm)
  rcases triangle_faces prev.2.1 ul um pl pm lm prev'.2.1 with eq|eq|eq
  · exact ⟨eq.symm,rfl⟩
  · exact False.elim (ys (eq ▸ xl))
  · exact False.elim (ys (eq ▸ xm))

/-- Distinct actual source rays cannot meet at a positive integer fan
corner. The incoming white and its exterior black vertex are forced by
the preceding rhombus, so one can trace a putative meeting back to the root. -/
theorem source_rays_disjoint {x y : Fin n} {k : ℕ} (pos : 0 < k)
    {q : Face G} {b d : Fin n} (a : Arm P r x k q b) (e : Arm P r y k q d) : x = y := by
  have backward {k : ℕ} {x y : Fin n} {q s : Face G} {b d : Fin n} (a : Arm P r x (k+1) q b) :
      Arm P r y (k+1) s d → q = s → x = y := by
    induction k generalizing q s b d with
    | zero =>
      intro e eq
      subst s
      cases a with
      | step base p new =>
        cases e with
        | step alt d new' =>
          cases base
          cases alt
          exact (unique_previous_fan P r new p d (by assumption) (by assumption)).2
    | succ k ih =>
      intro e eq
      subst s
      cases a with
      | step above f next =>
        cases e with
        | step other g next' =>
          have eq := (unique_previous_fan P r next f g (above.fan P r) (other.fan P r)).1
          exact ih above other eq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact backward a e rfl

/-- A positive fan corner admits a unique fan center. -/
theorem nonroot_fan_center_unique {q : Face G} (qr : q ≠ r) {b d : Fin n}
    (a : Fan P r q b) (e : Fan P r q d) : b = d := by
  obtain ⟨z,zq,white,lo⟩ := low_of_fan P r a qr
  exact fan_unique_of_low P r a e zq white lo

/-- Rays stopping at distinct fractional saddles have distinct positive
layer corners wherever both rays are still present. -/
theorem distinct_stopped_source_corners {baseA baseC u v : Fin n} (different : u ≠ v)
    (stopA : StopsAt P r baseA (center u)) (stopC : StopsAt P r baseC (center v))
    {j : ℕ} (pos : 0 < j) {g d : Face G} {x y : Fin n}
    (rayA : Arm P r baseA j g x) (rayC : Arm P r baseC j d y) : g ≠ d := by
  intro eq
  subst d
  have base := source_rays_disjoint P r pos rayA rayC
  have same := single_stop P r stopA (base.symm ▸ stopC)
  exact different (by simpa using same)

/-- Away from its unique low white tip, a nonroot corner with a live fan
has the original integer level around its entire rim. -/
theorem fan_rim_level {q : Face G} {b z : Fin n} (fan : Fan P r q b) (low : LowWedge P r q z)
    {x : Fin n} (xq : x ∈ q.val) (xz : x ≠ z) : level P r x = height P r (corner q)/6 := by
  have rad := height_of_radius P r xq
  have hq := height_mod P r (corner q)
  simp only [phase] at hq
  cases c : P.part x with
  | false =>
    have hi := fan_black_high P r fan x xq c
    simp [phase,c] at rad
    unfold level
    omega
  | true =>
    have hi : ¬height P r (center x) < height P r (corner q) := fun l =>
      xz (low_white_unique_of_fan P r fan xq low.1 c low.2.1 l low.2.2.1)
    simp [phase,c] at rad
    unfold level
    omega

#print axioms source_rays_disjoint
#print axioms nonroot_fan_center_unique
#print axioms distinct_stopped_source_corners
#print axioms fan_rim_level
end HeZhang.FacialMap.Sphere.Branch222
