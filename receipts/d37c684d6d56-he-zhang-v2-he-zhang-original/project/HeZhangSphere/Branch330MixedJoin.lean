import HeZhangSphere.Branch330Integer
import HeZhangSphere.Branch600Assembly
import HeZhangSphere.Branch222Pair

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222
open private external_side from HeZhangSphere.Branch600Local
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem highWedge_lows {q : Face G} {b : Fin n} (w : HighWedge P r q b) : 2 ≤ (lows P r q true).length := by
  obtain ⟨x,y,xy,xt,yt⟩ := two_neighbors (List.mem_toFinset.mp q.property) w.onFace
  have low {z : Fin n} (t : Touch q.val b z) : z ∈ lows P r q true := by
    have c : P.part z = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),w.black]
    simp [lows,below,(touch_ends t).2,c,w.low _ t]
  have cnt := packing_length [x,y] (lows P r q true) (by simp [xy]) (by simp [low xt,low yt])
  simpa using cnt

private theorem ray_changes {t : Face G} {j f} (rep : Branch411.Repaired P r j t f)
    (e : Edge G) (changed : load P f e ≠ load P (initial P r) e) :
    ∃ g ∈ sides e, g = t ∨ ∃ b, Fan P r g b := by
  induction rep with
  | root => exact False.elim (changed rfl)
  | @extend k p u q z f rep fan hit ih =>
    by_cases same : load P (rhombusPotential f u z) e = load P f e
    · obtain ⟨g,ge,h⟩ := ih (fun eq => changed (same.trans eq))
      refine ⟨g,ge,.inr ?_⟩
      rcases h with rfl|h
      · exact ⟨u,fan⟩
      · exact h
    by_cases bu : atVertex u e <;> by_cases wz : atVertex z e
    · exact False.elim (same (by simp [rhombus_load P f fan.1 hit.wedge.2.1,bu,wz]))
    · exact ⟨p,external_side fan.2.1 hit.across hit.leftOld bu wz,.inr ⟨u,fan⟩⟩
    · exact ⟨q,external_side hit.wedge.1 (G.symmetric _ _ hit.across) hit.leftNew wz bu,.inl rfl⟩
    · exact False.elim (same (by simp [rhombus_load P f fan.1 hit.wedge.2.1,bu,wz]))

private theorem two_high_whites {q : Face G} {x y : Fin n}
    (xq : x ∈ q.val) (yq : y ∈ q.val) (xy : x ≠ y)
    (xw : P.part x = true) (yw : P.part y = true)
    (xh : height P r (corner q) < height P r (center x))
    (yh : height P r (corner q) < height P r (center y)) :
    (lows P r q true).length ≤ 1 := by
  have xn : x ∉ lows P r q true := by simp [lows,below,not_lt_of_ge xh.le]
  have yn : y ∉ lows P r q true := by simp [lows,below,not_lt_of_ge yh.le]
  have nodup := ((G.facial _ (List.mem_toFinset.mp q.property)).1).filter
    (fun v => (P.part v == true) && below P r q v)
  have pile : (x :: y :: lows P r q true).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp [xy,xn],List.nodup_cons.mpr ⟨yn,nodup⟩⟩
  have count := packing_length _ (q.val.filter P.part) pile (by
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl|rfl|hv
    · simp [xq,xw]
    · simp [yq,yw]
    · simp [lows] at hv
      simp [hv.1,hv.2.1])
  have w := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_cons] at count
  omega

theorem third_low_whites {q : Face G} {b : Fin n} (h : Third P r q b) :
    (lows P r q true).length ≤ 1 := by
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨x,y,xy,xt,yt⟩ := two_neighbors qm h.incident
  exact two_high_whites P r (touch_ends xt).2 (touch_ends yt).2 xy
    (by simp [P.cross _ _ (touch_adj qm xt),h.black])
    (by simp [P.cross _ _ (touch_adj qm yt),h.black]) (h.rise _ xt) (h.rise _ yt)

theorem fan_low_whites {q : Face G} {b : Fin n} (fan : Fan P r q b) :
    (lows P r q true).length ≤ 1 := by
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨x,y,xy,xt,yt⟩ := two_neighbors qm fan.2.1
  exact two_high_whites P r (touch_ends xt).2 (touch_ends yt).2 xy
    (by simp [P.cross _ _ (touch_adj qm xt),fan.1])
    (by simp [P.cross _ _ (touch_adj qm yt),fan.1])
    (fan_neighbor_high P r fan (touch_ends xt).2 (touch_adj qm xt))
    (fan_neighbor_high P r fan (touch_ends yt).2 (touch_adj qm yt))

/-- A source-ray change and an A-peak inward change cannot share an edge.
A changed edge names its A face. Each source-ray face has a high center
and at most one low white center. A face of the inward arm is either a
peak or has a wedge with two low white centers. -/
private theorem ray_inward_disjoint {u s t : Face G} {j f b w h}
    (rep : Branch411.Repaired P r j u f) (land : Lands P r s b (.integer t w))
    (push : Push P r (visited P r s b t) s t h)
    (cap : (lows P r u true).length ≤ 1)
    (up : ∃ v ∈ u.val, height P r (corner u) < height P r (center v))
    (tr : t ≠ r) (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (uc : c u = c r) (e : Edge G) :
    load P f e = load P (initial P r) e ∨ load P h e = load P (initial P r) e := by
  by_contra bad
  obtain ⟨a,badH⟩ := not_or.mp bad
  obtain ⟨g,ge,own⟩ := ray_changes P r rep e a
  obtain ⟨v,ve,track⟩ := push.edge e badH
  have gc : c g = c r := by
    rcases own with rfl|⟨b,fan⟩
    · exact uc
    · exact fan_root_color P r c proper fan
  have vc : c v = c r := by
    rcases track with rfl|⟨_,path⟩
    · exact (land.integer_data P r c proper).2.2
    · exact path.color P r c proper
  have eq : g = v := by
    rcases Finset.mem_insert.mp ge with e1|e1 <;> rcases Finset.mem_insert.mp ve with e2|e2
    · exact e1.trans e2.symm
    · rw [e1] at gc
      rw [Finset.mem_singleton.mp e2] at vc
      exact False.elim (proper e (gc.trans vc.symm))
    · rw [Finset.mem_singleton.mp e1] at gc
      rw [e2] at vc
      exact False.elim (proper e (vc.trans gc.symm))
    · exact (Finset.mem_singleton.mp e1).trans (Finset.mem_singleton.mp e2).symm
  subst v
  have small : (lows P r g true).length ≤ 1 := by
    rcases own with rfl|⟨b,fan⟩
    · exact cap
    · exact fan_low_whites P r fan
  rcases track with rfl|⟨_,hist⟩
  · have zero := (land.integer_data P r c proper).2.1
    have high : ∃ v ∈ g.val, height P r (corner g) < height P r (center v) := by
      rcases own with rfl|⟨b,fan⟩
      · exact up
      · exact ⟨b,fan.2.1,fan_black_high P r fan b fan.2.1 fan.1⟩
    obtain ⟨v,vg,high⟩ := high
    exact Nat.lt_asymm high (zero_arity_centers P r tr zero v vg)
  · have := highWedge_lows P r (hist.wedge P r)
    omega

private theorem band_gap (e : Edge G) :
    level P r (dst G e) ≤ level P r (src G e)+1 ∧ level P r (src G e) ≤ level P r (dst G e)+1 := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases c : P.part (src G e)
  · have := level_step r adj c; omega
  · have h : P.part (dst G e) = false := by simp [P.cross _ _ adj,c]
    have := level_step r (G.symmetric _ _ adj) h; omega

/-- All three repairs coexist at binary loads, regardless of the order
of the integer saddle and the fractional stop. -/
theorem mixed_join (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i p s t : Face G} {j f b w}
    (rep : Branch411.Repaired P r j u f) (land : Lands P r s b (.integer t w))
    (Barm : Strand P r i (corner p))
    (rise : height P r (corner i) = height P r (corner u)+6)
    (uc : c u = c r) (diff : c i ≠ c r) (tr : t ≠ r)
    (cap : (lows P r u true).length ≤ 1)
    (up : ∃ v ∈ u.val, height P r (corner u) < height P r (center v)) :
    ∃ F : Fin n → ℚ, Branch600.Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      ∀ g, occupancyQ P F g = arity P r g + (if g = r then 1 else 0) +
        (if g = p then 1 else 0) + (if g = t then 1 else 0) -
        (if g = u then 1 else 0) - (if g = i then 1 else 0) - (if g = s then 1 else 0) := by
  obtain ⟨h,push,hist⟩ := land.localized_record P r
  obtain ⟨z,bz,cz,zLow,zColors,zOcc⟩ := repair_colored P r c proper Barm
  let q := initial P r
  have old : Branch600.Binary P q := initial_binary P r
  have paint (v : Fin n) : h v = q v ∨ (h v = q v - 1 ∧ UsedColor P r c (c r) v) := by
    by_cases eq : h v = q v
    · exact .inl eq
    obtain ⟨a,d,j,k,path,mv,side,hj,hk⟩ := hist v eq
    have dz : h v = q v-1 := side.elim (fun e => e.symm ▸ hj) (fun e => e.symm ▸ hk)
    exact .inr ⟨dz,a,d,j,k,mv,path.color P r c proper,side⟩
  have point (v) : (h v = q v ∧ z v = q v) ∨
      (h v = q v - 1 ∧ z v = q v) ∨ (h v = q v ∧ z v = q v - 1) := by
    rcases paint v with e|⟨e,m⟩ <;> rcases zColors v with a|⟨a,n⟩
    · exact .inl ⟨e,a⟩
    · exact .inr (.inr ⟨e,a⟩)
    · exact .inr (.inl ⟨e,a⟩)
    · exact False.elim (diff (color_exclusive P r c proper n m))
  let H := Branch222.combine q h z
  have gap (x y) : H x - H y = h x - h y ∨ H x - H y = z x - z y ∨ H x - H y = q x - q y := by
    unfold H Branch222.combine
    rcases point x with ⟨hx,zx⟩|⟨hx,zx⟩|⟨hx,zx⟩ <;>
      rcases point y with ⟨hy,zy⟩|⟨hy,zy⟩|⟨hy,zy⟩ <;>
      simp only [hx,zx,hy,zy] <;> first | left; ring1 | right; left; ring1 | right; right; ring1
  have binH : Branch600.Binary P H := by
    intro e
    have a := push.binary e
    have b := bz e
    have base := old e
    cases col : P.part (src G e) <;> simp only [load,col,Bool.false_eq_true,if_false,if_true] at *
    · rcases gap (src G e) (dst G e) with h|h|h <;> rwa [h]
    · rcases gap (dst G e) (src G e) with h|h|h <;> rwa [h]
  obtain ⟨cf,above,bf⟩ := rep.invariants P r
  let F := Branch222.combine q f H
  have bin : Branch600.Binary P F := by
    intro e
    change load P (Branch222.combine q f H) e = 0 ∨ load P (Branch222.combine q f H) e = 1
    rw [Branch222.combine_load]
    by_cases ef : load P f e = load P q e
    · rcases binH e with l|l <;> simp [ef,l]
    have df := ray_inward_disjoint P r rep land push cap up tr c proper uc e
    have dh : load P h e = load P q e := df.resolve_left ef
    have low : level P r (src G e) < height P r (corner i)/6 ∧
        level P r (dst G e) < height P r (corner i)/6 := by
      have eq : ¬(height P r (corner u)/6 ≤ level P r (src G e) ∧
          height P r (corner u)/6 ≤ level P r (dst G e)) :=
        fun hv => ef (by simp only [load,above _ hv.1,above _ hv.2,q]; rfl)
      have bound := band_gap P r e
      rcases not_and_or.mp eq with lo|lo <;> omega
    have dz : load P z e = load P q e := by simp [load,zLow _ low.1,zLow _ low.2,q]
    have eq : load P H e = load P q e := by simp [H,Branch222.combine_load,dh,dz]
    rcases bf e with l|l <;> simp [eq,l]
  have size := Branch222.combine_card P old push.binary bz binH push.size cz
  refine ⟨F,bin,Branch222.combine_card P old bf binH bin cf size,?_⟩
  intro g
  rw [show occupancyQ P F g = _ from Branch222.combine_occupancy P q f H g,
    show occupancyQ P H g = _ from Branch222.combine_occupancy P q h z g, repaired_occupancy P r rep,push.occ,zOcc,
    show occupancyQ P q g = _ from initial_occ P r g]
  ring

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_join
