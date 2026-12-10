import HeZhangSphere.Branch330FractionalBondsNine

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem old_ear_is_exposed {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) :
    lowWhites P r s h ⊆ ordinaryEars P r s h := by
  classical
  intro w hw
  obtain ⟨white,lev,pure⟩ := (Finset.mem_filter.mp hw).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure,lev.le,white⟩,?_⟩
  intro g wg
  apply Nat.lt_of_not_ge
  intro low
  have clash := (low_corner_root P r cut low).symm.trans (pure g wg)
  cases b : s r <;> simp [b] at clash

/-- A band containing both old pure white ears lies strictly below the
integer part of every fractional saddle. The equality case uses the
actual missing ear at the stopping level, including residue two. -/
theorem two_old_ears_before_fractional {s : Face G → Bool} {h : ℕ}
    (sq : r.val.length = 4) (cut : BoundaryAt s (level P r) h)
    (ears : 2 ≤ (lowWhites P r s h).card) {v : Fin n} (crit : Critical P r (center v)) :
    6*(h+1)+2 ≤ height P r (center v) := by
  classical
  have large := ears.trans (Finset.card_le_card (old_ear_is_exposed P r cut))
  have above {k : ℕ} (stop : EndedRay P r k) : h < k :=
    lt_of_not_ge (fun le => by
      have small := stop.ordinary_ear_count_at_or_above P r sq s le
      omega)
  rcases crit with ⟨q,third⟩|⟨q,b,t,second⟩
  · have m := height_mod P r (corner q)
    simp only [phase] at m
    obtain ⟨i,_,_,it,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) third.incident
    have hv := (third_side_high P r third it).1
    have lower := above (third.ended_ray P r)
    omega
  · obtain ⟨_,k,_,idx,hv⟩ := two_thirds_trace P r second
    have lower := above (second.ended_ray P r)
    omega

/-- A singleton old high component at an integer band is an actual
black fractional maximum, at height exactly two above the next
integer value. -/
theorem singleton_old_high_peak {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) {v : Fin n}
    (hit : highShore P r s h v = true)
    (iso : ∀ w ∈ G.neighbors v, highShore P r s h w = false) :
    CenterPeak P r v ∧ height P r (center v) = 6*(h+1)+2 := by
  classical
  obtain ⟨gt,pure⟩ := of_decide_eq_true hit
  have low {w : Fin n} (adj : w ∈ G.neighbors v) : level P r w ≤ h := by
    apply le_of_not_gt
    intro high
    obtain ⟨g,_,_,vg,wg,_,_⟩ := edge_faces adj
    have inside : highShore P r s h w = true :=
      decide_eq_true ⟨high,(pure g vg) ▸ strict_off_level cut high.ne' wg⟩
    have bad := iso w adj
    simp [inside] at bad
  have black : P.part v = false := by
    cases co : P.part v
    · rfl
    · obtain ⟨w,adj⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors v).length by simp [G.cubic])
      have wb : P.part w = false := by simp [P.cross _ _ adj,co]
      have rel := level_step r (G.symmetric _ _ adj) wb
      have le := low adj
      omega
  have neighbor {w : Fin n} (adj : w ∈ G.neighbors v) : height P r (center w) = 6*h+4 := by
    have co : P.part w = true := by simp [P.cross _ _ adj,black]
    have m := height_mod P r (center w)
    simp [phase,co] at m
    have le := low adj
    have rel := level_step r adj black
    unfold level at *
    omega
  obtain ⟨w,adj⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors v).length by simp [G.cubic])
  have lv := neighbor adj
  have rel := level_step r adj black
  have m := height_mod P r (center v)
  simp [phase,black] at m
  have vh : height P r (center v) = 6*(h+1)+2 := by unfold level at gt rel; omega
  refine ⟨⟨?_,fun z zz => by rw [neighbor zz,vh]; omega⟩,vh⟩
  intro g vg
  obtain ⟨z,_,_,tz,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) vg
  have vz := touch_adj (List.mem_toFinset.mp g.property) tz
  have zc : P.part z = true := by simp [P.cross _ _ vz,black]
  have rad := height_of_radius P r (touch_ends tz).2
  have zh := neighbor vz
  simp [phase,zc] at rad
  omega

/-- A disconnected nine-edge old high shore has a fractional
maximal centroid at the first possible height above its band. -/
theorem disconnected_old_nine_has_first_peak {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h)
    (width : boundaryLength (G := G) (highShore P r s h) = 9)
    (outside : ∃ v, highShore P r s h v = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (disc : ¬(Disk.shoreGraph G (highShore P r s h)).Preconnected) :
    ∃ v, CenterPeak P r v ∧ height P r (center v) = 6*(h+1)+2 := by
  classical
  let R := highShore P r s h
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
      Branch600.initial P r (src G e) = (h : ℚ) ∧ Branch600.initial P r (dst G e) = (h : ℚ) := by
    obtain ⟨a,b⟩ := cut e cross
    simp [Branch600.initial,a,b]
  have nn (e : Edge G) : 0 ≤ load P (Branch600.initial P r) e := by unfold Branch600.initial; rw [height_load]; split <;> norm_num
  have gates := Disk.rational_high_gate P (Branch600.initial P r) (h : ℚ) s (!s r) nn flat R
    (fun v => by unfold R highShore highPart Branch600.initial; simp [Nat.cast_lt])
  rcases Disk.monochrome_nine_split P R gates width.le outside disc with three |
    ⟨v,T,vr,vt,shape,independent,_,_⟩
  · exact False.elim (noThree three)
  refine ⟨v,singleton_old_high_peak P r cut vr ?_⟩
  intro w wv
  change R w = false
  cases yes : R w
  · rfl
  · rcases (shape w).mp yes with eq|ht
    · exact False.elim ((G.simple v).2 (eq ▸ wv))
    · exact False.elim (independent w ht wv)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_old_ears_before_fractional
#print axioms HeZhang.FacialMap.Sphere.Branch330.singleton_old_high_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.disconnected_old_nine_has_first_peak
