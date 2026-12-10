import HeZhangSphere.Branch222IntegerTerminalEar
import HeZhangSphere.Branch222IntegerTerminalRim
import HeZhangSphere.Branch411NineStartModel

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem old_high_regular_rim_degrees {s h} (cut : BoundaryAt s (level P r) h)
    (regular : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g ≤ 1) :
    let U := gateEdges G (highShore P r s h)
    ∀ g : Face G, (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1 := by
  classical
  let R := highShore P r s h
  let U := gateEdges G R
  obtain ⟨bin,eq,_⟩ := old_high_indicator P r cut
  change supp P (indicator R) = U at eq
  dsimp only
  intro g
  obtain ⟨tailDeg,headDeg⟩ := Branch330.degree_eq_occupancy P (indicator R) bin g
  have filt (f : Edge G → Face G) :
      Finset.univ.filter (fun e => e ∈ U ∧ f e = g) = U.filter (fun e => f e = g) := by ext e; simp
  rw [eq,filt,←mass_cast] at tailDeg headDeg
  change (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
    (U.filter (fun e => tail P e = g)).card ≤ 1
  refine ⟨Nat.cast_injective (R := ℚ) (tailDeg.trans headDeg.symm),?_⟩
  have m := old_high_rim_face_mass P r cut g
  change faceMass P R g.val = _ at m
  rw [m] at tailDeg
  split at tailDeg
  · next on =>
    have reg := regular g on.1
    have same : (U.filter (fun e => tail P e = g)).card = arity P r g := by exact_mod_cast tailDeg
    exact same.trans_le reg
  · have zero : (U.filter (fun e => tail P e = g)).card = 0 := by exact_mod_cast tailDeg
    omega

/-- A genuine low ear is incident to the rim but not to a rim
triangle below a regular next layer. Its two gates meet at a white
centroid whose third primal edge is flat on that layer. -/
theorem old_arrival_rim_no_triangle {s h} (cut : BoundaryAt s (level P r) h)
    (regular : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g ≤ 1)
    {p q : Face G} {b w : Fin n} (fan : Fan P r p b) (arr : Arrival P r p b q w)
    (qh : height P r (corner q) = 6*(h+1)) (qs : s q = !s r) :
    let U := gateEdges G (highShore P r s h)
    (∃ v, RimAdj P U q v) ∧
      (∀ a c, a ≠ c → RimAdj P U q a → RimAdj P U q c → ¬RimAdj P U a c) ∧
      ∀ a, RimAdj P U q a → a ≠ q ∧ w ∈ a.val ∧ b ∈ a.val := by
  classical
  let R := highShore P r s h
  let U := gateEdges G R
  have deg := old_high_regular_rim_degrees P r cut regular q
  change (U.filter (fun e => tail P e = q)).card = (U.filter (fun e => head P e = q)).card ∧
    (U.filter (fun e => tail P e = q)).card ≤ 1 at deg
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) arr.wedge.1
  have wx := touch_adj (List.mem_toFinset.mp q.property) tx
  have wy := touch_adj (List.mem_toFinset.mp q.property) ty
  let e₁ := undirected (dartOf G wx)
  let e₂ := undirected (dartOf G wy)
  have e₁q : q ∈ sides e₁ := by
    rw [show e₁ = undirected (dartOf G wx) from rfl,dart_sides]
    rcases tx with tx|tx
    · simp [(faceOf_eq G (d := dartOf G wx)).mpr tx]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G wx))).mpr tx]
  have e₂q : q ∈ sides e₂ := by
    rw [show e₂ = undirected (dartOf G wy) from rfl,dart_sides]
    rcases ty with ty|ty
    · simp [(faceOf_eq G (d := dartOf G wy)).mpr ty]
    · simp [(faceOf_eq G (d := reverseDart G (dartOf G wy))).mpr ty]
  have pos {v : Fin n} (adj : v ∈ G.neighbors w) (touch : Touch q.val w v) :
      selected P r (undirected (dartOf G adj)) := by
    have vr := (touch_ends touch).2
    have vb : v ≠ b := fun e => arr.leftNew (e ▸ vr)
    have loc := arrival_levels P r fan arr
    have ne : level P r w ≠ level P r v := by have := loc.2.2.2 v adj vb; omega
    unfold selected src dst
    rw [edge_pair]
    unfold edge
    split
    · exact ne
    · exact ne.symm
  have h₁ : e₁ ∈ U := terminal_selected_is_gate P r cut e₁q qh qs (pos wx tx)
  have h₂ : e₂ ∈ U := terminal_selected_is_gate P r cut e₂q qh qs (pos wy ty)
  have eNe : e₁ ≠ e₂ := by
    intro eq
    rcases Disk.dart_joins wx with ⟨l₁,r₁⟩|⟨l₁,r₁⟩ <;>
      rcases Disk.dart_joins wy with ⟨l₂,r₂⟩|⟨l₂,r₂⟩
    all_goals change src G e₁ = _ at l₁; change dst G e₁ = _ at r₁
    all_goals change src G e₂ = _ at l₂; change dst G e₂ = _ at r₂
    all_goals rw [←eq] at l₂ r₂
    · exact xy (r₁.symm.trans r₂)
    · exact unequal G (dartOf G wx) (r₂.symm.trans r₁)
    · exact unequal G (dartOf G wx) (l₂.symm.trans l₁)
    · exact xy (l₁.symm.trans l₂)
  let E := U.filter (fun e => tail P e = q ∨ head P e = q)
  have edges : ({e₁,e₂} : Finset (Edge G)) ⊆ E := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨h₁,by simpa [Branch330.main_sides P,eq_comm] using e₁q⟩
    · exact Finset.mem_filter.mpr ⟨h₂,by simpa [Branch330.main_sides P,eq_comm] using e₂q⟩
  have cap : E.card ≤ 2 := by
    have same : E = (U.filter (fun e => tail P e = q)) ∪ (U.filter (fun e => head P e = q)) := by
      ext e
      simp [E,and_or_left]
    rw [same]
    exact (Finset.card_union_le _ _).trans (by omega)
  have exactly : E = {e₁,e₂} :=
    (Finset.eq_of_subset_of_card_le edges (by rw [Finset.card_pair eNe]; exact cap)).symm
  have haveArc : ∃ v, RimAdj P U q v := by
    rw [Branch330.main_sides P] at e₁q
    rcases Finset.mem_insert.mp e₁q with e|e
    · exact ⟨head P e₁,e₁,h₁,Or.inl ⟨e.symm,rfl⟩⟩
    · exact ⟨tail P e₁,e₁,h₁,Or.inr ⟨(Finset.mem_singleton.mp e).symm,rfl⟩⟩
  have through {a : Face G} (hit : RimAdj P U q a) : a ≠ q ∧ w ∈ a.val := by
    obtain ⟨ne,e,m,eq,aa⟩ := (rimAdj_iff_sides P).mp hit
    have eE : e ∈ E := Finset.mem_filter.mpr ⟨m,by simpa [Branch330.main_sides P,eq_comm] using eq⟩
    rw [exactly] at eE
    simp only [Finset.mem_insert,Finset.mem_singleton] at eE
    have atW : atVertex w e := by
      rcases eE with rfl|rfl
      · exact (dart_incident (dartOf G wx)).1
      · exact (dart_incident (dartOf G wy)).1
    have ⟨u,v⟩ := side_contains aa
    exact ⟨ne.symm,atW.elim (· ▸ u) (· ▸ v)⟩
  refine ⟨haveArc,?_,?_⟩
  swap
  · intro a hit
    obtain ⟨ne,wa⟩ := through hit
    exact ⟨ne,wa,other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wa ne⟩
  intro a c ne ra rc cross
  obtain ⟨da,wa⟩ := through ra
  obtain ⟨dc,wc⟩ := through rc
  have ba := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wa da
  have bc := other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew wc dc
  obtain ⟨d,dw,faces⟩ := incident_dual_edge wa wc ne
  obtain ⟨d',db,faces'⟩ := incident_dual_edge ba bc ne
  have dd : d = d' := sides_injective (faces.trans faces'.symm)
  have db : atVertex b d := dd.symm ▸ db
  obtain ⟨_,e,eU,ea,ec⟩ := (rimAdj_iff_sides P).mp cross
  have eq : sides e = {a,c} := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at ea ec
    rcases ea with ea|ea <;> rcases ec with ec|ec <;>
      first | exact False.elim (ne (ea.trans ec.symm)) | simp [sides,←ea,←ec,Finset.pair_comm]
  have same : e = d := sides_injective (eq.trans faces.symm)
  have wxl := (arrival_levels P r fan arr)
  have ph := arr.unitRise
  have bw : b ≠ w := unequal G (dartOf G arr.across)
  have off {v : Fin n} (vL : level P r v = h) : R v = false := by simp [R,highShore,highPart,vL]
  have rB := off (show level P r b = h by omega)
  have rW := off (show level P r w = h by omega)
  subst e
  have diff := (gateEdges_iff d).mp eU
  change R (src G d) ≠ R (dst G d) at diff
  rcases db with db|db <;> rcases dw with dw|dw
  · exact bw (db.symm.trans dw)
  · exact diff ((db.symm ▸ rB).trans (dw.symm ▸ rW).symm)
  · exact diff ((dw.symm ▸ rW).trans (db.symm ▸ rB).symm)
  · exact bw (db.symm.trans dw)

/-- In a surviving lower nine-edge band, the two actual low-ear
arrivals have a genuine three-edge arc joining their upper tips. -/
theorem negative_lower_nine_arc
    (sq : r.val.length = 4) {s h} (cut : BoundaryAt s (level P r) h)
    (regular : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g ≤ 1)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    {w z : Fin n} (wm : w ∈ lowWhites P r s h) (zm : z ∈ lowWhites P r s h) (wz : w ≠ z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    ∃ (p₁ q₁ p₂ q₂ a b : Face G) (u v : Fin n),
      Fan P r p₁ u ∧ Arrival P r p₁ u q₁ w ∧ Fan P r p₂ v ∧ Arrival P r p₂ v q₂ z ∧
      q₁ ≠ q₂ ∧
      let U := gateEdges G (highShore P r s h)
      RimAdj P U q₁ a ∧ RimAdj P U a b ∧ RimAdj P U b q₂ := by
  obtain ⟨p₁,q₁,u,f₁,r₁,h₁,_,s₁⟩ := old_ear_arrival P r sq cut wm zm wz
  obtain ⟨p₂,q₂,v,f₂,r₂,h₂,_,s₂⟩ := old_ear_arrival P r sq cut zm wm wz.symm
  have neq : q₁ ≠ q₂ := by
    intro eq
    subst q₂
    have a := arity_of_two_white_wedges P r wz r₁.wedge r₂.wedge
    have b := regular q₁ h₁
    omega
  obtain ⟨hit₁,nt₁,_⟩ := old_arrival_rim_no_triangle P r cut regular f₁ r₁ h₁ s₁
  obtain ⟨hit₂,nt₂,_⟩ := old_arrival_rim_no_triangle P r cut regular f₂ r₂ h₂ s₂
  have eq : c q₁ = c q₂ :=
    (Branch411.arrival_color P r c proper f₁ r₁).trans
      (Branch411.arrival_color P r c proper f₂ r₂).symm
  have count := (gateEdges_card_eq (G := G) (highShore P r s h)).trans nine
  obtain ⟨a,b,qa,ab,bq⟩ := rim_short_arc P count (old_high_regular_rim_degrees P r cut regular)
    c proper neq eq hit₁ hit₂ nt₁ nt₂
  exact ⟨p₁,q₁,p₂,q₂,a,b,u,v,f₁,r₁,f₂,r₂,neq,qa,ab,bq⟩

#print axioms negative_lower_nine_arc

end HeZhang.FacialMap.Sphere.Branch222
