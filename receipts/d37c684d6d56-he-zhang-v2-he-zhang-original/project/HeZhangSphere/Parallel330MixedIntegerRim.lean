import HeZhangSphere.Branch330FractionalJunction
import HeZhangSphere.Branch222Pair
import HeZhangSphere.Sprint330AnchorBoundary

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private ray_low_from_strict from HeZhangSphere.Branch330FractionalJunction
open private at_load from HeZhangSphere.Branch600Repair

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Opposite centroid motions have incompatible local band patterns.
This also applies when the two faces are in consecutive integer bands. -/
theorem source_inward_targets_disjoint {p q a t : Face G} {u z b w x : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z) (mv : Inward P r a t b w)
    (srcMove : x = u ∨ x = z) (inMove : x = b ∨ x = w) : False := by
  obtain ⟨lu,lz,low,high⟩ := Branch411.arrival_levels P r fan arr
  rcases srcMove with e|e <;> subst x <;> rcases inMove with e|e
  · subst b
    obtain ⟨v,y,vy,tv,ty⟩ := two_neighbors (List.mem_toFinset.mp a.property) mv.start.onFace
    have wOut := ((mv.tips P r a).1.mpr rfl).2
    have leg {v : Fin n} (tv : Touch a.val u v) (vz : v ≠ z) : False := by
      have adj := touch_adj (List.mem_toFinset.mp a.property) tv
      have vw : v ≠ w := fun e => wOut (e ▸ (touch_ends tv).2)
      have lowV := low v adj vz
      have legV := mv.blackLegs v adj vw
      omega
    by_cases vz : v = z
    · exact leg ty (fun e => vy (vz.trans e.symm))
    · exact leg tv vz
  · exact Bool.noConfusion (fan.1.symm.trans (e.symm ▸ mv.white))
  · exact Bool.noConfusion (arr.wedge.2.1.symm.trans (e.symm ▸ mv.start.black))
  · subst w
    obtain ⟨v,y,vy,tv,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) arr.wedge.1
    have uOut := arr.leftNew
    have leg {v : Fin n} (tv : Touch q.val z v) : False := by
      have adj := touch_adj (List.mem_toFinset.mp q.property) tv
      have vu : v ≠ u := fun e => uOut (e ▸ (touch_ends tv).2)
      have hv := high v adj vu
      by_cases vb : v = b
      · subst v
        have := mv.flat
        omega
      · have := mv.whiteLegs v adj vb
        omega
    exact leg tv

/-- A vertex shifted by the source ray is fixed by each inward repair. -/
theorem mixed_vertex_disjoint {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h) (v : Fin n) :
    f v = initial P r v ∨ h v = initial P r v := by
  classical
  by_cases fixed : f v = initial P r v
  · exact .inl fixed
  right
  by_contra moved
  rcases ray.band P r (level P r v) with noRay|⟨p,q,u,z,fan,arr,_,_,rayValues⟩
  · exact fixed (noRay v rfl)
  rcases arm (level P r v) with noArm|⟨a,t,b,w,mv,_,_,armValues⟩
  · exact moved (noArm v rfl)
  have hitRay : v = u ∨ v = z := by
    by_contra no
    exact fixed (by simpa [no,Branch411.initial] using rayValues v rfl)
  have hitArm : v = b ∨ v = w := by
    by_contra no
    exact moved (by simpa [(not_or.mp no).1,(not_or.mp no).2] using armValues v rfl)
  exact source_inward_targets_disjoint P r fan arr mv hitRay hitArm

/-- A lowered pair in band k has an actual white leg in the preceding
band that the source ray leaves fixed. The ray raises at most one white
vertex in a band, whereas the inward black tip has two lower white legs. -/
theorem inward_has_fixed_lower_leg {i : ℕ} {t a p : Face G} {f : Fin n → ℚ} {b w : Fin n}
    (ray : Branch411.Repaired P r i t f) (mv : Inward P r a p b w) {k : ℕ}
    (bk : level P r b = k+1) :
    ∃ v ∈ G.neighbors b, level P r v = k ∧ f v = initial P r v := by
  classical
  obtain ⟨v,y,vy,tv,ty⟩ := two_neighbors (List.mem_toFinset.mp a.property) mv.start.onFace
  have wOut := ((mv.tips P r a).1.mpr rfl).2
  have leg {x : Fin n} (tx : Touch a.val b x) :
      x ∈ G.neighbors b ∧ level P r x = k ∧ P.part x = true := by
    have adj := touch_adj (List.mem_toFinset.mp a.property) tx
    have xw : x ≠ w := fun e => wOut (e ▸ (touch_ends tx).2)
    have lx := mv.blackLegs x adj xw
    exact ⟨adj,by omega,by simp [P.cross _ _ adj,mv.start.black]⟩
  obtain ⟨bv,vk,vWhite⟩ := leg tv
  obtain ⟨by',yk,yWhite⟩ := leg ty
  rcases ray.band P r k with fixed|⟨c,d,u,z,fan,arr,_,_,values⟩
  · exact ⟨v,bv,vk,fixed v vk⟩
  have vu : v ≠ u := fun e => by simp [e,fan.1] at vWhite
  have yu : y ≠ u := fun e => by simp [e,fan.1] at yWhite
  by_cases vz : v = z
  · have yz : y ≠ z := fun e => vy (vz.trans e.symm)
    exact ⟨y,by',yk,by simpa [yu,yz,Branch411.initial] using values y yk⟩
  · exact ⟨v,bv,vk,by simpa [vu,vz,Branch411.initial] using values v vk⟩

/-- A positive missed level of the source ray plus an inward arm has all
strictly lower centers on the root shore, including a lowered black tip
and its paired white center in the cut band. No gap between the ray and
inward arm is needed. -/
theorem mixed_source_inward_low_shore {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ)+1 ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ)+1) :
    ∀ x, Branch222.combine (initial P r) f h x < (k : ℚ)+1 → Strict s (s r) x := by
  classical
  let H := Branch222.combine (initial P r) f h
  let mask (x : Fin n) : ℕ := if H x = (k : ℚ)+1 then 1 else 0
  have atCut : BoundaryAt s mask 1 := fun e diff => by simp [mask,H,(cut e diff).1,(cut e diff).2]
  have off {x} (hx : H x < (k : ℚ)+1) {g : Face G} (xg : x ∈ g.val) : Strict s (s g) x :=
    strict_off_level atCut (show mask x ≠ 1 by simp [mask,hx.ne]) xg
  have leRay (v : Fin n) : H v ≤ f v := by
    rcases arm.range P r v with eq|eq <;> unfold H Branch222.combine <;> linarith
  have rootRay (v : Fin n) (hx : f v < (k : ℚ)+1) : Strict s (s r) v :=
    ray_low_from_strict P r ray k s (by
      intro u lt g ug
      exact off ((leRay u).trans_lt lt) ug) v hx
  intro x xLow
  change H x < (k : ℚ)+1 at xLow
  by_cases fLow : f x < (k : ℚ)+1
  · exact rootRay x fLow
  have moved : h x ≠ initial P r x := by
    intro fixed
    exact fLow (by simpa [H,Branch222.combine,fixed] using xLow)
  have fOld := (mixed_vertex_disjoint P r ray arm x).resolve_right moved
  have hOld := (arm.range P r x).resolve_left moved
  have xBand : level P r x = k+1 := by
    have l : (k : ℚ)+1 ≤ level P r x := by
      simpa [fOld,initial] using le_of_not_gt fLow
    have u : (level P r x : ℚ) < (k : ℚ)+2 := by
      unfold H Branch222.combine at xLow
      rw [hOld,fOld,initial] at xLow
      linarith
    have ln : k+1 ≤ level P r x := by exact_mod_cast l
    have un : level P r x < k+2 := by exact_mod_cast u
    omega
  rcases arm (k+1) with fixed|⟨a,p,b,w,mv,bk,wk,values⟩
  · exact False.elim (moved (fixed x xBand))
  have xHit : x = b ∨ x = w := by
    exact Classical.byContradiction (fun no =>
      moved (by simpa [(not_or.mp no).1,(not_or.mp no).2] using values x xBand))
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have hb : h b = initial P r b-1 := by simp [values b bk,bw]
  have hw : h w = initial P r w-1 := by simp [values w wk,bw.symm]
  have down {v : Fin n} (vk : level P r v = k+1) (hv : h v = initial P r v-1) :
      H v < (k : ℚ)+1 := by
    have unchanged := (mixed_vertex_disjoint P r ray arm v).resolve_right (by linarith)
    unfold H Branch222.combine
    rw [unchanged,hv,initial,vk]
    push_cast
    linarith
  obtain ⟨v,bv,vk,vFix⟩ := inward_has_fixed_lower_leg P r ray mv bk
  obtain ⟨g,_,_,bg,vg,_,_⟩ := edge_faces bv
  have sg := rootRay v (by rw [vFix,initial,vk]; linarith) g vg
  have bRoot := sg ▸ off (down bk hb) bg
  obtain ⟨g,_,_,bg,wg,_,_⟩ := edge_faces mv.across
  have wRoot : Strict s (s r) w := (bRoot g bg) ▸ off (down wk hw) wg
  rcases xHit with rfl|rfl
  · exact bRoot
  · exact wRoot

/-- At a missed level of the source and A-arm projection, every
originally selected crossing uses exactly one of the two gate types.
The white gate is raised from the previous band. The black gate is
lowered from the next band. -/
theorem mixed_source_inward_selected_gate {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {k : ℕ} {b w : Fin n} (bw : w ∈ G.neighbors b) (black : P.part b = false)
    (selectedEdge : level P r b ≠ level P r w)
    (cutB : Branch222.combine (initial P r) f h b = (k : ℚ))
    (cutW : Branch222.combine (initial P r) f h w = (k : ℚ)) :
    (level P r w+1 = k ∧ level P r b = k ∧ f w = initial P r w+1) ∨
      (level P r w = k ∧ level P r b = k+1 ∧ h b = initial P r b-1) := by
  have gap := (level_step r bw black).resolve_left selectedEdge
  have gapQ : (level P r b : ℚ) = (level P r w : ℚ)+1 := by exact_mod_cast gap
  have offsets (v : Fin n) :
      (f v = initial P r v ∧ h v = initial P r v) ∨
      f v = initial P r v+1 ∧ h v = initial P r v ∨
      f v = initial P r v ∧ h v = initial P r v-1 := by
    rcases mixed_vertex_disjoint P r ray arm v with f0|h0
    · rcases arm.range P r v with h0|h1
      · exact .inl ⟨f0,h0⟩
      · exact .inr (.inr ⟨f0,h1⟩)
    · rcases ray.range P r v with f0|f1
      · exact .inl ⟨f0,h0⟩
      · exact .inr (.inl ⟨f1,h0⟩)
  unfold Branch222.combine at cutB cutW
  rcases offsets b with ⟨fb,hb⟩|⟨fb,hb⟩|⟨fb,hb⟩ <;>
    rcases offsets w with ⟨fw,hw⟩|⟨fw,hw⟩|⟨fw,hw⟩ <;>
    try (exfalso; unfold initial at *; linarith)
  · left
    refine ⟨?_,?_,fw⟩
    · exact_mod_cast (show (level P r w : ℚ)+1 = k by unfold initial at *; linarith)
    · exact_mod_cast (show (level P r b : ℚ) = k by unfold initial at *; linarith)
  · right
    refine ⟨?_,?_,hb⟩
    · exact_mod_cast (show (level P r w : ℚ) = k by unfold initial at *; linarith)
    · exact_mod_cast (show (level P r b : ℚ) = (k : ℚ)+1 by unfold initial at *; linarith)

/-- The two gate vertices are common to all originally selected
crossings at this level. The corresponding set is empty when that
repair is fixed in its candidate band. -/
theorem mixed_source_inward_crossings {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ) ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ)) :
    ∃ L U : Finset (Fin n), L.card ≤ 1 ∧ U.card ≤ 1 ∧
      (∀ v ∈ L, P.part v = true ∧ level P r v+1 = k ∧ f v = initial P r v+1) ∧
      (∀ v ∈ U, P.part v = false ∧ level P r v = k+1 ∧ h v = initial P r v-1) ∧
      ∀ e : Edge G, selected P r e → s (left G e) ≠ s (right G e) →
        (∃ v ∈ L, atVertex v e) ∨ ∃ v ∈ U, atVertex v e := by
  classical
  let L := Finset.univ.filter (fun v => P.part v = true ∧ level P r v+1 = k ∧ f v = initial P r v+1)
  let U := Finset.univ.filter (fun v => P.part v = false ∧ level P r v = k+1 ∧ h v = initial P r v-1)
  have ownsL {v : Fin n} (hv : v ∈ L) :=
    (Finset.mem_filter.mp hv).2
  have ownsU {v : Fin n} (hv : v ∈ U) :=
    (Finset.mem_filter.mp hv).2
  have Lcard : L.card ≤ 1 := by
    rcases ray.band P r (k-1) with fixed|⟨p,q,u,z,fan,arr,_,_,values⟩
    · have empty : L = ∅ := by
        ext v
        simp only [Finset.not_mem_empty,iff_false]
        intro hv
        obtain ⟨_,vk,fv⟩ := ownsL hv
        have eq := fixed v (by omega)
        change f v = initial P r v at eq
        linarith
      simp [empty]
    have sub : L ⊆ {z} := by
      intro v hv
      obtain ⟨white,vk,fv⟩ := ownsL hv
      have vu : v ≠ u := fun eq => by simp [eq,fan.1] at white
      refine Finset.mem_singleton.mpr (Classical.byContradiction (fun vz => ?_))
      have eq : f v = initial P r v := by simpa [vu,vz,Branch411.initial] using values v (by omega)
      linarith
    exact (Finset.card_le_card sub).trans (by simp)
  have Ucard : U.card ≤ 1 := by
    rcases arm (k+1) with fixed|⟨p,q,b,w,mv,_,_,values⟩
    · have empty : U = ∅ := by
        ext v
        simp only [Finset.not_mem_empty,iff_false]
        intro hv
        obtain ⟨_,vk,hv⟩ := ownsU hv
        linarith [fixed v vk]
      simp [empty]
    have sub : U ⊆ {b} := by
      intro v hv
      obtain ⟨black,vk,hv⟩ := ownsU hv
      have vw : v ≠ w := fun eq => by simp [eq,mv.white] at black
      refine Finset.mem_singleton.mpr (Classical.byContradiction (fun vb => ?_))
      have eq : h v = initial P r v := by simpa [vb,vw] using values v vk
      linarith
    exact (Finset.card_le_card sub).trans (by simp)
  refine ⟨L,U,Lcard,Ucard,fun _ => ownsL,fun _ => ownsU,fun e selectedE diff => ?_⟩
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  obtain ⟨hs,hd⟩ := cut e diff
  cases color : P.part (src G e) with
  | false =>
    have white : P.part (dst G e) = true := by simp [P.cross _ _ adj,color]
    rcases mixed_source_inward_selected_gate P r ray arm adj color selectedE hs hd with ⟨wk,_,fw⟩|⟨_,bk,hb⟩
    · exact .inl ⟨_,by simp [L,white,wk,fw],.inr rfl⟩
    · exact .inr ⟨_,by simp [U,color,bk,hb],.inl rfl⟩
  | true =>
    have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
    rcases mixed_source_inward_selected_gate P r ray arm (G.symmetric _ _ adj)
        black (Ne.symm selectedE) hd hs with ⟨wk,_,fw⟩|⟨_,bk,hb⟩
    · exact .inl ⟨_,by simp [L,color,wk,fw],.inl rfl⟩
    · exact .inr ⟨_,by simp [U,black,bk,hb],.inr rfl⟩

/-- At cut height k+1, the A pair in the current band k+1 is
strictly on the root shore. Only its successor at k+2 can supply
an inward gate to this boundary. -/
theorem mixed_current_inward_root {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ)+1 ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ)+1)
    {v : Fin n} (band : level P r v = k+1) (moved : h v ≠ initial P r v) :
    Strict s (s r) v := by
  have fOld := (mixed_vertex_disjoint P r ray arm v).resolve_right moved
  have hOld := (arm.range P r v).resolve_left moved
  apply mixed_source_inward_low_shore P r ray arm cut v
  unfold Branch222.combine
  rw [fOld,hOld,initial,band]
  push_cast
  linarith

/-- Below the fractional junction, adding the integer arm preserves the
single exceptional low face of a source-ray cut. Every low face on the
nonroot shore must be the arrival face of the source move from the
preceding band. The two shared faces and the raised black tip stay on
the root shore. -/
theorem mixed_source_inward_exception {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ)+1 ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ)+1) :
    (∀ g : Face G, height P r (corner g) ≤ 6*(k+1) → s g = s r) ∨
    ∃ (p q : Face G) (u z : Fin n), Fan P r p u ∧ Arrival P r p u q z ∧
      level P r z = k ∧ f z ≠ initial P r z ∧ height P r (corner q) = 6*(k+1) ∧
      Strict s (s r) u ∧ (∀ g : Face G, z ∈ g.val → g ≠ q → s g = s r) ∧
      ∀ g : Face G, height P r (corner g) ≤ 6*(k+1) → s g ≠ s r → g = q := by
  classical
  have root (v : Fin n) (low : f v < (k : ℚ)+1) : Strict s (s r) v := by
    apply mixed_source_inward_low_shore P r ray arm cut
    rcases arm.range P r v with eq|eq <;> unfold Branch222.combine <;> linarith
  have near (v : Fin n) (vk : level P r v < k) : Strict s (s r) v := by
    have le : (level P r v : ℚ)+1 ≤ k := by exact_mod_cast vk
    apply root
    rcases ray.range P r v with eq|eq <;> unfold Branch411.initial at eq <;> linarith
  have old (v : Fin n) (vk : level P r v = k) (fixed : f v = initial P r v) : Strict s (s r) v := by
    apply root
    rw [fixed,initial,vk]
    linarith
  have lowFace {g : Face G} (gh : height P r (corner g) ≤ 6*(k+1)) (far : s g ≠ s r) :
      ∃ v ∈ g.val, level P r v = k ∧ f v ≠ initial P r v := by
    obtain ⟨v,vg,low⟩ := lower_incident_center P r (fun e => far (congrArg s e))
    have vk : level P r v = k := by
      have le : level P r v ≤ k := by unfold level; omega
      by_contra ne
      exact far (near v (by omega) g vg)
    exact ⟨v,vg,vk,fun eq => far (old v vk eq g vg)⟩
  rcases ray.band P r k with fixed|⟨p,q,u,z,fan,arr,uk,zk,changes⟩
  · left
    intro g gh
    exact Classical.byContradiction (fun far => by
      obtain ⟨v,_,vk,moved⟩ := lowFace gh far
      exact moved (fixed v vk))
  have sidesU (a : Face G) (ua : u ∈ a.val) : s a = s r := by
    obtain ⟨v,tv,ta⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp a.property) fan.2.1 ua
    have vz : v ≠ z := fun e => arr.leftOld (e ▸ (touch_ends tv).2)
    have uv := touch_adj (List.mem_toFinset.mp p.property) tv
    have vu : v ≠ u := fun e => (G.simple u).2 (e ▸ uv)
    have arrive := Branch411.arrival_levels P r fan arr
    have vk : level P r v = k := (arrive.2.2.1 v uv vz).trans (arrive.1.symm.trans uk)
    exact old v vk (by simpa [vu,vz,Branch411.initial] using changes v vk) a (touch_ends ta).2
  have sidesZ (a : Face G) (za : z ∈ a.val) (aq : a ≠ q) : s a = s r :=
    sidesU _ (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew za aq)
  have pmod := height_mod P r (corner p)
  simp only [phase] at pmod
  have rise := arr.unitRise
  have prev := (Branch411.arrival_levels P r fan arr).1
  have changedZ : f z ≠ initial P r z := by
    have raised := changes z zk
    simp at raised
    unfold Branch411.initial at raised
    unfold initial
    linarith
  refine .inr ⟨p,q,u,z,fan,arr,zk,changedZ,by omega,sidesU,sidesZ,?_⟩
  intro g gh far
  obtain ⟨v,vg,vk,moved⟩ := lowFace gh far
  have vu : v ≠ u := fun e => far (sidesU g (e ▸ vg))
  have vz : v = z := Classical.byContradiction (fun vz =>
    moved (by simpa [vu,vz,Branch411.initial] using changes v vk))
  exact Classical.byContradiction (fun gq => far (sidesZ g (vz ▸ vg) gq))

/-- The white half of the next-band inward pair is strict on one shore.
Its only potentially zero-load incidence at the cut height is the pair's
diagonal. The boundary has even degree at every vertex, so that diagonal
is also sealed. -/
theorem mixed_next_inward_white_off_boundary {i : ℕ} {t a p : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ) ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ))
    {b w : Fin n} (mv : Inward P r a p b w) (wk : level P r w = k+1)
    (values : ∀ x, level P r x = k+1 →
      h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) :
    (∀ e : Edge G, atVertex w e → s (left G e) = s (right G e)) ∧
      (∀ u : Face G, w ∈ u.val → Strict s (s u) w) := by
  classical
  let H := Branch222.combine (initial P r) f h
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have hw : h w = initial P r w-1 := by simp [values w wk,bw.symm]
  have fw := (mixed_vertex_disjoint P r ray arm w).resolve_right (by linarith)
  have Hwk : H w = (k : ℚ) := by
    unfold H Branch222.combine
    rw [fw,hw,initial,wk]
    push_cast
    ring
  have gate {e : Edge G} (we : atVertex w e) (ze : load P H e = 0) : atVertex b e := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v,wv,ve,atW⟩ := at_load P we
    have vb : v ≠ b := fun eq => no (eq ▸ ve)
    have vw : v ≠ w := fun eq => (G.simple w).2 (eq ▸ wv)
    have vk : level P r v = k+1 := (mv.whiteLegs v wv vb).trans wk
    have hv : h v = initial P r v := by simpa [vb,vw] using values v vk
    have le : (level P r v : ℚ) ≤ H v := by
      rcases ray.range P r v with eq|eq <;>
        unfold H Branch222.combine <;> rw [hv,add_sub_cancel_right] <;>
        unfold Branch411.initial at eq <;> linarith
    simp [atW H,mv.white,Hwk] at ze
    rw [vk,Nat.cast_add,Nat.cast_one] at le
    linarith
  exact level_anchor_off_boundary_of_at_most_one_zero_load P cut
    (fun e d we wd ze zd => primal_pair_unique bw.symm we (gate we ze) wd (gate wd zd))

/-- An arrival from the preceding band shares the shore of the final
ray corner if the later raised pairs are strict. The hypothesis is
stated in terms of the final potential and applies after further moves
that keep those pairs above the omitted level. -/
theorem repaired_suffix_shore {i : ℕ} {t : Face G} {f : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) {s : Face G → Bool} {k : ℕ}
    (strictAbove : ∀ v, k ≤ level P r v → f v ≠ initial P r v →
      ∀ g : Face G, v ∈ g.val → Strict s (s g) v)
    {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (zk : level P r z+1 = k) (shifted : f z ≠ initial P r z) :
    s q = s t := by
  classical
  induction ray with
  | root => exact False.elim (shifted rfl)
  | @extend j p' b t' w old prev fan' arr' ih =>
    have zz := arr.wedge.2.1
    have zb : z ≠ b := fun eq => by simp [eq,fan'.1] at zz
    by_cases zw : z = w
    · subst w
      have bu : b = u := by
        apply Classical.byContradiction
        intro ne
        have after := Branch411.arrival_levels P r fan' arr'
        have high := after.2.2.2 u (G.symmetric _ _ arr.across) (Ne.symm ne)
        have near := after.2.1
        have base := Branch411.arrival_levels P r fan arr
        have same := base.1.trans base.2.1.symm
        omega
      subst u
      obtain ⟨a,c,ac,ba,za,bc,zc⟩ := edge_faces arr.across
      have qa : q ≠ a := fun eq => arr.leftNew (eq.symm ▸ ba)
      have qc : q ≠ c := fun eq => arr.leftNew (eq.symm ▸ bc)
      rcases triangle_faces arr.wedge.1 za zc qa qc ac arr'.wedge.1 with eq|eq|eq
      · exact (congrArg s eq).symm
      · exact False.elim (arr'.leftNew (eq.symm ▸ ba))
      · exact False.elim (arr'.leftNew (eq.symm ▸ bc))
    have oldShifted : old z ≠ initial P r z := by simpa [rhombusPotential,zb,zw] using shifted
    have pband : k ≤ height P r (corner p')/6 := by
      have lt : level P r z < height P r (corner p')/6 :=
        Nat.lt_of_not_ge (fun le => oldShifted ((prev.invariants P r).2.1 z le))
      omega
    have oldStrict (v : Fin n) (vk : k ≤ level P r v) (change : old v ≠ initial P r v) :
        ∀ g : Face G, v ∈ g.val → Strict s (s g) v := by
      apply strictAbove v vk
      have hv := (prev.range P r v).resolve_left change
      intro fixed
      unfold rhombusPotential at fixed
      split_ifs at fixed <;> unfold Branch411.initial at hv <;> unfold initial at fixed <;> linarith
    have oldSide := ih oldStrict oldShifted
    obtain ⟨lb,lw,_⟩ := Branch411.arrival_levels P r fan' arr'
    have bw : b ≠ w := unequal G (dartOf G arr'.across)
    have bOld := (prev.invariants P r).2.1 b lb.ge
    have wOld := (prev.invariants P r).2.1 w lw.ge
    have bChanged : rhombusPotential old b w b ≠ initial P r b := by
      simp [rhombusPotential,bw,bOld,Branch411.initial,initial]
    have wChanged : rhombusPotential old b w w ≠ initial P r w := by
      simp [rhombusPotential,bw.symm,wOld,Branch411.initial,initial]
    obtain ⟨a,_,_,ba,wa,_,_⟩ := edge_faces arr'.across
    have bSide := strictAbove b (by omega) bChanged p' fan'.2.1 a ba
    have wSide := strictAbove w (by omega) wChanged t' arr'.wedge.1 a wa
    exact oldSide.trans (bSide.symm.trans wSide)

/-- An exceptional low face on the nonroot shore takes the terminal face
of the fractional source ray with it. Later pairs remain strictly above
the cut even if the integer arm begins in the same intervening band. -/
theorem mixed_low_exception_takes_terminal {i : ℕ} {t : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r i t f) (arm : InwardBands P r h)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      Branch222.combine (initial P r) f h (src G e) = (k : ℚ)+1 ∧
      Branch222.combine (initial P r) f h (dst G e) = (k : ℚ)+1)
    {g : Face G} (low : height P r (corner g) ≤ 6*(k+1)) (far : s g ≠ s r) :
    s g = s t := by
  classical
  rcases mixed_source_inward_exception P r ray arm cut with root|⟨p,q,u,z,fan,arr,zk,moved,_,_,_,only⟩
  · exact False.elim (far (root g low))
  rw [only g low far]
  let H := Branch222.combine (initial P r) f h
  let mask (x : Fin n) : ℕ := if H x = (k : ℚ)+1 then 1 else 0
  have atCut : BoundaryAt s mask 1 := fun e diff => by simp [mask,H,(cut e diff).1,(cut e diff).2]
  apply repaired_suffix_shore P r ray (k := k+1) _ fan arr (by omega) moved
  intro v above changed a va
  have fRaised := (ray.range P r v).resolve_left changed
  have hFixed := (mixed_vertex_disjoint P r ray arm v).resolve_left changed
  have eq : H v = (level P r v : ℚ)+1 := by
    simp [H,Branch222.combine,fRaised,hFixed,Branch411.initial,initial]
  have le : (k : ℚ)+1 ≤ (level P r v : ℚ) := by exact_mod_cast above
  have ne : H v ≠ (k : ℚ)+1 := by linarith
  exact strict_off_level atCut (show mask v ≠ 1 by simp [mask,ne]) va

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.source_inward_targets_disjoint
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_vertex_disjoint

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_has_fixed_lower_leg
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_source_inward_low_shore

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_source_inward_selected_gate

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_source_inward_crossings

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_current_inward_root

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_source_inward_exception

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_next_inward_white_off_boundary

#print axioms HeZhang.FacialMap.Sphere.Branch330.repaired_suffix_shore

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_low_exception_takes_terminal
