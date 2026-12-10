import HeZhangSphere.LayerFlow

namespace HeZhang.FacialMap.Sphere.Fold
open Site

variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem height_of_radius {q : Face G} {v : Fin n} (hv : v ∈ q.val) :
    height P r (center v) = height P r (corner q) + phase P (center v) ∨
    height P r (center v) + (6 - phase P (center v)) = height P r (corner q) := by
  have lo := height_le_step r (MeshStep.radius (P := P) hv)
  have hi := height_le_step r (MeshStep.radiusRev (P := P) hv)
  have hc := height_mod P r (center v)
  have hf := height_mod P r (corner q)
  cases e : P.part v <;> simp [phase,e] at * <;> omega

private theorem incident_left (e : Edge G) : src G e ∈ (left G e).val :=
  (dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))).1

private theorem incident_right (e : Edge G) : src G e ∈ (right G e).val :=
  (dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))).2

private theorem tight_last {t : Site G} (hne : t ≠ corner r) :
    ∃ s w, MeshStep P s t w ∧ height P r s + w = height P r t := by
  have last {v d} (path : MeshPath P (corner r) v d) (ne : v ≠ corner r) :
      ∃ s w j, MeshPath P (corner r) s j ∧ MeshStep P s v w ∧ j+w=d := by
    cases path with
    | nil => exact False.elim (ne rfl)
    | step path a => exact ⟨_,_,_,path,a,rfl⟩
  obtain ⟨s,w,j,p,a,e⟩ := last (height_path P r t) hne
  classical
  have lo : height P r s ≤ j := Nat.find_min' (mesh_reaches P r s) p
  have hi := height_le_step r a
  exact ⟨s,w,a,by omega⟩

/-- At a non-root corner at least one incident center is strictly lower.
A tight corner-to-corner step also factors tightly through an incident center. -/
theorem lower_incident_center {q : Face G} (ne : q ≠ r) :
    ∃ v ∈ q.val, height P r (center v) < height P r (corner q) := by
  have via {f g : Face G} {x : Fin n} (xf : x ∈ f.val) (xg : x ∈ g.val)
      (tight : height P r (corner f)+6 = height P r (corner g)) :
      ∃ v ∈ g.val, height P r (center v) < height P r (corner g) := by
    refine ⟨x,xg,?_⟩
    have h := height_le_step r (MeshStep.radius (P := P) xf)
    cases e : P.part x <;> simp [phase,e] at h <;> omega
  obtain ⟨_,_,a,e⟩ := tight_last P r (t := corner q) (by simp [ne])
  cases a with
  | ridge k => exact via (incident_left k) (incident_right k) e
  | ridgeRev k => exact via (incident_right k) (incident_left k) e
  | @radiusRev f x hx =>
    exact ⟨x,hx,by cases h : P.part x <;> simp [phase,h] at e <;> omega⟩

/-- A lower corner always supplies a tight last radius to a black
triangle center. A tight incoming center-to-center arc can be rerouted
through an incident corner of that same edge. -/
theorem black_has_low_corner {b : Fin n} (hb : P.part b = false) :
    ∃ q : Face G, b ∈ q.val ∧ height P r (corner q)+2 = height P r (center b) := by
  obtain ⟨_,_,a,eq⟩ := tight_last P r (t := center b) (by simp)
  cases a with
  | radius h => exact ⟨_,h,by simpa [phase,hb] using eq⟩
  | @across w _ adj =>
    have hw : P.part w = true := by have := P.cross w b adj; cases e : P.part w <;> simp_all
    obtain ⟨f,hf,d⟩ := dart_iff.mp adj
    let q : Face G := ⟨f,List.mem_toFinset.mpr hf⟩
    obtain ⟨wq,bq⟩ := dart_ends d
    refine ⟨q,bq,?_⟩
    have h₁ := height_le_step r (MeshStep.radiusRev (P := P) (f := q) wq)
    have h₂ := height_le_step r (MeshStep.radius (P := P) (f := q) bq)
    simp [phase,hb,hw] at eq h₁ h₂
    omega

theorem touch_ends {q : List (Fin n)} {x y} (d : Touch q x y) :
    x ∈ q ∧ y ∈ q := d.elim dart_ends (fun e => (dart_ends e).symm)

theorem face_whites (q : Face G) :
    2 * (q.val.filter P.part).length = q.val.length := by
  have p : (q.val.rotateLeft 1).Perm q.val := by
    dsimp only [List.rotateLeft]; split
    · rfl
    · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
  have first : (darts q.val).map Prod.fst = q.val := List.map_fst_zip p.length_eq.ge
  have last : (darts q.val).map Prod.snd = q.val.rotateLeft 1 := List.map_snd_zip p.length_eq.le
  have eq : (darts q.val).countP (P.part ∘ Prod.snd) =
      (darts q.val).countP ((fun x => !P.part x) ∘ Prod.fst) := by
    apply List.countP_congr
    intro d hd
    have h := P.cross _ _ (dart_iff.mpr ⟨_,List.mem_toFinset.mp q.property,hd⟩)
    simp [Function.comp_def,h]
  rw [← List.countP_map, ← List.countP_map,last,first,p.countP_eq] at eq
  simp only [List.countP_eq_length_filter] at eq
  have total := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at total
  omega

/-- Any face through a vertex of q shares with q an actual neighbor of
that vertex, including when both faces are q. -/
private theorem shared_neighbor {q g : Face G} {x}
    (xq : x ∈ q.val) (xg : x ∈ g.val) :
    ∃ y, y ∈ q.val ∧ y ∈ g.val ∧ y ∈ G.neighbors x := by
  obtain ⟨y,hy,gy⟩ := common_edge_at_vertex (List.mem_toFinset.mp q.property)
    (List.mem_toFinset.mp g.property) xq xg
  exact ⟨y,(touch_ends hy).2,(touch_ends gy).2,touch_adj (List.mem_toFinset.mp q.property) hy⟩

theorem white_high_black_high {q : Face G} {b w} (adj : w ∈ G.neighbors b)
    (black : P.part b = false) (high : height P r (corner q) < height P r (center w))
    (bq : b ∈ q.val) (wq : w ∈ q.val) : height P r (corner q) < height P r (center b) := by
  have h₁ := height_of_radius P r bq
  have h₂ := height_of_radius P r wq
  have h₃ := centroid_gap r adj black
  have hw : P.part w = true := by simp [P.cross _ _ adj,black]
  simp [phase,black,hw] at h₁ h₂
  omega

/-- Two high white triangle centers around q force every incident black
center high. Each black center touches two distinct whites, and a face of
length four or six has at most three white vertices. -/
theorem all_black_high {q : Face G} {u v : Fin n} (uq : u ∈ q.val) (vq : v ∈ q.val)
    (uv : u ≠ v) (wu : P.part u = true) (wv : P.part v = true)
    (hu : height P r (corner q) < height P r (center u))
    (hv : height P r (corner q) < height P r (center v)) {b : Fin n}
    (bq : b ∈ q.val) (black : P.part b = false) : height P r (corner q) < height P r (center b) := by
  have face := List.mem_toFinset.mp q.property
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors face bq
  have ax := touch_adj face tx
  have ay := touch_adj face ty
  have xq := (touch_ends tx).2
  have yq := (touch_ends ty).2
  by_contra low
  have exclude {a} (aq : a ∈ q.val) (adj : a ∈ G.neighbors b) :
      a ≠ u ∧ a ≠ v := by
    constructor <;> rintro rfl
    · exact low (white_high_black_high P r adj black hu bq aq)
    · exact low (white_high_black_high P r adj black hv bq aq)
  obtain ⟨xu,xv⟩ := exclude xq ax
  obtain ⟨yu,yv⟩ := exclude yq ay
  have nd : [x,y,u,v].Nodup := by simp [List.nodup_cons,xy,xu,xv,yu,yv,uv]
  have h := packing_length _ (q.val.filter P.part) nd (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp_all [List.mem_filter,P.cross _ _ ax,P.cross _ _ ay])
  have := face_whites P q
  have := (G.facial _ face).2
  simp only [List.length_cons,List.length_nil] at h
  omega

/-- The black triangle of an outgoing convex fold has a lower corner q.
Its other two corners are one lattice unit higher. -/
def Fan (q : Face G) (b : Fin n) : Prop := P.part b = false ∧ b ∈ q.val ∧
  ∀ g : Face G, b ∈ g.val → g ≠ q → height P r (corner g) = height P r (corner q)+6

theorem edge_faces {u v : Fin n} (adj : v ∈ G.neighbors u) :
    ∃ f g : Face G, f ≠ g ∧ u ∈ f.val ∧ v ∈ f.val ∧ u ∈ g.val ∧ v ∈ g.val := by
  obtain ⟨f,hf,g,hg,ne,uf,vf,ug,vg⟩ := distinct_sides_of_edge G adj
  exact ⟨⟨f,List.mem_toFinset.mpr hf⟩,⟨g,List.mem_toFinset.mpr hg⟩,
    fun e => ne (congrArg Subtype.val e),uf,vf,ug,vg⟩

theorem triangle_faces {b : Fin n} {a s t : Face G}
    (ba : b ∈ a.val) (bs : b ∈ s.val) (bt : b ∈ t.val)
    (hne₁ : a ≠ s) (hne₂ : a ≠ t) (hne₃ : s ≠ t) {g : Face G} (bg : b ∈ g.val) :
    g = a ∨ g = s ∨ g = t := by
  obtain ⟨c,proper⟩ := face_three_color G
  have inj {u v : Face G} (hu : b ∈ u.val) (hv : b ∈ v.val) :=
    around_distinct G c proper hu hv
  have ca : c a ≠ c s := fun e => hne₁ (inj ba bs e)
  have cb : c a ≠ c t := fun e => hne₂ (inj ba bt e)
  have cs : c s ≠ c t := fun e => hne₃ (inj bs bt e)
  have finite : ∀ a s t g : ZMod 3, a ≠ s → a ≠ t → s ≠ t → g = a ∨ g = s ∨ g = t := by decide
  exact (finite _ _ _ (c g) ca cb cs).imp (inj bg ba) (Or.imp (inj bg bs) (inj bg bt))

theorem fan_neighbor_high {q : Face G} {b w} (fan : Fan P r q b)
    (wq : w ∈ q.val) (adj : w ∈ G.neighbors b) : height P r (corner q) < height P r (center w) := by
  obtain ⟨f,g,fg,bf,wf,bg,wg⟩ := edge_faces adj
  have other : ∃ t : Face G, b ∈ t.val ∧ w ∈ t.val ∧ t ≠ q := by
    by_cases e : f = q
    · exact ⟨g,bg,wg,fun h => fg (e.trans h.symm)⟩
    · exact ⟨f,bf,wf,e⟩
  obtain ⟨t,bt,wt,tq⟩ := other
  have high := fan.2.2 t bt tq
  have a := height_of_radius P r wq
  have c := height_of_radius P r wt
  have white : P.part w = true := by simp [P.cross _ _ adj,fan.1]
  simp [phase,white] at a c
  omega

theorem fan_black_high {q : Face G} {b} (fan : Fan P r q b) :
    ∀ v ∈ q.val, P.part v = false → height P r (corner q) < height P r (center v) := by
  have hq := List.mem_toFinset.mp q.property
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors hq fan.2.1
  have au := touch_adj hq tu
  have av := touch_adj hq tv
  have uq := (touch_ends tu).2
  have vq := (touch_ends tv).2
  exact fun _ h hb => all_black_high P r uq vq uv (by simp [P.cross _ _ au,fan.1])
    (by simp [P.cross _ _ av,fan.1]) (fan_neighbor_high P r fan uq au)
    (fan_neighbor_high P r fan vq av) h hb

/-- The black center u of a preceding fan reaches the unique low white center
z of q across the edge opposite its old corner p. The new black center b
faces away from z. -/
structure Follows (p : Face G) (u : Fin n) (q : Face G) (b : Fin n) : Prop where
  witness : ∃ z ∈ q.val, z ∈ G.neighbors u ∧ z ∉ p.val ∧ u ∉ q.val ∧
    P.part z = true ∧ height P r (center z) < height P r (corner q) ∧
    ¬ Touch q.val z b
  unitRise : height P r (corner q) = height P r (corner p) + 6

/-- The terminal center arrived from p through u is determined even when
the ray dies at q. Its neighboring triangles on q are higher than q. -/
def LowWedge (q : Face G) (z : Fin n) : Prop :=
  z ∈ q.val ∧ P.part z = true ∧ height P r (center z) < height P r (corner q) ∧
  ∀ i, Touch q.val z i → height P r (corner q) < height P r (center i)

structure Arrival (p : Face G) (u : Fin n) (q : Face G) (z : Fin n) : Prop where
  wedge : LowWedge P r q z
  across : z ∈ G.neighbors u
  leftOld : z ∉ p.val
  leftNew : u ∉ q.val
  unitRise : height P r (corner q) = height P r (corner p) + 6

private theorem edge_sides {u v : Fin n} (a : v ∈ G.neighbors u) :
    ∃ s t : Face G, s ≠ t ∧ Touch s.val v u ∧ Touch t.val v u := by
  let d := dartOf G a
  obtain ⟨c,proper⟩ := face_three_color G
  have dif (d : Dart G) : faceOf G d ≠ faceOf G (reverseDart G d) := by
    obtain ⟨e,rfl⟩ := (orientations G).surjective d
    cases e with
    | inl e => exact fun h => proper e (congrArg c h)
    | inr e => exact fun h => proper e (congrArg c h.symm)
  refine ⟨_,_,dif d,Or.inr ?_,Or.inl ?_⟩
  · exact (faceOf_eq G).mp (rfl : faceOf G d = _)
  · exact (faceOf_eq G).mp (rfl : faceOf G (reverseDart G d) = _)

theorem low_wedge_predecessor {q : Face G} {z : Fin n} (wedge : LowWedge P r q z) :
    ∃ p u, Fan P r p u ∧ Arrival P r p u q z := by
  obtain ⟨zq,white,low,hi⟩ := wedge
  have hz := height_of_radius P r zq
  simp [phase,white] at hz
  have zHeight : height P r (center z)+2 = height P r (corner q) := by omega
  have allAt (g : Face G) (zg : z ∈ g.val) : height P r (corner g) = height P r (corner q) := by
    have qm := List.mem_toFinset.mp q.property
    obtain ⟨i,ti,tg⟩ := common_edge_at_vertex qm (List.mem_toFinset.mp g.property) zq zg
    have iq := (touch_ends ti).2
    have ig := (touch_ends tg).2
    have iz := touch_adj qm ti
    have bi : P.part i = false := by simp [P.cross _ _ iz,white]
    have a := height_of_radius P r iq
    have c := height_of_radius P r ig
    have d := height_of_radius P r zg
    have := hi i ti
    simp [phase,bi,white] at a c d
    omega
  have pred : ∃ u, z ∈ G.neighbors u ∧ height P r (center u)+2 = height P r (center z) := by
    obtain ⟨_,_,a,e⟩ := tight_last P r (t := center z) (by simp)
    cases a with
    | @radius g _ zg =>
      have := allAt g zg
      simp [phase,white] at e
      omega
    | @across u _ zu =>
      have bu : P.part u = false := by have := P.cross _ _ zu; cases h : P.part u <;> simp_all
      exact ⟨u,zu,by simpa [bu] using e⟩
  obtain ⟨u,zu,uzHeight⟩ := pred
  have bu : P.part u = false := by have := P.cross _ _ zu; cases h : P.part u <;> simp_all
  obtain ⟨p,up,pHeight⟩ := black_has_low_corner P r bu
  have rise : height P r (corner q) = height P r (corner p)+6 := by omega
  obtain ⟨s,t,st,ts,tt⟩ := edge_sides zu
  obtain ⟨zs,us⟩ := touch_ends ts
  obtain ⟨zt,ut⟩ := touch_ends tt
  have sh := allAt s zs
  have th := allAt t zt
  have ps : p ≠ s := by intro e; subst s; omega
  have pt : p ≠ t := by intro e; subst t; omega
  refine ⟨p,u,⟨bu,up,?_⟩,⟨⟨zq,white,low,hi⟩,zu,?_,?_,rise⟩⟩
  · intro g ug gp
    rcases triangle_faces up us ut ps pt st ug with h|h|h
    · exact False.elim (gp h)
    · simpa [h,rise] using sh
    · simpa [h,rise] using th
  · intro zp
    have := allAt p zp
    omega
  · intro uq
    rcases triangle_faces up us ut ps pt st uq with h|h|h
    · rw [h] at rise; omega
    · have := hi u (h ▸ ts); omega
    · have := hi u (h ▸ tt); omega

theorem fan_predecessor {q : Face G} {b} (fan : Fan P r q b) (ne : q ≠ r) :
    ∃ p u, Fan P r p u ∧ Follows P r p u q b := by
  obtain ⟨z,zq,low⟩ := lower_incident_center P r ne
  have blackHi := fan_black_high P r fan
  have white : P.part z = true := by
    cases e : P.part z
    · have := blackHi z zq e; omega
    · rfl
  have wedge : LowWedge P r q z := ⟨zq,white,low,fun i t => blackHi i (touch_ends t).2
    (by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),white])⟩
  obtain ⟨p,u,old,arr⟩ := low_wedge_predecessor P r wedge
  refine ⟨p,u,old,⟨⟨z,zq,arr.across,arr.leftOld,arr.leftNew,white,low,?_⟩,arr.unitRise⟩⟩
  intro t
  have a := G.symmetric _ _ (touch_adj (List.mem_toFinset.mp q.property) t)
  have := fan_neighbor_high P r fan zq a
  omega

private theorem fourth_impossible {α : Type} [DecidableEq α] {xs : List α} (small : xs.length ≤ 3)
    {i j a b : α} (hi : i ∈ xs) (hj : j ∈ xs) (ha : a ∈ xs) (hb : b ∈ xs)
    (ij : i ≠ j) (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) : a = b := by
  by_contra ne
  have nd : [i,j,a,b].Nodup := by simp [List.nodup_cons,ij,ia,ib,ja,jb,ne]
  have h := packing_length _ xs nd (by simpa only [List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] using And.intro hi (And.intro hj (And.intro ha hb)))
  simp at h
  omega

theorem next_white_unique {p : Face G} {u z z' : Fin n} (up : u ∈ p.val)
    (a : z ∈ G.neighbors u) (b : z' ∈ G.neighbors u) (outside : z ∉ p.val) (outside' : z' ∉ p.val) :
    z = z' := by
  have pm := List.mem_toFinset.mp p.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors pm up
  have ip := (touch_ends ti).2
  have jp := (touch_ends tj).2
  exact fourth_impossible (Nat.le_of_eq (G.cubic u)) (touch_adj pm ti) (touch_adj pm tj) a b ij
    (fun h => outside (h ▸ ip)) (fun h => outside' (h ▸ ip))
    (fun h => outside (h ▸ jp)) (fun h => outside' (h ▸ jp))

theorem successor_unique {p q q' : Face G} {u b b' : Fin n}
    (start : Fan P r p u) (end₁ : Fan P r q b) (end₂ : Fan P r q' b')
    (first : Follows P r p u q b) (second : Follows P r p u q' b') : q = q' ∧ b = b' := by
  obtain ⟨z,zq,uz,zout,uout,wz,_,far⟩ := first.witness
  obtain ⟨w,wq,uw,wout,uout',_,_,far'⟩ := second.witness
  have zw := next_white_unique start.2.1 uz uw zout wout
  subst w
  obtain ⟨s,t,st,us,zs,ut,zt⟩ := edge_faces uz
  have qs : q ≠ s := fun e => uout (e ▸ us)
  have qt : q ≠ t := fun e => uout (e ▸ ut)
  have qq : q' = q := by
    rcases triangle_faces zq zs zt qs qt st wq with h|h|h
    · exact h
    · exact False.elim (uout' (h ▸ us))
    · exact False.elim (uout' (h ▸ ut))
  subst q'
  refine ⟨rfl,?_⟩
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors qm zq
  have ip := (touch_ends ti).2
  have jp := (touch_ends tj).2
  let black := q.val.filter (fun x => !P.part x)
  have small : black.length ≤ 3 := by
    have := face_whites P q
    have len := (List.filter_append_perm P.part q.val).length_eq
    simp only [List.length_append] at len
    have face := (G.facial _ qm).2
    unfold black
    omega
  apply fourth_impossible (xs := black) (i := i) (j := j) small _ _ _ _ ij
  · exact fun e => far (e ▸ ti)
  · exact fun e => far' (e ▸ ti)
  · exact fun e => far (e ▸ tj)
  · exact fun e => far' (e ▸ tj)
  · simp [black,ip,P.cross _ _ (touch_adj qm ti),wz]
  · simp [black,jp,P.cross _ _ (touch_adj qm tj),wz]
  · simp [black,end₁.2.1,end₁.1]
  · simp [black,end₂.2.1,end₂.1]

#print axioms successor_unique

theorem step_preserves_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {p q : Face G} {u b : Fin n}
    (start : Fan P r p u) (step : Follows P r p u q b) : c p = c q := by
  obtain ⟨z,zq,zu,zp,uq,_,_,_⟩ := step.witness
  obtain ⟨s,t,st,us,zs,ut,zt⟩ := edge_faces zu
  have ps : c p ≠ c s := fun eq => zp ((around_distinct G c proper start.2.1 us eq) ▸ zs)
  have pt : c p ≠ c t := fun eq => zp ((around_distinct G c proper start.2.1 ut eq) ▸ zt)
  have qs : c q ≠ c s := fun eq => uq ((around_distinct G c proper zq zs eq) ▸ us)
  have qt : c q ≠ c t := fun eq => uq ((around_distinct G c proper zq zt eq) ▸ ut)
  have cs : c s ≠ c t := fun eq => st (around_distinct G c proper us ut eq)
  have finite : ∀ a b s t : ZMod 3,
      a ≠ s → a ≠ t → b ≠ s → b ≠ t → s ≠ t → a = b := by decide
  exact finite _ _ _ _ ps pt qs qt cs

/-- Discrete arms start in black triangles at the root. Each extension
advances one full lattice unit. No continuation past a terminal fan is assumed. -/
inductive Arm (base : Fin n) : Nat → Face G → Fin n → Prop where
  | start : Fan P r r base → Arm base 0 r base
  | step {k p u q b} : Arm base k p u → Follows P r p u q b →
      Fan P r q b → Arm base (k+1) q b

theorem Arm.fan {base k q b} (a : Arm P r base k q b) : Fan P r q b := by
  cases a <;> assumption

theorem Arm.deterministic {base k q b} (a : Arm P r base k q b) :
    ∀ {q' b'}, Arm P r base k q' b' → q = q' ∧ b = b' := by
  induction a with
  | start f => intro _ _ a; cases a; exact ⟨rfl,rfl⟩
  | step prior step fan ih =>
    intro q' b' other
    cases other with
    | step prior' step' fan' =>
      obtain ⟨rfl,rfl⟩ := ih prior'
      exact successor_unique P r (Arm.fan P r prior) fan fan' step step'

theorem every_fan_on_arm {q b} (fan : Fan P r q b) :
    ∃ base k, Arm P r base k q b ∧ height P r (corner q) = 6*k := by
  generalize e : height P r (corner q) = h
  induction h using Nat.strong_induction_on generalizing q b with
  | h h ih =>
    by_cases eq : q = r
    · subst q
      have zero : height P r (corner r) = 0 := Nat.eq_zero_of_le_zero
        (@Nat.find_min' _ (Classical.decPred _) (mesh_reaches P r (corner r)) 0 MeshPath.nil)
      exact ⟨b,0,Arm.start fan,by omega⟩
    · obtain ⟨p,u,old,step⟩ := fan_predecessor P r fan eq
      have rise := step.unitRise
      obtain ⟨base,k,a,hp⟩ := ih (height P r (corner p)) (by omega) old rfl
      exact ⟨base,k+1,a.step step fan,by omega⟩

theorem fan_root_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {q b}
    (fan : Fan P r q b) : c q = c r := by
  obtain ⟨base,k,a,h⟩ := every_fan_on_arm P r fan
  clear fan h
  induction a with
  | start => rfl
  | step prior step new ih => exact (step_preserves_color P r c proper (Arm.fan P r prior) step).symm.trans ih

theorem Arm.base_fan {base k q b} (a : Arm P r base k q b) : Fan P r r base := by
  induction a with
  | start f => exact f
  | step _ _ _ ih => exact ih

/-- At any given height at most two black outgoing fans occur for a square
point source, and every such fan has the source face color. -/
theorem square_root_two_fans (square : r.val.length = 4) (H : Nat) :
    ∃ u v : Fin n, ∀ q b, Fan P r q b → height P r (corner q) = 6*H →
      Arm P r u H q b ∨ Arm P r v H q b := by
  let blacks := r.val.filter (fun x => !P.part x)
  have length : blacks.length = 2 := by
    have := face_whites P r
    have total := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at total
    unfold blacks
    omega
  obtain ⟨u,v,uv⟩ := List.length_eq_two.mp length
  refine ⟨u,v,?_⟩
  intro q b f hq
  obtain ⟨base,k,a,eq⟩ := every_fan_on_arm P r f
  have kH : k = H := by omega
  subst k
  have st := Arm.base_fan P r a
  have mem : base ∈ blacks := by simp [blacks,st.2.1,st.1]
  rw [uv] at mem
  simp at mem
  rcases mem with rfl|rfl
  · exact Or.inl a
  · exact Or.inr a

#print axioms every_fan_on_arm
#print axioms fan_root_color
#print axioms square_root_two_fans

end HeZhang.FacialMap.Sphere.Fold
