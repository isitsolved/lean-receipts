import HeZhangSphere.Branch330FractionalJunction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ray_low_from_strict {k t f} (rep : Branch411.Repaired P r k t f) (j : Nat) (s : Face G → Bool)
    (off : ∀ {v}, f v < (j : ℚ)+1 → ∀ {g : Face G}, v ∈ g.val → Strict s (s g) v) :
    ∀ x, f x < (j : ℚ)+1 → Strict s (s r) x := by
  classical
  have tiny {x} (h : level P r x < j) : f x < (j : ℚ)+1 := by
    have le : (level P r x : ℚ)+1 ≤ j := by exact_mod_cast h
    rcases rep.range P r x with a|a <;> unfold Branch411.initial at a <;> linarith
  have near {x} (h : level P r x < j) : Strict s (s r) x := by
    exact short_path_root_side_of_low P r (k := j)
      (fun _ l _ xf => off (tiny l) xf) (height_path P r (center x)) (by unfold level at h; omega)
  have lowCorner {g : Face G} (gh : height P r (corner g) ≤ 6*j) : s g = s r := by
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨x,xg,h⟩ := lower_incident_center P r gr
    exact near (x := x) (by unfold level; omega) g xg
  have blackRoot {b} (bb : P.part b = false) (lb : level P r b ≤ j) (fb : f b < (j : ℚ)+1) :
      Strict s (s r) b := by
    obtain ⟨g,bg,gh⟩ := black_has_low_corner P r bb
    have modB := height_mod P r (center b)
    simp [phase,bb] at modB
    have sg := lowCorner (g := g) (by unfold level at lb; omega)
    exact sg ▸ off fb bg
  intro w fw
  have oldLe : level P r w ≤ j := by
    have le : (level P r w : ℚ) < (j : ℚ)+1 := by
      rcases rep.range P r w with a|a <;> unfold Branch411.initial at a <;> linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast le)
  cases cw : P.part w with
  | false => exact blackRoot cw oldLe fw
  | true =>
    by_cases lt : level P r w < j
    · exact near lt
    have wh : height P r (center w) = 6*j+4 := by
      have hm := height_mod P r (center w)
      simp [phase,cw] at hm
      unfold level at oldLe lt; omega
    obtain ⟨a,step,eq⟩ : ∃ a, ∃ weight, MeshStep P a (center w) weight ∧
        height P r a + weight = height P r (center w) := by
      have last {v m} (path : MeshPath P (corner r) v m) (same : v = center w) :
          ∃ a d l, MeshPath P (corner r) a l ∧ MeshStep P a (center w) d ∧ l+d=m := by
        cases path with
        | nil => cases same
        | step prev st => cases same; exact ⟨_,_,_,prev,st,rfl⟩
      obtain ⟨a,d,l,path,st,eq⟩ := last (height_path P r _) rfl
      have le : height P r a ≤ l := Nat.find_min' (mesh_reaches P r _) path
      have ub := height_le_step r st
      exact ⟨a,d,st,by omega⟩
    obtain ⟨st,eq⟩ := eq
    cases st with
    | @radius g _ wg =>
      simp [phase,cw] at eq
      have sg := lowCorner (g := g) (by omega)
      exact sg ▸ off fw wg
    | @across b _ bw =>
      have bb : P.part b = false := by
        have opp := P.cross _ _ bw
        cases c : P.part b <;> simp_all
      simp [bb] at eq
      have bh : level P r b = j := by unfold level; omega
      by_cases fb : f b < (j : ℚ)+1
      · obtain ⟨g,gm,d⟩ := dart_iff.mp bw
        let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
        obtain ⟨bg,wg⟩ := dart_ends d
        have sg := blackRoot bb bh.le fb g' bg
        exact sg ▸ off fw (g := g') wg
      have changed : f b ≠ initial P r b := by
        intro fixed
        rw [fixed,initial,bh] at fb
        linarith
      rcases rep.band P r j with flat|⟨p,q,u,z,fan,hit,hu,hz,touches⟩
      · exact False.elim (changed (flat b bh))
      have bz : b ≠ z := by intro e; simp [e,hit.wedge.2.1] at bb
      have bu : b = u := by
        by_cases h : b = u
        · exact h
        · exact False.elim (changed (by simpa [h,bz] using touches b bh))
      subst u
      have wz : w ≠ z := by
        rintro rfl
        have fz := touches w hz
        simp [Branch411.initial,hz] at fz
        linarith
      have tw := Branch411.external_touch fan.2.1 hit.across hit.leftOld bw wz
      have modP := height_mod P r (corner p)
      simp only [phase] at modP
      have h := (Branch411.arrival_levels P r fan hit).1
      have sg := lowCorner (g := p) (by omega)
      exact sg ▸ off fw (touch_ends tw).2

private theorem root_below_ray_tip {u : Face G} {m : ℕ} {f : Fin n → ℚ}
    (rep : Branch411.Repaired P r m u f) {s : Face G → Bool} {k : ℕ}
    (positive : 0 < k) (heightU : height P r (corner u) = 6*k)
    (low : ∀ v, f v < (k : ℚ) → Strict s (s r) v) :
    (∀ g : Face G, height P r (corner g) ≤ 6*k → g ≠ u → s g = s r) ∧
    ∃ z ∈ u.val, P.part z = true ∧ level P r z + 1 = k ∧
      (∀ g : Face G, z ∈ g.val → g ≠ u → s g = s r) ∧
      (∀ v, P.part v = true → level P r v + 1 = k → f v ≠ initial P r v → v = z) ∧
      ∀ v, P.part v = false → level P r v + 1 = k → f v ≠ initial P r v → Strict s (s r) v := by
  classical
  cases rep with
  | root => simp [root_height] at heightU; omega
  | @extend m p b u z old prev fan arr =>
    obtain ⟨lb,lz,_⟩ := Branch411.arrival_levels P r fan arr
    have band : height P r (corner p)/6 + 1 = k := by
      have rise := arr.unitRise
      omega
    let F := rhombusPotential old b z
    have fixed {v : Fin n} (vb : v ≠ b) (vz : v ≠ z) (lv : level P r v = k-1) :
        F v = initial P r v := by
      have eq : old v = initial P r v := (prev.invariants P r).2.1 v (by omega)
      simp [F,rhombusPotential,vb,vz,eq]
    have farLow {v : Fin n} (lv : level P r v +1 < k) : Strict s (s r) v := by
      apply low
      have lim : (level P r v : ℚ)+1 < k := by exact_mod_cast lv
      have rep : Branch411.Repaired P r (m+1) u F := prev.extend fan arr
      rcases rep.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
    have sameLow {v : Fin n} (lv : level P r v = k-1) (eq : F v = initial P r v) : Strict s (s r) v := by
      apply low
      have lt : (level P r v : ℚ) < k := by exact_mod_cast (show level P r v < k by omega)
      change F v < (k : ℚ)
      rw [eq]
      exact lt
    have onB (g : Face G) (bg : b ∈ g.val) : s g = s r := by
      obtain ⟨v,tp,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
        (List.mem_toFinset.mp g.property) fan.2.1 bg
      have vp := (touch_ends tp).2
      have vz : v ≠ z := fun e => arr.leftOld (e ▸ vp)
      have adj := touch_adj (List.mem_toFinset.mp p.property) tp
      have vb : v ≠ b := fun e => (G.simple b).2 (e ▸ adj)
      have lv := (Branch411.arrival_levels P r fan arr).2.2.1 v adj vz
      have loc : level P r v = k-1 := by omega
      exact sameLow loc (fixed vb vz loc) g (touch_ends tg).2
    have onZ (g : Face G) (zg : z ∈ g.val) (gu : g ≠ u) : s g = s r :=
      onB _ (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gu)
    refine ⟨?_,z,arr.wedge.1,arr.wedge.2.1,by omega,onZ,?_,?_⟩
    · intro g hg gu
      by_cases eq : g = r
      · rw [eq]
      obtain ⟨v,vg,lt⟩ := lower_incident_center P r eq
      have band : level P r v < k := by unfold level; omega
      by_cases much : level P r v + 1 < k
      · exact farLow much g vg
      by_cases vb : v = b
      · exact onB _ (vb ▸ vg)
      by_cases vz : v = z
      · exact onZ _ (vz ▸ vg) gu
      · have loc : level P r v = k-1 := by omega
        exact sameLow loc (fixed vb vz loc) g vg
    · intro v vw lv df
      have vb : v ≠ b := fun e => by simp [e,fan.1] at vw
      apply Classical.byContradiction
      intro vz
      exact df (fixed vb vz (by omega))
    · intro v vb lv df
      have vz : v ≠ z := fun e => by simp [e,arr.wedge.2.1] at vb
      have eq : v = b := Classical.byContradiction fun ne => df (fixed ne vz (by omega))
      exact eq.symm ▸ onB


/-- The low base at a one-third splice places the whole three-centroid
modification on the root shore. The final outgoing rhombus is also on
that shore, so the exact junction cut transfers to the paired inward
potential. Flatness also transfers back at each nonroot face. -/
theorem third_junction_transfers {m : ℕ} {u : Face G} {F f H : Fin n → ℚ}
    (rep : Branch411.Repaired P r m u f)
    {b x y z : Fin n} (bu : b ∈ u.val)
    (bx : x ∈ G.neighbors b) (by' : y ∈ G.neighbors b) (bz : z ∈ G.neighbors b)
    (lb : level P r b = height P r (corner u)/6)
    (lx : level P r x = level P r b) (ly : level P r y = level P r b)
    (lz : level P r z < height P r (corner u)/6)
    (base : f z = ((height P r (corner u)/6 : ℕ) : ℚ)-1)
    (low : ∀ v, level P r v < height P r (corner u)/6 → F v = f v)
    (fixed : ∀ v, level P r v ≤ height P r (corner u)/6 → H v = initial P r v)
    (upper : ∀ v, height P r (corner u)/6 < level P r v → F v = H v)
    (junction : ∀ v, level P r v = height P r (corner u)/6 →
      F v = initial P r v - if v = b ∨ v = x ∨ v = y then 1 else 0)
    {s : Face G → Bool}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (height P r (corner u)/6 : ℕ) ∧ F (dst G e) = (height P r (corner u)/6 : ℕ)) :
    let d := height P r (corner u)/6
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      H (src G e) = (d : ℚ) ∧ H (dst G e) = (d : ℚ)) ∧
    (∀ (q : Face G), s q = !s r → ∀ v ∈ q.val, H v = (d : ℚ) → F v = (d : ℚ)) := by
  classical
  let d := height P r (corner u)/6
  change level P r z < d at lz
  have positive : 0 < d := by omega
  have uheight : height P r (corner u) = 6*d := by
    have mod := height_mod P r (corner u)
    simp only [phase] at mod
    unfold d
    omega
  let mask (v : Fin n) : ℕ := if F v = (d : ℚ) then 0 else 1
  have boundary : BoundaryAt s mask 0 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2,d]
  have strict {v : Fin n} {g : Face G} (vg : v ∈ g.val) (nv : F v ≠ (d : ℚ)) : Strict s (s g) v :=
    strict_off_level boundary (by simp [mask,nv]) vg
  obtain ⟨j,jd⟩ : ∃ j : ℕ, d = j+1 := ⟨d-1,by omega⟩
  have cast : ((j : ℕ) : ℚ)+1 = d := by exact_mod_cast jd.symm
  have lows : ∀ v, f v < (d : ℚ) → Strict s (s r) v := by
    rw [←cast]
    apply ray_low_from_strict P r rep j s
    intro v hv g vg
    have lv : level P r v < d := by
      rw [cast] at hv
      exact_mod_cast (show (level P r v : ℚ) < d by
        rcases rep.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith)
    exact strict vg (by rw [low v lv]; linarith)
  have zr : Strict s (s r) z := lows z (by change f z = (d : ℚ)-1 at base; linarith)
  have off {v : Fin n} (hit : v = b ∨ v = x ∨ v = y) : F v ≠ (d : ℚ) := by
    have lev : level P r v = d := by rcases hit with rfl|rfl|rfl <;> omega
    rw [junction v lev,if_pos hit,initial,lev]
    linarith
  have moveRoot {v w : Fin n} (adj : w ∈ G.neighbors v) (wRoot : Strict s (s r) w)
      (vNe : F v ≠ (d : ℚ)) : Strict s (s r) v := by
    obtain ⟨g,_,_,vg,wg,_,_⟩ := edge_faces adj
    exact wRoot g wg ▸ strict vg vNe
  have br := moveRoot bz zr (off (.inl rfl))
  have xr := moveRoot (G.symmetric _ _ bx) br (off (.inr (.inl rfl)))
  have yr := moveRoot (G.symmetric _ _ by') br (off (.inr (.inr rfl)))
  have ur := br u bu
  have movedRoot {v : Fin n} (hit : v = b ∨ v = x ∨ v = y) : Strict s (s r) v := by
    rcases hit with rfl|rfl|rfl <;> assumption
  obtain ⟨_,w,_,_,_,whiteRoot,onlyWhite,blackRoot⟩ := root_below_ray_tip P r rep positive uheight lows
  have raisedRoot {v : Fin n} (lv : level P r v+1 = d) (diff : f v ≠ initial P r v) : Strict s (s r) v := by
    cases col : P.part v
    · exact blackRoot v col lv diff
    · have eq := onlyWhite v col lv diff
      subst v
      intro g wg
      by_cases gu : g = u
      · exact gu.symm ▸ ur
      · exact whiteRoot g wg gu
  have notPureAt {e : Edge G} (diff : s (left G e) ≠ s (right G e)) {v : Fin n} (on : atVertex v e) :
      ¬Strict s (s r) v := by
    intro pure
    obtain ⟨a,b'⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨c,d'⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    exact diff ((pure _ (on.elim (· ▸ a) (· ▸ b'))).trans (pure _ (on.elim (· ▸ c) (· ▸ d'))).symm)
  refine ⟨fun e diff => ?_,?_⟩
  · have visit {v} (on : atVertex v e) (fv : F v = (d : ℚ)) : H v = (d : ℚ) := by
      rcases lt_trichotomy (level P r v) d with lt|same|gt
      · have eq := (low v lt).symm.trans fv
        have lv : (level P r v : ℚ) < d := by exact_mod_cast lt
        have move : f v ≠ initial P r v := by unfold initial; linarith
        have raised := (rep.range P r v).resolve_left move
        have atD : level P r v+1 = d := by
          have arith : (level P r v : ℚ)+1 = d := by
            unfold Branch411.initial at raised
            linarith
          exact_mod_cast arith
        exact False.elim (notPureAt diff on (raisedRoot atD move))
      · simp [fixed v same.le,initial,same]
      · exact (upper v gt).symm.trans fv
    exact ⟨visit (.inl rfl) (cut e diff).1,visit (.inr rfl) (cut e diff).2⟩
  · intro q opp v vq hv
    by_cases gt : d < level P r v
    · exact (upper v gt).trans hv
    have same : level P r v = d := by
      have cast := (fixed v (by omega)).symm.trans hv
      exact_mod_cast (show (level P r v : ℚ) = d from cast)
    have no : ¬(v = b ∨ v = x ∨ v = y) := by
      intro hit
      have bad := (movedRoot hit q vq).symm.trans opp
      cases hs : s r <;> simp [hs] at bad
    simp [junction v same,initial,same,no,d]

#print axioms third_junction_transfers
end HeZhang.FacialMap.Sphere.Branch222
