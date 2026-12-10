import HeZhangSphere.Branch330FractionalCut
import HeZhangSphere.Branch330SmallShore
import HeZhangSphere.Branch330FractionalBondsShrink

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the fractional junction, the two repairs can remove original
boundary barriers only through one white vertex from the band below
and one black vertex from the band above. All other originally selected
edges still have both dual endpoints on the same side of a missed cut. -/
theorem fractional_junction_crossings {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    ∃ (W B : Finset (Fin n)), W.card ≤ 1 ∧ B.card ≤ 1 ∧
      (∀ w ∈ W, P.part w = true ∧ level P r w + 1 = k) ∧
      (∀ b ∈ B, P.part b = false ∧ level P r b = k+1) ∧
      ∀ e : Edge G, selected P r e → s (left G e) ≠ s (right G e) →
        (∃ w ∈ W, atVertex w e) ∨ ∃ b ∈ B, atVertex b e := by
  classical
  have kp : 0 < k := junction ▸ data.positive_height P r
  obtain ⟨u,g,m,f,h,rep,_,_,rise,xu,xg,_,bands,_,_,below,endDef⟩ := data
  have uBand : height P r (corner u)/6 = k := by
    have d := height_mod P r (corner u)
    have a := height_of_radius P r xu
    have b := height_of_radius P r xg
    cases c : P.part x <;> simp [phase,c] at d a b <;> unfold level at junction <;> omega
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := below v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  let W := Finset.univ.filter (fun v => P.part v = true ∧ level P r v + 1 = k ∧ f v ≠ initial P r v)
  let B := Finset.univ.filter (fun v => P.part v = false ∧ level P r v = k+1 ∧ h v ≠ initial P r v)
  have wc : W.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a am d dm
    obtain ⟨aw,al,am⟩ := (Finset.mem_filter.mp am).2
    obtain ⟨dw,dl,dm⟩ := (Finset.mem_filter.mp dm).2
    rcases rep.band P r (k-1) with fixed|⟨p,q,b,w,fan,hit,_,_,values⟩
    · exact False.elim (am (fixed a (by omega)))
    have vb {v} (c : P.part v = true) (j : level P r v = k-1)
        (change : f v ≠ initial P r v) : v = w := by
      have vb : v ≠ b := fun e => by simp [e,fan.1] at c
      by_contra vw
      exact change (by simpa [vb,vw] using values v j)
    exact (vb aw (by omega) am).trans (vb dw (by omega) dm).symm
  have bc : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a am d dm
    obtain ⟨ab,al,am⟩ := (Finset.mem_filter.mp am).2
    obtain ⟨db,dl,dm⟩ := (Finset.mem_filter.mp dm).2
    rcases bands (k+1) with fixed|⟨p,q,b,w,mv,_,_,values⟩
    · exact False.elim (am (fixed a al))
    have vb {v} (c : P.part v = false) (j : level P r v = k+1)
        (change : h v ≠ initial P r v) : v = b := by
      have vw : v ≠ w := fun e => by simp [e,mv.white] at c
      by_contra vb
      exact change (by simpa [vb,vw] using values v j)
    exact (vb ab al am).trans (vb db dl dm).symm
  have vals {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v + h v - initial P r v := by simp [endDef,anchorPotential,vx]
    constructor
    · intro hv
      rw [eq,hLow hv,add_sub_cancel_right]
    · intro hv
      rw [eq,fHigh hv,add_comm,add_sub_cancel_right]
  have near {v : Fin n} (vx : v ≠ x) (atK : F v = (k : ℚ)) :
      k ≤ level P r v + 1 ∧ level P r v ≤ k+1 := by
    by_cases hv : level P r v ≤ k
    · have eqF := (vals vx).1 hv
      have bound : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
        rcases rep.range P r v with eq|eq <;> unfold Branch411.initial at eq <;> linarith
      exact ⟨by exact_mod_cast bound,by omega⟩
    have eqH := (vals vx).2 (by omega)
    have bound : (level P r v : ℚ) ≤ (k : ℚ)+1 := by
      rcases bands.range P r v with eq|eq <;> unfold initial at eq <;> linarith
    exact ⟨by omega,by exact_mod_cast bound⟩
  have classify {b w : Fin n} (bx : b ≠ x) (wx : w ≠ x)
      (bb : P.part b = false) (ww : P.part w = true)
      (step : level P r b = level P r w+1) (bk : F b = (k : ℚ)) (wk : F w = (k : ℚ)) :
      w ∈ W ∨ b ∈ B := by
    have nb := near bx bk
    have nw := near wx wk
    by_cases wh : level P r w = k
    · have bh : level P r b = k+1 := by omega
      have hb := (vals bx).2 (by omega)
      have move : h b ≠ initial P r b := by
        intro eq
        rw [eq,initial,bh,Nat.cast_add,Nat.cast_one] at hb
        linarith
      exact .inr (Finset.mem_filter.mpr ⟨by simp,bb,bh,move⟩)
    · have wlo : level P r w+1 = k := by omega
      have fw := (vals wx).1 (by omega)
      have move : f w ≠ initial P r w := by
        intro eq
        rw [eq,initial] at fw
        have num : (level P r w : ℚ)+1 = k := by exact_mod_cast wlo
        linarith
      exact .inl (Finset.mem_filter.mpr ⟨by simp,ww,wlo,move⟩)
  refine ⟨W,B,wc,bc,fun v hv => ?_,fun v hv => ?_,?_⟩
  · exact ⟨(Finset.mem_filter.mp hv).2.1,(Finset.mem_filter.mp hv).2.2.1⟩
  · exact ⟨(Finset.mem_filter.mp hv).2.1,(Finset.mem_filter.mp hv).2.2.1⟩
  intro e selectedEdge diff
  have ex : ¬atVertex x e := by
    intro he
    have positive := full e he
    have eq := boundary e diff
    simp [load,eq.1,eq.2] at positive
  have sx : src G e ≠ x := fun eq => ex (.inl eq)
  have dx : dst G e ≠ x := fun eq => ex (.inr eq)
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have c := P.cross _ _ adj
  cases col : P.part (src G e)
  · have white : P.part (dst G e) = true := by simpa [col] using c
    rcases classify sx dx col white ((level_step r adj col).resolve_left selectedEdge)
      (boundary e diff).1 (boundary e diff).2 with w|b
    · exact .inl ⟨_,w,.inr rfl⟩
    · exact .inr ⟨_,b,.inl rfl⟩
  · have black : P.part (dst G e) = false := by simpa [col] using c
    rcases classify dx sx black col ((level_step r (G.symmetric _ _ adj) black).resolve_left selectedEdge.symm)
      (boundary e diff).2 (boundary e diff).1 with w|b
    · exact .inl ⟨_,w,.inl rfl⟩
    · exact .inr ⟨_,b,.inr rfl⟩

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

/-- At the junction the only possible strictly low centroid off the
root shore is the anchor. Every face on that shore therefore meets a
whole high component or is incident to the anchor. -/
theorem fractional_junction_shore {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = F v) ∧
      (∀ v, v ≠ x → p v < k → Strict s (s r) v) ∧
      ∃ u : Face G, x ∈ u.val ∧ Strict s (s u) x ∧
        (∀ g : Face G, height P r (corner g) ≤ 6*k → g ≠ u → s g = s r) ∧
        (∀ v, P.part v = true → level P r v + 1 = k → ¬Strict s (!s r) v) ∧
        (∃ z ∈ u.val, P.part z = true ∧ level P r z + 1 = k) ∧
        ∀ g : Face G, s g = !s r ↔
          (∃ v ∈ g.val, highPart p s (!s r) k v = true) ∨ (x ∈ g.val ∧ s u = !s r) := by
  classical
  have positive : 0 < k := junction ▸ data.positive_height P r
  have nat (v) : ∃ m : ℕ, (m : ℚ) = F v := by
    obtain ⟨m,h⟩ := data.natural_values P r v
    exact ⟨m,h.symm⟩
  choose p cast using nat
  have bd : BoundaryAt s p k := fun e diff =>
    ⟨by exact_mod_cast ((cast _).trans (boundary e diff).1),
     by exact_mod_cast ((cast _).trans (boundary e diff).2)⟩
  obtain ⟨u,g,m,f,h,rep,_,_,rise,xu,xg,_,bands,_,_,below,endDef⟩ := data
  have uBand : height P r (corner u)/6 = k := by
    have d := height_mod P r (corner u)
    have a := height_of_radius P r xu
    have b := height_of_radius P r xg
    cases c : P.part x <;> simp [phase,c] at d a b <;> unfold level at junction <;> omega
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := below v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  have noX {e : Edge G} (diff : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
    intro he
    have first := full e he
    have vals := boundary e diff
    simp [load,vals.1,vals.2] at first
  have pureX : Strict s (s u) x := by
    let mask (v : Fin n) : ℕ := if v = x then 1 else 0
    have cut : BoundaryAt s mask 0 := fun e diff => by
      have ns : src G e ≠ x := fun eq => noX diff (.inl eq)
      have nt : dst G e ≠ x := fun eq => noX diff (.inr eq)
      simp [mask,ns,nt]
    exact strict_off_level cut (by simp [mask] : mask x ≠ 0) xu
  have offX {v : Fin n} (hv : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [endDef,anchorPotential,hv]
    exact ⟨fun l => by rw [eq,hLow l,add_sub_cancel_right],
      fun l => by rw [eq,fHigh l,add_comm,add_sub_cancel_right]⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have off {v : Fin n} (fv : f v < (j : ℚ)+1) {g : Face G} (vg : v ∈ g.val) : Strict s (s g) v := by
    have low : level P r v < j+1 := by
      by_contra! hi
      rw [fHigh hi,initial] at fv
      exact (not_lt_of_ge (by exact_mod_cast hi : (j : ℚ)+1 ≤ level P r v)) fv
    have vx : v ≠ x := fun e => by rw [e,junction] at low; exact (lt_irrefl _ low)
    have eq := (offX vx).1 (by omega)
    have notOn : p v ≠ j+1 := by
      intro atK
      have num : f v = ((j+1 : ℕ) : ℚ) := eq.symm.trans ((cast v).symm.trans (congrArg Nat.cast atK))
      rw [Nat.cast_add,Nat.cast_one] at num
      exact fv.ne num
    exact strict_off_level bd notOn vg
  have low (v : Fin n) (vx : v ≠ x) (hv : p v < j+1) : Strict s (s r) v := by
    have low : F v < (j : ℚ)+1 := by rw [←cast]; exact_mod_cast hv
    have copy : level P r v ≤ j+1 := by
      by_contra! high
      rw [(offX vx).2 (by omega)] at low
      have lower : (j : ℚ)+2 ≤ (level P r v : ℚ) := by
        exact_mod_cast (show j+2 ≤ level P r v by omega)
      rcases bands.range P r v with e|e <;> unfold initial at e <;> linarith
    exact ray_low_from_strict P r rep j s off v (by simpa [(offX vx).1 copy] using low)
  have uHeight : height P r (corner u) = 6*(j+1) := by
    have d := height_mod P r (corner u)
    simp [phase] at d
    omega
  have lowF (v) (hv : f v < (j : ℚ)+1) : Strict s (s r) v := ray_low_from_strict P r rep j s off v hv
  have tip := root_below_ray_tip P r rep (by omega) uHeight (by simpa only [Nat.cast_add,Nat.cast_one] using lowF)
  obtain ⟨z,zu,zw,zl,zRoot,altered,_⟩ := tip.2
  refine ⟨p,cast,low,u,xu,pureX,tip.1,?_,⟨z,zu,zw,zl⟩,fun g => ⟨?_,?_⟩⟩
  · intro v vw lv strict
    by_cases fixed : f v = initial P r v
    · have small : f v < (j : ℚ)+1 := by rw [fixed,initial]; exact_mod_cast (show level P r v < j+1 by omega)
      obtain ⟨link⟩ := link_exists (G := G) v
      have bad := (lowF v small (link.face 0) (link.incident 0)).symm.trans (strict _ (link.incident 0))
      cases w : s r <;> simp [w] at bad
    · have eq := altered v vw lv fixed
      subst v
      obtain ⟨L⟩ := link_exists (G := G) z
      obtain ⟨i,ei⟩ := L.corners u zu
      let j' : Fin 3 := i+1
      have ne : L.face j' ≠ u := fun e => by
        have ji := L.faces (e.trans ei.symm)
        omega
      have bad := (zRoot _ (L.incident j') ne).symm.trans (strict _ (L.incident j'))
      cases w : s r <;> simp [w] at bad
  · intro sg
    obtain ⟨v,vg,pure,ne⟩ := occupied_strict P boundary g (occ g)
    by_cases high : j+1 < p v
    · exact .inl ⟨v,vg,decide_eq_true ⟨high,sg ▸ pure⟩⟩
    · by_cases eq : v = x
      · subst v
        exact .inr ⟨vg,(pureX g vg).symm.trans sg⟩
      have notAt : p v ≠ j+1 := by
        intro hk
        apply ne
        rw [←cast,hk,Nat.cast_add,Nat.cast_one]
      have below : p v < j+1 := by omega
      have same := (low v eq below g vg).symm.trans sg
      cases w : s r <;> simp [w] at same
  · rintro (⟨v,vg,hv⟩|⟨xg,sg⟩)
    · exact (of_decide_eq_true hv).2 g vg
    · exact (pureX g xg).trans sg

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_crossings

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_shore

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem potential_order {F : Fin n → ℚ} {p : Fin n → ℕ}
    (cast : ∀ v, (p v : ℚ) = F v) (bin : Binary P F)
    (x y : Fin n) (xy : y ∈ G.neighbors x) (black : P.part x = false) : p y ≤ p x := by
  let e := undirected (dartOf G xy)
  have l : load P F e = F x - F y := by
    have wb := P.cross _ _ xy
    unfold load src dst
    rw [show e.val.val = edge x y from edge_pair _]
    unfold edge
    split <;> simp [black,wb]
  have le : F y ≤ F x := by rcases bin e with z|z <;> linarith
  rw [←cast,←cast] at le
  exact_mod_cast le

set_option maxHeartbeats 800000 in
/-- The strict high region at the fractional interface has boundary at
most twelve. This counts the remaining ordinary ear, the exceptional
terminal face and the first inward rhombus on the actual map. -/
theorem fractional_junction_width {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (bin : Binary P F)
    (full : ∀ e, atVertex x e → load P F e = 1) (sq : r.val.length = 4)
    (occ : ∀ g, 0 < occupancyQ P F g) {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = F v) ∧
      boundaryLength (G := G) (highPart p s (!s r) k) ≤ 12 := by
  classical
  obtain ⟨p,cast,low,u,xu,pureX,small,raised,terminalWhite,faces⟩ :=
    fractional_junction_shore P r data full occ junction boundary
  obtain ⟨t,g,m,f,h,rep,_,ended,rise,xt,xg,_,bands,_,_,below,endDef⟩ := data
  have tBand : height P r (corner t)/6 = k := by
    have d := height_mod P r (corner t)
    have a := height_of_radius P r xt
    have b := height_of_radius P r xg
    cases c : P.part x <;> simp [phase,c] at d a b <;> unfold level at junction <;> omega
  let b := !s r
  let R := highPart p s b k
  let W := Finset.univ.filter (fun v : Fin n => Strict s b v ∧ P.part v = true ∧ p v ≤ k)
  let E := Branch411.ordinaryEars P r s k
  let T := (u.val.filter P.part).toFinset.filter (fun v => Strict s b v)
  have bd : BoundaryAt s p k := fun e diff =>
    ⟨by exact_mod_cast ((cast _).trans (boundary e diff).1),by exact_mod_cast ((cast _).trans (boundary e diff).2)⟩
  have closed (a d) (ha : R a = true) (ad : d ∈ G.neighbors a) (hd : k+1 ≤ p d) : R d = true := by
    obtain ⟨g,_,_,ag,dg,_,_⟩ := edge_faces ad
    have sg := (of_decide_eq_true ha).2 g ag
    exact decide_eq_true ⟨hd,sg ▸ strict_off_level bd (show p d ≠ k by omega) dg⟩
  have mass := corrected_charge_of_order P p (potential_order P cast bin) (k+1) R s b
    (fun _ h => (of_decide_eq_true h).1) closed
  have tally : -(W.card : ℤ) ≤ correction P s b R := by
    have point (v : Fin n) : -(if v ∈ W then (1 : ℤ) else 0) ≤
        ((if Strict s b v ∧ !R v then spin P v else 0) -
          (if R v ∧ ¬Strict s b v then spin P v else 0)) := by
      by_cases pr : Strict s b v <;> by_cases hh : k < p v <;> cases c : P.part v <;>
        simp [W,R,highPart,spin,pr,hh,c,Nat.le_of_not_gt,not_le.mpr]
    have eq := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
    change _ ≤ correction P s b R at eq
    rw [Finset.sum_neg_distrib] at eq
    simpa [Finset.sum_boole] using eq
  rw [show charge P s b = 0 from zero] at mass
  have ear : E.card ≤ 1 := ended.ordinary_ear_count_at_or_above P r sq s (by omega)
  have offX {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [endDef,anchorPotential,vx]
    constructor
    · intro lv; rw [eq,below v (by omega),add_sub_cancel_right]
    · intro lv
      have z : f v = initial P r v := (rep.invariants P r).2.1 v (by omega)
      rw [eq,z,add_comm,add_sub_cancel_right]
  have key {v} (hv : v ∈ W) : v ∈ E ∪ T ∨ level P r v = k+1 ∧ h v ≠ initial P r v := by
    obtain ⟨pure,white,le⟩ := (Finset.mem_filter.mp hv).2
    by_cases vx : v = x
    · subst v
      exact .inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (by simp [xu,white]),pure⟩))
    have pv : p v = k := by
      refine le_antisymm le (le_of_not_gt (fun lt => ?_))
      let L : Link (G := G) v := Classical.choice (link_exists v)
      have c := (low v vx lt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
      cases a : s r <;> simp [b,a] at c
    have value : F v = (k : ℚ) := (cast v).symm.trans (by rw [pv])
    by_cases old : level P r v ≤ k
    · have fv := (offX vx).1 old
      have lowbound : k ≤ level P r v + 1 := by
        have h : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
          rcases rep.range P r v with eq|eq <;> unfold Branch411.initial at eq <;> linarith
        exact_mod_cast h
      have only : level P r v = k := by
        by_cases eq : level P r v = k
        · exact eq
        · exact False.elim (raised v white (by omega) pure)
      by_cases vt : v ∈ u.val
      · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp [vt,white]),pure⟩))
      left; apply Finset.mem_union_left
      unfold E Branch411.ordinaryEars
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,only.le,white⟩,?_⟩
      change ∀ g : Face G, v ∈ g.val → 6*k < height P r (corner g)
      intro g vg
      apply lt_of_not_ge
      intro bad
      have ng : g ≠ u := fun eq => vt (eq ▸ vg)
      have conflict := (small g bad ng).symm.trans (pure g vg)
      cases p : s r <;> simp [b,p] at conflict
    have eq := (offX vx).2 (by omega)
    have lim : level P r v ≤ k+1 := by
      have h : (level P r v : ℚ) ≤ (k : ℚ)+1 := by
        rcases bands.range P r v with h|h <;> unfold initial at h <;> linarith
      exact_mod_cast h
    refine .inr ⟨by omega,?_⟩
    intro fix
    rw [fix,initial] at eq
    have eqNat : level P r v = k := by exact_mod_cast (by linarith : (level P r v : ℚ) = k)
    omega
  have extraCount : W.card ≤ E.card + T.card + 1 := by
    rcases bands (k+1) with flat|⟨a,d,v,w,mv,lv,lw,changes⟩
    · have sub : W ⊆ E ∪ T := by
        intro z zz
        rcases key zz with mem|⟨lz,nz⟩
        · exact mem
        · exact False.elim (nz (flat _ lz))
      exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans (by omega)
    have sub : W ⊆ insert w (E ∪ T) := by
      intro z zz
      rcases key zz with mem|⟨lz,nz⟩
      · exact Finset.mem_insert_of_mem mem
      have white := (Finset.mem_filter.mp zz).2.2.1
      have zv : z ≠ v := fun eq => by simp [eq,mv.start.black] at white
      have zw : z = w := by
        apply Classical.byContradiction
        intro ne
        exact nz (by simpa [zv,ne] using changes z lz)
      exact Finset.mem_insert.mpr (.inl zw)
    have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have sum := Finset.card_union_le E T
    omega
  have termCount : T.card ≤ 2 := by
    obtain ⟨z,zt,zw,zl⟩ := terminalWhite
    let whiteSet := (u.val.filter P.part).toFinset
    have hit : z ∈ whiteSet := by simp [whiteSet,zt,zw]
    have no : z ∉ T := fun m => raised z zw zl (Finset.mem_filter.mp m).2
    have sub : insert z T ⊆ whiteSet := Finset.insert_subset_iff.mpr ⟨hit,Finset.filter_subset _ _⟩
    have cap := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem no] at cap
    have sizes : whiteSet.card = (u.val.filter P.part).length :=
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp u.property)).1.filter _)
    have lens := (G.facial _ (List.mem_toFinset.mp u.property)).2
    have whites := face_whites P u
    omega
  exact ⟨p,cast,by change boundaryLength (G := G) R ≤ 12; omega⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_width

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem junction_root_out {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) {k : ℕ} (junction : level P r x = k)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v) {v : Fin n} (vr : v ∈ r.val) : p v ≤ k := by
  have kPos := junction ▸ data.positive_height P r
  have vl : level P r v = 0 := by
    have iv := incident_height (P := P) vr
    unfold level
    cases c : P.part v <;> simp [phase,c] at iv <;> omega
  have vx : v ≠ x := fun eq => by rw [eq,junction] at vl; omega
  obtain ⟨u,g,m,f,h,rep,_,_,rise,_,_,_,_,_,_,below,eq⟩ := data
  have corner : 6 ≤ height P r (corner g) := by omega
  have hFixed := below v (by omega)
  have fv : F v = f v := by simp [eq,anchorPotential,vx,hFixed]
  have small : F v ≤ (1 : ℚ) := by
    rw [fv]
    rcases rep.range P r v with h|h <;> simp [Branch411.initial,vl,h]
  have vp : p v ≤ 1 := by rw [←cast] at small; exact_mod_cast small
  omega

/-- A regular fractional missed junction bond needs high boundary at
least six. A singleton high component with the detached anchor can see
at most two stars, which contradicts the three A faces required on the
shore containing the anchor's overfull C face. -/
theorem fractional_junction_large {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (sq : r.val.length = 4)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧ largeShore (fun v => !S v))
    {x : Fin n} {F : Fin n → ℚ} (data : FractionalBands P r x F)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false) (zero : ∀ b, charge P s b = 0)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (M : Perfect G) (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    {c : Face G} (cm : c.val ∈ C) (cx : x ∈ c.val) (hex : c.val.length = 6)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0))
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v) {u : Face G}
    (pureX : Strict s (s u) x)
    (faces : ∀ g : Face G, s g = !s r ↔
      (∃ v ∈ g.val, highPart p s (!s r) k v = true) ∨ (x ∈ g.val ∧ s u = !s r)) :
    3 < boundaryLength (G := G) (highPart p s (!s r) k) := by
  classical
  let b := !s r
  let R := highPart p s b k
  by_contra! cap
  have sPop : ∃ g : Face G, s g = b := by
    cases z : s r
    · simpa only [b,z,Bool.not_false] using yes
    · simpa only [b,z,Bool.not_true] using no
  obtain ⟨g,sg⟩ := sPop
  have unit (v : Fin n) (only : ∀ g : Face G, s g = b ↔ v ∈ g.val) : False := by
    have t := facial_shore_charge (P := P) v s b only
    rw [zero] at t
    cases z : P.part v <;> simp [z] at t
  by_cases empty : ∃ y, R y = true
  · obtain ⟨y,hy⟩ := empty
    obtain ⟨v0,vr0⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
    obtain ⟨v,w,vw,uv,uw⟩ := two_neighbors (List.mem_toFinset.mp r.property) vr0
    have rooted {v} (vr : v ∈ r.val) : R v = false := by
      have le := junction_root_out P r data junction cast vr
      simp [R,highPart,not_lt_of_ge le]
    have ry := rooted (v := v) (touch_ends uv).2
    have rz := rooted (v := w) (touch_ends uw).2
    have lower := at_least_three_crossings (G := G) R ⟨y,hy⟩ ⟨v,ry⟩
    change boundaryLength (G := G) R ≤ 3 at cap
    have three : boundaryLength (G := G) R = 3 := by omega
    have small : ¬largeShore R := fun large => noThree ⟨R,three,large,v,w,by simp [ry],by simp [rz],vw⟩
    have only {v} (hv : R v = true) : v = y := Classical.byContradiction (fun ne => small ⟨v,y,hv,hy,ne⟩)
    by_cases su : s u = b
    · have sc : s c = b := (pureX c cx).trans su
      obtain ⟨_,many⟩ := regular_matched_shore_sizes P part ac bc cc M matched bound yes no c cm hex occ
      rw [sc] at many
      obtain ⟨l,lA,xl⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange x))
      obtain ⟨q,qA,yq⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange y))
      let a : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lA]))⟩
      let d : Face G := ⟨q,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [qA]))⟩
      have sub : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b) ⊆ {a,d} := by
        intro g mem
        obtain ⟨ag,sg⟩ := (Finset.mem_filter.mp mem).2
        rcases (faces g).mp sg with ⟨z,zg,hz⟩|⟨xg,_⟩
        · have yg := only hz ▸ zg
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (Subtype.ext (common_vertex_unique (cover_separates ac) ag qA yg yq)))
        · exact Finset.mem_insert.mpr (.inl
            (Subtype.ext (common_vertex_unique (cover_separates ac) ag lA xg xl)))
      have bound := (Finset.card_le_card sub).trans (by
        by_cases eq : a = d <;> simp [eq] : ({a,d} : Finset _).card ≤ 2)
      change shoreCount s b A ≤ 2 at bound
      omega
    · exact unit y (fun g => ⟨fun sg => by
        rcases (faces g).mp sg with ⟨v,vg,rv⟩|⟨_,bad⟩
        · exact only rv ▸ vg
        · exact False.elim (su bad),fun yg => (faces g).mpr (.inl ⟨y,yg,hy⟩)⟩)
  · have both (g : Face G) : s g = b ↔ x ∈ g.val ∧ s u = b := by
      rw [faces]
      exact or_iff_right (fun ex => empty ⟨ex.choose,ex.choose_spec.2⟩)
    have su := ((both g).mp sg).2
    exact unit x (fun g => by rw [both,su]; simp)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_large

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- A strict high shore of a level bond is a union of primal high
components. Its boundary is a multiple of three. -/
theorem high_boundary_dvd_of_binary {F : Fin n → ℚ} (bin : Binary P F) {p : Fin n → ℕ}
    (cast : ∀ v, (p v : ℚ) = F v) {s : Face G → Bool} {k : ℕ}
    (cut : BoundaryAt s p k) (b : Bool) :
    3 ∣ boundaryLength (G := G) (highPart p s b k) := by
  classical
  let R := highPart p s b k
  have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : k+1 ≤ p y) : R y = true := by
    obtain ⟨g,_,_,xg,yg,_,_⟩ := Fold.edge_faces xy
    have sg := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨hy,sg ▸ strict_off_level cut (show p y ≠ k by omega) yg⟩
  have mass := component_mass_of_order P p (potential_order P cast bin)
    (k+1) R (fun _ h => (of_decide_eq_true h).1) closed
  let m : ℤ := ∑ x : Fin n, if R x then spin P x else 0
  change 3*m = (boundaryLength (G := G) R : ℤ) at mass
  exact ⟨m.toNat,by change boundaryLength (G := G) R = 3*m.toNat; omega⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_boundary_dvd_of_binary

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 650000 in
/-- At a missed junction on a separated map, the anchor must belong to
the non-root shore. If it belongs to the root shore the outward repair
contributes no cut edge, and the first inward band reduces to the
same four-edge obstruction as every higher inward band. -/
theorem fractional_junction_anchor_far {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    Strict s (!s r) x := by
  classical
  have pos : 0 < k := junction ▸ data.positive_height P r
  obtain ⟨u,g,m,f,h,rep,_,endRay,rise,xu,xg,hBin,bands,uses,col,below,splice⟩ := data
  have hu : height P r (corner u) = 6*k := by
    have um := height_mod P r (corner u)
    have a := height_of_radius P r xu
    have b := height_of_radius P r xg
    cases px : P.part x <;> simp [phase,px] at um a b <;> unfold level at junction <;> omega
  have noX {e : Edge G} (diff : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
    intro near
    have value := full e near
    have eq := boundary e diff
    simp [load,eq.1,eq.2] at value
  let mask (v : Fin n) : ℕ := if v = x then 1 else 0
  have maskCut : BoundaryAt s mask 0 := fun e diff => by
    have a : src G e ≠ x := fun eq => noX diff (.inl eq)
    have b : dst G e ≠ x := fun eq => noX diff (.inr eq)
    simp [mask,a,b]
  have pureX : Strict s (s u) x := strict_off_level maskCut (by simp [mask] : mask x ≠ 0) xu
  by_cases anchorFar : s u = !s r
  · exact anchorFar ▸ pureX
  exfalso
  have rootU : s u = s r := by
    cases a : s r <;> cases b : s u <;> simp only [a,b,Bool.not_true,Bool.not_false] at anchorFar ⊢
    all_goals contradiction
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := below v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  have offX {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [splice,anchorPotential,vx]
    exact ⟨fun l => by rw [eq,hLow l,add_sub_cancel_right],
      fun l => by rw [eq,fHigh l,add_comm,add_sub_cancel_right]⟩
  have aboveOfSmall {v : Fin n} (small : f v < (k : ℚ)) : level P r v < k := by
    by_contra! high
    rw [fHigh high,initial] at small
    exact not_lt_of_ge (by exact_mod_cast high : (k : ℚ) ≤ level P r v) small
  obtain ⟨j,jk⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have cutAtK {v : Fin n} (small : f v < (k : ℚ)) {q : Face G} (vq : v ∈ q.val) :
      Strict s (s q) v := by
    have old := aboveOfSmall small
    have vx : v ≠ x := fun eq => by rw [eq,junction] at old; exact (lt_irrefl _ old)
    let w (v : Fin n) : ℕ := if F v = (k : ℚ) then 0 else 1
    have wCut : BoundaryAt s w 0 := by
      intro e diff
      have eq := boundary e diff
      simp [w,eq.1,eq.2]
    refine strict_off_level wCut ?_ vq
    rw [show w v = if F v = (k : ℚ) then 0 else 1 from rfl, (offX vx).1 old.le]
    simp [small.ne]
  have lowF (v : Fin n) (small : f v < (k : ℚ)) : Strict s (s r) v := by
    apply ray_low_from_strict P r rep j s
    · intro z hz q zq
      apply cutAtK _ zq
      simpa [jk,Nat.cast_add,Nat.cast_one] using hz
    · simpa [jk,Nat.cast_add,Nat.cast_one] using small
  obtain ⟨_,z,zu,zw,zl,zRoot,altered,blackRoot⟩ := root_below_ray_tip P r rep pos hu lowF
  have allZ : Strict s (s r) z := fun q zq => by
    by_cases eq : q = u
    · exact eq ▸ rootU
    · exact zRoot q zq eq
  have preRoot {v : Fin n} (lv : level P r v < k) (atK : f v = (k : ℚ)) :
      Strict s (s r) v := by
    have lowBound : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases rep.range P r v with a|a <;> unfold Branch411.initial at a <;> linarith
    have lev : level P r v+1 = k := by
      have : k ≤ level P r v+1 := by exact_mod_cast lowBound
      omega
    have change : f v ≠ initial P r v := by
      rw [atK,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast lv).ne'
    cases pc : P.part v
    · exact blackRoot v pc lev change
    · exact (altered v pc lev change).symm ▸ allZ
  have inwardBoundary (e : Edge G) (diff : s (left G e) ≠ s (right G e)) :
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ) := by
    obtain ⟨al,bl⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
    obtain ⟨br,ar⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
    have agree {v : Fin n} (incident : atVertex v e) (vl : v ∈ (left G e).val)
        (vr : v ∈ (right G e).val) (fK : F v = (k : ℚ)) : h v = (k : ℚ) := by
      have vx : v ≠ x := fun eq => noX diff (eq ▸ incident)
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans fK
      have atK := ((offX vx).1 (by omega)).symm.trans fK
      have root := preRoot (by omega) atK
      exact False.elim (diff ((root _ vl).trans (root _ vr).symm))
    exact ⟨agree (.inl rfl) al ar (boundary e diff).1,agree (.inr rfl) bl br (boundary e diff).2⟩
  have fixedZero (v : Fin n) (z : level P r v = 0) : h v = 0 := by
    rw [hLow (by omega),initial,z]; rfl
  obtain ⟨p,cast,div,width,flatWidth⟩ := bands.width P r hBin fixedZero inwardBoundary zero
  have faces (q : Face G) : s q = !s r ↔ ∃ v ∈ q.val, highPart p s (!s r) k v = true := by
    refine ⟨fun sq => ?_,fun ⟨v,vq,hv⟩ => (of_decide_eq_true hv).2 q vq⟩
    obtain ⟨v,vq,pure,ne⟩ := occupied_strict P boundary q (occ q)
    have vx : v ≠ x := fun eq => by
      have opp := ((rootU ▸ pureX : Strict s (s r) x) q (eq ▸ vq)).symm.trans sq
      cases sr : s r <;> simp [sr] at opp
    have hs : (k : ℚ) < h v := by
      by_cases hk : k ≤ level P r v
      · have ne' : h v ≠ (k : ℚ) := ((offX vx).2 hk) ▸ ne
        apply lt_of_le_of_ne _ ne'.symm
        by_contra! small
        have root := bands.low_shore P r inwardBoundary v small q vq
        have opp := root.symm.trans sq
        cases sr : s r <;> simp [sr] at opp
      · have fne : f v ≠ (k : ℚ) := ((offX vx).1 (by omega)) ▸ ne
        have lim : (level P r v : ℚ)+1 ≤ k := by
          exact_mod_cast (show level P r v+1 ≤ k by omega)
        have small : f v < (k : ℚ) := by
          apply lt_of_le_of_ne _ fne
          rcases rep.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
        have opp := (lowF v small q vq).symm.trans sq
        cases sr : s r <;> simp [sr] at opp
    have pHigh : k < p v := by rw [←cast] at hs; exact_mod_cast hs
    exact ⟨v,vq,decide_eq_true ⟨pHigh,sq ▸ pure⟩⟩
  obtain ⟨hi,lo,minimum⟩ := Branch222.high_shores P r sq yes no zero faces
  have differ : boundaryLength (G := G) (highPart p s (!s r) k) ≠ 3 :=
    fun three => noThree ⟨_,three,hi,lo⟩
  have ears := endRay.ordinary_ear_count_at_or_above P r sq s (k := k) (by omega)
  have six : boundaryLength (G := G) (highPart p s (!s r) k) = 6 := by omega
  rcases bands (k+1) with flat|⟨a,d,b,w,mv,lb,lw,values⟩
  · have le := flatWidth flat
    omega
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have changed : h b ≠ initial P r b := by
    intro eq
    have move := values b lb
    simp [bw,eq] at move
    linarith
  obtain ⟨q,t,i,j,inw,color,iCase⟩ := uses c proper b changed
  have same := Branch222.inward_color_unique P r c proper mv inw (.inl rfl) iCase
  have distinct : c a ≠ c r := fun eq => col c proper (color.symm.trans (same.symm.trans eq))
  exact no_six_inward_of_separation P r bands hBin cast inwardBoundary zero six sq pos endRay
    (by omega) mv lb values c proper distinct separate noThree

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_anchor_far

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At a missed junction with a black anchor, the anchor is a high
component of size one. After removing it, each remaining high component
is still a full component of the repaired high vertices. -/
theorem fractional_black_anchor_isolated {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (black : P.part x = false) (far : Strict s (!s r) x)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v) :
    let R := highPart p s (!s r) k
    let S : Fin n → Bool := fun v => R v && decide (v ≠ x)
    p x = k+1 ∧ (∀ v ∈ G.neighbors x, p v = k) ∧
      R = Disk.adjoin S x ∧ boundaryLength (G := G) R = boundaryLength (G := G) S + 3 := by
  classical
  dsimp only
  let R := highPart p s (!s r) k
  let S : Fin n → Bool := fun v => R v && decide (v ≠ x)
  obtain ⟨u,g,m,f,h,rep,_,_,rise,xu,xg,_,_,_,_,below,splice⟩ := data
  have uBand : height P r (corner u)/6 = k := by
    have d := height_mod P r (corner u)
    have a := height_of_radius P r xu
    have b := height_of_radius P r xg
    simp [phase,black] at d a b
    unfold level at junction
    omega
  have fHigh := (rep.invariants P r).2.1 x (show height P r (corner u)/6 ≤ level P r x by omega)
  have hLow := below x (show level P r x < height P r (corner g)/6 by omega)
  have px : p x = k+1 := by
    have eq := cast x
    rw [splice] at eq
    have eq' : (p x : ℚ) = (k : ℚ)+1 := by
      simpa [anchorPotential,fHigh,hLow,initial,Branch411.initial,junction,signed,black] using eq
    exact_mod_cast eq'
  have neigh (v : Fin n) (xv : v ∈ G.neighbors x) : p v = k := by
    let e := undirected (dartOf G xv)
    have wc : P.part v = true := by simp [P.cross _ _ xv,black]
    have ep : e.val.val = edge x v := edge_pair _
    have inc : atVertex x e := by
      unfold atVertex src dst
      rw [ep]
      unfold edge
      split <;> simp
    have load' := full e inc
    have value : load P F e = F x-F v := by
      unfold load src dst
      rw [ep]
      unfold edge
      split <;> simp [black,wc]
    rw [value,←cast,←cast,px,Nat.cast_add,Nat.cast_one] at load'
    exact_mod_cast (show (p v : ℚ) = k by linarith)
  have rx : R x = true := decide_eq_true ⟨by omega,far⟩
  have sx : S x = false := by simp [S]
  have eq : R = Disk.adjoin S x := by
    funext v
    by_cases h : v = x
    · subst v; simp [Disk.adjoin,S,rx]
    · simp [Disk.adjoin,S,h]
  have degree : Disk.inwardDegree G S x = 0 := by
    unfold Disk.inwardDegree
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_not_mem
    intro v hv
    obtain ⟨vw,hs⟩ := (Finset.mem_filter.mp hv)
    have pv := neigh v (List.mem_toFinset.mp vw)
    simp [S,R,highPart,pv] at hs
  have per := Disk.adjoin_perimeter (G := G) S x sx
  rw [←eq,degree] at per
  refine ⟨px,neigh,eq,?_⟩
  change boundaryLength (G := G) R = boundaryLength (G := G) S + 3
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_black_anchor_isolated

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Once the isolated anchor is removed, a surviving junction shore has
boundary six or nine. A shore supported by the anchor and one other
vertex cannot use the three A faces required by the matching. -/
theorem fractional_junction_without_anchor_width {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {x : Fin n} {F : Fin n → ℚ} (data : FractionalBands P r x F) (bin : Binary P F)
    (full : ∀ e, atVertex x e → load P F e = 1)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (M : Perfect G) (matched : ∀ b v, Strict s b v → Strict s b (M.mate v))
    {c : Face G} (cm : c.val ∈ C) (cx : x ∈ c.val) (hex : c.val.length = 6)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) (zero : charge P s (!s r) = 0)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v)
    (black : P.part x = false) (far : Strict s (!s r) x)
    (faces : ∀ q : Face G, s q = !s r ↔ ∃ v ∈ q.val, highPart p s (!s r) k v = true) :
    let R := highPart p s (!s r) k
    let S : Fin n → Bool := fun v => R v && decide (v ≠ x)
    boundaryLength (G := G) S = 6 ∨ boundaryLength (G := G) S = 9 := by
  classical
  dsimp only
  let R := highPart p s (!s r) k
  let S : Fin n → Bool := fun v => R v && decide (v ≠ x)
  obtain ⟨value,neigh,adjoin,per⟩ := fractional_black_anchor_isolated P r data full junction black far cast
  have sc := far c cx
  obtain ⟨_,many⟩ := regular_matched_shore_sizes P part ac bc cc M matched bound yes no c cm hex occ
  rw [sc] at many
  have two : largeShore S := by
    by_contra small
    let y := if ex : ∃ v, S v = true then ex.choose else x
    have only (z : Fin n) (hz : S z = true) : z = y := by
      have ex : ∃ v, S v = true := ⟨z,hz⟩
      rw [show y = ex.choose by simp [y,ex]]
      by_contra ne
      exact small ⟨z,_,hz,ex.choose_spec,ne⟩
    have ry (z : Fin n) (hz : R z = true) : z = x ∨ z = y := by
      have formula : R z = Disk.adjoin S x z := congrFun adjoin z
      rw [formula,Disk.adjoin,Bool.or_eq_true,decide_eq_true_eq] at hz
      exact hz.elim (fun hit => .inr (only z hit)) .inl
    obtain ⟨ax,xA,xa⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange x))
    obtain ⟨ay,yA,ya⟩ := List.mem_flatten.mp (ac.mem_iff.mpr (List.mem_finRange y))
    let a : Face G := ⟨ax,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [xA]))⟩
    let d : Face G := ⟨ay,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [yA]))⟩
    have sub : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r) ⊆ {a,d} := by
      intro g mem
      obtain ⟨ag,sg⟩ := (Finset.mem_filter.mp mem).2
      obtain ⟨z,zg,hz⟩ := (faces g).mp sg
      rcases ry z hz with zx|zy
      · exact Finset.mem_insert.mpr (.inl
          (Subtype.ext (common_vertex_unique (cover_separates ac) ag xA (zx ▸ zg) xa)))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (Subtype.ext (common_vertex_unique (cover_separates ac) ag yA (zy ▸ zg) ya)))
    have cap := (Finset.card_le_card sub).trans (by
      by_cases eq : a = d <;> simp [eq] : ({a,d} : Finset _).card ≤ 2)
    change shoreCount s (!s r) A ≤ 2 at cap
    omega
  obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨a,b,ab,va,vb⟩ := two_neighbors (List.mem_toFinset.mp r.property) vr
  have rooted {z} (zr : z ∈ r.val) : S z = false := by
    have h := junction_root_out P r data junction cast zr
    simp [S,R,highPart,not_lt_of_ge h]
  have fa := rooted (touch_ends va).2
  have fb := rooted (touch_ends vb).2
  have inside : ∃ v, S v = true := by
    obtain ⟨v,w,hv,hw,vw⟩ := two
    exact ⟨v,hv⟩
  have atLeast := at_least_three_crossings (G := G) S inside ⟨a,fa⟩
  have neThree : boundaryLength (G := G) S ≠ 3 :=
    fun h => noThree ⟨S,h,two,a,b,by simp [fa],by simp [fb],ab⟩
  have bd : BoundaryAt s p k := fun e h =>
    ⟨by exact_mod_cast ((cast _).trans (bound e h).1),by exact_mod_cast ((cast _).trans (bound e h).2)⟩
  have div := high_boundary_dvd_of_binary P bin cast bd (!s r)
  have posOcc (q : Face G) : 0 < occupancyQ P F q := by rw [occ]; split_ifs <;> norm_num
  obtain ⟨t,eqt,cap⟩ := fractional_junction_width P r data bin full sq posOcc junction bound zero
  have teq : t = p := funext fun v => Nat.cast_injective (R := ℚ) ((eqt v).trans (cast v).symm)
  subst t
  change boundaryLength (G := G) R ≤ 12 at cap
  change 3 ∣ boundaryLength (G := G) R at div
  change boundaryLength (G := G) R = boundaryLength (G := G) S + 3 at per
  change boundaryLength (G := G) S = 6 ∨ boundaryLength (G := G) S = 9
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_without_anchor_width
