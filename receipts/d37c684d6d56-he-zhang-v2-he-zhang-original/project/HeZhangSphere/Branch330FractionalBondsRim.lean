import HeZhangSphere.Branch330FractionalBondsPeaks
import HeZhangSphere.Branch411NineStartRim
import HeZhangSphere.DirectedRim
import HeZhangSphere.Branch411DoubleCutRimPorts
import HeZhangSphere.Branch222IntegerTerminalEar

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411 Disk
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem original_low_path {h : ℕ} {a b : Fin n}
    (al : level P r a ≤ h) (bl : level P r b ≤ h) :
    Branch222.PrimalPath (G := G) (fun v => level P r v ≤ h) a b := by
  have ha : height P r (center a) < 6*(h+1) := by unfold level at al; omega
  have hb : height P r (center b) < 6*(h+1) := by unfold level at bl; omega
  have pan (g : Face G) (gh : height P r (corner g) < 6*(h+1)) (v : Fin n) (vg : v ∈ g.val) :
      height P r (center v) < 6*(h+1) := by
    have rad := height_of_radius P r vg
    have mod := height_mod P r (corner g)
    cases b : P.part v <;> simp [phase,b] at rad mod <;> omega
  have route := Branch222.center_projection (spoke_low_connected P r ha hb) pan
  apply route.mono
  rintro i j ⟨ij,hi,hj⟩
  exact ⟨ij,by unfold level; omega,by unfold level; omega⟩

/-- The complement of an old high component is connected: all its
vertices below the threshold are linked through the strict sublevel,
and a path from any other vertex cannot cross into the high shore
before meeting that sublevel. -/
theorem old_high_complement_connected {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) :
    (Disk.shoreGraph G (fun v => !highShore P r s h v)).Preconnected := by
  classical
  let R := highShore P r s h
  let Q (v : Fin n) := !R v
  have isOut {v} (low : level P r v ≤ h) : Q v = true := by
    simp [Q,R,highShore,highPart,not_lt_of_ge low]
  have stepOut {u v : Fin n} (adj : v ∈ G.neighbors u) (vOut : Q v = true)
      (vHigh : h < level P r v) : Q u = true := by
    cases hu : R u
    · simp [Q,hu]
    · have low : R v = false := by simpa [Q] using vOut
      have lev := (old_high_gate P r cut adj hu low).2.2.2
      omega
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length from by
    rcases (G.facial _ (List.mem_toFinset.mp r.property)).2 with e|e <;> omega)
  have al : level P r a ≤ h := by
    have rad := height_of_radius P r ar
    cases b : P.part a <;> simp [phase,b,root_height] at rad <;> unfold level <;> omega
  let start : {v : Fin n // Q v = true} := ⟨a,isOut al⟩
  have viaLow {v : Fin n} (vl : level P r v ≤ h) :
      (Disk.shoreGraph G Q).Reachable start ⟨v,isOut vl⟩ := by
    have walk := original_low_path P r al vl
    have lift {z : Fin n} (walk : Branch222.PrimalPath (G := G) (fun u => level P r u ≤ h) a z)
        (zp : level P r z ≤ h) : (Disk.shoreGraph G Q).Reachable start ⟨z,isOut zp⟩ := by
      induction walk with
      | refl => exact .refl _
      | @tail i j walk last ih =>
        exact (ih last.2.1).trans (show (Disk.shoreGraph G Q).Adj ⟨i,isOut last.2.1⟩ ⟨j,isOut zp⟩ from last.1).reachable
    exact lift walk vl
  have fromRoot {v : Fin n} (walk : Reach (fun x y : Fin n => y ∈ G.neighbors x) [] a v)
      (vout : Q v = true) : (Disk.shoreGraph G Q).Reachable start ⟨v,vout⟩ := by
    induction walk with
    | start => exact .refl _
    | @step u v p adj _ ih =>
      by_cases low : level P r v ≤ h
      · exact viaLow low
      · have uout := stepOut adj vout (by omega)
        exact (ih uout).trans (show (Disk.shoreGraph G Q).Adj ⟨u,uout⟩ ⟨v,vout⟩ from adj).reachable
  intro x y
  have route (z : {v : Fin n // Q v = true}) : (Disk.shoreGraph G Q).Reachable start z :=
    fromRoot (G.connected [] (by simp) a z.val (by simp) (by simp)) z.property
  exact (route x).symm.trans (route y)

private theorem old_rim_degree {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h)
    (reg : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g < 2) :
    let U := gateEdges G (highShore P r s h)
    ∀ g : Face G, (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1 := by
  classical
  obtain ⟨bin,suppEq,info⟩ := old_high_indicator P r cut
  let R := highShore P r s h
  let U := gateEdges G R
  dsimp only
  intro g
  have deg := degree_eq_occupancy P (indicator R) bin g
  have formula (p : Edge G → Face G) :
      Finset.univ.filter (fun e => e ∈ U ∧ p e = g) = U.filter (fun e => p e = g) := by ext e; simp
  rw [suppEq,formula (tail P),formula (head P)] at deg
  have equal := Nat.cast_injective (R := ℚ) (deg.1.trans deg.2.symm)
  have sub : U.filter (fun e => tail P e = g) ⊆
      Finset.univ.filter (fun e => e ∈ supp P (Branch600.initial P r) ∧ tail P e = g) := by
    intro e he
    obtain ⟨gate,tailEq⟩ := Finset.mem_filter.mp he
    have pos : 0 < load P (Branch600.initial P r) e := by
      unfold Branch600.initial
      rw [height_load,if_pos ((info e (suppEq.symm ▸ gate)).1)]
      norm_num
    exact Finset.mem_filter.mpr ⟨by simp,Finset.mem_filter.mpr ⟨by simp,pos⟩,tailEq⟩
  have bound := Finset.card_le_card sub
  have sum := (degree_eq_occupancy P (Branch600.initial P r) (initial_binary P r) g).1
  rw [initial_occ P r] at sum
  have exactDeg := Nat.cast_injective (R := ℚ) sum
  refine ⟨equal,?_⟩
  change (U.filter (fun e => tail P e = g)).card ≤ 1
  by_cases live : 0 < (U.filter (fun e => tail P e = g)).card
  · obtain ⟨e,em⟩ := Finset.card_pos.mp live
    obtain ⟨gate,tailEq⟩ := Finset.mem_filter.mp em
    have hh := (info e (suppEq.symm ▸ gate)).2 g (by rw [main_sides P e,tailEq]; simp)
    have upper := reg g hh
    omega
  · omega

/-- A regular original high rim has as many mixed faces as edges.
Both orientations of its gates are actual indicator-support arcs. -/
theorem regular_old_rim_size_at {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h)
    (reg : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g < 2) :
    let R := highShore P r s h
    (mixedFaces G R).card = boundaryLength (G := G) R := by
  classical
  let R := highShore P r s h
  let U := gateEdges G R
  have deg := old_rim_degree P r cut reg
  have same : mixedFaces G R = U.image (tail P) := by
    ext g
    constructor
    · intro gm
      obtain ⟨d,df,di⟩ := mixed_iff_exit.mp gm
      let a : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g.val,List.mem_toFinset.mp g.property,df⟩)⟩
      let e := undirected a
      have live : e ∈ U := Finset.mem_image.mpr ⟨⟨a,mem_crossings.mpr di⟩,Finset.mem_univ _,rfl⟩
      have l : g ∈ sides e := by
        rw [dart_sides]
        exact Finset.mem_insert.mpr (Or.inl ((faceOf_eq G).mpr df).symm)
      rw [main_sides P e] at l
      rcases Finset.mem_insert.mp l with eq|m
      · exact Finset.mem_image.mpr ⟨e,live,eq.symm⟩
      · have eq := Finset.mem_singleton.mp m
        have pos : 0 < (U.filter (fun d => head P d = g)).card :=
          Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨live,eq.symm⟩⟩
        rw [←(deg g).1] at pos
        obtain ⟨b,bm⟩ := Finset.card_pos.mp pos
        obtain ⟨bu,bg⟩ := Finset.mem_filter.mp bm
        exact Finset.mem_image.mpr ⟨b,bu,bg⟩
    · rintro gm
      obtain ⟨e,eu,rfl⟩ := Finset.mem_image.mp gm
      exact side_mixed eu (by rw [main_sides P e]; simp)
  have inj : Set.InjOn (tail P) ↑U := by
    intro e eu d du ed
    have bound := (deg (tail P d)).2
    exact Finset.card_le_one_iff.mp bound (Finset.mem_filter.mpr ⟨eu,ed⟩)
      (Finset.mem_filter.mpr ⟨du,rfl⟩)
  change (mixedFaces G R).card = boundaryLength (G := G) R
  rw [same,Finset.card_image_of_injOn inj,gateEdges_card_eq]

/-- A genuine old low ear has an actual arrival at the opposite
upper face. The other ear is used to exclude a second low neighbour. -/
theorem fractional_old_ear_arrival {s : Face G → Bool} {h : ℕ} (sq : r.val.length = 4)
    (cut : BoundaryAt s (level P r) h) {x y : Fin n}
    (xm : x ∈ lowWhites P r s h) (ym : y ∈ lowWhites P r s h) (xy : x ≠ y) :
    ∃ (base : Fin n) (a d : Face G) (b : Fin n),
      Arm P r base h a b ∧ Arrival P r a b d x ∧ s d = !s r := by
  classical
  obtain ⟨xw,xh,xp⟩ := (Finset.mem_filter.mp xm).2
  obtain ⟨a,b,fan,ah,xb,xa⟩ := strict_white_has_fan P r cut xw xh xp
  obtain ⟨base,j,arm,hj⟩ := every_fan_on_arm P r fan
  have jh : j = h := by omega
  subst j
  have bh : level P r b = h := by
    have rad := height_of_radius P r fan.2.1
    have hi := fan_black_high P r fan b fan.2.1 fan.1
    simp [phase,fan.1] at rad
    unfold level
    omega
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,ib⟩ := L.neighbors b (G.symmetric _ _ xb)
  let d := L.face i
  have xd : x ∈ d.val := L.incident i
  have bd : b ∉ d.val := by
    intro z
    exact ((Branch222.neighbor_on_corner L i i).mp (ib ▸ z)) rfl
  have dh : height P r (corner d) = 6*(h+1) := by
    have rad := height_of_radius P r xd
    have mod := height_mod P r (corner d)
    have lo : ¬height P r (corner d) ≤ 6*h := by
      intro tiny
      have bad := (low_corner_root P r cut tiny).symm.trans (xp d xd)
      cases b : s r <;> simp [b] at bad
    simp [phase,xw] at rad mod
    unfold level at xh
    omega
  have xHeight : height P r (center x)+2 = height P r (corner d) := by
    have mod := height_mod P r (center x)
    simp [phase,xw] at mod
    unfold level at xh
    omega
  have flank (z : Fin n) (t : Touch d.val x z) : height P r (corner d) < height P r (center z) := by
    have adj := touch_adj (List.mem_toFinset.mp d.property) t
    have nz : z ≠ b := fun e => bd (e ▸ (touch_ends t).2)
    have zb : P.part z = false := by simp [P.cross _ _ adj,xw]
    have old := level_step r (G.symmetric _ _ adj) zb
    have zl : level P r z = h+1 := by
      rcases old with eq|eq
      · exact False.elim (nz (Disk.low_neighbors_unique_with_two_ears P r sq cut xm ym xy
          (G.symmetric _ _ adj) xb (eq.trans xh) bh))
      · omega
    have mod := height_mod P r (center z)
    simp [phase,zb] at mod
    unfold level at zl
    omega
  exact ⟨base,a,d,b,arm,⟨⟨xd,xw,by omega,flank⟩,xb,xa,bd,by omega⟩,xp d xd⟩

theorem regular_old_rim_inc_degree_at {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h)
    (reg : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g < 2)
    (g : Face G) :
    ((gateEdges G (highShore P r s h)).filter (fun e => g ∈ sides e)).card ≤ 2 := by
  classical
  let U := gateEdges G (highShore P r s h)
  have eq : U.filter (fun e => g ∈ sides e) =
      U.filter (fun e => tail P e = g) ∪ U.filter (fun e => head P e = g) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_union]
    rw [main_sides P e]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  change (U.filter (fun e => g ∈ sides e)).card ≤ 2
  rw [eq]
  have size := Finset.card_union_le (U.filter (fun e => tail P e = g)) (U.filter (fun e => head P e = g))
  have deg := old_rim_degree P r cut reg g
  change (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
    (U.filter (fun e => tail P e = g)).card ≤ 1 at deg
  omega

private theorem arrival_old_mixed {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) {a d : Face G} {b x : Fin n}
    (fan : Fan P r a b) (arr : Arrival P r a b d x) (ah : height P r (corner a) = 6*h)
    (side : s d = !s r) :
    d ∈ mixedFaces G (highShore P r s h) := by
  classical
  obtain ⟨z,_,_,tz,_⟩ := two_neighbors (List.mem_toFinset.mp d.property) arr.wedge.1
  have zz := (touch_ends tz).2
  have xb := touch_adj (List.mem_toFinset.mp d.property) tz
  have zb : z ≠ b := fun eq => arr.leftNew (eq ▸ zz)
  have lev := arrival_levels P r fan arr
  have lx : level P r x = h := by rw [ah] at lev; omega
  have lz : h < level P r z := by
    have high := lev.2.2.2 z xb zb
    rw [ah] at high
    omega
  have off : highShore P r s h x = false := by simp [highShore,highPart,lx]
  have on : highShore P r s h z = true :=
    decide_eq_true ⟨lz,side ▸ strict_off_level cut lz.ne' zz⟩
  obtain ⟨e,mem,_⟩ := doubleCut_gate_of_rim (R := highShore P r s h) tz (by rw [off,on]; decide)
  obtain ⟨eg,ed⟩ := Finset.mem_filter.mp mem
  exact side_mixed eg ed

private theorem two_old_ear_faces_distinct
    {a₁ a₂ d₁ d₂ : Face G} {b₁ b₂ x y : Fin n} (reg : arity P r d₁ < 2)
    (arr₁ : Arrival P r a₁ b₁ d₁ x) (arr₂ : Arrival P r a₂ b₂ d₂ y) (xy : x ≠ y) :
    d₁ ≠ d₂ := by
  intro eq
  have many := Branch222.arity_of_two_white_wedges P r xy arr₁.wedge (eq.symm ▸ arr₂.wedge)
  exact (Nat.not_le_of_gt reg) many


/-- A length-three segment through three actual strand gates of the
nine-edge rim, in either permitted orientation. -/
def OldThreeGateArc (R : Fin n → Bool) (a d : Face G) : Prop :=
  ∃ i j : Face G, ∃ e₁ e₂ e₃ : Edge G,
    e₁ ∈ gateEdges G R ∧ e₂ ∈ gateEdges G R ∧ e₃ ∈ gateEdges G R ∧
    sides e₁ = {a,i} ∧ sides e₂ = {i,j} ∧ sides e₃ = {j,d} ∧
    i ≠ a ∧ j ≠ d ∧ a ≠ j ∧ i ≠ d

/-- Two specified actual ray tips bound a length-three arc on the
connected nine-edge old rim. The returned gates are edges of the map. -/
theorem fractional_nine_rim_short_arc_at {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h)
    (reg : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g < 2)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    (conn : (Disk.shoreGraph G (highShore P r s h)).Preconnected)
    {a₁ a₂ d₁ d₂ : Face G} {b₁ b₂ x y : Fin n}
    (fan₁ : Fan P r a₁ b₁) (arr₁ : Arrival P r a₁ b₁ d₁ x) (h₁ : height P r (corner a₁) = 6*h)
    (s₁ : s d₁ = !s r) (fan₂ : Fan P r a₂ b₂) (arr₂ : Arrival P r a₂ b₂ d₂ y)
    (h₂ : height P r (corner a₂) = 6*h) (s₂ : s d₂ = !s r) (xy : x ≠ y) :
    OldThreeGateArc (highShore P r s h) d₁ d₂ := by
  classical
  let R := highShore P r s h
  have m₁ := arrival_old_mixed P r cut fan₁ arr₁ h₁ s₁
  have m₂ := arrival_old_mixed P r cut fan₂ arr₂ h₂ s₂
  let v₁ : Disk.Mixed (G := G) R := ⟨d₁,m₁⟩
  let v₂ : Disk.Mixed (G := G) R := ⟨d₂,m₂⟩
  have count := regular_old_rim_size_at P r cut reg
  have d₁h : height P r (corner d₁) = 6*(h+1) := by rw [arr₁.unitRise,h₁]; omega
  have ne : v₁ ≠ v₂ := fun e =>
    two_old_ear_faces_distinct P r (reg d₁ d₁h) arr₁ arr₂ xy (congrArg Subtype.val e)
  have gates (d : Dart G) (m : d ∈ crossings (G := G) R) : P.part d.val.1 = false := by
    obtain ⟨inside,out⟩ := mem_crossings.mp m
    exact (old_high_gate P r cut (adjacent G d) inside out).1
  obtain ⟨col,advance⟩ := Disk.oriented_face_colors P
  have proper (e : Edge G) : col (left G e) ≠ col (right G e) := by
    intro eq
    have step := advance e
    cases b : P.part (src G e) <;> simp [tail,head,b,eq] at step
  have same : col v₁.val = col v₂.val :=
    (arrival_color P r col proper fan₁ arr₁).trans (arrival_color P r col proper fan₂ arr₂).symm
  let next := Disk.rimPermutation count
  have take {x y : Disk.Mixed (G := G) R} (hit : (next^3) x = y) : OldThreeGateArc R x.val y.val := by
    have hit' : next (next (next x)) = y := by
      simpa only [show (3 : ℕ) = 2+1 from rfl,show (2 : ℕ) = 1+1 from rfl,
        pow_succ',pow_one, Equiv.Perm.mul_apply] using hit
    obtain ⟨a,ag,atA,ah⟩ := Disk.rimPermutation_edge P count gates x
    obtain ⟨b,bg,bt,bh⟩ := Disk.rimPermutation_edge P count gates (next x)
    obtain ⟨c,cg,ct,ch⟩ := Disk.rimPermutation_edge P count gates (next (next x))
    change head P c = (next (next (next x))).val at ch
    rw [hit'] at ch
    have cw := advance a
    have cy := advance b
    have cz := advance c
    rw [atA,ah] at cw
    rw [bt,bh] at cy
    rw [ct,ch] at cz
    have len₁ (z : ZMod 3) : z + 1 ≠ z := by
      intro e
      have eq : (1 : ZMod 3) = 0 := by linear_combination e
      exact (by decide : (1 : ZMod 3) ≠ 0) eq
    have len₂ (z : ZMod 3) : z + 1 + 1 ≠ z := by
      intro e
      have zz : (2 : ZMod 3) = 0 := by linear_combination e
      exact (by decide : (2 : ZMod 3) ≠ 0) zz
    have first : (next x).val ≠ x.val := fun e => len₁ _ (cw.symm.trans (congrArg col e))
    have last : (next (next x)).val ≠ y.val := fun e => len₁ _ (cz.symm.trans (congrArg col e).symm)
    have left : x.val ≠ (next (next x)).val := fun e => len₂ _ ((cy.trans (congrArg (· + 1) cw)).symm.trans (congrArg col e).symm)
    have right : (next x).val ≠ y.val := fun e => len₂ _ ((cz.trans (congrArg (· + 1) cy)).symm.trans (congrArg col e).symm)
    exact ⟨(next x).val,(next (next x)).val,a,b,c,ag,bg,cg,
      by rw [main_sides P a,atA,ah],by rw [main_sides P b,bt,bh],
      by rw [main_sides P c,ct,ch],first,last,left,right⟩
  rcases Disk.nine_rim_three_step P count nine conn (old_high_complement_connected P r cut) gates col advance ne same with h|h
  · exact take h
  obtain ⟨i,j,a,b,c,ag,bg,cg,ae,be,ce,il,jl,l,r'⟩ := take h
  exact ⟨j,i,c,b,a,cg,bg,ag,ce.trans (Finset.pair_comm _ _),be.trans (Finset.pair_comm _ _),
    ae.trans (Finset.pair_comm _ _),jl,il,r'.symm,l.symm⟩

theorem regular_old_rim_size {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) (reg : ∀ g : Face G, arity P r g < 2) :
    let R := highShore P r s h
    (mixedFaces G R).card = boundaryLength (G := G) R :=
  regular_old_rim_size_at P r cut (fun g _ => reg g)

theorem regular_old_rim_inc_degree {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) (reg : ∀ g : Face G, arity P r g < 2) (g : Face G) :
    ((gateEdges G (highShore P r s h)).filter (fun e => g ∈ sides e)).card ≤ 2 :=
  regular_old_rim_inc_degree_at P r cut (fun g _ => reg g) g

theorem fractional_nine_rim_short_arc {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) (reg : ∀ g : Face G, arity P r g < 2)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    (conn : (Disk.shoreGraph G (highShore P r s h)).Preconnected)
    {a₁ a₂ d₁ d₂ : Face G} {b₁ b₂ x y : Fin n}
    (fan₁ : Fan P r a₁ b₁) (arr₁ : Arrival P r a₁ b₁ d₁ x) (h₁ : height P r (corner a₁) = 6*h)
    (s₁ : s d₁ = !s r) (fan₂ : Fan P r a₂ b₂) (arr₂ : Arrival P r a₂ b₂ d₂ y)
    (h₂ : height P r (corner a₂) = 6*h) (s₂ : s d₂ = !s r) (xy : x ≠ y) :
    OldThreeGateArc (highShore P r s h) d₁ d₂ :=
  fractional_nine_rim_short_arc_at P r cut (fun g _ => reg g) nine conn
    fan₁ arr₁ h₁ s₁ fan₂ arr₂ h₂ s₂ xy

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.old_high_complement_connected
#print axioms HeZhang.FacialMap.Sphere.Branch330.regular_old_rim_size
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_old_ear_arrival
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_nine_rim_short_arc
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_nine_rim_short_arc_at
