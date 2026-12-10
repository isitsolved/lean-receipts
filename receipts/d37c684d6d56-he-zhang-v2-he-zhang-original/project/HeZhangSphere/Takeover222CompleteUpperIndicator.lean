import HeZhangSphere.Sprint222CommonDifferent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private bandBlack above_iff from HeZhangSphere.Sprint222CommonDifferent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem corner_interior_levels {j : ℕ} {g : Face G} {x : Fin n} (xg : x ∈ g.val) :
    (6*j < height P r (corner g) → 6*j < height P r (center x)) ∧
      (height P r (corner g) < 6*j → height P r (center x) < 6*j) := by
  have rad := height_of_radius P r xg
  have gm := height_mod P r (corner g)
  simp [phase] at gm
  cases co : P.part x <;> simp [phase,co] at rad <;> constructor <;> omega

private theorem upper_region_neighbor {j : ℕ} {z : Site G} {x y : Fin n}
    (xy : y ∈ G.neighbors x) (hx : j ≤ level P r x)
    (path : Via (fun a => 6*j < height P r a) (center y) z) :
    Via (fun a => 6*j < height P r a) (center x) z :=
  ⟨(above_iff P r).mpr hx,path.2.head ⟨Spoke.across xy,(above_iff P r).mpr hx,path.1⟩⟩

/-- Both primal shores of a connected upper component are connected.
A vertex outside the component can follow any primal route down to
its first vertex below the threshold. -/
private theorem upper_region_primal_paths {j : ℕ} {z : Site G} {o : Fin n} (lo : level P r o < j) :
    let H (x : Fin n) := Via (fun a => 6*j < height P r a) (center x) z
    (∀ x y, H x → H y → PrimalPath (G := G) H x y) ∧
      (∀ x y, ¬H x → ¬H y → PrimalPath (G := G) (fun v => ¬H v) x y) := by
  dsimp only
  let D (a : Site G) := 6*j < height P r a
  let H (x : Fin n) := Via D (center x) z
  refine ⟨?_,?_⟩
  · intro x y hx hy
    have both : Via D (center x) (center y) := ⟨hx.1,hx.2.trans (via_symm hy).2⟩
    have through := center_projection both (fun _ hg _ xg => (corner_interior_levels P r xg).1 hg)
    have lift (a b : Fin n) (walk : PrimalPath (G := G) (fun v => D (center v)) a b) (hb : H b) :
        PrimalPath (G := G) H a b ∧ H a := by
      induction walk with
      | refl => exact ⟨.refl,hb⟩
      | tail path step ih =>
        have joined := upper_region_neighbor P r step.1 ((above_iff P r).mp step.2.1) hb
        obtain ⟨pre,ha⟩ := ih joined
        exact ⟨pre.tail ⟨step.1,joined,hb⟩,ha⟩
    exact (lift _ _ through hy).1
  · have goesLow (x : Fin n) (hx : ¬H x) : PrimalPath (G := G) (fun v => ¬H v) x o := by
      let K := max (height P r (center x)) (height P r (center o))+1
      have raw := spoke_low_connected P r
        (show height P r (center x) < K by dsimp [K]; omega)
        (show height P r (center o) < K by dsimp [K]; omega)
      have path : PrimalPath (G := G) (fun _ => True) x o := (center_projection
        (show Via (fun _ => True) (center x) (center o) from
          ⟨trivial,raw.2.mono (fun _ _ step => ⟨step.1,trivial,trivial⟩)⟩)
        (fun _ _ _ _ => trivial))
      have joinLow {d : Fin n} (dl : level P r d < j) :
          PrimalPath (G := G) (fun v => ¬H v) d o := by
        have raw := spoke_low_connected P r
          (show height P r (center d) < 6*j by unfold level at dl; omega)
          (show height P r (center o) < 6*j by unfold level at lo; omega)
        have lowPath := center_projection raw (fun _ hg _ dg => (corner_interior_levels P r dg).2 hg)
        exact lowPath.mono (fun a b edge => ⟨edge.1,
          fun h => (not_lt_of_ge (le_of_lt h.1)) edge.2.1,fun h => (not_lt_of_ge (le_of_lt h.1)) edge.2.2⟩)
      clear raw K
      induction path using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head a b edge _ ih =>
        by_cases high : j ≤ level P r a
        · have next : ¬H b := fun h => hx (upper_region_neighbor P r edge.1 high h)
          exact (ih next).head ⟨edge.1,hx,next⟩
        · exact joinLow (lt_of_not_ge high)
    intro x y hx hy
    have a := goesLow _ hx
    have b := goesLow _ hy
    have rev {a b : Fin n} (path : PrimalPath (G := G) (fun v => ¬H v) a b) :
        PrimalPath (G := G) (fun v => ¬H v) b a := by
      induction path with
      | refl => exact .refl
      | tail _ st ih => exact ih.head ⟨G.symmetric _ _ st.1,st.2.2,st.2.1⟩
    exact a.trans (rev b)

open Classical in
private theorem upper_region_indicator {j : ℕ} {z : Site G} (e : Edge G) :
    let H (x : Fin n) := Via (fun a => 6*j < height P r a) (center x) z
    let R (x : Fin n) : Bool := decide (H x)
    (load P (indicator R) e = 0 ∨ load P (indicator R) e = 1) ∧
      (0 < load P (indicator R) e ↔
        0 < load P (layerPotential P r j) e ∧ EdgeInUpperComponent P r j z e) := by
  classical
  dsimp only
  let H (x : Fin n) := Via (fun a => 6*j < height P r a) (center x) z
  have aux {b w : Fin n} (bw : w ∈ G.neighbors b) (black : P.part b = false) :
      let l := (if H b then (1 : ℚ) else 0) - (if H w then 1 else 0)
      (l = 0 ∨ l = 1) ∧ (0 < l ↔ (j ≤ level P r b ∧ level P r w < j) ∧ H b) := by
    have levelB (bProof : H b) := (above_iff P r).mp bProof.1
    have levelW (wProof : H w) := (above_iff P r).mp wProof.1
    have steps := level_step r bw black
    have bwProof (bProof : H b) (wHi : j ≤ level P r w) : H w :=
      upper_region_neighbor P r (G.symmetric _ _ bw) wHi bProof
    have wbProof (wProof : H w) : H b :=
      upper_region_neighbor P r bw (by have := levelW wProof; omega) wProof
    by_cases hb : H b <;> by_cases hw : H w
    · simp [hb,hw,Nat.not_lt_of_ge (levelW hw)]
    · have low : level P r w < j := lt_of_not_ge (fun high => hw (bwProof hb high))
      norm_num [hb,hw,levelB hb,low]
    · exact (hb (wbProof hw)).elim
    · simp [hb,hw]
  have layer (b w : Fin n) (bw : w ∈ G.neighbors b) (black : P.part b = false) :
      ((j ≤ level P r b) ≠ (j ≤ level P r w)) ↔ j ≤ level P r b ∧ level P r w < j := by
    have step := level_step r bw black
    by_cases hb : j ≤ level P r b <;> by_cases hw : j ≤ level P r w
    · simp [hb,hw,Nat.not_lt_of_ge hw]
    · simp [hb,hw,lt_of_not_ge hw]
    · omega
    · simp [hb,hw]
  rw [layer_load]
  have pos (a b : Prop) [Decidable a] [Decidable b] :
      0 < (if a ≠ b then (1 : ℚ) else 0) ↔ a ≠ b := by split <;> simp_all
  rw [pos]
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  cases color : P.part (src G e)
  · rw [layer _ _ adj color]
    simpa [load,indicator,color,EdgeInUpperComponent,bandBlack,H] using aux adj color
  · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
    have rev := G.symmetric _ _ adj
    rw [ne_comm,layer _ _ rev black]
    simpa [load,indicator,color,EdgeInUpperComponent,bandBlack,H] using aux rev black

/-- A labeling constant across every old edge of one upper component
has the same label on all the faces reached by such edges. -/
theorem upper_region_old_layer_label {j : ℕ} {z : Site G} {o : Fin n}
    (lo : level P r o < j) (s : Face G → Bool)
    (closed : ∀ e : Edge G, 0 < load P (layerPotential P r j) e →
      EdgeInUpperComponent P r j z e → s (left G e) = s (right G e))
    {e d : Edge G} (ep : 0 < load P (layerPotential P r j) e) (dp : 0 < load P (layerPotential P r j) d)
    (er : EdgeInUpperComponent P r j z e) (dr : EdgeInUpperComponent P r j z d) :
    ∀ {a b : Face G}, a ∈ sides e → b ∈ sides d → s a = s b := by
  classical
  let H (x : Fin n) := Via (fun a => 6*j < height P r a) (center x) z
  let R (x : Fin n) : Bool := decide (H x)
  obtain ⟨hiWalk,loWalk⟩ := upper_region_primal_paths P r (z := z) lo
  have hiR (x y : Fin n) (hx : R x = true) (hy : R y = true) :
      PrimalPath (G := G) (fun v => R v = true) x y :=
    (hiWalk _ _ (of_decide_eq_true hx) (of_decide_eq_true hy)).mono
      (fun _ _ step => ⟨step.1,decide_eq_true step.2.1,decide_eq_true step.2.2⟩)
  have loR (x y : Fin n) (hx : R x = false) (hy : R y = false) :
      PrimalPath (G := G) (fun v => R v = false) x y :=
    (loWalk _ _ (of_decide_eq_false hx) (of_decide_eq_false hy)).mono
      (fun _ _ step => ⟨step.1,decide_eq_false step.2.1,decide_eq_false step.2.2⟩)
  have nn (e : Edge G) : 0 ≤ load P (indicator R) e := by
    rcases (upper_region_indicator P r (j := j) (z := z) e).1 with zero|one
    · rw [zero]
    · rw [one]; norm_num
  have direct {e : Edge G} (eq : s (left G e) = s (right G e)) : s (tail P e) = s (head P e) := by
    cases co : P.part (src G e)
    · simpa [tail,head,co] using eq
    · simpa [tail,head,co] using eq.symm
  have closedR (e : Edge G) (ee : 0 < load P (indicator R) e) (on : s (tail P e) = true) :
      s (head P e) = true := by
    obtain ⟨live,reach⟩ := (upper_region_indicator P r (j := j) (z := z) e).2.mp ee
    exact (direct (closed e live reach)).symm.trans on
  have ep' := (upper_region_indicator P r (j := j) (z := z) e).2.mpr ⟨ep,er⟩
  have dp' := (upper_region_indicator P r (j := j) (z := z) d).2.mpr ⟨dp,dr⟩
  have eq := indicator_closed_constant P R nn hiR loR s closedR ep' dp'
  have sideLabel {d : Edge G} {g : Face G} (gs : g ∈ sides d)
      (eq : s (left G d) = s (right G d)) : s g = s (tail P d) := by
    rw [sides,Finset.mem_insert,Finset.mem_singleton] at gs
    rcases gs with rfl|rfl <;> cases co : P.part (src G d) <;> simp [tail,co,eq]
  intro a b ae bd
  exact (sideLabel ae (closed e ep er)).trans (eq.trans (sideLabel bd (closed d dp dr)).symm)

#print axioms upper_region_old_layer_label

end HeZhang.FacialMap.Sphere.Branch222
