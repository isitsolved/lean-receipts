import HeZhangSphere.Branch330MainPathLayer

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- With no centroid peak a strict high spoke path terminates at an
actual zero-arity corner. No uniqueness of that corner is needed. -/
theorem via_up_to_positive_integer_peak (noCenter : ∀ x, ¬CenterPeak P r x)
    {h : ℕ} {z : Site G} (hi : h < height P r z) :
    ∃ p : Face G, p ≠ r ∧ arity P r p = 0 ∧
      (z = corner p ∨ height P r z < height P r (corner p)) ∧
      Via (fun x => h < height P r x) z (corner p) := by
  classical
  let cap := Finset.univ.sup (fun f : Face G => height P r (corner f)) +
    Finset.univ.sup (fun v : Fin n => height P r (center v))
  have bound (x : Site G) : height P r x ≤ cap := by
    cases x with
    | corner g =>
      have le := Finset.le_sup (f := fun f : Face G => height P r (corner f)) (Finset.mem_univ g)
      change height P r (corner g) ≤ (Finset.univ : Finset (Face G)).sup _ at le
      exact le.trans (Nat.le_add_right _ _)
    | center v =>
      have le := Finset.le_sup (f := fun v : Fin n => height P r (center v)) (Finset.mem_univ v)
      change height P r (center v) ≤ (Finset.univ : Finset (Fin n)).sup _ at le
      exact le.trans (Nat.le_add_left _ _)
  have rise_center (v : Fin n) : ∃ x, Spoke (center v) x ∧ height P r (center v) < height P r x := by
    apply Classical.byContradiction
    intro no
    apply noCenter v
    constructor
    · intro f vf
      exact lt_of_le_of_ne (le_of_not_gt (fun gt => no ⟨_,.back vf,gt⟩))
        (radial_ne P r vf).symm
    · intro w vw
      apply lt_of_le_of_ne (le_of_not_gt (fun gt => no ⟨_,.across vw,gt⟩))
      have cross := P.cross _ _ vw
      have mv := height_mod P r (center v)
      have mw := height_mod P r (center w)
      cases c : P.part v <;> simp [phase,c,cross] at mv mw <;> omega
  have rise_corner (g : Face G) (nonzero : arity P r g ≠ 0) :
      ∃ x, Spoke (corner g) x ∧ height P r (corner g) < height P r x := by
    have counts := (caps P r g).1
    have positive : 0 < (highs P r g false).length := by unfold arity at nonzero; omega
    obtain ⟨x,mem⟩ := List.exists_mem_of_length_pos positive
    obtain ⟨xg,_,xH⟩ := (high_mem P r).mp mem
    exact ⟨_,.out xg,xH⟩
  have route (d : ℕ) (x : Site G) (dx : cap-height P r x = d) (hx : h < height P r x) :
      ∃ p : Face G, p ≠ r ∧ arity P r p = 0 ∧
        (x = corner p ∨ height P r x < height P r (corner p)) ∧
        Via (fun x => h < height P r x) x (corner p) := by
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      have extend {y} (xy : Spoke x y) (gt : height P r x < height P r y) :
          ∃ p : Face G, p ≠ r ∧ arity P r p = 0 ∧
        (x = corner p ∨ height P r x < height P r (corner p)) ∧
        Via (fun x => h < height P r x) x (corner p) := by
        have hy := hx.trans gt
        have smaller : cap-height P r y < d := by have := bound y; omega
        obtain ⟨p,pr,p0,up,w⟩ := ih _ smaller y rfl hy
        have strict : height P r x < height P r (corner p) :=
          up.elim (fun eq => eq ▸ gt) (fun h => gt.trans h)
        exact ⟨p,pr,p0,.inr strict,hx,(Relation.ReflTransGen.single ⟨xy,hx,hy⟩).trans w.2⟩
      cases x with
      | center v =>
        obtain ⟨y,adj,gt⟩ := rise_center v
        exact extend adj gt
      | corner g =>
        by_cases empty : arity P r g = 0
        · have gr : g ≠ r := by intro eq; rw [eq,root_height] at hx; omega
          exact ⟨g,gr,empty,.inl rfl,hx,.refl⟩
        · obtain ⟨y,adj,gt⟩ := rise_corner g empty
          exact extend adj gt
  exact route _ z rfl hi

theorem via_to_positive_integer_peak (noCenter : ∀ x, ¬CenterPeak P r x)
    {h : ℕ} {z : Site G} (hi : h < height P r z) :
    ∃ p : Face G, p ≠ r ∧ arity P r p = 0 ∧ Via (fun x => h < height P r x) z (corner p) := by
  obtain ⟨p,pr,p0,_,path⟩ := via_up_to_positive_integer_peak P r noCenter hi
  exact ⟨p,pr,p0,path⟩

/-- The full primal high side below a bridge between the two actual
positive corner peaks is connected. The full low side is always connected. -/
theorem two_peak_level_connections {a b : Face G} {h : ℕ}
    (noCenter : ∀ x, ¬CenterPeak P r x)
    (peaks : ∀ g : Face G, g ≠ r → arity P r g = 0 → g = a ∨ g = b)
    (bridge : Via (fun z => 6*h < height P r z) (corner a) (corner b)) :
    (∀ x y, h ≤ level P r x → h ≤ level P r y →
      Branch222.PrimalPath (G := G) (fun v => h ≤ level P r v) x y) ∧
    (∀ x y, level P r x < h → level P r y < h →
      Branch222.PrimalPath (G := G) (fun v => level P r v < h) x y) := by
  have front (g : Face G) (v : Fin n) (vg : v ∈ g.val) :
      (6*h < height P r (corner g) → 6*h < height P r (center v)) ∧
      (height P r (corner g) < 6*h → height P r (center v) < 6*h) := by
    have rad := height_of_radius P r vg
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    cases c : P.part v <;> simp [phase,c] at rad <;> constructor <;> omega
  constructor
  · intro x y hx hy
    have strict {v : Fin n} (hv : h ≤ level P r v) : 6*h < height P r (center v) := by
      have m := height_mod P r (center v)
      unfold level at hv
      cases c : P.part v <;> simp [phase,c] at m <;> omega
    have toB (v : Fin n) (vH : h ≤ level P r v) :
        Via (fun z => 6*h < height P r z) (center v) (corner b) := by
      obtain ⟨p,pr,p0,w⟩ := via_to_positive_integer_peak P r noCenter (strict vH)
      rcases peaks p pr p0 with rfl|rfl
      · exact ⟨w.1,w.2.trans bridge.2⟩
      · exact w
    have left := toB x hx
    have right := via_symm (toB y hy)
    have both : Via (fun v => 6*h < height P r v) (center x) (center y) := ⟨left.1,left.2.trans right.2⟩
    exact (Branch222.center_projection both (fun g h v vg => (front g v vg).1 h)).mono
      (by intro x y h; exact ⟨h.1,by unfold level; omega,by unfold level; omega⟩)
  · intro x y hx hy
    have strict {v : Fin n} (hv : level P r v < h) : height P r (center v) < 6*h := by unfold level at hv; omega
    have both := spoke_low_connected P r (strict hx) (strict hy)
    exact (Branch222.center_projection both (fun g h v vg => (front g v vg).2 h)).mono
      (by intro x y h; exact ⟨h.1,by unfold level; omega,by unfold level; omega⟩)

/-- An ordinary layer below a bridge between the two peaks has a single
cycle, which can be opened at any of its actual positive arcs. -/
theorem open_layer_below_peak_bridge {a b : Face G} {h : ℕ}
    (noCenter : ∀ x, ¬CenterPeak P r x)
    (peaks : ∀ g : Face G, g ≠ r → arity P r g = 0 → g = a ∨ g = b)
    (bridge : Via (fun z => 6*h < height P r z) (corner a) (corner b))
    (regular : ∀ g : Face G, height P r (corner g) = 6*h → arity P r g = 1)
    (e : Edge G) (pos : 0 < load P (layerPotential P r h) e) :
    Nonempty (OpenedLayer P r h e) := by
  classical
  obtain ⟨high,low⟩ := two_peak_level_connections P r noCenter peaks bridge
  apply open_layer P r h regular _ e pos
  intro e d ep dp
  let adj (u v : Face G) := ∃ a : Edge G, 0 < load P (layerPotential P r h) a ∧ tail P a = u ∧ head P a = v
  let s (g : Face G) := decide (Relation.ReflTransGen adj (tail P e) g)
  have closed (a : Edge G) (pos : 0 < load P (layerPotential P r h) a)
      (hit : s (tail P a) = true) : s (head P a) = true :=
    decide_eq_true ((of_decide_eq_true hit : Relation.ReflTransGen adj _ _).tail ⟨a,pos,rfl,rfl⟩)
  have eq := layer_closed_constant P r h high low s closed ep dp
  have here : s (tail P e) = true := decide_eq_true Relation.ReflTransGen.refl
  exact of_decide_eq_true (eq.symm.trans here)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.via_to_positive_integer_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_peak_level_connections
#print axioms HeZhang.FacialMap.Sphere.Branch330.open_layer_below_peak_bridge
#print axioms HeZhang.FacialMap.Sphere.Branch330.via_up_to_positive_integer_peak
