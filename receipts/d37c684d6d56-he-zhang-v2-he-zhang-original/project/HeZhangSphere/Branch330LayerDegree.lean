import HeZhangSphere.Branch222Vacancies
import HeZhangSphere.Branch330LayerConnected

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem face_load_total (f : Fin n → ℚ) (g : Face G) :
    (∑ e : Edge G, if tail P e = g then load P f e else 0) +
    (∑ e : Edge G, if head P e = g then load P f e else 0) =
      2 * occupancyQ P f g := by
  classical
  let weight (d : Fin n × Fin n) := if P.part d.1 then f d.2 - f d.1 else f d.1 - f d.2
  let term (d : Dart G) : ℚ := if faceOf G d = g then weight d.val else 0
  have localSum : (∑ d : Dart G, term d) = ((darts g.val).map weight).sum := by
    have eq (d : Dart G) : term d = if d.val ∈ darts g.val then weight d.val else 0 := by
      simp [term,faceOf_eq]
    simp_rw [eq]
    rw [Finset.sum_coe_sort _ (fun d => if d ∈ darts g.val then weight d else 0),←Finset.sum_filter]
    have same : ((G.faces.flatMap darts).toFinset.filter (· ∈ darts g.val)) = (darts g.val).toFinset := by
      ext d
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,and_iff_right_iff_imp]
      exact fun hd => ⟨g.val,List.mem_toFinset.mp g.property,hd⟩
    rw [same,List.sum_toFinset _ ((List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property))]
  have edgeSum (e : Edge G) :
      term e.val + term (reverseDart G e.val) =
        (if tail P e = g then load P f e else 0) + (if head P e = g then load P f e else 0) := by
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    have a : weight e.val.val = load P f e := rfl
    have b : weight (reverseDart G e.val).val = load P f e := by
      change (if P.part (dst G e) then f (src G e) - f (dst G e) else f (dst G e) - f (src G e)) = _
      cases c : P.part (src G e) <;> simp [load,c,cross]
    change (if left G e = g then weight e.val.val else 0) +
      (if right G e = g then weight (reverseDart G e.val).val else 0) = _
    rw [a,b]
    cases c : P.part (src G e) <;> simp [tail,head,c,add_comm]
  rw [←(orientations G).sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib] at localSum
  change (∑ e : Edge G, (term e.val + term (reverseDart G e.val))) = _ at localSum
  simp_rw [edgeSum] at localSum
  rw [Finset.sum_add_distrib] at localSum
  exact localSum.trans (Branch222.boundary_occupancy P f g)

/-- Positive binary supports carry exactly as many incoming and outgoing
arcs as their signed face occupancy. -/
theorem degree_eq_occupancy (f : Fin n → ℚ) (bin : Binary P f) (g : Face G) :
    ((Finset.univ.filter (fun e => e ∈ supp P f ∧ tail P e = g)).card : ℚ) = occupancyQ P f g ∧
    ((Finset.univ.filter (fun e => e ∈ supp P f ∧ head P e = g)).card : ℚ) = occupancyQ P f g := by
  classical
  have sum := face_load_total P f g
  have bal := gradient_conserves P f g
  have card (vertex : Edge G → Face G) :
      (∑ e : Edge G, if vertex e = g then load P f e else 0) =
        ((Finset.univ.filter (fun e => e ∈ supp P f ∧ vertex e = g)).card : ℚ) := by
    have per (e : Edge G) :
        (if vertex e = g then load P f e else 0) =
          (if e ∈ supp P f ∧ vertex e = g then 1 else 0 : ℚ) := by
      rcases bin e with b|b <;> by_cases atG : vertex e = g <;> simp [supp,b,atG]
    simp_rw [per]
    simp [Finset.sum_boole]
  rw [card,card] at sum bal
  exact ⟨by linarith,by linarith⟩

/-- Every selected edge lies on the integer layer of each incident
corner. Its black centroid gives the height of that layer. -/
theorem selected_at_height {e : Edge G} (hit : selected P r e) {g : Face G} (inc : g ∈ sides e) :
    height P r (corner g) = 6*max (level P r (src G e)) (level P r (dst G e)) := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  obtain ⟨xg,yg⟩ := side_contains inc
  have m := height_mod P r (corner g)
  have a := height_of_radius P r xg
  have b := height_of_radius P r yg
  have x := height_mod P r (center (src G e))
  have y := height_mod P r (center (dst G e))
  have c := P.cross _ _ adj
  cases co : P.part (src G e)
  · have wb : P.part (dst G e) = true := by simpa [co] using c
    have st := (level_step r adj co).resolve_left hit
    simp [phase,co,wb] at m a b x y
    rw [max_eq_left (by omega)]
    unfold level at *
    omega
  · have wb : P.part (dst G e) = false := by simpa [co] using c
    have st := (level_step r (G.symmetric _ _ adj) wb).resolve_left hit.symm
    simp [phase,co,wb] at m a b x y
    rw [max_eq_right (by omega)]
    unfold level at *
    omega

private theorem on_layer {g : Face G} {e : Edge G} (side : g ∈ sides e) {h : ℕ}
    (hg : height P r (corner g) = 6*h) :
    0 < load P (layerPotential P r h) e ↔ selected P r e := by
  rw [layer_load]
  have formula (hp : selected P r e) := (hg.symm.trans (selected_at_height P r hp side))
  unfold selected at *
  by_cases a : h ≤ level P r (src G e) <;> by_cases b : h ≤ level P r (dst G e)
  · simp [a,b]
    by_contra ne
    have eq := formula ne
    omega
  · simp [a,b]
    omega
  · simp [a,b]
    omega
  · simp [a,b]
    by_contra ne
    have eq := formula ne
    omega

/-- A regular corner has the unique incoming and outgoing level arcs
needed to open its directed cycle. -/
theorem regular_layer_ports {g : Face G} (reg : arity P r g = 1) {h : ℕ} (hg : height P r (corner g) = 6*h) :
    (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail P e = g) ∧
    (∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ head P e = g) := by
  classical
  have init : Binary P (initial P r) := by intro e; unfold initial; rw [height_load]; split <;> simp
  have deg := degree_eq_occupancy P (initial P r) init g
  rw [initial_occ,reg,Nat.cast_one] at deg
  have start (e : Edge G) : e ∈ supp P (initial P r) ↔ selected P r e := by
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold initial; rw [height_load]; split_ifs <;> simp_all
  have hit {e : Edge G} : g = tail P e ∨ g = head P e → g ∈ sides e := by
    intro s
    rcases s with rfl|rfl <;> cases c : P.part (src G e) <;> simp [sides,tail,head,c]
  have usePort (endp : Edge G → Face G) (side : ∀ e, endp e = g → g ∈ sides e)
      (unique : ((Finset.univ.filter (fun e => e ∈ supp P (initial P r) ∧ endp e = g)).card : ℚ) = 1) :
      ∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ endp e = g := by
    have size : (Finset.univ.filter (fun e => e ∈ supp P (initial P r) ∧ endp e = g)).card = 1 := by
      exact_mod_cast unique
    obtain ⟨e,eq⟩ := Finset.card_eq_one.mp size
    have iff (x : Edge G) : 0 < load P (layerPotential P r h) x ∧ endp x = g ↔ x = e := by
      have mem : x ∈ (Finset.univ.filter (fun x => x ∈ supp P (initial P r) ∧ endp x = g)) ↔ x = e := by simp [eq]
      rw [←mem,Finset.mem_filter]
      simp only [Finset.mem_univ,true_and,start]
      exact and_congr_left (fun inc => on_layer P r (side x inc) hg)
    exact ⟨e,(iff e).mpr rfl,fun x hx => (iff x).mp hx⟩
  exact ⟨usePort (tail P) (fun _ eq => hit (.inl eq.symm)) deg.1,
    usePort (head P) (fun _ eq => hit (.inr eq.symm)) deg.2⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.degree_eq_occupancy
#print axioms HeZhang.FacialMap.Sphere.Branch330.selected_at_height
#print axioms HeZhang.FacialMap.Sphere.Branch330.regular_layer_ports
