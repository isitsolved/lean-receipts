import HeZhangSphere.Branch330Terminals
import HeZhangSphere.Branch222RimPath

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem higher_spoke {p : Face G}
    (slots : ∀ g, arity P r g = if g = r ∨ g = p then 0 else 1)
    (noPeak : ∀ v, ¬CenterPeak P r v) {z : Site G} (off : z ≠ corner p) :
    ∃ t, Spoke z t ∧ height P r z < height P r t := by
  classical
  cases z with
  | center v =>
    apply Classical.byContradiction
    intro blocked
    apply noPeak v
    constructor
    · intro g vg
      exact lt_of_le_of_ne (le_of_not_gt (fun lt => blocked ⟨_,.back vg,lt⟩))
        (radial_ne P r vg).symm
    · intro w adj
      refine lt_of_le_of_ne (le_of_not_gt (fun h => blocked ⟨_,.across adj,h⟩)) ?_
      have part := P.cross _ _ adj
      have hv := height_mod P r (center v)
      have hw := height_mod P r (center w)
      cases c : P.part v <;> simp [phase,c,part] at hv hw <;> omega
  | corner g =>
    by_cases eq : g = r
    · subst g
      have fl := (G.facial _ (List.mem_toFinset.mp r.property)).2
      obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
      have hm := height_mod P r (center x)
      refine ⟨center x,.out xr,?_⟩
      cases c : P.part x <;> simp [phase,c,root_height] at hm ⊢ <;> omega
    have gp : g ≠ p := fun h => off (congrArg corner h)
    have unit := slots g
    simp [eq,gp] at unit
    have cap := caps P r g
    have pos : 0 < (highs P r g false).length := by unfold arity at unit; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨xg,_,gt⟩ := (high_mem P r).mp hx
    exact ⟨center x,.out xg,gt⟩

/-- When there are just the two actual holes and no centroid maximum, the
strict high region of the coned triangulation flows to the non-root peak.
This gives a global path without using ridges or assuming that layers are
already connected. -/
theorem single_peak_region {p : Face G}
    (slots : ∀ g, arity P r g = if g = r ∨ g = p then 0 else 1)
    (noPeak : ∀ v, ¬CenterPeak P r v) {H : ℕ} {z : Site G} (hi : H < height P r z) :
    Via (fun v => H < height P r v) z (corner p) := by
  classical
  let cap : ℕ := (Finset.univ : Finset (Face G)).sup (fun g => height P r (corner g)) +
    (Finset.univ : Finset (Fin n)).sup (fun x => height P r (center x))
  have ub (v : Site G) : height P r v ≤ cap := by
    cases v with
    | corner g =>
      have le := Finset.le_sup (f := fun g => height P r (corner g)) (Finset.mem_univ g)
      change height P r (corner g) ≤ (Finset.univ : Finset (Face G)).sup (fun g => height P r (corner g)) at le
      change _ ≤ _+_
      omega
    | center x =>
      have le := Finset.le_sup (f := fun x => height P r (center x)) (Finset.mem_univ x)
      change height P r (center x) ≤ (Finset.univ : Finset (Fin n)).sup (fun x => height P r (center x)) at le
      change _ ≤ _+_
      omega
  have go (d : ℕ) : ∀ v, cap-height P r v = d → H < height P r v →
      Via (fun v => H < height P r v) v (corner p) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v vd hv
      by_cases e : v = corner p
      · exact e.symm ▸ ⟨e ▸ hv,.refl⟩
      obtain ⟨t,adj,vt⟩ := higher_spoke P r slots noPeak e
      have smaller : cap-height P r t < d := by have := ub t; omega
      have ht := hv.trans vt
      have tail := ih _ smaller t rfl ht
      exact ⟨hv,(Relation.ReflTransGen.single ⟨adj,hv,ht⟩).trans tail.2⟩
  exact go _ z rfl hi

/-- In the saddle-free case, both primal vertex sets defined by any
integer height threshold are connected whenever they are nonempty. -/
theorem saddle_free_primal_levels {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (h : ℕ) {x y : Fin n} :
    (h ≤ level P r x → h ≤ level P r y → Branch222.PrimalPath (G := G) (fun v => h ≤ level P r v) x y) ∧
    (level P r x < h → level P r y < h → Branch222.PrimalPath (G := G) (fun v => level P r v < h) x y) := by
  classical
  have regular (g : Face G) : arity P r g < 2 := Nat.lt_of_not_ge (free (corner g))
  obtain ⟨p,_,_,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq regular
  have ub := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  have noStop (v) : ¬Critical P r (center v) := free (center v)
  simp [noStop] at ub
  have noPeak (v) : ¬CenterPeak P r v := by
    intro peak
    have m : v ∈ Finset.univ.filter (fun v => decide (CenterPeak P r v)) := by simp [peak]
    simp_all
  have front (g : Face G) (v : Fin n) (vg : v ∈ g.val) :
      (6*h < height P r (corner g) → 6*h < height P r (center v)) ∧
      (height P r (corner g) < 6*h → height P r (center v) < 6*h) := by
    have rad := height_of_radius P r vg
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    cases c : P.part v <;> simp [phase,c] at rad <;> constructor <;> omega
  constructor
  · intro hx hy
    have strict {v : Fin n} (hv : h ≤ level P r v) : 6*h < height P r (center v) := by
      have m := height_mod P r (center v)
      unfold level at hv
      cases c : P.part v <;> simp [phase,c] at m <;> omega
    have left := single_peak_region P r slots noPeak (strict hx)
    have right := via_symm (single_peak_region P r slots noPeak (strict hy))
    have both : Via (fun v => 6*h < height P r v) (center x) (center y) := ⟨left.1,left.2.trans right.2⟩
    exact (Branch222.center_projection both (fun g h v vg => (front g v vg).1 h)).mono
      (by intro x y h; exact ⟨h.1,by unfold level; omega,by unfold level; omega⟩)
  · intro hx hy
    have strict {v : Fin n} (hv : level P r v < h) : height P r (center v) < 6*h := by unfold level at hv; omega
    have both := spoke_low_connected P r (strict hx) (strict hy)
    exact (Branch222.center_projection both (fun g h v vg => (front g v vg).2 h)).mono
      (by intro x y h; exact ⟨h.1,by unfold level; omega,by unfold level; omega⟩)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.single_peak_region
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_primal_levels
