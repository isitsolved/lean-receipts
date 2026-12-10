import HeZhangSphere.Branch600NineCut
import HeZhangSphere.Branch411Perimeter
import HeZhangSphere.DiskCurvature

namespace HeZhang.FacialMap.Sphere.Disk
open Fold Seam
variable {n : Nat} {G : Map n}

/-- Above a constant boundary level of a nonnegative potential, every
actual gate leaves its strict high shore through the black endpoint. -/
theorem rational_high_gate (P : Bipartition G) (f : Fin n → ℚ) (h : ℚ)
    (s : Face G → Bool) (side : Bool)
    (nonneg : ∀ e : Edge G, 0 ≤ load P f e)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = h ∧ f (dst G e) = h)
    (R : Fin n → Bool) (high : ∀ v, R v = true ↔ h < f v ∧ Strict s side v) :
    ∀ d ∈ crossings (G := G) R, P.part d.val.1 = false := by
  classical
  let mask (v : Fin n) : Nat := if f v = h then 1 else 0
  have bd : BoundaryAt s mask 1 := fun d diff => by simp [mask,(cut d diff).1,(cut d diff).2]
  intro d hd
  obtain ⟨a,b⟩ := mem_crossings.mp hd
  obtain ⟨gt,pure⟩ := (high _).mp a
  have low : f d.val.2 ≤ h := by
    apply le_of_not_gt
    intro above
    have off : mask d.val.2 ≠ 1 := by simp [mask,above.ne']
    obtain ⟨g,_,_,xg,yg,_⟩ := edge_faces (adjacent G d)
    have yes := (high _).mpr ⟨above,pure g xg ▸ strict_off_level bd off (f := g) yg⟩
    simp [yes] at b
  obtain ⟨e,rfl⟩ := (orientations G).surjective d
  cases e with
  | inl e =>
    change P.part (src G e) = false
    cases co : P.part (src G e)
    · rfl
    · have pay := nonneg e
      rw [load,co,if_pos rfl] at pay
      change h < f (src G e) at gt
      change f (dst G e) ≤ h at low
      linarith
  | inr e =>
    change P.part (dst G e) = false
    have colors := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at colors
    cases co : P.part (src G e)
    · have pay := nonneg e
      rw [load,co,if_neg (by decide : false ≠ true)] at pay
      change h < f (dst G e) at gt
      change f (src G e) ≤ h at low
      linarith
    · simp [colors,co]

/-- A monochromatic shore of at most three vertices is independent, and
each of its vertices supplies its own three gates. -/
theorem monochrome_small_shore (P : Bipartition G) (R : Fin n → Bool) {b : Bool}
    (gates : ∀ d ∈ crossings (G := G) R, P.part d.val.1 = b)
    (size : (vertices R).card ≤ 3) :
    (∀ v, R v = true → P.part v = b) ∧ boundaryLength (G := G) R = 3*(vertices R).card := by
  have all (v : Fin n) (inside : R v = true) : P.part v = b := by
    by_contra wrong
    have same (w) (adj : w ∈ G.neighbors v) : R w = true := by
      cases hw : R w
      · let d := dartOf G adj
        exact False.elim (wrong (gates d (mem_crossings.mpr ⟨inside,hw⟩)))
      · rfl
    have sub : insert v (G.neighbors v).toFinset ⊆ vertices R := by
      intro w hw
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp hw with rfl|out
      · exact inside
      · exact same w (List.mem_toFinset.mp out)
    have card := Finset.card_le_card sub
    rw [Finset.card_insert_of_not_mem (by simpa using (G.simple v).2),
      List.toFinset_card_of_nodup (G.simple v).1,G.cubic] at card
    omega
  have empty : innerEdges G R = ∅ := Finset.eq_empty_of_forall_not_mem fun e he => by
    have ⟨x,y⟩ := (Finset.mem_filter.mp he).2
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    rw [all _ x,all _ y] at cross
    cases b <;> contradiction
  exact ⟨all,by simpa [empty] using (cubic_shore_count (G := G) R).symm⟩

end HeZhang.FacialMap.Sphere.Disk

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Seam Disk
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A large disconnected missed shore after an outward repair is an
isolated triangle of the dual plus a single connected six-edge shore,
or already exposes a nontrivial three-cut. -/
theorem Repaired.nine_components {k t f} (rep : Repaired P r k t f)
    (s : Face G → Bool) (h : Nat)
    (cut : ∀ d : Edge G, s (left G d) ≠ s (right G d) →
      f (src G d) = (h : ℚ) ∧ f (dst G d) = (h : ℚ))
    (small : boundaryLength (G := G) (highShore P r s h) ≤ 9)
    (outside : ∃ w, repairedHigh r f s h w = false)
    (size : 4 ≤ (vertices (repairedHigh r f s h)).card)
    (disc : ¬(shoreGraph G (repairedHigh r f s h)).Preconnected) :
    (∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v)) ∨
    ∃ u : Fin n, ∃ T : Fin n → Bool,
      (∀ v, repairedHigh r f s h v = true ↔ v = u ∨ T v = true) ∧
      T u = false ∧ (∀ v, T v = true → v ∉ G.neighbors u) ∧
      boundaryLength (G := G) T = 6 ∧ (shoreGraph G T).Preconnected := by
  classical
  have eq := (rep.perimeter P r s h cut).1
  have nn (e : Edge G) : 0 ≤ load P f e := by
    rcases (rep.invariants P r).2.2 e with z|o
    · simp [z]
    · norm_num [o]
  have hi v : repairedHigh r f s h v = true ↔ (h : ℚ) < f v ∧ Strict s (!s r) v := by
    simp [repairedHigh]
  exact monochrome_nine_components P _ (rational_high_gate P f _ s _ nn cut _ hi)
    (eq ▸ small) outside size disc

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Disk.rational_high_gate
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.nine_components
#print axioms HeZhang.FacialMap.Sphere.Disk.monochrome_small_shore
