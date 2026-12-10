import HeZhangSphere.RelayNight222InteriorPorts

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private mixed_peak_profile to_shared_at_lower from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_night_mixed_critical {u w : Fin n} {p : Face G}
    (m : MixedExit P r u p w) : Critical P r (center u) := by
  cases m.port with
  | third _ _ _ _ h _ _ _ _ => exact Or.inl ⟨_,h⟩
  | twoThirds h _ _ _ _ _ _ => exact Or.inr ⟨_,_,_,h⟩

/-- A flat black centroid supplies either a fractional saddle or a
narrow high wedge at its original integer height. -/
theorem relay_night_flat_black_wedge_or_critical {k : ℕ} {x : Fin n}
    (mem : x ∈ flatBlackTriangles P r k) :
    Critical P r (center x) ∨ ∃ g : Face G, height P r (corner g) = 6*k ∧ HighWedge P r g x := by
  classical
  obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp mem
  obtain ⟨L⟩ := link_exists (G := G) x
  by_cases two : ∃ i j : Fin 3, i ≠ j ∧ 6*k < height P r (center (L.nbr i)) ∧
      6*k < height P r (center (L.nbr j))
  · obtain ⟨i,j,ij,hi,hj⟩ := two
    have third : ∀ a b : Fin 3, a ≠ b → ∃ l : Fin 3, l ≠ a ∧ l ≠ b ∧
        ∀ m : Fin 3, l ≠ m → m = a ∨ m = b := by decide
    obtain ⟨l,_,_,rest⟩ := third i j ij
    refine .inl (.inl ⟨L.face l,black,L.incident l,
      fun g xg => (flat g xg).trans (flat _ (L.incident l)).symm,?_⟩)
    intro z touch
    obtain ⟨m,rfl⟩ := L.neighbors z
      (touch_adj (List.mem_toFinset.mp (L.face l).property) touch)
    rcases rest m ((L.touches l m).mp touch) with rfl|rfl
    · rwa [flat _ (L.incident l)]
    · rwa [flat _ (L.incident l)]
  · obtain ⟨g,xg,gt⟩ := black_has_low_corner P r black
    have high : 6*k < height P r (center x) := by rw [flat g xg] at gt; omega
    have pick : ∃ i : Fin 3, ∀ j : Fin 3, 6*k < height P r (center (L.nbr j)) → j = i := by
      by_cases existsHigh : ∃ i : Fin 3, 6*k < height P r (center (L.nbr i))
      · obtain ⟨i,hi⟩ := existsHigh
        exact ⟨i,fun j hj => Classical.byContradiction (fun h => two ⟨j,i,h,hj,hi⟩)⟩
      · exact ⟨0,fun j hj => (existsHigh ⟨j,hj⟩).elim⟩
    obtain ⟨i,only⟩ := pick
    have eq := flat (L.face i) (L.incident i)
    refine .inr ⟨L.face i,eq,black,L.incident i,eq.symm ▸ high,?_⟩
    intro z touch
    obtain ⟨j,rfl⟩ := L.neighbors z
      (touch_adj (List.mem_toFinset.mp (L.face i).property) touch)
    have ne := (L.touches i j).mp touch
    refine lt_of_le_of_ne (le_of_not_gt (fun gt => ?_)) (radial_ne P r (touch_ends touch).2)
    exact ne (only j (eq ▸ gt)).symm

private theorem relay_night_flat_black_level {k : ℕ} {x : Fin n}
    (mem : x ∈ flatBlackTriangles P r k) : level P r x = k := by
  obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp mem
  obtain ⟨g,xg,gh⟩ := black_has_low_corner P r black
  have radius := height_of_radius P r xg
  rw [flat g xg] at gh
  simp [phase,black,flat g xg] at radius
  unfold level
  omega

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
variable (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)

include part ac bc cc qa qb qc ra sq none in
theorem relay_night_no_first_flat_black (sep : ¬Disk.AdjacentSquares G)
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (early : 1 < min (level P r u) (level P r v)) :
    flatBlackTriangles P r 1 = ∅ := by
  classical
  have hU : 6 < height P r (center u) := by unfold level at early; omega
  have hV : 6 < height P r (center v) := by unfold level at early; omega
  have pAbove := (to_shared_at_lower P r first hU).1
  have tAbove := (to_shared_at_lower P r second hV).1
  apply Finset.eq_empty_of_forall_not_mem
  intro x hx
  have xl := relay_night_flat_black_level P r hx
  rcases relay_night_flat_black_wedge_or_critical P r hx with critical | ⟨g,gh,wedge⟩
  · let X : Finset (Site G) := {center x, center u, center v}
    have cu := relay_night_mixed_critical P r first
    have cv := relay_night_mixed_critical P r second
    have xu : x ≠ u := fun eq => by rw [eq] at xl; omega
    have xv : x ≠ v := fun eq => by rw [eq] at xl; omega
    have all : ∀ z ∈ X, Critical P r z := by
      intro z hz
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    have bound := joint_budget P r sq all
    simp [X,xu,xv,diff] at bound
  · have gr : g ≠ r := by intro eq; rw [eq,root_height] at gh; omega
    have gp : g ≠ p := by intro eq; rw [eq] at gh; omega
    have gt : g ≠ t := by intro eq; rw [eq] at gh; omega
    have reg := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1 g gr gp gt
    exact sep (regular_first_high_wedge_adjacent P r (by omega) reg wedge sq)

include part ac bc cc qa qb qc ra sq none in
/-- The second original threshold after the very first layer cannot
have the negative charge required by an interior nine-edge omission. -/
theorem GuardedRelayResidual.no_interior_first_layer
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v))
    (atOne : cut.bond.firstLayer = 1) : False := by
  classical
  have early : cut.bond.firstLayer < min (level P r u) (level P r v) := by omega
  obtain ⟨_,above,pure⟩ := (cut.lowerShore early).resolve_right (fun ⟨eq,_⟩ => by omega)
  obtain ⟨_,_,negative,_⟩ := lower_relay_interior_nine_residual P r part ac bc cc qa qb qc
    ra sq none sep noThree diff pb tc first second cut.bond interior above pure
  change charge P (fun g => decide (6*(cut.bond.firstLayer+1) ≤ height P r (corner g))) true = -1 at negative
  rw [atOne] at negative
  have flat := relay_night_no_first_flat_black P r part ac bc cc qa qb qc ra sq none sep diff pb tc
    first second (by omega)
  have step := full_level_mass_step_with_peaks P r 1
  rw [negative,full_level_first_charge_zero,flat,Finset.card_empty,ParallelLevelCounts.fullEars_card_one P r sq] at step
  omega

#print axioms relay_night_flat_black_wedge_or_critical
#print axioms relay_night_no_first_flat_black
#print axioms GuardedRelayResidual.no_interior_first_layer

end HeZhang.FacialMap.Sphere.Branch222
