import HeZhangSphere.RelayNight222MiddleFloorOuter
import HeZhangSphere.RelayNight222MiddleFloorJunction

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- No actual first-floor omission can cross a source at a strictly
earlier black third saddle. -/
theorem GuardedRelayResidual.no_unequal_first_third_outer_source_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startP : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (shared : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (third : Third P r q u)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨e,cross,old,layer⟩
    exact cut.unequal_first_third_no_next_crossing P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source record startP startT shared third atFloor order fromSource aOld aCross aLayer
      old cross layer)
  let hit (es : List (Edge G)) := ∃ e ∈ es, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e)
  by_cases later : hit cut.ca
  · obtain ⟨aSide,cSide⟩ := cut.bounded_first_source_sides P r source bounded
    have tOpp := cSide.mpr later
    have atMin := atFloor.trans (min_eq_left order.le).symm
    have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq different first second source atMin
    have fanSafe {f : Face G} {x : Fin n} (fan : Fan P r f x) (lev : level P r x = k)
        (e : Edge G) (on : atVertex x e) : s (left G e) = s (right G e) :=
      cut.unequal_first_third_fan_safe P r part ac bc cc qa qb qc ra sq none different pb tc
        first second source record third atFloor order fromSource aOld aCross aLayer fan lev e on
    have width := cut.bounded_first_saddle_high_width P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source atMin pureAt fanSafe bounded
    let S (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
    have fine : boundaryLength (G := G) S ≤ 3*(fullEars P r (k+1)).card := by
      apply width.2
      by_cases early : hit cut.ab
      · right
        right
        have pOpp := aSide.mpr early
        have cover := (cut.bounded_unequal_first_high_regions P r part ac bc cc qa qb qc ra sq none
          different pb tc first second atFloor order bounded).1
        have highSide (g : Face G) (gh : 6*k < height P r (corner g)) : s g = !s r :=
          (cover g gh).elim (fun h => h.2.trans pOpp) (fun h => h.2.trans tOpp)
        have strict := cut.strict_first_third_with_upper_shore P r part ac bc cc qa qb qc ra sq none
          different pb tc first second source third atFloor.symm (.inl (atFloor.trans_lt order)) highSide
        exact ⟨u,third.black,atFloor.symm,strict,fun g ug => (third.flat g ug).trans
          ((Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) atFloor.symm))⟩
      · left
        intro e on old layer
        apply Classical.byContradiction
        intro cross
        exact early ⟨e,on,old,layer,cross⟩
    have ended : EndedRay P r k := by
      have qh := Third.corner_height_eq_layer P r third
      have eq : height P r (corner q)/6 = k := by omega
      exact eq ▸ Third.ended_ray P r third
    have ears := relay_night_middle_full_ears_le_one P r sq ended (le_refl k)
    have width' : boundaryLength (G := G) S ≤ 3 := by omega
    obtain ⟨g,gh,strand⟩ := second.integerArm
    have gap : k+1 ≤ level P r v := by omega
    have high := (via_symm (strand_above P r strand
      (show 6*(k+2)-1 < height P r (corner g) by omega))).1
    change 6*(k+2)-1 < height P r (corner t) at high
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) tOpp width' noThree
  · have noC (e : Edge G) (on : e ∈ cut.ca) (old : selected P r e) (layer : oldEdgeLayer P r e = k) :
        s (left G e) = s (right G e) := by
      apply Classical.byContradiction
      intro cross
      exact later ⟨e,on,old,layer,cross⟩
    have on := fromSource.resolve_right (fun on => later ⟨a,on,aOld,aLayer,aCross⟩)
    exact cut.no_bounded_unequal_third_first_outer_only P r part ac bc cc qa qb qc ra sq none sep noThree
      different pb tc first second source record third atFloor order on aOld aCross aLayer noC bounded

#print axioms GuardedRelayResidual.no_unequal_first_third_outer_source_cut

end HeZhang.FacialMap.Sphere.Branch222
