import HeZhangSphere.Branch330MainPathProtected
import HeZhangSphere.Branch330MainPathInteriorCut
import HeZhangSphere.Branch330MainPathSingletonCut
import HeZhangSphere.Branch330MainPathAlmostFull

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The separated saddle-free case of the (3,3,0) allocation. Choose
the actual occupied arcs by a protected ascending path and exhaust its
balanced proper suffixes. -/
theorem saddle_free_separated (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) := by
  classical
  obtain ⟨Q,p,k,d,path,cost,orient,_,rank,slots,ports,protect⟩ :=
    saddle_free_protected_main_path P r part ac bc cc qa qb qc ra sq free separate
  have force : forcing G (primalEdges G path.arcs) := by
    by_contra failure
    obtain ⟨t,j,firstBound,lastBound,cut,on,off,mass⟩ :=
      d.failure_in_proper_layer path orient rank part ac bc cc qa qb qc sq separate failure
    obtain ⟨portA,portB,rem⟩ := ports j
    have regular (g : Face G) (gm : g ∈ (d.opened j).faces) : arity P r g = 1 := by
      have gl := (d.opened j).complete g |>.mp gm
      have gr : g ≠ r := by intro h; rw [h,d.rootLevel] at gl; omega
      have gp : g ≠ p := by intro h; rw [h,d.peakLevel] at gl; have := j.isLt; omega
      simp [slots,gr,gp]
    rcases d.balanced_proper_layer_end path orient rank part ac bc cc qa qb qc ra sq
      free j regular portA portB rem t cut off on (mass true) with atLast|afterFirst
    · let a := tail Q (d.removed j)
      have am : a ∈ (d.opened j).faces := by
        apply ((d.opened j).complete a).mpr
        exact positive_arc_layer P r _ rem a (main_tail_side Q (d.removed j))
      have singleton (g : Face G) : path.suffix t g = true ↔
          6*(j.val+1) < height P r (corner g) ∨ g = a := by
        rw [cut g]
        apply or_congr_right
        constructor
        · rintro ⟨gm,h⟩
          have le := d.layer_tail_rank path rank j gm
          exact path.rank.injective (Fin.ext (by dsimp [a] at *; omega))
        · rintro rfl
          exact ⟨am,by dsimp [a]; omega⟩
      exact d.singleton_cut_unbalanced path orient j t portA portB rem part ac bc cc
        qa qb qc ra sq free separate (protect j).2 lastBound singleton (mass true)
    · exact d.no_balanced_almost_full path orient rank part ac bc cc qa qb qc ra sq
        free separate j t firstBound portA portB rem cut afterFirst (protect j).1 (mass true)
  refine ⟨primalEdges G path.arcs,path.arcs.nodup_toList.map
    (fun _ _ h => Subtype.ext (Subtype.ext h)),by simpa [primalEdges] using cost,?_,force⟩
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact ⟨a.property,adjacent G a.val⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_separated
