import HeZhangSphere.Parallel330AdjacentPortCut
import HeZhangSphere.Parallel330AdjacentCutHeight

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (P : Bipartition G) (o : Fin n) (white : P.part o = true)
variable {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
variable (si : i.val.length = 4) (sj : j.val.length = 4)
include part ac bc cc qa qb qc white oi oj ij si sj

/-- Completion of the missed-cut argument for the residue-two filled profile.
The two actual inward repairs must be localized in separate strict components
of the triangle distance above the terminal white vertex. -/
theorem adjacent_two_thirds_cut_forcing
    {p c u v : Face G} {b x : Fin n} {f h F : Fin n → ℚ}
    (last : LastFaceBand P o p c b x) (m : ℕ) (mp : 0 < m)
    (pHeight : dist P o (corner p) = 6*m)
    (cHeight : dist P o (corner c) = 6*m)
    (xHeight : dist P o (center x) = 6*m+4)
    (uHeight : dist P o (corner u) = 6*(m+1))
    (vHeight : dist P o (corner v) = 6*(m+1))
    (one : FaceCutRepair P o u f) (two : FaceCutRepair P o v h)
    (separate : ¬Via (fun z => dist P o (center x) < dist P o z) (corner u) (corner v))
    (locF : ∀ z, f z ≠ trianglePotential P o z →
      Via (fun w => dist P o (center x) < dist P o w) (corner u) (center z))
    (locH : ∀ z, h z ≠ trianglePotential P o z →
      Via (fun w => dist P o (center x) < dist P o w) (corner v) (center z))
    (atX : F x = trianglePotential P o x - 1)
    (shape : ∀ z, F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1)
    (combine : ∀ z, z ≠ x → F z = f z + h z - trianglePotential P o z)
    (values : ∀ z, z ≠ x → F z = f z ∨ F z = h z)
    (unit : Binary P F) (cm : c.val ∈ C)
    (fullC : ∀ g : Face G, g.val ∈ C → ¬flatFace P o g)
    (occ : ∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) :
    forcing G (primalEdges G (supp P F)) := by
  have xWhite : P.part x = true := by simp [P.cross _ _ last.across,last.fan.1]
  have xb : band P o x = m := by unfold band; omega
  have loBand {z : Fin n} (ne : z ≠ x) (moved : F z ≠ trianglePotential P o z) :
      m+1 ≤ band P o z := by
    rcases values z ne with hf|hh
    · have bound := adjacent_repair_moved_band P o one (fun e => moved (hf.trans e))
      omega
    · have bound := adjacent_repair_moved_band P o two (fun e => moved (hh.trans e))
      omega
  have dropPos {z : Fin n} (moved : F z ≠ trianglePotential P o z) : 0 < band P o z := by
    by_cases eq : z = x
    · rw [eq,xb]; exact mp
    · have := loBand eq moved
      omega
  have touches (z : Fin n) (changed : F z ≠ trianglePotential P o z) :
      ∃ g : Face G, z ∈ g.val ∧ dist P o (corner g) ≤ 6*band P o z := by
    by_cases eq : z = x
    · subst z
      exact ⟨c,last.zq,by omega⟩
    rcases values z eq with hf|hh
    · obtain ⟨g,zg,gh⟩ := adjacent_changed_touches_low P o one (fun q => changed (hf.trans q))
      exact ⟨g,zg,gh.le⟩
    · obtain ⟨g,zg,gh⟩ := adjacent_changed_touches_low P o two (fun q => changed (hh.trans q))
      exact ⟨g,zg,gh.le⟩
  have offAnchor (z : Fin n) (hi : m+1 ≤ band P o z) : z ≠ x := by
    intro eq
    rw [eq,xb] at hi
    omega
  refine adjacent_port_cut_forcing part ac bc cc qa qb qc P o white oi oj ij si sj last m _
    pHeight.le xHeight.le (.inl (by linarith)) one two separate locF locH shape dropPos touches
    (fun z hz => combine z (offAnchor z hz)) (fun z hz => values z (offAnchor z hz)) ?_ unit cm fullC occ
  intro s K cut ⟨e,old,cross⟩
  obtain ⟨v,_,vb,changed,vk⟩ := adjacent_old_crossing_black P o white shape cut old cross
  have vx : v ≠ x := fun e => by rw [e,xWhite] at vb; contradiction
  exact vk ▸ loBand vx changed

#print axioms adjacent_two_thirds_cut_forcing
end HeZhang.FacialMap.Sphere.Branch330
