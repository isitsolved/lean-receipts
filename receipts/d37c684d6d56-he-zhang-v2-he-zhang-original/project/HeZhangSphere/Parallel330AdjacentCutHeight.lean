import HeZhangSphere.Branch411FaceRepair
import HeZhangSphere.Parallel330AdjacentBond

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- The original band of a vertex lowered by an inward strand is at
least its first port height divided by six. -/
theorem adjacent_repair_moved_band {u : Face G} {f : Fin n → ℚ}
    (rep : FaceCutRepair P o u f) {z : Fin n} (moved : f z ≠ trianglePotential P o z) :
    dist P o (corner u) ≤ 6 * band P o z := by
  obtain ⟨g,t,b,w,mv,lo,_,which,_,_⟩ := (rep.history z).resolve_left moved
  have orig := mv.source_band_height P o
  have same := mv.flat
  rcases which with rfl|rfl <;> omega

/-- At a residue-two anchor, every vertex of the joined potential either
keeps its original value or decreases by one. The anchor belongs to
neither inward strand. -/
theorem adjacent_two_thirds_join_values {u v : Face G} {f h : Fin n → ℚ} {x : Fin n}
    (one : FaceCutRepair P o u f) (two : FaceCutRepair P o v h)
    (disjoint : ∀ z, f z = trianglePotential P o z ∨ h z = trianglePotential P o z)
    (fixedF : f x = trianglePotential P o x) (fixedH : h x = trianglePotential P o x)
    (wx : P.part x = true) :
    let F := anchorPotential P (fun z => f z + h z - trianglePotential P o z) x
    F x = trianglePotential P o x - 1 ∧
    (∀ z, F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1) ∧
    ∀ z, z ≠ x → F z = f z ∨ F z = h z := by
  let F := anchorPotential P (fun z => f z + h z - trianglePotential P o z) x
  have atX : F x = trianglePotential P o x - 1 := by
    simp [F,anchorPotential,signed,wx,fixedF,fixedH,sub_eq_add_neg]
  have other (z : Fin n) (ne : z ≠ x) : F z = f z ∨ F z = h z := by
    simp only [F,anchorPotential,if_neg ne]
    rcases disjoint z with eq|eq
    · exact .inr (by rw [eq,add_comm (trianglePotential P o z),add_sub_cancel_right,add_zero])
    · exact .inl (by rw [eq,add_sub_cancel_right,add_zero])
  refine ⟨atX,fun z => ?_,other⟩
  by_cases eq : z = x
  · subst z; exact .inr atX
  change F z = _ ∨ F z = _
  rcases other z eq with e|e
  · rw [e]; exact one.value P o z
  · rw [e]; exact two.value P o z

/-- An old selected edge on an omitted repaired boundary forces the boundary
level to be at least the original band of its black endpoint. It identifies
a black vertex actually lowered by the repair. -/
theorem adjacent_old_crossing_black {F : Fin n → ℚ}
    (white : P.part o = true)
    (shape : ∀ z, F z = trianglePotential P o z ∨ F z = trianglePotential P o z - 1)
    {s : Face G → Bool} {K : ℕ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = K ∧ F (dst G e) = K)
    {e : Edge G} (mem : e ∈ TriangleRoot.support P o)
    (cross : s (left G e) ≠ s (right G e)) :
    ∃ z, atVertex z e ∧ P.part z = false ∧ F z ≠ trianglePotential P o z ∧ band P o z = K := by
  have pos := (Finset.mem_filter.mp mem).2
  rw [unit_load P o white] at pos
  have original : load P (trianglePotential P o) e = 1 := by
    rw [show load P (trianglePotential P o) e = _ from unit_load P o white e]
    split_ifs at pos ⊢ <;> norm_num at *
  obtain ⟨srcVal,dstVal⟩ := flat e cross
  have inverse : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  cases co : P.part (src G e)
  · have rel : trianglePotential P o (src G e) - trianglePotential P o (dst G e) = 1 := by
      simpa [load,co] using original
    have lowered : F (src G e) = trianglePotential P o (src G e) - 1 := by
      rcases shape (src G e) with same|down
      · rcases shape (dst G e) with clear|down <;> linarith
      · exact down
    have ne : src G e ≠ o := by
      intro eq
      rw [eq,white] at co
      contradiction
    have cast : ((band P o (src G e) : ℕ) : ℚ) = (K : ℚ) := by
      rw [trianglePotential,triangleLevel,if_neg ne] at lowered
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at lowered
      exact lowered.symm.trans srcVal
    exact ⟨_,.inl rfl,co,by linarith,Nat.cast_injective cast⟩
  · have dc : P.part (dst G e) = false := by simpa [co] using inverse
    have rel : trianglePotential P o (dst G e) - trianglePotential P o (src G e) = 1 := by
      simpa [load,co] using original
    have lowered : F (dst G e) = trianglePotential P o (dst G e) - 1 := by
      rcases shape (dst G e) with same|down
      · rcases shape (src G e) with clear|down <;> linarith
      · exact down
    have ne : dst G e ≠ o := by
      intro eq
      rw [eq,white] at dc
      contradiction
    have cast : ((band P o (dst G e) : ℕ) : ℚ) = (K : ℚ) := by
      rw [trianglePotential,triangleLevel,if_neg ne] at lowered
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at lowered
      exact lowered.symm.trans dstVal
    exact ⟨_,.inr rfl,dc,by linarith,Nat.cast_injective cast⟩

#print axioms adjacent_repair_moved_band
#print axioms adjacent_two_thirds_join_values
#print axioms adjacent_old_crossing_black
end HeZhang.FacialMap.Sphere.Branch330
