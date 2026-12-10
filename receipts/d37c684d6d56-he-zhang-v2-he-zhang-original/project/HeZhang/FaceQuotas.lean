import HeZhang.FacialMap

namespace HeZhang.FacialMap
variable {n : Nat} (G : Map n)

/-- A face color class contains each original vertex exactly once. -/
def CoversOnce (fs : List (List (Fin n))) := fs.flatten.Perm (List.finRange n)

theorem color_incidence (fs : List (List (Fin n))) (hmem : ∀ f ∈ fs, f ∈ G.faces)
    (hc : CoversOnce fs) : 6*fs.length = n + 2*squares fs := by
  have flat : fs.flatten.length = n := by simpa using hc.length_eq
  have lengths : (fs.flatMap darts).length = fs.flatten.length := by
    simp [List.length_flatMap, Function.comp_def, darts_length]
  have h := boundary_count fs (fun f hf => (G.facial f (hmem f hf)).2)
  omega

/-- Four alternatives for actual face sublists. Neither their square totals
nor their vertex-incidence equations are supplied as numerical inputs. -/
theorem ordered_face_quotas (A B C : List (List (Fin n)))
    (partition : (A ++ B ++ C).Perm G.faces)
    (aCover : CoversOnce A) (bCover : CoversOnce B) (cCover : CoversOnce C)
    (ab : B.length ≤ A.length) (bc : C.length ≤ B.length) :
    let r := A.length - C.length
    (squares A = 2 ∧ squares B = 2 ∧ squares C = 2 ∧ r = 0) ∨
    (squares A = 3 ∧ squares B = 3 ∧ squares C = 0 ∧ r = 1) ∨
    (squares A = 4 ∧ squares B = 1 ∧ squares C = 1 ∧ r = 1) ∨
    (squares A = 6 ∧ squares B = 0 ∧ squares C = 0 ∧ r = 2) := by
  have a := color_incidence G A (fun f hf => partition.mem_iff.mp (by simp [hf])) aCover
  have b := color_incidence G B (fun f hf => partition.mem_iff.mp (by simp [hf])) bCover
  have c := color_incidence G C (fun f hf => partition.mem_iff.mp (by simp [hf])) cCover
  have total : squares A + squares B + squares C = 6 := by
    rw [← six_squares G]
    unfold squares
    rw [← partition.countP_eq]
    simp [List.countP_append, Nat.add_assoc]
  have h := HeZhang.quota_classification (squares A) (squares B) (squares C)
    (by omega) (by omega) total
    (HeZhang.incidence_residues _ _ _ _ _ a b) (HeZhang.incidence_residues _ _ _ _ _ b c)
  dsimp
  have spread := HeZhang.incidence_spread _ _ _ _ _ a c (Nat.le_trans bc ab)
  rcases h with h | h | h | h <;> obtain ⟨ha,hb,hc⟩ := h
  · exact Or.inl ⟨ha,hb,hc,by omega⟩
  · exact Or.inr (Or.inl ⟨ha,hb,hc,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha,hb,hc,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,hb,hc,by omega⟩))

end HeZhang.FacialMap

#print axioms HeZhang.FacialMap.color_incidence
#print axioms HeZhang.FacialMap.ordered_face_quotas
