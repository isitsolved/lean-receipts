import HeZhangSphere.Branch330Path
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n} {P : Bipartition G} {m : ℕ}

theorem facial_shore_charge (x : Fin n) (s : Face G → Bool) (b : Bool)
    (shore : ∀ f : Face G, s f = b ↔ x ∈ f.val) :
    charge P s b = (if P.part x then 1 else -1) := by
  classical
  have pure (v) : Strict s b v ↔ v = x := by
    constructor
    · intro h
      apply starFaces_unique (G := G)
      intro f hf
      exact Finset.mem_filter.mpr ⟨by simp,(shore f).mp (h _ (Finset.mem_filter.mp hf).2)⟩
    · rintro rfl f hf
      exact (shore f).mpr hf
  simp [charge,pure]

namespace EndPath
variable (p : EndPath P m)

/-- For a spanning augmented path with facial end triangles, any actual
failure has a balanced threshold leaving at least four faces on each side. -/
theorem interior_of_failure (x y : Fin n)
    (start : ∀ f : Face G, (p.rank f).val < 3 ↔ x ∈ f.val)
    (finish : ∀ f : Face G, m-2 ≤ (p.rank f).val ↔ y ∈ f.val)
    (failure : ¬ forcing G (primalEdges G p.arcs)) :
    ∃ k, 4 ≤ k ∧ k+3 ≤ m ∧ ∀ b, charge P (p.suffix k) b = 0 := by
  obtain ⟨s,hi,lo,_,_,noExit,zero⟩ := balanced_cut_of_not_forcing P _ failure
  obtain ⟨k,lo,hi,rfl⟩ := (p.closed_iff s hi lo).mp
    (fun e he => noExit _ ((primalEdges_mem G).mpr he))
  have long := p.long
  have ne : k ≠ 3 := by
    rintro rfl
    have face := facial_shore_charge (P := P) x (p.suffix 3) false (fun f => by
      simpa [suffix] using start f)
    rw [zero] at face
    cases z : P.part x <;> simp [z] at face
  have ne' : k ≠ m-2 := by
    rintro rfl
    have face := facial_shore_charge (P := P) y (p.suffix (m-2)) true (fun f => by
      simpa [suffix] using finish f)
    rw [zero] at face
    cases z : P.part y <;> simp [z] at face
  exact ⟨k,by omega,by omega,zero⟩

end EndPath
end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.EndPath.interior_of_failure
