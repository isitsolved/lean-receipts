import HeZhangSphere.Branch330EndBands
import HeZhangSphere.SeparatingTriangle

namespace HeZhang.FacialMap.Sphere.Branch330.EndPath
variable {n : ℕ} {G : Map n} {P : Bipartition G} {m : ℕ} (p : EndPath P m)

private theorem adjacent_arc (e : Edge G) : Adjacent (tail P e) (head P e) := by
  cases c : P.part (src G e)
  · exact ⟨e.val,by simp [tail,c,left],by simp [head,c,right]⟩
  · exact ⟨reverseDart G e.val,by simp [tail,c,right],by simp [head,c,left]⟩

theorem ends_facial {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qc : squares C = 0)
    : ∃ x y : Fin n, (∀ g : Face G, (p.rank g).val < 3 ↔ x ∈ g.val) ∧
      (∀ g : Face G, m-2 ≤ (p.rank g).val ↔ y ∈ g.val) := by
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have gap : C.length < A.length := by omega
  have long := p.long
  let face (i : ℕ) (h : i ≤ m) := p.rank.symm ⟨i,by omega⟩
  have rank (i : ℕ) (h : i ≤ m) : (p.rank (face i h)).val = i := by simp [face]
  have eq {g : Face G} {i : ℕ} (val : (p.rank g).val = i) (h : i ≤ m) : g = face i h :=
    p.rank.injective (Fin.ext (val.trans (rank i h).symm))
  have near (i : ℕ) (h : i < m) : Adjacent (face i h.le) (face (i+1) h) := by
    let j : Fin m := ⟨i,h⟩
    have a := adjacent_arc (P := P) (p.step j)
    rwa [eq (p.stepTail j) h.le,eq (p.stepHead j) h] at a
  have triple (i : ℕ) (h : i+2 ≤ m) (edge : Edge G)
      (tail : (p.rank (Sphere.tail P edge)).val = i+2) (head : (p.rank (Sphere.head P edge)).val = i) :
      ∃ x : Fin n, ∀ g : Face G, (i ≤ (p.rank g).val ∧ (p.rank g).val ≤ i+2) ↔ x ∈ g.val := by
    have back := adjacent_arc (P := P) edge
    rw [eq tail h,eq head (by omega)] at back
    have different {j k : ℕ} {jv : j ≤ m} {kv : k ≤ m} (jk : j ≠ k) : face j jv ≠ face k kv :=
      fun e => jk ((rank j jv).symm.trans ((congrArg (fun f => (p.rank f).val) e).trans (rank k kv)))
    have d0 := different (jv := show i ≤ m by omega) (kv := show i+1 ≤ m by omega) (by omega)
    have d1 := different (jv := show i+1 ≤ m by omega) (kv := h) (by omega)
    have d2 := different (jv := h) (kv := show i ≤ m by omega) (by omega)
    obtain ⟨x,a,b,c⟩ := triangles_facial_of_width part ac bc cc gap (near i (by omega)) (near (i+1) (by omega)) back d0 d1 d2
    refine ⟨x,fun g => ⟨?_,?_⟩⟩
    · rintro ⟨lo,hi⟩
      rcases (show (p.rank g).val = i ∨ (p.rank g).val = i+1 ∨ (p.rank g).val = i+2 by omega) with j|j|j
      · exact (eq j (by omega)).symm ▸ a
      · exact (eq j (by omega)).symm ▸ b
      · exact (eq j h).symm ▸ c
    · intro xg
      rcases Fold.triangle_faces a b c d0 d2.symm d1 xg with j|j|j <;> rw [j,rank] <;> omega
  obtain ⟨x,xx⟩ := triple 0 (by omega) p.first p.firstTail p.firstHead
  obtain ⟨y,yy⟩ := triple (m-2) (by omega) p.last (by rw [p.lastTail]; omega) p.lastHead
  refine ⟨x,y,?_,?_⟩
  · intro g; rw [←xx]; omega
  · intro g; rw [←yy]; have := (p.rank g).isLt; omega

/-- In this quota the end triangles of any spanning augmented path are
automatically faces. A failure consequently has an interior balanced
threshold, with no additional faciality certificate. -/
theorem failure_threshold {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qc : squares C = 0)
    (failure : ¬ forcing G (primalEdges G p.arcs)) :
    ∃ k, 4 ≤ k ∧ k+3 ≤ m ∧ ∀ v, charge P (p.suffix k) v = 0 := by
  obtain ⟨x,y,first,last⟩ := p.ends_facial part ac bc cc qa qc
  exact p.interior_of_failure x y first last failure

end HeZhang.FacialMap.Sphere.Branch330.EndPath
#print axioms HeZhang.FacialMap.Sphere.Branch330.EndPath.failure_threshold
