import HeZhangSphere.TriangleCut
import HeZhangSphere.ShortObstruction

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

theorem empty_boundary_constant (R : Fin n → Bool) (zero : boundaryLength (G := G) R = 0) :
    ∀ x y, R x = R y := by
  have no (d : Dart G) : ¬ (R d.val.1 = true ∧ R d.val.2 = false) := by
    rintro ⟨a,b⟩
    have empty := Finset.card_eq_zero.mp zero
    have mem : d ∈ Finset.univ.filter (fun d : Dart G => R d.val.1 && !R d.val.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [a,b]⟩
    rw [empty] at mem; simp at mem
  apply primal_connected G
  intro e
  have a := no e.val
  have b := no (reverseDart G e.val)
  change ¬ (R (src G e) = true ∧ R (dst G e) = false) at a
  change ¬ (R (dst G e) = true ∧ R (src G e) = false) at b
  cases hs : R (src G e) <;> cases hd : R (dst G e) <;> simp_all

/-- Every nontrivial missed bond of a nonnegative integral potential has
one natural-number boundary level. -/
theorem nat_level_of_failure (P : Bipartition G) (p : Fin n → Nat)
    (pos : ∀ e, 0 ≤ load P (fun x => (p x : ℚ)) e)
    (failure : ¬ forcing G (primalEdges G (Finset.univ.filter (fun e => 0 < load P (fun x => (p x : ℚ)) e)))) :
    ∃ (s : Face G → Bool) (k : Nat), (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      BoundaryAt s p k ∧ ∀ b, charge P s b = 0 := by
  obtain ⟨s,k,hi,lo,ct,cf,bound,zero⟩ := level_bond_of_not_forcing P _ pos failure
  obtain ⟨f,hf⟩ := hi
  obtain ⟨g,hg⟩ := lo
  have cross : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    have eq := dual_connected G s same f g
    simp [hf,hg] at eq
  obtain ⟨e,ej⟩ := cross
  have k0 := (bound e ej).1
  exact ⟨s,p (src G e),⟨f,hf⟩,⟨g,hg⟩,ct,cf,fun d hd =>
    ⟨Nat.cast_injective (R := ℚ) ((bound d hd).1.trans k0.symm),
     Nat.cast_injective (R := ℚ) ((bound d hd).2.trans k0.symm)⟩,zero⟩

namespace TriangleRoot
open Site
variable (P : Bipartition G) (o : Fin n)

noncomputable def support : Finset (Edge G) :=
  Finset.univ.filter (fun e => 0 < load P (fun x => (triangleLevel P o x : ℚ)) e)

theorem frame_of_failure (white : P.part o = true) (failure : ¬forcing G (primalEdges G (support P o))) :
    ∃ (s : Face G → Bool) (k : Nat) (a : Face G), o ∈ a.val ∧ Strict s (s a) o ∧
      (∃ f, s f = !s a) ∧ BoundaryAt s (band P o) k ∧ ∀ b, charge P s b = 0 := by
  classical
  have pos (e) : 0 ≤ load P (fun x => (triangleLevel P o x : ℚ)) e := by
    rw [unit_load P o white]; split <;> decide
  obtain ⟨s,K,hi,lo,ct,cf,h,zero⟩ := nat_level_of_failure P _ pos failure
  have positive : K ≠ 0 := by
    intro e
    subst K
    have no : ∀ e : Edge G, s (left G e) = s (right G e) := by
      intro d
      by_contra diff
      obtain ⟨a,b⟩ := h d diff
      have srcO : src G d = o := by by_contra n; simp [triangleLevel,n] at a
      have dstO : dst G d = o := by by_contra n; simp [triangleLevel,n] at b
      exact unequal G d.val (srcO.trans dstO.symm)
    obtain ⟨f,hf⟩ := hi
    obtain ⟨g,hg⟩ := lo
    have eq := dual_connected G s no f g
    simp [hf,hg] at eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
  obtain ⟨a,oa⟩ := incident (G := G) o
  have root := strict_off_level h (by simp [triangleLevel] : triangleLevel P o o ≠ k+1) oa
  obtain ⟨f,hf⟩ : ∃ f, s f = !s a := by
    cases ca : s a
    · exact hi
    · exact lo
  have cut := band_boundary P o h
  exact ⟨s,k,a,oa,root,⟨f,hf⟩,cut,zero⟩

theorem uncovered_of_failure (white : P.part o = true)
    (squares : ∀ f : Face G, o ∈ f.val → f.val.length = 4)
    (failure : ¬forcing G (primalEdges G (support P o))) :
    ∃ f : Face G, ∀ e ∈ support P o, left G e ≠ f ∧ right G e ≠ f := by
  classical
  obtain ⟨s,k,a,oa,root,⟨f,hf⟩,cut,zero⟩ := frame_of_failure P o white failure
  let R := highPart (band P o) s (!s a) k
  have rz := balanced_boundary_zero P o white squares cut root (zero _)
  have empty (x : Fin n) : R x = false := by
    rw [empty_boundary_constant R rz x o]
    have no : ¬Strict s (!s a) o := by
      intro opp
      have eq := opp a oa
      cases c : s a <;> simp [c] at eq
    simp [R,highPart,no]
  have only (x : Fin n) (xf : x ∈ f.val) : triangleLevel P o x = k+1 := by
    have nx : x ≠ o := fun eq => by
      have v := (root f (eq ▸ xf)).symm.trans hf
      cases c : s a <;> simp [c] at v
    have upper : band P o x ≤ k := by
      apply le_of_not_gt
      intro gt
      have strict := strict_off_level cut gt.ne' xf
      have pure : Strict s (!s a) x := hf ▸ strict
      have yes : R x = true := decide_eq_true ⟨gt,pure⟩
      simp [empty] at yes
    have lower : k ≤ band P o x := by
      apply le_of_not_gt
      intro low
      have rad := triangle_inequality P o (MeshStep.radiusRev (P := P) xf)
      have rem := residue P o (center x)
      have ch : dist P o (corner f) ≤ 6*k := by
        unfold band at low
        cases c : P.part x <;> simp [phase,c] at rad rem <;> omega
      have v := (low_corner P o cut root ch).symm.trans hf
      cases c : s a <;> simp [c] at v
    simp [triangleLevel,nx,show dist P o (center x)/6 = k from le_antisymm upper lower]
  refine ⟨f,fun e he => ?_⟩
  have sel := (Finset.mem_filter.mp he).2
  rw [unit_load P o white] at sel
  have bad (a : src G e ∈ f.val) (b : dst G e ∈ f.val) : False := by
    rw [only _ a,only _ b,if_pos rfl] at sel; exact lt_irrefl _ sel
  constructor
  · intro eq
    obtain ⟨u,v⟩ := dart_ends ((faceOf_eq G (d := e.val)).mp eq)
    exact bad u v
  · intro eq
    obtain ⟨u,v⟩ := dart_ends ((faceOf_eq G (d := reverseDart G e.val)).mp eq)
    exact bad v u

end TriangleRoot
end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.uncovered_of_failure
