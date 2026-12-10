import HeZhangSphere.CutBudget

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n}

/-- An actual oriented spanning path indexed from 0 to m, with closing
arcs for its first and last triples of faces. -/
structure EndPath (P : Bipartition G) (m : ℕ) where
  long : 5 ≤ m
  rank : Face G ≃ Fin (m+1)
  step : Fin m → Edge G
  first : Edge G
  last : Edge G
  stepTail : ∀ i, (rank (tail P (step i))).val = i.val
  stepHead : ∀ i, (rank (head P (step i))).val = i.val + 1
  firstTail : (rank (tail P first)).val = 2
  firstHead : (rank (head P first)).val = 0
  lastTail : (rank (tail P last)).val = m
  lastHead : (rank (head P last)).val = m-2

namespace EndPath
variable {P : Bipartition G} {m : ℕ} (p : EndPath P m)

noncomputable def arcs := insert p.first (insert p.last (Finset.univ.image p.step))

theorem arcs_card : p.arcs.card = m+2 := by
  classical
  have inj : Function.Injective p.step := by
    intro i j e
    apply Fin.ext
    rw [←p.stepTail i,e,p.stepTail]
  have hf : p.first ∉ Finset.univ.image p.step := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    have a := p.stepHead i
    rw [e,p.firstHead] at a
    omega
  have hl : p.last ∉ Finset.univ.image p.step := by
    intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    have a := p.stepTail i
    rw [e,p.lastTail] at a
    omega
  have ne : p.first ≠ p.last := by
    intro e
    have a := p.firstTail
    rw [e,p.lastTail] at a
    have := p.long
    omega
  simp [arcs,ne,hf,hl,Finset.card_image_of_injective _ inj]

def suffix (k : ℕ) (f : Face G) : Bool := decide (k ≤ (p.rank f).val)

/-- For a nonconstant cut, these and only these thresholds are closed.
This includes both end bands and treats the minimum path length uniformly. -/
theorem closed_iff (s : Face G → Bool) (hi : ∃ f, s f = true) (lo : ∃ f, s f = false) :
    (∀ e ∈ p.arcs, s (tail P e) = true → s (head P e) = true) ↔
    ∃ k, 3 ≤ k ∧ k ≤ m-2 ∧ s = p.suffix k := by
  classical
  have long := p.long
  constructor
  · intro closed
    let hit (j : ℕ) := ∃ f, (p.rank f).val = j ∧ s f = true
    obtain ⟨f,hf⟩ := hi
    have ex : ∃ j, hit j := ⟨_,f,rfl,hf⟩
    let k := Nat.find ex
    obtain ⟨g,hg,sg⟩ := Nat.find_spec ex
    have forward (d : ℕ) (h : k+d ≤ m) : ∀ f, (p.rank f).val = k+d → s f = true := by
      induction d with
      | zero =>
        intro f e
        exact (show f = g from p.rank.injective (Fin.ext (by omega))) ▸ sg
      | succ d ih =>
        let i : Fin m := ⟨k+d,by omega⟩
        have t := p.stepTail i
        have b := p.stepHead i
        change _ = k+d at t
        change _ = k+d+1 at b
        have htr := closed (p.step i) (by simp [arcs]) (ih (by omega) _ t)
        intro f e
        exact (show f = head P (p.step i) from p.rank.injective (Fin.ext (by omega))) ▸ htr
    have eq : s = p.suffix k := by
      funext f
      by_cases h : k ≤ (p.rank f).val
      · have yes := forward ((p.rank f).val-k) (by have := (p.rank f).isLt; omega) f (by omega)
        simp [suffix,h,yes]
      · have no : s f ≠ true := fun hs => h (Nat.find_min' ex ⟨f,rfl,hs⟩)
        simpa [suffix,h] using Bool.eq_false_iff.mpr no
    obtain ⟨u,hu⟩ := lo
    have a := closed p.first (by simp [arcs])
    have b := closed p.last (by simp [arcs])
    rw [eq] at a b hu
    simp only [suffix,p.firstTail,p.firstHead,p.lastTail,p.lastHead,decide_eq_true_eq] at a b
    have uk := (p.rank u).isLt
    have gk := (p.rank g).isLt
    simp only [suffix,decide_eq_false_iff_not] at hu
    exact ⟨k,by omega,by omega,eq⟩
  · rintro ⟨k,klo,khi,rfl⟩ e he
    simp only [arcs,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at he
    rcases he with rfl|rfl|⟨i,rfl⟩
    · simp [suffix,p.firstTail,p.firstHead,show ¬k ≤ 2 by omega]
    · simp [suffix,p.lastHead,khi]
    · simp only [suffix,decide_eq_true_eq,p.stepTail,p.stepHead]; omega

end EndPath
end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.EndPath.arcs_card
#print axioms HeZhang.FacialMap.Sphere.Branch330.EndPath.closed_iff
