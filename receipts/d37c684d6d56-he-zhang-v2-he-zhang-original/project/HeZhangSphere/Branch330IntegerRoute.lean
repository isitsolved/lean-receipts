import HeZhangSphere.Branch330IntegerSections
import HeZhangSphere.Branch330MainPathRayPorts

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The integer-section ports of an ascending AB route with a prescribed
exit face. An additional band extends the route at its high end. -/
structure IntegerRoute (P Q : Bipartition G) (r : Face G) (A B : List (List (Fin n)))
    (f : Fin n → ℚ) (h : ℕ) (a : Face G) where
  removed : Fin (h+1) → Edge G
  port : ∀ i, (tail Q (removed i)).val ∈ A ∧ (head Q (removed i)).val ∈ B ∧
    0 < load P (integerSection f (i.val+1)) (removed i)
  enter : MainArc Q r (head Q (removed 0))
  link : ∀ (i : ℕ) (hi : i+1 < h+1),
    MainArc Q (tail Q (removed ⟨i,by omega⟩)) (head Q (removed ⟨i+1,hi⟩))
  arrive : tail Q (removed (Fin.last h)) = a

variable {P Q : Bipartition G} {r a : Face G} {A B : List (List (Fin n))}
variable {f : Fin n → ℚ} {h : ℕ}

def RayPorts.integerRoute (old : RayPorts P Q r A B h a)
    (retained : ∀ i, 0 < load P (integerSection f (i.val+1)) (old.removed i)) :
    IntegerRoute P Q r A B f h a :=
  ⟨old.removed,fun i => ⟨(old.port i).1,(old.port i).2.1,retained i⟩,old.enter,old.link,old.arrive⟩

def IntegerRoute.snoc {d : Face G} (old : IntegerRoute P Q r A B f h a) (e : Edge G)
    (dA : d.val ∈ A) (qB : (head Q e).val ∈ B)
    (hit : 0 < load P (integerSection f (h+2)) e)
    (ed : tail Q e = d) (link : MainArc Q a (head Q e)) :
    IntegerRoute P Q r A B f (h+1) d := by
  let out : Fin (h+1+1) → Edge G := Fin.snoc old.removed e
  have prior (j : Fin (h+1)) : out j.castSucc = old.removed j := Fin.snoc_castSucc _ _ _
  have final : out (Fin.last (h+1)) = e := Fin.snoc_last _ _
  refine ⟨out,?_,?_,?_,final ▸ ed⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [final,ed] using And.intro dA (And.intro qB hit)
    · rw [prior]
      exact old.port i
  · have eq : out 0 = old.removed 0 := prior 0
    simpa only [eq] using old.enter
  · intro i hi
    by_cases smaller : i+1 < h+1
    · have before : out ⟨i,by omega⟩ = old.removed ⟨i,by omega⟩ := prior ⟨i,by omega⟩
      have after : out ⟨i+1,hi⟩ = old.removed ⟨i+1,smaller⟩ := prior ⟨i+1,smaller⟩
      simpa only [before,after] using old.link i smaller
    · have eq : i = h := by omega
      subst i
      have before : out ⟨h,by omega⟩ = old.removed (Fin.last h) := prior (Fin.last h)
      have after : out ⟨h+1,hi⟩ = e := final
      simpa only [before,after,old.arrive] using link

/-- Closing the triangular caps costs at most three edges beyond the
repaired support, independently of the route length. -/
theorem IntegerRoute.to_backbone (d : IntegerRoute P Q r A B f h a) {q : Face G}
    (orient : Q = P ∨ Q = reverseMainOrientation P) (bin : Binary P f)
    (last : MainArc Q a q) (caps : Finset (Edge G)) (small : caps.card ≤ 2) :
    ∃ p : IntegerBackbone Q (supp P f) r q (h+1),
      p.removed = d.removed ∧ p.caps = caps := by
  obtain ⟨enter,et,eh⟩ := d.enter
  obtain ⟨exit,xt,xh⟩ := last
  have between (i : Fin (h+1)) :
      ∃ e, tail Q e = tail Q (d.removed i) ∧
        (∀ j : i.val+1 < h+1, head Q e = head Q (d.removed ⟨i.val+1,j⟩)) ∧
        (i.val = h → head Q e = q) := by
    by_cases hi : i.val+1 < h+1
    · obtain ⟨e,ea,eb⟩ := d.link i.val hi
      exact ⟨e,ea,fun _ => eb,fun eq => False.elim (by omega)⟩
    have eq : i = Fin.last h := Fin.ext (by have := i.isLt; change i.val = h; omega)
    exact ⟨exit,xt.trans (eq ▸ d.arrive).symm,fun j => (hi j).elim,fun _ => xh⟩
  choose advance advanceSpec using between
  have distinct : Function.Injective d.removed := by
    intro i j ij
    have same := integer_section_levels P bin (d.port i).2.2 (ij.symm ▸ (d.port j).2.2)
    exact Fin.ext (Nat.succ_inj.mp same)
  have terminal : head Q (advance ⟨h+1-1,by omega⟩) = q :=
    (advanceSpec _).2.2 (by simp)
  let p : IntegerBackbone Q (supp P f) r q (h+1) :=
    ⟨by omega,d.removed,(fun i => integer_section_retains P bin (d.port i).2.2),distinct,
      enter,advance,caps,small,et,eh,(fun i => (advanceSpec i).1),
      (fun i hi => (advanceSpec i).2.1 hi),terminal,
      return_path_avoids_all_sections P Q orient bin d.removed (fun i => (d.port i).2.2)⟩
  exact ⟨p,rfl,rfl⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.RayPorts.integerRoute
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerRoute.snoc
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerRoute.to_backbone
