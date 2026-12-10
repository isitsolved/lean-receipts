import HeZhangSphere.Branch600Polygon
import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere
open Disk
variable {n : ℕ} {G : Map n} {m : ℕ} [NeZero m] {q : Face G}

/-- On an actual facial polygon, saturation of the rim by a perfect
matching is exactly alternation of its consecutive edges. -/
theorem matching_alternates_cycle (M : Perfect G) (K : Branch600.Polygon q m)
    (size : 2 < m) :
    alternating M q.val ↔ ∀ i : Fin m,
      (M.mate (K.v i) = K.v (i+1) ↔ M.mate (K.v (i+1)) ≠ K.v (i+1+1)) := by
  have apart (i : Fin m) : K.v i ≠ K.v (i+1+1) := by
    intro h
    have idx := K.verts h
    have two : ((1 : Fin m) + 1).val = 2 := by
      rw [Fin.val_add]
      change ((1 % m) + (1 % m)) % m = 2
      rw [Nat.mod_eq_of_lt (by omega : 1 < m),Nat.mod_eq_of_lt size]
    have used : (0 : Fin m) = (1:Fin m) + 1 := by
      apply add_left_cancel (a := i)
      simpa only [add_zero,add_assoc] using idx
    have val := congrArg Fin.val used
    rw [two] at val
    change 0 = 2 at val
    contradiction
  constructor
  · intro alt i
    have f := K.oriented i
    have g := K.oriented (i+1)
    constructor
    · intro ea eb
      have invol := M.invol (K.v i)
      rw [ea,eb] at invol
      exact apart i invol.symm
    · intro no
      have choose (h : Touch q.val (K.v (i+1)) (M.mate (K.v (i+1)))) : M.mate (K.v i) = K.v (i+1) := by
        have nx := (two_rim_options (Or.inr f) (Or.inl g) (apart i) h).resolve_right no
        have invol := M.invol (K.v (i+1))
        rwa [nx] at invol
      obtain ⟨d,hd,mt|mt⟩ := alt _ (dart_ends f).2
      · have de : d = (K.v (i+1),M.mate (K.v (i+1))) := Prod.ext mt.1 mt.2
        exact choose (Or.inl (de ▸ hd))
      · have de : d = (M.mate (K.v (i+1)),K.v (i+1)) := Prod.ext mt.2 mt.1
        exact choose (Or.inr (de ▸ hd))
  · intro al x xq
    obtain ⟨j,rfl⟩ := K.covers x xq
    obtain ⟨i,ij⟩ : ∃ i : Fin m, i+1 = j := ⟨j-1,sub_add_cancel _ _⟩
    rw [←ij]
    by_cases matchPrev : M.mate (K.v i) = K.v (i+1)
    · have iv := M.invol (K.v i)
      rw [matchPrev] at iv
      exact ⟨_,K.oriented i,Or.inr ⟨rfl,iv.symm⟩⟩
    · have next : M.mate (K.v (i+1)) = K.v (i+1+1) :=
        Classical.byContradiction (fun h => matchPrev ((al i).2 h))
      exact ⟨_,K.oriented (i+1),Or.inl ⟨rfl,next.symm⟩⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.matching_alternates_cycle
