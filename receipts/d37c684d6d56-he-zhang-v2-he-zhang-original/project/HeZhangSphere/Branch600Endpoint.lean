import HeZhangSphere.Branch600Seam

namespace HeZhang.FacialMap.Sphere.Branch600
open Fold
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

/-- Unconditional construction for the actual input classes, including the
exact form of any residual obstruction to complete forcing. -/
theorem support_or_six (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0) :
    ∃ (P : Bipartition G) (r p : Face G) (f : Fin n → ℚ) (x y : Fin n),
      r.val ∈ A ∧ r.val.length = 4 ∧ p.val ∈ A ∧ Anchored P r p f x y ∧
      let F := anchoredPotential P f x y
      let U := supp P F
      U.card = 2*A.length+B.length ∧ (∀ g, 1 ≤ occupancyQ P F g) ∧
      (¬forcing G (primalEdges G U) → ∃ s k, BalancedLevel P r s f x y k ∧
        let R := highPart (corrected P r f) s (!s r) k
        boundaryLength (G := G) R = 6 ∧ largeShore R ∧ largeShore (fun v => !R v) ∧
        ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) := by
  obtain ⟨P,r,p,f,x,y,ra,sq,pa,a,cost⟩ := anchored_support part ac bc cc qa qb qc
  refine ⟨P,r,p,f,x,y,ra,sq,pa,a,cost,a.covered P r,fun fail => ?_⟩
  obtain ⟨s,k,level⟩ := a.failure_level P r fail
  obtain ⟨six,high,low⟩ := a.exact_six P r part ac bc cc qa qb qc sq level
  exact ⟨s,k,level,six,high,low,a.shore_faces P r level⟩

/-- The quota alone produces the requested complete forcing size or a
nontrivial bicolored four-edge seam in the supplied map. -/
theorem forcing_or_bicolored_four (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0) :
    cfSize G (2*A.length+B.length) ∨ ∃ S, FourSeam G A S := by
  classical
  obtain ⟨P,r,p,f,x,y,ra,sq,_,a,size⟩ := anchored_support part ac bc cc qa qb qc
  let U := supp P (anchoredPotential P f x y)
  by_cases good : forcing G (primalEdges G U)
  · left
    exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges,U] using size,fun e he => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        exact ⟨v.property,adjacent G v.val⟩,good⟩
  · obtain ⟨s,k,h⟩ := a.failure_level P r good
    exact Or.inr ⟨_,seal_forces_four P r part ac bc cc qa qb qc ra sq a h⟩

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.support_or_six
#print axioms HeZhang.FacialMap.Sphere.Branch600.forcing_or_bicolored_four
