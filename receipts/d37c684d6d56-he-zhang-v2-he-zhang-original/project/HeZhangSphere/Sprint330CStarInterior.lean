import HeZhangSphere.Sprint330CStarCutCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- If a C hexagon on the sliced layer has negative charge, balance
excludes any C hexagon immediately above it with both drop neighbors
on the low side. -/
theorem LayerLinks.no_level_negative_with_upper_cstar_two_low
    {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ i (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (t : ℕ)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (zero : charge P (path.suffix t) true = 0)
    {g c : Face G} (gC : g.val ∈ C) (cC : c.val ∈ C)
    (gLevel : height P r (corner g) = 6*(j.val+1))
    (cLevel : height P r (corner c) = 6*(j.val+1+1))
    (gNeg : faceHighCharge P (path.suffix t) g.val < 0)
    (J : CStarFrame P r c A B)
    (aLow : path.suffix t J.aDrop.other = false)
    (bLow : path.suffix t J.bDrop.other = false) : False := by
  have H := J.heights part ac bc cc qa qb qc ra sq free
  have above (f) (hi : 6*(j.val+1) < height P r (corner f)) := (cut f).mpr (.inl hi)
  have below (f) (lo : height P r (corner f) < 6*(j.val+1)) : path.suffix t f = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases (cut f).mp yes with hi|⟨fm,_⟩
    · omega
    · have eq := (d.opened j).complete f |>.mp fm
      omega
  have cNeg := J.charge_above_cutoff_of_two_low H part (path.suffix t) (j.val+1)
    above below cLevel aLow bLow
  have ne : g ≠ c := by
    intro eq
    rw [eq] at gLevel
    omega
  exact d.no_two_negative_cstars_of_balanced path orient rank j t portA portB rem
    part ac bc cc qa qb qc ra sq free cut zero gC cC ne gNeg (by omega)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.no_level_negative_with_upper_cstar_two_low
