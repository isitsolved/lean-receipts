import HeZhangSphere.Branch411DoubleTop
import HeZhangSphere.Branch411NineStart

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- The structural upper bound for the ordered square allocation
`(4,1,1)`. The inputs are the actual three face classes of the map. -/
theorem complete : cfSize G (2*A.length+B.length) := by
  classical
  by_contra failure
  obtain ⟨separate,P,r,t,z,w,ra,sq,saddle,zw,wa,wb,noLanding,_⟩ :=
    failure_requires_nine part ac bc cc qa qb qc failure
  have run {v : Fin n} (wedge : LowWedge P r t v) (safe : DoubleTopSafe P r t v) : False := by
    obtain ⟨_,_,_,k,p,u,arm,arrival,_⟩ := saddle_wedge_on_terminal_arm P r saddle wedge
    obtain ⟨old,pre⟩ := repair_arm P r arm
    let f := rhombusPotential old u v
    have rep : Repaired P r (k+1) t f := pre.extend (arm.fan P r) arrival
    obtain ⟨_,x,_,_,_,_,profile,budget,seam⟩ :=
      chosen_double_candidate part ac bc cc qa qb qc P r ra sq separate rep saddle wa wb zw noLanding
    let U := support P (anchorPotential P f x)
    have miss : ¬forcing G (primalEdges G U) := by
      intro forcing
      exact failure ⟨primalEdges G U,U.nodup_toList.map (fun _ _ eq => Subtype.ext (Subtype.ext eq)),
        by simpa [primalEdges,U] using budget,fun e he => by
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
          exact ⟨q.property,adjacent G q.val⟩,forcing⟩
    obtain ⟨s,j,cut,lower,nine,_,_,_,_,_,_,charge⟩ := seam miss
    have unit (g) : occupancyQ P f g ≤ 1 := by
      rw [profile]
      split <;> norm_num
    by_cases top : height P r (corner t) = 6*(j+2)
    · exact safe pre (arm.fan P r) arrival unit cut top (charge _) nine
    · have mod := height_mod P r (corner t)
      simp [phase] at mod
      have belowTop : 6*(j+2) < height P r (corner t) := by omega
      exact doubleCut_no_lower_nine P r part ac bc cc ra sq separate rep saddle wa wb zw unit cut belowTop
        (charge _) nine
  rcases doubleTop_safe_ray P r part ac bc cc qa qb qc ra sq separate saddle wa wb zw noLanding with safe|safe
  · exact run wa safe
  · exact run wb safe

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.complete
