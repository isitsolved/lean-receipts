import HeZhangSphere.Takeover330MixedOldNine

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- On the separated mixed branch, an actual matched omission can
survive only at its black fractional anchor. -/
theorem mixed_forcing_or_black_anchor_rollback
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (separate : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
        (M : Perfect G) (d : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
        (Branch222.combine (Branch600.initial P r) h z)) x ∧
      Branch600.Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
      (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
      ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
      MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
      (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
      (∀ b, shoreCount d b A = shoreCount d b B ∧
        shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
      0 < k ∧
      k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1 ∧
      BlackAnchorRollback P r u x h z F d M := by
  rcases mixed_forcing_or_two_negative_rollbacks P r part ac bc cc qa qb qc ra sq separate saddle frac with
    done|⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,bands⟩
  · exact .inl done
  rcases bands with ⟨below,above,a,t,b,y,mv,aRoot,bk,hit,source,bPure,faces,neg,nine,exit,q,qh,qFar⟩|anchor
  · exact (.inl (False.elim (no_mixed_negative_regular_nine P r part ac bc cc qa qb qc ra sq
      rep saddle frac xl xu ur wb eq full occ cm pos above below cut (counts _).1 mv bk
      (by obtain ⟨e,atB,_,_,cross⟩ := hit; exact ⟨e,atB,cross⟩) aRoot qh
      ⟨source,faces,nine,qFar⟩)))
  · exact .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
      yes,no,ct,cf,cut,zero,internal,counts,pos,anchor⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_black_anchor_rollback
