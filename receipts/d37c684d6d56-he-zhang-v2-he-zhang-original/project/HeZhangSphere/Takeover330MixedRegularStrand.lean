import HeZhangSphere.Takeover330MixedAnchorBlack

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222 Seam

open private proper_color_eq_iff repaired_color from HeZhangSphere.Branch330MixedRecorded
open private inward_occupancy_of_other_color from HeZhangSphere.Branch330MixedRecordedChain

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A recorded step of the A arm continues to an integer peak as
long as the anchored occupancy remains one at regular A faces. -/
theorem MixedRepairs.regular_strand_after_move {s u extra t saddleFace : Face G}
    {f h z F : Fin n → ℚ} (rep : MixedRepairs P r saddleFace u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (extraDifferent : c extra ≠ c r) {x b w : Fin n}
    (xu : x ∈ u.val) (sRoot : c s = c r)
    (mv : Inward P r s t b w) {j : ℕ} (bj : level P r b = j)
    (values : ∀ v, level P r v = j → h v = initial P r v -
      (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0)) :
    ∃ p : Face G, Strand P r t (corner p) := by
  classical
  obtain ⟨d,a,l,pd,al,aUses,bUses⟩ := rep.armColors
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have changed : h b ≠ initial P r b := by
    have atB := values b bj
    simp [bw] at atB
    intro eq
    linarith
  have ds : d s = a := color_exclusive P r d pd
    ⟨s,t,b,w,mv,rfl,.inl rfl⟩ (aUses b changed)
  have ref := undirected (dartOf G mv.across)
  obtain ⟨_,ray⟩ := rep.source
  have uRoot := repaired_color P r c proper ray
  apply InwardBands.strand_after_move P r rep.aBands c proper (c r) _ mv bj sRoot values
  intro q cq reg
  have qr : q ≠ r := fun e => by simp [e,arity,lows,below,root_height] at reg
  have qExtra : q ≠ extra := fun e => extraDifferent (e ▸ cq)
  have atX : x ∈ q.val ↔ q = u := by
    constructor
    · intro xq
      exact around_distinct G c proper xq xu (cq.trans uRoot.symm)
    · rintro rfl
      exact xu
  have dq : d q ≠ l := by
    have eq := (proper_color_eq_iff P c d proper pd ref q s).mp (cq.trans sRoot.symm)
    exact fun e => al (ds.symm.trans (eq.symm.trans e))
  have zOcc := inward_occupancy_of_other_color P r rep.bBands d pd l bUses dq reg
  have fOcc := repaired_occupancy P r ray q
  have FOcc := occ q
  rw [join,anchor_occupancy,Branch222.combine_occupancy,Branch222.combine_occupancy,
    initial_occ P r,if_neg qExtra,zOcc,fOcc,reg,if_neg qr] at FOcc
  simp only [atX] at FOcc
  split_ifs at FOcc <;> norm_num at FOcc <;> linarith

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.regular_strand_after_move
