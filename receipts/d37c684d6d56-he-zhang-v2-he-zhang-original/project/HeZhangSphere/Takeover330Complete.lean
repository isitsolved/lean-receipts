import HeZhangSphere.Parallel330AdjacentComplete
import HeZhangSphere.Branch330NoIntegerComplete
import HeZhangSphere.Takeover330CompleteLastCount
import HeZhangSphere.Takeover330CompletePure
import HeZhangSphere.Takeover330MixedOnlyBlackAnchor

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Seam
open scoped Classical

variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- A matched omission at the layer immediately below the saddle,
with the A peak outside the retained B shore. -/
def CompletePureIntegerOmission (P : Bipartition G) (r t : Face G)
    (A B C : List (List (Fin n))) : Prop :=
  ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
    (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
    (∀ j, 6*(j.val+1) < height P r (corner t) → ∃ b,
      Fan P r (tail d.orientation (p.path.removed j)) b) ∧
    (∀ j, 6*(j.val+1) = height P r (corner t) →
      tail d.orientation (p.path.removed j) = t) ∧
    p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
    (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
    s r = false ∧ s d.peaks.bPeak = true ∧
    s (tail d.orientation (p.path.removed i)) = true ∧
    s (head d.orientation (p.path.removed i)) = false ∧
    0 < i.val ∧
    PureIntegerLowCut p s i ∧
    6*(i.val+2) = height P r (corner t) ∧ s d.peaks.aPeak = false ∧
    charge P (fun q => decide (6*(i.val+1) < height P r (corner q) ∧ s q = true)) true ≤ -2 ∧
    (retainedOrdinarySaddleC P r t A B C s (i.val+1)).card ≤ 2 ∧
    (∃ (g : Face G) (F : CStarFrame P r g A B),
      g.val ∈ C ∧ height P r (corner g) = 6*(i.val+1) ∧ s g = true ∧
      F.aOut.other = tail d.orientation (p.path.removed i) ∧ faceHighCharge P s g.val ≤ 0)

/-- A matched omission of the mixed integer and fractional construction,
including the negative source rollback below the anchor. -/
def CompleteMixedOmission (P : Bipartition G) (r s : Face G) (w : Fin n)
    (A B C : List (List (Fin n))) : Prop :=
  ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
    (M : Perfect G) (d : Face G → Bool) (k : ℕ),
  c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
  EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
  level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
  ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
  F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
    (Branch222.combine (Branch600.initial P r) h z)) x ∧
  Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
  (∀ e, atVertex x e → load P F e = 1) ∧
  (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
  (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
  ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
  MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
  (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
  (∀ b, shoreCount d b A = shoreCount d b B ∧
    shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
  0 < k ∧
  ((k < level P r x ∧ height P r (corner s)/6 ≤ k ∧
    ∃ (a t : Face G) (b y : Fin n), Inward P r a t b y ∧ d a = d r ∧
      level P r b = k+1 ∧
      (∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧ selected P r e ∧ BondEdge d e) ∧
      let D : Face G → Bool := fun q => if q = a then !d r else d q
      MixedLevelCut f D (k : ℚ) ∧ Strict D (!D r) b ∧
      (∀ q : Face G, D q = !D r ↔ ∃ v ∈ q.val, Branch411.repairedHigh r f D k v = true) ∧
      charge P D (!D r) = -1 ∧
      boundaryLength (G := G) (highShore P r D k) ∈ ({6,9} : Finset ℕ) ∧
      ¬Strict D (!D r) (M.mate b)) ∨
    (k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1) ∨
    (level P r x < k ∧ k+1 = height P r (corner s)/6 ∧
      ∃ v ∈ s.val, v ∈ Branch411.ordinaryEars P r d k ∧ Strict d (!d r) v))

/-- The final mixed candidate, with the negative black roll-back at
the actual fractional anchor. -/
def CompleteBlackAnchorOmission (P : Bipartition G) (r s : Face G) (w : Fin n)
    (A B C : List (List (Fin n))) : Prop :=
  ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
    (M : Perfect G) (d : Face G → Bool) (k : ℕ),
  c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
  EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
  level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
  ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
  F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
    (Branch222.combine (Branch600.initial P r) h z)) x ∧
  Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
  (∀ e, atVertex x e → load P F e = 1) ∧
  (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
  (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
  ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
  MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
  (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
  (∀ b, shoreCount d b A = shoreCount d b B ∧
    shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
  0 < k ∧ k = level P r x ∧ height P r (corner s)/6 ≤ level P r x+1 ∧
  BlackAnchorRollback P r u x h z F d M

theorem CompleteBlackAnchorOmission.toMixedOmission
    {P : Bipartition G} {r s : Face G} {w : Fin n}
    (obstruction : CompleteBlackAnchorOmission P r s w A B C) :
    CompleteMixedOmission P r s w A B C := by
  obtain ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,anchor,band,_⟩ := obstruction
  exact ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    yes,no,ct,cf,cut,zero,internal,counts,pos,.inr (.inl ⟨anchor,band⟩)⟩

/-- The three quotas yield the exact budget or a negative rollback
at the actual fractional anchor of the mixed fold. -/
theorem exact_or_black_anchor_omission
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (P : Bipartition G) (r t : Face G) (v : Fin n),
        r.val ∈ A ∧ r.val.length = 4 ∧ ¬Disk.AdjacentSquares G ∧ 2 ≤ arity P r t ∧
        Critical P r (center v) ∧ CompleteBlackAnchorOmission P r t v A B C := by
  classical
  by_cases adj : Disk.AdjacentSquares G
  · exact .inl (adjacent_complete part ac bc cc qa qb qc adj)
  obtain ⟨P,r,ra,sq,_⟩ := point_source part ac bc cc qa qb qc
  by_cases hasSaddle : ∃ t, 2 ≤ arity P r t
  swap
  · exact .inl (no_integer_complete P r part ac bc cc qa qb qc ra sq
      (fun t => Nat.lt_of_not_ge fun ht => hasSaddle ⟨t,ht⟩))
  obtain ⟨t,saddle⟩ := hasSaddle
  by_cases frac : ∃ v, Critical P r (center v)
  · obtain ⟨v,critical⟩ := frac
    rcases mixed_forcing_or_black_anchor_rollback P r part ac bc cc qa qb qc ra sq adj
      saddle critical with done|cut
    · exact .inl done
    · exact .inr ⟨P,r,t,v,ra,sq,adj,saddle,critical,cut⟩
  exact .inl (pure_integer_complete P r part ac bc cc qa qb qc ra sq adj saddle
    (fun v critical => frac ⟨v,critical⟩))

/-- The exact budget or an actual matched omission from one of the two
remaining constructions, for the given face partition. -/
theorem exact_or_matched_omission
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (P : Bipartition G) (r t : Face G),
        r.val ∈ A ∧ r.val.length = 4 ∧ ¬Disk.AdjacentSquares G ∧ 2 ≤ arity P r t ∧
        ((∀ v, ¬Critical P r (center v)) ∧ CompletePureIntegerOmission P r t A B C ∨
          ∃ v, Critical P r (center v) ∧ CompleteMixedOmission P r t v A B C) := by
  rcases exact_or_black_anchor_omission part ac bc cc qa qb qc with
    done|⟨P,r,t,v,ra,sq,sep,saddle,critical,cut⟩
  · exact .inl done
  · exact .inr ⟨P,r,t,ra,sq,sep,saddle,.inr ⟨v,critical,cut.toMixedOmission⟩⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.exact_or_matched_omission

#print axioms HeZhang.FacialMap.Sphere.Branch330.exact_or_black_anchor_omission
