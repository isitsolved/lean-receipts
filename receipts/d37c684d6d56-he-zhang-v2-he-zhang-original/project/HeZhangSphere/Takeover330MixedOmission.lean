import HeZhangSphere.Takeover330MixedFirstGate
import HeZhangSphere.Takeover330MixedRecordedStop

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Construct the mixed forcing candidate and keep the same matching
and level bond in the omission case. At a first lowered black tip
crossing, the negative rollback is available for that specific bond. -/
theorem mixed_forcing_or_matched_first_gate_rollback
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f h z F : Fin n → ℚ)
        (M : Perfect G) (d : Face G → Bool) (k : ℤ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r s u f h z ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r w = level P r x ∧ u ≠ r ∧ x ∈ u.val ∧
      ((P.part x = true ∧ WhiteAnchorLowPair P r x) ∨ ∃ z d, TwoThirds P r u x z d) ∧
      F = anchorPotential P (Branch222.combine (initial P r) f
        (Branch222.combine (initial P r) h z)) x ∧
      Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
      (∃ a, d a = true) ∧ (∃ a, d a = false) ∧
      ConnectedSide (fun a => d a = true) ∧ ConnectedSide (fun a => d a = false) ∧
      MixedLevelCut F d k ∧ (∀ b, charge P d b = 0) ∧
      (∀ b v, Strict d b v → Strict d b (M.mate v)) ∧
      (∀ b, shoreCount d b A = shoreCount d b B ∧
        shoreCount d b A = shoreCount d b C + (if d c = b then 1 else 0)) ∧
      ∀ (j : ℕ) (b : Fin n), k = j → 0 < j → j+1 = height P r (corner s)/6 →
        j < level P r x → P.part b = false → level P r b = j+1 →
        h b ≠ initial P r b → (∃ e : Edge G, atVertex b e ∧ BondEdge d e) →
        FirstBlackGateRollback P r s u f h M d j b ∧ Disk.AdjacentSquares G := by
  classical
  obtain ⟨x,c,u,f,h,z,F,cm,xc,rep,ended,xl,wb,ur,uRegular,xu,stop,geometry,eq,bin,cost,full,occ⟩ :=
    mixed_occupancy_recorded_stop P r part ac bc cc qa qb qc ra sq saddle frac
  by_cases force : forcing G (primalEdges G (supp P F))
  · left
    refine ⟨_,(supp P F).nodup_toList.map (fun _ _ e => Subtype.ext (Subtype.ext e)),
      by simpa [primalEdges] using cost,?_,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  have nn (e : Edge G) : 0 ≤ load P F e := by rcases bin e with o|o <;> simp [o]
  obtain ⟨M,d,l,yes,no,ct,cf,bd,zero,internal⟩ := matched_level_bond P F nn force
  obtain ⟨a,da⟩ := yes
  obtain ⟨b,db⟩ := no
  obtain ⟨e,cross⟩ : ∃ e : Edge G, d (left G e) ≠ d (right G e) := by
    by_contra! same
    have sides := dual_connected G d same a b
    simp [da,db] at sides
  obtain ⟨k,hk⟩ := rep.integer_values x (src G e)
  have lk : l = (k : ℚ) := (bd e cross).1.symm.trans (eq ▸ hk)
  subst l
  refine .inr ⟨x,c,u,f,h,z,F,M,d,k,cm,xc,rep,ended,xl,wb,ur,xu,geometry,eq,bin,cost,full,occ,
    ⟨a,da⟩,⟨b,db⟩,ct,cf,bd,zero,internal,
    fun b => shore_counts P F c d k bd occ part ac bc cc cm b,?_⟩
  intro j v kj pos before below black band moved hit
  have cut : MixedLevelCut F d (j : ℚ) := by simpa only [MixedLevelCut,kj,Int.cast_natCast] using bd
  have proper := classColor_proper part ac bc cc
  have rootColor : classColor A B s = classColor A B r := saddle_root_color P r _ proper saddle
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have cA : c.val ∉ A := fun h => nd.2.2 _ (List.mem_append_left _ h) _ cm rfl
  have cB : c.val ∉ B := fun h => nd.2.2 _ (List.mem_append_right _ h) _ cm rfl
  have different : classColor A B c ≠ classColor A B r := by
    have ne : (2 : ZMod 3) ≠ 0 := by decide
    simpa [classColor,ra,cA,cB] using ne
  have atS : occupancyQ P F s = 1 := by
    have sc : s ≠ c := fun same => different (same ▸ rootColor)
    rw [occ,if_neg sc,add_zero]
  exact mixed_first_black_gate_negative_rollback P r part ac bc cc qa qb qc ra sq rep saddle frac
    stop uRegular ur different atS xl xu eq full occ pos before below cut ⟨a,da⟩ ⟨b,db⟩
    (zero _) M internal black band moved hit

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_matched_first_gate_rollback
