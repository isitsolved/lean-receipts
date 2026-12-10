import HeZhangSphere.Branch330MixedEarly
import HeZhangSphere.Branch330MixedZero
import HeZhangSphere.Parallel330MixedUpper

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n}

/-- A failed mixed construction on separated squares has a positive
omitted band, outside both the established far-lower and upper regions.
The same actual matching and cut are retained for the two saddle orders. -/
theorem mixed_forcing_or_remaining_bands (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G} {v : Fin n}
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f g p F : Fin n → ℚ)
        (M : Perfect G) (s : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r t u f g p ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r v = level P r x ∧
      F = anchorPotential P (Branch222.combine (initial P r) f
        (Branch222.combine (initial P r) g p)) x ∧
      Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ a, occupancyQ P F a = 1 + (if a = c then 1 else 0)) ∧
      (∃ a, s a = true) ∧ (∃ a, s a = false) ∧
      ConnectedSide (fun a => s a = true) ∧ ConnectedSide (fun a => s a = false) ∧
      MixedLevelCut F s (k : ℚ) ∧ (∀ b, charge P s b = 0) ∧
      (∀ b w, Strict s b w → Strict s b (M.mate w)) ∧
      (∀ b, shoreCount s b A = shoreCount s b B ∧
        shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
      0 < k ∧ (k ≤ level P r x ∨ k < height P r (corner t)/6) ∧
      (level P r x ≤ k ∨ height P r (corner t)/6 ≤ k+1) := by
  classical
  obtain ⟨x,c,u,f,g,p,F,cm,cx,rep,ended,xl,vx,ur,eq,bin,cost,full,occ⟩ :=
    mixed_occupancy_recorded P r part ac bc cc qa qb qc ra sq integer fractional
  by_cases force : forcing G (primalEdges G (supp P F))
  · refine .inl ⟨_,(supp P F).nodup_toList.map (fun _ _ e => Subtype.ext (Subtype.ext e)),
      by simpa [primalEdges] using cost,?_,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  have nn (e : Edge G) : 0 ≤ load P F e := by rcases bin e with o|o <;> simp [o]
  obtain ⟨M,s,l,yes,no,ct,cf,bound,zero,internal⟩ := matched_level_bond P F nn force
  obtain ⟨a,sa⟩ := yes
  obtain ⟨b,sb⟩ := no
  obtain ⟨e,cross⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    have eq := dual_connected G s same a b
    simp [sa,sb] at eq
  obtain ⟨i,hi⟩ := rep.integer_values x (src G e)
  have li : l = (i : ℚ) := (bound e cross).1.symm.trans (eq ▸ hi)
  subst l
  have positiveBand {q : Face G} (qr : q ≠ r) : 0 < height P r (corner q)/6 := by
    obtain ⟨w,_,low⟩ := lower_incident_center P r qr
    have rem := height_mod P r (corner q)
    simp [phase] at rem
    omega
  have tr : t ≠ r := by rintro rfl; simp [arity,lows,below,root_height] at integer
  have nonnegative : 0 ≤ i := by
    by_contra hi
    have intNeg : i < 0 := by omega
    have rationalNeg : (i : ℚ) < 0 := by exact_mod_cast intNeg
    have below : (i : ℚ) < (height P r (corner u)/6 : ℕ) :=
      rationalNeg.trans_le (Nat.cast_nonneg _)
    have bd := ((rep.boundary_reductions (eq ▸ full) (eq ▸ bound)).1 below e cross).1
    let y := src G e
    obtain ⟨_,ray⟩ := rep.source
    have minF : (level P r y : ℚ) ≤ f y := by
      rcases ray.range P r y with h|h <;> unfold Branch411.initial at h <;> linarith
    have nonnegA : 0 ≤ g y := by
      by_cases low : level P r y = 0
      · rw [rep.aLow y (by rw [low]; exact positiveBand tr),initial,low]; norm_num
      have lower : (1 : ℚ) ≤ (level P r y : ℚ) := by exact_mod_cast (show 1 ≤ level P r y by omega)
      rcases rep.aBands.range P r y with h|h <;> unfold initial at h <;> linarith
    change Branch222.combine (initial P r) f g y = (i : ℚ) at bd
    simp only [Branch222.combine,initial] at bd
    linarith
  let k := i.toNat
  have ki : (k : ℤ) = i := Int.toNat_of_nonneg nonnegative
  have cut : MixedLevelCut F s (k : ℚ) := by
    rw [←ki,Int.cast_natCast] at bound
    exact bound
  have kpos : 0 < k := by
    apply Classical.byContradiction
    intro hp
    have empty : k = 0 := by omega
    rw [empty,Nat.cast_zero] at cut
    exact rep.no_zero_of_separation eq full sq separate tr ur ⟨a,sa⟩ ⟨b,sb⟩ cut
  have covered (a : Face G) : 0 < occupancyQ P F a := by
    rw [occ]
    split_ifs <;> norm_num
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,eq,a,b⟩
    exact no_three_seam part ac bc cc qa qb qc R eq ⟨a,b⟩
  have bounds := fun d => shore_counts P F c s (k : ℚ) cut occ part ac bc cc cm d
  refine .inr ⟨x,c,u,f,g,p,F,M,s,k,cm,cx,rep,ended,xl,vx,eq,bin,cost,full,occ,⟨a,sa⟩,⟨b,sb⟩,
    ct,cf,cut,zero,internal,bounds,kpos,?_,?_⟩
  · apply Classical.byContradiction
    intro high
    have flags := not_or.mp high
    exact mixed_bond_not_above_both P r sq integer fractional rep xl vx eq full covered
      ⟨a,sa⟩ ⟨b,sb⟩ cut (zero _) (by omega) (by omega) separate noThree
  · apply Classical.byContradiction
    intro low
    have flags := not_or.mp low
    let j := k-1
    have jk : j+1 = k := by dsimp [j]; omega
    have joinCut : Branch411.MissedLevel (G := G) F j s := by
      rw [←jk,Nat.cast_add,Nat.cast_one] at cut
      exact cut
    have far : ∃ g : Face G, s g = !s r := by
      cases co : s r
      · exact ⟨a,by simpa [co] using sa⟩
      · exact ⟨b,by simpa [co] using sb⟩
    have many := fractional_matched_shore_many P part ac bc cc M internal cut covered c
      bounds (!s r) far
    exact no_mixed_far_lower P r part ac bc cc qa qb qc ra sq separate integer fractional
      rep xl vx eq full covered (by omega) (by omega) joinCut ⟨a,sa⟩ ⟨b,sb⟩
      (zero _) many (bounds (!s r)).1

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_remaining_bands
