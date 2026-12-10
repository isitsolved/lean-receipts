import HeZhangSphere.Branch222CommonBands
import HeZhangSphere.Branch222DoubleCut
import HeZhangSphere.Branch222DownwardCap

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch411
open Branch600 (initial occupancyQ flat_occupancy)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A positive outgoing repair controls the zero boundary whenever the
fractional junction is at least two original bands from the source. -/
theorem common_no_zero (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F)
    (sq : r.val.length = 4) (deep : 2 ≤ height P r (corner u)/6)
    {s : Face G → Bool} (hi : ∃ g, s g = true) (lo : ∃ g, s g = false) :
    ¬∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = 0 ∧ F (dst G e) = 0 := by
  intro cut
  obtain ⟨m,f,_,rep,_,_,new⟩ := common_band_boundary P r c proper ij data
  have flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = 0 ∧ f (dst G e) = 0 := by
    simpa using (new s 0 (by simpa using cut)).1 (by simpa using deep)
  have pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro eq
    subst m
    cases rep
    simp [root_height] at deep
  exact (rep.no_zero_cut P r pos sq s hi lo) flat

/-- A missed cut sufficiently below a common fractional saddle has the
same strict high shore as the actual outgoing repair. In a map without
a nontrivial three-edge seam, the old high boundary has six or nine edges. -/
theorem common_below_short (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F)
    (sq : r.val.length = 4) (unit : ∀ g, occupancyQ P F g = 1)
    {s : Face G → Bool} {k : ℕ} (below : k+3 ≤ height P r (corner u)/6)
    (cut : MissedLevel (G := G) F k s) (zero : charge P s (!s r) = 0)
    (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) :
    ∃ (m : ℕ) (f : Fin n → ℚ), Repaired P r m u f ∧ MissedLevel (G := G) f k s ∧
      (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (k+1) v = true) ∧
      (boundaryLength (G := G) (highShore P r s (k+1)) = 6 ∨
        boundaryLength (G := G) (highShore P r s (k+1)) = 9) := by
  classical
  obtain ⟨m,f,H,rep,bands,_,_,lower,upper,center⟩ := data.potentials
  let d := height P r (corner u)/6
  have eqOrHigh (v) : F v = f v ∨ (k : ℚ)+1 < F v ∧ (k : ℚ)+1 < f v := by
    by_cases low : level P r v < d
    · exact Or.inl (lower v low)
    have base : d ≤ level P r v := Nat.le_of_not_gt low
    have below' : (k : ℚ)+3 ≤ d := by exact_mod_cast below
    have base' : (d : ℚ) ≤ level P r v := by exact_mod_cast base
    have fv := (rep.invariants P r).2.1 v base
    have hiF : (k : ℚ)+1 < f v := by rw [fv,Branch411.initial]; linarith
    refine Or.inr ⟨?_,hiF⟩
    rcases eq_or_lt_of_le base with mid|up
    · have h := (center v mid.symm).1
      change (d : ℚ)-1 ≤ F v at h
      linarith
    rw [upper v up]
    rcases bands.range P r c proper ij v with old|new <;> unfold Branch600.initial at * <;> linarith
  have flatF {v} (hv : F v = (k : ℚ)+1) : f v = (k : ℚ)+1 := by
    rcases eqOrHigh v with same|high
    · exact same.symm.trans hv
    · linarith [high.1]
  have bd : MissedLevel (G := G) f k s := fun e diff => ⟨flatF (cut e diff).1,flatF (cut e diff).2⟩
  let R := repairedHigh r f s (k+1)
  let mask (v : Fin n) : ℕ := if f v = (k : ℚ)+1 then 1 else 0
  have bdMask : BoundaryAt s mask 1 := fun e diff => by simp [mask,(bd e diff).1,(bd e diff).2]
  have faces (g : Face G) : s g = !s r ↔ ∃ v ∈ g.val, R v = true := by
    refine ⟨fun opposite => ?_,fun ⟨v,vg,high⟩ => (of_decide_eq_true high).2 g vg⟩
    by_contra missing
    have fixed (v : Fin n) (vg : v ∈ g.val) : f v = (k : ℚ)+1 := by
      apply le_antisymm
      · apply le_of_not_gt
        intro gt
        have nm : mask v ≠ 1 := by simp [mask,gt.ne']
        have strict := strict_off_level bdMask nm vg
        exact missing ⟨v,vg,decide_eq_true ⟨by simpa using gt,opposite ▸ strict⟩⟩
      · apply le_of_not_gt
        intro small
        have clash := (rep.low_shore P r k s bd v small g vg).symm.trans opposite
        cases b : s r <;> simp [b] at clash
    have fEqual (v : Fin n) (vg : v ∈ g.val) : F v = (k+1 : ℕ) := by
      have h := fixed v vg
      rcases eqOrHigh v with same|high
      · simpa using same.trans h
      · linarith [high.2]
    have imposs := flat_occupancy P g F (k+1 : ℕ) fEqual
    rw [unit] at imposs
    norm_num at imposs
  obtain ⟨big,other,lb⟩ := high_shores P r sq hi lo zero faces
  have perimeter := rep.perimeter P r s (k+1) (by intro e diff; simpa using bd e diff)
  have same : boundaryLength (G := G) R = boundaryLength (G := G) (highShore P r s (k+1)) := perimeter.1
  have three : boundaryLength (G := G) R ≠ 3 := fun eq => noThree ⟨R,eq,big,other⟩
  have ub := rep.width_nine P r k s sq bd zero
  have div := perimeter.2
  rw [←same] at ub
  obtain ⟨a,h⟩ := div
  change (boundaryLength (G := G) R : ℤ) = 3*a at h
  have short : boundaryLength (G := G) R = 6 ∨ boundaryLength (G := G) R = 9 := by omega
  exact ⟨m,f,rep,bd,faces,by simpa [same] using short⟩

theorem common_below_exception (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F)
    (sq : r.val.length = 4) (unit : ∀ g, occupancyQ P F g = 1) (separated : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} {k : ℕ} (below : k+3 ≤ height P r (corner u)/6)
    (cut : MissedLevel (G := G) F k s) (zero : charge P s (!s r) = 0)
    (hi : ∃ g, s g = true) (lo : ∃ g, s g = false) (many : 2 ≤ Branch330.shoreCount s (!s r) A)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) :
    ∃ (m : ℕ) (f : Fin n → ℚ) (p q : Face G) (b w : Fin n),
      Repaired P r m u f ∧ MissedLevel (G := G) f k s ∧ Fan P r p b ∧ Arrival P r p b q w ∧
      s q = !s r ∧ height P r (corner q) = 6*(k+1) ∧
      (∀ g : Face G, height P r (corner g) ≤ 6*(k+1) → g ≠ q → s g = s r) ∧
      (boundaryLength (G := G) (highShore P r s (k+1)) = 6 ∨
        boundaryLength (G := G) (highShore P r s (k+1)) = 9) := by
  obtain ⟨m,f,rep,bd,faces,short⟩ := common_below_short P r c proper ij data sq unit below cut zero hi lo noThree
  have opp : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
  rcases rep.low_exception P r k s bd with regular|⟨p,q,b,w,fan,arrival,qHeight,_,_,rest⟩
  · exact False.elim (no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep bd faces opp zero many regular)
  have side : s q = !s r := by
    by_contra bad
    have qr : s q = s r := by cases r' : s r <;> cases q' : s q <;> simp_all
    have normal (g : Face G) (lo : height P r (corner g) ≤ 6*(k+1)) : s g = s r := by
      by_cases eq : g = q
      · exact eq ▸ qr
      · exact rest g lo eq
    exact no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep bd faces opp zero many normal
  exact ⟨m,f,p,q,b,w,rep,bd,fan,arrival,side,qHeight,rest,short⟩

#print axioms common_below_short
#print axioms common_no_zero
#print axioms common_below_exception
end HeZhang.FacialMap.Sphere.Branch222
