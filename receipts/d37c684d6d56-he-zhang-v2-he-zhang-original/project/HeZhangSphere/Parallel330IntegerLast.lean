import HeZhangSphere.Parallel330IntegerCuts
import HeZhangSphere.Parallel330IntegerBelt
import HeZhangSphere.Parallel330IntegerZero

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- In the last pre-saddle band, a split first move makes both old low
ears mixed. Otherwise the cut is an original level cut and the repaired
A peak stays on the saddle's shore, above the only possible short cap. -/
theorem integer_inward_no_occupied_last_cut
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t a q d : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    (aA : a.val ∈ A) (tall : height P r (corner t) < height P r (corner a))
    (strand : Strand P r t (corner a))
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    {b w : Fin n} (mv : Inward P r t d b w)
    {s : Face G → Bool} {k : ℕ} (atLast : k+1 = height P r (corner t)/6) (pos : 0 < k)
    (values : ∀ v, level P r v = k+1 →
      f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    (qr : q ≠ r) (peak : arity P r q = 0)
    (positive : ∀ g, g ≠ q → s g = !s r → 0 < occupancyQ P f g)
    (nonpeak : ∃ g, g ≠ q ∧ s g = !s r) : False := by
  classical
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have lb : level P r b = k+1 := (mv.band P r).1.trans atLast.symm
  by_cases split : s t ≠ s d
  · have ears := double_integer_belt_no_ears_of_split P r mv sq saddle xy wx wy lb values cut split
    exact integer_inward_no_occupied_cut_without_ears P r part ac bc cc qa qb qc sq bands bin fixedZero
      ears cut zero qr peak positive nonpeak
  have old := (inward_belt_original_iff P r mv bands lb values cut).mpr (Classical.not_not.mp split)
  obtain ⟨g,gq,far⟩ := nonpeak
  obtain ⟨v,vg,strict,ne⟩ := occupied_strict P cut g (positive g gq far)
  have hv : (k : ℚ) < f v := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have bad := (bands.low_shore P r cut v lt g vg).symm.trans far
      cases h : s r <;> simp [h] at bad
    · exact gt
  have hvOld : k < level P r v := by
    have bound : f v ≤ (level P r v : ℚ) := by
      rcases bands.range P r v with e|e <;> unfold initial at e <;> linarith
    exact_mod_cast hv.trans_le bound
  have ht := height_mod P r (corner t)
  simp [phase] at ht
  have tFar := double_integer_saddle_on_old_high_shore P r sq saddle xy wx wy
    (by omega) old zero ⟨v,decide_eq_true ⟨hvOld,far ▸ strict⟩⟩
  have aFar := (inward_strand_same_side P r strand old (by omega)).symm.trans tFar
  obtain ⟨i,j,ij,xi,xj⟩ := two_neighbors (List.mem_toFinset.mp t.property) wx.1
  have fromWedge {z} (xz : Touch t.val x z) : highShore P r s k z = true := by
    have zt := (touch_ends xz).2
    have zHi := wx.2.2.2 z xz
    have lev : k < level P r z := by unfold level; omega
    exact decide_eq_true ⟨lev,tFar ▸ strict_off_level old lev.ne' zt⟩
  obtain ⟨u,ua⟩ := List.exists_mem_of_length_pos (l := a.val)
    (by have len := (G.facial _ (List.mem_toFinset.mp a.property)).2; omega)
  have uHi : k < level P r u := by
    have rad := height_of_radius P r ua
    have ha := height_mod P r (corner a)
    cases h : P.part u <;> simp [phase,h] at rad ha <;> unfold level <;> omega
  let col := classColor (G := G) A B
  have color : col a = col r := by simp [col,classColor,aA,ra]
  exact Disk.no_balanced_original_level_of_tall_face P r sq old zero pos separate
    (no_three_of_330 part ac bc cc qa qb qc)
    ⟨i,j,fromWedge xi,fromWedge xj,ij⟩ col (classColor_proper part ac bc cc)
    color (by omega) ⟨u,ua,decide_eq_true ⟨uHi,aFar ▸ strict_off_level old uHi.ne' ua⟩⟩

/-- Endpoint classification for any balanced bond closed on the repair.
This applies after recovering closure of removed arcs from a directed path. -/
theorem integer_banded_closed_bond_cases
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t q a : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    (qr : q ≠ r) (peak : arity P r q = 0)
    (aA : a.val ∈ A) (tall : height P r (corner t) < height P r (corner a))
    (strand : Strand P r t (corner a))
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    (first : ∃ d b w, Inward P r t d b w ∧
      ∀ v, level P r v = height P r (corner t)/6 →
        f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (occ : ∀ g, occupancyQ P f g = if g = r ∨ g = q then 0 else 1)
    (s : Face G → Bool) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (closed : ∀ e ∈ supp P f, s (tail P e) = true → s (head P e) = true)
    (zero : charge P s (!s r) = 0) :
    ∃ k : ℕ,
      (∀ e : Edge G, BondEdge s e → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
      (k = 0 ∧ (∀ e : Edge G, BondEdge s e → r ∈ sides e) ∨
        ∀ g, s g = !s r ↔ g = q) := by
  classical
  obtain ⟨d,b,w,mv,values⟩ := first
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have saddleAboveFirst := double_integer_after_first P r sq separate
    (no_three_of_330 part ac bc cc qa qb qc) saddle xy wx wy
  have mod := height_mod P r (corner t)
  simp [phase] at mod
  have fixedZero (v) (v0 : level P r v = 0) : f v = 0 := by
    rw [fixed v (by omega),initial,v0]
    norm_num
  obtain ⟨k,cut⟩ := inward_closed_bond_level P r bands bin fixedZero s yes no ct cf closed
  refine ⟨k,cut,?_⟩
  by_cases isZero : k = 0
  · subst k
    have old := integer_inward_boundary_below P r bands fixed (by omega : 0+1 < height P r (corner t)/6) cut
    exact Or.inl ⟨rfl,fun _ cross => integer_zero_crossing_root P r sq separate old cross⟩
  right
  by_cases nonpeak : ∃ g, g ≠ q ∧ s g = !s r
  · have positive (g : Face G) (gq : g ≠ q) (far : s g = !s r) :
        0 < occupancyQ P f g := by
      have gr : g ≠ r := by
        intro eq
        subst g
        cases h : s r <;> simp [h] at far
      simp [occ,gr,gq]
    have earlier := integer_inward_cut_candidates P r part ac bc cc qa qb qc ra sq separate
      saddle none bands bin fixed cut zero qr peak occ nonpeak
    obtain ⟨atLast,_,_,_,_⟩ := earlier.resolve_left isZero
    exact False.elim (integer_inward_no_occupied_last_cut P r part ac bc cc qa qb qc ra sq separate saddle none
      aA tall strand bands bin fixedZero mv atLast (by omega)
      (fun v hv => values v (hv.trans atLast)) cut zero qr peak positive nonpeak)
  · have eqOfFar {g} (far : s g = !s r) : g = q :=
      Classical.byContradiction (fun ne => nonpeak ⟨g,ne,far⟩)
    have existsFar : ∃ g, s g = !s r := by cases h : s r <;> simp [h,yes,no]
    obtain ⟨g,sg⟩ := existsFar
    have qFar : s q = !s r := (eqOfFar sg) ▸ sg
    exact fun z => ⟨eqOfFar,fun eq => eq.symm ▸ qFar⟩

/-- A single repaired potential works for every enlargement of its
support. A level-zero missed bond uses only edges of the root. Any
other missed bond isolates the remaining B vacancy away from the root. -/
theorem integer_only_endpoint_obstructions
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    ∃ (q : Face G) (f : Fin n → ℚ), q.val ∈ B ∧ q ≠ r ∧ arity P r q = 0 ∧
      Binary P f ∧ (supp P f).card + 3 = 2*A.length+B.length ∧
      ∀ (U : Finset (Edge G)), supp P f ⊆ U → ¬forcing G (primalEdges G U) →
        ∃ (M : Perfect G) (s : Face G → Bool) (k : ℕ),
          (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
          ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
          (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧
          (∀ e : Edge G, s (left G e) ≠ s (right G e) →
            f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
          (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
          (k = 0 ∧ (∀ e : Edge G, BondEdge s e → r ∈ sides e) ∨
            ∀ g, s g = !s r ↔ g = q) := by
  classical
  obtain ⟨q,a,f,qB,qr,peak,aA,tall,bin,cost,fixed,bands,_,strand,first,occ⟩ :=
    integer_only_banded_occupancy P r part ac bc cc qa qb qc ra sq saddle none
  refine ⟨q,f,qB,qr,peak,bin,cost,fun U contains failure => ?_⟩
  obtain ⟨M,s,yes,no,ct,cf,close,zero,internal⟩ := matched_bond_of_not_forcing P _ failure
  have closed (e : Edge G) (he : e ∈ U) : s (tail P e) = true → s (head P e) = true :=
    close e ((primalEdges_mem G).mpr he)
  obtain ⟨k,cut,ends⟩ := integer_banded_closed_bond_cases P r part ac bc cc qa qb qc ra sq separate
    saddle none qr peak aA tall strand bands bin fixed first occ s yes no ct cf
    (fun e he => closed e (contains he)) (zero _)
  exact ⟨M,s,k,yes,no,ct,cf,closed,cut,zero,internal,ends⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_no_occupied_last_cut

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_only_endpoint_obstructions

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_banded_closed_bond_cases
