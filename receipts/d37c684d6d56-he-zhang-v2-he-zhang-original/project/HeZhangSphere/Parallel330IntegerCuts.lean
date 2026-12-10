import HeZhangSphere.Parallel330IntegerBands
import HeZhangSphere.Parallel330IntegerEars
import HeZhangSphere.Parallel330IntegerSmall
import HeZhangSphere.Branch330MatchedBond

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem integer_inward_no_occupied_cut_without_ears
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (sq : r.val.length = 4)
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    {s : Face G → Bool} {k : ℕ} (ears : Branch411.ordinaryEars P r s k = ∅)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    {q : Face G} (qr : q ≠ r) (peak : arity P r q = 0)
    (positive : ∀ g, g ≠ q → s g = !s r → 0 < occupancyQ P f g)
    (nonpeak : ∃ g, g ≠ q ∧ s g = !s r) : False := by
  classical
  obtain ⟨p,eq,_,wide,_⟩ := bands.width P r bin fixedZero cut zero
  rw [ears,Finset.card_empty] at wide
  let R := highPart p s (!s r) k
  have high : largeShore R :=
    inward_large_of_no_ears_of_nonpeak P r bands bin cut p eq ears zero qr peak positive nonpeak
  have off {v} (vr : v ∈ r.val) : R v = false := by
    cases h : R v
    · rfl
    · have bad := (of_decide_eq_true h).2 r vr
      cases sr : s r <;> simp [sr] at bad
  obtain ⟨u,ur⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨v,w,vw,tv,tw⟩ := two_neighbors (List.mem_toFinset.mp r.property) ur
  have rv := off (touch_ends tv).2
  have rw' := off (touch_ends tw).2
  obtain ⟨a,b,ra',rb,ab⟩ := high
  have lo := at_least_three_crossings (G := G) R ⟨a,ra'⟩ ⟨v,rv⟩
  have width : boundaryLength (G := G) R = 3 := by
    change boundaryLength (G := G) R ≤ 3 at wide
    omega
  exact no_three_of_330 part ac bc cc qa qb qc
    ⟨R,width,⟨a,b,ra',rb,ab⟩,⟨v,w,by simp [rv],by simp [rw'],vw⟩⟩

theorem integer_inward_no_occupied_upper_cut
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    {s : Face G → Bool} {k : ℕ} (above : height P r (corner t) ≤ 6*k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    {q : Face G} (qr : q ≠ r) (peak : arity P r q = 0)
    (positive : ∀ g, g ≠ q → s g = !s r → 0 < occupancyQ P f g)
    (nonpeak : ∃ g, g ≠ q ∧ s g = !s r) : False := by
  obtain ⟨x,y,xy,wx,wy,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  exact integer_inward_no_occupied_cut_without_ears P r part ac bc cc qa qb qc sq bands bin fixedZero
    (double_integer_ordinary_ears_empty P r sq saddle xy wx wy s above) cut zero qr peak positive nonpeak

/-- For the integer-only repair, a balanced missed level with a nonpeak
face opposite the root is either zero or the last layer before the
saddle. At that last layer its high boundary is divisible by three and
at most nine. -/
theorem integer_inward_cut_candidates
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0)
    {q : Face G} (qr : q ≠ r) (peak : arity P r q = 0)
    (occ : ∀ g, occupancyQ P f g = if g = r ∨ g = q then 0 else 1)
    (nonpeak : ∃ g, g ≠ q ∧ s g = !s r) :
    k = 0 ∨ k+1 = height P r (corner t)/6 ∧
      ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = f v) ∧
        3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
        boundaryLength (G := G) (highPart p s (!s r) k) ≤ 9 := by
  classical
  by_cases hz : k = 0
  · exact Or.inl hz
  have pos : 0 < k := Nat.pos_of_ne_zero hz
  have positive (g : Face G) (gq : g ≠ q) (far : s g = !s r) : 0 < occupancyQ P f g := by
    have gr : g ≠ r := by
      intro e
      subst g
      cases h : s r <;> simp [h] at far
    simp [occ,gr,gq]
  obtain ⟨g,gq,far⟩ := nonpeak
  have afterLow : height P r (corner t)/6 ≤ k+1 := by
    by_contra! before
    exact integer_inward_no_occupied_low_cut P r part ac bc cc qa qb qc ra sq separate
      saddle none bands fixed before pos cut zero far (positive g gq far)
  have heightPos : 0 < height P r (corner t)/6 := by
    obtain ⟨v,_,_,w,_,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have low := w.2.2.1
    have mod := height_mod P r (corner t)
    simp [phase] at mod
    omega
  have fixedZero (v) (v0 : level P r v = 0) : f v = 0 := by
    rw [fixed v (by omega),initial,v0]
    norm_num
  have below : 6*k < height P r (corner t) := by
    by_contra! above
    exact integer_inward_no_occupied_upper_cut P r part ac bc cc qa qb qc ra sq
      saddle none bands bin fixedZero above cut zero qr peak positive ⟨g,gq,far⟩
  have mod := height_mod P r (corner t)
  simp [phase] at mod
  obtain ⟨p,eq,div,width,_⟩ := bands.width P r bin fixedZero cut zero
  have ears := Branch411.ordinary_ear_budget P r s k sq
  exact Or.inr ⟨by omega,p,eq,div,by omega⟩

/-- One integral boundary value for a bond closed on the repaired
arcs. The arcs may have been shown closed through replacement paths. -/
theorem inward_closed_bond_level {f : Fin n → ℚ}
    (bands : InwardBands P r f) (bin : Binary P f)
    (fixedZero : ∀ v, level P r v = 0 → f v = 0)
    (s : Face G → Bool)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (closed : ∀ e ∈ supp P f, s (tail P e) = true → s (head P e) = true) :
    ∃ k : ℕ, ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ) := by
  classical
  have nonneg (e : Edge G) : 0 ≤ load P f e := by rcases bin e with z|z <;> rw [z]; norm_num
  have same := constant_on_support P f nonneg s (fun e pos => closed e
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩))
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    have z : load P f e = 0 := le_antisymm (le_of_not_gt (fun pos => by
      have h := same e pos
      cases c : P.part (src G e) <;> simp [tail,head,c] at h <;> tauto)) (nonneg e)
    cases c : P.part (src G e) <;> simp [load,c] at z <;> linarith
  obtain ⟨l,atLevel⟩ := bond_boundary_value s f yes no ct cf flat
  have crossing : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! agree
    obtain ⟨a,sa⟩ := yes
    obtain ⟨b,sb⟩ := no
    have h := dual_connected G s agree a b
    simp [sa,sb] at h
  have nat (v : Fin n) : ∃ k : ℕ, (k : ℚ) = f v := by
    by_cases v0 : level P r v = 0
    · exact ⟨0,by simp [fixedZero v v0]⟩
    rcases bands.range P r v with e|e
    · exact ⟨level P r v,e.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact e.symm⟩
  obtain ⟨e,ec⟩ := crossing
  obtain ⟨k,eq⟩ := nat (src G e)
  have cast : (k : ℚ) = l := eq.trans (atLevel e ec).1
  have cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ) := by simpa only [cast] using atLevel
  exact ⟨k,cut⟩

/-- A failed superset of the inward support produces an actual matched
bond with the same short list of candidate levels. The selected arcs
of the superset still give their one-way closure on the missed bond. -/
theorem integer_inward_obstruction
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v : Fin n, ¬Critical P r (center v))
    {f : Fin n → ℚ} (bands : InwardBands P r f) (bin : Binary P f)
    (fixed : ∀ v, level P r v < height P r (corner t)/6 → f v = initial P r v)
    {q : Face G} (qr : q ≠ r) (peak : arity P r q = 0)
    (occ : ∀ g, occupancyQ P f g = if g = r ∨ g = q then 0 else 1)
    (U : Finset (Edge G)) (contains : supp P f ⊆ U)
    (failure : ¬forcing G (primalEdges G U)) :
    ∃ (M : Perfect G) (s : Face G → Bool) (k : ℕ),
      (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
      ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
      (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      ((∀ g, s g = !s r ↔ g = q) ∨ k = 0 ∨
        k+1 = height P r (corner t)/6 ∧
        ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = f v) ∧
          3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
          boundaryLength (G := G) (highPart p s (!s r) k) ≤ 9) := by
  classical
  obtain ⟨M,s,yes,no,ct,cf,close,zero,internal⟩ := matched_bond_of_not_forcing P _ failure
  have closed (e : Edge G) (he : e ∈ U) : s (tail P e) = true → s (head P e) = true :=
    close e ((primalEdges_mem G).mpr he)
  have pos : 0 < height P r (corner t)/6 := by
    obtain ⟨v,_,_,w,_,_⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have lt := w.2.2.1
    have mod := height_mod P r (corner t)
    simp [phase] at mod
    omega
  have fixedZero (v) (v0 : level P r v = 0) : f v = 0 := by
    rw [fixed v (by omega),initial,v0]
    norm_num
  obtain ⟨k,cut⟩ := inward_closed_bond_level P r bands bin fixedZero s yes no ct cf
    (fun e he => closed e (contains he))
  refine ⟨M,s,k,yes,no,ct,cf,closed,cut,zero,internal,?_⟩
  by_cases nonpeak : ∃ g, g ≠ q ∧ s g = !s r
  · exact Or.inr (integer_inward_cut_candidates P r part ac bc cc qa qb qc ra sq separate
      saddle none bands bin fixed cut (zero _) qr peak occ nonpeak)
  push_neg at nonpeak
  have far : ∃ g, s g = !s r := by cases h : s r <;> simp [h,yes,no]
  obtain ⟨g,sg⟩ := far
  have eqg : g = q := by
    by_contra h
    exact nonpeak g h sg
  have sq' : s q = !s r := eqg ▸ sg
  exact Or.inl (fun a => ⟨fun sa => by
    by_contra h
    exact nonpeak a h sa,fun h => h.symm ▸ sq'⟩)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_no_occupied_upper_cut
#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_cut_candidates

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_obstruction

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_inward_no_occupied_cut_without_ears

#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_closed_bond_level
