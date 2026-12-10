import HeZhangSphere.Parallel222DoubleReduce

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At the band below both simultaneous saddles, an unchanged first
inward band, or an inward move with both tips on the same shore,
cannot change any crossing of the downward cut. -/
theorem same_height_cut_with_unsplit_inward {q t : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    (rep : Repaired P r k q f) (qH : height P r (corner q) = 6*(K+1))
    (tH : height P r (corner t) = 6*(K+1))
    (below : ∀ x, level P r x < height P r (corner t)/6 → h x = Branch600.initial P r x)
    (bands : Branch330.InwardBands P r h) {s : Face G → Bool}
    (start : (∀ x, level P r x = K+1 → h x = Branch600.initial P r x) ∨
      ∃ p b w, Inward P r t p b w ∧ level P r b = K+1 ∧ level P r w = K+1 ∧
        (∀ x, level P r x = K+1 →
          h x = Branch600.initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) ∧ s t = s p)
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
      combine (Branch600.initial P r) f h (dst G e) = (K : ℚ))
    (unit : ∀ g : Face G, occupancyQ P (combine (Branch600.initial P r) f h) g = 1) :
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ)) ∧
    (0 < K → ∀ g : Face G, s g = !s r ↔
      ∃ v ∈ g.val, repairedHigh r f s K v = true) := by
  classical
  let F := combine (Branch600.initial P r) f h
  have equalLow {x : Fin n} (lo : level P r x < K+1) : F x = f x := by
    simp [F,combine,below x (by omega)]
  have equalHigh {x : Fin n} (hi : K+1 ≤ level P r x) : F x = h x := by
    have eq := (rep.invariants P r).2.1 x (by omega)
    change f x = Branch600.initial P r x at eq
    simp [F,combine,eq]
  have geHigh {x : Fin n} (hi : K+1 ≤ level P r x) : (K : ℚ) ≤ F x := by
    have le : (K : ℚ)+1 ≤ level P r x := by exact_mod_cast hi
    rw [equalHigh hi]
    rcases bands.range P r x with eq|eq <;> unfold Branch600.initial at eq <;> linarith
  have off {x : Fin n} (offK : F x ≠ (K : ℚ)) {g : Face G} (xg : x ∈ g.val) :
      Strict s (s g) x := by
    let mask (z : Fin n) : ℕ := if F z = (K : ℚ) then 1 else 0
    have cut : BoundaryAt s mask 1 := fun e cross => by simp [mask,F,(flat e cross).1,(flat e cross).2]
    exact strict_off_level cut (show mask x ≠ 1 by simp [mask,offK]) xg
  have endpoint (e : Edge G) (cross : s (left G e) ≠ s (right G e)) {x : Fin n}
      (inc : atVertex x e) (atK : F x = (K : ℚ)) : f x = (K : ℚ) := by
    by_cases low : level P r x < K+1
    · exact (equalLow low).symm.trans atK
    have hi : K+1 ≤ level P r x := by omega
    have hk := (equalHigh hi).symm.trans atK
    have next : level P r x = K+1 := by
      have le : (K : ℚ)+1 ≤ level P r x := by exact_mod_cast hi
      rcases bands.range P r x with eq|eq <;> unfold Branch600.initial at eq
      · linarith
      · exact_mod_cast (show (level P r x : ℚ) = (K : ℚ)+1 by linarith)
    exfalso
    rcases start with fixed|⟨p,b,w,mv,bl,wl,values,side⟩
    · have eq := fixed x next
      rw [hk,Branch600.initial,next,Nat.cast_succ] at eq
      linarith
    have unlowered {y : Fin n} (band : level P r y = K+1) (yb : y ≠ b) (yw : y ≠ w) :
        F y ≠ (K : ℚ) := by
      rw [equalHigh (by omega),values y band,Branch600.initial,band,Nat.cast_succ]
      simp [yb,yw]
    have pureW : Strict s (s p) w := by
      intro a wa
      obtain ⟨y,ta,tp⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
        (List.mem_toFinset.mp p.property) wa mv.target
      have adj := touch_adj (List.mem_toFinset.mp p.property) tp
      have yb : y ≠ b := fun eq => ((mv.tips P r p).2.mpr rfl).2 (eq ▸ (touch_ends tp).2)
      have yw : y ≠ w := (unequal G (dartOf G adj)).symm
      exact (off (unlowered ((mv.whiteLegs _ adj yb).trans wl) yb yw)
        (touch_ends tp).2) a (touch_ends ta).2
    have pureB : Strict s (s p) b := by
      intro a ba
      by_cases wa : w ∈ a.val
      · exact pureW a wa
      · exact ((mv.tips P r a).1.mp ⟨ba,wa⟩) ▸ side
    have pure : Strict s (s p) x := by
      by_cases xb : x = b
      · exact xb ▸ pureB
      by_cases xw : x = w
      · exact xw ▸ pureW
      exact False.elim (unlowered next xb xw atK)
    exact cross ((pure _ (endpoints_on_face inc (by simp [sides]))).trans
      (pure _ (endpoints_on_face inc (by simp [sides]))).symm)
  have fflat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = (K : ℚ) ∧ f (dst G e) = (K : ℚ) :=
    fun e cross => ⟨endpoint e cross (.inl rfl) (flat e cross).1,
      endpoint e cross (.inr rfl) (flat e cross).2⟩
  refine ⟨fflat,?_⟩
  intro pos g
  constructor
  · intro sg
    obtain ⟨x,xg,pure,neq⟩ := Branch330.occupied_strict P flat g (by rw [unit]; norm_num)
    have nonlow : ¬ F x < (K : ℚ) := by
      intro lo
      have lt : level P r x < K+1 := lt_of_not_ge (fun hi => (not_lt_of_ge (geHigh hi)) lo)
      have flt := (equalLow lt).symm.trans_lt lo
      obtain ⟨j,rfl⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
      have root := rep.low_shore P r j s (by simpa [MissedLevel] using fflat) x (by simpa using flt)
      have bad := (root g xg).symm.trans sg
      cases b : s r <;> simp [b] at bad
    have gt : (K : ℚ) < F x := lt_of_le_of_ne (le_of_not_gt nonlow) neq.symm
    have le : F x ≤ f x := by
      have range := bands.range P r x
      change f x + h x - Branch600.initial P r x ≤ f x
      rcases range with eq|eq <;> linarith
    exact ⟨x,xg,decide_eq_true ⟨gt.trans_le le,sg ▸ pure⟩⟩
  · rintro ⟨x,xg,hx⟩
    exact (of_decide_eq_true hx).2 g xg

/-- In the same-height case, a missed matched cut must actually
separate the two tips of the first inward rhombus. -/
theorem same_height_integer_split_reduction
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (k K : ℕ) (f h : Fin n → ℚ) (M : Perfect G) (s : Face G → Bool) (p : Face G) (b w : Fin n),
      height P r (corner t) = 6*(K+1) ∧
      Repaired P r k q f ∧ Inward P r t p b w ∧ s t ≠ s p ∧
      level P r b = K+1 ∧ level P r w = K+1 ∧
      (∀ x, level P r x = K+1 →
        h x = Branch600.initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) ∧
      (∀ g : Face G, occupancyQ P (combine (Branch600.initial P r) f h) g = 1) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) →
        combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
        combine (Branch600.initial P r) f h (dst G e) = (K : ℚ)) ∧
      (∀ a, charge P s a = 0) ∧ (∀ a v, Strict s a v → Strict s a (M.mate v)) := by
  classical
  by_cases hasThree : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)
  · obtain ⟨R,three,large,other⟩ := hasThree
    exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R three large other)
  rcases double_integer_matched_cut_reduction P r part ac bc cc qa qb qc ra sq separated hasThree
      qs ts qt equal.le with done|⟨k,K,f,h,M,s,rep,bands,bh,first,below,unit,flat,zero,matched,tallies,⟨v,pure⟩,next⟩
  · exact Or.inl done
  have qH := equal.trans next
  have div : height P r (corner t)/6 = K+1 := by omega
  have start := first
  unfold FirstInwardBand at start
  rw [div] at start
  obtain ⟨L⟩ := link_exists (G := G) v
  have opp := pure (L.face 0) (L.incident 0)
  have yes : ∃ g, s g = true := by
    cases root : s r
    · exact ⟨L.face 0,by simpa [root] using opp⟩
    · exact ⟨r,root⟩
  have no : ∃ g, s g = false := by
    cases root : s r
    · exact ⟨r,root⟩
    · exact ⟨L.face 0,by simpa [root] using opp⟩
  have forbidden : ¬((∀ x, level P r x = K+1 → h x = Branch600.initial P r x) ∨
      ∃ p b w, Inward P r t p b w ∧ level P r b = K+1 ∧ level P r w = K+1 ∧
        (∀ x, level P r x = K+1 →
          h x = Branch600.initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) ∧ s t = s p) := by
    intro unsplit
    obtain ⟨fflat,cover⟩ := same_height_cut_with_unsplit_inward P r rep qH next below bands unsplit flat unit
    exact double_integer_descent_cut_exclusion P r part ac bc cc ra sq separated hasThree
      qs ts qt equal.le rep below (by omega) (by omega) fflat cover unit yes no (zero _) (tallies _).1
  rcases start with fixed|⟨p,b,w,mv,bl,wl,values⟩
  · exact False.elim (forbidden (Or.inl fixed))
  have split : s t ≠ s p := fun equalSide => forbidden (Or.inr ⟨p,b,w,mv,bl,wl,values,equalSide⟩)
  exact Or.inr ⟨k,K,f,h,M,s,p,b,w,next,rep,mv,split,bl,wl,values,unit,flat,zero,matched⟩

#print axioms same_height_cut_with_unsplit_inward
#print axioms same_height_integer_split_reduction
end HeZhang.FacialMap.Sphere.Branch222
