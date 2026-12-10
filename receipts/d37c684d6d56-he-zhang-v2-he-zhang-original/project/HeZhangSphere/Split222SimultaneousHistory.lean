import HeZhangSphere.Split222SimultaneousCaps

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Data for an actual split from the construction, keeping the two
band invariants needed to transport it to the original high components. -/
structure IntegerSplitHistory (q t : Face G) (K : ℕ) where
  k : ℕ
  f : Fin n → ℚ
  h : Fin n → ℚ
  matching : Perfect G
  shore : Face G → Bool
  target : Face G
  black : Fin n
  white : Fin n
  repaired : Repaired P r k q f
  bands : Branch330.InwardBands P r h
  below : ∀ x, level P r x < K+1 → h x = Branch600.initial P r x
  move : Inward P r t target black white
  split : shore t ≠ shore target
  blackLevel : level P r black = K+1
  whiteLevel : level P r white = K+1
  first : ∀ x, level P r x = K+1 → h x = Branch600.initial P r x -
    (if x = black then 1 else 0) - (if x = white then 1 else 0)
  unit : ∀ g, occupancyQ P (combine (Branch600.initial P r) f h) g = 1
  flat : ∀ e : Edge G, BondEdge shore e →
    combine (Branch600.initial P r) f h (src G e) = (K : ℚ) ∧
    combine (Branch600.initial P r) f h (dst G e) = (K : ℚ)
  zero : ∀ a, charge P shore a = 0
  matched : ∀ a x, Strict shore a x → Strict shore a (matching.mate x)

/-- The split reduction with the original rise and descent histories
retained. It is valid independently of the orientation of the two saddles. -/
theorem same_height_integer_split_with_history {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ K, 0 < K ∧ height P r (corner t) = 6*(K+1) ∧ Nonempty (IntegerSplitHistory P r q t K) := by
  classical
  rcases double_integer_matched_cut_reduction P r part ac bc cc qa qb qc ra sq separated noThree
      qs ts qt equal.le with done|⟨k,K,f,h,M,s,rep,bands,_,first,below,unit,flat,zero,matched,tallies,⟨v,pure⟩,next⟩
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
    exact double_integer_descent_cut_exclusion P r part ac bc cc ra sq separated noThree
      qs ts qt equal.le rep below (by omega) (by omega) fflat cover unit yes no (zero _) (tallies _).1
  rcases start with fixed|⟨p,b,w,mv,bl,wl,values⟩
  · exact False.elim (forbidden (Or.inl fixed))
  have split : s t ≠ s p := fun same => forbidden (Or.inr ⟨p,b,w,mv,bl,wl,values,same⟩)
  have pos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact no_distinct_first_height_integer_saddles P r sq qt qs ts (by omega)
  exact Or.inr ⟨K,pos,next,⟨⟨k,f,h,M,s,p,b,w,rep,bands,
    (fun x hx => below x (by omega)),mv,split,bl,wl,values,unit,flat,zero,matched⟩⟩⟩

/-- Both directions have their actual histories at the same layer. -/
theorem same_height_integer_both_histories {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (equal : height P r (corner q) = height P r (corner t)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ K, 0 < K ∧ height P r (corner t) = 6*(K+1) ∧
        Nonempty (IntegerSplitHistory P r q t K) ∧ Nonempty (IntegerSplitHistory P r t q K) := by
  rcases same_height_integer_split_with_history P r part ac bc cc qa qb qc ra sq separated noThree
    qs ts qt equal with done|⟨K,pos,tH,forward⟩
  · exact Or.inl done
  rcases same_height_integer_split_with_history P r part ac bc cc qa qb qc ra sq separated noThree
    ts qs qt.symm equal.symm with done|⟨J,_,qH,backward⟩
  · exact Or.inl done
  have eq : J = K := by omega
  subst J
  exact Or.inr ⟨K,pos,tH,forward,backward⟩

/-- The restored original high shore of one oriented split. -/
noncomputable def IntegerSplitHistory.oldHigh {q t : Face G} {K : ℕ}
    (d : IntegerSplitHistory P r q t K) : Fin n → Bool :=
  splitHighShore P r K d.shore d.target d.black

theorem IntegerSplitHistory.oldHigh_perimeter {q t : Face G} {K : ℕ}
    (d : IntegerSplitHistory P r q t K) (sq : r.val.length = 4)
    (pos : 0 < K) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1)) :
    boundaryLength (G := G) (IntegerSplitHistory.oldHigh P r d) ≤ 9 :=
  split_high_perimeter_nine P r d.matching sq pos ts qH tH d.repaired d.bands d.below d.move d.split
    d.blackLevel d.whiteLevel d.first d.flat (d.zero _) d.matched

/-- The cap membership still needed from each orientation. Membership
refers to the restored old shore. -/
def IntegerSplitHistory.CapPair {q t : Face G} {K : ℕ}
    (d : IntegerSplitHistory P r q t K) (a b : Fin n) : Prop :=
  IntegerSplitHistory.oldHigh P r d a = true ∧ IntegerSplitHistory.oldHigh P r d b = true ∧
    Branch330.highComponent P r (K+1) a b = false

/-- Once the two oriented cuts identify the same integer-peak component
and their respective side components, the required three perimeters
follow from the restored-shore bound. -/
theorem same_height_paired_cap_perimeters {q t g : Face G} {K : ℕ}
    (d : IntegerSplitHistory P r q t K) (e : IntegerSplitHistory P r t q K)
    (sq : r.val.length = 4) (pos : 0 < K) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (peak : 6*(K+1) < height P r (corner g))
    {a b₁ b₂ : Fin n} (ag : a ∈ g.val)
    (noThree : ¬∃ Q : Fin n → Bool, boundaryLength (G := G) Q = 3 ∧
      largeShore Q ∧ largeShore (fun v => !Q v))
    (forward : IntegerSplitHistory.CapPair P r d a b₁)
    (backward : IntegerSplitHistory.CapPair P r e a b₂) :
    boundaryLength (G := G) (Branch330.highComponent P r (K+1) a) = 6 ∧
    boundaryLength (G := G) (Branch330.highComponent P r (K+1) b₁) = 3 ∧
    boundaryLength (G := G) (Branch330.highComponent P r (K+1) b₂) = 3 := by
  obtain ⟨dh,dc,_⟩ := splitHighShore_closed P r d.matching qH d.repaired d.bands d.move
    d.split d.blackLevel d.whiteLevel d.first d.flat d.matched
  obtain ⟨eh,ec,_⟩ := splitHighShore_closed P r e.matching tH e.repaired e.bands e.move
    e.split e.blackLevel e.whiteLevel e.first e.flat e.matched
  obtain ⟨ha,hb,abt⟩ := forward
  obtain ⟨ha',hb',abt'⟩ := backward
  have width := IntegerSplitHistory.oldHigh_perimeter P r d sq pos ts qH tH
  have width' := IntegerSplitHistory.oldHigh_perimeter P r e sq pos qs tH qH
  obtain ⟨six,three⟩ :=
    split_component_six_three P r (by omega) peak ag noThree dh dc ha hb abt width
  obtain ⟨_,three'⟩ :=
    split_component_six_three P r (by omega) peak ag noThree eh ec ha' hb' abt' width'
  exact ⟨six,three,three'⟩

#print axioms same_height_integer_split_with_history
#print axioms same_height_integer_both_histories
#print axioms IntegerSplitHistory.oldHigh_perimeter
#print axioms same_height_paired_cap_perimeters
end HeZhang.FacialMap.Sphere.Branch222
