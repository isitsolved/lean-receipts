import HeZhangSphere.Branch330MixedRecorded
import HeZhangSphere.Parallel330MixedGate

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r s u : Face G}

/-- One band below the integer saddle, the only upper gate consists of
the first integer rhombus's black tip. Its white partner is strict, and
the two lower legs at the black tip cross exactly when the saddle is
on the opposite shore from the rhombus's target. -/
theorem MixedRepairs.integer_previous_band_gate {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (sq : r.val.length = 4) {x : Fin n} (saddle : 2 ≤ arity P r s)
    (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (xBand : level P r x = height P r (corner u)/6)
    (final : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (atS : occupancyQ P F s = 1) (coveredU : 1 ≤ occupancyQ P F u)
    {d : Face G → Bool} {k : ℕ} (positive : 0 < k)
    (before : k+1 = height P r (corner s)/6)
    (belowSplice : k < height P r (corner u)/6)
    (bound : MixedLevelCut F d (k : ℚ)) :
    ∃ (t : Face G) (b y : Fin n) (L : Finset (Fin n)),
      Inward P r s t b y ∧ level P r b = k+1 ∧ level P r y = k+1 ∧
      Strict d (d t) y ∧ x ∉ s.val ∧ L.card ≤ 1 ∧
      (∀ v ∈ L, P.part v = true ∧ level P r v+1 = k ∧ f v = initial P r v+1) ∧
      (∀ e : Edge G, selected P r e → d (left G e) ≠ d (right G e) →
        (∃ v ∈ L, atVertex v e) ∨ atVertex b e) ∧
      (∀ e : Edge G, atVertex b e →
        (d (left G e) ≠ d (right G e) ↔ s ∈ sides e ∧ d s ≠ d t)) ∧
      ∀ e : Edge G, atVertex b e → s ∈ sides e → selected P r e := by
  classical
  have order : height P r (corner s)/6 ≤ height P r (corner u)/6 := by omega
  obtain ⟨t,b,y,mv,bBand,yBand,values,off⟩ :=
    rep.first_integer_rhombus P r c proper sq saddle uRegular ur order xBand final atS coveredU
  have bk := bBand.trans before.symm
  have yk := yBand.trans before.symm
  have values' (v : Fin n) (vk : level P r v = k+1) :=
    values v (vk.trans before)
  obtain ⟨_,ray⟩ := rep.source
  have projected := (rep.boundary_reductions (final ▸ full) (final ▸ bound)).1
    (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by exact_mod_cast belowSplice)
  obtain ⟨_,yPure⟩ := mixed_next_inward_white_off_boundary P r ray rep.aBands
    projected mv yk values'
  have strict := yPure t mv.target
  obtain ⟨_,L,U,lCount,_,lProps,uProps,gate⟩ :=
    rep.below_junction_gate_profile final full positive belowSplice bound
  have ne : b ≠ y := unequal G (dartOf G mv.across)
  have upper {v : Fin n} (vU : v ∈ U) : v = b := by
    obtain ⟨black,vk,lowered⟩ := uProps v vU
    have vy : v ≠ y := fun e => by simp [e,mv.white] at black
    by_contra different
    have fixed := values' v vk
    simp [different,vy] at fixed
    linarith
  have yOff := ((mv.tips P r s).1.mpr rfl).2
  have atSide {e : Edge G} (eb : atVertex b e) {q : Face G}
      (qSide : q ∈ sides e) : b ∈ q.val := by
    obtain ⟨one,two⟩ := side_contains qSide
    rcases eb with be|be
    · exact be ▸ one
    · exact be ▸ two
  have shared {q : Face G} (bq : b ∈ q.val) (qs : q ≠ s) : d q = d t :=
    strict q (other_corners_shared mv.across mv.start.onFace yOff bq qs)
  have split (e : Edge G) (eb : atVertex b e) :
      (d (left G e) ≠ d (right G e) ↔ s ∈ sides e ∧ d s ≠ d t) := by
    have faceNe : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
    have bL := atSide eb (show left G e ∈ sides e by simp [sides])
    have bR := atSide eb (show right G e ∈ sides e by simp [sides])
    by_cases el : left G e = s
    · have er : right G e ≠ s := fun eq => faceNe (el.trans eq.symm)
      simp [sides,el,shared bR er]
    by_cases er : right G e = s
    · simp [sides,er,shared bL el,ne_comm]
    · simp [sides,Ne.symm el,Ne.symm er,shared bL el,shared bR er]
  refine ⟨t,b,y,L,mv,bk,yk,strict,off,lCount,lProps,?_,split,?_⟩
  · intro e sel cross
    exact (gate e sel cross).imp_right (fun ⟨v,vU,ve⟩ => upper vU ▸ ve)
  · intro e eb es
    obtain ⟨as,bs⟩ := side_contains es
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rcases eb with be|be
    · have away : dst G e ≠ y := fun eq => yOff (eq ▸ bs)
      have height := mv.blackLegs (dst G e) (be ▸ adj) away
      change level P r (src G e) ≠ level P r (dst G e)
      rw [be]
      omega
    · have away : src G e ≠ y := fun eq => yOff (eq ▸ as)
      have height := mv.blackLegs (src G e) (be ▸ (G.symmetric _ _ adj)) away
      change level P r (src G e) ≠ level P r (dst G e)
      rw [be]
      omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.integer_previous_band_gate
