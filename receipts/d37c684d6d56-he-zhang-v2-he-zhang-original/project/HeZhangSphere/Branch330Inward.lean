import HeZhangSphere.Branch222Arms

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Each original integer band contains either no inward change or the
two vertices of one actual rhombus. -/
def InwardBands (f : Fin n → ℚ) : Prop :=
  ∀ j : ℕ, (∀ x, level P r x = j → f x = initial P r x) ∨
    ∃ q p b w, Inward P r q p b w ∧ level P r b = j ∧ level P r w = j ∧
      ∀ x, level P r x = j →
        f x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)

theorem InwardBands.range {f} (bands : InwardBands P r f) (x : Fin n) :
    f x = initial P r x ∨ f x = initial P r x - 1 := by
  classical
  rcases bands (level P r x) with fixed|⟨q,p,b,w,mv,_,_,value⟩
  · exact .inl (fixed x rfl)
  have ne : b ≠ w := unequal G (dartOf G mv.across)
  by_cases xb : x = b <;> by_cases xw : x = w <;> simp_all

/-- A vertex lowered by the strand records its color in each proper
three-coloring of the supplied map. -/
def InwardUses (q : Face G) (f : Fin n → ℚ) : Prop :=
  ∀ (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)),
    ∀ v, f v ≠ initial P r v → Branch222.UsedColor P r c (c q) v

/-- An inward move at the first band of a transported hole starts at
its actual entrance face. -/
def InwardFirst (q : Face G) (f : Fin n → ℚ) : Prop :=
  ∀ (a d : Face G) (b w : Fin n), Inward P r a d b w →
    level P r b = height P r (corner q)/6 → f b ≠ initial P r b → a = q

private theorem inward_start_unique_of_black {q t q' t' : Face G} {b w w' : Fin n}
    (one : Inward P r q t b w) (two : Inward P r q' t' b w') : q = q' := by
  have eq : w' = w := by
    by_contra ne
    have low := one.blackLegs w' two.across ne
    have flat := two.flat
    omega
  subst w'
  exact ((one.tips P r q').1.mp ((two.tips P r q').1.mpr rfl)).symm

/-- A downward strand records all the altered centroid values in addition
to its cardinality and endpoint occupancy. -/
theorem strand_band_repair_anchored {q p : Face G} (a : Strand P r q (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (supp P f).card = (supp P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner q)/6 → f x = initial P r x) ∧
      (∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0)) ∧
      InwardBands P r f ∧ InwardUses P r q f ∧ InwardFirst P r q f := by
  classical
  generalize eq : corner p = dst at a
  induction a with
  | peak z =>
    cases eq
    refine ⟨initial P r,fun e => ?_,rfl,fun _ _ => rfl,fun g => ?_,
      (fun _ => .inl (fun _ _ => rfl)),(fun _ _ _ ne => False.elim (ne rfl)),
      fun _ _ _ _ _ _ ne => False.elim (ne rfl)⟩
    · unfold initial; rw [height_load]; split_ifs <;> simp
    · rw [initial_occ]; ring
  | blackEnd | whiteEnd => cases eq
  | @extend q t b w s mv path ih =>
    obtain ⟨f,bin,size,low,occ,bands,uses,_⟩ := ih eq
    obtain ⟨newBin,newSize⟩ := mv.splice P r f bin low
    obtain ⟨lb,lw,rise⟩ := mv.band P r
    refine ⟨inwardPotential f b w,newBin,newSize.trans size,?_,?_,?_,?_,?_⟩
    · intro x hx
      have xb : x ≠ b := by rintro rfl; omega
      have xw : x ≠ w := by rintro rfl; omega
      simp [inwardPotential,xb,xw,low x (by omega)]
    · intro g; rw [mv.transfers P r,occ]; ring
    · intro j
      by_cases hj : j = level P r b
      · subst j
        exact .inr ⟨q,t,b,w,mv,rfl,lw.trans lb.symm,fun x hx => by
          simp only [inwardPotential,low x (by omega)]⟩
      have unchanged {x} (hx : level P r x = j) : inwardPotential f b w x = f x := by
        have xb : x ≠ b := fun eq => hj (eq ▸ hx).symm
        have xw : x ≠ w := by rintro rfl; omega
        simp [inwardPotential,xb,xw]
      rcases bands j with fixed|⟨q',p',b',w',mv',lb',lw',value⟩
      · exact .inl (fun x hx => (unchanged hx).trans (fixed x hx))
      · exact .inr ⟨q',p',b',w',mv',lb',lw',fun x hx => (unchanged hx).trans (value x hx)⟩

    · intro c proper v ne
      by_cases hit : v = b ∨ v = w
      · exact ⟨q,t,b,w,mv,rfl,hit⟩
      · have keep : inwardPotential f b w v = f v := by simp [inwardPotential,(not_or.mp hit).1,(not_or.mp hit).2]
        have path := uses c proper v (fun e => ne (keep.trans e))
        rwa [←mv.same_color P r c proper] at path

    · intro a d x y move first changed
      have xNeW : x ≠ w := fun eq => by
        have black := move.start.black
        simp [eq,mv.white] at black
      have lowX := low x (by omega : level P r x < height P r (corner t)/6)
      have eq : x = b := by
        by_contra ne
        exact changed (by simp [inwardPotential,ne,xNeW,lowX])
      subst x
      exact inward_start_unique_of_black P r move mv

/-- Retains the band history for callers that do not need its entrance. -/
theorem strand_band_repair {q p : Face G} (a : Strand P r q (corner p)) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (supp P f).card = (supp P (initial P r)).card ∧
      (∀ x, level P r x < height P r (corner q)/6 → f x = initial P r x) ∧
      (∀ g, occupancyQ P f g = arity P r g + (if g = p then 1 else 0) - (if g = q then 1 else 0)) ∧
      InwardBands P r f ∧ InwardUses P r q f := by
  obtain ⟨f,bin,cost,low,occ,bands,uses,_⟩ := strand_band_repair_anchored P r a
  exact ⟨f,bin,cost,low,occ,bands,uses⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.InwardBands.range
#print axioms HeZhang.FacialMap.Sphere.Branch330.strand_band_repair

#print axioms HeZhang.FacialMap.Sphere.Branch330.strand_band_repair_anchored
