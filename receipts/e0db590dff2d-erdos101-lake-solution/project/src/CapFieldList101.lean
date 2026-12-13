import CapLinearTape101

namespace CapFieldList101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {p : Ref} {L M : Ref → Prop}
  {q : ℕ} {tests : ℕ → Tests I} {K : Type} [Field K]

abbrev Fields := {k : IntermediateField ℚ G // NumberField k}

theorem one_label (k : Fields) :
    ∃ a : Label, IntermediateField.adjoin ℚ ({embed a.val}:Set G) = k.val := by
  let _ : NumberField k.val := k.property
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ k.val
  obtain ⟨a,ha⟩ := (visible_K x).mp (Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨a,?_⟩
  change IntermediateField.adjoin ℚ ({x}:Set k.val)=⊤ at hx
  have hh := IntermediateField.adjoin_map ℚ ({x}:Set k.val) k.val.val
  rw [Set.image_singleton] at hh
  rw [←ha]
  refine hh.symm.trans ((congrArg (IntermediateField.map k.val.val) hx).trans ?_)
  ext y
  change (∃ x : k.val, x ∈ (⊤ : IntermediateField ℚ k.val) ∧ (x:G)=y) ↔ y∈k.val
  constructor
  · rintro ⟨x,_,rfl⟩
    exact x.property
  exact fun h => ⟨⟨y,h⟩,IntermediateField.mem_top,rfl⟩

instance : Countable Fields := by
  choose a ha using one_label
  apply Function.Injective.countable (f:=a)
  intro k l h
  exact Subtype.ext (by rw [←ha k,←ha l,h])

variable {k : IntermediateField ℚ G}

def label [NumberField k] (x : k) : Label :=
  ((visible_K x).mp (Algebra.IsAlgebraic.isAlgebraic x)).choose

theorem label_spec [NumberField k] (x : k) : embed (label x).val = (x:G) :=
  ((visible_K x).mp (Algebra.IsAlgebraic.isAlgebraic x)).choose_spec.symm

theorem field_countable (k : IntermediateField ℚ G) [NumberField k] : Countable k := by
  apply Function.Injective.countable (f:=fun x : k => label x)
  intro x y he
  change label x=label y at he
  exact Subtype.ext (by rw [←label_spec x,←label_spec y,he])

variable (T : Model F tests ν L M) (H : Paths ν L M)

abbrev coeff := (scalars T).map T.K.val
def move := (scalars T).equivMap T.K.val

theorem number : NumberField (coeff T) := by
  let _ := CapFiniteConstants101.finite T
  let _ : FiniteDimensional ℚ (coeff T) := Module.Finite.equiv (move T).toLinearEquiv
  exact ⟨⟩

def includeVec (v : XYZ → T.K) : XYZ → G := fun i => v i

theorem faithful : Function.Injective (includeVec T) := by
  intro v w h
  exact funext fun i => Subtype.ext (congrFun h i)

theorem scale_move (z : scalars T) (v : XYZ → T.K) :
    includeVec T (z • v) = move T z • includeVec T v := rfl

def rows (a : Ref) := includeVec T (CapGlobalGauge101.row T H a)

theorem distinct (C : Core ν L M q) : separate (coeff T) L (rows T H) := by
  intro a ha b hb hd z he
  obtain ⟨w,rfl⟩ := (move T).surjective z
  exact separated T H C a ha b hb hd w (faithful T he)

theorem never_zero (C : Core ν L M q) {a : Ref} (ha : ID L a) : rows T H a≠0 :=
  fun h => row_ne T H C ha (faithful T (show includeVec T _=includeVec T 0 from h))

theorem joins (C : Core ν L M q) (h : Loops T)
    (hc : ∀ a b,L a → L b → CapRoutes101.Route ν M a b) :
    CapGaugedRows101.pairs (coeff T) ν M (rows T H) := by
  intro p hp a b c ha hb hd hn
  obtain ⟨r,s,he⟩ := CapGaugedRows101.span T H C h hc p hp a b c ha hb hd hn
  exact ⟨move T r,move T s,congrArg (includeVec T) he⟩

theorem avoids (C : Core ν L M q) : outside (coeff T) ν M (rows T H) := by
  intro p e hp he hne a b ha hb hn
  obtain ⟨c,hc,hh⟩ := outsider T H C p e hp he hne a b ha hb hn
  refine ⟨c,hc,?_⟩
  rintro ⟨r,s,hr⟩
  obtain ⟨x,rfl⟩ := (move T).surjective r
  obtain ⟨y,rfl⟩ := (move T).surjective s
  exact hh ⟨x,y,faithful T hr⟩

structure Table (T : Model F tests ν L M) (H : Paths ν L M) (r : ℕ) where
  frame : Frame (coeff T) ν L M r
  basis : Chart (coeff T) L (rows T H) r
  equal : ∀ a,ID L a → basis.lin (frame.X a)=rows T H a

theorem for_model {d b : ℕ} (S : Sample ν L M d q b) (h : Loops T) :
    ∃ r,Nonempty (Table T H r) := by
  have hp := joins T H S.core h S.connected
  have hs := CapGaugedRows101.supported S.core hp
  obtain ⟨r,⟨B⟩⟩ := exists_chart (finite_span S.core hs S.generated)
  obtain ⟨R,he⟩ := lift B S.core ⟨_,H.source⟩ (fun _ => never_zero T H S.core)
    (distinct T H S.core) hp (avoids T H S.core)
  exact ⟨r,⟨⟨R,B,he⟩⟩⟩

open CapLinearTape101
variable {r : ℕ} {T' : Model F (observer F) ν L M}

theorem compare_address {d b : ℕ} (S : Sample ν L M d q b) (h : Loops T')
    (B : Table T' H r) {a e : Ref} (ha : ID L a) (he : ID L e)
    {u : Address} (hu : corner ν u.1 (head u)=a)
    (hw : CapCircuit101.Path ν M a e u.2.2.1 u.2.2.2) :
    ∃ z : coeff T', z≠0 ∧ (scale T' H e:G) • over T' u =
      B.basis.lin (z • B.frame.X a) := by
  obtain ⟨x,hx,hc⟩ := CapGlobalGauge101.compare T' H S.core h S.connected ha he hw
  let z : coeff T' := move T' x
  refine ⟨z,(map_ne_zero_iff _ (move T').injective).mpr hx,?_⟩
  refine Eq.trans ?_ (map_smul B.basis.lin z (B.frame.X a)).symm
  refine Eq.trans ?_ (congrArg (fun v : XYZ → G => z • v) (B.equal _ ha)).symm
  unfold over vector
  rw [hu]
  exact congrArg (includeVec T') hc

end
end CapFieldList101

#print axioms CapFieldList101.one_label
#print axioms CapFieldList101.field_countable
#print axioms CapFieldList101.number
#print axioms CapFieldList101.distinct
#print axioms CapFieldList101.joins
#print axioms CapFieldList101.avoids
#print axioms CapFieldList101.for_model
#print axioms CapFieldList101.compare_address
