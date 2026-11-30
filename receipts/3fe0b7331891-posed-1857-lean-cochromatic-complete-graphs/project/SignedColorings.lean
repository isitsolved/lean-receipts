import SignedCounting

namespace SignedExample
open Finset

/-- At size zero the only possible color is the self-opposite zero. Each
successor adds a fresh pair of opposite colors. -/
def Palette (odd : Bool) : ℕ → Type
  | 0 => Fin odd.toNat
  | m+1 => Palette odd m ⊕ Bool

instance palDec (o : Bool) (m : ℕ) : DecidableEq (Palette o m) := by
  induction m with
  | zero => exact inferInstanceAs (DecidableEq (Fin o.toNat))
  | succ m ih => exact inferInstanceAs (DecidableEq (Palette o m ⊕ Bool))

instance palFintype (o : Bool) (m : ℕ) : Fintype (Palette o m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype (Fin o.toNat))
  | succ m ih => exact inferInstanceAs (Fintype (Palette o m ⊕ Bool))

def opposite (o : Bool) : (m : ℕ) → Palette o m → Palette o m
  | 0,x => x
  | m+1,.inl x => .inl (opposite o m x)
  | _+1,.inr b => .inr (!b)

/-- On an edge a positive sign forbids equality and a negative sign forbids
opposite colors. The absence marker denotes vertices outside the domain. -/
def pairOK (o : Bool) (m : ℕ) (negative : Bool) :
    Option (Palette o m) → Option (Palette o m) → Prop
  | some x,some y => x ≠ if negative then opposite o m y else y
  | _,_ => True

def SignedColoring (s : Signing) (o : Bool) (m : ℕ) (U : Finset V) :=
  {f : V → Option (Palette o m) //
    (∀ i, (f i).isSome=true ↔ i∈U) ∧ ∀ i j, i≠j → pairOK o m (s i j) (f i) (f j)}

noncomputable instance coloringFintype (s o m U) : Fintype (SignedColoring s o m U) := by
  classical
  unfold SignedColoring
  infer_instance

private def pairSet (s : Signing) (T : Finset V) : Finset (Finset V) :=
  T.powerset.filter fun P => ∀ i∈T, ∀ j∈T, i≠j → s i j = decide ((i∈P) ↔ (j∈P))

private theorem ok_old (o : Bool) (m : ℕ) (sig : Bool) (x y : Option (Palette o m)) :
    pairOK o (m+1) sig (x.map Sum.inl) (y.map Sum.inl) ↔ pairOK o m sig x y := by
  cases x <;> cases y <;> cases sig <;> simp [pairOK,opposite] <;> exact not_congr ⟨Sum.inl.inj, congrArg Sum.inl⟩

private theorem ok_mixed (o : Bool) (m : ℕ) (sig b : Bool) (x : Option (Palette o m)) :
    pairOK o (m+1) sig (some (Sum.inr b)) (x.map Sum.inl) ∧
    pairOK o (m+1) sig (x.map Sum.inl) (some (Sum.inr b)) := by
  cases x <;> cases sig <;> simp [pairOK,opposite]

private theorem ok_new (o : Bool) (m : ℕ) (sig a b : Bool) :
    pairOK o (m+1) sig (some (Sum.inr a)) (some (Sum.inr b)) ↔ sig=decide (a=b) := by
  cases sig <;> cases a <;> cases b <;> simp [pairOK,opposite] <;> (intro h; cases Sum.inr.inj h)

private def oldPart {α : Type} : Option (α ⊕ Bool) → Option α
  | some (.inl a) => some a
  | _ => none

private def newSign {α : Type} : Option (α ⊕ Bool) → Option Bool
  | some (.inr b) => some b
  | _ => none

private def layer {α : Type} (f : V → Option (α ⊕ Bool)) : Finset V :=
  univ.filter fun i => (newSign (f i)).isSome

private def positives {α : Type} (f : V → Option (α ⊕ Bool)) : Finset V :=
  univ.filter fun i => newSign (f i)=some true

private def assemble {α : Type} (T P : Finset V) (g : V → Option α) (i : V) :
    Option (α ⊕ Bool) :=
  if i∈T then some (.inr (decide (i∈P))) else (g i).map Sum.inl

private theorem layer_cases {α : Type} (f : V → Option (α ⊕ Bool)) (i : V) :
    (i∈layer f → f i=some (.inr (decide (i∈positives f)))) ∧
    (i∉layer f → f i=(oldPart (f i)).map Sum.inl) := by
  cases h : f i with
  | none => simp [layer,positives,h,newSign,oldPart]
  | some a => cases a with
    | inl x => simp [layer,positives,h,newSign,oldPart]
    | inr b => cases b <;> simp [layer,positives,h,newSign,oldPart]

private theorem pairSet_extract {s o m U} (f : SignedColoring s o (m+1) U) :
    positives f.val ∈ pairSet s (layer f.val) := by
  apply mem_filter.mpr
  constructor
  · apply mem_powerset.mpr
    intro i hi
    have hv : newSign (f.val i)=some true := by simpa [positives] using hi
    simp [layer,hv]
  · intro i hi j hj hn
    have v := f.property.2 i j hn
    rw [(layer_cases f.val i).1 hi,(layer_cases f.val j).1 hj] at v
    simpa using (ok_new o m _ _ _).mp v

private theorem layer_sub {s o m U} (f : SignedColoring s o (m+1) U) : layer f.val ⊆ U := by
  intro i hi
  apply (f.property.1 i).mp
  rw [(layer_cases f.val i).1 hi]
  rfl

private def extract_old {s o m U} (f : SignedColoring s o (m+1) U) :
    SignedColoring s o m (U\layer f.val) := by
  refine ⟨fun i => oldPart (f.val i),?_,?_⟩
  · intro i
    have hf := f.property.1 i
    cases he : f.val i with
    | none => simp [he] at hf; simp [he,layer,newSign,oldPart,hf]
    | some a => cases a with
      | inl x => simp [he] at hf; simp [he,layer,newSign,oldPart,hf]
      | inr b => simp [he,layer,newSign,oldPart]
  · intro i j hn
    change pairOK o m (s i j) (oldPart (f.val i)) (oldPart (f.val j))
    by_cases hi : i ∈ layer f.val
    · rw [(layer_cases f.val i).1 hi]; cases oldPart (f.val j) <;> trivial
    by_cases hj : j ∈ layer f.val
    · rw [(layer_cases f.val j).1 hj]
      cases oldPart (f.val i) <;> trivial
    apply (ok_old o m _ _ _).mp
    rw [←(layer_cases f.val i).2 hi, ←(layer_cases f.val j).2 hj]
    exact f.property.2 i j hn

private def build {s o m U T P} (hT : T ⊆ U) (hP : P∈pairSet s T)
    (g : SignedColoring s o m (U\T)) : SignedColoring s o (m+1) U := by
  refine ⟨assemble T P g.val,?_,?_⟩
  · intro i
    by_cases hi : i∈T
    · simp [assemble,hi,hT hi]
    · simpa [assemble,hi] using g.property.1 i
  · intro i j hn
    by_cases hi : i∈T <;> by_cases hj : j∈T
    · simp only [assemble,hi,hj,if_true]
      apply (ok_new o m _ _ _).mpr
      simpa using (mem_filter.mp hP).2 i hi j hj hn
    · simpa only [assemble,hi,hj,if_true,if_false] using
        (ok_mixed o m (s i j) (decide (i∈P)) (g.val j)).1
    · simpa only [assemble,hi,hj,if_true,if_false] using
        (ok_mixed o m (s i j) (decide (j∈P)) (g.val i)).2
    · simp only [assemble,hi,hj,if_false]
      exact (ok_old o m _ _ _).mpr (g.property.2 i j hn)


private theorem recover_layer {α : Type} (T P : Finset V) (g : V → Option α) :
    layer (assemble T P g)=T := by
  ext i
  by_cases hi : i∈T
  · simp [layer,assemble,hi,newSign]
  · cases h : g i <;> simp [layer,assemble,hi,newSign,h]

private theorem recover_positive {α : Type} {T P : Finset V} (hP : P ⊆ T) (g : V → Option α) :
    positives (assemble T P g)=P := by
  ext i
  by_cases hi : i∈T
  · simp [positives,assemble,hi,newSign]
  · have hni : i∉P := fun h => hi (hP h)
    cases h : g i <;> simp [positives,assemble,hi,newSign,h,hni]

private theorem recover_old {s o m U T P} (g : SignedColoring s o m (U\T)) (i : V) :
    oldPart (assemble T P g.val i)=g.val i := by
  by_cases hi : i∈T
  · have hh := g.property.1 i
    cases he : g.val i <;> simp_all [assemble,oldPart]
  · cases he : g.val i <;> simp [assemble,hi,he,oldPart]

private abbrev Pieces (s : Signing) (o : Bool) (m : ℕ) (U : Finset V) :=
  Σ T : U.powerset, (pairSet s T.val) × SignedColoring s o m (U\T.val)

private def combine {s o m U} (p : Pieces s o m U) : SignedColoring s o (m+1) U :=
  build (mem_powerset.mp p.1.property) p.2.1.property p.2.2

private theorem combine_bijective (s o m U) : Function.Bijective (@combine s o m U) := by
  constructor
  · rintro ⟨⟨T,hT⟩,⟨P,hP⟩,g⟩ ⟨⟨T',hT'⟩,⟨P',hP'⟩,g'⟩ h
    have hv : assemble T P g.val=assemble T' P' g'.val := congrArg Subtype.val h
    have eqT := congrArg layer hv
    simp only [recover_layer] at eqT
    subst T'
    have eqP := congrArg positives hv
    rw [recover_positive (mem_powerset.mp (mem_filter.mp hP).1),
        recover_positive (mem_powerset.mp (mem_filter.mp hP').1)] at eqP
    subst P'
    have eg : g=g' := by
      apply Subtype.ext
      funext i
      have ee := congrArg oldPart (congrFun hv i)
      simpa only [recover_old] using ee
    subst g'
    rfl
  · intro f
    let T := layer f.val
    let P := positives f.val
    refine ⟨⟨⟨T,mem_powerset.mpr (layer_sub f)⟩,⟨P,pairSet_extract f⟩,extract_old f⟩,?_⟩
    apply Subtype.ext
    funext i
    change assemble T P (fun j => oldPart (f.val j)) i = f.val i
    by_cases hi : i∈T
    · simpa [assemble,hi,P] using ((layer_cases f.val i).1 hi).symm
    · simpa [assemble,hi] using ((layer_cases f.val i).2 hi).symm

private theorem succ_card (s : Signing) (o : Bool) (m : ℕ) (U : Finset V) :
    Fintype.card (SignedColoring s o (m+1) U) =
      Fintype.card (SignedColoring s o m U) +
      transition s (fun W => Fintype.card (SignedColoring s o m W)) U := by
  classical
  let g (T : Finset V) := pairChoices s T * Fintype.card (SignedColoring s o m (U\T))
  have hsum : Fintype.card (SignedColoring s o (m+1) U) = ∑ T∈U.powerset,g T := by
    rw [← Fintype.card_congr (Equiv.ofBijective _ (combine_bijective s o m U))]
    change Fintype.card (Σ T : U.powerset, (pairSet s T.val) × SignedColoring s o m (U\T.val)) = _
    simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe]
    exact Finset.sum_coe_sort _ g
  rw [hsum,← sum_filter_add_sum_filter_not U.powerset (fun t => t.Nonempty) g]
  have empt : U.powerset.filter (fun t => ¬t.Nonempty) = {∅} := by ext t; by_cases ht : t=∅ <;> simp_all
  rw [empt,Finset.sum_singleton,add_comm]
  simp [g,pairChoices,transition]


private theorem base_exists (s : Signing) (o : Bool) (U : Finset V) :
    Nonempty (SignedColoring s o 0 U) ↔ U.card≤o.toNat := by
  classical
  constructor
  · rintro ⟨f⟩
    choose v hv using fun i : U => Option.isSome_iff_exists.mp ((f.property.1 i.val).mpr i.property)
    have inject : Function.Injective v := by
      intro i j hh
      by_contra hn
      have ne : i.val≠j.val := fun he => hn (Subtype.ext he)
      have q := f.property.2 i.val j.val ne
      rw [hv i,hv j,hh] at q
      cases sg : s i.val j.val <;> simp [pairOK, opposite,sg] at q
    have bound := Fintype.card_le_of_injective v inject
    change Fintype.card U ≤ Fintype.card (Fin o.toNat) at bound
    simpa using bound
  · intro hc
    have cc : Fintype.card U ≤ Fintype.card (Fin o.toNat) := by simpa using hc
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cc
    let f (i : V) : Option (Palette o 0) := if hi : i∈U then some (e ⟨i,hi⟩) else none
    refine ⟨⟨f,?_,?_⟩⟩
    · intro i
      by_cases hi : i∈U <;> simp [f,hi]
    · intro i j hn
      by_cases hi : i∈U <;> by_cases hj : j∈U
      · have neq : e ⟨i,hi⟩ ≠ e ⟨j,hj⟩ := fun eq => hn (congrArg Subtype.val (e.injective eq))
        cases sg : s i j <;> simp [f,hi,hj,pairOK,opposite,sg,neq]
      all_goals simp [f,hi,hj,pairOK]

private theorem base_unique (s : Signing) (o : Bool) (U : Finset V)
    (f g : SignedColoring s o 0 U) : f=g := by
  haveI : Subsingleton (Palette o 0) := by
    cases o
    · exact inferInstanceAs (Subsingleton (Fin 0))
    · exact inferInstanceAs (Subsingleton (Fin 1))
  apply Subtype.ext
  funext i
  have hh := (f.property.1 i).trans (g.property.1 i).symm
  cases h : f.val i <;> cases h' : g.val i <;> simp_all <;> exact Subsingleton.elim _ _

/-- The signed chromatic evaluations are the cardinalities of actual proper
vertex colorings by m opposite pairs and, for odd palettes, zero. -/
theorem signed_coloring_count (s : Signing) (o : Bool) (m : ℕ) (U : Finset V) :
    Fintype.card (SignedColoring s o m U) = count s o m U := by
  classical
  induction m generalizing U with
  | zero =>
    rw [count,base]
    by_cases hc : U.card ≤ o.toNat
    · rw [if_pos hc]
      obtain ⟨f⟩ := (base_exists s o U).mpr hc
      exact Fintype.card_eq_one_iff.mpr ⟨f,fun g => base_unique s o U g f⟩
    · rw [if_neg hc]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun f => hc ((base_exists s o U).mp ⟨f⟩)⟩
  | succ m ih =>
    rw [succ_card,count]
    simp_rw [ih]

theorem palette_card (o : Bool) (m : ℕ) : Fintype.card (Palette o m)=2*m+o.toNat := by
  induction m with
  | zero => change Fintype.card (Fin o.toNat)=_; simp
  | succ m ih =>
    change Fintype.card (Palette o m ⊕ Bool)=_
    rw [Fintype.card_sum, Fintype.card_bool, ih]
    omega

#print axioms signed_coloring_count

end SignedExample
