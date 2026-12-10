import HeZhangSphere.RotationPlaneInput

namespace HeZhang.FacialMap.GraphModel.WalkPlaneInput

open Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable (P : WalkPlaneInput H)

private theorem rotateLeft_one {X : Type*} (xs : List X) : xs.rotateLeft 1 = xs.rotate 1 := by
  cases xs with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => simp [List.rotateLeft]
    | cons b rest => simp [List.rotateLeft]

omit [Fintype V] [DecidableEq V] in
private theorem same_owner {fs : List (List V)} (nd : (fs.flatMap boundaryDarts).Nodup)
    {f g : List V} (hf : f ∈ fs) (hg : g ∈ fs) {d : V × V}
    (df : d ∈ boundaryDarts f) (dg : d ∈ boundaryDarts g) : f = g := by
  induction fs with
  | nil => simp at hf
  | cons x xs ih =>
    obtain ⟨_,ndTail,sep⟩ := List.nodup_append.mp (show
      (boundaryDarts x ++ xs.flatMap boundaryDarts).Nodup from nd)
    rcases List.mem_cons.mp hf with rfl|hf
    · rcases List.mem_cons.mp hg with rfl|hg
      · rfl
      · exact (sep df (List.mem_flatMap.mpr ⟨g,hg,dg⟩)).elim
    · rcases List.mem_cons.mp hg with h|hg
      · subst g
        exact (sep dg (List.mem_flatMap.mpr ⟨f,hf,df⟩)).elim
      · exact ih ndTail hf hg

omit [Fintype V] [DecidableEq V] in
private theorem same_fst {f : List V} (hf : f.Nodup) {x y z : V}
    (d : (x,y) ∈ boundaryDarts f) (e : (x,z) ∈ boundaryDarts f) : y = z := by
  obtain ⟨i,hi,di⟩ := List.mem_iff_getElem.mp d
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp e
  have first : (boundaryDarts f).map Prod.fst = f := by
    unfold boundaryDarts
    rw [rotateLeft_one]
    apply List.map_fst_zip
    simp
  have nd : ((boundaryDarts f).map Prod.fst).Nodup := first.symm ▸ hf
  have eq :
      ((boundaryDarts f).map Prod.fst)[i]'(by simpa using hi) =
      ((boundaryDarts f).map Prod.fst)[j]'(by simpa using hj) := by
    rw [List.getElem_map,List.getElem_map,di,ej]
  have ij : i = j := nd.getElem_inj_iff.mp eq
  subst j
  exact congrArg Prod.snd (di.symm.trans ej)

omit [Fintype V] [DecidableEq V] in
private theorem same_snd {f : List V} (hf : f.Nodup) {x y z : V}
    (d : (y,x) ∈ boundaryDarts f) (e : (z,x) ∈ boundaryDarts f) : y = z := by
  obtain ⟨i,hi,di⟩ := List.mem_iff_getElem.mp d
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp e
  have second : (boundaryDarts f).map Prod.snd = f.rotateLeft 1 := by
    unfold boundaryDarts
    rw [rotateLeft_one]
    apply List.map_snd_zip
    simp
  have nd : ((boundaryDarts f).map Prod.snd).Nodup := by
    rw [second,rotateLeft_one]
    exact (List.rotate_perm _ _).nodup_iff.mpr hf
  have eq :
      ((boundaryDarts f).map Prod.snd)[i]'(by simpa using hi) =
      ((boundaryDarts f).map Prod.snd)[j]'(by simpa using hj) := by
    rw [List.getElem_map,List.getElem_map,di,ej]
  have ij : i = j := nd.getElem_inj_iff.mp eq
  subst j
  exact congrArg Prod.fst (di.symm.trans ej)

private noncomputable def localTurn (x : V) (y : H.neighborSet x) : H.neighborSet x :=
  ⟨(P.turn x y.val y.property).choose,(P.turn x y.val y.property).choose_spec.1⟩

omit [DecidableEq V] in
private theorem localTurn_spec (x : V) (y : H.neighborSet x) :
    P.localTurn x y ≠ y ∧ ∃ f ∈ P.faces, (y.val,x) ∈ boundaryDarts f ∧
      (x,(P.localTurn x y).val) ∈ boundaryDarts f := by
  obtain ⟨_,ne,sides⟩ := (P.turn x y.val y.property).choose_spec
  exact ⟨fun eq => ne (congrArg Subtype.val eq),sides⟩

private theorem localTurn_injective (x : V) : Function.Injective (P.localTurn x) := by
  intro y z eq
  obtain ⟨_,f,hf,oldY,newY⟩ := P.localTurn_spec x y
  obtain ⟨_,g,hg,oldZ,newZ⟩ := P.localTurn_spec x z
  rw [←eq] at newZ
  have same := same_owner P.uniqueDarts hf hg newY newZ
  subst g
  exact Subtype.ext (same_snd (P.facial_nodup hf) oldY oldZ)

/-- The oriented face walks uniquely specify a permutation of the three
neighbors at each original graph vertex. -/
noncomputable def recoveredRotation (x : V) : Equiv.Perm (H.neighborSet x) :=
  Equiv.ofBijective (P.localTurn x) (Finite.injective_iff_bijective.mp (P.localTurn_injective x))

theorem recoveredRotation_cyclic (x : V) :
    (P.recoveredRotation x).IsCycleOn Set.univ := by
  classical
  let R := P.recoveredRotation x
  have degree : Fintype.card (H.neighborSet x) = 3 :=
    (H.card_neighborSet_eq_degree x).trans (P.cubic x)
  have moved (y : H.neighborSet x) : R y ≠ y := (P.localTurn_spec x y).1
  obtain ⟨a⟩ : Nonempty (H.neighborSet x) := Fintype.card_pos_iff.mp (by omega)
  let b := R a
  have ab : a ≠ b := (moved a).symm
  by_cases two : R b = a
  · have two_lt : ({a,b} : Finset (H.neighborSet x)).card < Fintype.card (H.neighborSet x) := by
      simp [ab,degree]
    obtain ⟨d,hd⟩ : ∃ d, d ∉ ({a,b} : Finset (H.neighborSet x)) := by
      by_contra! allIn
      have eq : ({a,b} : Finset (H.neighborSet x)) = Finset.univ := by
        ext y
        simp [allIn y]
      exact (Nat.lt_irrefl _) (by simpa only [eq,Finset.card_univ] using two_lt)
    have da : d ≠ a := fun eq => hd (by simp [eq])
    have db : d ≠ b := fun eq => hd (by simp [eq])
    have rda : R d ≠ a := fun eq => db (R.injective (eq.trans two.symm))
    have rdb : R d ≠ b := fun eq => da (R.injective eq)
    have all : ({a,b,d} : Finset (H.neighborSet x)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [ab,da.symm,db.symm,degree]
    have belongs : R d ∈ ({a,b,d} : Finset (H.neighborSet x)) := by rw [all]; simp
    simp [rda,rdb,moved d] at belongs
  · let d := R b
    have da : d ≠ a := two
    have db : d ≠ b := moved b
    have all : ({a,b,d} : Finset (H.neighborSet x)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [ab,da.symm,db.symm,degree]
    have on (y : H.neighborSet x) : y ∈ (R.cycleOf a).support := by
      apply mem_support_cycleOf_iff.mpr
      refine ⟨?_,mem_support.mpr (moved a)⟩
      have belongs : y ∈ ({a,b,d} : Finset (H.neighborSet x)) := by rw [all]; simp
      rcases (show y = a ∨ y = b ∨ y = d by simpa using belongs) with rfl|rfl|rfl
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp [b]⟩
      · refine ⟨(2 : ℕ),?_⟩
        rw [zpow_natCast,pow_two,mul_apply]
    have support : (↑(R.cycleOf a).support : Set (H.neighborSet x)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr on
    exact support ▸ R.isCycleOn_support_cycleOf a

/-- The recovered turn agrees with the actual incoming and outgoing
darts on each supplied face, uniquely determined by the facial walks. -/
theorem recoveredRotation_agrees {x y z : V} (xy : H.Adj x y) (xz : H.Adj x z)
    {f : List V} (hf : f ∈ P.faces) (inDart : (y,x) ∈ boundaryDarts f)
    (outDart : (x,z) ∈ boundaryDarts f) :
    P.recoveredRotation x ⟨y,xy⟩ = ⟨z,xz⟩ := by
  obtain ⟨_,g,hg,ent,exit⟩ := P.localTurn_spec x ⟨y,xy⟩
  have same := same_owner P.uniqueDarts hf hg inDart ent
  subst g
  exact Subtype.ext (same_fst (P.facial_nodup hf) exit outDart)

private abbrev InputFace := {f : List V // f ∈ P.faces}

omit [DecidableEq V] in
private theorem length_positive (f : P.InputFace) : 0 < f.val.length := by
  have := P.facialLength _ f.property
  omega

omit [Fintype V] [DecidableEq V] in
private theorem boundaryDarts_length (f : List V) : (boundaryDarts f).length = f.length := by
  unfold boundaryDarts
  simp [rotateLeft_one]

omit [DecidableEq V] in
private theorem boundaryDarts_getElem (f : P.InputFace) (i : ℕ) (hi : i < (boundaryDarts f.val).length) :
    (boundaryDarts f.val)[i] =
      (f.val[i]'(by simpa only [boundaryDarts_length] using hi),
        f.val[(i+1)%f.val.length]'(Nat.mod_lt _ (P.length_positive f))) := by
  unfold boundaryDarts
  rw [List.getElem_zip]
  have rotation : f.val.rotateLeft 1 = f.val.rotate 1 := rotateLeft_one _
  congr 1
  convert List.getElem_rotate f.val 1 i (by simpa only [boundaryDarts_length,List.length_rotate] using hi) using 1
  exact List.getElem_of_eq rotation _

private def indexedDart (f : P.InputFace) (i : ℕ) : H.Dart :=
  let k := i%f.val.length
  let d := (boundaryDarts f.val)[k]'(by rw [boundaryDarts_length]; exact Nat.mod_lt _ (P.length_positive f))
  ⟨d, (P.incidence d.1 d.2).mp
    (List.mem_flatMap.mpr ⟨f.val,f.property,List.getElem_mem _⟩)⟩

omit [DecidableEq V] in
private theorem indexedDart_prod (f : P.InputFace) (i : ℕ) :
    (P.indexedDart f i).toProd =
      (f.val[i%f.val.length]'(Nat.mod_lt _ (P.length_positive f)),
       f.val[(i+1)%f.val.length]'(Nat.mod_lt _ (P.length_positive f))) := by
  change (boundaryDarts f.val)[i%f.val.length]'(by rw [boundaryDarts_length]; exact Nat.mod_lt _ (P.length_positive f)) = _
  rw [P.boundaryDarts_getElem]
  have eq : (i % f.val.length + 1) % f.val.length = (i+1) % f.val.length := by
    conv_lhs => rw [Nat.add_mod,Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod]
  simp [eq]

omit [DecidableEq V] in
private theorem indexedDart_mem (f : P.InputFace) (i : ℕ) :
    (P.indexedDart f i).toProd ∈ boundaryDarts f.val :=
  List.getElem_mem _

omit [DecidableEq V] in
private theorem exists_indexedDart (f : P.InputFace) {d : H.Dart}
    (hd : d.toProd ∈ boundaryDarts f.val) : ∃ i < f.val.length, d = P.indexedDart f i := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hd
  have h := hi
  rw [boundaryDarts_length] at h
  refine ⟨i,h,?_⟩
  apply SimpleGraph.Dart.ext
  symm
  change (boundaryDarts f.val)[i%f.val.length]'(by rw [boundaryDarts_length]; exact Nat.mod_lt _ (P.length_positive f)) = d.toProd
  simpa only [Nat.mod_eq_of_lt h] using eq

private noncomputable abbrev recoveredFaceTurn : Equiv.Perm H.Dart := faceTurn P.recoveredRotation

private theorem recoveredFaceTurn_next (f : P.InputFace) (i : ℕ) :
    P.recoveredFaceTurn (P.indexedDart f i) = P.indexedDart f (i+1) := by
  let d := P.indexedDart f i
  let e := P.indexedDart f (i+1)
  have de : d.snd = e.fst := by
    have hd := congrArg Prod.snd (P.indexedDart_prod f i)
    have he := congrArg Prod.fst (P.indexedDart_prod f (i+1))
    exact hd.trans he.symm
  have deAdj : H.Adj d.snd e.snd := de.symm ▸ e.adj
  have dMem : (d.fst,d.snd) ∈ boundaryDarts f.val := P.indexedDart_mem f i
  have eMem : (d.snd,e.snd) ∈ boundaryDarts f.val := by
    rw [de]
    exact P.indexedDart_mem f (i+1)
  have turn := P.recoveredRotation_agrees d.adj.symm deAdj f.property dMem eMem
  apply SimpleGraph.Dart.ext
  change (d.snd,(P.recoveredRotation d.snd ⟨d.fst,d.adj.symm⟩).val) = e.toProd
  rw [turn]
  exact Prod.ext de rfl

private theorem recoveredFaceTurn_iterate (f : P.InputFace) (i j : ℕ) :
    (P.recoveredFaceTurn ^ j) (P.indexedDart f i) = P.indexedDart f (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply,ih,P.recoveredFaceTurn_next,Nat.add_assoc]

private noncomputable def recoveredFaceCycle (f : P.InputFace) : Equiv.Perm H.Dart :=
  P.recoveredFaceTurn.cycleOf (P.indexedDart f 0)

theorem recoveredFaceCycle_support (f : P.InputFace) (d : H.Dart) :
    d ∈ (P.recoveredFaceCycle f).support ↔ d.toProd ∈ boundaryDarts f.val := by
  have origin : P.indexedDart f 0 ∈ P.recoveredFaceTurn.support :=
    mem_support.mpr (faceTurn_ne _ _)
  rw [recoveredFaceCycle,mem_support_cycleOf_iff,and_iff_left origin]
  constructor
  · intro orbit
    obtain ⟨k,_,hit⟩ := orbit.exists_pow_eq_of_mem_support origin
    rw [P.recoveredFaceTurn_iterate,Nat.zero_add] at hit
    exact hit ▸ P.indexedDart_mem f k
  · intro actual
    obtain ⟨k,_,rfl⟩ := P.exists_indexedDart f actual
    use (k : ℤ)
    rw [zpow_natCast,P.recoveredFaceTurn_iterate,Nat.zero_add]

private theorem recoveredFaceCycle_card (f : P.InputFace) :
    (P.recoveredFaceCycle f).support.card = f.val.length := by
  let e (i : Fin f.val.length) : ↥(P.recoveredFaceCycle f).support :=
    ⟨P.indexedDart f i, (P.recoveredFaceCycle_support f _).mpr (P.indexedDart_mem f i)⟩
  have bijective : Function.Bijective e := by
    constructor
    · intro i j eq
      have darts := congrArg (fun p : ↥(P.recoveredFaceCycle f).support => p.val.fst) eq
      change (P.indexedDart f i).fst = (P.indexedDart f j).fst at darts
      have left := congrArg Prod.fst (P.indexedDart_prod f i)
      have right := congrArg Prod.fst (P.indexedDart_prod f j)
      have same := left.symm.trans (darts.trans right)
      simp only [Prod.fst, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at same
      exact Fin.ext ((P.facial_nodup f.property).getElem_inj_iff.mp same)
    · intro d
      obtain ⟨i,h,eq⟩ := P.exists_indexedDart f ((P.recoveredFaceCycle_support f d).mp d.property)
      exact ⟨⟨i,h⟩, Subtype.ext eq.symm⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective e bijective)).symm

private theorem recoveredFaceCycle_factor (f : P.InputFace) :
    P.recoveredFaceCycle f ∈ P.recoveredFaceTurn.cycleFactorsFinset :=
  cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (faceTurn_ne _ _))

private theorem faceCycles_bijective : Function.Bijective
    (fun f : P.InputFace => (⟨P.recoveredFaceCycle f,P.recoveredFaceCycle_factor f⟩ :
      ↥P.recoveredFaceTurn.cycleFactorsFinset)) := by
  constructor
  · intro f g eq
    have cycles := congrArg Subtype.val eq
    change P.recoveredFaceCycle f = P.recoveredFaceCycle g at cycles
    let d := P.indexedDart f 0
    have fd := P.indexedDart_mem f 0
    have gd := (P.recoveredFaceCycle_support g d).mp
      (cycles ▸ (P.recoveredFaceCycle_support f d).mpr fd)
    exact Subtype.ext (same_owner P.uniqueDarts f.property g.property fd gd)
  · intro c
    obtain ⟨d,hd⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    obtain ⟨f,hf,dF⟩ := List.mem_flatMap.mp ((P.incidence d.fst d.snd).mpr d.adj)
    let g : P.InputFace := ⟨f,hf⟩
    have fMem := (P.recoveredFaceCycle_support g d).mpr dF
    refine ⟨g,Subtype.ext ?_⟩
    exact (cycle_is_cycleOf fMem (P.recoveredFaceCycle_factor g)).trans
      (cycle_is_cycleOf hd c.property).symm

omit [DecidableEq V] in
private theorem faces_nodup : P.faces.Nodup := by
  have pair := (List.pairwise_flatMap.mp P.uniqueDarts).2
  apply pair.imp_of_mem
  intro f g hf _ disjoint eq
  subst g
  exact disjoint _ (P.indexedDart_mem ⟨f,hf⟩ 0) _ (P.indexedDart_mem ⟨f,hf⟩ 0) rfl

private theorem faceCycles_card : P.recoveredFaceTurn.cycleFactorsFinset.card = P.faces.length := by
  classical
  have card := Fintype.card_congr (Equiv.ofBijective _ P.faceCycles_bijective)
  have faces : P.faces.toFinset.card = Fintype.card P.InputFace := by
    let e : ↥P.faces.toFinset ≃ P.InputFace :=
      { toFun := fun f => ⟨f.val,List.mem_toFinset.mp f.property⟩
        invFun := fun f => ⟨f.val,List.mem_toFinset.mpr f.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  rw [List.toFinset_card_of_nodup P.faces_nodup] at faces
  simpa only [Fintype.card_coe,←faces] using card.symm

/-- Recover the spherical rotation on the same graph, with the same
oriented facial dart cycles and the same Euler count. -/
noncomputable def toRotationPlaneInput : RotationPlaneInput H where
  order := P.order
  cubic := P.cubic
  connected := P.connected
  rotate := P.recoveredRotation
  cyclic := P.recoveredRotation_cyclic
  facialLength c hc := by
    obtain ⟨f,eq⟩ := P.faceCycles_bijective.surjective ⟨c,hc⟩
    have same := congrArg Subtype.val eq
    change P.recoveredFaceCycle f = c at same
    have len := P.recoveredFaceCycle_card f
    rw [same] at len
    rw [len]
    exact P.facialLength f.val f.property
  euler := by rw [P.faceCycles_card]; exact P.euler

/-- A face in the walk presentation is exactly the dart support of one
oriented orbit of its recovered rotation. -/
theorem rotation_face_support (f : List V) (hf : f ∈ P.faces) :
    ∃ c ∈ (faceTurn P.toRotationPlaneInput.rotate).cycleFactorsFinset,
      ∀ d : H.Dart, d ∈ c.support ↔ d.toProd ∈ boundaryDarts f :=
  ⟨P.recoveredFaceCycle ⟨f,hf⟩,P.recoveredFaceCycle_factor ⟨f,hf⟩,P.recoveredFaceCycle_support ⟨f,hf⟩⟩

#print axioms recoveredRotation_cyclic
#print axioms recoveredRotation_agrees
#print axioms recoveredFaceCycle_support
#print axioms toRotationPlaneInput
#print axioms rotation_face_support

end HeZhang.FacialMap.GraphModel.WalkPlaneInput

namespace HeZhang.FacialMap.GraphModel.RotationPlaneInput

open private RotationPlaneInput.dart_has_orbit RotationPlaneInput.same_orbit_turn
  RotationPlaneInput.darts_of_faceBoundary RotationPlaneInput.mem_orbitList
  RotationPlaneInput.faceBoundary RotationPlaneInput.orbitList from HeZhangSphere.RotationPlaneInput

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

private theorem recovered_eq (R : RotationPlaneInput H) :
    R.toWalkPlaneInput.recoveredRotation = R.rotate := by
  funext x
  apply Equiv.ext
  intro y
  let d : H.Dart := ⟨(y.val,x),y.property.symm⟩
  obtain ⟨f,df⟩ := RotationPlaneInput.dart_has_orbit R d
  have out := RotationPlaneInput.same_orbit_turn R f df
  have member : RotationPlaneInput.faceBoundary R f ∈ R.toWalkPlaneInput.faces :=
    List.mem_map.mpr ⟨f,RotationPlaneInput.mem_orbitList R f,rfl⟩
  have incoming : (y.val,x) ∈ boundaryDarts (RotationPlaneInput.faceBoundary R f) := by
    rw [RotationPlaneInput.darts_of_faceBoundary R]
    exact List.mem_map.mpr ⟨d,df,rfl⟩
  have outgoing : (x,(R.rotate x y).val) ∈ boundaryDarts (RotationPlaneInput.faceBoundary R f) := by
    rw [RotationPlaneInput.darts_of_faceBoundary R]
    exact List.mem_map.mpr ⟨faceTurn R.rotate d,out,rfl⟩
  exact R.toWalkPlaneInput.recoveredRotation_agrees y.property (R.rotate x y).property member
    incoming outgoing

private theorem eq_of_rotate {R S : RotationPlaneInput H} (h : R.rotate = S.rotate) : R = S := by
  cases R
  cases S
  cases h
  rfl

@[simp] theorem recovery_round_trip (R : RotationPlaneInput H) :
    R.toWalkPlaneInput.toRotationPlaneInput = R :=
  eq_of_rotate (recovered_eq R)

#print axioms recovery_round_trip

end HeZhang.FacialMap.GraphModel.RotationPlaneInput
