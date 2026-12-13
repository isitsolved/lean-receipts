import CapFieldList101

namespace CapFrameTape101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101
  CapGermAlg101 CapChart101 CapWord101 CapVal101 CapCoordinates101
  CapTape101 CapCircuit101 CapGlobalGauge101 CapGaugedRows101 CapChosen101
  CapLinearTape101 CapFieldList101 Classical

variable {V I : Type} {F : Series V I ℝ} {ν : Code} {L M : Ref → Prop}
  {q r : ℕ} {k : IntermediateField ℚ G} [NumberField k]

def coeffs (x : Fin r → k) (b : Fin r → Address) : List Term :=
  List.ofFn (fun i => (label (x i),b i))

def diff (x : Fin r → k) (b : Fin r → Address) (u : Address) : List Term :=
  (label (-1:k),u)::coeffs x b

def Free (ν : Code) (k : IntermediateField ℚ G) [NumberField k] (b : Fin r → Address) :=
  ∀ x : Fin r → k, vanishes ν (coeffs x b) → x=0

def Represents (ν : Code) (x : Fin r → k) (b : Fin r → Address) (u : Address) :=
  vanishes ν (diff x b u)

theorem free_meas (k : IntermediateField ℚ G) [NumberField k] (b : Fin r → Address) :
    Measurable (fun ν => Free ν k b) := by
  let _ := field_countable k
  apply Measurable.forall
  intro x
  exact (measurable_of_countable (fun z : Prop => z → x=0)).comp
    (CapLinearTape101.measurable (coeffs x b))

theorem free_move (hc : Coherent ν) (s : Site) {b : Fin r → Address}
    (hf : Free (shift s ν) k b) : Free ν k (send s ∘ b) := by
  intro x h
  apply hf
  rw [moves hc]
  simpa [push,coeffs,Function.comp_def] using h

theorem represents_move (hc : Coherent ν) (s : Site) {b : Fin r → Address}
    {x : Fin r → k} {u : Address} (he : Represents (shift s ν) x b u) :
    Represents ν x (send s ∘ b) (send s u) := by
  unfold Represents at he
  rw [moves hc] at he
  simpa [Represents,diff,push,coeffs,Function.comp_def] using he

def Valid (M : Ref → Prop) (u : Address) := ∀ p ∈ source u,M p

theorem valid_coeffs (x : Fin r → k) {b : Fin r → Address} (hb : ∀ i,Valid M (b i)) :
    ∀ p∈names (coeffs x b),M p := by
  intro p hp
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
  subst a
  exact hb i p hp

theorem valid_diff (x : Fin r → k) {b : Fin r → Address} (hb : ∀ i,Valid M (b i))
    {u : Address} (hu : Valid M u) : ∀ p∈names (diff x b u),M p := by
  intro p hp
  change p∈source u++names (coeffs x b) at hp
  exact (List.mem_append.mp hp).elim (hu p) (valid_coeffs x hb p)

variable (T : Model F (observer F) ν L M)
theorem eval_coeffs (x : Fin r → k) (b : Fin r → Address) :
    CapLinearTape101.eval T (coeffs x b) = ∑ i,x i • over T (b i) := by
  simp only [CapLinearTape101.eval,coeffs,List.map_ofFn,List.sum_ofFn,Function.comp_apply,label_spec]
  rfl

theorem free_iff (C : Core ν L M q) (k : IntermediateField ℚ G) [NumberField k]
    {b : Fin r → Address} (hb : ∀ i, Valid M (b i)) :
    Free ν k b ↔ ∀ x : Fin r → k,(∑ i,x i • over T (b i))=0 → x=0 := by
  unfold Free
  exact forall_congr' fun x => by rw [oracle T C _ (valid_coeffs x hb),eval_coeffs]

theorem represents_iff (C : Core ν L M q) (x : Fin r → k)
    {b : Fin r → Address} (hb : ∀ i, Valid M (b i)) {u : Address} (hu : Valid M u) :
    Represents ν x b u ↔ (∑ i,x i • over T (b i))=over T u := by
  rw [Represents,oracle T C _ (valid_diff x hb hu)]
  change embed (label (-1:k)).val • over T u+CapLinearTape101.eval T (coeffs x b)=0 ↔ _
  rw [eval_coeffs,label_spec,IntermediateField.coe_neg,IntermediateField.coe_one,
    neg_smul,one_smul,neg_add_eq_zero]
  exact eq_comm

variable {a b e p : Ref} {u : Address}

def Goes (ν : Code) (M : Ref → Prop) (a e : Ref) (u : Address) :=
  M u.1 ∧ Vertex ν u.1 (head u) a ∧ CapCircuit101.Path ν M a e u.2.2.1 u.2.2.2

theorem Goes.valid (h : Goes ν M a e u) : Valid M u :=
  List.forall_mem_cons.mpr ⟨h.1,marked h.2.2⟩

theorem Goes.id (h : Goes ν M a e u) (C : Core ν L M q) : ID L a :=
  ⟨C.carries h.2.1.2.1 h.1,h.2.1.1⟩

theorem Goes.located (h : Goes ν M a e u) (C : Core ν L M q) :
    corner ν u.1 (head u)=a :=
  vertex_unique C.lim (corner_spec C.lim (C.mark _ h.1) _) h.2.1

theorem make (C : Core ν L M q) (H : Paths ν L M) (ha : ID L a) :
    ∃ u, Goes ν M a H.root u ∧ over T u = rows T H a := by
  obtain ⟨J,hJ⟩ := C.rich a ha.1
  obtain ⟨S,hS,hd⟩ := hJ (J+1) (by omega)
  have hn : S.Nonempty := by
    by_contra he
    simp [Finset.not_nonempty_iff_eq_empty.mp he] at hd
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hm,ho,-⟩ := hS p hp
  obtain ⟨i,hi⟩ := (corner_iff C.lim (C.mark p hm)).mp ⟨ha.2,ho⟩
  refine ⟨(p,i,H.w a,H.t a),⟨hm,?_,H.path _ ha⟩,?_⟩
  · exact hi ▸ corner_spec C.lim (C.mark p hm) i
  unfold over vector
  simp only [head,hi]
  rfl

theorem list_basis (C : Core ν L M q) (H : Paths ν L M) (B : Table T H r) :
    ∃ b : Fin r → Address,(∀ i,Goes ν M (B.basis.basis i) H.root (b i)) ∧
      (∀ i,over T (b i)=rows T H (B.basis.basis i)) ∧
      @Free ν (coeff T) (r:=r) (number T) b := by
  let _ := number T
  choose b hb he using fun i => make T C H (B.basis.member i)
  refine ⟨b,hb,he,?_⟩
  apply (free_iff T C (coeff T) (fun i => (hb i).valid)).mpr
  intro x hx
  apply B.basis.faithful
  rw [map_zero,B.basis.source]
  simpa only [he] using hx

theorem list_row (C : Core ν L M q) (H : Paths ν L M) (B : Table T H r)
    {b : Fin r → Address} (hb : ∀ i,Valid M (b i))
    (he : ∀ i,over T (b i)=rows T H (B.basis.basis i)) (ha : ID L a) :
    ∃ u, Goes ν M a H.root u ∧
      @Represents r (coeff T) (number T) ν (B.frame.X a) b u := by
  let _ := number T
  obtain ⟨u,hu,hv⟩ := make T C H ha
  refine ⟨u,hu,(represents_iff T C _ hb hu.valid).mpr ?_⟩
  rw [hv]
  simp only [he]
  exact (B.basis.source _).symm.trans (B.equal _ ha)

end
end CapFrameTape101

#print axioms CapFrameTape101.free_meas
#print axioms CapFrameTape101.free_move
#print axioms CapFrameTape101.represents_move
#print axioms CapFrameTape101.free_iff
#print axioms CapFrameTape101.represents_iff
#print axioms CapFrameTape101.make
#print axioms CapFrameTape101.list_basis
#print axioms CapFrameTape101.list_row
