import CapRef101

namespace CapTransport101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101 CapRef101 CapTrunc101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {a b : Ref}
abbrev State := Code × ℕ
abbrev Kernel := Code → Ref → Ref → ℝ≥0∞

structure Stationary (μ : ProbabilityMeasure Code) : Prop where
  invariant : ∀ s, CapEmpirical101.invariant μ s
  limit : ∀ᵐ ν ∂(μ : Measure Code), Limit ν

structure Ready (T : Kernel) : Prop where
  measurable : ∀ a b, Measurable (fun ν => T ν a b)
  move : ∀ ν, Limit ν → ∀ t a b, T (shift t ν) a b=T ν (moveRef t a) (moveRef t b)

theorem move_point (s : Site) (i : ℕ) : moveRef s (point i)=(s,i) := by
  simp [moveRef,point,plus,zero]

theorem back (s : Site) (i : ℕ) : moveRef s (-s,i)=point i := by
  simp [moveRef,point,plus,zero]

theorem meas_yes (q : Query) : MeasurableSet {ν | yes ν q} :=
  (((continuous_apply q).comp (continuous_apply zero) :
    Continuous (fun ν : Code => ν zero q)).measurable (measurableSet_singleton true))

def cell (T : Kernel) (z w : Site) (ν : Code) :=
  ∑' i : ℕ, ∑' j : ℕ, T ν (z,i) (w,j)

variable {T : Kernel}

theorem Ready.meas_cell (hT : Ready T) (z w : Site) : Measurable (CapTransport101.cell T z w) :=
  Measurable.tsum (fun _ => Measurable.tsum (fun _ => hT.measurable _ _))

theorem Ready.cell_shift (hT : Ready T) (s : Site) (hν : Limit ν) :
    cell T zero s ν=cell T (-s) zero (shift s ν) := by
  unfold cell
  refine tsum_congr (fun i => tsum_congr (fun j => ?_))
  rw [hT.move _ hν,back,show moveRef s (zero,j)=(s,j) from move_point _ _]
  rfl
  
theorem Ready.cell_integral (hT : Ready T) (hs : Stationary μ) (s : Site) :
    ∫⁻ ν, cell T zero s ν ∂(μ : Measure Code) =
      ∫⁻ ν, cell T (-s) zero ν ∂(μ : Measure Code) := by
  have ht := hs.invariant s
  rw [←ht.lintegral_comp (hT.meas_cell (-s) zero)]
  exact lintegral_congr_ae (hs.limit.mono (fun _ hν => hT.cell_shift s hν))

theorem rows (T : Kernel) (ν : Code) :
    (∑' i, ∑' b, T ν (point i) b)=∑' z, cell T zero z ν := by
  have hs (i : ℕ) :
      (∑' b, T ν (point i) b)=∑' z, ∑' j, T ν (point i) (z,j) :=
    ENNReal.tsum_prod' (f:=T ν (point i))
  simp only [hs]
  exact ENNReal.tsum_comm

theorem cols (T : Kernel) (ν : Code) :
    (∑' j, ∑' a, T ν a (point j))=∑' z, cell T z zero ν := by
  have hs (j : ℕ) :
      (∑' a, T ν a (point j))=∑' z, ∑' i, T ν (z,i) (point j) :=
    ENNReal.tsum_prod' (f:=fun a => T ν a (point j))
  simp only [hs]
  rw [ENNReal.tsum_comm]
  exact tsum_congr (fun _ => ENNReal.tsum_comm)

theorem transport (hs : Stationary μ) (hT : Ready T) :
    ∫⁻ ν, (∑' i, ∑' b, T ν (point i) b) ∂(μ : Measure Code) =
      ∫⁻ ν, (∑' j, ∑' a, T ν a (point j)) ∂(μ : Measure Code) := by
  simp only [rows,cols]
  rw [lintegral_tsum (fun s => (hT.meas_cell zero s).aemeasurable),
    lintegral_tsum (fun s => (hT.meas_cell s zero).aemeasurable)]
  rw [←(Equiv.neg Site).tsum_eq (fun s => ∫⁻ ν, cell T s zero ν ∂(μ : Measure Code))]
  exact tsum_congr (fun s => hT.cell_integral hs s)

def includeAt (i : ℕ) : Code → State := fun ν => (ν,i)

theorem meas_include (i : ℕ) : Measurable (includeAt i) :=
  measurable_id.prodMk measurable_const

def entries (μ : ProbabilityMeasure Code) (k : ℕ) : Measure State :=
  Measure.sum (fun i => Measure.map (includeAt i)
    ((μ : Measure Code).restrict {ν | yes ν (indexed k zero i)}))

def valve (p : Prop) (r : ℝ≥0∞) := if p then r else 0

theorem valve_meas {α : Type} [MeasurableSpace α] {P : α → Prop} {F : α → ℝ≥0∞}
    (hp : MeasurableSet {x | P x}) (hf : Measurable F) :
    Measurable (fun x => valve (P x) (F x)) :=
  Measurable.ite hp hf measurable_const

theorem series_formula {f : State → ℝ≥0∞} (μ : ProbabilityMeasure Code) (k : ℕ)
    (hf : Measurable f) : ∫⁻ x, f x ∂entries μ k =
    ∫⁻ ν, (∑' i, valve (yes ν (indexed k zero i)) (f (ν,i))) ∂(μ : Measure Code) := by
  rw [entries,lintegral_sum_measure]
  have hm (i : ℕ) : Measurable (fun ν => valve (yes ν (indexed k zero i)) (f (ν,i))) :=
    valve_meas (meas_yes _) (hf.comp (meas_include i))
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  refine tsum_congr (fun i => ?_)
  rw [lintegral_map hf (meas_include i),←lintegral_indicator (meas_yes _)]
  simp [includeAt,Set.indicator,valve]

theorem count_eq_sum (hν : Limit ν) {k : ℕ} (hk : k<3) :
    count k zero ν = ∑' i, valve (yes ν (indexed k zero i)) 1 := by
  obtain ⟨m,hm⟩ := hν.finite k hk zero
  rw [hm.eq,tsum_eq_sum (s:=Finset.range m) (fun i hi =>
    by rw [valve,if_neg (mt (hm i).mp (mt Finset.mem_range.mpr hi))])]
  symm
  calc
    _ = ∑ _ ∈ Finset.range m, (1:ℝ≥0∞) :=
      Finset.sum_congr rfl (fun i hi => by simp [valve,hm i,Finset.mem_range.mp hi])
    _ = _ := by simp

theorem entries_total (hs : Stationary μ) {k : ℕ} (hk : k<3) :
    entries μ k Set.univ=∫⁻ ν, count k zero ν ∂(μ : Measure Code) := by
  have he := series_formula μ k (measurable_const (a:=(1:ℝ≥0∞)))
  rw [lintegral_const,one_mul] at he
  exact he.trans (lintegral_congr_ae (hs.limit.mono (fun _ hn => (count_eq_sum hn hk).symm)))

theorem entries_ae (μ : ProbabilityMeasure Code) (k : ℕ) (P : State → Prop) :
    (∀ᵐ x ∂entries μ k, P x) ↔
    ∀ᵐ ν ∂(μ : Measure Code), ∀ i, yes ν (indexed k zero i) → P (ν,i) := by
  let m := fun i => Measure.map (includeAt i)
    ((μ : Measure Code).restrict {ν | yes ν (indexed k zero i)})
  have he : (∀ᵐ x ∂entries μ k, P x) ↔ ∀ i, ∀ᵐ x ∂m i, P x := by
    simp only [ae_iff,entries,Measure.sum_apply_of_countable,ENNReal.tsum_eq_zero,m]
  rw [he,ae_all_iff]
  apply forall_congr'
  intro i
  have hu : MeasurableEmbedding (includeAt i) := MeasurableEmbedding.id.prodMk_right i
  unfold m
  rw [hu.ae_map_iff,ae_restrict_iff' (meas_yes _)]
  rfl

def reset (ν : Code) (a : Ref) : State := (shift a.1 ν,a.2)
theorem reset_here (ν : Code) (i : ℕ) : reset ν (point i)=(ν,i) := by
  simp [reset,point,shift_zero]

theorem meas_reset (a : Ref) : Measurable (fun ν => reset ν a) :=
  (measurable_shift _).prodMk measurable_const

theorem reset_move (ν : Code) (s : Site) (a : Ref) :
    reset (shift s ν) a = reset ν (moveRef s a) := by
  simp [reset,moveRef,shift_add,plus,add_comm]

theorem step_move (hν : Limit ν) (s : Site) (a b : Ref) (d : ℤ) :
    Step (shift s ν) a b d ↔ Step ν (moveRef s a) (moveRef s b) d := by
  have ha : same (shift s ν) a b ↔ same ν (moveRef s a) (moveRef s b) :=
    hν.coherent s (3,[a,b])
  rw [Step,Step,ha]
  simp [col,moveRef,plus,add_assoc]

theorem step_meas (a b : Ref) (d : ℤ) : MeasurableSet {ν | Step ν a b d} := by
  by_cases h : col b=col a+d
  · simpa only [Step,h,and_true,same] using (meas_yes (3,[a,b]))
  simp [Step,h]

def jump (x : State) : State :=
  if h : ∃! b, Step x.1 (point x.2) b 1 then reset x.1 h.exists.choose else x

theorem jump_eq (hν : Limit ν) {i : ℕ} (h : Step ν (point i) b 1) :
    jump (ν,i) = reset ν b := by
  have hu : ∃! c, Step ν (point i) c 1 :=
    ⟨b,h,fun _ hc => hν.step_unique hc h⟩
  unfold jump
  rw [dif_pos hu]
  exact congrArg (reset ν) (hu.unique hu.exists.choose_spec h)

def exactStep (ν : Code) (i : ℕ) (b : Ref) :=
  Step ν (point i) b 1 ∧ ∀ c, Step ν (point i) c 1 → c=b

theorem exactStep_meas (i : ℕ) (b : Ref) :
    MeasurableSet {ν | exactStep ν i b} := by
  have he : {ν | exactStep ν i b} =
      {ν | Step ν (point i) b 1} ∩
        ⋂ c : Ref, {ν | Step ν (point i) c 1 → c=b} := by
    ext ν
    simp [exactStep]
  rw [he]
  refine (step_meas _ _ _).inter (MeasurableSet.iInter fun c => ?_)
  by_cases hc : c=b
  · simp [hc]
  simp only [hc,imp_false]
  exact (step_meas _ _ _).compl

theorem jump_formula (i : ℕ) (U : Set State) :
    {ν | jump (ν,i)∈U} =
      (⋃ b : Ref, {ν | exactStep ν i b} ∩ ((fun ν => reset ν b) ⁻¹' U)) ∪
      ((⋃ b : Ref, {ν | exactStep ν i b})ᶜ ∩ (includeAt i ⁻¹' U)) := by
  ext ν
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage,
    Set.mem_compl_iff,includeAt]
  by_cases h : ∃! b, Step ν (point i) b 1
  · have hs : exactStep ν i h.exists.choose := ⟨h.exists.choose_spec,fun _ hc => h.unique hc h.exists.choose_spec⟩
    rw [jump,dif_pos h]
    constructor
    · intro h'
      exact Or.inl ⟨_,hs,h'⟩
    rintro (⟨b,hb,ht⟩|⟨hf,_⟩)
    · have he := h.unique h.exists.choose_spec hb.1
      change reset ν h.exists.choose ∈ U
      rwa [he]
    exact False.elim (hf ⟨_,hs⟩)
  have hs : ¬∃ b, exactStep ν i b :=
    fun ⟨b,hb⟩ => h ⟨b,hb.1,hb.2⟩
  rw [jump,dif_neg h]
  exact ⟨fun hu => Or.inr ⟨hs,hu⟩,fun hu =>
    hu.elim (fun ⟨b,hb,_⟩ => False.elim (hs ⟨b,hb⟩)) And.right⟩

theorem jump_meas : Measurable jump := by
  apply measurable_from_prod_countable_left
  intro i U hU
  change MeasurableSet {ν | jump (ν,i) ∈ U}
  rw [jump_formula]
  exact (MeasurableSet.iUnion (fun b =>
      (exactStep_meas i b).inter (meas_reset b hU))).union
    ((MeasurableSet.iUnion (exactStep_meas i)).compl.inter (meas_include i hU))

def send (f : State → ℝ≥0∞) : Kernel :=
  fun ν a b => valve (Step ν a b 1) (f (reset ν b))

theorem ready_send {f : State → ℝ≥0∞} (hf : Measurable f) : Ready (send f) := by
  constructor
  · exact fun a b => valve_meas (step_meas _ _ _) (hf.comp (meas_reset b))
  intro ν hν s a b
  rw [send,send,step_move hν,reset_move]

theorem sent (hν : Limit ν) (f : State → ℝ≥0∞) (i : ℕ) :
    (∑' b, send f ν (point i) b)=valve (yes ν (indexed 0 zero i)) (f (jump (ν,i))) := by
  change _=valve (hasTick ν (point i)) _
  by_cases ht : hasTick ν (point i)
  · obtain ⟨b,_,hb⟩ := hν.step ht 1 (Or.inl rfl)
    rw [tsum_eq_single b]
    · simp [send,valve,ht,hb,jump_eq hν hb]
    exact fun c hc => if_neg (fun hx => hc (hν.step_unique hx hb))
  rw [valve,if_neg ht,ENNReal.tsum_eq_zero]
  exact fun b => if_neg (fun hx => ht (hν.same_two hx.1).1)

theorem received (hν : Limit ν) (f : State → ℝ≥0∞) (i : ℕ) :
    (∑' a, send f ν a (point i))=valve (yes ν (indexed 0 zero i)) (f (ν,i)) := by
  change _=valve (hasTick ν (point i)) _
  by_cases ht : hasTick ν (point i)
  · obtain ⟨a,_,ha⟩ := hν.step ht (-1) (Or.inr rfl)
    have h₁ : Step ν a (point i) 1 :=
      ⟨(hν.same_two ha.1).2.2,by rw [ha.2]; omega⟩
    rw [tsum_eq_single a]
    · simp [send,valve,ht,h₁,reset_here]
    intro c hc
    change valve (Step ν c (point i) 1) _=0
    unfold valve
    apply if_neg
    intro hx
    apply hc
    apply hν.step_unique _ ha
    exact ⟨(hν.same_two hx.1).2.2,by rw [hx.2]; omega⟩
  rw [valve,if_neg ht,ENNReal.tsum_eq_zero]
  exact fun a => if_neg (fun hx => ht (hν.same_two hx.1).2.1)

theorem integral_jump (hs : Stationary μ) {f : State → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (jump x) ∂entries μ 0 = ∫⁻ x, f x ∂entries μ 0 := by
  have ht := transport hs (ready_send hf)
  have h₁ := series_formula μ 0 (hf.comp jump_meas)
  have h₂ := series_formula μ 0 hf
  refine h₁.trans (Eq.trans ?_ (ht.trans (Eq.trans ?_ h₂.symm)))
  · exact lintegral_congr_ae
      (hs.limit.mono (fun _ hν => tsum_congr (fun i => (sent hν f i).symm)))
  exact lintegral_congr_ae (hs.limit.mono (fun _ hν => tsum_congr (received hν f)))

theorem palm (hs : Stationary μ) : MeasurePreserving jump (entries μ 0) (entries μ 0) := by
  refine ⟨jump_meas,Measure.ext (fun U hu => ?_)⟩
  have h1 : Measurable (U.indicator (1:State → ℝ≥0∞)) := measurable_const.indicator hu
  rw [←lintegral_indicator_one hu,←lintegral_indicator_one hu,lintegral_map h1 jump_meas]
  exact integral_jump hs h1

end
end CapTransport101

#print axioms CapTransport101.transport
#print axioms CapTransport101.series_formula
#print axioms CapTransport101.entries_total
#print axioms CapTransport101.entries_ae
#print axioms CapTransport101.jump_meas
#print axioms CapTransport101.integral_jump
#print axioms CapTransport101.palm
