import CapCargo101

namespace CapPrune101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101 CapRef101 CapTrunc101 CapTransport101 CapOffset101 CapCargo101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {a b : Ref} {q j : ℕ}
  {L M A : State → Prop}

def stage (q : ℕ) : ℕ → State → Prop
  | 0, _ => True
  | n+1, x => stage q n x ∧ ¬weak jump q (amount (select (stage q n))) x

def old (q n : ℕ) := select (stage q n)
def cut (q n : ℕ) (x : State) := stage q n x ∧ weak jump q (amount (old q n)) x
def final (q : ℕ) (x : State) := ∀ n, stage q n x
def gone (q n : ℕ) (x : State) := old q n x ∧ ¬old q (n+1) x

theorem stage_meas (q n : ℕ) : Measurable (stage q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.and (meas_weak jump_meas q (amount_meas (select_meas ih))).not

theorem meas_old (q n : ℕ) : Measurable (old q n) := select_meas (stage_meas q n)
theorem meas_cut (q n : ℕ) : Measurable (cut q n) :=
  (stage_meas q n).and (meas_weak jump_meas q (amount_meas (meas_old q n)))
theorem meas_final (q : ℕ) : Measurable (final q) := Measurable.forall (stage_meas q)
theorem meas_gone (q n : ℕ) : Measurable (gone q n) :=
  (meas_old q n).and (meas_old q (n+1)).not

theorem fixed (q n : ℕ) (x : State) : stage q n (jump x) ↔ stage q n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage,stage,ih,weak_fixed]

theorem fix_cut (q n : ℕ) (x : State) : cut q n (jump x) ↔ cut q n x := by
  rw [cut,cut,fixed,weak_fixed]

theorem down {m n : ℕ} (h : m≤n) {x : State} : stage q n x → stage q m x := by
  induction n,h using Nat.le_induction with
  | base => exact id
  | succ n _ ih =>
    rw [stage]
    exact fun hx => ih hx.1

theorem old_down (q : ℕ) (x : State) (m n : ℕ) (hm : m ≤ n) :
    old q n x → old q m x := select_down (fun _ => down hm)

theorem final_old (q : ℕ) (x : State) :
    select (final q) x ↔ ∀ n, old q n x :=
  ⟨fun h _ a ha => h a ha _,fun h a ha n => h n a ha⟩

theorem cut_once {m n : ℕ} (hm : m<n) {x : State} (h : cut q m x) (h' : cut q n x) : False := by
  have ht := down (m:=m+1) hm h'.1
  rw [stage] at ht
  exact ht.2 h.2

theorem disjoint (q : ℕ) :
    Pairwise (Function.onFun Disjoint (fun n => {x | cut q n x})) := by
  intro m n h
  apply Set.disjoint_left.mpr
  intro x hm hn
  rcases lt_or_gt_of_ne h with hl|hl
  · exact cut_once hl hm hn
  exact cut_once hl hn hm

theorem dropped {x : State} (hx : gone q j x) :
    reject (cut q j) (old q j) x := by
  refine ⟨hx.1,?_⟩
  by_contra! h
  apply hx.2
  intro a ha
  have hm := hx.1 a ha
  rw [stage]
  exact ⟨hm,fun hw => h a ha ⟨hm,hw⟩⟩

theorem cut_bound (hs : Stationary μ) (ht : entries μ 0 Set.univ < ⊤)
    (q j : ℕ) : q * entries μ 1 {x | gone q j x} ≤ entries μ 0 {x | cut q j x} := by
  have hx := reject_le hs (meas_cut q j) (meas_old q j)
  have hy := low (palm hs) ht (meas_cut q j) (amount_meas (meas_old q j))
    (fix_cut q j) (fun _ h => h.2)
  exact le_trans (mul_le_mul_right (measure_mono (fun _ hg => dropped hg)) _) <|
    le_trans (mul_le_mul_right hx _) hy

theorem missing {x : State} (hx : ¬select (final q) x) : ∃ n, gone q n x := by
  rw [final_old] at hx
  obtain ⟨n,hn⟩ := Classical.not_forall.mp hx
  induction n with
  | zero =>
    exact False.elim (hn (fun _ _ => trivial))
  | succ n ih =>
    by_cases h : old q n x
    · exact ⟨n,h,hn⟩
    exact ih h

theorem erased (hs : Stationary μ) (ht : entries μ 0 Set.univ < ⊤)
    (q : ℕ) :
    q * entries μ 1 {x | ¬select (final q) x} ≤ entries μ 0 Set.univ := by
  let Y := fun n => {x | gone q n x}
  let X := fun n => {x | cut q n x}
  have h : {x | ¬select (final q) x} ⊆ ⋃ n, Y n :=
    fun _ hx => Set.mem_iUnion.mpr (missing hx)
  calc
    _ ≤ q*∑' n, entries μ 1 (Y n) :=
      mul_le_mul_of_nonneg_left (le_trans (measure_mono h) (measure_iUnion_le Y)) bot_le
    _ = ∑' n, q*entries μ 1 (Y n) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' n, entries μ 0 (X n) := ENNReal.tsum_le_tsum (cut_bound hs ht q)
    _ = entries μ 0 (⋃ n, X n) :=
      (measure_iUnion (disjoint q) (fun n => (meas_cut q n).setOf)).symm
    _ ≤ _ := measure_mono (Set.subset_univ _)

theorem remains (hs : Stationary μ) (ht : entries μ 0 Set.univ < ⊤)
    (hm : 0 < entries μ 1 Set.univ) :
    ∃ q : ℕ, 0<q ∧ 0<entries μ 1 {x | select (final q) x} := by
  have hfin := ENNReal.div_ne_top ht.ne hm.ne'
  obtain ⟨q,hq⟩ := ENNReal.exists_nat_gt hfin
  have hq' : 0<q := Nat.cast_pos (α:=ℝ≥0∞) |>.mp (lt_of_le_of_lt bot_le hq)
  refine ⟨q,hq',?_⟩
  have hi := (ENNReal.div_lt_iff (Or.inl hm.ne') (Or.inr ht.ne)).mp hq
  by_contra! h
  have hj : entries μ 1 Set.univ ≤ entries μ 1 {x | ¬select (final q) x} := by
    let A := {x | select (final q) x}
    have hl : entries μ 1 A=0 := nonpos_iff_eq_zero.mp h
    have hm' := measure_union_le (μ:=entries μ 1) A Aᶜ
    rw [Set.union_compl_self,hl,zero_add] at hm'
    exact hm'
  exact not_le.mpr hi ((mul_le_mul_of_nonneg_left hj bot_le).trans (erased hs ht q))

theorem all_entries {P : State → Prop} {k : ℕ} (hs : Stationary μ)
    (hp : ∀ᵐ x ∂entries μ k, P x) :
    ∀ᵐ ν ∂(μ : Measure Code), ∀ a : Ref, yes ν (k,[a]) → P (reset ν a) := by
  have ha := (entries_ae _ _ _).mp hp
  apply ae_all_iff.mpr
  intro a
  filter_upwards [hs.limit,(hs.invariant a.1).quasiMeasurePreserving.ae ha] with ν hν hx
  have hr := hx a.2
  rw [hν.coherent] at hr
  have he : moveQuery a.1 (indexed k zero a.2)=(k,[a]) := by
    simp [moveQuery,indexed,moveRef,plus,zero]
  rw [he] at hr
  exact hr

theorem entry_limit (hs : Stationary μ) (k : ℕ) :
    ∀ᵐ x ∂entries μ k, Limit x.1 := by
  rw [entries_ae]
  exact hs.limit.mono (fun _ h _ _ => h)

theorem final_dense (hs : Stationary μ) (hm : entries μ 1 Set.univ < ⊤) (q : ℕ) :
    ∀ᵐ ν ∂(μ : Measure Code), ∀ a : Ref, live ν (final q) a →
      ∀ᶠ n in atTop, n ≤ (2*(2*q))*window jump (amount (select (final q))) n (reset ν a) := by
  let S := fun j => amount (old q j)
  let D := amount (select (final q))
  have hf : E (entries μ 0) (S 0) < ⊤ :=
    (amount_bound hs (meas_old _ _)).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hm)
  have ha : ∀ᵐ x ∂entries μ 0, Antitone (fun j => S j x) :=
    (entry_limit hs 0).mono (fun x hx i j hij =>
      amount_down hx (fun u => old_down q u i j hij) x.2)
  have hz : ∀ᵐ x ∂entries μ 0, ∀ᶠ j in atTop, S j x=D x := by
    filter_upwards [entry_limit hs 0] with x hx
    rcases x with ⟨ν,i⟩
    change Limit ν at hx
    have he : select (final q)=(fun x => ∀ j, old q j x) := funext fun x => propext (final_old q x)
    filter_upwards [stable_deck hx (old q) (old_down q) (point i)] with j hj
    unfold S D
    rw [←reset_here ν i,amount_at hx,amount_at hx,he,hj]
  have hr := lower_rate (palm hs) q S D (fun j => amount_meas (meas_old q j))
    (amount_meas (select_meas (meas_final q))) ha hf hz
  filter_upwards [all_entries hs hr] with ν hx
  intro a ha
  apply hx a ha.1
  intro j
  have hh := ha.2 (j+1)
  rw [stage] at hh
  exact hh.2

theorem follow_step (hν : Limit ν) (h : Step ν a b 1) :
    jump (reset ν a)=reset ν b := by
  obtain ⟨c,hc⟩ := (relabel a.1).surjective b
  change moveRef a.1 c=b at hc
  have hx : Step (shift a.1 ν) (point a.2) c 1 := by
    rw [step_move hν,move_point,hc]
    exact h
  exact (jump_eq (hν.shifted _) hx).trans ((reset_move ν _ c).trans (congrArg (reset ν) hc))

theorem along {P : State → Prop} (hf : ∀ x, P (jump x) ↔ P x)
    (hν : Limit ν) (h : same ν a b) (n : ℕ) (hn : col b=col a+n) :
    P (reset ν b) ↔ P (reset ν a) := by
  induction n generalizing a with
  | zero =>
    have he : a=b := hν.same_column h (by omega)
    rw [he]
  | succ n ih =>
    obtain ⟨c,_,hc⟩ := hν.step (hν.same_two h).1 1 (Or.inl rfl)
    have hcb := hν.same_trans (hν.same_two hc.1).2.2 h
    exact (ih hcb (by rw [hc.2];omega)).trans
      (by rw [←follow_step hν hc]; exact hf _)

theorem along_both {P : State → Prop} (hf : ∀ x, P (jump x) ↔ P x)
    (hν : Limit ν) (h : same ν a b) :
    P (reset ν b) ↔ P (reset ν a) := by
  rcases le_total (col a) (col b) with ha|hb
  · exact along hf hν h (col b-col a).toNat (by omega)
  exact (along hf hν (hν.same_two h).2.2 (col a-col b).toNat (by omega)).symm

theorem fixed_final (q : ℕ) (x : State) : final q (jump x) ↔ final q x :=
  forall_congr' (fun j => fixed q j x)

theorem live_same (hν : Limit ν) (h : same ν a b) (ha : live ν (final q) a) :
    live ν (final q) b :=
  ⟨(hν.same_two h).2.1,(along_both (fixed_final q) hν h).mpr ha.2⟩

theorem live_owner (hν : Limit ν) (h : owns ν a b) (hb : keep ν (select (final q)) b) :
    live ν (final q) a := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ := hν.backed {(0,[a]),(4,[a,b])}
  obtain ⟨_,_,ht,_,_⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,b]) (by simp)).mp h)
  have ha : hasTick ν a := (he (0,[a]) (by simp)).mpr (tick_valid ht)
  have hex : ∀ n : ℕ, ∃ c, same ν a c ∧ col c=col a+n := by
    intro n
    induction n with
    | zero => exact ⟨a,hν.same_self ha,by omega⟩
    | succ n ih =>
      obtain ⟨c,hc,heq⟩ := ih
      obtain ⟨d,_,hd⟩ := hν.step (hν.same_two hc).2.1 1 (Or.inl rfl)
      exact ⟨d,hν.same_trans hc hd.1,by rw [hd.2,heq];omega⟩
  have hnew : ∃ c, same ν a c ∧ col c=col b := by
    rcases le_total (col a) (col b) with hl|hl
    · obtain ⟨c,hc,heq⟩ := hex (col b-col a).toNat
      exact ⟨c,hc,by omega⟩
    have hex' : ∀ n : ℕ, ∃ c, same ν a c ∧ col c=col a-n := by
      intro n
      induction n with
      | zero => exact ⟨a,hν.same_self ha,by omega⟩
      | succ n ih =>
        obtain ⟨c,hc,heq⟩ := ih
        obtain ⟨d,_,hd⟩ := hν.step (hν.same_two hc).2.1 (-1) (Or.inr rfl)
        exact ⟨d,hν.same_trans hc hd.1,by rw [hd.2,heq];omega⟩
    obtain ⟨c,hc,heq⟩ := hex' (col a-col b).toNat
    exact ⟨c,hc,by omega⟩
  obtain ⟨c,hc,hcol⟩ := hnew
  have hc' := (select_at hν (final q) b).mp hb.2 c ⟨hν.same_owns hc h,hcol.symm⟩
  exact live_same hν (hν.same_two hc).2.2 ⟨(hν.same_two hc).2.1,hc'⟩

theorem ledger (hν : Limit ν) (M : State → Prop) (n : ℕ) (ha : hasTick ν a) :
    ∃ H : Finset Ref,
      (∀ p∈H, keep ν M p ∧ owns ν a p ∧ col a ≤ col p ∧ col p < col a+n) ∧
      H.card=window jump (amount M) n (reset ν a) := by
  induction n generalizing a with
  | zero => exact ⟨∅,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨b,_,hb⟩ := hν.step ha 1 (Or.inl rfl)
    obtain ⟨H,hH,he⟩ := ih (hν.same_two hb.1).2.1
    have hd' : ∃ D : Finset Ref, D.card=amount M (reset ν a) ∧
        ∀ p, p∈D ↔ carry M ν a p :=
      ⟨deck ν M a,(amount_at hν M a).symm,fun p => mem_deck hν⟩
    obtain ⟨D,hD,hm⟩ := hd'
    have hd : Disjoint D H := by
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      have hl := (hH p hp').2.2.1
      have hc := ((hm p).mp hp).1.2
      rw [hb.2] at hl
      omega
    refine ⟨D ∪ H,?_,?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · obtain ⟨h₁,h₂⟩ := (hm p).mp hp
        refine ⟨⟨(hν.cargo_info h₁).2.1,h₂⟩,h₁.1,?_⟩
        rw [h₁.2]
        omega
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hH p hp
      refine ⟨h₁,hν.same_owns (hν.same_two hb.1).2.2 h₂,?_⟩
      rw [hb.2] at h₃ h₄
      omega
    rw [Finset.card_union_of_disjoint hd,he,window,follow_step hν hb,hD]

def Regular (ν : Code) (q : ℕ) :=
  ∀ a, live ν (final q) a → ∃ J : ℕ, ∀ n : ℕ, J≤n →
    ∃ H : Finset Ref,
      (∀ p∈H, keep ν (select (final q)) p ∧ owns ν a p ∧
        col a≤col p ∧ col p<col a+n) ∧ n≤2*(2*q)*H.card

theorem regular_ae (hs : Stationary μ) (hm : entries μ 1 Set.univ < ⊤) (q : ℕ) :
    ∀ᵐ ν ∂(μ : Measure Code), Regular ν q := by
  filter_upwards [hs.limit,final_dense hs hm q] with ν hν hd
  intro a ha
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hd a ha)
  refine ⟨J,?_⟩
  intro n hn
  obtain ⟨H,hH,he⟩ := ledger hν (select (final q)) n ha.1
  exact ⟨H,hH,by rw [he]; exact hJ _ hn⟩

variable {V I : Type} {B : ℕ → CapSite101.Board V I} {tests : ℕ → Tests I}
  {K : ℕ}

theorem stationary_of (hμ : Process B tests K μ) (hv : ∀ n, (B n).Valid) :
    Stationary μ :=
  ⟨hμ.1,limit_ae hμ hv⟩

theorem finite_total (hμ : Process B tests K μ) (hs : Stationary μ) {k : ℕ} (hk : k<3) :
    entries μ k Set.univ < ⊤ := by
  rw [entries_total hs hk]
  exact (hμ.2.2.1 _ hk _).trans_lt (ENNReal.natCast_lt_top _)

theorem prune (hμ : Process B tests K μ) (hv : ∀ n, (B n).Valid) :
    ∃ q : ℕ, 0<q ∧ 0<entries μ 1 {x | select (final q) x} ∧
      ∀ᵐ ν ∂(μ : Measure Code), Regular ν q := by
  have hs := stationary_of hμ hv
  have hp : 0<entries μ 1 Set.univ := by
    rw [entries_total hs (by decide : 1<3)]
    exact hμ.2.2.2
  obtain ⟨q,hq,hm⟩ := remains hs (finite_total hμ hs (by decide)) hp
  exact ⟨q,hq,hm,regular_ae hs (finite_total hμ hs (by decide)) q⟩

theorem witness {P : Code → Prop} (hm : 0<entries μ 1 {x | select (final q) x})
    (hp : ∀ᵐ ν ∂(μ : Measure Code), P ν) :
    ∃ ν, P ν ∧ ∃ i : ℕ, keep ν (select (final q)) (point i) := by
  by_contra! hf
  have he : ∀ᵐ x ∂entries μ 1, ¬select (final q) x := by
    rw [entries_ae]
    filter_upwards [hp] with ν hν
    intro i hi hs
    exact hf ν hν i ⟨hi,by rw [reset_here];exact hs⟩
  rw [ae_iff] at he
  simp only [not_not] at he
  exact hm.ne' he

end
end CapPrune101

#print axioms CapPrune101.cut_bound
#print axioms CapPrune101.erased
#print axioms CapPrune101.remains
#print axioms CapPrune101.all_entries
#print axioms CapPrune101.final_dense
#print axioms CapPrune101.live_same
#print axioms CapPrune101.live_owner
#print axioms CapPrune101.ledger
#print axioms CapPrune101.regular_ae
#print axioms CapPrune101.prune
#print axioms CapPrune101.witness
