import CapOffset101

namespace CapCargo101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapEmpirical101 CapRef101 CapTrunc101 CapTransport101 CapOffset101 CapChart101 Classical
variable {ν : Code} {μ : ProbabilityMeasure Code} {a b : Ref}
  {L M A : State → Prop}

def carry (M : State → Prop) (ν : Code) (a b : Ref) :=
  Cargo ν a b ∧ M (reset ν b)
def select (L : State → Prop) (x : State) :=
  ∀ a : Ref, Cargo x.1 a (point x.2) → L (reset x.1 a)
def keep (ν : Code) (M : State → Prop) (b : Ref) := hasMark ν b ∧ M (reset ν b)
def live (ν : Code) (L : State → Prop) (a : Ref) := hasTick ν a ∧ L (reset ν a)

def relabel (s : Site) : Ref ≃ Ref where
  toFun := moveRef s
  invFun := moveRef (-s)
  left_inv a := by simp [moveRef,plus]
  right_inv a := by simp [moveRef,plus]

theorem cargo_move (hν : Limit ν) (s : Site) (a b : Ref) :
    Cargo (shift s ν) a b ↔ Cargo ν (moveRef s a) (moveRef s b) := by
  have ha : owns (shift s ν) a b ↔ owns ν (moveRef s a) (moveRef s b) :=
    hν.coherent s (4,[a,b])
  rw [Cargo,Cargo,ha]
  simp [col,moveRef,plus]

theorem carry_move (hν : Limit ν) (M : State → Prop) (s : Site) (a b : Ref) :
    carry M (shift s ν) a b ↔ carry M ν (moveRef s a) (moveRef s b) := by
  rw [carry,carry,cargo_move hν,reset_move]

theorem cargo_meas (a b : Ref) : Measurable (fun ν => Cargo ν a b) :=
  (measurableSet_setOfPred.mp (meas_yes (4,[a,b]))).and measurable_const

theorem carry_meas (hM : Measurable M) (a b : Ref) :
    Measurable (fun ν => carry M ν a b) :=
  (cargo_meas a b).and (hM.comp (meas_reset b))

theorem select_meas (hL : Measurable L) : Measurable (select L) := by
  apply measurable_from_prod_countable_left
  intro i
  exact Measurable.forall (fun a => (cargo_meas a (point i)).imp (hL.comp (meas_reset a)))

theorem select_at (hν : Limit ν) (L : State → Prop) (b : Ref) :
    select L (reset ν b) ↔ ∀ a, Cargo ν a b → L (reset ν a) := by
  constructor
  · intro h a ha
    obtain ⟨c,hc⟩ := (relabel b.1).surjective a
    change moveRef b.1 c=a at hc
    have ht := h c
    change Cargo (shift b.1 ν) c (point b.2) → L (reset (shift b.1 ν) c) at ht
    rw [cargo_move hν,move_point,hc,reset_move,hc] at ht
    exact ht ha
  intro h a ha
  change Cargo (shift b.1 ν) a (point b.2) at ha
  rw [cargo_move hν,move_point] at ha
  change L (reset (shift b.1 ν) a)
  rw [reset_move]
  exact h _ ha


def scan (ν : Code) (a : Ref) (r : ℕ) :=
  refs ν 1 (square a.1 r).toFinset

theorem mem_scan (hν : Limit ν) (a b : Ref) (r : ℕ) :
    b ∈ scan ν a r ↔ b.1 ∈ square a.1 r ∧ hasMark ν b := by
  rw [scan,mem_refs,List.mem_toFinset,←hν.length_iff (by decide)]
  rfl

def deck (ν : Code) (M : State → Prop) (a : Ref) :=
  (scan ν a 2).filter (fun b => carry M ν a b)

theorem mem_deck (hν : Limit ν) : b ∈ deck ν M a ↔ carry M ν a b := by
  rw [deck,Finset.mem_filter,mem_scan hν]
  refine ⟨And.right,fun hb => ⟨?_,hb⟩⟩
  have hs := hν.cargo_info hb.1
  exact ⟨hs.2.2.2,hs.2.1⟩
theorem valve_card {H : Ref → Prop} {U : Finset Ref} (he : ∀ b, b ∈ U ↔ H b) :
    (∑' b, valve (H b) 1)=(U.card:ℝ≥0∞) := by
  rw [tsum_eq_sum (f:=fun b => valve (H b) 1) (s:=U) (fun b hb => if_neg (mt (he b).mpr hb))]
  calc
    _ = ∑ _ ∈ U, (1:ℝ≥0∞) := Finset.sum_congr rfl
      (fun b hb => if_pos ((he b).mp hb))
    _ = _ := by simp

def readCount (x : ℝ≥0∞) := if h : ∃ n : ℕ, x=n then h.choose else 0

theorem read_nat (n : ℕ) : readCount n=n := by
  have h : ∃ m : ℕ, (n:ℝ≥0∞)=m := ⟨n,rfl⟩
  rw [readCount,dif_pos h]
  exact Nat.cast_injective (R:=ℝ≥0∞) h.choose_spec.symm

theorem read_meas : Measurable readCount := by
  have hp : Measurable (fun x : ℝ≥0∞ => ∃ n : ℕ, x=n) :=
    Measurable.exists (fun _ => measurableSet_setOfPred.mp
      (measurableSet_eq_fun measurable_id measurable_const))
  apply measurable_to_countable'
  intro n
  have he : readCount ⁻¹' {n} = {x | x=(n:ℝ≥0∞)} ∪
      {x | ¬(∃ m : ℕ, x=m) ∧ 0=n} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_ofPred_eq]
    by_cases hx : ∃ m : ℕ, x=m
    · rw [hx.choose_spec,read_nat]
      simp
    simp [readCount,hx,show x≠n from fun h => hx ⟨n,h⟩]
  rw [he]
  exact (measurableSet_eq_fun measurable_id measurable_const).union
    (hp.not.and measurable_const).setOf

def amount (M : State → Prop) (x : State) :=
  readCount (∑' b : Ref, valve (carry M x.1 (point x.2) b) 1)

theorem amount_meas (hM : Measurable M) : Measurable (amount M) := by
  apply measurable_from_prod_countable_left
  intro i
  exact read_meas.comp (Measurable.tsum (fun b =>
    valve_meas (carry_meas hM (point i) b).setOf measurable_const))

theorem amount_at (hν : Limit ν) (M : State → Prop) (a : Ref) :
    amount M (reset ν a)=(deck ν M a).card := by
  have hh : ∑' b, valve (carry M (shift a.1 ν) (point a.2) b) 1 =
      ∑' b, valve (carry M ν a b) 1 := by
    rw [←(relabel a.1).tsum_eq (fun b => valve (carry M ν a b) 1)]
    apply tsum_congr
    intro b
    rw [carry_move hν,move_point]
    rfl
  change readCount (∑' b, valve (carry M (shift a.1 ν) (point a.2) b) 1)=_
  rw [hh,valve_card (U:=deck ν M a) (fun _ => mem_deck hν),read_nat]

def bill (A M : State → Prop) : CapTransport101.Kernel :=
  fun ν a b => valve (A (reset ν a) ∧ carry M ν a b) 1

theorem ready_bill (hA : Measurable A) (hM : Measurable M) : Ready (bill A M) := by
  constructor
  · exact fun a b => valve_meas ((hA.comp (meas_reset a)).and
      (carry_meas hM a b)).setOf measurable_const
  intro ν hν s a b
  rw [bill,bill,carry_move hν,reset_move]

theorem mask_amount (hν : Limit ν) (a : Ref) (A M : State → Prop) :
    valve (hasTick ν a) (mask A (amount M) (reset ν a)) =
      ∑' b, bill A M ν a b := by
  by_cases ha : hasTick ν a
  · rw [valve,if_pos ha,mask,amount_at hν]
    by_cases hx : A (reset ν a)
    · rw [if_pos hx]
      exact (valve_card (H:=fun b => A (reset ν a) ∧ carry M ν a b)
        (U:=deck ν M a) (fun b => by simp [hx,mem_deck hν])).symm
    rw [if_neg hx,Nat.cast_zero]
    symm
    exact ENNReal.tsum_eq_zero.mpr (fun _ => if_neg (fun h => hx h.1))
  rw [valve,if_neg ha]
  symm
  exact ENNReal.tsum_eq_zero.mpr (fun _ => if_neg (fun h => ha (hν.cargo_info h.2.1).1))

theorem bill_total (hs : Stationary μ) (hA : Measurable A) (hM : Measurable M) :
    E (entries μ 0) (mask A (amount M)) =
      ∫⁻ ν, (∑' j, ∑' a, bill A M ν a (point j)) ∂(μ : Measure Code) := by
  refine (series_formula μ 0 (toEN (meas_mask hA (amount_meas hM)))).trans ?_
  refine Eq.trans ?_ (transport hs (ready_bill hA hM))
  apply lintegral_congr_ae
  filter_upwards [hs.limit] with ν hν
  apply tsum_congr
  intro i
  have he := mask_amount hν (point i) A M
  rw [reset_here] at he
  exact he

theorem bill_le (hν : Limit ν) (A M : State → Prop) (b : Ref) :
    (∑' a, bill A M ν a b) ≤ valve (hasMark ν b) 4 := by
  by_cases hb : hasMark ν b
  · rw [valve,if_pos hb]
    choose f _ hf using hν.owner hb
    let U : Finset Ref := {f .A,f .B,f .C,f .D}
    have hsub (a : Ref) (h : Cargo ν a b) : a∈U := by
      obtain ⟨i,hi⟩ := hν.role_exists (hν.cargo_info h).1
      have he : a=f i := hν.owner_unique (show Owner ν b i a from ⟨h,hi⟩) (hf i)
      rw [he]
      cases i <;> simp [U]
    have hu : U.card ≤ 4 := by
      have h₀ := Finset.card_insert_le (f .C) ({f .D}:Finset Ref)
      have h₁ := Finset.card_insert_le (f .B) ({f .C,f .D}:Finset Ref)
      have h₂ := Finset.card_insert_le (f .A) ({f .B,f .C,f .D}:Finset Ref)
      rw [Finset.card_singleton] at h₀
      unfold U
      omega
    rw [tsum_eq_sum (f:=fun a => bill A M ν a b) (s:=U) (fun a ha => if_neg (fun h => ha (hsub a h.2.1)))]
    calc
      _ ≤ ∑ _ ∈ U, (1:ℝ≥0∞) := Finset.sum_le_sum (fun a _ => by
        unfold bill valve;split <;> simp)
      _ = (U.card:ℝ≥0∞) := by simp
      _ ≤ 4 := by exact_mod_cast hu
  rw [valve,if_neg hb]
  exact (ENNReal.tsum_eq_zero.mpr
    (fun _ => if_neg (fun h => hb (hν.cargo_info h.2.1).2.1))).le

theorem amount_bound (hs : Stationary μ) (hM : Measurable M) :
    E (entries μ 0) (amount M) ≤ 4 * entries μ 1 Set.univ := by
  let A := fun _ : State => True
  have hx : mask A (amount M) = amount M := by funext x; simp [mask,A]
  have hp := bill_total hs (show Measurable A from measurable_const) hM
  rw [hx] at hp
  have hl := series_formula μ 1 (measurable_const (a:=(4:ℝ≥0∞)))
  rw [lintegral_const] at hl
  rw [hp,hl]
  apply lintegral_mono_ae
  filter_upwards [hs.limit] with ν hν
  exact ENNReal.tsum_le_tsum fun j => bill_le hν A M (point j)

def reject (A M : State → Prop) (x : State) :=
  M x ∧ ∃ a, Cargo x.1 a (point x.2) ∧ A (reset x.1 a)

theorem reject_meas (hA : Measurable A) (hM : Measurable M) :
    Measurable (reject A M) := by
  apply measurable_from_prod_countable_left
  intro i
  exact (hM.comp (meas_include i)).and (Measurable.exists
    (fun a => (cargo_meas a (point i)).and (hA.comp (meas_reset a))))

theorem reject_le (hs : Stationary μ) (hA : Measurable A) (hM : Measurable M) :
    entries μ 1 {x | reject A M x} ≤ E (entries μ 0) (mask A (amount M)) := by
  rw [←E_mass _ (reject_meas hA hM),E,
    series_formula μ 1 (toEN (meas_mass (reject_meas hA hM)))]
  have h := bill_total hs hA hM
  rw [h]
  apply lintegral_mono
  intro ν
  refine ENNReal.tsum_le_tsum fun j => ?_
  by_cases hb : reject A M (ν,j)
  · obtain ⟨a,ha,hx⟩ := hb.2
    apply le_trans _ (ENNReal.le_tsum (f:=fun a => bill A M ν a (point j)) a)
    have hm : M (reset ν (point j)) := by rw [reset_here];exact hb.1
    have hh : A (reset ν a) ∧ carry M ν a (point j) := ⟨hx,ha,hm⟩
    have he : bill A M ν a (point j) = 1 := if_pos hh
    rw [he,mass,if_pos hb]
    simp [valve]; split <;> simp
  simp [mass,hb,valve]

theorem select_down {L' : State → Prop} (h : ∀ x, L' x → L x) {x : State} :
    select L' x → select L x :=
  fun hs a ha => h _ (hs a ha)

theorem deck_down {M' : State → Prop} (_hν : Limit ν) (h : ∀ x, M' x → M x) (a : Ref) :
    deck ν M' a ⊆ deck ν M a := by
  unfold deck
  generalize scan ν a 2 = U
  intro b hb
  obtain ⟨hb',hx,hm⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hb',hx,h _ hm⟩

theorem amount_down {M' : State → Prop} (hν : Limit ν) (h : ∀ x, M' x → M x) (i : ℕ) :
    amount M' (ν,i) ≤ amount M (ν,i) := by
  rw [←reset_here ν i,amount_at hν,amount_at hν]
  exact Finset.card_le_card (deck_down hν h _)

theorem stable_deck (_hν : Limit ν) (P : ℕ → State → Prop)
    (h : ∀ x m n, m≤n → P n x → P m x) (a : Ref) :
    ∀ᶠ j in atTop, deck ν (P j) a=deck ν (fun x => ∀ j, P j x) a := by
  unfold deck
  generalize scan ν a 2 = U
  have he (b : Ref) : ∀ᶠ j in atTop, P j (reset ν b) ↔ ∀ j, P j (reset ν b) := by
    by_cases hl : ∀ j, P j (reset ν b)
    · exact Eventually.of_forall (fun j => iff_of_true (hl j) hl)
    obtain ⟨n,hn⟩ := Classical.not_forall.mp hl
    filter_upwards [eventually_ge_atTop n] with j hj
    exact iff_of_false (mt (h _ _ _ hj) hn) hl
  have hb : ∀ᶠ j in atTop, ∀ b∈U, P j (reset ν b) ↔ ∀ i, P i (reset ν b) :=
    (eventually_all_finset _).mpr (fun b _ => he b)
  filter_upwards [hb] with j hj
  apply Finset.filter_congr
  exact fun _ hb' => and_congr Iff.rfl (hj _ hb')

end
end CapCargo101

#print axioms CapCargo101.select_at
#print axioms CapCargo101.amount_meas
#print axioms CapCargo101.amount_at
#print axioms CapCargo101.bill_total
#print axioms CapCargo101.amount_bound
#print axioms CapCargo101.reject_le
#print axioms CapCargo101.stable_deck
