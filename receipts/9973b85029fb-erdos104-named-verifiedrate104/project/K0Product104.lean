import G3Weighted104

/-! Internal events in a sequence of genuine finite probability spaces.
Only ultrafilter limits of bounded real scalars are used. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling
open scoped Classical
noncomputable section

variable {X : ℕ → Type} (U : Ultrafilter ℕ)
abbrev Space (X : ℕ → Type) := ∀ n, X n
abbrev Code (X : ℕ → Type) := ∀ n, X n → Prop

def event (A : Code X) : Set (Space X) :=
  {x | ∀ᶠ n in (U : Filter ℕ), A n (x n)}

theorem event_mono {A B : Code X}
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ x, A n x → B n x) :
    event U A ⊆ event U B := by
  intro x hx
  exact (h.and hx).mono fun n e => e.1 (x n) e.2

theorem event_reflect [∀ n, Nonempty (X n)] {A B : Code X}
    (h : event U A ⊆ event U B) :
    ∀ᶠ n in (U : Filter ℕ), ∀ x, A n x → B n x := by
  by_contra g
  have p : ∀ᶠ n in (U : Filter ℕ), ¬∀ x, A n x → B n x :=
    Ultrafilter.eventually_not.mpr g
  have w : ∀ n, ∃ x, (¬∀ x, A n x → B n x) → A n x ∧ ¬B n x := by
    intro n
    by_cases q : ∀ x, A n x → B n x
    · exact ⟨Classical.arbitrary _,fun nq => (nq q).elim⟩
    obtain ⟨x,a,b⟩ := not_forall.mp q |>.imp (fun _ l => Classical.not_imp.mp l)
    exact ⟨x,fun _ => ⟨a,b⟩⟩
  choose x hx using w
  have f : x ∈ event U A := p.mono fun n hn => (hx n hn).1
  exact (Ultrafilter.eventually_not.mp (p.mono fun n hn => (hx n hn).2)) (h f)

theorem event_true : event U (fun n (_ : X n) => True) = Set.univ := by
  ext
  exact iff_true_intro (Eventually.of_forall fun _ => trivial)

theorem event_false : event U (fun n (_ : X n) => False) = ∅ := by
  ext
  exact iff_false_intro fun h => (show ∀ᶠ _ in U.toFilter, False from h).exists.elim fun _ g => g

theorem event_not (A : Code X) :
    event U (fun n x => ¬A n x) = (event U A)ᶜ := by
  ext
  exact Ultrafilter.eventually_not

theorem event_and (A B : Code X) :
    event U (fun n x => A n x ∧ B n x) = event U A ∩ event U B := by
  ext
  exact eventually_and

theorem event_or (A B : Code X) :
    event U (fun n x => A n x ∨ B n x) = event U A ∪ event U B := by
  ext
  exact Ultrafilter.eventually_or

theorem limit_bounded (f : ℕ → ℝ) (b : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto f U.toFilter (𝓝 (U.toFilter.limUnder f)) := by
  have p : ((U.map f) : Filter ℝ) ≤ 𝓟 (Set.Icc (0:ℝ) 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact (show ∀ᶠ n in U.toFilter, f n ∈ Set.Icc (0:ℝ) 1 from Eventually.of_forall b)
  obtain ⟨x,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f) p
  rw [Ultrafilter.coe_map] at h
  have t : Tendsto f U.toFilter (𝓝 x) := h
  rwa [t.limUnder_eq]

variable [∀ n, Fintype (X n)] (μ : ∀ n, Law (X n))

def val (A : Code X) : ℝ := U.toFilter.limUnder fun n => (μ n).mass (A n)

theorem converges (A : Code X) :
    Tendsto (fun n => (μ n).mass (A n)) U.toFilter (𝓝 (val U μ A)) :=
  limit_bounded U _ fun n => ⟨(μ n).mass_nonneg _,(μ n).mass_le_one _⟩

theorem val_nn (A : Code X) : 0 ≤ val U μ A :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (converges U μ A)
    (Eventually.of_forall fun n => (μ n).mass_nonneg _)

theorem val_le (A : Code X) : val U μ A ≤ 1 :=
  le_of_tendsto_of_tendsto (converges U μ A) tendsto_const_nhds
    (Eventually.of_forall fun n => (μ n).mass_le_one _)

theorem val_true : val U μ (fun _ _ => True) = 1 := by
  simp only [val,Law.full]
  exact tendsto_const_nhds.limUnder_eq

theorem val_false : val U μ (fun _ _ => False) = 0 := by
  simp only [val,Law.mass,if_neg not_false,Finset.sum_const_zero]
  exact tendsto_const_nhds.limUnder_eq

theorem val_not (A : Code X) : val U μ (fun n x => ¬A n x) = 1 - val U μ A := by
  have t := (converges U μ A).add (converges U μ (fun n x => ¬A n x))
  simp only [Law.complement] at t
  linarith only [tendsto_nhds_unique t tendsto_const_nhds]

theorem val_split (A B : Code X) :
    val U μ A + val U μ B = val U μ (fun n x => A n x ∨ B n x) +
      val U μ (fun n x => A n x ∧ B n x) := by
  have e (n : ℕ) : (μ n).mass (A n) + (μ n).mass (B n) =
      (μ n).mass (fun x => A n x ∨ B n x) + (μ n).mass (fun x => A n x ∧ B n x) := by
    unfold Law.mass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases p : A n x <;> by_cases q : B n x <;> simp [p,q]
  have t := (converges U μ A).add (converges U μ B)
  simp only [e] at t
  exact tendsto_nhds_unique t ((converges U μ _).add (converges U μ _))

theorem val_union (A B : Code X) : val U μ (fun n x => A n x ∨ B n x) ≤ val U μ A + val U μ B :=
  le_of_tendsto_of_tendsto (converges U μ _) ((converges U μ _).add (converges U μ _))
    (Eventually.of_forall fun n => (μ n).union _ _)

variable [∀ n, Nonempty (X n)]

theorem val_mono {A B : Code X} (h : event U A ⊆ event U B) :
    val U μ A ≤ val U μ B :=
  le_of_tendsto_of_tendsto (converges U μ _) (converges U μ _)
    ((event_reflect U h).mono fun n s => (μ n).mono s)

theorem val_eq {A B : Code X} (h : event U A = event U B) :
    val U μ A = val U μ B :=
  le_antisymm (val_mono U μ h.subset) (val_mono U μ h.symm.subset)

theorem val_add {A B : Code X} (h : Disjoint (event U A) (event U B)) :
    val U μ (fun n x => A n x ∨ B n x) = val U μ A + val U μ B := by
  have t : val U μ (fun n x => A n x ∧ B n x) = 0 := by
    rw [← val_false U μ]
    apply val_eq
    rw [event_and,event_false,Set.disjoint_iff_inter_eq_empty.mp h]
  rw [val_split U μ A B,t,add_zero]

/-- A uniform internal upper cover for an increasing sequence. The
representatives need not be nested at individual finite stages. -/
theorem cover (free : U.toFilter ≤ atTop)
    (A : ℕ → Code X) (incr : Monotone (fun k => event U (A k)))
    {M : ℝ} (cap : ∀ k, val U μ (A k) ≤ M) {η : ℝ} (pos : 0 < η) :
    ∃ B : Code X, (⋃ k, event U (A k)) ⊆ event U B ∧ val U μ B ≤ M+η := by
  let ok := fun n k => (μ n).mass (A k n) ≤ M+η ∧
    ∀ j ∈ Finset.range (k+1), ∀ x, A j n x → A k n x
  have each (k : ℕ) : ∀ᶠ n in U.toFilter, ok n k := by
    have m := (converges U μ (A k)).eventually_lt_const (lt_of_le_of_lt (cap k)
      (lt_add_of_pos_right M pos))
    have p : ∀ᶠ n in U.toFilter, ∀ j ∈ Finset.range (k+1), ∀ x, A j n x → A k n x :=
      (eventually_all_finset _).mpr fun j hj => event_reflect U
        (incr (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    exact (m.and p).mono fun _ t => ⟨t.1.le,t.2⟩
  let depth := fun n => Nat.findGreatest (ok n) n
  let B : Code X := fun n => A (depth n) n
  have valid : ∀ᶠ n in U.toFilter, ok n (depth n) :=
    (each 0).mono fun n t => Nat.findGreatest_spec (Nat.zero_le n) t
  refine ⟨B,?_,le_of_tendsto_of_tendsto (converges U μ B) tendsto_const_nhds
    (valid.mono fun n h => h.1)⟩
  apply Set.iUnion_subset
  intro k
  apply event_mono
  have hn : ∀ᶠ n in U.toFilter, k ≤ n := (eventually_ge_atTop k).filter_mono free
  filter_upwards [valid,each k,hn] with n h g kn
  exact h.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_findGreatest kn g)))

end
end Erdos104.Sandwich

/-! Internal lower/upper approximability.  The numeric function 'mass'
is defined by an inner supremum everywhere; only sets proved Good are
used for upper bounds, complements and continuity. -/

namespace Erdos104.Sandwich
open Filter Erdos104.Sampling
open scoped Classical
noncomputable section

variable {X : ℕ → Type} [∀ n, Fintype (X n)] (U : Ultrafilter ℕ)
    (μ : ∀ n, Law (X n)) (E F : Set (Space X))

def vals := {r : ℝ | ∃ A : Code X, event U A ⊆ E ∧ val U μ A = r}
def mass := sSup (vals U μ E)
def Good := ∀ ε : ℝ, 0 < ε → ∃ A B : Code X,
    event U A ⊆ E ∧ E ⊆ event U B ∧ val U μ B - val U μ A ≤ ε

theorem vals_zero : 0 ∈ vals U μ E :=
  ⟨fun _ _ => False,by rw [event_false]; exact Set.empty_subset E,val_false U μ⟩

theorem vals_bound : BddAbove (vals U μ E) := by
  refine ⟨1,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact val_le U μ A

theorem nn : 0 ≤ mass U μ E := le_csSup (vals_bound U μ E) (vals_zero U μ E)

theorem cap : mass U μ E ≤ 1 := by
  apply csSup_le ⟨_,vals_zero U μ E⟩
  rintro _ ⟨A,_,rfl⟩
  exact val_le U μ A

theorem good_internal (A : Code X) : Good U μ (event U A) :=
  fun _ h => ⟨A,A,Set.Subset.rfl,Set.Subset.rfl,by simpa only [sub_self] using h.le⟩

variable {E F U μ}

theorem mono (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (h : E ⊆ F) :
    mass U μ E ≤ mass U μ F := by
  apply csSup_le ⟨_,vals_zero U μ E⟩
  rintro r ⟨A,hA,e⟩
  exact le_csSup (vals_bound U μ F) ⟨A,hA.trans h,e⟩

theorem below (μ : ∀ n, Law (X n)) {A : Code X} (h : event U A ⊆ E) :
    val U μ A ≤ mass U μ E :=
  le_csSup (vals_bound U μ E) ⟨A,h,rfl⟩

theorem lower (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (E : Set (Space X))
    {η : ℝ} (pos : 0 < η) :
    ∃ A : Code X, event U A ⊆ E ∧ mass U μ E < val U μ A + η := by
  have g : mass U μ E - η < sSup (vals U μ E) := sub_lt_self _ pos
  obtain ⟨_,⟨A,a,rfl⟩,b⟩ := exists_lt_of_lt_csSup ⟨_,vals_zero U μ E⟩ g
  exact ⟨A,a,by linarith only [b]⟩

theorem Good.upper (h : Good U μ E) {η : ℝ} (pos : 0 < η) :
    ∃ A : Code X, E ⊆ event U A ∧ val U μ A ≤ mass U μ E + η := by
  obtain ⟨A,B,a,b,c⟩ := h _ pos
  exact ⟨B,b,by linarith only [c,below μ a]⟩

theorem from_upper (p : ∀ η : ℝ, 0 < η →
    ∃ A : Code X, E ⊆ event U A ∧ val U μ A ≤ mass U μ E + η) : Good U μ E := by
  intro η pos
  obtain ⟨A,a,b⟩ := lower U μ E (half_pos pos)
  obtain ⟨B,c,d⟩ := p _ (half_pos pos)
  exact ⟨A,B,a,c,by linarith only [b,d]⟩

theorem Good.compl (h : Good U μ E) : Good U μ Eᶜ := by
  intro η pos
  obtain ⟨A,B,a,b,c⟩ := h η pos
  refine ⟨fun n x => ¬B n x,fun n x => ¬A n x,?_,?_,?_⟩
  · rw [event_not]
    exact Set.compl_subset_compl.mpr b
  · rw [event_not]
    exact Set.compl_subset_compl.mpr a
  · rw [val_not,val_not]
    linarith only [c]

variable [∀ n, Nonempty (X n)]

theorem above (μ : ∀ n, Law (X n)) {A : Code X} (h : E ⊆ event U A) :
    mass U μ E ≤ val U μ A := by
  apply csSup_le ⟨_,vals_zero U μ E⟩
  rintro _ ⟨B,p,rfl⟩
  exact val_mono U μ (p.trans h)

theorem internal (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (A : Code X) :
    mass U μ (event U A) = val U μ A :=
  le_antisymm (above μ Set.Subset.rfl) (below μ Set.Subset.rfl)

theorem Good.union (g : Good U μ E) (h : Good U μ F) : Good U μ (E ∪ F) := by
  intro η pos
  obtain ⟨A,B,a,b,c⟩ := g _ (half_pos pos)
  obtain ⟨C,D,d,e,f⟩ := h _ (half_pos pos)
  refine ⟨fun n x => A n x ∨ C n x,fun n x => B n x ∨ D n x,?_,?_,?_⟩
  · rw [event_or]
    exact Set.union_subset_union a d
  · rw [event_or]
    exact Set.union_subset_union b e
  · have k : val U μ (fun n x => A n x ∧ C n x) ≤
        val U μ (fun n x => B n x ∧ D n x) := by
      apply val_mono
      rw [event_and,event_and]
      exact Set.inter_subset_inter (a.trans b) (d.trans e)
    linarith only [k,c,f,val_split U μ A C,val_split U μ B D]

theorem Good.inter (g : Good U μ E) (h : Good U μ F) : Good U μ (E ∩ F) := by
  simpa only [Set.compl_union,compl_compl] using (g.compl.union h.compl).compl

theorem Good.diff (g : Good U μ E) (h : Good U μ F) : Good U μ (E \ F) :=
  g.inter h.compl

theorem empty (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) : mass U μ ∅ = 0 := by
  rw [← event_false (X:=X) U,internal,val_false]

omit [∀ n, Nonempty (X n)] in
theorem good_empty (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) : Good U μ ∅ :=
  event_false U (X:=X) ▸ good_internal U μ (fun _ _ => False)

omit [∀ n, Nonempty (X n)] in
theorem good_all (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) : Good U μ Set.univ :=
  event_true U (X:=X) ▸ good_internal U μ (fun _ _ => True)

theorem one (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) : mass U μ Set.univ = 1 := by
  rw [← event_true (X:=X) U,internal,val_true]

theorem Good.subadd (g : Good U μ E) (h : Good U μ F) :
    mass U μ (E ∪ F) ≤ mass U μ E + mass U μ F := by
  apply le_of_forall_pos_le_add
  intro η pos
  obtain ⟨A,a,b⟩ := g.upper (half_pos pos)
  obtain ⟨B,c,d⟩ := h.upper (half_pos pos)
  have p : E ∪ F ⊆ event U (fun n x => A n x ∨ B n x) := by
    rw [event_or]
    exact Set.union_subset_union a c
  linarith only [above μ p,val_union U μ A B,b,d]

theorem Good.add (g : Good U μ E) (h : Good U μ F) (z : Disjoint E F) :
    mass U μ (E ∪ F) = mass U μ E + mass U μ F := by
  apply le_antisymm (g.subadd h)
  apply le_of_forall_pos_le_add
  intro η pos
  obtain ⟨A,a,b⟩ := lower U μ E (half_pos pos)
  obtain ⟨B,c,d⟩ := lower U μ F (half_pos pos)
  have p : event U (fun n x => A n x ∨ B n x) ⊆ E ∪ F := by
    rw [event_or]
    exact Set.union_subset_union a c
  linarith only [below μ p,val_add U μ (z.mono a c),b,d]

theorem Good.complement (g : Good U μ E) : mass U μ Eᶜ = 1 - mass U μ E := by
  have h := g.add g.compl disjoint_compl_right
  rw [Set.union_compl_self,one] at h
  linarith only [h]

theorem Good.subtract (g : Good U μ E) (h : Good U μ F) (s : F ⊆ E) :
    mass U μ (E \ F) = mass U μ E - mass U μ F := by
  have a := (g.diff h).add h Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset s] at a
  linarith only [a]

end
end Erdos104.Sandwich

/-! Countable increasing limits and finite-prefix selection. -/

namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling
open scoped Classical
noncomputable section
variable {X : ℕ → Type} {U : Ultrafilter ℕ}

def head {α : Type} (E : ℕ → Set α) (k : ℕ) := {x | ∃ j < k, x ∈ E j}
def stack (A : ℕ → Code X) (k : ℕ) : Code X := fun n x => ∃ j < k, A j n x

theorem head_zero {α : Type} (E : ℕ → Set α) : head E 0 = ∅ := by ext; simp [head]

theorem head_succ {α : Type} (E : ℕ → Set α) (k : ℕ) : head E (k+1) = head E k ∪ E k := by
  ext x
  constructor
  · rintro ⟨j,n,h⟩
    rcases (Nat.lt_succ_iff.mp n).eq_or_lt with e|e
    · exact Or.inr (e ▸ h)
    · exact Or.inl ⟨j,e,h⟩
  · rintro (⟨j,n,h⟩|h)
    · exact ⟨j,Nat.lt_succ_of_lt n,h⟩
    · exact ⟨k,Nat.lt_succ_self _,h⟩

theorem head_mono {α : Type} (E : ℕ → Set α) : Monotone (head E) := by
  rintro j k n x ⟨i,h,u⟩
  exact ⟨i,h.trans_le n,u⟩

theorem head_subset {α : Type} (E : ℕ → Set α) (k : ℕ) : head E k ⊆ ⋃ j, E j := by
  rintro x ⟨j,_,u⟩
  exact Set.mem_iUnion.mpr ⟨j,u⟩

theorem event_stack (U : Ultrafilter ℕ) (A : ℕ → Code X) (k : ℕ) :
    event U (stack A k) = head (fun j => event U (A j)) k := by
  induction k with
  | zero =>
    have e : stack A 0 = fun _ _ => False := by funext n x; simp [stack]
    rw [e,event_false,head_zero]
  | succ k h =>
    have e : stack A (k+1) = fun n x => stack A k n x ∨ A k n x := by
      funext n x
      exact congrArg (fun S => x ∈ S) (head_succ (fun j => {y | A j n y}) k)
    rw [head_succ,e,event_or,h]

variable [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n)}
  {E : ℕ → Set (Space X)}

theorem good_head (g : ∀ j, Good U μ (E j)) (k : ℕ) : Good U μ (head E k) := by
  induction k with
  | zero => rw [head_zero]; exact good_empty U μ
  | succ k h => rw [head_succ]; exact h.union (g k)

theorem head_cost (g : ∀ j, Good U μ (E j)) {η : ℝ} (pos : 0 < η)
    (small : ∀ j, mass U μ (E j) ≤ (η/2)/2^(j+1)) (k : ℕ) :
    mass U μ (head E k) ≤ η/2 := by
  suffices z : mass U μ (head E k) + η/2 / 2^k ≤ η/2 by
    exact (le_add_of_nonneg_right (by positivity)).trans z
  induction k with
  | zero => simp [head_zero,empty]
  | succ k h =>
    have t := (good_head g k).subadd (g k)
    have p := small k
    rw [head_succ,pow_succ,← div_div]
    rw [pow_succ,← div_div] at p
    linarith only [p,h,t]

theorem head_cover (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j))
    {M : ℝ} (bound : ∀ k, mass U μ (head E k) ≤ M) {η : ℝ} (pos : 0 < η) :
    ∃ B : Code X, (⋃ j, E j) ⊆ event U B ∧ val U μ B ≤ M+η := by
  choose A sub cost using fun j : ℕ =>
    (g j).upper (by positivity : 0 < (η/2)/2^(j+1))
  let err := fun j => event U (A j) \ E j
  have ge (j) : Good U μ (err j) := (good_internal U μ _).diff (g _)
  have low (j) : mass U μ (err j) ≤ (η/2)/2^(j+1) := by
    unfold err
    rw [(good_internal U μ _).subtract (g _) (sub j),internal]
    linarith only [cost j]
  have lim (k) : val U μ (stack A k) ≤ M+η/2 := by
    have s : event U (stack A k) ⊆ head E k ∪ head err k := by
      rw [event_stack]
      rintro x ⟨j,hj,hx⟩
      by_cases h : x ∈ E j
      · exact Or.inl ⟨j,hj,h⟩
      · exact Or.inr ⟨j,hj,hx,h⟩
    exact ((below μ s).trans ((good_head g k).subadd (good_head ge k))).trans
      (add_le_add (bound k) (head_cost ge pos low k))
  have h : Monotone (fun k => event U (stack A k)) := by
    simp only [event_stack]
    exact head_mono _
  obtain ⟨B,b,c⟩ := cover U μ free (stack A) h lim (half_pos pos)
  refine ⟨B,?_,by linarith only [c]⟩
  intro x hx
  obtain ⟨j,u⟩ := Set.mem_iUnion.mp hx
  apply b
  apply Set.mem_iUnion.mpr
  refine ⟨j+1,?_⟩
  rw [event_stack]
  exact ⟨j,Nat.lt_succ_self _,sub j u⟩

theorem good_iUnion (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j)) :
    Good U μ (⋃ j, E j) :=
  from_upper fun _ q => head_cover free g (fun j => mono U μ (head_subset E j)) q

theorem iUnion_le (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j))
    {M : ℝ} (bound : ∀ k, mass U μ (head E k) ≤ M) :
    mass U μ (⋃ j, E j) ≤ M := by
  apply le_of_forall_pos_le_add
  intro η pos
  obtain ⟨B,b,c⟩ := head_cover free g bound pos
  exact (above μ b).trans c

theorem finite_approx (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j))
    {η : ℝ} (pos : 0 < η) :
    ∃ k, mass U μ (⋃ j, E j) < mass U μ (head E k) + η := by
  by_contra! h
  have b (k) : mass U μ (head E k) ≤ mass U μ (⋃ j, E j) - η := by
    linarith only [h k]
  linarith only [iUnion_le free g b,pos]

theorem increasing (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j))
    (inc : Monotone E) :
    Tendsto (fun j => mass U μ (E j)) atTop (𝓝 (mass U μ (⋃ j, E j))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨k,p⟩ := finite_approx free g (sub_pos.mpr hb)
    filter_upwards [eventually_ge_atTop k] with j hj
    have s : head E k ⊆ E j := by
      rintro x ⟨i,n,q⟩
      exact inc (n.le.trans hj) q
    exact lt_of_lt_of_le (by linarith only [p]) (mono U μ s)
  · intro b hb
    exact Eventually.of_forall fun j => lt_of_le_of_lt
      (mono U μ (Set.subset_iUnion E j)) hb

theorem good_iInter (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j)) :
    Good U μ (⋂ j, E j) := by
  simpa only [Set.compl_iUnion,compl_compl] using
    (good_iUnion free (fun j => (g j).compl)).compl

theorem decreasing (free : U.toFilter ≤ atTop) (g : ∀ j, Good U μ (E j))
    (dec : Antitone E) :
    Tendsto (fun j => mass U μ (E j)) atTop (𝓝 (mass U μ (⋂ j, E j))) := by
  have inc : Monotone (fun j => (E j)ᶜ) := fun _ _ h => Set.compl_subset_compl.mpr (dec h)
  have t := increasing free (fun j => (g j).compl) inc
  have s := (tendsto_const_nhds (x:=(1:ℝ))).sub t
  have u := good_iUnion free (fun j => (g j).compl)
  rw [← u.complement,Set.compl_iUnion] at s
  simpa only [Good.complement (g _),sub_sub_cancel,compl_compl] using s

end
end Erdos104.Sandwich

/-! Finite maps, marginal identities and domination on actual and
independent role spaces. -/

namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling
open scoped Classical
noncomputable section
variable {X Y : ℕ → Type} {U : Ultrafilter ℕ}

def lift (f : ∀ n, X n → Y n) (x : Space X) : Space Y := fun n => f n (x n)

theorem preimage (U : Ultrafilter ℕ) (f : ∀ n, X n → Y n) (A : Code Y) :
    lift f ⁻¹' event U A = event U (fun n x => A n (f n x)) := rfl

variable [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
  {μ μ' : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {f : ∀ n, X n → Y n}
  {E : Set (Space Y)} {B : Set (Space X)}

def Preserves (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n))
    (f : ∀ n, X n → Y n) :=
  ∀ᶠ n in U.toFilter, ∀ p : Y n → Prop, (μ n).mass (fun x => p (f n x)) = (ν n).mass p

theorem Preserves.val_eq (h : Preserves U μ ν f) (A : Code Y) :
    val U μ (fun n x => A n (f n x)) = val U ν A := by
  apply tendsto_nhds_unique_of_eventuallyEq (converges U μ _) (converges U ν _)
  exact h.mono fun n a => a (A n)

theorem Preserves.good (h : Preserves U μ ν f) (g : Good U ν E) :
    Good U μ (lift f ⁻¹' E) := by
  intro η pos
  obtain ⟨A,B,a,b,c⟩ := g η pos
  refine ⟨fun n x => A n (f n x),fun n x => B n (f n x),?_,?_,?_⟩
  · exact Set.preimage_mono a
  · exact Set.preimage_mono b
  · rw [h.val_eq A,h.val_eq B]
    exact c

variable [∀ n, Nonempty (X n)]

theorem Preserves.mass_eq (h : Preserves U μ ν f) (g : Good U ν E) :
    mass U μ (lift f ⁻¹' E) = mass U ν E := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro η pos
    obtain ⟨A,a,b⟩ := g.upper pos
    rw [← h.val_eq A] at b
    exact (above μ (Set.preimage_mono a : lift f ⁻¹' E ⊆ _)).trans b
  · apply csSup_le ⟨_,vals_zero U ν E⟩
    rintro r ⟨A,s,rfl⟩
    rw [← h.val_eq A]
    exact below μ (Set.preimage_mono s)

def Dominates (U : Ultrafilter ℕ) (μ μ' : ∀ n, Law (X n)) (C : ℝ) :=
  ∀ᶠ n in U.toFilter, ∀ p : X n → Prop, (μ n).mass p ≤ C * (μ' n).mass p

variable {C : ℝ}

omit [∀ n, Nonempty (X n)] in
theorem Dominates.val_le (h : Dominates U μ μ' C) (A : Code X) :
    val U μ A ≤ C * val U μ' A :=
  le_of_tendsto_of_tendsto (converges U μ A) (tendsto_const_nhds.mul (converges U μ' A))
    (h.mono fun _ a => a _)

omit [∀ n, Nonempty (X n)] in
theorem Dominates.mass_le (h : Dominates U μ μ' C) (hc : 0 ≤ C) (E : Set (Space X)) :
    mass U μ E ≤ C * mass U μ' E := by
  apply csSup_le ⟨_,vals_zero U μ E⟩
  rintro r ⟨A,g,rfl⟩
  exact (h.val_le A).trans (mul_le_mul_of_nonneg_left (below μ' g) hc)

theorem Dominates.good (h : Dominates U μ μ' C) (hc : 0 < C) (g : Good U μ' B) :
    Good U μ B := by
  intro η pos
  obtain ⟨A,D,a,b,c⟩ := g _ (div_pos pos hc)
  refine ⟨A,D,a,b,?_⟩
  have t := h.mass_le hc.le (event U D \ event U A)
  rw [(good_internal U μ _).subtract (good_internal U μ _) (a.trans b),
    (good_internal U μ' _).subtract (good_internal U μ' _) (a.trans b),
    internal,internal,internal,internal] at t
  exact t.trans ((le_div_iff₀ hc).mp c |>.trans_eq' (mul_comm _ _))

section Finite
variable {R T : Type} [Fintype R] [Fintype T] (p : Law R) (q : Law T)

def independent : Law (R × T) where
  wt z := p.wt z.1 * q.wt z.2
  nn z := mul_nonneg (p.nn _) (q.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,q.total,mul_one,p.total]

theorem iterated (A : R × T → Prop) :
    (independent p q).mass A = p.avg (fun x => q.mass (fun y => A (x,y))) := by
  unfold Law.mass Law.avg
  rw [Fintype.sum_prod_type]
  simp only [independent,Finset.mul_sum,mul_ite,mul_zero]

theorem independent_box (A : R → Prop) (B : T → Prop) :
    (independent p q).mass (fun z => A z.1 ∧ B z.2) = p.mass A * q.mass B := by
  rw [iterated]
  have s (x) : q.mass (fun y => A x ∧ B y) = q.mass B * Law.yes A x := by
    by_cases a : A x
    · simp [a,Law.yes]
    · simp [a,Law.mass,Law.yes]
  simp only [s,Law.avg_smul,Law.avg_yes]
  exact mul_comm _ _

theorem finite_dom (p' : Law R) (M : ℝ) (h : ∀ x, p.wt x ≤ M * p'.wt x) (A : R → Prop) :
    p.mass A ≤ M*p'.mass A := by
  unfold Law.mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases k : A x <;> simp [k,h x]

end Finite

abbrev ProdSeq (X Y : ℕ → Type) := fun n => X n × Y n

def pairLaw (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n)) : ∀ n, Law (ProdSeq X Y n) :=
  fun n => independent (μ n) (ν n)

def fst (X Y : ℕ → Type) : ∀ n, ProdSeq X Y n → X n := fun _ => Prod.fst
def snd (X Y : ℕ → Type) : ∀ n, ProdSeq X Y n → Y n := fun _ => Prod.snd

omit [∀ n, Nonempty (X n)] in
theorem first (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n)) :
    Preserves U (pairLaw μ ν) μ (fst X Y) := by
  apply Eventually.of_forall
  intro n p
  simpa only [pairLaw,fst,and_true,Law.full,mul_one] using
    independent_box (μ n) (ν n) p (fun _ => True)

omit [∀ n, Nonempty (X n)] in
theorem second (U : Ultrafilter ℕ) (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n)) :
    Preserves U (pairLaw μ ν) ν (snd X Y) := by
  apply Eventually.of_forall
  intro n p
  simpa only [pairLaw,snd,true_and,Law.full,one_mul] using
    independent_box (μ n) (ν n) (fun _ => True) p

def rect (E : Set (Space X)) (F : Set (Space Y)) : Set (Space (ProdSeq X Y)) :=
  (lift (fst X Y) ⁻¹' E) ∩ (lift (snd X Y) ⁻¹' F)

omit [∀ n, Nonempty (X n)] in
theorem val_rect (A : Code X) (D : Code Y) (U : Ultrafilter ℕ)
    (μ : ∀ n, Law (X n)) (ν : ∀ n, Law (Y n)) :
    val U (pairLaw μ ν) (fun n z => A n z.1 ∧ D n z.2) = val U μ A * val U ν D :=
  tendsto_nhds_unique_of_eventuallyEq (converges U _ _)
    ((converges U μ A).mul (converges U ν D))
    (Eventually.of_forall fun n => independent_box (μ n) (ν n) (A n) (D n))

omit [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (X n)] in
theorem rect_order {A A' : Set (Space X)} {D D' : Set (Space Y)}
    (h : A ⊆ A') (k : D ⊆ D') : rect A D ⊆ rect A' D' :=
  Set.inter_subset_inter (Set.preimage_mono h) (Set.preimage_mono k)

omit [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (X n)] in
theorem event_rect (U : Ultrafilter ℕ) (A : Code X) (D : Code Y) :
    event U (fun n (z : X n × Y n) => A n z.1 ∧ D n z.2) = rect (event U A) (event U D) :=
  event_and U (fun n (z : X n × Y n) => A n z.1) (fun n z => D n z.2)

variable [∀ n, Nonempty (Y n)]

theorem good_rect (g : Good U μ B) (h : Good U ν E) :
    Good U (pairLaw μ ν) (rect B E) :=
  ((first U μ ν).good g).inter ((second U μ ν).good h)

theorem mass_rect (g : Good U μ B) (h : Good U ν E) :
    mass U (pairLaw μ ν) (rect B E) = mass U μ B * mass U ν E := by
  have t (η : ℝ) (pos : 0 < η) :
      mass U (pairLaw μ ν) (rect B E) ≤ mass U μ B * mass U ν E + η ∧
      mass U μ B * mass U ν E ≤ mass U (pairLaw μ ν) (rect B E) + η := by
    obtain ⟨A,A',a,b,c⟩ := g _ (half_pos pos)
    obtain ⟨D,D',d,e,f⟩ := h _ (half_pos pos)
    have l := rect_order a d
    have m := rect_order b e
    rw [← event_rect] at l m
    have p := below (pairLaw μ ν) l
    have q := above (pairLaw μ ν) m
    rw [val_rect] at p q
    have p' := mul_le_mul (below μ a) (below ν d) (val_nn U ν D) (nn U μ B)
    have q' := mul_le_mul (above μ b) (above ν e) (nn U ν E) (val_nn U μ A')
    have w := mul_le_of_le_one_right (sub_nonneg.mpr (val_mono U μ (a.trans b))) (val_le U ν D')
    have z := mul_le_of_le_one_left (sub_nonneg.mpr (val_mono U ν (d.trans e))) (val_le U μ A)
    constructor <;> linarith only [p,q,p',q',w,z,c,f]
  exact le_antisymm (le_of_forall_pos_le_add fun η h => (t η h).1)
    (le_of_forall_pos_le_add fun η h => (t η h).2)

def row (H : Set (Space (ProdSeq X Y))) (x : Space X) : Set (Space Y) :=
  {y | (fun n => (x n,y n)) ∈ H}

def col (H : Set (Space (ProdSeq X Y))) (y : Space Y) : Set (Space X) :=
  {x | (fun n => (x n,y n)) ∈ H}

variable {H : Set (Space (ProdSeq X Y))} {M : ℝ}

omit [∀ n, Nonempty (Y n)] in
theorem row_bound (h : ∀ x, mass U ν (row H x) ≤ M) :
    mass U (pairLaw μ ν) H ≤ M := by
  apply csSup_le ⟨_,vals_zero U (pairLaw μ ν) H⟩
  rintro r ⟨A,a,rfl⟩
  let g := fun n (i : X n) => (ν n).mass (fun j => A n (i,j))
  have p : ∀ n, ∃ i, ∀ x, g n x ≤ g n i := by
    intro n
    obtain ⟨i,_,b⟩ := Finset.exists_max_image Finset.univ (g n) Finset.univ_nonempty
    exact ⟨i,fun x => b x (Finset.mem_univ _)⟩
  choose x hx using p
  let B : Code Y := fun n j => A n (x n,j)
  have b : event U B ⊆ row H x := fun y hy => a (show (fun n => (x n,y n)) ∈ event U A from hy)
  apply le_trans _ ((below ν b).trans (h x))
  apply le_of_tendsto_of_tendsto (converges U _ _) (converges U _ _)
  apply Eventually.of_forall
  intro n
  change (independent (μ n) (ν n)).mass (A n) ≤ g n (x n)
  rw [iterated]
  exact ((μ n).avg_mono (hx n)).trans ((μ n).avg_const _).le

omit [∀ n, Nonempty (X n)] in
theorem col_bound (h : ∀ y, mass U μ (col H y) ≤ M) :
    mass U (pairLaw μ ν) H ≤ M := by
  apply csSup_le ⟨_,vals_zero U (pairLaw μ ν) H⟩
  rintro r ⟨A,a,rfl⟩
  let g := fun n (j : Y n) => (μ n).mass (fun i => A n (i,j))
  have p : ∀ n, ∃ j, ∀ y, g n y ≤ g n j := by
    intro n
    obtain ⟨j,_,b⟩ := Finset.exists_max_image Finset.univ (g n) Finset.univ_nonempty
    exact ⟨j,fun y => b y (Finset.mem_univ _)⟩
  choose y hy using p
  let B : Code X := fun n i => A n (i,y n)
  have b : event U B ⊆ col H y := fun x hx => a (show (fun n => (x n,y n)) ∈ event U A from hx)
  apply le_trans _ ((below μ b).trans (h y))
  apply le_of_tendsto_of_tendsto (converges U _ _) (converges U _ _)
  apply Eventually.of_forall
  intro n
  change (independent (μ n) (ν n)).mass (A n) ≤ g n (y n)
  have s : (independent (μ n) (ν n)).mass (A n) = (ν n).avg (g n) := by
    unfold Law.mass Law.avg g
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Law.mass,independent,Finset.sum_mul,ite_mul,zero_mul,mul_comm ((ν n).wt _)]
  rw [s]
  exact ((ν n).avg_mono (hy n)).trans ((ν n).avg_const _).le

end
end Erdos104.Sandwich

#print axioms Erdos104.Sandwich.cover
