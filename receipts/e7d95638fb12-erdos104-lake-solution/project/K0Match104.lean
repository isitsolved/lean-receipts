import K0Product104

/-! Labels may be infinite. Positive classes are countable and a
cross-role match can be approximated from below by finite class boxes. -/
namespace Erdos104.Sandwich
open Filter Finset Erdos104.Sampling
open scoped Classical
noncomputable section
variable {X Y : ℕ → Type} {U : Ultrafilter ℕ} {I : Type}
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {μ : ∀ n, Law (X n)}

def pieces {Z : Type} (A : I → Set Z) (T : Finset I) : Set Z :=
  {x | ∃ a ∈ T, x ∈ A a}

theorem disjoint_sum {A : I → Set (Space X)} (g : ∀ a, Good U μ (A a))
    (d : ∀ a b, a ≠ b → Disjoint (A a) (A b)) (T : Finset I) :
    Good U μ (pieces A T) ∧ mass U μ (pieces A T) = ∑ a ∈ T, mass U μ (A a) := by
  induction T using Finset.induction_on with
  | empty =>
    have e : pieces A ∅ = ∅ := by ext; simp [pieces]
    rw [e,empty,sum_empty]
    exact ⟨good_empty U μ,rfl⟩
  | @insert a T ha ih =>
    have e : pieces A (insert a T) = A a ∪ pieces A T := by ext; simp [pieces]
    have z : Disjoint (A a) (pieces A T) := by
      rw [Set.disjoint_left]
      rintro x h ⟨b,k,b'⟩
      exact Set.disjoint_left.mp (d a b (fun e => ha (e.symm ▸ k))) h b'
    rw [e,sum_insert ha,(g a).add ih.1 z,ih.2]
    exact ⟨(g a).union ih.1,rfl⟩

theorem large_finite {A : I → Set (Space X)} (g : ∀ a, Good U μ (A a))
    (d : ∀ a b, a ≠ b → Disjoint (A a) (A b)) {η : ℝ} (pos : 0 < η) :
    {a | η < mass U μ (A a)}.Finite := by
  by_contra h
  obtain ⟨n,p⟩ := exists_nat_gt (1/η)
  obtain ⟨T,s,b⟩ := Set.Infinite.exists_subset_card_eq h n
  have l : (n:ℝ)*η ≤ 1 := by
    calc
      _ = ∑ _a ∈ T, η := by rw [sum_const,nsmul_eq_mul,b]
      _ ≤ ∑ a ∈ T, mass U μ (A a) := sum_le_sum fun a k => le_of_lt (s k)
      _ ≤ 1 := (disjoint_sum g d T).2.symm.trans_le (cap U μ _)
  exact (div_lt_iff₀ pos).mp p |>.not_ge l

theorem positives_countable {A : I → Set (Space X)} (g : ∀ a, Good U μ (A a))
    (d : ∀ a b, a ≠ b → Disjoint (A a) (A b)) :
    {a | 0 < mass U μ (A a)}.Countable := by
  have c := Set.countable_iUnion fun n : ℕ =>
    (large_finite g d (by positivity : 0 < 1/((n:ℝ)+1))).countable
  apply c.mono
  intro a ha
  obtain ⟨n,h⟩ := exists_nat_one_div_lt (show 0 < mass U μ (A a) from ha)
  exact Set.mem_iUnion.mpr ⟨n,h⟩

def fiber {Z : Type} (f : Z → I) (a : I) : Set Z := {x | f x = a}

theorem fiber_disjoint {Z : Type} (f : Z → I) (a b : I) (n : a ≠ b) :
    Disjoint (fiber f a) (fiber f b) := by
  rw [Set.disjoint_left]
  exact fun _ h k => n (Eq.trans (Eq.symm h) k)

variable [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {ν : ∀ n, Law (Y n)}
    {f : Space X → I} {g : Space Y → I}

def links (f : Space X → I) (g : Space Y → I) : Set (Space (ProdSeq X Y)) :=
  {z | f (lift (fst X Y) z) = g (lift (snd X Y) z)}

def boxes (f : Space X → I) (g : Space Y → I) (a : I) :=
  rect (fiber f a) (fiber g a)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem boxes_disjoint (f : Space X → I) (g : Space Y → I) (a b : I) (n : a ≠ b) :
    Disjoint (boxes f g a) (boxes f g b) := by
  rw [Set.disjoint_left]
  exact fun _ h k => Set.disjoint_left.mp (fiber_disjoint f a b n) h.1 k.1

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem boxes_match (f : Space X → I) (g : Space Y → I) (T : Finset I) :
    pieces (boxes f g) T ⊆ links f g := by
  rintro x ⟨_,_,h,k⟩
  exact Eq.trans h (Eq.symm k)

theorem finite_match (a : ∀ i, Good U μ (fiber f i)) (b : ∀ i, Good U ν (fiber g i))
    (good : Good U (pairLaw μ ν) (links f g)) {η : ℝ} (pos : 0 < η) :
    ∃ T : Finset I, (∀ i ∈ T, η < mass U μ (fiber f i)) ∧
      Good U (pairLaw μ ν) (pieces (boxes f g) T) ∧
      mass U (pairLaw μ ν) (links f g \ pieces (boxes f g) T) ≤ η ∧
      mass U (pairLaw μ ν) (links f g) ≤
        (∑ i ∈ T, mass U μ (fiber f i) * mass U ν (fiber g i)) + η := by
  let c := large_finite a (fiber_disjoint f) pos
  let T := c.toFinset
  have h := disjoint_sum (A:=boxes f g) (fun i => good_rect (a i) (b i)) (boxes_disjoint f g) T
  have z : mass U (pairLaw μ ν) (links f g \ pieces (boxes f g) T) ≤ η := by
    apply col_bound
    intro y
    by_cases e : g y ∈ T
    · have t : col (links f g \ pieces (boxes f g) T) y ⊆ ∅ := by
        rintro x ⟨hx,n⟩
        exact (n ⟨g y,e,hx,rfl⟩).elim
      exact (mono U μ t).trans ((empty U μ).trans_le pos.le)
    · have l : mass U μ (fiber f (g y)) ≤ η :=
        le_of_not_gt fun p => e (c.mem_toFinset.mpr p)
      exact (mono U μ (fun _ h => h.1)).trans l
  refine ⟨T,fun _ m => c.mem_toFinset.mp m,h.1,z,?_⟩
  rw [good.subtract h.1 (boxes_match f g T),h.2] at z
  simp only [boxes,mass_rect (a _) (b _)] at z
  linarith only [z]

theorem shared {σ : ∀ n, Law (ProdSeq X Y n)} {C : ℝ} (hc : 0 < C)
    (dom : Dominates U σ (pairLaw μ ν) C)
    (a : ∀ i, Good U μ (fiber f i)) (b : ∀ i, Good U ν (fiber g i))
    {H : Set (Space (ProdSeq X Y))} (gH : Good U σ H)
    (match_on : H ⊆ links f g) (pos : 0 < mass U σ H) :
    ∃ i, 0 < mass U μ (fiber f i) ∧ 0 < mass U ν (fiber g i) ∧
      0 < mass U σ (H ∩ boxes f g i) := by
  let η := mass U σ H/(2*C)
  have e : 0 < η := by unfold η; positivity
  let c := large_finite a (fiber_disjoint f) e
  let T := c.toFinset
  let G := fun i => H ∩ boxes f g i
  have u (i) : Good U σ (G i) := gH.inter (dom.good hc (good_rect (a i) (b i)))
  have d (i j) (n : i ≠ j) : Disjoint (G i) (G j) :=
    (boxes_disjoint f g i j n).mono Set.inter_subset_right Set.inter_subset_right
  obtain ⟨m,k⟩ := disjoint_sum u d T
  have s : pieces G T ⊆ H := by
    rintro x ⟨_,_,p,_⟩
    exact p
  have z : mass U (pairLaw μ ν) (H \ pieces G T) ≤ η := by
    apply col_bound
    intro y
    by_cases p : g y ∈ T
    · have t : col (H \ pieces G T) y ⊆ ∅ := by
        rintro x ⟨hx,n⟩
        exact (n ⟨g y,p,hx,match_on hx,rfl⟩).elim
      exact (mono U μ t).trans ((empty U μ).trans_le e.le)
    · have l : mass U μ (fiber f (g y)) ≤ η :=
        le_of_not_gt fun w => p (c.mem_toFinset.mpr w)
      apply le_trans _ l
      apply mono
      intro x h
      exact match_on h.1
  have loss := (dom.mass_le hc.le _).trans (mul_le_mul_of_nonneg_left z hc.le)
  rw [gH.subtract m s,k] at loss
  have cut : C*η=mass U σ H/2 := by unfold η; field_simp
  have l : 0 < ∑ i ∈ T, mass U σ (G i) := by linarith only [loss,cut,pos]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ T, 0 < mass U σ (G i) := by
    by_contra! no
    exact l.not_ge (sum_nonpos no)
  have g₀ : 0 < mass U μ (fiber f i) :=
    e.trans (show η < mass U μ (fiber f i) from c.mem_toFinset.mp hi)
  refine ⟨i,g₀,?_,hi'⟩
  have k' := hi'.trans_le ((mono U σ (Set.inter_subset_right (s:=H) (t:=boxes f g i))).trans
    (dom.mass_le hc.le _))
  rw [boxes,mass_rect (a i) (b i)] at k'
  exact pos_of_mul_pos_right (pos_of_mul_pos_right k' hc.le) g₀.le

end
end Erdos104.Sandwich
#print axioms Erdos104.Sandwich.shared
