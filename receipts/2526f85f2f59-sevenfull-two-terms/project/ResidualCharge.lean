import StepCharge

/-!
A residual charge for each edge after the cuts below j have
been paid. An edge crossing j decreases the aggregate by at least
stepCost R j. This makes the proof of the class bound inductive
without summing an explicit series of cuts.
-/
noncomputable section
namespace Prizmic

def reserve (R j a b : ℕ) : ℝ :=
  ((max j (max a b) - max j (min a b) : ℕ) : ℝ) * stepCost R (min a b)

def aggregate (R j : ℕ) (es : Edges) : ℝ :=
  (es.map fun p => reserve R j p.1 p.2).sum

theorem reserve_symm (R j a b : ℕ) : reserve R j a b = reserve R j b a := by
  unfold reserve
  rw [max_comm a b, min_comm a b]

theorem reserve_nonneg (R j a b : ℕ) : 0 ≤ reserve R j a b :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _ _)

theorem reserve_bound {R a b : ℕ} (j : ℕ) (hR : 10 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hc : cost R a b ≤ 1) : reserve R j a b ≤ cost R a b := by
  wlog h : a ≤ b generalizing a b
  · rw [reserve_symm, cost_symm]
    exact this hb ha (by rwa [cost_symm]) (by omega)
  refine le_trans ?_ (step_charge hR ha h hc)
  unfold reserve
  rw [min_eq_left h, max_eq_right h, ← Nat.cast_sub h]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : max j b - max j a ≤ b-a)) (step_nonneg _ _)

theorem aggregate_bound {R n m : ℕ} {E : Edges} (j : ℕ) (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) : aggregate R j (ends E) ≤ 1 := by
  have hR' : 2 ≤ R := by omega
  refine le_trans ?_ (totalCost_budget hR' hv hc)
  have hl : ∀ p ∈ ends E, reserve R j p.1 p.2 ≤ cost R p.1 p.2 :=
    fun _ hp => reserve_bound j hR (ends_positive hp).1 (ends_positive hp).2
      (edge_budget hR' hv hc hp)
  generalize ends E = es at hl ⊢
  induction es with
  | nil => simp [aggregate,totalCost]
  | cons p es ih =>
    exact add_le_add (hl p (by simp)) (ih (fun q hq => hl q (by simp [hq])))

theorem reserve_mono (R j a b : ℕ) : reserve R (j+1) a b ≤ reserve R j a b := by
  unfold reserve
  apply mul_le_mul_of_nonneg_right _ (step_nonneg _ _)
  exact_mod_cast (by omega : max (j+1) (max a b) - max (j+1) (min a b) ≤
    max j (max a b) - max j (min a b))

theorem reserve_drop (R j a b : ℕ) (h : (a ≤ j ∧ j < b) ∨ (b ≤ j ∧ j < a)) :
    reserve R (j+1) a b + stepCost R j ≤ reserve R j a b := by
  have hm : min a b ≤ j := by omega
  have hx : max j (max a b) - max j (min a b) =
      (max (j+1) (max a b) - max (j+1) (min a b))+1 := by omega
  unfold reserve
  rw [hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact add_le_add le_rfl (step_decreases R hm)

theorem aggregate_drop (R j : ℕ) (es : Edges)
    (h : ∃ p ∈ es, (p.1 ≤ j ∧ j < p.2) ∨ (p.2 ≤ j ∧ j < p.1)) :
    aggregate R (j+1) es + stepCost R j ≤ aggregate R j es := by
  have hm : ∀ ls : Edges, aggregate R (j+1) ls ≤ aggregate R j ls := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons p ls ih => exact add_le_add (reserve_mono R j p.1 p.2) ih
  induction es with
  | nil => simp at h
  | cons p es ih =>
    obtain ⟨q,hq,hs⟩ := h
    change (reserve R (j+1) p.1 p.2 + aggregate R (j+1) es) + stepCost R j ≤
      reserve R j p.1 p.2 + aggregate R j es
    rcases List.mem_cons.mp hq with rfl|ht
    · linarith only [reserve_drop R j _ _ hs, hm es]
    · linarith only [reserve_mono R j p.1 p.2, ih ⟨q,ht,hs⟩]

theorem crossing_exists {E : Edges} {x y j : ℕ} (w : Walk E x y)
    (hx : degree E x ≤ j) (hy : j < degree E y) :
    ∃ p ∈ ends E, (p.1 ≤ j ∧ j < p.2) ∨ (p.2 ≤ j ∧ j < p.1) := by
  by_contra! h
  have hsame : degree E x ≤ j ↔ degree E y ≤ j := by
    clear hx hy
    induction w with
    | refl => exact Iff.rfl
    | rev _ ih => exact ih.symm
    | join _ _ ih jh => exact ih.trans jh
    | @edge x y hxy =>
      have hp : (degree E x, degree E y) ∈ ends E :=
        List.mem_map.mpr ⟨(x,y),hxy,rfl⟩
      specialize h _ hp
      dsimp only at h
      omega
  exact (Nat.not_le_of_gt hy) (hsame.mp hx)

theorem aggregate_small {R n m d x y : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) (w : Walk E x y)
    (hx : degree E x ≤ R) (hy : degree E y = d) (hd : 1 ≤ d) :
    aggregate R (d-1) (ends E) < (d:ℝ)*stepCost R d := by
  by_cases hlo : d ≤ R+1
  · exact (aggregate_bound (d-1) hR hv hc).trans_lt
      ((class_above_one hR).trans_le (class_decreases R hd hlo))
  have htop : ∀ j : ℕ, R ≤ j → j < d →
      aggregate R j (ends E) < ((j+1:ℕ):ℝ)*stepCost R (j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => (aggregate_bound R hR hv hc).trans_lt (class_above_one hR)
    | succ j hj ih =>
      intro hjd
      have hex := crossing_exists (j:=j) w (by omega) (by omega)
      have h₁ := aggregate_drop R j _ hex
      have h₂ := step_decreases (i:=j) (j:=j+1) R (by omega)
      linarith only [h₁,h₂,class_difference R (j+1), ih (by omega)]
  specialize htop (d-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel hd] at htop

theorem reserve_at_class {a b d : ℕ} (R : ℕ) (h : ¬(a=d ↔ b=d)) :
    stepCost R d ≤ reserve R (d-1) a b := by
  have hm : min a b ≤ d := by omega
  have h₁ : 1 ≤ max (d-1) (max a b) - max (d-1) (min a b) := by omega
  unfold reserve
  exact (step_decreases R hm).trans (le_mul_of_one_le_left (step_nonneg _ _)
    (by exact_mod_cast h₁))

end Prizmic
end

#print axioms Prizmic.aggregate_small
#print axioms Prizmic.reserve_at_class
