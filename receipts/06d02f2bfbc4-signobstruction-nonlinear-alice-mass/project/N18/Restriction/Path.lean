import N18.Restriction.Geometry

/-!
# A path constraint on arbitrary exact one-bit strategies

For every fixed half-circle of Bob settings, almost no seed can give the
negative Alice output on both steered directions along the entire path.
We only use outer measures and the Born law for a fixed pair of inputs.
-/
namespace N18.Restriction
open MeasureTheory Real Filter
noncomputable section
variable {p : ℝ} (hp : 1/2 < p) (hq : p < 1)

theorem born_formula (u v : Direction) (a b : Bool) :
    born p u v a b =
      (1 + sign a * bias p * u.z + sign b * bias p * v.z +
        sign a * sign b * (u.z * v.z + scale p * (u.x * v.x - u.y * v.y))) / 4 := rfl

theorem nearby (v w : Direction) (b : Bool) :
    born p (steer hp hq v b) w false b =
      scale p^2 * (1-dot v w) / (4*den p v b) := by
  have h := den_pos hp hq v b
  rw [born_formula]
  simp only [steer, dot]
  field_simp
  cases b <;> norm_num [den,sign] <;> rw [scale_sq hp hq] <;> ring

theorem nearby_le (v w : Direction) (b : Bool) :
    born p (steer hp hq v b) w false b ≤ 1-dot v w := by
  have h := den_pos hp hq v b
  have hc : 0 ≤ bias p := by unfold bias; linarith
  have h₁ : 1 - bias p ≤ den p v b := by
    have hv := v.z_bounds
    cases b <;> norm_num [den,sign] <;> nlinarith
  have h₂ : scale p^2 ≤ 4*den p v b := by
    nlinarith only [h,h₁,scale_sq hp hq,sq_nonneg (1-bias p)]
  rw [nearby, div_le_iff₀ (by positivity), mul_comm (1-dot v w)]
  exact mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (dot_bounds v w).2)

theorem flip_steer (v : Direction) :
    steer hp hq v.neg true = steer hp hq v false := by
  simp [steer, sign, den, Direction.neg]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Strategy Ω}

def both (f : Strategy Ω) (v : Direction) (ω : Ω) :=
  ∀ b, f.alice ω (steer hp hq v b) = false

def wrong (f : Strategy Ω) (v w : Direction) (b : Bool) : Set Ω :=
  {ω | f.outcome (steer hp hq v b) w ω = (false,b)}

omit [IsProbabilityMeasure μ] in
theorem wrong_zero (sim : Simulates p μ f) (v : Direction) (b : Bool) :
    μ.real (wrong hp hq f v v b) = 0 := by
  unfold wrong
  rw [sim.2.2.2, nearby, dot_self]
  simp

omit [MeasurableSpace Ω] in
theorem two_messages (ω : Ω) (v : Direction)
    (h : both hp hq f v ω) (ht : ω ∉ wrong hp hq f v v true)
    (hf : ω ∉ wrong hp hq f v v false) :
    f.message ω (steer hp hq v true) ≠ f.message ω (steer hp hq v false) ∧
    f.bob ω (f.message ω (steer hp hq v false)) v = true := by
  simp only [wrong, Set.mem_ofPred_eq, Strategy.outcome, Prod.mk.injEq, h _, true_and] at ht hf
  exact ⟨fun he => ht (he ▸ (Bool.eq_true_of_not_eq_false hf) : _), Bool.eq_true_of_not_eq_false hf⟩

def throughout (f : Strategy Ω) (v : ℝ → Direction) (ω : Ω) :=
  ∀ t, both hp hq f (v t) ω

def change (f : Strategy Ω) (v : ℝ → Direction) (t r : ℝ) : Set Ω :=
  {ω | throughout hp hq f v ω ∧
    f.message ω (steer hp hq (v t) true) ≠ f.message ω (steer hp hq (v r) true)}

theorem two_values (a b c : Bool) (h : a ≠ b) (k : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem change_le (sim : Simulates p μ f) (v : ℝ → Direction) (t r : ℝ) :
    μ.real (change hp hq f v t r) ≤ 1-dot (v t) (v r) := by
  let E := wrong hp hq f (v r) (v r)
  have sub : change hp hq f v t r ⊆
      wrong hp hq f (v t) (v r) true ∪ (E true ∪ E false) := by
    rintro ω ⟨ha,hm⟩
    by_cases h : ω ∈ E true ∪ E false
    · exact Or.inr h
    obtain ⟨hd,hb⟩ := two_messages hp hq ω (v r) (ha r)
      (fun ht => h (Or.inl ht)) (fun hf => h (Or.inr hf))
    have hh := two_values _ _ _ hm hd
    left
    change (f.alice ω _, f.bob ω (f.message ω _) _) = _
    rw [ha t true, hh, hb]
  have hz : μ.real (E true ∪ E false) = 0 :=
    measureReal_union_null (wrong_zero hp hq sim _ _) (wrong_zero hp hq sim _ _)
  refine le_trans (measureReal_mono sub) ((measureReal_union_le _ _).trans ?_)
  rw [hz, add_zero]
  unfold wrong
  rw [sim.2.2.2]
  exact nearby_le hp hq _ _ _

theorem dyadic (sim : Simulates p μ f) (v : ℝ → Direction)
    (hv : ∀ t r, 1-dot (v t) (v r) ≤ (t-r)^2) (n : ℕ) (t r : ℝ) :
    μ.real (change hp hq f v t r) ≤ (1/2:ℝ)^n * (t-r)^2 := by
  induction n generalizing t r with
  | zero => simpa using (change_le hp hq sim v t r).trans (hv t r)
  | succ n ih =>
    let m := (t+r)/2
    have sub : change hp hq f v t r ⊆ change hp hq f v t m ∪ change hp hq f v m r := by
      rintro ω ⟨ha,hd⟩
      by_cases he : f.message ω (steer hp hq (v t) true) = f.message ω (steer hp hq (v m) true)
      · exact Or.inr ⟨ha, fun h => hd (he.trans h)⟩
      · exact Or.inl ⟨ha, he⟩
    refine le_trans (measureReal_mono sub) ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add (ih t m) (ih m r)).trans (le_of_eq ?_)
    unfold m
    rw [pow_succ]
    ring

theorem avoid_path (sim : Simulates p μ f) (v : ℝ → Direction)
    (hv : ∀ t r, 1-dot (v t) (v r) ≤ (t-r)^2) (hend : v π = (v 0).neg) :
    ∀ᵐ ω ∂μ, ¬ throughout hp hq f v ω := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const ((0-π)^2)
  have hz := ge_of_tendsto hlim (Eventually.of_forall
    (fun n => dyadic hp hq sim v hv n 0 π))
  rw [zero_mul] at hz
  let E := wrong hp hq f (v 0) (v 0)
  have sub : {ω | ¬ ¬ throughout hp hq f v ω} ⊆
      change hp hq f v 0 π ∪ (E true ∪ E false) := by
    intro ω h
    have ha := not_not.mp (show ¬ ¬ throughout hp hq f v ω from h)
    by_cases he : ω ∈ E true ∪ E false
    · exact Or.inr he
    refine Or.inl ⟨ha, ?_⟩
    rw [hend, flip_steer]
    exact (two_messages hp hq ω _ (ha 0)
      (fun ht => he (Or.inl ht)) (fun hf => he (Or.inr hf))).1
  have hm : μ.real (E true ∪ E false) = 0 :=
    measureReal_union_null (wrong_zero hp hq sim _ _) (wrong_zero hp hq sim _ _)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  exact (measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (by rw [hm, add_zero]; exact hz))

end
end N18.Restriction

