import D2Schedule104
import SignedMixed104

/-! Uniform actual records project to degree-weighted role laws.
This is the only law used in the moving two-disk estimates. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster

def pushed (μ : Law X) (j : X → Y) : Law Y where
  wt y := μ.mass (fun x => j x=y)
  nn _ := μ.mass_nonneg _
  total := by
    unfold Law.mass
    rw [sum_comm]
    simpa using μ.total

theorem pushed_mass (μ : Law X) (j : X → Y) (R : Y → Prop) :
    (pushed μ j).mass R = μ.mass (fun x => R (j x)) := by
  change (∑ y, if R y then μ.mass (fun x => j x=y) else 0) = _
  rw [←sum_filter]
  unfold Law.mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : R (j x)
  · rw [if_pos h,sum_eq_single_of_mem (j x) (mem_filter.mpr ⟨mem_univ _,h⟩),if_pos rfl]
    exact fun y _ hy => if_neg (Ne.symm hy)
  rw [if_neg h]
  refine sum_eq_zero fun y hy => if_neg (fun e => ?_)
  exact h (e.symm ▸ (mem_filter.mp hy).2)

theorem pushed_test {K : Type} [Field K] (μ : Law X) (j : X → Y)
    (v : LocalOrder K) (f g : Y → K) (s t δ : ℝ) :
    atypical (pushed μ j) v f g s t δ ↔
      atypical μ v (fun x => f (j x)) (fun x => g (j x)) s t δ := by
  simp only [atypical,pushed_mass,disk]
  rfl

theorem pushed_bound {K P : Type} [Field K] {T : Finset P} (μ : Law X) (j : X → Y)
    (v : P → LocalOrder K) (f g : Y → K) (s t : P→ℝ→ℝ) {δ B : ℝ}
    (pay : Budgeted T (fun p h => atypical (pushed μ j) (v p) f g (s p h) (t p h) δ) B) :
    Budgeted T (fun p h => atypical μ (v p)
      (fun x => f (j x)) (fun x => g (j x)) (s p h) (t p h) δ) B := by
  simpa only [pushed_test] using pay

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem roster_cap {W : Type} [Fintype W] [DecidableEq α] (r : Roster l) (D : A0.Design A s V γ)
    (j : A → W) (w : W → α)
    (live : Role V s (fun e => w (j e)))
    (ne : ∀ e, r.p e ≠ w (j e)) (hγ : 0<γ) (y : W) :
    (pushed (flat A D.links) j).wt y ≤ (3/γ)/(V.card:ℝ) := by
  change (flat A D.links).mass (fun e => j e=y) ≤ _
  rw [flat_mass]
  have unique := r.roleP.unique D live ne
  have sub : (univ.filter (fun e => j e=y)).card ≤ V.card := by
    refine card_le_card_of_injOn r.p (fun e _ => (r.live e).1) ?_
    intro e he f hf eq
    exact unique (Prod.ext eq
      (congrArg w (((mem_filter.mp he).2).trans ((mem_filter.mp hf).2.symm))))
  have pa : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr D.links)
  have nv := D.size
  rw [div_le_div_iff₀ pa nv]
  calc
    _ ≤ (V.card:ℝ)^2 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) nv.le).trans_eq
      (pow_two _).symm
    _ ≤ _ := by
      have m := Erdos104.Anchor.design_mass D
      rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
      linarith only [m]

omit [Fintype X] [Fintype Z] in
theorem marginal_Q [DecidableEq α] (r : Roster l) (D : A0.Design A s V γ)
    (hγ : 0<γ) (y : Y) :
    (pushed (flat A D.links) r.y).wt y ≤ (3/γ)/(V.card:ℝ) :=
  roster_cap r D r.y l.q r.roleQ (fun e => (r.apart e e).1) hγ y

omit [Fintype X] [Fintype Y] in
theorem marginal_R [DecidableEq α] (r : Roster l) (D : A0.Design A s V γ)
    (hγ : 0<γ) (z : Z) :
    (pushed (flat A D.links) r.z).wt z ≤ (3/γ)/(V.card:ℝ) :=
  roster_cap r D r.z l.r r.roleR (fun e => (r.apart e e).2.1) hγ z

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.marginal_Q
#print axioms Erdos104C4.Bridge.pushed_bound
