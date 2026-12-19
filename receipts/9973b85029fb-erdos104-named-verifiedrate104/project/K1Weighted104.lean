import K1Band104
/-! The quantitative version for finite weighted independent samples.
The edge set may be any subset of the allowed band. -/

namespace Erdos104.K1
open Finset Erdos104.Sampling
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] (μ : Law X) (ν : Law Y)

theorem switch (f : X → Y → ℝ) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y)) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cube (f : X → ℝ) (nn : ∀ x, 0 ≤ f x) :
    μ.avg f ^ 3 ≤ μ.avg (fun x => f x ^ 3) := by
  have hn : 0 ≤ μ.avg f := sum_nonneg fun x _ => mul_nonneg (μ.nn _) (nn x)
  let a := μ.avg f
  have u : μ.avg (fun x => (3*a^2)*f x - 2*a^3) ≤ μ.avg (fun x => f x^3) := by
    apply μ.avg_mono
    intro x
    have p : 0 ≤ f x + 2*a := add_nonneg (nn x) (mul_nonneg (by norm_num) hn)
    linarith only [mul_nonneg (sq_nonneg (f x-a)) p]
  rw [μ.avg_sub,μ.avg_smul,μ.avg_const] at u
  exact le_trans (by unfold a; exact le_of_eq (by ring)) u

abbrev Three (X : Type) := Fin 3 → X

def tri (P : X → Prop) (t : Three X) := P (t 0) ∧ P (t 1) ∧ P (t 2)

theorem tripled (P : X → Prop) :
    (μ.iid (Fin 3)).mass (tri P) = μ.mass P^3 := by
  let f := Law.yes P
  have e : Law.yes (tri P) = (fun t : Three X => (f (t 1)*f (t 2))*f (t 0)) := by
    funext t
    by_cases a : P (t 0) <;> by_cases b : P (t 1) <;> by_cases c : P (t 2) <;>
      simp [tri,Law.yes,f,a,b,c]
  rw [← Law.avg_yes,e]
  change (∑ t : Three X, μ.density t * ((f (t 1)*f (t 2))*f (t 0))) = _
  rw [μ.resample 0 (fun t : Three X => (f (t 1)*f (t 2))*f (t 0))]
  simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2:Fin 3) ≠ 0)]
  have v : μ.avg f = μ.mass P := μ.avg_yes P
  change (μ.iid (Fin 3)).avg (fun t => μ.avg fun x => f (t 1)*f (t 2)*f x) = _
  simp only [Law.avg_smul,v,mul_comm _ (μ.mass P)]
  rw [μ.pair (by decide : (1:Fin 3) ≠ 2) (fun i j => f i*f j)]
  have eq (j) : μ.avg (fun i => f i*f j) = μ.mass P * f j := by
    simp only [mul_comm _ (f j),Law.avg_smul,v]
  simp only [eq,Law.avg_smul,v]
  ring

def density (E : X → Y → Prop) := μ.avg fun x => ν.mass (E x)

theorem transpose (E : X → Y → Prop) :
    density μ ν E = density ν μ (fun y x => E x y) := by
  unfold density
  simp only [← Law.avg_yes]
  exact switch μ ν (fun x => Law.yes (E x))

def repeatSide (E : X → Y → Prop) (x : X) (t : Three Y) := tri (E x) t

theorem raise (E : X → Y → Prop) :
    density μ ν E ^ 3 ≤ density μ (ν.iid (Fin 3)) (repeatSide E) := by
  unfold density
  apply (cube μ _ (fun x => ν.mass_nonneg (E x))).trans
  apply le_of_eq
  apply μ.avg_congr
  intro x
  exact (tripled ν _).symm

theorem grid_lower (E : X → Y → Prop) :
    density μ ν E ^ 9 ≤ density (ν.iid (Fin 3)) (μ.iid (Fin 3))
      (fun y x => Grid E (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)) := by
  have p : 0 ≤ density μ ν E := sum_nonneg fun x _ => mul_nonneg (μ.nn _) (ν.mass_nonneg _)
  have g := pow_le_pow_left₀ (pow_nonneg p 3) (raise μ ν E) 3
  rw [← pow_mul,transpose μ _ (repeatSide E)] at g
  have h := raise (ν.iid (Fin 3)) μ (fun y x => repeatSide E x y)
  exact g.trans h

theorem duplicate (R : X → X → Prop) (i j : Fin 3) (ne : i ≠ j) :
    (μ.iid (Fin 3)).mass (fun t => R (t i) (t j)) = density μ μ R := by
  rw [← Law.avg_yes,transpose]
  have h := μ.pair ne (fun x y => Law.yes (R x) y)
  apply h.trans
  unfold density
  simp only [← Law.avg_yes]
  rfl

theorem clashes (R : X → X → Prop) :
    (μ.iid (Fin 3)).mass (fun t => Repeat R (t 0) (t 1) (t 2)) ≤
      3*density μ μ R := by
  unfold Repeat
  apply ((μ.iid _).union _ _).trans
  apply (add_le_add le_rfl ((μ.iid _).union _ _)).trans
  rw [duplicate μ R 0 1 (by decide),duplicate μ R 0 2 (by decide),duplicate μ R 1 2 (by decide)]
  linarith

theorem quantitative {E : X → Y → Prop} {R : X → X → Prop} {S : Y → Y → Prop}
    (forbid : Forbidden E R S) :
    density μ ν E ^ 9 ≤ 3*density μ μ R + 3*density ν ν S := by
  apply (grid_lower μ ν E).trans
  unfold density
  let P := fun x : Three X => Repeat R (x 0) (x 1) (x 2)
  let Q := fun y : Three Y => Repeat S (y 0) (y 1) (y 2)
  have bound (y : Three Y) : (μ.iid (Fin 3)).mass
      (fun x => Grid E (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)) ≤
      (μ.iid _).mass P + Law.yes Q y := by
    by_cases g : Q y
    · rw [Law.yes,if_pos g]
      exact ((μ.iid _).mass_le_one _).trans (le_add_of_nonneg_left ((μ.iid _).mass_nonneg _))
    · rw [Law.yes,if_neg g,add_zero]
      exact (μ.iid _).mono fun _ h => (forbid _ _ _ _ _ _ h).resolve_right g
  apply ((ν.iid _).avg_mono bound).trans
  rw [Law.avg_add,Law.avg_const,Law.avg_yes]
  exact add_le_add (clashes μ R) (clashes ν S)

theorem thin {E : X → Y → Prop} {R : X → X → Prop} {S : Y → Y → Prop}
    (forbid : Forbidden E R S) {κ : ℝ}
    (f : ∀ i, μ.mass (R i) ≤ κ) (g : ∀ j, ν.mass (S j) ≤ κ) :
    density μ ν E ^ 9 ≤ 6*κ := by
  have a : density μ μ R ≤ κ := (μ.avg_mono f).trans (μ.avg_const κ).le
  have b : density ν ν S ≤ κ := (ν.avg_mono g).trans (ν.avg_const κ).le
  linarith only [a,b,quantitative μ ν forbid]

/-- Rare-class hypotheses are charged only for rows and columns
actually incident to E. This does not renormalize either law. -/
theorem thin_on {E : X → Y → Prop} {R : X → X → Prop} {S : Y → Y → Prop}
    (forbid : Forbidden E R S) {κ : ℝ} (hk : 0 ≤ κ)
    (f : ∀ i j, E i j → μ.mass (R i) ≤ κ)
    (g : ∀ i j, E i j → ν.mass (S j) ≤ κ) :
    density μ ν E ^ 9 ≤ 6*κ := by
  let U := fun i k => (∃ j, E i j) ∧ R i k
  let V := fun j l => (∃ i, E i j) ∧ S j l
  have u : Forbidden E U V := by
    intro i j k a b c h
    rcases forbid i j k a b c h with (r|r|r)|(r|r|r)
    · exact Or.inl (Or.inl ⟨⟨a,h.1.1⟩,r⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨⟨a,h.1.1⟩,r⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨⟨a,h.2.1.1⟩,r⟩))
    · exact Or.inr (Or.inl ⟨⟨i,h.1.1⟩,r⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨i,h.1.1⟩,r⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨i,h.1.2.1⟩,r⟩))
  apply thin μ ν u
  · intro i
    by_cases h : ∃ j, E i j
    · obtain ⟨j,q⟩ := h
      exact (μ.mono fun _ p => p.2).trans (f _ _ q)
    · simpa [Law.mass,U,h] using hk
  · intro j
    by_cases h : ∃ i, E i j
    · obtain ⟨i,q⟩ := h
      exact (ν.mono fun _ p => p.2).trans (g _ _ q)
    · simpa [Law.mass,V,h] using hk

end
end Erdos104.K1
