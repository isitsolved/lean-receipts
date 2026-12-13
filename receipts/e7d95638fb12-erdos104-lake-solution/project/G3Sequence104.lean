import G3Stage104

/-! Sequence adapter, with all shrinking-budget assumptions kept explicit.
A separate margin S_n>0 is used rather than dividing by a varying width. -/

namespace Erdos104.Sampling.Sweep
open Finset Filter
open scoped Classical
noncomputable section

structure Stage (P : Type) where
  S : Finset P
  L : P → Finset Tile
  grid : ∀ p ∈ S, Grid (L p)
  E : P → Finset ℝ
  D2 : P → ℝ → Prop
  C4 : P → ℝ → Prop
  bD : ℝ
  bC : ℝ
  tests : ℕ → P → ℝ → Prop
  tails : ℕ → P → ℝ → Prop
  cost : ℕ → ℝ
  fees : ℕ → ℝ

namespace Stage
variable {P : Type} (F : Stage P)

def extent : ℝ := ∑ p ∈ F.S, ∑ i ∈ F.L p, len i

def ready (A : ℝ) : Prop :=
  0 < A ∧ 4*A ≤ F.extent ∧ F.bD + F.bC ≤ A ∧
  Budgeted F.S F.D2 F.bD ∧ Budgeted F.S F.C4 F.bC

def fits (k : ℕ) : Prop :=
  Budgeted F.S F.D2 F.bD ∧ Budgeted F.S F.C4 F.bC ∧
  (∀ j < k, Budgeted F.S (F.tests j) (F.cost j) ∧ Budgeted F.S (F.tails j) (F.fees j)) ∧
  F.bD + F.bC + (∑ j ∈ range k, F.cost j) + (∑ j ∈ range k, F.fees j) < F.extent

def base (y : P × ℝ) : Prop :=
  y.1 ∈ F.S ∧ (∃ i ∈ F.L y.1, free i y.2) ∧ y.2 ∉ F.E y.1 ∧
  ¬F.D2 y.1 y.2 ∧ ¬F.C4 y.1 y.2

def pass (y : P × ℝ) (j : ℕ) : Prop :=
  F.base y ∧ ¬F.tests j y.1 y.2 ∧ ¬F.tails j y.1 y.2

theorem now {k : ℕ} (h : F.fits k) : ∃ y, ∀ j < k, F.pass y j := by
  obtain ⟨d,c,t,r⟩ := h
  obtain ⟨p,hp,i,hi,s,hs,e,d',c',ok⟩ := finite_stage F.L F.grid F.E d c F.tests F.tails
    F.cost F.fees (range k) (fun j hj => (t j (mem_range.mp hj)).1)
    (fun j hj => (t j (mem_range.mp hj)).2) r
  exact ⟨(p,s),fun j hj => ⟨⟨hp,⟨i,hi,hs⟩,e,d',c'⟩,ok j (mem_range.mpr hj)⟩⟩

theorem room {k : ℕ} {A : ℝ} (ready : F.ready A)
    (tests : ∀ j < k, Budgeted F.S (F.tests j) (F.cost j) ∧
      Budgeted F.S (F.tails j) (F.fees j) ∧ F.cost j ≤ (1/((k:ℝ)+1))*A)
    (tails : ∑ j ∈ range k, F.fees j ≤ A) : F.fits k := by
  obtain ⟨ap,ext,bc,d,c⟩ := ready
  refine ⟨d,c,fun j hj => ⟨(tests j hj).1,(tests j hj).2.1⟩,?_⟩
  have head : ∑ j ∈ range k, F.cost j ≤ A := by
    calc
      _ ≤ ∑ _j ∈ range k, (1/((k:ℝ)+1))*A :=
        sum_le_sum fun j hj => (tests j (mem_range.mp hj)).2.2
      _ ≤ A := by
        rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
        apply mul_le_of_le_one_left ap.le
        rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
        linarith
  linarith only [ap,ext,bc,tails,head]

end Stage

/-- A diagonal choice on a sequence with variable place spaces. Head
costs are small only for fixed j, and tails need only a bound for each
fixed prefix. Neither is summed over all natural numbers at any N. -/
theorem stage_sequence {P : ℕ → Type} [∀ n, Nonempty (P n)]
    (F : ∀ n, Stage (P n)) (A : ℕ → ℝ)
    (widths : ∀ᶠ n in atTop, (F n).ready (A n))
    (fixed : ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      Budgeted (F n).S ((F n).tests j) ((F n).cost j) ∧
      Budgeted (F n).S ((F n).tails j) ((F n).fees j) ∧ (F n).cost j ≤ ε*A n)
    (tails : ∀ k : ℕ, ∀ᶠ n in atTop, ∑ j ∈ range k, (F n).fees j ≤ A n) :
    ∃ y : ∀ n, P n × ℝ, ∀ j, ∀ᶠ n in atTop, (F n).pass (y n) j := by
  apply diagonal (Y:=fun n => P n × ℝ) (fun n => (F n).pass)
  intro k
  have h : ∀ᶠ n in atTop, ∀ j ∈ range k,
      Budgeted (F n).S ((F n).tests j) ((F n).cost j) ∧
      Budgeted (F n).S ((F n).tails j) ((F n).fees j) ∧
        (F n).cost j ≤ (1/((k:ℝ)+1))*A n :=
    (eventually_all_finset (range k)).mpr fun j _ => fixed j _ (by positivity)
  filter_upwards [widths,h,tails k] with n r ft t
  exact (F n).now ((F n).room r (fun j hj => ft j (mem_range.mpr hj)) t)

end
end Erdos104.Sampling.Sweep
