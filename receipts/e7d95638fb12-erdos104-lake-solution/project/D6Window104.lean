import D6Scalar104

/-! From a positive excess in D6 to a single sequence of actual layers
passing each fixed test eventually. Endpoints are not sampled. -/
namespace Erdos104.D6
open Finset Filter Erdos104.Sampling.Sweep
open scoped Classical
noncomputable section

structure Layers (P : Type) where
  raw : Stage P
  d : P → ℝ → ℝ
  e : P → ℝ → ℝ
  positive : ∀ p ∈ raw.S, ∀ i ∈ raw.L p, ∀ s, free i s → 0 < s
  stable : ∀ p ∈ raw.S, ∀ i ∈ raw.L p, ∀ s, free i s → s ∉ raw.E p →
    d p s = d p (mid i) ∧ e p s = e p (mid i)

namespace Layers
variable {P : Type} (R : Layers P) (b ρ : ℝ)

def all := R.raw.S.sigma R.raw.L
def wt (x : Σ _ : P, Tile) := len x.2
def dx (x : Σ _ : P, Tile) := R.d x.1 (mid x.2)
def ex (x : Σ _ : P, Tile) := R.e x.1 (mid x.2)

def keep : Stage P where
  S := R.raw.S
  L p := (R.raw.L p).filter fun i => window b ρ (R.d p (mid i)) (R.e p (mid i))
  grid p hp := (R.raw.grid p hp).smaller (filter_subset _ _)
  E := R.raw.E
  D2 := R.raw.D2
  C4 := R.raw.C4
  bD := R.raw.bD
  bC := R.raw.bC
  tests := R.raw.tests
  tails := R.raw.tails
  cost := R.raw.cost
  fees := R.raw.fees

theorem extent :
    (R.keep b ρ).extent = length R.all wt R.dx R.ex b ρ := by
  unfold Stage.extent keep length all
  rw [sum_sigma]
  simp only [sum_filter,dx,ex,wt]
  rfl

theorem chosen {y : P × ℝ} (h : (R.keep b ρ).base y) :
    0 < y.2 ∧ window b ρ (R.d y.1 y.2) (R.e y.1 y.2) := by
  obtain ⟨hp,⟨i,hi,hs⟩,hy,_⟩ := h
  obtain ⟨hi,q⟩ := mem_filter.mp hi
  obtain ⟨j,k⟩ := R.stable y.1 hp i hi y.2 hs hy
  rw [j,k]
  exact ⟨R.positive y.1 hp i hi y.2 hs,q⟩

theorem room {a c S : ℝ} (h : Inputs R.all wt R.dx R.ex a b c S)
    (hc : 0 < c) (hs : 0 < S) (hp : 0 ≤ ρ) (tiny : ρ*total R.all wt R.dx ≤ c*a*S/8)
    (small : R.raw.bD+R.raw.bC ≤ c*a*S/64)
    (d2 : Budgeted R.raw.S R.raw.D2 R.raw.bD) (c4 : Budgeted R.raw.S R.raw.C4 R.raw.bC) :
    (R.keep b ρ).ready (c*a*S/64) := by
  have z := h.pos
  refine ⟨by positivity,?_,small,d2,c4⟩
  rw [R.extent]
  linarith only [h.candidate hp tiny]

theorem inherited {y : P × ℝ} {j : ℕ} (h : (R.keep b ρ).pass y j) : R.raw.pass y j := by
  obtain ⟨⟨hp,⟨i,hi,hs⟩,z⟩,t⟩ := h
  exact ⟨⟨hp,⟨i,(mem_filter.mp hi).1,hs⟩,z⟩,t⟩

end Layers

variable {P : ℕ → Type} (R : ∀ n, Layers (P n))

def gapAt (n : ℕ) (y : P n × ℝ) :=
  (R n).d y.1 y.2 + ((R n).d y.1 y.2)^2 - (R n).e y.1 y.2

/-- This is the unresolved D4–D5 assertion, at the weak strength
sufficient here. The e-values must already use the fixed shrunk argument
t*h, with 0<t<1. In particular this does NOT follow from stage_sequence. -/
def Nonlinear (b : ℝ) : Prop :=
  ∀ y : ∀ n, P n × ℝ, (∀ j, ∀ᶠ n in atTop, (R n).raw.pass (y n) j) →
    (∀ᶠ n in atTop, 0 < (y n).2 ∧ b ≤ (R n).d (y n).1 (y n).2) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, gapAt R n (y n) ≤ ε

open Layers

theorem close [∀ n, Nonempty (P n)] (S : ℕ → ℝ) {a b c ρ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 0 < ρ)
    (data : ∀ᶠ n in atTop,
      0 < S n ∧ Inputs (R n).all wt (R n).dx (R n).ex a b c (S n) ∧
      ρ*total (R n).all wt (R n).dx ≤ c*a*S n/8 ∧
      (R n).raw.bD + (R n).raw.bC ≤ c*a*S n/64 ∧
      Budgeted (R n).raw.S (R n).raw.D2 (R n).raw.bD ∧
      Budgeted (R n).raw.S (R n).raw.C4 (R n).raw.bC)
    (fixed : ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      Budgeted (R n).raw.S ((R n).raw.tests j) ((R n).raw.cost j) ∧
      Budgeted (R n).raw.S ((R n).raw.tails j) ((R n).raw.fees j) ∧
        (R n).raw.cost j ≤ ε*(c*a*S n/64))
    (tails : ∀ k : ℕ, ∀ᶠ n in atTop, ∑ j ∈ range k, (R n).raw.fees j ≤ c*a*S n/64)
    (nonlinear : Nonlinear R b) : False := by
  have widths : ∀ᶠ n in atTop, ((R n).keep b ρ).ready (c*a*S n/64) := by
    filter_upwards [data] with n g
    obtain ⟨hs,h,t,d,u,v⟩ := g
    exact (R n).room b ρ h hc hs hp.le t d u v
  obtain ⟨y,hy⟩ := stage_sequence (fun n => (R n).keep b ρ) (fun n => c*a*S n/64)
    widths fixed tails
  have tests : ∀ j, ∀ᶠ n in atTop, (R n).raw.pass (y n) j :=
    fun j => (hy j).mono fun n h => (R n).inherited b ρ h
  have high : ∀ᶠ n in atTop,
      (0 < (y n).2 ∧ b ≤ (R n).d (y n).1 (y n).2) ∧ ρ*b < gapAt R n (y n) := by
    filter_upwards [hy 0] with n h
    obtain ⟨s,i,j⟩ := (R n).chosen b ρ h.1
    exact ⟨⟨s,i⟩,j⟩
  have low := nonlinear y tests (high.mono fun _ h => h.1) (ρ*b) (mul_pos hp hb)
  exact low (high.mono fun _ h => h.2.not_ge)

end
end Erdos104.D6
