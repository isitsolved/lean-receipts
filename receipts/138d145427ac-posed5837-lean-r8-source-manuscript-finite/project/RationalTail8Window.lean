import RationalTail8Family
import RowAffineTrace8

/-! Common finite data and scales for both branches of §§12–13. -/
noncomputable section
open Filter Polynomial Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
namespace Trinomial.RationalTail

structure TraceWindow where
  H : ℕ
  p : ℕ
  k : ℕ
  N : ℕ
  s : ℤ
  W : ℤ[X]
  L : ℤ
  c : ℝ
  ℓ : ℝ
  t : ℝ
  B : ℝ
  ε : ℝ
  U : ℝ
  hH : 90 ≤ H
  hr : (p,s,N,k) ∈ remaining
  ha : Side p s N k W
  hw : k*H^6 < N
  hc : 0 < c
  hl : 0 < ℓ
  hL : 0 < (L:ℝ)
  h15 : ∀ n : ℕ, |fourier W L n|+|sample W L n| ≤ U*(1+n)^2
  h16 : Approx16 (H^6) (dint W) (yint W) (fourier W L) (2*L*c) t ℓ ε
  h18 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |(dint W n:ℝ)-t| ≤ B
  ht : 0 ≤ t
  hu : t ≤ 2/3
  hb : B+|t| ≤ (2:ℝ)^H

namespace TraceWindow
variable (z : TraceWindow)
def affine := Affine (z.H^6) (fun n => (dint z.W n:ℝ))

def rank : Prop :=
  ¬ z.affine → ∃ (Q δ u : ℤ) (κ g₀ : ℝ),
    IsCoprime Q z.L ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ z.H^6 → Q ∣ sint z.W n - δ) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ z.H^6 → Q ∣ z.L*dint z.W n - u) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ z.H^6 → |2*n/z.ℓ*(fourier z.W z.L n-g₀)| ≤ κ) ∧
    32*z.B*(z.ε+κ) < (Q:ℝ)^2

def E := traceTolerance z.H z.L z.ℓ z.B z.U z.ε
def δ := z.ℓ/2*z.ε
lemma one_le : 1 ≤ z.H^6 := Nat.one_le_pow 6 _ (by have := z.hH;omega)
lemma hU : 0 ≤ z.U := by
  simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (z.h15 0)
lemma hB : 0 ≤ z.B := (abs_nonneg _).trans (z.h18 1 le_rfl z.one_le)
lemma hε : 0 ≤ z.ε := (abs_nonneg _).trans (z.h16 1 le_rfl z.one_le)
lemma hE : 0 ≤ z.E := by
  have := z.hB
  have := z.hε
  have := z.hU
  have := z.hl
  have := z.hL
  unfold E traceTolerance tolerance17
  positivity
lemma hδ : 0 ≤ z.δ := mul_nonneg (div_nonneg z.hl.le (by norm_num)) z.hε
end TraceWindow

def moderateH {ι : Type*} (F : Filter ι) (H : ι → ℕ) (f : ι → ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ x in F, |f x| ≤ D^(H x)

structure WindowScales {ι : Type*} (F : Filter ι) (A : ι → TraceWindow) : Prop where
  tendsto : Tendsto (fun x => (A x).H) F atTop
  data : moderateH F (fun x => (A x).H) (fun x => (A x).U)
  ell : moderate F (fun x => (A x).H) (fun x => (A x).ℓ)
  invEll : moderateH F (fun x => (A x).H) (fun x => (A x).ℓ⁻¹)
  invC : moderateH F (fun x => (A x).H) (fun x => (A x).c⁻¹)
  invL : negligible F (fun x => (A x).H) (fun x => ((A x).L:ℝ)⁻¹)
  eps : negligible F (fun x => (A x).H) (fun x => (A x).ε)

theorem moderateH.toModerate {ι : Type*} {F : Filter ι} {H : ι → ℕ} {f : ι → ℝ}
    (hf : moderateH F H f) : moderate F H f := by
  obtain ⟨B,hB,hb⟩ := hf
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with x hx
  exact hx.trans (pow_le_pow_right₀ hB (Nat.le_self_pow (by decide) _))

namespace WindowScales
variable {ι : Type*} {F : Filter ι} {A : ι → TraceWindow} (s : WindowScales F A)
include s

lemma height : moderate F (fun x => (A x).H) (fun x => (A x).B) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [s.tendsto.eventually (eventually_ge_atTop 1)] with x h
  rw [abs_of_nonneg (A x).hB]
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (A x).hb).trans
    (pow_le_pow_right₀ (by norm_num) (le_self_pow₀ h (by decide)))

lemma poly : moderate F (fun x => (A x).H)
    (fun x => (A x).U*(1+(((A x).H^6:ℕ):ℝ))^2) := by
  have hc := moderate.const s.tendsto 1
  have hp := (moderate.nat s.tendsto).pow 6
  simpa only [Nat.cast_pow] using s.data.toModerate.mul ((hc.add hp s.tendsto).pow 2)

lemma tolerance : negligible F (fun x => (A x).H) (fun x => (A x).E) := by
  have h1 := ((moderate.const s.tendsto 2).mul s.invEll.toModerate).mul s.poly
  have h2 := (s.height.add h1 s.tendsto).add s.eps.is_moderate s.tendsto
  have hi := s.invL.mul_right (moderate.const s.tendsto (2:ℝ)⁻¹)
  simpa only [TraceWindow.E,traceTolerance,tolerance17,div_eq_mul_inv,mul_inv_rev] using
    hi.mul_left h2


lemma delta : negligible F (fun x => (A x).H) (fun x => (A x).δ) := by
  simpa only [TraceWindow.δ,div_eq_mul_inv] using
    s.eps.mul_left (s.ell.mul (moderate.const s.tendsto (2:ℝ)⁻¹))

#print axioms tolerance
#print axioms delta
end WindowScales
end Trinomial.RationalTail
