import RationalTail8Moderate
import FourierInverse8Tail

/-!
The nonaffine assumption supplies a positive index with D ≠ 0. At this
index |D−t| ≥ 1/3, so (15) and (17) already bound c. No independent
upper bound on c is needed in the asymptotic use of (26).
-/
noncomputable section
open Filter Polynomial Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.PeriodTwelve.RankEight Trinomial.RankWindow
namespace Trinomial.RationalTail

def cap (J : ℕ) (U E : ℝ) := 3*J*(U*(1+(J:ℝ))^2+E)

theorem nonaffine_cap {J : ℕ} {D : ℕ → ℤ} {a : ℕ → ℝ} {U c t E : ℝ}
    (hna : ¬ Affine J (fun n => (D n:ℝ)))
    (hc : 0 < c) (ht : 0 ≤ t) (hu : t ≤ 2/3) (hU : 0 ≤ U)
    (h15 : ∀ n, 1 ≤ n → n ≤ J → |a n| ≤ U*(1+(J:ℝ))^2)
    (h17 : ∀ n, 1 ≤ n → n ≤ J → |a n-c*((D n:ℝ)-t)/n| ≤ E) :
    c ≤ cap J U E := by
  have hx : ∃ n : ℕ, 1 ≤ n ∧ n ≤ J ∧ D n ≠ 0 := by
    by_contra h
    apply hna
    refine ⟨0,0,?_⟩
    intro n h1 h2
    have hz : D n = 0 := by by_contra hn;exact h ⟨n,h1,h2,hn⟩
    simp [hz]
  obtain ⟨n,h1,h2,hn⟩ := hx
  have hgap : (1:ℝ)/3 ≤ |(D n:ℝ)-t| := by
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · have hz : (D n:ℝ) ≤ -1 := by exact_mod_cast (by omega : D n ≤ -1)
      linarith [neg_le_abs ((D n:ℝ)-t)]
    · have hz : 1 ≤ (D n:ℝ) := by exact_mod_cast (by omega : 1 ≤ D n)
      linarith [le_abs_self ((D n:ℝ)-t)]
  have h := (abs_sub _ _).trans (add_le_add (h15 n h1 h2) (h17 n h1 h2))
  have hn' : 0 < (n:ℝ) := by positivity
  rw [sub_sub_cancel,abs_div,abs_of_pos hn',abs_mul,abs_of_pos hc,div_le_iff₀ hn'] at h
  have hE := (abs_nonneg _).trans (h17 n h1 h2)
  have he := h.trans (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ J by exact_mod_cast h2)
    (by positivity))
  unfold cap
  linarith [mul_le_mul_of_nonneg_left hgap hc.le]

/-- Numerical and algebraic inputs for the nonaffine side. The smallness
test on traceLoss and the upper bound on c are both consequences. -/
structure NonaffineTrace where
  H : ℕ
  p : ℕ
  k : ℕ
  N : ℕ
  s : ℤ
  W : ℤ[X]
  Q : ℤ
  L : ℤ
  δ : ℤ
  u : ℤ
  c : ℝ
  ℓ : ℝ
  t : ℝ
  B : ℝ
  ε : ℝ
  κ : ℝ
  g₀ : ℝ
  U : ℝ
  hH : 90 ≤ H
  hr : (p,s,N,k) ∈ remaining
  ha : Side p s N k W
  hn : ¬ Affine (H^6) (fun n => (dint W n:ℝ))
  hw : k*H^6 < N
  hq : IsCoprime Q L
  hc : 0 < c
  hl : 0 < ℓ
  hL : 0 < (L:ℝ)
  hs : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → Q ∣ sint W n - δ
  hd : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → Q ∣ L*dint W n - u
  h9 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |2*n/ℓ*(fourier W L n-g₀)| ≤ κ
  h15 : ∀ n : ℕ, |fourier W L n|+|sample W L n| ≤ U*(1+n)^2
  h16 : Approx16 (H^6) (dint W) (yint W) (fourier W L) (2*L*c) t ℓ ε
  h18 : ∀ n : ℕ, 1 ≤ n → n ≤ H^6 → |(dint W n:ℝ)-t| ≤ B
  h : 32*B*(ε+κ) < (Q:ℝ)^2
  hb : B+|t| ≤ (2:ℝ)^H
  ht : 0 ≤ t
  hu : t ≤ 2/3
  hbar : traceBarrier H L ℓ B U ε c < 1

namespace NonaffineTrace
variable (z : NonaffineTrace)

def E := traceTolerance z.H z.L z.ℓ z.B z.U z.ε
def error := traceLoss z.H z.L z.ℓ z.B z.U z.ε z.c z.t
lemma one_le : 1 ≤ z.H^6 := Nat.one_le_pow 6 _ (by have := z.hH;omega)
lemma hU : 0 ≤ z.U := by
  simpa using (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (z.h15 0)
lemma hB : 0 ≤ z.B := (abs_nonneg _).trans (z.h18 1 le_rfl z.one_le)
lemma hε : 0 ≤ z.ε := (abs_nonneg _).trans (z.h16 1 le_rfl z.one_le)

lemma data :
    z.c ≤ cap (z.H^6) z.U z.E ∧ 0 ≤ z.E := by
  have h0 := z.hU
  have h15 (n : ℕ) (hn : n ≤ z.H^6) :
      |fourier z.W z.L n| + |sample z.W z.L n| ≤ z.U*(1+((z.H^6:ℕ):ℝ))^2 := by
    refine (z.h15 n).trans ?_
    gcongr
  have h17 := equation17 z.hr z.ha z.hw z.hL z.hl
    (fun n _ hn => (le_add_of_nonneg_right (abs_nonneg _)).trans (h15 n hn)) z.h16 z.h18
  exact ⟨nonaffine_cap z.hn z.hc z.ht z.hu h0
    (fun n _ hn => (le_add_of_nonneg_left (abs_nonneg _)).trans (h15 n hn)) h17,
    (abs_nonneg _).trans (h17 1 le_rfl z.one_le)⟩

lemma bound (hs : 3*z.error < z.c) : z.c*z.t ≤ z.error :=
  (trace_to_26 z.hH z.hr z.ha z.hn z.hw z.hq z.hc z.hl z.hL z.hs z.hd z.h9 z.h15
    z.h16 z.h18 z.h z.hb z.ht z.hu z.hbar hs).1

#print axioms data
#print axioms bound
end NonaffineTrace
end Trinomial.RationalTail
