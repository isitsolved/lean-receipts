
import Hobbs.Layers
import Hobbs.Lifting

/-! Section I. A finite descent on graphs. The conclusion is an unconditional
obstruction for any putative counterexample, isolating the outstanding estimates. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} [Fintype V] {G H J : SimpleGraph V} {w : V → V → ℕ}

def Initial (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∃ (H : SimpleGraph V) (s r : ℕ), Keeps G H w ∧ High H w 32 ∧
    12*s ≤ Fintype.card V ∧ 17*r + 6*s ≤ 3*Fintype.card V ∧ size G ≤ size H + s + r

def Step (G : SimpleGraph V) (w : V → V → ℕ) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, Keeps G H w ∧ High H w (2^(k+1)) ∧
    (2^k - 2) * (size G - size H) ≤ 4 * Fintype.card V

def FailingScale (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∃ (k : ℕ) (H : SimpleGraph V), 5 ≤ k ∧ Keeps G H w ∧ High H w (2^k) ∧ ¬Step H w k

theorem step_of_no_failure (no : ¬FailingScale G w) {k : ℕ} (hk : 5 ≤ k)
    (sub : Keeps G H w) (high : High H w (2^k)) : Step H w k :=
  Classical.byContradiction fun f => no ⟨k,H,hk,sub,high,f⟩

/-- No infinite series is required. Each inductive step acts on an actual
subgraph, and the terminal criterion is absence of simple cycles. -/
theorem finite_tail (hw : Weights w) (no : ¬FailingScale G w)
    {k : ℕ} (hk : 5 ≤ k) (sub : Keeps G H w) (high : High H w (2^k))
    (t : ℕ) (stop : 2 * Fintype.card V ≤ 2^(k+t)) :
    ∃ F, Keeps H F w ∧ F.IsAcyclic ∧
      (2^k - 2) * (size H - size F) ≤ 8 * Fintype.card V := by
  induction t generalizing k H with
  | zero =>
    exact ⟨H, Keeps.refl .., high_acyclic hw high stop, by simp⟩
  | succ t ih =>
    obtain ⟨J, hJ, hj, cost⟩ := step_of_no_failure no hk sub high
    have st : 2 * Fintype.card V ≤ 2 ^ (k + 1 + t) := by
      rw [show k + 1 + t = k + (t + 1) by omega]
      exact stop
    obtain ⟨F, hF, hf, tail⟩ := ih (by omega : 5 ≤ k + 1) (sub.trans hJ) hj st
    refine ⟨F, hJ.trans hF, hf, ?_⟩
    have le₁ := size_mono hJ.sub
    have le₂ := size_mono hF.sub
    have b : 2 * (2^k - 2) ≤ 2^(k+1) - 2 := by rw [pow_succ]; omega
    have h := (Nat.mul_le_mul_right (size J - size F) b).trans tail
    rw [Nat.mul_assoc] at h
    rw [show size H - size F = (size H - size J) + (size J - size F) by omega, Nat.mul_add]
    omega

theorem tail_to_forest [Nonempty V] (hw : Weights w) (no : ¬FailingScale G w)
    (sub : Keeps G H w) (high : High H w 32) :
    ∃ F, Keeps H F w ∧ F.IsAcyclic ∧
      10000 * (size H - size F) < 2614 * Fintype.card V := by
  have h0 : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨J, hJ, hj, a⟩ := step_of_no_failure no (k := 5) le_rfl sub high
  obtain ⟨K, hK, hk, b⟩ := step_of_no_failure no (k := 6) (by decide) (sub.trans hJ) hj
  let t := 2 * Fintype.card V
  have st : 2 * Fintype.card V ≤ 2^(7+t) := by
    have : 7+t < 2^(7+t) := Nat.lt_two_pow_self
    unfold t at *
    omega
  obtain ⟨F, hF, hf, c⟩ :=
    finite_tail hw no (k := 7) (by decide) ((sub.trans hJ).trans hK) hk t st
  refine ⟨F, (hJ.trans hK).trans hF, hf, ?_⟩
  change 30 * (size H - size J) ≤ _ at a
  change 62 * (size J - size K) ≤ _ at b
  change 126 * (size K - size F) ≤ _ at c
  omega

/-- Exact integer accounting up to the first two explicit tail terms. -/
theorem initial_cost {m h s r N : ℕ} (a : 12*s ≤ N)
    (b : 17*r + 6*s ≤ 3*N) (c : m ≤ h + s + r) :
    204 * (m - h) ≤ 47 * N := by omega

/-- Whatever the size of the original graph, either the two small layers
fail their joint estimate, or a specific subsequent dyadic layer fails. -/
theorem obstruction [Nonempty V] (hw : Weights w) (hedges : 2 * size G = 3 * Fintype.card V) :
    ¬Initial G w ∨ FailingScale G w := by
  by_cases no : FailingScale G w
  · exact Or.inr no
  left
  rintro ⟨H, s, r, hH, high, a, b, c⟩
  have hi := initial_cost a b c
  obtain ⟨F, _, hf, ht⟩ := tail_to_forest hw no hH high
  have := forest_size hf
  omega

theorem reduction [Nonempty V] [DecidableRel G.Adj]
    (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (hc : ¬HasPowerCycle G) :
    Nonempty (Tri G) ∧
    (∀ [DecidableRel (Tri.graph G).Adj] (T : Tri G), (Tri.graph G).degree T = 3) ∧
    Avoids (Tri.graph G) Tri.weight ∧
    (¬Initial (Tri.graph G) Tri.weight ∨ FailingScale (Tri.graph G) Tri.weight) := by
  classical
  let : Nonempty (Tri G) := Tri.nonempty hd hf
  have cubic := Tri.cubic hd hf (noFour hc)
  exact ⟨inferInstance, (by intro inst T; exact Tri.cubic hd hf (noFour hc) T), Tri.avoids hf hc,
    obstruction Tri.weights (cubic_size cubic)⟩

end Hobbs
