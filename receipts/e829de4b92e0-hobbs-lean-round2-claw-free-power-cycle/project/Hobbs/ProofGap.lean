
import Hobbs.Deletion
import Hobbs.ShortForest
import Hobbs.MarkedCut

/-! The remaining estimates, formulated solely on graphs produced by section A. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → ℕ}

/-- The dimension to be estimated is the number of nonforest edges in
the support of the low-mass rings. -/
noncomputable def cost (G : SimpleGraph V) (w : V → V → ℕ) (p : ℕ) (F : SimpleGraph V) :=
  size (shortPart G w p) - size F

def FewMarks (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  12 * Fintype.card (Mark G w) ≤ Fintype.card V

def MiddleEstimate (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∃ (D : Selection G w) (F : SimpleGraph V), Spans (shortPart D.result w 32) F w ∧
    17*cost D.result w 32 F + 6*Fintype.card (Mark G w) ≤ 3 * Fintype.card V

def LargeEstimate (H : SimpleGraph V) (w : V → V → ℕ) (k : ℕ) : Prop :=
  ∃ F, Spans (shortPart H w (2^(k+1))) F w ∧
    (2^k - 2)*cost H w (2^(k+1)) F ≤ 4 * Fintype.card V

def AllLarge (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∀ k H, 5 ≤ k → Keeps G H w → High H w (2^k) → LargeEstimate H w k

theorem Initial.of_estimates [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w) (small : FewMarks G w) (mid : MiddleEstimate G w) :
    Initial G w := by
  obtain ⟨D,F,span,rate⟩ := mid
  obtain ⟨H,sub',high,eq⟩ := actual_layer span
  refine ⟨H, _, _, (D.keeps hw).trans sub', high, small, rate, ?_⟩
  have := D.size_count sub hw ha
  unfold cost
  omega

theorem Step.of_estimate {k : ℕ} (h : LargeEstimate G w k) : Step G w k := by
  obtain ⟨F,span,rate⟩ := h
  obtain ⟨H,sub,high,eq⟩ := actual_layer span
  refine ⟨H, sub, high, ?_⟩
  rw [← eq, Nat.add_sub_cancel_left]
  exact rate

/-- Every counterexample would violate one of these three graph inequalities. -/
def Fails (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  12 * Fintype.card (Mark G w) > Fintype.card V ∨
  (∀ D : Selection G w, ∀ F, Spans (shortPart D.result w 32) F w →
     17*cost D.result w 32 F + 6*Fintype.card (Mark G w) > 3 * Fintype.card V) ∨
  ∃ k H, 5 ≤ k ∧ Keeps G H w ∧ High H w (2^k) ∧
    ∀ F, Spans (shortPart H w (2^(k+1))) F w →
      (2^k - 2)*cost H w (2^(k+1)) F > 4 * Fintype.card V

theorem failure_of_obstruction [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
    (hw : Weights w) (ha : Avoids G w)
    (obs : ¬ Initial G w ∨ FailingScale G w) : Fails G w := by
  rcases obs with bad | ⟨k,H,hk,sub',high,failed⟩
  · by_cases few : FewMarks G w
    · right; left
      intro D F h
      exact lt_of_not_ge (fun r => bad (Initial.of_estimates sub hw ha few ⟨D,F,h,r⟩))
    · exact .inl (lt_of_not_ge few)
  · exact .inr (.inr ⟨k,H,hk,sub',high,fun F h => lt_of_not_ge
      (fun r => failed (Step.of_estimate ⟨F,h,r⟩))⟩)

/-- All quantified choices in the failed estimates have actual witnesses.
The estimates themselves are NOT assumed in this theorem. -/
theorem candidates (hw : Weights w) (ha : Avoids G w) :
    (∃ D : Selection G w, High D.result w 16 ∧
      ∃ F, Spans (shortPart D.result w 32) F w) ∧
    (∀ H, Keeps G H w → ∀ p, ∃ F, Spans (shortPart H w p) F w) := by
  obtain ⟨D⟩ := selection_exists hw ha
  exact ⟨⟨D, D.high hw ha, exists_spans (shortPart_le ..) hw ((D.keeps hw).avoids ha)⟩,
    fun _ sub _ => exists_spans (shortPart_le ..) hw (sub.avoids ha)⟩

theorem counterexample [Nonempty V] [DecidableRel G.Adj]
    (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) (hc : ¬HasPowerCycle G) :
    Fails (Tri.graph G) Tri.weight := by
  classical
  obtain ⟨_, cubic, avoid, obs⟩ := reduction hd hf hc
  exact failure_of_obstruction (fun T => (cubic T).le) Tri.weights avoid obs

end Hobbs

