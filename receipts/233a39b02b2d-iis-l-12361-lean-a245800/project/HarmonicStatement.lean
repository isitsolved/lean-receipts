import HarmonicRatio
import FibonacciHarmonic

open Filter
open scoped Topology goldenRatio

namespace HarmonicGroups

/-- The length of the nth group, with the first group indexed by 1 as in
the OEIS entry. Index 0 has the harmless value zero. -/
noncomputable def groupLength (R : ℝ) (hR : 0 < R) (n : ℕ) : ℕ :=
  greedy R hR n - greedy R hR (n-1)

theorem groupLength_ratio {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => (groupLength R hR (n+2) : ℝ) / groupLength R hR (n+1))
      atTop (𝓝 (Real.exp R)) := by
  simpa [groupLength] using ratio_tendsto hR (greedy_spec R hR)

private theorem golden_valid :
    IsGreedy (Real.log φ) (fun n => Nat.fib (n+2) - 1) where
  start := by decide
  strict := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := Nat.fib_add_two_strictMono (Nat.lt_succ_self n)
    have hpos : 0 < Nat.fib (n+2) := Nat.fib_pos.mpr (by omega)
    dsimp at h
    omega
  reached n := (golden_fib_threshold (n+2) (by omega)).1
  before n := (golden_fib_threshold (n+2) (by omega)).2

theorem golden_endpoints (n : ℕ) :
    greedy (Real.log φ) (Real.log_pos Real.one_lt_goldenRatio) n = Nat.fib (n+2) - 1 :=
  congrFun (greedy_unique golden_valid).symm n

theorem golden_groupLength (n : ℕ) :
    groupLength (Real.log φ) (Real.log_pos Real.one_lt_goldenRatio) n = Nat.fib n := by
  cases n with
  | zero => simp [groupLength]
  | succ n =>
    simp only [groupLength, Nat.add_one_sub_one, golden_endpoints]
    have sum : Nat.fib ((n+1)+2) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (n+2) := Nat.fib_pos.mpr (by omega)
    omega

/-- Both conjectures stated in OEIS A245800. -/
theorem A245800 :
    (∀ (R : ℝ) (hR : 0 < R),
      Tendsto (fun n : ℕ => (groupLength R hR (n+2) : ℝ) / groupLength R hR (n+1))
        atTop (𝓝 (Real.exp R))) ∧
    (∀ n : ℕ, groupLength (Real.log φ) (Real.log_pos Real.one_lt_goldenRatio) n = Nat.fib n) :=
  ⟨fun _ hR => groupLength_ratio hR, golden_groupLength⟩

#print axioms A245800
end HarmonicGroups
