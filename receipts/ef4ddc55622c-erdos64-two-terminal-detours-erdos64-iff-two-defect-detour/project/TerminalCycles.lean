import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.IntervalCases

open scoped Sym2

namespace TerminalCycles

variable {V : Type*} {G : SimpleGraph V} {s t : V}

def lengths (G : SimpleGraph V) (s t : V) : Set ℕ :=
  {n | ∃ p : G.Walk s t, p.IsPath ∧ p.length = n}

/-- The two-copy necessary condition from iis:2611.00573. -/
def sumTests (S : Set ℕ) : Prop :=
  ∀ offset ≤ 2, ∃ a ∈ S, ∃ b ∈ S, ∃ k ≥ 2, a + b + offset = 2 ^ k

theorem dyadic_mod_two {k : ℕ} (hk : k ≥ 2) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  rw [pow_succ]
  omega

theorem dyadic_mod_three (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  intro zero
  have dvd : 3 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero zero
  have bad : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow dvd
  exact (by decide : ¬ (3 ∣ 2)) bad

theorem path_parity (C : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    (p.length + (C u).val) % 2 = (C v).val := by
  induction p with
  | nil => simp [Nat.mod_eq_of_lt (C _).isLt]
  | @cons u w v e p ih =>
    have cu := (C u).isLt
    have cw := (C w).isLt
    have different : (C u).val ≠ (C w).val := fun h => C.valid e (Fin.ext h)
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- An offset-one sum forces terminal paths of different parities. -/
theorem no_two_coloring (h : sumTests (lengths G s t)) : ¬ G.Colorable 2 := by
  rintro ⟨C⟩
  obtain ⟨a, ⟨p, _, rfl⟩, b, ⟨q, _, rfl⟩, k, hk, total⟩ := h 1 (by decide)
  have hp := path_parity C p
  have hq := path_parity C q
  have even := dyadic_mod_two hk
  omega

theorem no_constant_residue (S : Set ℕ) (h : sumTests S) (r : Fin 3) :
    ¬ (∀ a ∈ S, a % 3 = r.val) := by
  intro constant
  obtain ⟨a, ha, b, hb, k, _, total⟩ := h r.val (by omega)
  have h₁ := constant a ha
  have h₂ := constant b hb
  have nonzero := dyadic_mod_three k
  omega


/-- A numerical set passing all three published sum tests, with no dyadic length. -/
def specimen : Set ℕ := {3,5,10}

theorem specimen_passes : sumTests specimen := by
  intro d hd
  interval_cases d
  · exact ⟨3, by simp [specimen], 5, by simp [specimen], 3, by decide, by decide⟩
  · exact ⟨5, by simp [specimen], 10, by simp [specimen], 4, by decide, by decide⟩
  · exact ⟨3, by simp [specimen], 3, by simp [specimen], 3, by decide, by decide⟩

theorem specimen_avoids_powers (k : ℕ) (hk : k ≥ 2) : 2^k ∉ specimen := by
  by_cases small : k ≤ 3
  · interval_cases k <;> norm_num [specimen]
  · have large : 2^4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [specimen, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num at large
    omega

/-- A path one edge short of a power of two forces a sharp lower bound
on the number of vertices if the terminal distance is itself dyadic. -/
theorem order_of_dyadic_distance [Fintype V] {i j : ℕ}
    (hd : G.dist s t = 2^i) (p : G.Walk s t) (simple : p.IsPath)
    (len : p.length + 1 = 2^j) : 2 * G.dist s t ≤ Fintype.card V := by
  have lower := SimpleGraph.dist_le p
  have upper := simple.length_lt
  have exponents : i < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j by omega)
  rw [pow_succ] at monotone
  omega


/-- Deleting the first edge of an explicitly rooted simple cycle produces a
simple terminal path in the edge-deleted graph, of length one less. -/
theorem open_dyadic_cycle {u v : V} (edge : G.Adj u v) (p : G.Walk v u)
    (cycle : (SimpleGraph.Walk.cons edge p).IsCycle) {k : ℕ}
    (size : (SimpleGraph.Walk.cons edge p).length = 2^k) :
    ∃ q : (G.deleteEdges {s(u,v)}).Walk v u, q.IsPath ∧ q.length + 1 = 2^k := by
  obtain ⟨simple, avoids⟩ := (SimpleGraph.Walk.cons_isCycle_iff p edge).mp cycle
  refine ⟨p.toDeleteEdge s(u,v) avoids, ?_, ?_⟩
  · exact SimpleGraph.Walk.IsPath.transfer _ simple
  · simpa only [SimpleGraph.Walk.toDeleteEdge, SimpleGraph.Walk.toDeleteEdges,
                 SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_cons] using size

end TerminalCycles
