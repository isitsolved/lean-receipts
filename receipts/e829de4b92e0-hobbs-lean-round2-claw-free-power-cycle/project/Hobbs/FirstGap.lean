
import Hobbs.Arc

/-! Section B. Minimal-weight cycles, the unit forest and the first forbidden interval. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n p k : ℕ}

theorem least_ring (w : V → V → ℕ) (P : ℕ → Prop)
    (h : ∃ n, ∃ Y : Ring G n, P (Y.mass w)) :
    ∃ n, ∃ Y : Ring G n, P (Y.mass w) ∧
      ∀ ⦃b⦄ (B : Ring G b), P (B.mass w) → Y.mass w ≤ B.mass w := by
  classical
  have ex : ∃ m, ∃ n, ∃ Y : Ring G n, P (Y.mass w) ∧ Y.mass w = m := by
    obtain ⟨n,Y,hY⟩ := h
    exact ⟨_, n, Y, hY, rfl⟩
  obtain ⟨n, Y, hY, eq⟩ := Nat.find_spec ex
  refine ⟨n, Y, hY, ?_⟩
  intro b B hb
  rw [eq]
  exact Nat.find_min' ex ⟨b, B, hb, rfl⟩

theorem minimum_chordless (hw : Weights w) (Y : Ring G n)
    (minimal : ∀ ⦃b⦄ (B : Ring G b), Y.mass w ≤ B.mass w) : Y.chords w = ∅ := by
  by_contra h
  obtain ⟨⟨i,j⟩,hij⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨_,_,A,_,_,lt,_⟩ := Y.split_chord hw ((Y.mem_chords w).mp hij)
  exact lt.not_ge (minimal A)

theorem covering_power {m : ℕ} (hm : 3 ≤ m) :
    ∃ k : ℕ, 2 ≤ k ∧ m ≤ 2^k ∧ 2^k ≤ 2*m := by
  have ex : ∃ k : ℕ, m ≤ 2^k := ⟨m, Nat.le_of_lt Nat.lt_two_pow_self⟩
  let k := Nat.find ex
  have lo : m ≤ 2^k := Nat.find_spec ex
  have hk : 2 ≤ k := by
    by_contra! h
    have f := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    omega
  have h : ¬m ≤ 2^(k-1) := Nat.find_min ex (show k - 1 < k by omega)
  refine ⟨k,hk,lo,?_⟩
  rw [show k = k-1+1 by omega, pow_succ]
  omega

theorem unit_forest (hw : Weights w) (ha : Avoids G w) : (units G hw).IsAcyclic := by
  intro v c hc
  have has : ∃ n, ∃ _Y : Ring (units G hw) n, True := ⟨_, Ring.ofWalk hc, trivial⟩
  obtain ⟨n, Y, _, min⟩ := least_ring w (G := units G hw) (fun _ => True) has
  have chordless := minimum_chordless hw Y (fun _ Z => min Z trivial)
  have mass : Y.mass w = n := by
    have unit (i : Fin n) : w (Y.v i) (Y.v (nxt i)) = 1 := (Y.adj i).2
    simp [Ring.mass, unit]
  obtain ⟨k,hk,lo,hi⟩ := covering_power Y.three
  have bad := (keeps_units G hw).avoids ha Y k hk (mass.symm ▸ lo)
  rw [mass, chordless, Finset.card_empty] at bad
  omega

theorem weighted_girth (hw : Weights w) (ha : Avoids G w) : High G w 8 := by
  intro n Y
  obtain ⟨m, X, _, min⟩ :=
    least_ring w (G := G) (fun _ => True) ⟨n, Y, trivial⟩
  have chordless := minimum_chordless hw X (fun _ Z => min Z trivial)
  have bounds := X.mass_bounds w hw
  have h := X.three
  have hY := min Y trivial
  by_contra! low
  by_cases small : X.mass w ≤ 4
  · have bad := ha X 2 (by decide) small
    rw [chordless, Finset.card_empty] at bad
    omega
  · have bad := ha X 3 (by decide) (by change X.mass w ≤ 8; omega)
    rw [chordless, Finset.card_empty] at bad
    omega

theorem first_chordless (hw : Weights w) (hg : High G w p)
    (Y : Ring G n) (small : Y.mass w < 2*p) : Y.chords w = ∅ := by
  by_contra h
  obtain ⟨⟨i,j⟩,hij⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨_,_,A,B,sum,_⟩ := Y.split_chord hw ((Y.mem_chords w).mp hij)
  have := hg A
  have := hg B
  omega

/-- A strengthened version of the first gap, retaining the unweighted length. -/
theorem first_bound (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 1 ≤ k)
    (Y : Ring G n) (small : Y.mass w ≤ 2*p) : Y.mass w + n < 2*p := by
  have eq : 2^(k+1) = 2*p := by rw [hp, pow_succ, Nat.mul_comm]
  have bad := ha Y (k+1) (by omega) (by omega)
  have h := first_chordless hw hg Y (by omega)
  rw [h, Finset.card_empty, Nat.sub_zero] at bad
  omega

theorem first_gap (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 1 ≤ k)
    (Y : Ring G n) (small : Y.mass w ≤ 2*p) : 3 * Y.mass w < 4*p := by
  have := first_bound hw ha hg hp hk Y small
  have := (Y.mass_bounds w hw).2
  omega

theorem short_cases (hw : Weights w) (ha : Avoids G w)
    (Y : Ring G n) (small : Y.mass w ≤ 16) :
    (Y.mass w = 9 ∧ (n = 5 ∨ n = 6)) ∨ (Y.mass w = 10 ∧ n = 5) := by
  have high := weighted_girth hw ha
  have := high Y
  have := first_bound hw ha high (k := 3) rfl (by decide) Y small
  have := (Y.mass_bounds w hw).2
  omega

theorem middle_cases (hw : Weights w) (ha : Avoids G w) (high : High G w 16)
    (Y : Ring G n) (small : Y.mass w ≤ 32) :
    17 ≤ Y.mass w ∧ Y.mass w ≤ 20 ∧ 9 ≤ n ∧ Y.mass w + n ≤ 31 := by
  have := high Y
  have := first_bound hw ha high (k := 4) rfl (by decide) Y small
  have := (Y.mass_bounds w hw).2
  omega

end Hobbs

