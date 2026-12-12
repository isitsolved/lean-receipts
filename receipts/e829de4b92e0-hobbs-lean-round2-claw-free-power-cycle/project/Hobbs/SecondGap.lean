
import Hobbs.FirstGap
import Hobbs.Packing

/-! Section B. Instead of half-integral midpoints we pack the starting
vertices of the short sides. No degree bound is needed in this variant. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n p k : ℕ} {i j a b : Fin n}

namespace Ring

structure ShortSide (Y : Ring G n) (w : V → V → ℕ) (p : ℕ) (i j : Fin n) : Prop where
  adj : G.Adj (Y.v i) (Y.v j)
  one : w (Y.v i) (Y.v j) = 1
  lower : p ≤ Y.arc w i j
  upper : 3 * (Y.arc w i j + 1) < 4*p
  atEight : p = 8 → Y.arc w i j = 8

structure LeastBad (Y : Ring G n) (w : V → V → ℕ) (p : ℕ) : Prop where
  lower : 8*p ≤ 3 * Y.mass w
  upper : Y.mass w ≤ 4*p
  least : ∀ ⦃d⦄ (Z : Ring G d), Z.mass w < Y.mass w → 3 * Z.mass w < 8*p

def spacing (p : ℕ) : ℕ := if p = 8 then 4 else p / 3

variable {Y : Ring G n}

theorem ShortSide.of_cut (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 3 ≤ k) (d : 2 ≤ gap i j)
    (e : G.Adj (Y.v j) (Y.v i)) (u : w (Y.v j) (Y.v i) = 1)
    (h : (Y.cut d e).mass w ≤ 2*p) : Y.ShortSide w p i j := by
  have hi := first_gap hw ha hg hp (by omega) (Y.cut d e) h
  have lo := hg (Y.cut d e)
  have eq := Y.mass_cut w d e
  rw [u] at eq
  refine ⟨e.symm, (hw.symm _ _).trans u, by omega, by omega, ?_⟩
  intro p8
  have bound := (Y.path i j).cost_le hw
  rw [path_cost] at bound
  have cases := short_cases hw ha (Y.cut d e) (by omega)
  omega

theorem LeastBad.side (bad : Y.LeastBad w p)
    (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 3 ≤ k) (h : Y.Chord w i j) :
    3*p ≤ Y.mass w ∧ (Y.ShortSide w p i j ∨ Y.ShortSide w p j i) := by
  obtain ⟨lt,ne,np,e,u⟩ := h
  have v := (hw.symm _ _).trans u
  have d := gap_at_least_two lt.ne ne
  have r := gap_at_least_two lt.ne' (fun f => np (by rw [f, prv_nxt]))
  let A := Y.cut d e.symm
  let B := Y.cut r e
  have sum : A.mass w + B.mass w = Y.mass w + 2 := by
    have eq := Y.arc_add w lt.ne
    unfold A B
    rw [mass_cut, mass_cut, u, v]
    omega
  have lo := bad.lower
  have hi := bad.upper
  have sa := (hg A)
  have sb := (hg B)
  have a₁ := (A.mass_bounds w hw).1
  have b₁ := (B.mass_bounds w hw).1
  have sm₁ := bad.least A (by omega)
  have sm₂ := bad.least B (by omega)
  have ne₁ := ha Y (k+2) (by omega)
  rw [show 2^(k+2) = 4*p by rw [hp, pow_add, Nat.mul_comm]; rfl] at ne₁
  have hm := ne₁ hi
  by_cases small : A.mass w ≤ 2*p
  · have hA := first_gap hw ha hg hp (by omega) A small
    have big : 2*p < B.mass w := by
      by_contra! f
      have hB := first_gap hw ha hg hp (by omega) B f
      omega
    exact ⟨by omega, Or.inl (ShortSide.of_cut hw ha hg hp hk d e.symm v small)⟩
  · exact ⟨by omega, Or.inr (ShortSide.of_cut hw ha hg hp hk r e u (show B.mass w ≤ 2*p by omega))⟩

/-- If two starts are too close then both ends lie beyond the second
start and in the same copy of the unwrapped circumference. -/
theorem ShortSide.spaced (h : Y.ShortSide w p i j) (f : Y.ShortSide w p a b)
    (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : 8 ≤ p) (long : 3*p ≤ Y.mass w) (ne : (i,j) ≠ (a,b)) :
    spacing p < Y.arc w i a := by
  by_contra! close
  obtain ⟨e, u, lo, hi, eight⟩ := h
  obtain ⟨g, v, lo', hi', eight'⟩ := f
  have small : 2 * Y.arc w i a ≤ p := by unfold spacing at close; split at close <;> omega
  have bafter : gap i a < gap i b := by
    by_contra! order
    have sum := Y.arc_concat w order
    have ab : a ≠ b := fun eq => g.ne (congrArg Y.v eq)
    have total := Y.arc_add w ab
    omega
  have jafter := Y.gap_of_arc_lt (show Y.arc w i a < Y.arc w i j by omega)
  have right := Y.arc_concat w bafter.le
  obtain ⟨d, Z, mass, length⟩ := Y.twin hw ne e g u v jafter bafter
  have high := hg Z
  unfold spacing at close
  split at close
  · rename_i p8
    have := eight p8
    have := eight' p8
    have cases := short_cases hw ha Z (by omega)
    omega
  · omega

/-- The index orientation is chosen locally for each unordered chord. -/
noncomputable def orient (Y : Ring G n) (w : V → V → ℕ) (p : ℕ) (s : Fin n × Fin n) :
    Fin n × Fin n := by
  classical
  exact if Y.ShortSide w p s.1 s.2 then s else s.swap

theorem orient_spec (bad : Y.LeastBad w p)
    (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 3 ≤ k) {s : Fin n × Fin n} (hs : s ∈ Y.chords w) :
    Y.ShortSide w p (Y.orient w p s).1 (Y.orient w p s).2 := by
  rcases s with ⟨i, j⟩
  have side := (bad.side hw ha hg hp hk ((Y.mem_chords w).mp hs)).2
  unfold orient
  split
  · assumption
  · rename_i h
    exact side.resolve_left h

theorem orient_ne {s t : Fin n × Fin n} (hs : s ∈ Y.chords w) (ht : t ∈ Y.chords w)
    (ne : s ≠ t) : Y.orient w p s ≠ Y.orient w p t := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨a,b⟩
  have x := ((Y.mem_chords w).mp hs).1
  have y := ((Y.mem_chords w).mp ht).1
  unfold orient
  intro e
  split_ifs at e <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e <;>
    simp only [ne_eq, Prod.mk.injEq] at ne <;> omega

theorem LeastBad.contradiction (bad : Y.LeastBad w p)
    (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 3 ≤ k) : False := by
  have eq : 2^(k+2) = 4*p := by rw [hp, pow_add, Nat.mul_comm]; rfl
  have lo := bad.lower
  have hi := bad.upper
  have bound := (Y.mass_bounds w hw).2
  have bad' := ha Y (k+2) (by omega) (by omega)
  have numerous : 3 * Y.mass w < 8*p + 2*(Y.chords w).card := by omega
  have nonempty : (Y.chords w).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨i,j⟩, h⟩ := nonempty
  have long := (bad.side hw ha hg hp hk ((Y.mem_chords w).mp h)).1
  have big : 8 ≤ p := by rw [hp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hc : spacing p < Y.mass w := by unfold spacing; split <;> omega
  have packed := Y.packing hc (Y.chords w) (fun s => (Y.orient w p s).1)
    (fun _ hs _ ht ne =>
      (orient_spec bad hw ha hg hp hk hs).spaced (orient_spec bad hw ha hg hp hk ht)
        hw ha hg big long (orient_ne hs ht ne))
  unfold spacing at packed
  split at packed
  · omega
  · rename_i notEight
    have hk' : 4 ≤ k := by
      by_contra! h'
      rw [show k = 3 by omega] at hp
      omega
    have hp' : 16 ≤ p := by rw [hp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk'
    let t := Y.mass w - 3*p
    have lower : 9+t ≤ (Y.chords w).card := by unfold t; omega
    have aux := (Nat.mul_le_mul_right (p/3+1) lower).trans packed
    rw [Nat.add_mul] at aux
    have := Nat.mul_le_mul_left t (show 1 ≤ p/3+1 by omega)
    unfold t at *
    omega

end Ring

theorem second_gap (hw : Weights w) (ha : Avoids G w) (hg : High G w p)
    (hp : p = 2^k) (hk : 3 ≤ k)
    (Y : Ring G n) (small : Y.mass w ≤ 4*p) : 3 * Y.mass w < 8*p := by
  by_contra! h
  obtain ⟨_, X, lo, min⟩ :=
    least_ring w (G := G) (fun m => 8*p ≤ 3*m) ⟨_, Y, h⟩
  have bad : X.LeastBad w p :=
    ⟨lo, (min Y h).trans small, fun _ Z l => lt_of_not_ge (fun e => l.not_ge (min Z e))⟩
  exact bad.contradiction hw ha hg hp hk

end Hobbs
