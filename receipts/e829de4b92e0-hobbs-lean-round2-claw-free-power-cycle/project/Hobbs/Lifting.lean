
import Hobbs.Intervals
import Hobbs.Ports

/-! Section A. Independent detours at all but one endpoint of each unit chord. -/
open SimpleGraph
namespace Hobbs.Tri
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

theorem weights : Weights (weight (G := G)) := ⟨weight_symm, weight_cases⟩

namespace Lift
variable (Y : Ring (graph G) n)
noncomputable def entry (i : Fin n) := port (Y.v i) (Y.v (prv i))
noncomputable def exit (i : Fin n) := port (Y.v i) (Y.v (nxt i))

variable (hf : ClawFree G) (h4 : NoFour G)
include hf h4

theorem different (i : Fin n) : entry Y i ≠ exit Y i := by
  intro e
  exact prv_ne_nxt Y.three i (Y.inj (port_inj hf h4 (Y.back i) (Y.adj i) e))

theorem conn (i : Fin n) :
    Connect (Y.v i) (Y.v (nxt i)) (exit Y i) (entry Y (nxt i)) := by
  unfold entry exit
  rw [prv_nxt]
  exact ports hf h4 (Y.adj i)

/-- A vertex which may belong to a block after its final vertex is removed.
The first implication assigns shared corners of traversed edges to the next block. -/
def Allowed (S : Finset (Fin n)) (i : Fin n) (x : V) : Prop :=
  x ∈ Y.v i ∧ (x = exit Y i → x ≠ entry Y (nxt i)) ∧
  (i ∉ S → x = entry Y i ∨ x = exit Y i)

theorem notNext {i j : Fin n} {x : V} {S : Finset (Fin n)}
    (hx : Allowed Y S i x) (hj : x ∈ Y.v j) : j ≠ nxt i := by
  rintro rfl
  have c := meeting (Y.adj i).ne hx.1 hj
  have e := (c.src_eq hf h4).symm
  have f := c.symm.src_eq hf h4
  exact hx.2.1 e (by unfold entry; rw [prv_nxt]; exact f.symm)

theorem separate_lt {S : Finset (Fin n)} (hs : S ⊆ Y.available weight)
    {i j : Fin n} (ij : i < j) {x : V} (hi : Allowed Y S i x) (hj : Allowed Y S j x) :
    False := by
  have en : j ≠ nxt i := notNext Y hf h4 hi hj.1
  have ep : j ≠ prv i := by
    rintro rfl
    exact notNext Y hf h4 hj hi.1 (nxt_prv i).symm
  have ne := Y.inj.ne ij.ne
  have c := meeting ne hi.1 hj.1
  have hx := c.src_eq hf h4
  have his : i ∈ S := by
    by_contra h
    rcases hi.2.2 h with e | e
    · exact ep (Y.inj (port_inj hf h4 c.adj (Y.back i) (hx.trans e)))
    · exact en (Y.inj (port_inj hf h4 c.adj (Y.adj i) (hx.trans e)))
  exact Y.available_excludes weight (hs his) (j := j)
    ⟨ij, en, ep, c.adj, weight_one.mpr (hx.trans (c.symm.src_eq hf h4).symm)⟩

theorem separate {S : Finset (Fin n)} (hs : S ⊆ Y.available weight)
    {i j : Fin n} (ij : i ≠ j) {x : V} (hi : Allowed Y S i x) (hj : Allowed Y S j x) :
    False := by
  rcases lt_or_gt_of_ne ij with h | h
  · exact separate_lt Y hf h4 hs h hi hj
  · exact separate_lt Y hf h4 hs h hj hi

open scoped Classical in
omit hf h4 in
theorem cost (i : Fin n) :
    weight (Y.v i) (Y.v (nxt i)) =
      if exit Y i = entry Y (nxt i) then 1 else 2 := by
  unfold entry exit weight
  rw [prv_nxt]

/-- A single passage uses one or two triangle edges, then zero or one bare edge. -/
theorem block (S : Finset (Fin n)) (i : Fin n) :
    ∃ p : G.Walk (entry Y i) (entry Y (nxt i)),
      p.length = weight (Y.v i) (Y.v (nxt i)) + (if i ∈ S then 1 else 0) ∧
      p.support.dropLast.Nodup ∧ ∀ x ∈ p.support.dropLast, Allowed Y S i x := by
  classical
  have c := conn Y hf h4 i
  have a : entry Y i ∈ Y.v i := (ports hf h4 (Y.back i)).src
  have b := c.src
  have ab := different Y hf h4 i
  have ae : Allowed Y S i (entry Y i) :=
    ⟨a, fun e => (ab e).elim, fun _ => Or.inl rfl⟩
  have be (h : exit Y i ≠ entry Y (nxt i)) : Allowed Y S i (exit Y i) :=
    ⟨b, fun _ => h, fun _ => Or.inr rfl⟩
  obtain ⟨z, hz, za, zb⟩ := (Y.v i).third (entry Y i) (exit Y i)
  have ze (h : i ∈ S) : Allowed Y S i z :=
    ⟨hz, fun e => (zb e).elim, fun k => (k h).elim⟩
  rw [cost]
  rcases c.wire with e | bare
  · rw [if_pos e]
    have b' : entry Y (nxt i) ∈ Y.v i := e ▸ b
    by_cases h : i ∈ S
    · refine ⟨.cons (adj a hz za.symm) (.cons (adj hz b' (e ▸ zb)) .nil), ?_, ?_, ?_⟩
      · simp [h]
      · simp [za.symm]
      · simpa using And.intro ae (ze h)
    · refine ⟨.cons (adj a b' (e ▸ ab)) .nil, ?_, ?_, ?_⟩
      · simp [h]
      · simp
      · simpa using ae
  · have ne := bare.1.ne
    rw [if_neg ne]
    by_cases h : i ∈ S
    · refine ⟨.cons (adj a hz za.symm) (.cons (adj hz b zb) (.cons bare.1 .nil)), ?_, ?_, ?_⟩
      · simp [h]
      · simp [za.symm, ab, zb]
      · simpa using And.intro ae (And.intro (ze h) (be ne))
    · refine ⟨.cons (adj a b ab) (.cons bare.1 .nil), ?_, ?_, ?_⟩
      · simp [h]
      · simp [ab]
      · simpa using And.intro ae (be ne)

theorem selected (S : Finset (Fin n)) (hs : S ⊆ Y.available weight) :
    HasLength G (Y.mass weight + S.card) := by
  choose p hlen hnd hmem using block Y hf h4 S
  have len : (∑ i, (p i).length) = Y.mass weight + S.card := by
    simp_rw [hlen, Finset.sum_add_distrib, Ring.mass]
    simp
  have h := Y.three
  have hm := (Y.mass_bounds weight weights).1
  rw [← len]
  apply cycle_of_blocks (by omega) (entry Y) p hnd
  · intro i j ne x hi hj
    exact separate Y hf h4 hs ne (hmem i x hi) (hmem j x hj)
  · omega

/-- The entire interval in (A1), including all conflicts created by unit chords. -/
theorem interval {t : ℕ} (lo : Y.mass weight ≤ t)
    (hi : t ≤ Y.mass weight + (n - (Y.chords weight).card)) : HasLength G t := by
  have bound := Y.available_card weight
  have le : t - Y.mass weight ≤ (Y.available weight).card := by omega
  obtain ⟨S, hs, hsize⟩ := Finset.exists_subset_card_eq le
  have h := selected Y hf h4 S hs
  rw [hsize, Nat.add_sub_of_le lo] at h
  exact h

end Lift

theorem avoids (hf : ClawFree G) (hn : ¬HasPowerCycle G) :
    Avoids (graph G) weight := by
  intro n Y k hk lo
  by_contra! h
  exact hn ⟨k, hk, Lift.interval Y hf (noFour hn) lo h⟩

end Hobbs.Tri
