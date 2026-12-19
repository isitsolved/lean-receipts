import ChordNeighbors104
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform power savings for the exceptional fixed-distance records. -/

namespace UnitCircleNetwork.T4.QE.ChordLink

open Finset
open scoped BigOperators
variable {X Y E : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq E]

omit [DecidableEq Y] in
/-- The forbidden-codegree bound used for squared-chord values, written over exact integers. -/
theorem pair_loss (P : Finset X) (Q : Finset Y) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)] (n : ℕ) (hP : P.card ≤ n) (hQ : Q.card ≤ n)
    (few : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' →
      (Q.filter (fun y => R x y ∧ R x' y)).card ≤ 2) :
    (((P ×ˢ Q).filter (fun e => R e.1 e.2)).card)^2 ≤ 3*n^3 := by
  classical
  let w (x : X) (y : Y) : ℕ := if R x y then 1 else 0
  let deg (y : Y) := (P.filter (fun x => R x y)).card
  let common (x x' : X) := (Q.filter (fun y => R x y ∧ R x' y)).card
  have hd (y : Y) : (∑ x ∈ P, w x y) = deg y := by
    simp [w, deg]
  have hc (x x' : X) : (∑ y ∈ Q, w x y * w x' y) = common x x' := by
    have hw (y : Y) : w x y * w x' y = if R x y ∧ R x' y then 1 else 0 := by
      by_cases h : R x y <;> by_cases g : R x' y <;> simp [w,h,g]
    simp_rw [hw, ← sum_filter]
    simp [common]
  have hm : (((P ×ˢ Q).filter (fun e => R e.1 e.2)).card) = ∑ y ∈ Q, deg y := by
    calc
      _ = ∑ e ∈ P ×ˢ Q, w e.1 e.2 := by simp [w]
      _ = ∑ x ∈ P, ∑ y ∈ Q, w x y := by rw [Finset.sum_product]
      _ = _ := by rw [sum_comm]; simp_rw [hd]
  have hEq : (∑ y ∈ Q, (deg y)^2) = ∑ x ∈ P, ∑ x' ∈ P, common x x' := by
    calc
      _ = ∑ y ∈ Q, ∑ x ∈ P, ∑ x' ∈ P, w x y * w x' y := by
        apply sum_congr rfl
        intro y _
        rw [← hd, pow_two, sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
      _ = ∑ x ∈ P, ∑ x' ∈ P, ∑ y ∈ Q, w x y * w x' y := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
      _ = _ := by simp_rw [hc]
  have hrow (x : X) (hx : x ∈ P) :
      (∑ x' ∈ P, common x x') ≤ 3*n := by
    have hpt (x' : X) (hx' : x' ∈ P) : common x x' ≤ 2 + (if x'=x then n else 0) := by
      by_cases h : x'=x
      · subst x'
        have hh : common x x ≤ n := (card_le_card (filter_subset _ _)).trans hQ
        simpa using hh.trans (Nat.le_add_left n 2)
      · simpa only [if_neg h, Nat.add_zero] using few x hx x' hx' (Ne.symm h)
    have hs : (∑ x' ∈ P, (2 + (if x'=x then n else 0))) = P.card*2+n := by
      rw [sum_add_distrib]
      simp [hx]
    exact (sum_le_sum hpt).trans (by rw [hs]; omega)
  have hs : (∑ y ∈ Q, (deg y)^2) ≤ 3*n^2 := by
    rw [hEq]
    calc
      _ ≤ ∑ _ ∈ P, 3*n := sum_le_sum hrow
      _ = P.card*(3*n) := by simp
      _ ≤ n*(3*n) := Nat.mul_le_mul_right _ hP
      _ = 3*n^2 := by ring
  rw [hm]
  calc
    _ ≤ Q.card * ∑ y ∈ Q, (deg y)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ n * (3*n^2) := Nat.mul_le_mul hQ hs
    _ = 3*n^3 := by ring

omit [DecidableEq E] [DecidableEq Y] in
/-- Distinct role points in split coordinates inherit the common-neighbor bound. -/
theorem fixed_value {F : Type} [Lean.Grind.Field F]
    (P : Finset X) (Q : Finset Y) (p : X → Chords.Pt F) (q : Y → Chords.Pt F)
    (pj : Function.Injective p) (qj : Function.Injective q)
    (b : F) (hb : b ≠ 0) (n : ℕ) (hP : P.card ≤ n) (hQ : Q.card ≤ n) :
    (letI := Classical.decEq F;
     ((P ×ˢ Q).filter (fun t => Chords.dist2 (p t.1) (q t.2) = b)).card ^ 2)
      ≤ 3*n^3 := by
  classical
  apply pair_loss P Q (fun x y => Chords.dist2 (p x) (q y) = b) n hP hQ
  intro x _ x' _ h
  let s := Q.filter (fun y => Chords.dist2 (p x) (q y) = b ∧ Chords.dist2 (p x') (q y) = b)
  have u := common_dist hb (fun h' => h (pj h'))
  have w : AtMost (fun y => y ∈ s) 2 :=
    AtMost.pull q qj (fun y h => (mem_filter.mp h).2) u
  have := w.list s.toList s.nodup_toList (by intro y hy; simpa using hy)
  simpa using this

omit [DecidableEq Y] [DecidableEq E] in
/-- Transfer the fixed-distance power bound to actual records by an
injective projection to their two endpoint IDs. -/
theorem projected_loss {F : Type} [Lean.Grind.Field F]
    (P : Finset X) (Q : Finset Y) (p : X → Chords.Pt F) (q : Y → Chords.Pt F)
    (pj : Function.Injective p) (qj : Function.Injective q)
    (e : Finset E) (pr : E → X × Y) (prj : (e : Set E).InjOn pr)
    (onto : ∀ t ∈ e, pr t ∈ P ×ˢ Q)
    (b : F) (hb : b ≠ 0)
    (n : ℕ) (hP : P.card ≤ n) (hQ : Q.card ≤ n) :
    (letI := Classical.decEq F;
      (e.filter (fun t => Chords.dist2 (p (pr t).1) (q (pr t).2) = b)).card ^ 2)
      ≤ 3*n^3 := by
  classical
  have hp : (e.filter (fun t => Chords.dist2 (p (pr t).1) (q (pr t).2) = b)).card ≤
      ((P ×ˢ Q).filter (fun t => Chords.dist2 (p t.1) (q t.2) = b)).card := by
    apply card_le_card_of_injOn pr
    · intro t ht
      exact mem_filter.mpr ⟨onto t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    · intro x hx y hy
      exact prj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have h := fixed_value P Q p q pj qj b hb n hP hQ
  exact (Nat.pow_le_pow_left hp 2).trans h

/-- Counting all records with finitely many exceptional values only
multiplies the squared-loss coefficient by the square of their number. -/
theorem union_loss {F : Type} [DecidableEq F] (e : Finset E) (val : E → F) (bad : Finset F)
    (n k : ℕ) (hk : bad.card ≤ k)
    (oneBound : ∀ b ∈ bad, (e.filter (fun t => val t=b)).card^2 ≤ 3*n^3) :
    (e.filter (fun t => val t ∈ bad)).card^2 ≤ 3*k^2*n^3 := by
  classical
  have eu : e.filter (fun t => val t ∈ bad) =
      bad.biUnion (fun b => e.filter (fun t => val t=b)) := by
    ext t
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun h => ⟨val t,h.2,h.1,rfl⟩,
      fun ⟨b,hb,ht,hr⟩ => ⟨ht,hr.symm ▸ hb⟩⟩
  have hcard : (e.filter (fun t => val t ∈ bad)).card ≤
      ∑ b ∈ bad, (e.filter (fun t => val t=b)).card := by
    rw [eu]
    exact card_biUnion_le
  have hCS : (∑ b ∈ bad, (e.filter (fun t => val t=b)).card)^2 ≤
      bad.card * ∑ b ∈ bad, (e.filter (fun t => val t=b)).card^2 :=
    sq_sum_le_card_mul_sum_sq
  have hSum : (∑ b ∈ bad, (e.filter (fun t => val t=b)).card^2) ≤ k*(3*n^3) := by
    calc
      _ ≤ ∑ _ ∈ bad, 3*n^3 := sum_le_sum oneBound
      _ = bad.card * (3*n^3) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have h : (e.filter (fun t => val t ∈ bad)).card^2 ≤ k*(k*(3*n^3)) :=
    ((Nat.pow_le_pow_left hcard 2).trans hCS).trans (Nat.mul_le_mul hk hSum)
  convert h using 1; ring

end UnitCircleNetwork.T4.QE.ChordLink
#print axioms UnitCircleNetwork.T4.QE.ChordLink.pair_loss

#print axioms UnitCircleNetwork.T4.QE.ChordLink.projected_loss
#print axioms UnitCircleNetwork.T4.QE.ChordLink.union_loss
