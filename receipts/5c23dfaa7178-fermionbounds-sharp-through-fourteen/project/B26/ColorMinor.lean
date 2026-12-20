import B26.ColorKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt

/-!
A site can be empty, carry any one of three colors, carry any pair of
colors or be full. Its matrix coefficient is the minor indexed by its
row and column colors. The proof constructs the alternating tensors
explicitly, using the same polynomial kernel as in the Fischer lemma.
-/
namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {σ α β : Type}

lemma represented_constants (u : α → ℂ) :
    Represented (σ := σ) (fun i j => C (conj (u i) * u j)) := by
  let f := fun (_ : α) (_ : Unit) (i : Empty) => (nomatch i : σ)
  convert Represented.atom f (fun i _ => u i) using 1
  funext i j
  simp [words, counts]

lemma Represented.masked {K : Form σ α} (h : Represented K) (u : α → ℂ) :
    Represented (fun i j => C (conj (u i) * u j) * K i j) :=
  by
    classical
    exact (represented_constants u).mul h

lemma Represented.unscale {K : Form σ α} {n : ℕ} (hn : 0 < n)
    (h : Represented (fun i j => (n : Poly σ) * K i j)) :
    Represented K := by
  let a : ℝ := (n : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : conj (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) * (n : ℂ) = 1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [a, hn']
  convert h.masked (fun _ => (Real.sqrt a : ℂ)) using 1
  funext i j
  rw [← mul_assoc, ← map_natCast (C : ℂ →+* Poly σ), ← map_mul, hu, C_1, one_mul]

lemma Represented.mix [Fintype β] {K : Form σ α} (h : Represented K)
    {δ : Type} (f : δ → β → α) (a : δ → β → ℂ) :
    Represented (fun x y => ∑ i, ∑ j, C (conj (a x i) * a y j) * K (f x i) (f y j)) := by
  induction h with
  | @atom γ κ _ _ g b =>
    convert Represented.atom (fun x (i : β × γ) => g (f x i.1) i.2)
      (fun x i => a x i.1 * b (f x i.1) i.2) using 1
    funext x y
    simp only [words, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun l _ => ?_
    rw [C_mul_monomial, map_mul (starRingEnd ℂ), mul_mul_mul_comm]
  | add _ _ p q =>
    convert p.add q using 1
    funext x y
    simp [mul_add, sum_add_distrib]

abbrev Three := Fin 3
abbrev Mat (R : Type) := Three → Three → R
abbrev Variables : Mat (Poly Three) := fun i j => X (i,j)

lemma single_pos : Represented Variables := by
  convert Represented.atom (fun (i : Three) (_ : Unit) (_ : Unit) => i)
    (fun _ _ => 1) using 1
  funext i j
  simp [Variables, words, counts, X]

def first : Three → Three
  | 0 => 1
  | 1 => 0
  | 2 => 0

def second : Three → Three
  | 0 => 2
  | 1 => 2
  | 2 => 1

def pair {R : Type} [CommRing R] (A : Mat R) : Mat R :=
  fun i j => A (first i) (first j) * A (second i) (second j) -
    A (first i) (second j) * A (second i) (first j)

lemma pair_pos : Represented (pair Variables) := by
  let H := (single_pos.pull (Prod.fst : Three × Three → _)).mul
    (single_pos.pull Prod.snd)
  let f (i : Three) (b : Bool) :=
    if b then (first i, second i) else (second i, first i)
  let a (_ : Three) (b : Bool) : ℂ := if b then 1 else -1
  apply Represented.unscale (n := 2) (by decide)
  convert H.mix f a using 1
  funext i j
  simp [f, a, pair]
  ring

def top {R : Type} [CommRing R] (A : Mat R) : R :=
  A 0 0 * pair A 0 0 - A 0 1 * pair A 0 1 + A 0 2 * pair A 0 2

set_option maxHeartbeats 800000 in
lemma top_pos {δ : Type} : Represented (fun (_ _ : δ) => top Variables) := by
  let a (_ : δ) (i : Three) : ℂ := if i = 1 then -1 else 1
  apply Represented.unscale (n := 3) (by decide)
  convert (single_pos.mul pair_pos).mix (fun (_ : δ) i => i) a using 1
  funext i j
  simp [Fin.sum_univ_succ, a, top, pair, first, second]
  ring

inductive Occup
  | empty
  | one (i : Three)
  | two (i : Three)
  | full

def occupancy : Bool → Bool → Bool → Occup
  | false, false, false => .empty
  | true, false, false => .one 0
  | false, true, false => .one 1
  | false, false, true => .one 2
  | false, true, true => .two 0
  | true, false, true => .two 1
  | true, true, false => .two 2
  | true, true, true => .full

def minor {R : Type} [CommRing R] (A : Mat R) : Occup → Occup → R
  | .empty, .empty => 1
  | .one i, .one j => A i j
  | .two i, .two j => pair A i j
  | .full, .full => top A
  | _, _ => 0

def rank : Occup → ℕ
  | .empty => 0
  | .one _ => 1
  | .two _ => 2
  | .full => 3

def label : Occup → Three
  | .empty | .full => 0
  | .one i | .two i => i

lemma minor_pos : Represented (minor Variables) := by
  let u (n : ℕ) (i : Occup) : ℂ := if rank i = n then 1 else 0
  have A := represented_one (σ := Three) (α := Occup) |>.masked (u 0)
  have B := (single_pos.pull label).masked (u 1)
  have D := (pair_pos.pull label).masked (u 2)
  have E := top_pos.masked (u 3)
  convert ((A.add B).add D).add E using 1
  funext i j
  cases i <;> cases j <;> simp [u, rank, label, minor]

end
end B26.Color
