import D2Seat104
import D2Test104
import D6Scalar104
import D6Window104
import Erdos104Sweep
import FormalConjectures.ErdosProblems.«104»
import G3Draw104
import K0TraceTests104
import M2Budget104
import M2Menu104
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Panel104
import SignedLedger104
import SignedTariff104


/- Start of PatchPrice5 -/
section

/-! Keep all three changed marginal errors with the correct signs. -/
namespace Trace5
set_option maxHeartbeats 640000

theorem patch_price {m c a b x u v w η : ℝ}
    (hp:0≤η) (p : m - x*c ≤ 2*η) (h : c - a*b ≤ η)
    (ha : 0≤a) (ua : a≤1) (hx : 0≤x) (ux : x≤1)
    (pw : 0≤w) (uw:w≤1) (pv:0≤v) (uv:v≤1)
    (da : a-u ≤ 2*η) (db : b-v ≤ 2*η) (dx : x-w ≤ 2*η) :
    m - 9*η ≤ u*v*w := by
  have e := mul_le_mul_of_nonneg_left h hx
  have f := mul_le_mul_of_nonneg_right db (mul_nonneg hx ha)
  have g := mul_le_mul_of_nonneg_right dx (mul_nonneg ha pv)
  have i := mul_le_mul_of_nonneg_right da (mul_nonneg pw pv)
  have j (z y:ℝ) (pz:0≤z) (uz:z≤1) (uy:y≤1) : z*y ≤ 1 := by
    exact (mul_le_of_le_one_right pz uy).trans uz
  linarith only [p,e,f,g,i,mul_le_of_le_one_left hp ux,
    mul_le_of_le_one_right hp (j _ _ hx ux ua),
    mul_le_of_le_one_right hp (j _ _ ha ua uv),
    mul_le_of_le_one_right hp (j _ _ pw uw uv)]
#print axioms patch_price
end Trace5

end
/- End of PatchPrice5 -/

/- Start of Moment5 -/
section












/-! Counting overlaps at individual incidences. -/

namespace Counts5
open Finset
variable {α β γ : Type*}

def total (X : Finset α) (Y : Finset β) (w : α → β → ℝ) : ℝ :=
  ∑ j ∈ Y, ∑ i ∈ X, w i j

def dot (Y : Finset β) (w : α → β → ℝ) (i k : α) : ℝ :=
  ∑ j ∈ Y, w i j * w k j


variable {ι : Type*}

/-- At a retained incidence through i the total through the high list of
i is at most L. Away from this list at most P columns are shared. -/
theorem local_sum (X : Finset α) (Y : Finset β) (w : α → β → ℝ)
    (high : α → α → Prop) [DecidableRel high] {P L : ℝ}
    (hp : 0 ≤ P)
    (low : ∀ i ∈ X, ∀ k ∈ X, ¬ high i k → dot Y w i k ≤ P)
    (cap : ∀ i ∈ X, ∀ j ∈ Y,
      ∑ k ∈ X, (if high i k then w i j*w k j else 0) ≤ L*w i j) :
    ∑ j ∈ Y, (∑ i ∈ X, w i j)^2 ≤ P*(X.card:ℝ)^2 + L*total X Y w := by
  have h (i : α) (hi : i ∈ X) :
      ∑ k ∈ X, dot Y w i k ≤ (X.card:ℝ)*P + L*∑ j ∈ Y, w i j := by
    calc
      _ ≤ ∑ k ∈ X, (P + ∑ j ∈ Y, if high i k then w i j*w k j else 0) := by
        refine sum_le_sum fun k hk => ?_
        by_cases h : high i k
        · simpa only [h, if_true, dot] using le_add_of_nonneg_left (a := dot Y w i k) hp
        · simpa only [h, if_false, sum_const_zero, add_zero] using low i hi k hk h
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, mul_sum]
        exact add_le_add le_rfl (sum_le_sum fun j hj => cap i hi j hj)
  have e : (∑ j ∈ Y, (∑ i ∈ X, w i j)^2) =
      ∑ i ∈ X, ∑ k ∈ X, dot Y w i k := by
    simp only [sq, sum_mul, mul_sum, dot]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  unfold total
  rw [sum_comm (s := X)]
  exact le_of_eq (by ring)


set_option maxHeartbeats 540000
set_option maxRecDepth 4500

theorem quadratic {z A : ℝ} (ha : 0 ≤ A) (hz : z^2 ≤ A^2+A*z) :
    z ≤ 2*A := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < z+A by linarith)]

def area (a b c d : ℝ) := a*d - b*c
/-- Cancel the term of even parity by evaluating at opposite radii. -/
theorem half_turn {a b p q u v : ℝ}
    (p1 : area a b (p+u) (q+v) = 0)
    (p2 : area a b (p-u) (q-v) = 0) :
    area a b u v = 0 := by
  unfold area at *
  linarith

def reflect (a d b c x y : ℝ) :=
  area (a+b*x-c*y) (d+c*x+b*y) (a+b*x+c*y) (d+c*x-b*y)

theorem reflect_eq (a d b c x y : ℝ) :
    reflect a d b c x y = (-2*y)*(a*b+d*c+(b^2+c^2)*x) := by
  unfold reflect area
  ring

/-- Two distinct cosine values with nonzero sines suffice. -/
theorem conformal {a d b c x y u v : ℝ}
    (hxy : reflect a d b c x y = 0)
    (huv : reflect a d b c u v = 0)
    (hy : y ≠ 0) (hv : v ≠ 0) (hne : x ≠ u) : b = 0 ∧ c = 0 := by
  rw [reflect_eq] at hxy huv
  have p := (mul_eq_zero.mp hxy).resolve_left (mul_ne_zero (by norm_num) hy)
  have q := (mul_eq_zero.mp huv).resolve_left (mul_ne_zero (by norm_num) hv)
  have e : (b^2+c^2)*(x-u) = 0 := by linarith
  have l := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne)
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]

#print axioms local_sum
#print axioms half_turn
#print axioms conformal
end Counts5

end
/- End of Moment5 -/

/- Start of Rate104 -/
section


/-!
# Combining a small-table threshold and a one-exponential transfer

Everything is stated for arbitrary functions. This is the quantitative
implication, not a proof of its geometric inputs.
-/
namespace Rate104

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => 2^(tower h x)

def logs : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => logs h (Nat.log 2 x)

theorem monotone_tower (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ e => e
  | succ h ih =>
    intro x y le
    simp only [tower]
    exact Nat.pow_le_pow_right (by decide) (ih le)

theorem no_smaller (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [tower]
    exact ih.trans (Nat.lt_two_pow_self).le

theorem logs_inv (h d : ℕ) : logs h (tower h d) = d := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [tower,logs]
    rw [Nat.log_pow (by decide : 1 < 2)]
    exact ih

theorem monotone_logs (h : ℕ) : Monotone (logs h) := by
  induction h with
  | zero => exact fun _ _ e => e
  | succ h ih => exact fun _ _ e => ih (Nat.log_mono_right e)

theorem round_down {h n : ℕ} (bound : tower h 1 ≤ n) :
    tower h (logs h n) ≤ n := by
  induction h generalizing n with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [tower,logs] at *
    have pos : 0 < n := lt_of_lt_of_le (by positivity) bound
    have u := Nat.log_mono_right (b := 2) bound
    rw [Nat.log_pow (by decide : 1 < 2)] at u
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (ih u)).trans
      (Nat.pow_log_le_self 2 (Nat.ne_of_gt pos))

theorem square_le_exp (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith

theorem absorb {x a : ℕ} (ha : 1 ≤ a) (hx : 8*a^2 ≤ x) : x^a ≤ 2^x := by
  let k := x/a
  have big : 4*a ≤ k := (Nat.le_div_iff_mul_le ha).2 (by nlinarith)
  have split : x < (k+1)*a := by
    have d : x%a + a*k = x := Nat.mod_add_div x a
    have r : x%a < a := Nat.mod_lt x ha
    nlinarith
  have h : x ≤ 2^k :=
    le_trans (by nlinarith : x ≤ k^2) (square_le_exp k (by omega))
  calc
    x^a ≤ (2^k)^a := Nat.pow_le_pow_left h _
    _ = 2^(k*a) := (pow_mul 2 k a).symm
    _ ≤ 2^x := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self x a)

theorem higher {x a : ℕ} (ha : 2 ≤ a) (hx : a ≤ x) (h : ℕ) :
    (tower h x)^a ≤ tower h (x^a) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    simp only [tower]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have big := hx.trans (no_smaller h x)
    exact le_trans (le_trans (Nat.mul_le_mul_left _ big)
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) ha)) ih

#print axioms round_down
#print axioms absorb
#print axioms higher


/-- The two handwritten inputs are separated. The transfer includes the
bound for the chord error at the chosen scale. -/
def Transfer (U F : ℕ → ℕ) (C : ℕ) : Prop :=
  ∀ k D n : ℕ, 2 ≤ D → 1000000*D ≤ k → 2^((2*k)^C) ≤ n →
    (U n : ℝ)/(n:ℝ)^2 ≤ 8 * (1/(32*(D:ℝ)) +
        max (256/(k:ℝ)) (29376 * (F (2*k):ℝ)/(2*(k:ℝ))^2))

def Generic (F : ℕ → ℕ) (h A : ℕ) : Prop :=
  ∀ x m : ℕ, 2 ≤ x → tower h (x^A) ≤ m → x * F m ≤ m^2

theorem scalar {u f d k n : ℝ} (hd : 0 < d) (hn : 0 < n) (hk : 1000000*d ≤ k)
    (hf : 1000000*d*f ≤ (2*k)^2)
    (hu : u/n^2 ≤ 8*(1/(32*d) + max (256/k) (29376*f/(2*k)^2))) :
    d*u < n^2 := by
  have kp : 0 < k := by linarith
  have a : 256/k ≤ 1/(32*d) := by
    rw [div_le_div_iff₀ kp (by positivity)]
    linarith
  have b : 29376*f/(2*k)^2 ≤ 1/(32*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos kp]
  have c := hu.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (max_le a b)) (by norm_num))
  have e : (8:ℝ)*(1/(32*d)+1/(32*d))=1/(2*d) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)] at c
  nlinarith [sq_pos_of_pos hn]

theorem finiteDrop {U F : ℕ → ℕ} {h A C D n : ℕ}
    (a : 1 ≤ A) (c : 1 ≤ C)
    (small : Generic F h A) (locality : Transfer U F C)
    (hd : 1000000 ≤ D) (dc : 2*C ≤ D)
    (hn : tower (h+1) (D^((3*A)*(2*C))) ≤ n) :
    D^2 * U n < n^2 := by
  let x := D^(3*A)
  let k := tower h x
  have xbig : 1000000*D^2 ≤ x := by
    calc
      _ ≤ D*D^2 := Nat.mul_le_mul_right _ hd
      _ = D^3 := by ring
      _ ≤ x := Nat.pow_le_pow_right (by omega) (by omega)
  have dx : D ≤ x := by
    exact le_trans (Nat.le_self_pow (by omega : 3*A ≠ 0) D) le_rfl
  have dk : 1000000*D^2 ≤ k := xbig.trans (no_smaller h x)
  have kk : 2 ≤ k := le_trans (by omega : 2 ≤ D) (dx.trans (no_smaller h x))
  have lower : tower h ((1000000*D^2)^A) ≤ 2*k := by
    have lt : 1000000*D^2 ≤ D^3 :=
      (Nat.mul_le_mul_right _ hd).trans_eq (by ring)
    have b := monotone_tower h (Nat.pow_le_pow_left lt A)
    rw [← pow_mul] at b
    exact b.trans (show k ≤ 2*k by omega)
  have shape := small _ _ (by nlinarith : 2 ≤ 1000000*D^2) lower
  have high : 2^((2*k)^C) ≤ n := by
    refine le_trans ?_ hn
    simp only [tower]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (k^2)^C := Nat.pow_le_pow_left (by nlinarith) C
      _ = k^(2*C) := (pow_mul k 2 C).symm
      _ ≤ tower h (x^(2*C)) := higher (by omega) (dc.trans dx) h
      _ = _ := by unfold x; rw [← pow_mul]
  have dd : 2 ≤ D^2 := by nlinarith
  have u := locality k (D^2) n dd dk high
  have dn : 0 < n := lt_of_lt_of_le (by positivity) high
  have dd' : (0:ℝ) < ((D^2:ℕ):ℝ) := by exact_mod_cast (show 0 < D^2 by omega)
  have res := scalar dd' (by exact_mod_cast dn : (0:ℝ) < n)
    (by exact_mod_cast dk : 1000000*((D^2:ℕ):ℝ) ≤ (k:ℝ))
    (by exact_mod_cast shape :
      1000000*((D^2:ℕ):ℝ)*(F (2*k):ℝ) ≤ (2*(k:ℝ))^2) u
  exact_mod_cast res

/-- Conversion to h+2 iterated binary logarithms, with a square to spare. -/
theorem rate_of_inputs {U F : ℕ → ℕ} {h A C : ℕ}
    (a : 1 ≤ A) (c : 1 ≤ C) (small : Generic F h A) (locality : Transfer U F C) :
    ∃ N, ∀ n, N ≤ n → (logs (h+2) n)^2 * U n < n^2 := by
  let b := (3*A)*(2*C)
  let d := 1000000 + 2*C + 8*b^2
  refine ⟨tower (h+2) d, ?_⟩
  intro n hn
  let D := logs (h+2) n
  have g : d ≤ D := by
    have t := monotone_logs (h+2) hn
    rw [logs_inv] at t
    exact t
  have r : D^b ≤ 2^D := absorb (by unfold b; have ha : 0 < A := a; have hc : 0 < C := c; exact Nat.succ_le_of_lt (by positivity)) (by unfold d at g; omega)
  have e : tower (h+2) 1 ≤ n := (monotone_tower _ (by unfold d; omega)).trans hn
  have shift (z : ℕ) : ∀ i : ℕ, tower i (2^z) = tower (i+1) z := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [tower] at *; rw [ih]
  have u := monotone_tower (h+1) r
  rw [shift] at u
  exact finiteDrop a c small locality (by unfold d at g; omega) (by unfold d at g; omega)
    (u.trans (round_down e))

#print axioms scalar
#print axioms finiteDrop
#print axioms rate_of_inputs
end Rate104

end
/- End of Rate104 -/

/- Start of Weighted104 -/
section


/-! Ordered weighted Turán inequality for the graphs on endpoint labels. -/
open Finset
noncomputable section
namespace Pitch104

variable {ι : Type*} [DecidableEq ι] (G : ι → ι → Prop) [DecidableRel G] (w : ι → ℝ)
def wdeg (s : Finset ι) (i : ι) : ℝ := ∑ j ∈ s, if G i j then w j else 0
def wtEdges (s : Finset ι) : ℝ := ∑ i ∈ s, w i * wdeg G w s i

theorem cut_edges (sym : ∀ i j, G i j → G j i)
    {s t : Finset ι} (sub : t ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i)
    {D : ℝ} (bd : ∀ i ∈ s, wdeg G w s i ≤ D) :
    wtEdges G w s ≤ wtEdges G w t + 2*((∑ i ∈ s, w i) - ∑ i ∈ t, w i)*D := by
  have swap : ∑ i ∈ t, w i * wdeg G w (s \ t) i =
      ∑ i ∈ s \ t, w i * wdeg G w t i := by
    simp only [wdeg, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have e : G i j ↔ G j i := ⟨sym i j,sym j i⟩
    simp [e,mul_comm,mul_ite]
  have iden : ∑ i ∈ t, w i * wdeg G w s i =
      ∑ i ∈ s \ t, w i * wdeg G w t i + wtEdges G w t := by
    rw [← swap, wtEdges, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [← mul_add,wdeg,sum_sdiff sub]
  have ht (i : ι) (hi : i ∈ s \ t) : wdeg G w t i ≤ D := by
    apply le_trans _ (bd i (mem_sdiff.mp hi).1)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro j hj _
    split
    · exact hw j hj
    · exact le_rfl
  have bound (q : Finset ι) (hq : ∀ i ∈ s \ t, wdeg G w q i ≤ D) :
      ∑ i ∈ s \ t, w i * wdeg G w q i ≤ ((∑ i ∈ s, w i) - ∑ i ∈ t, w i)*D := by
    rw [← sum_sdiff_eq_sub sub, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hq i hi) (hw i (mem_sdiff.mp hi).1)
  have top := bound s fun i hi => bd i (mem_sdiff.mp hi).1
  have low := bound t ht
  have old := sum_sdiff sub (f := fun i => w i * wdeg G w s i)
  change ∑ i ∈ s, w i * wdeg G w s i ≤ _
  linarith only [old,iden,top,low]

theorem weighted_turan (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬G i i)
    (k : ℕ) (s : Finset ι) (hw : ∀ i ∈ s, 0 ≤ w i)
    (cl : ∀ u : Finset ι, u ⊆ s → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → G i j) → u.card ≤ k+1) :
    (k+1:ℝ)*wtEdges G w s ≤ (k:ℝ)*(∑ i ∈ s, w i)^2 := by
  induction k generalizing s with
  | zero =>
    have no (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : ¬G i j := by
      intro e
      have ne : i ≠ j := by rintro rfl; exact irr _ e
      have small := cl {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by
        simp only [mem_insert,mem_singleton]
        rintro a (rfl|rfl) b (rfl|rfl) hab <;> first | exact e | exact sym _ _ e | exact False.elim (hab rfl))
      simp [ne] at small
    have zero : wtEdges G w s = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have d : wdeg G w s i = 0 := sum_eq_zero fun j hj => if_neg (no i hi j hj)
      rw [d,mul_zero]
    simp [zero]
  | succ k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,top⟩ := exists_max_image s (wdeg G w s) hs
      let t := s.filter (fun j => G x j)
      have sub : t ⊆ s := filter_subset _ _
      have clt : ∀ u : Finset ι, u ⊆ t →
          (∀ i ∈ u, ∀ j ∈ u, i ≠ j → G i j) → u.card ≤ k+1 := by
        intro u hu pair
        have hn (i : ι) (hi : i ∈ u) : G x i := (mem_filter.mp (hu hi)).2
        have nmem : x ∉ u := fun h => irr x (hn _ h)
        have such := cl (insert x u) (insert_subset hx (hu.trans sub)) (by
          simp only [mem_insert]
          rintro i (rfl|hi) j (rfl|hj) ne
          · exact False.elim (ne rfl)
          · exact hn _ hj
          · exact sym _ _ (hn _ hi)
          · exact pair _ hi _ hj ne)
        rw [card_insert_of_notMem nmem] at such
        omega
      have step := ih t (fun i hi => hw _ (sub hi)) clt
      have cut := cut_edges G w sym sub hw top
      have degree : wdeg G w s x = ∑ i ∈ t, w i := by
        simp [wdeg,t,Finset.sum_filter]
      rw [degree] at cut
      push_cast
      have hp : 0 < (k:ℝ)+1 := by positivity
      have a := mul_le_mul_of_nonneg_left cut
        (show 0 ≤ ((k:ℝ)+1)*(k+1+1) from by positivity)
      have b := mul_le_mul_of_nonneg_left step (show 0 ≤ (k:ℝ)+1+1 from by positivity)
      apply le_of_mul_le_mul_left _ hp
      linarith only [a,b,sq_nonneg (((k:ℝ)+1)*(∑ i ∈ s,w i) - ((k:ℝ)+1+1)*(∑ i ∈ t,w i))]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [wtEdges]

theorem axis_three_quarters (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬G i i)
    (s : Finset ι) (hw : ∀ i ∈ s, 0 ≤ w i)
    (cl : ∀ u : Finset ι, u ⊆ s → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → G i j) → u.card ≤ 4) :
    wtEdges G (fun i => Real.sqrt (w i) * w i) s ≤
      3/4*(∑ i ∈ s, w i)*(∑ i ∈ s, w i ^ 2) := by
  have tw := weighted_turan G (fun i => Real.sqrt (w i) * w i) sym irr 3 s
    (fun i hi => mul_nonneg (Real.sqrt_nonneg _) (hw i hi)) cl
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) w
  have e : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  rw [e] at h
  norm_num at tw
  linarith only [h,tw]

#print axioms weighted_turan
#print axioms axis_three_quarters
end Pitch104

end
end
/- End of Weighted104 -/

/- Start of BallBounds -/
section

open MvPolynomial
noncomputable section
namespace Ball104

variable {ι σ : Type}

abbrev Nested (ι σ : Type) := MvPolynomial ι (MvPolynomial σ ℝ)

/-- Uniform degree in the parameters of the coefficients of a polynomial in x. -/
def Bnd (p : Nested ι σ) (n : ℕ) : Prop := ∀ m, (coeff m p).totalDegree ≤ n

namespace Bnd
variable {p q : Nested ι σ} {n e : ℕ}

lemma mono (hp : Bnd p n) (h : n ≤ e) : Bnd p e :=
  fun m => le_trans (hp m) h

lemma const (a : MvPolynomial σ ℝ) (h : a.totalDegree ≤ n) : Bnd (ι := ι) (C a) n := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact h
  · simp

lemma var (i : ι) : Bnd (σ := σ) (X i) n := by
  classical
  intro m
  rw [coeff_X]
  split <;> simp

lemma mon (β : ι →₀ ℕ) {a : MvPolynomial σ ℝ} (h : a.totalDegree ≤ n) :
    Bnd (monomial β a) n := by
  classical
  intro m
  rw [coeff_monomial]
  split
  · exact h
  · simp

lemma add (hp : Bnd p n) (hq : Bnd q n) : Bnd (p+q) n := by
  intro m
  rw [coeff_add]
  exact le_trans (totalDegree_add _ _) (max_le (hp m) (hq m))

lemma sub (hp : Bnd p n) (hq : Bnd q n) : Bnd (p-q) n := by
  intro m
  rw [coeff_sub]
  exact le_trans (totalDegree_sub _ _) (max_le (hp m) (hq m))

lemma mul (hp : Bnd p n) (hq : Bnd q e) : Bnd (p*q) (n+e) := by
  classical
  intro m
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp j.1) (hq j.2))

lemma pow (hp : Bnd p n) (k : ℕ) : Bnd (p^k) (k*n) := by
  induction k with
  | zero =>
    rw [pow_zero]
    simpa using (const (ι := ι) (1 : MvPolynomial σ ℝ) (by simp : (1 : MvPolynomial σ ℝ).totalDegree ≤ 0))
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp

lemma sum {α : Type} {t : Finset α} (f : α → Nested ι σ)
    (h : ∀ i ∈ t, Bnd (f i) n) : Bnd (∑ i ∈ t, f i) n := by
  classical
  induction t using Finset.induction_on with
  | empty => intro m; simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma derivative (hp : Bnd p n) (i : ι) : Bnd (pderiv i p) n := by
  intro m
  rw [coeff_pderiv]
  apply le_trans (totalDegree_mul _ _)
  have he : (↑(m i) + 1 : MvPolynomial σ ℝ) = C ((m i:ℝ)+1) := by simp
  rw [he,totalDegree_C,add_zero]
  exact hp _

lemma prod {α : Type} {t : Finset α} (f : α → Nested ι σ) (d : α → ℕ)
    (h : ∀ i ∈ t, Bnd (f i) (d i)) : Bnd (∏ i ∈ t, f i) (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const (ι := ι) (1 : MvPolynomial σ ℝ) (by simp : (1 : MvPolynomial σ ℝ).totalDegree ≤ 0))
  | insert j t hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end Bnd

def baseRing (ι σ : Type) : ℝ →+* Nested ι σ := C.comp C

theorem nest_substitute {ρ : Type} (p : MvPolynomial ρ ℝ)
    (g : ρ → Nested ι σ) (hb : ∀ i, Bnd (g i) 1) (hd : ∀ i, (g i).totalDegree ≤ 1) :
    Bnd (eval₂ (baseRing ι σ) g p) p.totalDegree ∧
    (eval₂ (baseRing ι σ) g p).totalDegree ≤ p.totalDegree := by
  classical
  rw [eval₂_eq]
  constructor
  · apply Bnd.sum
    intro d h
    have a : Bnd ((baseRing ι σ) (coeff d p)) 0 := Bnd.const _ (by simp)
    have b : Bnd (∏ i ∈ d.support, g i ^ d i) (∑ i ∈ d.support, d i) := by
      apply Bnd.prod _ (fun i => d i)
      intro i _
      simpa only [mul_one] using (hb i).pow (d i)
    apply (a.mul b).mono
    rw [zero_add]
    exact le_totalDegree h
  · refine totalDegree_finsetSum_le fun d h => ?_
    apply le_trans (totalDegree_mul _ _)
    simp only [baseRing,RingHom.comp_apply,totalDegree_C,zero_add]
    apply le_trans (totalDegree_finsetProd _ _)
    refine le_trans (Finset.sum_le_sum ?_) (le_totalDegree h)
    intro i _
    calc
      ((g i) ^ d i).totalDegree ≤ d i * (g i).totalDegree := totalDegree_pow ..
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hd i)
      _ = d i := mul_one _

#print axioms Bnd.derivative
#print axioms nest_substitute
end Ball104

end
end
/- End of BallBounds -/

/- Start of BallSites -/
section


/-! Equations for all selected ordered unit-circle triples in a common coordinate space. -/

open Set MvPolynomial
noncomputable section
namespace Ball104.Physical

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m
abbrev Label (m : ℕ) := Fin m ⊕ Triple m
abbrev Dim (m : ℕ) := Label m × Fin 2
abbrev Space (m : ℕ) := Dim m → ℝ
abbrev Poly (m : ℕ) := MvPolynomial (Dim m ⊕ Fin 2) ℝ

variable {m : ℕ}

def pt (w : Space m) (i : Label m) : Point :=
  WithLp.toLp 2 (fun j => w (i,j))

lemma pt_ct (i : Label m) : Continuous (fun w : Space m => pt w i) := by
  have h : Continuous (fun w : Space m => fun j : Fin 2 => w (i,j)) :=
    continuous_pi fun j => continuous_apply _
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

def member (e : Triple m) : Fin 3 → Fin m := ![e.1,e.2.1,e.2.2]

def endPt (e : Triple m) (i : Fin 2) : Fin m := if i = 0 then e.2.1 else e.2.2

def shape (t : Triple m) (w : Space m) (i : Fin 2) : ℝ :=
  dist (pt w (.inl t.1)) (pt w (.inl (endPt t i))) ^ 2

def inc (J : Finset (Triple m)) : Set (Space m) :=
  {w | ∀ t ∈ J, ∀ i, dist (pt w (.inl (member t i))) (pt w (.inr t)) = 1}

theorem shape_ct (t : Triple m) : Continuous (shape t) := by
  apply continuous_pi
  intro i
  exact ((pt_ct _).dist (pt_ct _)).pow 2

theorem inc_closed (J : Finset (Triple m)) : IsClosed (inc J) := by
  unfold inc
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_eq ((pt_ct _).dist (pt_ct _)) continuous_const

def distance (a b : Label m) : Poly m :=
  ∑ i : Fin 2, (X (.inl (a,i)) - X (.inl (b,i)))^2

def equation (J : Finset (Triple m)) (e : Triple m) : Poly m :=
  (∑ t ∈ J, ∑ i : Fin 3, (distance (.inl (member t i)) (.inr t) - 1)^2) +
  (∑ i : Fin 2, (distance (.inl e.1) (.inl (endPt e i)) - X (.inr i))^2)

lemma distance_degree (a b : Label m) : (distance a b).totalDegree ≤ 2 := by
  refine totalDegree_finsetSum_le fun i _ => ?_
  exact (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_sub _ _).trans (by simp : _ ≤ 1)))

theorem eq_degree (J : Finset (Triple m)) (e : Triple m) :
    (equation J e).totalDegree ≤ 4 := by
  unfold equation
  apply le_trans (totalDegree_add _ _)
  refine max_le (totalDegree_finsetSum_le fun t _ => totalDegree_finsetSum_le fun i _ => ?_)
    (totalDegree_finsetSum_le fun i _ => ?_)
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      ((totalDegree_sub _ _).trans (max_le (distance_degree _ _) (by simp))))
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      ((totalDegree_sub _ _).trans (max_le (distance_degree _ _) (by simp))))

lemma distance_eval (a b : Label m) (w : Space m) (y : Fin 2 → ℝ) :
    eval (Sum.elim w y) (distance a b) = dist (pt w a) (pt w b) ^ 2 := by
  simp [distance,pt,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]

theorem eq_eval (J : Finset (Triple m)) (e : Triple m) (w : Space m) (y : Fin 2 → ℝ) :
    eval (Sum.elim w y) (equation J e) =
      (∑ t ∈ J, ∑ i : Fin 3, (dist (pt w (.inl (member t i))) (pt w (.inr t)) ^ 2 - 1)^2) +
      ∑ i : Fin 2, (shape e w i - y i)^2 := by
  simp only [equation,map_add,map_sum,map_sub,map_pow,map_one,eval_X,distance_eval]
  rfl

theorem eq_nonneg (J : Finset (Triple m)) (e : Triple m) (w : Space m) (y : Fin 2 → ℝ) :
    0 ≤ eval (Sum.elim w y) (equation J e) := by
  rw [eq_eval]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem eq_zero (J : Finset (Triple m)) (e : Triple m) (w : Space m) (y : Fin 2 → ℝ) :
    eval (Sum.elim w y) (equation J e) = 0 ↔ w ∈ inc J ∧ shape e w = y := by
  have sq (a b : Point) : dist a b ^ 2 = 1 ↔ dist a b = 1 := by
    rw [sq_eq_one_iff]
    exact or_iff_left (by linarith [dist_nonneg (x := a) (y := b)])
  rw [eq_eval,add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sq_eq_zero_iff, sub_eq_zero,sq,Finset.mem_univ,forall_true_left,inc,mem_ofPred_eq,funext_iff]

#print axioms eq_nonneg
#print axioms eq_zero
#print axioms eq_degree
end Ball104.Physical

end
end
/- End of BallSites -/

/- Start of BallDeriv -/
section


open Set Filter Topology MvPolynomial
noncomputable section
namespace Ball104
variable {ι : Type}

def along [DecidableEq ι] (x : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j => if j = i then x j + t else x j

@[simp] theorem along_zero [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    along x i 0 = x := by funext j; simp [along]

theorem line_deriv [DecidableEq ι] (x : ι → ℝ) (i : ι) (p : MvPolynomial ι ℝ) :
    HasDerivAt (fun t => eval (along x i t) p) (eval x (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    have hx : HasDerivAt (fun t => eval (along x i t) (X j)) (eval x (pderiv i (X j))) 0 := by
      by_cases h : j = i
      · subst j
        simpa [along] using (hasDerivAt_id' (0:ℝ)).const_add (x i)
      · simpa [along,h,Ne.symm h,pderiv_X_of_ne] using hasDerivAt_const (0:ℝ) (x j)
    simpa only [map_mul,pderiv_mul,map_add,along_zero,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using! hp.mul hx

theorem critical_point (p : MvPolynomial ι ℝ) {x : ι → ℝ}
    (minim : ∀ w, eval x p ≤ eval w p) (i : ι) :
    eval x (pderiv i p) = 0 := by
  classical
  have h : IsLocalMin (fun t => eval (along x i t) p) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ univ_mem
    intro t _
    change eval (along x i 0) p ≤ eval (along x i t) p
    rw [along_zero]
    exact minim _
  exact h.hasDerivAt_eq_zero (line_deriv x i p)

/-- Each partial derivative drops the degree by at least one unless zero. -/
theorem partial_degree {R : Type} [CommSemiring R] (p : MvPolynomial ι R) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have hn : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    intro h
    apply hm
    rw [coeff_pderiv,h,zero_mul]
  have d := le_totalDegree hn
  change Finsupp.degree (m + Finsupp.single i 1) ≤ p.totalDegree at d
  rw [map_add,Finsupp.degree_single] at d
  change Finsupp.degree m ≤ p.totalDegree - 1
  omega

#print axioms critical_point
#print axioms partial_degree
end Ball104

end
end
/- End of BallDeriv -/

/- Start of BallIndex -/
section

open MvPolynomial
noncomputable section
namespace Ball104

def orderLimit (ι : Type) [Fintype ι] := 4 * Fintype.card ι + 6

variable {ι : Type} [Fintype ι]

def Ix (ι : Type) [Fintype ι] := {m : ι →₀ ℕ // Finsupp.degree m ≤ orderLimit ι}

def indexCode (m : Ix ι) (i : ι) : Fin (orderLimit ι + 1) :=
  ⟨m.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i m.val).trans m.property)⟩

theorem index_inject : Function.Injective (indexCode (ι := ι)) := by
  intro a b h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

instance : Fintype (Ix ι) := by
  classical
  exact Fintype.ofInjective indexCode index_inject

theorem index_bound :
    Fintype.card (Ix ι) ≤ (4 * Fintype.card ι + 7) ^ Fintype.card ι := by
  classical
  have h := Fintype.card_le_of_injective indexCode (index_inject (ι := ι))
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

def high (m : Ix ι) := ∃ i : ι, 5 ≤ m.val i

theorem low_degree {m : Ix ι} (low : ¬high m) :
    Finsupp.degree m.val ≤ 4 * Fintype.card ι := by
  classical
  have h (i : ι) : m.val i ≤ 4 := Nat.le_of_lt_succ (lt_of_not_ge (fun hi => low ⟨i,hi⟩))
  rw [Finsupp.degree_apply]
  calc
    _ ≤ ∑ _i ∈ m.val.support, 4 := Finset.sum_le_sum fun i _ => h i
    _ ≤ 4 * Fintype.card ι := by
      rw [Finset.sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)

def basisVector (x : ι → ℝ) (m : Ix ι) : ℝ :=
  m.val.prod fun i n => x i ^ n

theorem basis_ne (x : ι → ℝ) : basisVector x ≠ 0 := by
  intro h
  let m : Ix ι := ⟨0,by simp⟩
  have hh := congrFun h m
  simp [basisVector,m] at hh

theorem recover_row (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ orderLimit ι)
    (x : ι → ℝ) : ∑ m : Ix ι, coeff m.val p * basisVector x m = eval x p := by
  classical
  let f : p.support → Ix ι :=
    fun d => ⟨d.val,le_trans (le_totalDegree d.property) hp⟩
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (congrArg (fun w : Ix ι => w.val) h)
  rw [eval_eq]
  let T := Finset.univ.image f
  let a : Ix ι → ℝ := fun m => coeff m.val p * basisVector x m
  have zero : ∀ m ∈ (Finset.univ : Finset (Ix ι)), m ∉ T → a m = 0 := by
    intro m _ hm
    have h : m.val ∉ p.support := by
      intro h
      exact hm (Finset.mem_image.mpr ⟨⟨m.val,h⟩,Finset.mem_univ _,rfl⟩)
    unfold a
    rw [notMem_support_iff.mp h,zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ T) zero]
  unfold T
  rw [Finset.sum_image inj.injOn]
  exact Finset.sum_attach p.support (fun d => coeff d p * d.prod fun i e => x i ^ e)

#print axioms index_bound
#print axioms recover_row
end Ball104

end
end
/- End of BallIndex -/

/- Start of BallMatrix -/
section


namespace Ball104

open scoped BigOperators

/-- A matrix with identity high rows and negative identity on the low columns of
the low rows at one specialization has a nonzero determinant polynomial. Its degree
is bounded by the number of rows times the entry degree, and every specialization
with a nonzero kernel vector is a zero of that polynomial. -/
theorem matrix_certificate {ι σ : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℝ)) (high : ι → Prop) (v : σ → ℝ) (d : ℕ)
    (hdeg : ∀ i j, (M i j).totalDegree ≤ d)
    (hhigh : ∀ i, high i → ∀ j, MvPolynomial.eval v (M i j) = if i = j then 1 else 0)
    (hlow : ∀ i, ¬high i → ∀ j, ¬high j →
      MvPolynomial.eval v (M i j) = if i = j then -1 else 0) :
    M.det ≠ 0 ∧ M.det.totalDegree ≤ Fintype.card ι * d ∧
      ∀ (p : σ → ℝ) (w : ι → ℝ), w ≠ 0 →
        (∀ i, ∑ j, MvPolynomial.eval p (M i j) * w j = 0) →
        MvPolynomial.eval p M.det = 0 := by
  classical
  let A (p : σ → ℝ) := (MvPolynomial.eval p).mapMatrix M
  have hentry (p : σ → ℝ) (i j : ι) : A p i j = MvPolynomial.eval p (M i j) := rfl
  have hdet (p : σ → ℝ) : MvPolynomial.eval p M.det = (A p).det :=
    (MvPolynomial.eval p).map_det M
  have hkernel (w : ι → ℝ) (hw : (A v).mulVec w = 0) : w = 0 := by
    have hrow (i : ι) : ∑ j, A v i j * w j = 0 := congrFun hw i
    have hhigh_zero (i : ι) (hi : high i) : w i = 0 := by
      have hsum : ∑ j, A v i j * w j = ∑ j, if j = i then w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hentry, hhigh i hi j]
        obtain rfl | hji := eq_or_ne j i
        · simp
        · simp [hji, Ne.symm hji]
      simpa [hsum] using hrow i
    funext i
    by_cases hi : high i
    · exact hhigh_zero i hi
    · have hsum : ∑ j, A v i j * w j = ∑ j, if j = i then -w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : high j
        · simp [hhigh_zero j hj]
        · rw [hentry, hlow i hi j hj]
          obtain rfl | hji := eq_or_ne j i
          · simp
          · simp [hji, Ne.symm hji]
      simpa [hsum] using hrow i
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hspecialized : (A v).det = 0 := by rw [← hdet, hzero, map_zero]
    obtain ⟨w, hw, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspecialized
    exact hw (hkernel w heq)
  · rw [Matrix.det_apply']
    apply MvPolynomial.totalDegree_finsetSum_le
    intro e _
    have hsign : (((Equiv.Perm.sign e : ℤ) : MvPolynomial σ ℝ)).totalDegree = 0 := by
      rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ), MvPolynomial.totalDegree_C]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [hsign, zero_add]
    calc
      _ ≤ ∑ j : ι, (M (e j) j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _ : ι, d := Finset.sum_le_sum fun j _ => hdeg (e j) j
      _ = _ := by simp
  · intro p w hw hrow
    rw [hdet]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w, hw, ?_⟩
    funext i
    simpa only [Matrix.mulVec, dotProduct, hentry, Pi.zero_apply] using hrow i

#print axioms matrix_certificate

end Ball104

end
/- End of BallMatrix -/

/- Start of BallTopology -/
section


/-!
# Critical values detect interior of a real projection

The central argument uses connectedness of the target and compactness of
a penalty sublevel. No regularity of the zero set of H is needed.
-/
open Set Filter Topology
noncomputable section
namespace Ball104

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a compact sublevel, the strict event is open and its non-strict
counterpart closed. If they agree on the connected set s then any one
strict witness propagates over the whole set. -/
theorem pass_level (K : X → Y → ℝ) (hK : Continuous (Function.uncurry K))
    {B : Set X} (hB : IsCompact B) {r : ℝ}
    (hsub : ∀ x y, K x y ≤ r → x ∈ B)
    {s : Set Y} (hs : IsPreconnected s) {x₀ : X} {y₀ : Y} (hy : y₀ ∈ s)
    (h₀ : K x₀ y₀ < r)
    (hreg : ∀ y ∈ s, ∀ x, K x y = r → (∀ w, K x y ≤ K w y) → False) :
    ∀ y ∈ s, ∃ w, K w y < r := by
  let A := {y | ∃ w, K w y < r}
  let C := Prod.snd '' {q : B × Y | K q.1.val q.2 ≤ r}
  have aopen : IsOpen A := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro y ⟨w,hw⟩
    have cont : Continuous (fun z => K w z) :=
      hK.comp (continuous_const.prodMk continuous_id)
    exact ⟨{z | K w z < r},fun _ hz => ⟨w,hz⟩,isOpen_lt cont continuous_const,hw⟩
  have cclosed : IsClosed C := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB
    have cont : Continuous (fun q : B × Y => K q.1.val q.2) :=
      hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact isClosedMap_snd_of_compactSpace _ (isClosed_le cont continuous_const)
  have ac : A ⊆ C := by
    rintro y ⟨w,hw⟩
    exact ⟨(⟨w,hsub w y hw.le⟩,y),hw.le,rfl⟩
  have ca : ∀ y ∈ s, y ∈ C → y ∈ A := by
    rintro _ hy' ⟨⟨w,y⟩,hw,rfl⟩
    change K w.val y ≤ r at hw
    by_contra hn
    have low : ∀ z, r ≤ K z y := fun z => le_of_not_gt fun h => hn ⟨z,h⟩
    exact hreg y hy' w.val (hw.antisymm (low w.val)) fun z => hw.trans (low z)
  have cover : s ⊆ A ∪ Cᶜ := by
    intro y ys
    by_cases h : y ∈ C
    · exact Or.inl (ca y ys h)
    · exact Or.inr h
  intro y ys
  by_contra hn
  obtain ⟨z,_,za,zc⟩ := hs A Cᶜ aopen cclosed.isOpen_compl cover
    ⟨y₀,hy,x₀,h₀⟩ ⟨y,ys,fun h => hn (ca y ys h)⟩
  exact zc (ac za)

/-- If these strict witnesses exist at every sufficiently large multiplier
then a zero of H exists in the same compact sublevel at each target. -/
theorem penalty_zero (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (H : X → Y → ℝ) (hH : Continuous (Function.uncurry H)) (hn : ∀ x y, 0 ≤ H x y)
    {r : ℝ} (hc : IsCompact {x | f x ≤ r})
    {s : Set Y} (hs : IsPreconnected s) {x₀ : X} {y₀ : Y} (hy : y₀ ∈ s)
    (h₀ : f x₀ < r) (hz : H x₀ y₀ = 0)
    (reg : ∀ᶠ L : ℝ in atTop, ∀ y ∈ s, ∀ x, f x + L * H x y = r →
      (∀ w, f x + L * H x y ≤ f w + L * H w y) → False) :
    ∀ y ∈ s, ∃ w, f w ≤ r ∧ H w y = 0 := by
  intro y ys
  have cont : Continuous (fun x => H x y) := hH.comp (continuous_id.prodMk continuous_const)
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn ⟨x₀,h₀.le⟩ cont.continuousOn
  refine ⟨v,hv,?_⟩
  by_contra bad
  have pos : 0 < H v y := lt_of_le_of_ne (hn v y) (Ne.symm bad)
  obtain ⟨L,hr,lp,big⟩ := (reg.and ((eventually_gt_atTop 0).and
    (eventually_gt_atTop (r / H v y)))).exists
  have sub : ∀ x z, f x + L * H x z ≤ r → f x ≤ r :=
    fun x z h => (le_add_of_nonneg_right (mul_nonneg lp.le (hn x z))).trans h
  obtain ⟨w,hw⟩ := pass_level (fun x z => f x + L * H x z)
    ((hf.comp continuous_fst).add (continuous_const.mul hH)) hc sub hs hy
    (x₀ := x₀) (by simpa [hz] using h₀) hr y ys
  have le : H v y ≤ H w y := hmin (sub w y hw.le)
  have t := (div_lt_iff₀ pos).mp big
  exact (not_le_of_gt t) ((mul_le_mul_of_nonneg_left le lp.le).trans
    ((le_add_of_nonneg_left (hf0 w)).trans hw.le))

#print axioms pass_level
#print axioms penalty_zero
end Ball104

end
end
/- End of BallTopology -/

/- Start of Bisect5 -/
section

/-! The center of a noncollinear triple. All coordinates in the plane are real. -/
noncomputable section
namespace Circle5.Plane
abbrev XY := Fin 2 → ℝ
abbrev Eu := EuclideanSpace ℝ (Fin 2)
def norm2 (x : XY) : ℝ := x 0 ^ 2 + x 1 ^ 2
def d2 (a b : XY) := norm2 (b - a)
def det (u v : XY) := 2 * (u 0 * v 1 - u 1 * v 0)
def num (u v : XY) : XY :=
  ![norm2 u * v 1 - norm2 v * u 1,norm2 v * u 0 - norm2 u * v 0]
def tri (a b c : XY) := det (b - a) (c - a)
def solve (a b c : XY) : XY := fun i => a i + num (b - a) (c - a) i / tri a b c
def same (a b c o : XY) := d2 a o = d2 b o ∧ d2 a o = d2 c o

theorem coord (a b : Eu) : d2 a.ofLp b.ofLp = dist a b ^ 2 := by
  simp [d2,norm2,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,Fin.sum_univ_two]
  ring

theorem dist_left (a b : XY) : d2 b a = d2 a b := by simp [d2,norm2]; ring

theorem bisect (a b o : XY) :
    d2 a o = d2 b o ↔
    norm2 (b-a) = 2*((b-a) 0 * (o-a) 0 + (b-a) 1 * (o-a) 1) := by
  simp only [d2,norm2,Pi.sub_apply]
  constructor <;> intro e <;> linarith only [e]

theorem cramer (u v w : XY)
    (a : norm2 u = 2*(u 0 * w 0 + u 1 * w 1))
    (b : norm2 v = 2*(v 0 * w 0 + v 1 * w 1)) :
    ∀ i, num u v i = det u v * w i := by
  intro i
  unfold num det
  rw [a,b]
  fin_cases i <;> simp <;> ring

theorem product (u v : XY) :
    norm2 (num u v) = norm2 u * norm2 v * norm2 (v-u) := by
  simp [num,norm2]
  ring

theorem unit_det {a b c o : XY} (ha : d2 a o = 1) (hb : d2 b o = 1) (hc : d2 c o = 1) :
    tri a b c ^ 2 = d2 a b * d2 a c * d2 b c := by
  have e := cramer (b-a) (c-a) (o-a) ((bisect _ _ _).mp (ha.trans hb.symm))
    ((bisect _ _ _).mp (ha.trans hc.symm))
  have h := product (b-a) (c-a)
  rw [show c - a - (b - a) = c - b by abel] at h
  refine Eq.trans ?_ h
  unfold tri
  change det (b-a) (c-a) ^ 2 = _ ^ 2 + _ ^ 2
  rw [e 0,e 1]
  change (o-a) 0 ^ 2 + (o-a) 1 ^ 2 = 1 at ha
  linear_combination -(det (b-a) (c-a))^2 * ha

theorem solution {a b c : XY} (nz : tri a b c ≠ 0) : same a b c (solve a b c) := by
  have divi (i : Fin 2) : (solve a b c - a) i = num (b-a) (c-a) i / tri a b c := by
    simp [solve]
  have rearrange (u v : XY) (h : det u v ≠ 0) :
      norm2 u = 2*(u 0*(num u v 0/det u v) + u 1*(num u v 1/det u v)) ∧
      norm2 v = 2*(v 0*(num u v 0/det u v) + v 1*(num u v 1/det u v)) := by
    constructor <;> field_simp <;> simp [num,det] <;> ring
  unfold same
  rw [bisect,bisect,divi,divi]
  exact rearrange (b-a) (c-a) nz

theorem unique {a b c o : XY} (nz : tri a b c ≠ 0) (h : same a b c o) : solve a b c = o := by
  have e := cramer (b-a) (c-a) (o-a) ((bisect _ _ _).mp h.1) ((bisect _ _ _).mp h.2)
  funext i
  unfold solve
  rw [e i]
  change a i + tri a b c * (o i - a i) / tri a b c = o i
  field_simp
  <;> ring

theorem actual {a b c o : Eu} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : dist a o = 1) (hb : dist b o = 1) (hc : dist c o = 1) :
    tri a.ofLp b.ofLp c.ofLp ≠ 0 ∧ solve a.ofLp b.ofLp c.ofLp = o.ofLp := by
  have toOne (p : Eu) (e : dist p o = 1) : d2 p.ofLp o.ofLp = 1 := by rw [coord,e,one_pow]
  have h := unit_det (toOne a ha) (toOne b hb) (toOne c hc)
  rw [coord,coord,coord] at h
  have nz : tri a.ofLp b.ofLp c.ofLp ≠ 0 := by
    have : 0 < dist a b ^ 2 * dist a c ^ 2 * dist b c ^ 2 :=
      mul_pos (mul_pos (pow_pos (dist_pos.mpr ab) _) (pow_pos (dist_pos.mpr ac) _))
        (pow_pos (dist_pos.mpr bc) _)
    exact fun z => by rw [←h,z] at this; norm_num at this
  refine ⟨nz,unique nz ?_⟩
  unfold same
  rw [toOne a ha,toOne b hb,toOne c hc]
  exact ⟨rfl,rfl⟩

#print axioms product
#print axioms unit_det
#print axioms solution
#print axioms unique
#print axioms actual
end Circle5.Plane

end
end
/- End of Bisect5 -/

/- Start of Counts104 -/
section


/-!
# Counting centers in Erdős problem 104

We use the definitions from Formal Conjectures. The geometric step is
Mathlib's intersection theorem for two spheres in dimension two.
-/

open EuclideanGeometry Erdos104
open scoped EuclideanGeometry Classical

namespace E104Counts

noncomputable def incident (P : Finset ℝ²) (c : ℝ²) : Finset ℝ² :=
  P.filter fun p => dist p c = 1

def centersAtLeast (P : Finset ℝ²) (k : ℕ) : Set ℝ² :=
  {c | k ≤ (incident P c).card}

@[simp] theorem mem_incident {P : Finset ℝ²} {p c : ℝ²} :
    p ∈ incident P c ↔ p ∈ P ∧ dist p c = 1 :=
  Finset.mem_filter

/-- At unit radius, the center determines the bundled sphere and conversely. -/
theorem unitCircleCount_eq (P : Finset ℝ²) :
    unitCircleCount P = (centersAtLeast P 3).ncard := by
  let circle : ℝ² → Sphere ℝ² := fun c => ⟨c, 1⟩
  have hinj : Function.Injective circle := fun _ _ h => congrArg Sphere.center h
  have hset (c : ℝ²) : {p ∈ (P : Set ℝ²) | p ∈ circle c} = (incident P c : Set ℝ²) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_sphere, circle, Finset.mem_coe, mem_incident]
  unfold unitCircleCount
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext ⟨c, r⟩
  constructor
  · rintro ⟨hr, h⟩
    change r = 1 at hr
    subst r
    refine ⟨c, ?_, rfl⟩
    rw [hset, Set.ncard_coe_finset] at h
    exact h
  · rintro ⟨d, hd, he⟩
    rw [← he]
    refine ⟨rfl, ?_⟩
    rw [hset, Set.ncard_coe_finset]
    exact hd

/-- Centers through a fixed pair lie on the two unit circles about its endpoints. -/
theorem pair_bound (C : Finset ℝ²) {p q : ℝ²} (hne : p ≠ q) :
    (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2 := by
  let D := C.filter (fun c => dist p c = 1 ∧ dist q c = 1)
  by_cases h : 1 < D.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    have hd : Module.finrank ℝ ℝ² = 2 := Fact.out
    let s : Sphere ℝ² := ⟨p, 1⟩
    let t : Sphere ℝ² := ⟨q, 1⟩
    have hst : s ≠ t := fun e => hne (congrArg Sphere.center e)
    have hm : ∀ c ∈ D, c ∈ s ∧ c ∈ t := by
      intro c hc
      simp only [mem_sphere']
      exact (Finset.mem_filter.mp hc).2
    apply le_trans _ (Finset.card_le_two (a := a) (b := b))
    apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hd hst hab
      (hm a ha).1 (hm b hb).1 (hm c hc).1 (hm a ha).2 (hm b hb).2 (hm c hc).2
  · exact le_trans (le_of_not_gt h) (by decide)

def through (c : ℝ²) (xy : ℝ² × ℝ²) : Prop :=
  dist xy.1 c = 1 ∧ dist xy.2 c = 1

/-- Count ordered pairs of distinct incident points in two ways. -/
theorem pair_budget (P C : Finset ℝ²) :
    (∑ c ∈ C, (incident P c).card * ((incident P c).card - 1)) ≤
      P.card * (P.card - 1) * 2 := by
  have ha (c : ℝ²) : P.offDiag.bipartiteAbove through c = (incident P c).offDiag := by
    ext xy
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, mem_incident, through]
    tauto
  have he (c : ℝ²) : (incident P c).card * ((incident P c).card - 1) =
      (P.offDiag.bipartiteAbove through c).card := by
    rw [ha, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  simp_rw [he]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  calc
    (∑ xy ∈ P.offDiag, (C.bipartiteBelow through xy).card) ≤ ∑ _xy ∈ P.offDiag, 2 := by
      apply Finset.sum_le_sum
      intro xy hxy
      apply le_trans _ (pair_bound C (Finset.mem_offDiag.mp hxy).2.2)
      apply Finset.card_le_card
      intro c hc
      simpa only [Finset.mem_filter, Finset.mem_bipartiteBelow, through] using hc
    _ = P.card * (P.card - 1) * 2 := by
      rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

/-- A finite selection of centers each meeting at least k points. -/
theorem counted_pairs_le (P C : Finset ℝ²) {k : ℕ}
    (hc : (C : Set ℝ²) ⊆ centersAtLeast P k) :
    C.card * (k * (k - 1)) ≤ P.card * (P.card - 1) * 2 := by
  calc
    _ = ∑ _c ∈ C, k * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ P.card * (P.card - 1) * 2 := by
      apply le_trans _ (pair_budget P C)
      apply Finset.sum_le_sum
      intro c h
      have hk : k ≤ (incident P c).card := hc h
      exact Nat.mul_le_mul hk (Nat.sub_le_sub_right hk 1)

/-- This rules out the infinite-set convention for Set.ncard. -/
theorem centersAtLeast_finite (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (centersAtLeast P k).Finite := by
  by_contra hi
  obtain ⟨C, hc, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (P.card * (P.card - 1) + 1)
  have h2 : (C : Set ℝ²) ⊆ centersAtLeast P 2 := fun _ h => hk.trans (hc h)
  have h := counted_pairs_le P C h2
  rw [hcard] at h
  omega

theorem centersAtLeast_bound (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (centersAtLeast P k).ncard * (k * (k - 1)) ≤ P.card * (P.card - 1) * 2 := by
  have hf := centersAtLeast_finite P hk
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact counted_pairs_le P hf.toFinset (by simp)

theorem unitCircleCount_le (P : Finset ℝ²) :
    unitCircleCount P ≤ P.card * (P.card - 1) / 3 := by
  rw [unitCircleCount_eq]
  have h := centersAtLeast_bound P (k := 3) (by decide)
  omega

theorem possible_bddAbove (n : ℕ) : BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n * (n - 1) / 3, ?_⟩
  rintro _ ⟨P, rfl, rfl⟩
  exact unitCircleCount_le P

theorem maxUnitCircleCount_le (n : ℕ) :
    maxUnitCircleCount n ≤ n * (n - 1) / 3 := by
  apply csSup_le'
  rintro _ ⟨P, rfl, rfl⟩
  exact unitCircleCount_le P

theorem maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n := by
  apply Nat.sSup_mem (s := possibleUnitCircleCounts n) _ (possible_bddAbove n)
  obtain ⟨P, _, hp⟩ := (Set.infinite_univ (α := ℝ²)).exists_subset_card_eq n
  exact ⟨_, P, hp, rfl⟩

#print axioms unitCircleCount_eq
#print axioms pair_bound
#print axioms pair_budget
#print axioms centersAtLeast_finite
#print axioms unitCircleCount_le
#print axioms maxUnitCircleCount_le
#print axioms maxUnitCircleCount_attained

end E104Counts

end
/- End of Counts104 -/

/- Start of CapVolume104 -/
section





/-!
# Loss of a cap in a real space of dimension at most four
-/

open MeasureTheory
open scoped Pointwise

namespace ThreeTerms104

theorem cap_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hDim : Module.finrank ℝ E ≤ 4)
    {K M : Set E} (hK : IsCompact K) (hM : IsCompact M)
    (hconv : Convex ℝ K) (hsub : M ⊆ K)
    (f : E →ₗ[ℝ] ℝ) {z : E} (hz : z ∈ K) (hpos : 0 < f z)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hlow : ∀ y ∈ K, -(f z) ≤ f y)
    (hhigh : ∀ y ∈ M, f y ≤ (1 - 3*b)*f z) :
    μ.real M ≤ (1 - b^4) * μ.real K := by
  let A := (1-b) • z
  let T := (fun x => A + x) '' (b • K)
  have hT : T ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hx
    exact hconv hz hy (sub_nonneg.mpr hb1) hb.le (by ring)
  have hdis : Disjoint M T := by
    rw [Set.disjoint_left]
    rintro _ hm ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hx
    have hh := hhigh _ hm
    dsimp [A] at hh
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left (hlow y hy) hb.le]
  have hfin : μ K ≠ ⊤ := hK.measure_ne_top
  have hun := measureReal_mono (Set.union_subset hsub hT) hfin
  rw [measureReal_union' hdis hM.measurableSet hM.measure_ne_top
      (ne_top_of_le_ne_top hfin (measure_mono hT))] at hun
  have ht : μ.real T = b^(Module.finrank ℝ E) * μ.real K := by
    unfold T Measure.real
    rw [Set.image_add_left, measure_preimage_add, μ.addHaar_smul_of_nonneg hb.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [ht] at hun
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb1 hDim)
    (show 0 ≤ μ.real K from ENNReal.toReal_nonneg)]

/-- N charges are possible only while keeping the floor ball inside. -/
theorem charges {v : ℕ → ℝ} {b L : ℝ} {N : ℕ}
    (hv : ∀ i ≤ N, 0 < v i)
    (hr : ∀ i < N, v (i+1) ≤ (1-b^4) * v i)
    (hf : Real.exp (-L) * v 0 ≤ v N) : N * b^4 ≤ L := by
  have bound (i : ℕ) (hi : i ≤ N) : Real.log (v i) ≤ Real.log (v 0) - i * b^4 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have vi := hv i (by omega)
      have vt := hv (i+1) hi
      have step := (div_le_iff₀ vi).mpr (hr i hi)
      have logStep := Real.log_le_sub_one_of_pos (div_pos vt vi)
      rw [Real.log_div vt.ne' vi.ne'] at logStep
      push_cast
      linarith [ih (by omega)]
  have v0 := hv 0 (by omega)
  have low := Real.log_le_log (mul_pos (Real.exp_pos _) v0) hf
  rw [Real.log_mul (Real.exp_pos _).ne' v0.ne',Real.log_exp] at low
  linarith [bound N le_rfl]

theorem charge_scale {w : ℝ} {N : ℕ} (hw : 0 < w)
    (h : N * (1 / (192*w))^4 ≤ 32 * w^2) :
    (N : ℝ) ≤ (32 * 192^4 : ℝ) * w^6 := by
  rw [div_pow,one_pow,← div_eq_mul_one_div] at h
  refine (le_trans ((div_le_iff₀ (by positivity)).mp h) ?_)
  exact le_of_eq (by ring)

lemma cost_one {w C a c t : ℝ} {K : ℕ} (hw : 0 < w)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hk : (K : ℝ) ≤ C*w^6) :
    K * (c / w^8 * a * t) ≤ C*c*a*t / w^2 := by
  calc
    _ ≤ C*w^6 * (c / w^8 * a * t) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by field_simp

lemma cost_geom (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((2:ℝ)^i)^2 ≤ 2 := by
  have h := geom_sum_mul ((1:ℝ)/4) N
  simp_rw [← pow_mul, mul_comm _ (2:ℕ), pow_mul, one_div, ← inv_pow]
  norm_num at h ⊢
  linarith [show 0 ≤ ((4:ℝ)⁻¹)^N by positivity]

/-- t v is reciprocal part size. Count deleted rows over all sites and scales. -/
theorem deletion_budget {V : Type*} (sites : Finset V) (N : ℕ)
    (t : V → ℝ) (K : V → ℕ → ℕ) {C c a c₀ : ℝ}
    (ht : ∀ v ∈ sites, 0 ≤ t v) (hs : ∑ v ∈ sites, t v = 3)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hp : 12 * C * c ≤ c₀)
    (hk : ∀ v ∈ sites, ∀ i < N, (K v i : ℝ) ≤ C*((2:ℝ)^i)^6) :
    (∑ v ∈ sites, ∑ i ∈ Finset.range N,
      (K v i : ℝ) * (c / ((2:ℝ)^i)^8 * a * t v)) ≤ c₀*a/2 := by
  calc
    _ ≤ ∑ v ∈ sites, (C*c*a*2) * t v := by
      refine Finset.sum_le_sum fun v hv => ?_
      calc
        _ ≤ ∑ i ∈ Finset.range N, C*c*a*t v / ((2:ℝ)^i)^2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact cost_one (by positivity) (ht v hv) ha hc (hk v hv i (Finset.mem_range.mp hi))
        _ = C*c*a*t v * ∑ i ∈ Finset.range N, 1 / ((2:ℝ)^i)^2 := by
          rw [Finset.mul_sum]
          simp_rw [← div_eq_mul_one_div]
        _ ≤ C*c*a*t v * 2 := by
          have := ht v hv
          exact mul_le_mul_of_nonneg_left (cost_geom _) (by positivity)
        _ = _ := by ring
    _ = C*c*a*2*3 := by rw [← Finset.mul_sum, hs]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hp ha]

end ThreeTerms104

#print axioms ThreeTerms104.deletion_budget

#print axioms ThreeTerms104.cap_volume
#print axioms ThreeTerms104.charges
#print axioms ThreeTerms104.charge_scale

end
/- End of CapVolume104 -/

/- Start of Disjoint5 -/
section

/-! Two elementary facts for finite sums of the original row law. -/
namespace Erdos104.Sampling.Law
open Finset
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] (μ : Law X)

theorem paid_once (s:Finset I) (f:I→X→Prop) (g:X→Prop)
    (le : ∀i∈s, ∀x, f i x → g x)
    (unique : ∀x, ∀i∈s, ∀j∈s, f i x → f j x → i=j) :
    (∑i∈s, μ.mass (f i)) ≤ μ.mass g := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃i∈s, f i x
  · obtain ⟨i,hi,t⟩ := h
    rw [sum_eq_single_of_mem i hi, if_pos t, if_pos (le _ hi x t)]
    intro j hj ne
    exact if_neg (fun q => ne (unique x j hj i hi q t))
  · have q : ∀i∈s, ¬f i x := fun i hi v => h ⟨i,hi,v⟩
    rw [sum_eq_zero (fun i hi=>if_neg (q i hi))]
    split
    · exact μ.nn _
    · exact le_rfl

theorem upper_cover (s:Finset I) (f:I→X→Prop) (g:X→Prop)
    (contains : ∀x, g x → ∃i∈s, f i x) :
    μ.mass g ≤ ∑i∈s, μ.mass (f i) := by
  unfold mass
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro x _
  have nn : ∀i∈s, 0 ≤ if f i x then μ.wt x else 0 := by
    intro i _
    split
    · exact μ.nn _
    · exact le_rfl
  split
  · next h =>
    obtain ⟨i,hi,t⟩ := contains x h
    exact (if_pos t).symm.le.trans (single_le_sum nn hi)
  · exact sum_nonneg nn

#print axioms paid_once
#print axioms upper_cover
end
end Erdos104.Sampling.Law

end
/- End of Disjoint5 -/

/- Start of Squaring5 -/
section

/-! Quantitative endgame after partial recovery. Four simultaneous
rounds square a sufficiently small normalized missed weight. -/
namespace Circle5

theorem arithmetic4 {a b c d e : ℝ}
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (h1 : b^4 ≤ a^5) (h2 : c^4 ≤ b^5) (h3 : d^4 ≤ c^5) (h4 : e^4 ≤ d^5) :
    e ≤ a^2 := by
  have bc : c^16 ≤ a^25 := by
    calc
      _ = (c^4)^4 := by ring
      _ ≤ (b^5)^4 := pow_le_pow_left₀ (by positivity) h2 _
      _ = (b^4)^5 := by ring
      _ ≤ (a^5)^5 := pow_le_pow_left₀ (by positivity) h1 _
      _ = _ := by ring
  have de : e^16 ≤ c^25 := by
    calc
      _ = (e^4)^4 := by ring
      _ ≤ (d^5)^4 := pow_le_pow_left₀ (by positivity) h4 _
      _ = (d^4)^5 := by ring
      _ ≤ (c^5)^5 := pow_le_pow_left₀ (by positivity) h3 _
      _ = _ := by ring
  have g : e^256 ≤ (a^2)^256 := by
    calc
      _ = (e^16)^16 := by rw [← pow_mul]
      _ ≤ (c^25)^16 := pow_le_pow_left₀ (by positivity) de _
      _ = (c^16)^25 := by rw [←pow_mul,←pow_mul]
      _ ≤ (a^25)^25 := pow_le_pow_left₀ (by positivity) bc _
      _ = a^625 := by rw [←pow_mul]
      _ ≤ a^512 := pow_le_pow_of_le_one a0 a1 (by decide)
      _ = _ := by rw [←pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide : (256:ℕ) ≠ 0) (by positivity) g

theorem squaring (s : ℕ → ℝ) (nn : ∀ i, 0 ≤ s i) (mono : Antitone s)
    (start : s 0 ≤ 1/2) (step : ∀ j, s (j+1)^4 ≤ s j^5) (b : ℕ) :
    s (4*b) ≤ (1/2:ℝ)^(2^b) := by
  induction b with
  | zero => simpa using start
  | succ b ih =>
    rw [Nat.mul_succ,pow_succ, pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (nn _) ih 2)
    exact arithmetic4 (nn _) ((mono (Nat.zero_le _)).trans (by linarith))
      (nn _) (nn _) (nn _) (step (4*b)) (step (4*b+1)) (step (4*b+2)) (step (4*b+3))

#print axioms squaring
end Circle5

end
/- End of Squaring5 -/

/- Start of Perp5 -/
section











/-! A two-dimensional obstruction to ten midpoints being equidistant. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
def dot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im
def square (x : ℂ) : ℝ := dot x x

lemma sqpos {z : ℂ} (h : z ≠ 0) : 0 < square z := by
  by_contra! hyp
  unfold square dot at hyp
  exact h (Complex.ext (by simp; nlinarith [sq_nonneg z.im]) (by simp; nlinarith [sq_nonneg z.re]))

lemma perp {x y z w : ℂ} (hy : y ≠ 0) (hz : z ≠ 0)
    (a : dot x y = 0) (b : dot z y = 0) (c : dot z w = 0) : dot x w = 0 := by
  let d := x.re*z.im-x.im*z.re
  have de : d = 0 := by
    apply (mul_eq_zero.mp (show square y*d=0 from ?_)).resolve_left (sqpos hy).ne'
    unfold square d
    unfold dot at *
    linear_combination (z.im*y.re-z.re*y.im)*a - (x.im*y.re-x.re*y.im)*b
  apply (mul_eq_zero.mp (show square z * dot x w = 0 from ?_)).resolve_left (sqpos hz).ne'
  unfold square
  unfold d at de
  unfold dot at *
  linear_combination (w.re*z.im-w.im*z.re)*de+(x.re*z.re+x.im*z.im)*c

theorem no_five (a b u v w : ℂ)
    (ab : a ≠ b) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (x : dot (u-v) (a-b) = 0) (y : dot (u-w) (a-b) = 0)
    (z : dot (v-w) (a-b) = 0) (p : dot (u-w) (a-v) = 0)
    (q : dot (v-w) (a-u) = 0) : False := by
  have s := perp (sub_ne_zero.mpr ab) (sub_ne_zero.mpr uw) x y p
  have t := perp (sub_ne_zero.mpr ab) (sub_ne_zero.mpr vw) x z q
  have m := sqpos (sub_ne_zero.mpr uv)
  have e : dot (u-v) (a-v) - dot (u-v) (a-u) = square (u-v) := by
    simp only [square,dot,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [s,t,e,m]
#print axioms no_five
end Trace5

end
end
/- End of Perp5 -/

/- Start of Coupling104 -/
section


/-!
# The binary product of independent weights

K v i j is the probability of choosing row (v,i,j) at v.
The sum over each of the three coordinates separately costs at most δ.
For the application δ = Δ/N. All sets are finite.
-/

namespace Query104
open Finset
variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

structure Transition (V I J : Type*) [Fintype V] [Fintype I] [Fintype J]
    (δ : ℝ) where
  K : V → I → J → ℝ
  pos : ∀ v i j, 0 ≤ K v i j
  mass : ∀ v, ∑ i, ∑ j, K v i j = 1
  left : ∀ v i, ∑ j, K v i j ≤ δ
  right : ∀ v j, ∑ i, K v i j ≤ δ
  pairs : ∀ i j, ∑ v, K v i j ≤ δ

variable {δ : ℝ} (T : Transition V I J δ)

noncomputable def mean (v : V) (f : I → J → ℝ) :=
  ∑ i, ∑ j, T.K v i j * f i j

lemma mono (v : V) {f g : I → J → ℝ} (fg : ∀ i j, f i j ≤ g i j) :
    mean T v f ≤ mean T v g := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (fg i j) (T.pos _ _ _)

lemma const (v : V) (b : ℝ) : mean T v (fun _ _ => b) = b := by
  unfold mean
  simp_rw [← sum_mul, T.mass, one_mul]

lemma add (v : V) (f g : I → J → ℝ) :
    mean T v (fun i j => f i j + g i j) = mean T v f + mean T v g := by
  unfold mean
  simp_rw [mul_add,sum_add_distrib]

lemma scale (v : V) (b : ℝ) (f : I → J → ℝ) :
    mean T v (fun i j => b * f i j) = b * mean T v f := by
  unfold mean
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mean_sum {W : Type*} [Fintype W] (v : V) (f : W → I → J → ℝ) :
    ∑ w, mean T v (f w) = mean T v (fun i j => ∑ w, f w i j) := by
  unfold mean
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [mul_sum]

lemma left_bound (v : V) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    mean T v (fun i _ => a i) ≤ δ * ∑ i, a i := by
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (T.left _ _) (ha i)

lemma right_bound (v : V) (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) :
    mean T v (fun _ j => b j) ≤ δ * ∑ j, b j := by
  unfold mean
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (T.right _ _) (hb j)

lemma pair_bound (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ∑ v, mean T v (fun i j => a i*b j) ≤ δ * ((∑ i, a i) * ∑ j, b j) := by
  unfold mean
  rw [sum_comm,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (T.pairs _ _) (mul_nonneg (ha _) (hb _))

noncomputable def combine (A : I → I → ℝ) (B : J → J → ℝ) (v w : V) :=
  mean T v fun i j => mean T w fun i' j' => A i i' * B j j'

structure Envelope {U : Type*} [Fintype U] (A : U → U → ℝ) (H R : ℝ) : Prop where
  pos : ∀ i j, 0 ≤ A i j
  entry : ∀ i j, A i j ≤ H
  row : ∀ i, ∑ j, A i j ≤ R

theorem propagate {A : I → I → ℝ} {B : J → J → ℝ} {H R : ℝ}
    (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hA : Envelope A H R) (hB : Envelope B H R) :
    Envelope (combine T A B) (δ*R*H) (δ*R*R) := by
  constructor
  · intro v w
    unfold combine mean
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg (T.pos _ _ _)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (T.pos _ _ _) (mul_nonneg (hA.pos _ _) (hB.pos _ _))
  · intro v w
    unfold combine
    refine (mono T v (g := fun _ _ => δ*R*H) ?_).trans_eq (const _ _ _)
    intro i j
    have x := (right_bound T w (B j) (hB.pos j)).trans
      (mul_le_mul_of_nonneg_left (hB.row j) hδ)
    refine (mono T w (g := fun _ k => H * B j k) ?_).trans ?_
    · exact fun k l => mul_le_mul_of_nonneg_right (hA.entry _ _) (hB.pos _ _)
    rw [scale, mul_comm (δ*R)]
    exact mul_le_mul_of_nonneg_left x hH
  · intro v
    unfold combine
    rw [mean_sum]
    refine (mono T v (g := fun _ _ => δ*R*R) ?_).trans_eq (const _ _ _)
    intro i j
    rw [mul_assoc]
    exact (pair_bound T (A i) (B j) (hA.pos i) (hB.pos j)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hA.row i) (hB.row j)
        (sum_nonneg fun _ _ => hB.pos _ _) hR) hδ)

/-- The product-moment upper bound uses independence across the two
branches only. No independence between sites of one branch is required. -/
theorem product_step {A P : I → I → ℝ} {B Q : J → J → ℝ}
    {H R c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hA : Envelope A H R) (hB : Envelope B H R)
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j)
    (hP : ∀ i j, P i j ≤ c + A i j)
    (hQ : ∀ i j, Q i j ≤ c + B i j) (v w : V) :
    combine T P Q v w ≤ c^2 + 2*c*δ*R + combine T A B v w := by
  unfold combine
  rw [← const T v (c^2 + 2*c*δ*R), ← add]
  refine mono T v ?_
  intro i j
  calc
    _ ≤ mean T w (fun k l => c^2 + c*A i k + c*B j l + A i k * B j l) := by
      refine mono T w fun k l => ?_
      have h := mul_le_mul (hP i k) (hQ j l) (hq j l) ((hp i k).trans (hP i k))
      linarith
    _ ≤ _ := by
      rw [add,add,add,const, scale,scale]
      have a := (left_bound T w (A i) (hA.pos i)).trans
        (mul_le_mul_of_nonneg_left (hA.row i) hδ)
      have b := (right_bound T w (B j) (hB.pos j)).trans
        (mul_le_mul_of_nonneg_left (hB.row j) hδ)
      linarith [mul_le_mul_of_nonneg_left a hc,mul_le_mul_of_nonneg_left b hc]

theorem clip_loss {z L : ℝ} (hl : 0 < L) :
    z - min z L ≤ z^2 / L := by
  rcases le_total z L with h|h
  · rw [min_eq_left h,sub_self]; positivity
  · rw [min_eq_right h,le_div_iff₀ hl]
    nlinarith [sq_nonneg (z-L)]

#print axioms product_step
#print axioms clip_loss
#print axioms propagate
end Query104

end
/- End of Coupling104 -/

/- Start of Slice104 -/
section

/-! Finite trace, without a Schedule or its nonlinear sharpness requirement.
Adapted from D2Trace104, K0TraceLaw104 and K0TraceTests104 (soyo174-aku). -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial
open Filter


open Erdos104.Sandwich
structure FiniteTrace (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) where
  α : Type
  E : Type
  X : Type
  Y : Type
  Z : Type
  [eq : DecidableEq α]
  [fx : Fintype X]
  [fy : Fintype Y]
  [fz : Fintype Z]
  V : Finset α
  A : Finset E
  s : E→Finset α
  H : X→Y→Z→Prop
  l : Seats V A s H
  U : α→ℂ × ℂ
  O : E→ℂ × ℂ
  M : Finset ℕ
  g : ℕ
  p : ℕ
  b : Panel sl U O l γ τ M g p
  r : Roster l
  D : A0.Design A s V γ
  full : Complete l
  x : Spot b.base.K
  h : ℝ
  pos : 0<h

attribute [instance] FiniteTrace.eq FiniteTrace.fx FiniteTrace.fy FiniteTrace.fz
namespace FiniteTrace
variable (m : FiniteTrace sl γ τ)
abbrev μ := flat m.A m.D.links
abbrev v := meters m.b.base.K m.x
abbrev offset : ℝ := m.b.base.m m.x
abbrev d := density m.b m.x m.h
abbrev e (t : ℝ) := shifted m.b t m.x m.h
abbrev P := m.b.base.p ∘ m.l.p
abbrev Q := m.b.base.p ∘ m.l.q
abbrev R := m.b.base.p ∘ m.l.r


variable (b : FiniteTrace sl γ τ)
abbrev pickP (e : ↥b.A) : ↥b.V := ⟨b.r.p e,(b.r.live e).1⟩
abbrev pickQ (e : ↥b.A) : ↥b.V := ⟨b.r.q e,(b.r.live e).2.1⟩
abbrev pickR (e : ↥b.A) : ↥b.V := ⟨b.r.u e,(b.r.live e).2.2⟩
abbrev coord (right : Bool) (x : ↥b.V) := point b.b right x.val

/-- Exact normalization. The numerator is reindexed by the same Roster
as the denominator, not by all ordered pairs of support vertices. -/
theorem rate_eq (f : b.b.base.K → b.b.base.K) (t : ℝ) :
    rate (actual b.H) (Link.meters b.b.base.K) (fun r => f (discAt b.b r)) t b.x b.h =
    b.μ.mass (fun e => b.v.inside (2*(t*b.h))
      (f (Triad.disc (b.b.base.p (b.r.q e)) (b.b.base.p (b.r.u e))))) := by
  let w : b.X → b.Y → b.Z → ℝ := fun _ y z =>
    if b.v.inside (2*(t*b.h)) (f (Triad.disc (b.Q y) (b.R z))) then 1 else 0
  change _ = (flat b.A b.D.links).mass _
  rw [← Law.avg_yes,flat_avg,rate,actual_size,count_eq b.r.sep b.full,actual,sum_sigma]
  exact congrArg (fun z : ℝ => z / (b.A.card:ℝ)) (b.r.total_eq w).symm


theorem d_eq : b.d = b.μ.mass (fun j => b.v.inside (2*b.h)
    (Triad.disc (b.b.base.p (b.r.q j)) (b.b.base.p (b.r.u j))-4)) := by
  unfold d
  rw [density_eq]
  have r := rate_eq b (fun u => u - 4) 1
  rw [one_mul] at r
  exact r

theorem e_eq (t : ℝ) : b.e t = b.μ.mass (fun j => b.v.inside (2*(t*b.h))
    (Triad.disc (b.b.base.p (b.r.q j)) (b.b.base.p (b.r.u j)))) :=
  rate_eq b id t

theorem allP : firstTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => True,fun _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩⟩
theorem allQ : secondTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => Iff.rfl⟩
theorem allR : thirdTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => Iff.rfl⟩


#print axioms rate_eq
#print axioms d_eq
#print axioms e_eq
end FiniteTrace
end Dial
end
end Erdos104C4.Bridge

end
/- End of Slice104 -/

/- Start of SumLoss5 -/
section






/-! Numerical accounting for all active pairs and charged cells. -/
namespace Trace5
noncomputable section
set_option maxHeartbeats 950000
variable {N C D E T V x y : ℝ}

theorem small_powers {K:ℝ} {n:ℕ} (big : 1000≤N) (k:K≤1000) (u:n+3≤4000) :
    K*N^n*(1/N^4000) ≤ 1/N^2 := by
  have p : 0<N := by linarith
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ N*N^n*N^2 := by gcongr; linarith
    _ = N^(n+3) := by rw [←pow_succ',←pow_add]
    _ ≤ N^4000 := pow_le_pow_right₀ (by linarith) u

theorem fees_total (big:1000≤N) (hc:1≤C)
    (px : x≤4*N^501) (py : y≤N^1001)
    (entry : D ≤ T + 11*C/N)
    (exit : V ≤ E)
    (budget : T ≤ 3/4*(V+x*(5*(1/N^4000)+8*N^250*(1/N^4000))) + y*(5*(2*(1/N^4000)))) :
    D - 3/4*E ≤ 20*C/N := by
  have p : 0<N := by linarith
  have u : 1 ≤ N^250 := one_le_pow₀ (by linarith)
  have b : x*(5*(1/N^4000)+8*N^250*(1/N^4000)) ≤ 1/N^2 := by
    calc
      _ ≤ 4*N^501*(5*(1/N^4000)+8*N^250*(1/N^4000)) :=
        mul_le_mul_of_nonneg_right px (by positivity)
      _ ≤ 4*N^501*(5*N^250*(1/N^4000)+8*N^250*(1/N^4000)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [u]) (by positivity)) le_rfl
      _ = 52*N^751*(1/N^4000) := by
        rw [show 751=501+250 by decide, pow_add]
        ring
      _ ≤ 1/N^2 := small_powers big (by norm_num) (by decide)
  have d : y*(5*(2*(1/N^4000))) ≤ 1/N^2 := by
    calc
      _ ≤ N^1001*(5*(2*(1/N^4000))) := mul_le_mul_of_nonneg_right py (by positivity)
      _ = 10*N^1001*(1/N^4000) := by ring
      _ ≤ 1/N^2 := small_powers big (by norm_num) (by decide)
  have cost : 1/N^2 ≤ C/N :=
    (one_div_le_one_div_of_le p (le_self_pow₀ (by linarith) (by decide))).trans
      (div_le_div_of_nonneg_right hc p.le)
  rw [mul_div_assoc 11] at entry
  rw [mul_div_assoc 20]
  linarith only [entry,exit,budget,b,d,cost,show 0 ≤ C/N by exact div_nonneg (by linarith) p.le]

#print axioms small_powers
#print axioms fees_total
end
end Trace5

end
/- End of SumLoss5 -/

/- Start of GivenFrame5 -/
section

/-! Adapted from soyo174-aku Panel104, retaining the supplied frame and every fee. -/
namespace Erdos104.Anchor
open A0 A2 Finset Erdos104C4.FourEdge
open Erdos104C4.Link (Seats Ground)
open Erdos104D1 (Clear)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open CapScaleVal101 Erdos104Valuation
open scoped Classical
noncomputable section

variable {X Y Z α E:Type} [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {S:RealSlice ℂ}
    {V:Finset α} {A:Finset E} {s:E→Finset α}
    {P:α→Pt ℂ} {C:E→Pt ℂ} {γ:ℝ} {l:Seats V A s H}

set_option maxHeartbeats 1500000
theorem with_fixed_frame [DecidableEq α] {fee:ℕ→ℕ} {M:Finset ℕ} {t m:ℕ} {ε:ℝ}
    (price:(m:ℝ)*ε ≤ 1) (D:Design A s V γ) (ph:A0.Physical A s V P C) (g:M1.Shape A s P)
    (sl:∀u,S.star u=Star.star u)
    (seats:Seats V A s H) (a:Separate seats) (cover:Complete seats)
    {Q R:α→Prop} (locQ:∀y,Q (seats.q y)) (locR:∀z,R (seats.r z))
    (rq:Scarce V P Q t ε) (rr:Scarce V P R t ε)
    (d:Frame V A s P C 2 (fee 2) γ)
    (extras:∀ i∈M, Extra d i (fee i)) :
    ∃ b:Panel S P C seats γ fee M t m, b.base=d ∧ HEq b.lane extras := by
  have sh:=g.sharp ph D.three
  obtain ⟨J,T,o,G⟩:=staged D sh sl d seats a
  refine ⟨⟨d,extras,J,T,o,G,
    Ground.clearQ d G a rq locQ price,Ground.clearR d G a rr locR price,
    a.minimum_all cover D, design_mass D,?_⟩,rfl,HEq.rfl⟩
  obtain ⟨e,he⟩:=D.links
  obtain ⟨x,_,_,_,_⟩:=cover e he
  have s₀:=capEdges T x univ univ
  have t₀:γ*(V.card:ℝ)≤(V.card:ℝ):=
    (a.minimum_all cover D x).trans (Nat.cast_le.mpr s₀)
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact t₀) D.size

#print axioms with_fixed_frame
end
end Erdos104.Anchor

end
/- End of GivenFrame5 -/

/- Start of Panel5 -/
section



/-! Specialization to the single expanding panel, adapted from D2Test104 and
SignedTariff104 (soyo174-aku). The payment estimates are inputs. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster





open Erdos104.Anchor.G1
variable [DecidableEq α] (b:Panel sl U O l γ τ M g p) (r:Roster l) (D:A0.Design A s V γ)
    {η width δ ε : ℝ}
def LocalRead (η width : ℝ) : Prop :=
  ∀ {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}, Frame.Window b.base T lo hi →
    ∃ (cut:b.base.Site→Bool) (key:b.base.Site→Frame.Name V),
      (∑ t∈cells T lo hi,keep cut t) ≤ width*b.base.S ∧
      debt b.base (cells T lo hi) cut key ≤ η*(V.card:ℝ)^2*b.base.S

namespace Strip
theorem local_both (hd : 0 < δ) (f : Limits γ δ ε η width)
    (ok : Fits f g p V.card) (use : LocalRead b η width)
    {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}
    (w : Frame.Window b.base T lo hi) :
    Both b r T (flat A D.links) δ ε := by
  have paid : Paid b w η width := by
    obtain ⟨cut,key,W,J⟩ := use w
    refine ⟨cut,key,W,?_⟩
    have eq : Frame.pairSet V = (V ×ˢ V).filter (fun x => x.1 ≠ x.2) := by
      ext a
      simp [Frame.pairSet]
    unfold G1.debt at J
    rw [eq] at J
    exact J
  obtain ⟨cut,key,W,J⟩ := paid
  exact twoRoles b r D hd f ok w W J

#print axioms local_both
end Strip
end
end Erdos104C4.Bridge

end
/- End of Panel5 -/

/- Start of Loss5 -/
section


namespace Circle5

theorem cube_price {N a v K c u : ℝ} {R : ℕ} (n : 0 < N) (p : 0 < a)
    (k : 0 < K) (q : 0 < c) (g : 0 ≤ u) (parent : v^2/a^3 ≤ 2^R)
    (hit : K^2*a ≤ 2^50*N^2*c) (box : N^3*u ≤ (2*K)^3*v) :
    u^2/c^3 ≤ 2^(R+160) := by
  have parent' := (div_le_iff₀ (pow_pos p 3)).mp parent
  have squared := pow_le_pow_left₀ (mul_nonneg (pow_nonneg n.le 3) g) box 2
  have cubed := pow_le_pow_left₀ (mul_nonneg (pow_nonneg k.le 2) p.le) hit 3
  have price : (2:ℝ)^R * 2^156 ≤ 2^(R+160) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply (div_le_iff₀ (pow_pos q 3)).mpr
  apply (mul_le_mul_iff_of_pos_left (pow_pos n 6)).mp
  calc
    N^6 * u^2 = (N^3*u)^2 := by ring
    _ ≤ ((2*K)^3*v)^2 := squared
    _ = (2*K)^6 * v^2 := by ring
    _ ≤ (2*K)^6 * (2^R*a^3) := mul_le_mul_of_nonneg_left parent' (by positivity)
    _ = ((2:ℝ)^R * 2^6) * (K^2*a)^3 := by ring
    _ ≤ ((2:ℝ)^R * 2^6) * (2^50*N^2*c)^3 :=
      mul_le_mul_of_nonneg_left cubed (by positivity)
    _ = ((2:ℝ)^R * 2^156) * (N^6*c^3) := by ring
    _ ≤ (2:ℝ)^(R+160) * (N^6*c^3) :=
      mul_le_mul_of_nonneg_right price (by positivity)
    _ = N^6 * (2^(R+160)*c^3) := by ring

theorem seed_floor {z N a K c d x : ℝ} {R : ℕ} (root : z^12 = N)
    (big : (2:ℝ)^(6*R+1000) ≤ z) (k : 0 < K) (half : z^10 ≤ 2*K)
    (full : N^2 ≤ 9*2^R*a) (hit : K^2*a ≤ 2^50*N^2*c)
    (loss : c ≤ d*(2^(R+160))^5) (marked : d ≤ x*(2*K)) : z^9 ≤ x := by
  have z_pos : 0 < z := lt_of_lt_of_le (by positivity) big
  have n : 0 < N := root ▸ pow_pos z_pos 12
  let A : ℝ := 9 * 2^R
  let B : ℝ := 2^50
  let L : ℝ := (2^(R+160))^5
  have a_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have b_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have l_nonneg : 0 ≤ L := by dsimp [L]; positivity
  have hit' : K^2 ≤ A*B*c := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos n 2)).mp
    calc
      N^2*K^2 ≤ (A*a)*K^2 := mul_le_mul_of_nonneg_right full (by positivity)
      _ = A*(K^2*a) := by ring
      _ ≤ A*(B*N^2*c) := mul_le_mul_of_nonneg_left hit a_nonneg
      _ = N^2*(A*B*c) := by ring
  have child : c ≤ x*(2*K)*L :=
    loss.trans (mul_le_mul_of_nonneg_right marked l_nonneg)
  have bound_k : K ≤ (2*A*B*L)*x := by
    apply (mul_le_mul_iff_of_pos_left k).mp
    calc
      K*K = K^2 := by ring
      _ ≤ A*B*c := hit'
      _ ≤ A*B*(x*(2*K)*L) := mul_le_mul_of_nonneg_left child (mul_nonneg a_nonneg b_nonneg)
      _ = K*((2*A*B*L)*x) := by ring
  have bound_z : z^10 ≤ (4*A*B*L)*x :=
    half.trans (calc
      2*K ≤ 2*((2*A*B*L)*x) := mul_le_mul_of_nonneg_left bound_k (by norm_num)
      _ = (4*A*B*L)*x := by ring)
  have cost : 4*A*B*L ≤ z := by
    apply le_trans _ big
    dsimp [A, B, L]
    rw [← pow_mul]
    have exponent : R + 50 + (R+160)*5 = 6*R+850 := by omega
    have margin : 6*R+1000 = (6*R+850)+150 := by omega
    calc
      4*(9*2^R)*2^50*2^((R+160)*5) = 36*((2:ℝ)^R*2^50*2^((R+160)*5)) := by
        have scale : (4:ℝ)*9 = 36 := by norm_num
        rw [← scale]
        ac_rfl
      _ = 36*(2:ℝ)^(6*R+850) := by rw [← pow_add, ← pow_add, exponent]
      _ ≤ (2:ℝ)^(6*R+1000) := by
        rw [margin, pow_add (2:ℝ) (6*R+850) 150, mul_comm (36:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have cost_pos : 0 < 4*A*B*L := by dsimp [A, B, L]; positivity
  apply (mul_le_mul_iff_of_pos_left cost_pos).mp
  calc
    (4*A*B*L)*z^9 ≤ z*z^9 := mul_le_mul_of_nonneg_right cost (pow_nonneg z_pos.le 9)
    _ = z^10 := by ring
    _ ≤ (4*A*B*L)*x := bound_z

#print axioms cube_price
#print axioms seed_floor

end Circle5

end
/- End of Loss5 -/

/- Start of MeshInteger5 -/
section


namespace MeshInteger5

def denominator (N : ℕ) : ℕ := 3 * (N + 1) * N ^ 800

def radius (N : ℕ) : ℕ := (N ^ 3 + 3) * denominator N

/-- Integer numerators of the nonzero mesh slopes. -/
noncomputable def integers (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(radius N : ℤ)) (radius N : ℤ)).erase 0

noncomputable def pairs (N : ℕ) : Finset (ℤ × ℤ) := integers N ×ˢ integers N

noncomputable def slope (N : ℕ) (i : ℤ) : ℝ := (i : ℝ) / (denominator N : ℝ)

theorem mem_integers {N : ℕ} {i : ℤ} :
    i ∈ integers N ↔ i ≠ 0 ∧ |i| ≤ (radius N : ℤ) := by
  rw [integers, Finset.mem_erase, Finset.mem_Icc, abs_le]

theorem integers_card (N : ℕ) : (integers N).card = 2 * radius N := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(radius N : ℤ)) (radius N : ℤ) := by
    apply Finset.mem_Icc.mpr
    omega
  rw [integers, Finset.card_erase_of_mem hzero, Int.card_Icc]
  omega

private theorem denominator_pos {N : ℕ} (hN : 0 < N) : 0 < denominator N := by
  unfold denominator
  positivity

private theorem denominator_le {N : ℕ} (hN : 1000 ≤ N) : denominator N ≤ N ^ 802 := by
  have hcoeff : 3 * (N + 1) ≤ N ^ 2 := by
    calc
      3 * (N + 1) ≤ N * 6 := by omega
      _ ≤ N * N := Nat.mul_le_mul_left _ (by omega)
      _ = N ^ 2 := (pow_two N).symm
  calc
    denominator N ≤ N ^ 2 * N ^ 800 := Nat.mul_le_mul_right _ hcoeff
    _ = N ^ 802 := by rw [← pow_add]

private theorem le_cube {N : ℕ} (hN : 0 < N) : N ≤ N ^ 3 := by
  calc
    N = N * 1 := (mul_one N).symm
    _ ≤ N * N ^ 2 := Nat.mul_le_mul_left _ (pow_pos hN 2)
    _ = N ^ 3 := by rw [← pow_succ']

private theorem integers_card_le {N : ℕ} (hN : 1000 ≤ N) :
    (integers N).card ≤ N ^ 806 := by
  have hc := le_cube (show 0 < N by omega)
  have hr : radius N ≤ (2 * N ^ 3) * N ^ 802 :=
    Nat.mul_le_mul (by omega) (denominator_le hN)
  rw [integers_card]
  calc
    2 * radius N ≤ 2 * ((2 * N ^ 3) * N ^ 802) := Nat.mul_le_mul_left _ hr
    _ = (2 * 2) * (N ^ 3 * N ^ 802) := by ac_rfl
    _ = 4 * N ^ 805 := by rw [← pow_add]
    _ ≤ N * N ^ 805 := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ 806 := by rw [← pow_succ']

theorem abs_slope {N : ℕ} (hN : 1000 ≤ N) {i : ℤ} (hi : i ∈ integers N) :
    1 / (N : ℝ) ^ 802 ≤ |slope N i| ∧ |slope N i| ≤ (N : ℝ) ^ 3 + 3 := by
  obtain ⟨hne, habs⟩ := mem_integers.mp hi
  have hp : 0 < N := by omega
  have hB : (0 : ℝ) < (denominator N : ℝ) := by exact_mod_cast denominator_pos hp
  have hBle : (denominator N : ℝ) ≤ (N : ℝ) ^ 802 := by exact_mod_cast denominator_le hN
  have hone : (1 : ℤ) ≤ |i| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg hneg]
      omega
    · rw [abs_of_pos hpos]
      omega
  have hl : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast hone
  have hu : |(i : ℝ)| ≤ ((N : ℝ) ^ 3 + 3) * (denominator N : ℝ) := by
    calc
      |(i : ℝ)| ≤ (radius N : ℝ) := by exact_mod_cast habs
      _ = ((N : ℝ) ^ 3 + 3) * (denominator N : ℝ) := by simp [radius]
  rw [slope, abs_div, abs_of_pos hB]
  exact ⟨(one_div_le_one_div_of_le hB hBle).trans (div_le_div_of_nonneg_right hl hB.le),
    (div_le_iff₀ hB).2 hu⟩

/-- Bounds and a complete enumeration of the ordered slope-pair numerators. -/
theorem mesh {N : ℕ} (hN : 1000 ≤ N) :
    (integers N).card ≤ N ^ 806 ∧
    N ≤ (pairs N).card ∧ (pairs N).card ≤ N ^ 1612 ∧ (pairs N).Nonempty ∧
    (∀ i ∈ integers N, 1 / (N : ℝ) ^ 802 ≤ |slope N i| ∧
      |slope N i| ≤ (N : ℝ) ^ 3 + 3) ∧
    ∃ f : ℕ → ℤ × ℤ,
      (∀ j < (pairs N).card, f j ∈ pairs N) ∧
      (∀ p ∈ pairs N, ∃ j < (pairs N).card, f j = p) := by
  have hp : 0 < N := by omega
  have hr : N ≤ radius N := by
    calc
      N ≤ N ^ 3 := le_cube hp
      _ ≤ N ^ 3 + 3 := by omega
      _ = (N ^ 3 + 3) * 1 := (mul_one _).symm
      _ ≤ radius N := Nat.mul_le_mul_left _ (denominator_pos hp)
  have hsmall : N ≤ (integers N).card := by
    rw [integers_card]
    omega
  have hcard := integers_card_le hN
  have hlo : N ≤ (pairs N).card := by
    rw [pairs, Finset.card_product]
    calc
      N ≤ (integers N).card := hsmall
      _ = (integers N).card * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hhi : (pairs N).card ≤ N ^ 1612 := by
    rw [pairs, Finset.card_product]
    calc
      _ ≤ N ^ 806 * N ^ 806 := Nat.mul_le_mul hcard hcard
      _ = N ^ 1612 := by rw [← pow_add]
  refine ⟨hcard, hlo, hhi, Finset.card_pos.mp (hp.trans_le hlo), ?_, ?_⟩
  · exact fun _ hi => abs_slope hN hi
  · classical
    let e := (pairs N).equivFin
    let f (j : ℕ) : ℤ × ℤ :=
      if hj : j < (pairs N).card then (e.symm ⟨j, hj⟩).val else (0, 0)
    refine ⟨f, ?_, ?_⟩
    · intro j hj
      simpa only [f, dif_pos hj] using (e.symm ⟨j, hj⟩).property
    · intro p hm
      let j := e ⟨p, hm⟩
      refine ⟨j.val, j.isLt, ?_⟩
      simp [f, j, dif_pos j.isLt]

#print axioms mem_integers
#print axioms integers_card
#print axioms abs_slope
#print axioms mesh

end MeshInteger5

end
/- End of MeshInteger5 -/

/- Start of OneTail5 -/
section

/-! A single small-density budget, with a linear gap and no second tail.
We reuse the D6Window104 layers of soyo174-aku with a changed observable. -/
namespace Erdos104.D6
open Finset Erdos104.Sampling.Sweep
open scoped Classical
noncomputable section
namespace Single
set_option maxHeartbeats 800000
def adj (x y : ℝ) := 3/4*y+x^2

theorem win (a x y : ℝ) :
    window a (1/32) x (adj x y) ↔ a ≤ x ∧ a/32 < x-3/4*y := by
  unfold window adj
  constructor
  · rintro ⟨u,v⟩
    exact ⟨u,by linarith⟩
  · rintro ⟨u,v⟩
    exact ⟨u,by linarith⟩

theorem charge (a x y w : ℝ) (nw : 0 ≤ w) (xx : 0 ≤ x) (high : x ≤ 1) (ny : 0 ≤ y) :
    w*x-3/4*(w*y) ≤ w*low a x + w*x/32 +
        (if window a (1/32) x (adj x y) then w else 0) := by
  have p := mul_nonneg nw ny
  by_cases b : x < a
  · have off : ¬ window a (1/32) x (adj x y) := fun h => not_le.mpr b h.1
    simp only [low,if_pos b,if_neg off,add_zero]
    linarith [mul_nonneg nw xx]
  · have g := le_of_not_gt b
    simp only [low,if_neg b,mul_zero,zero_add]
    by_cases z : window a (1/32) x (adj x y)
    · rw [if_pos z]
      linarith [mul_le_mul_of_nonneg_left high nw]
    · rw [if_neg z]
      have k : x-3/4*y ≤ x/32 := by
        have atmost : x-3/4*y ≤ a/32 := le_of_not_gt fun o => z ((win _ _ _).mpr ⟨g,o⟩)
        linarith
      linarith [mul_le_mul_of_nonneg_left k nw]

theorem width {T : Type} {L : Finset T} {w d e : T → ℝ} {a B : ℝ}
    (nw : ∀ i ∈ L, 0 ≤ w i) (nd : ∀ i ∈ L, 0 ≤ d i)
    (hi : ∀ i ∈ L, d i ≤ 1) (ne : ∀ i ∈ L, 0 ≤ e i)
    (fat : B ≤ total L w d) (id : total L w e * (7/8) = total L w d)
    (lowD : small L w d a ≤ B/32) :
    4*(B/64) ≤ length L w d (fun i => adj (d i) (e i)) a (1/32) := by
  have h := sum_le_sum (s:=L) fun i h =>
    charge a (d i) (e i) (w i) (nw i h) (nd i h) (hi i h) (ne i h)
  simp only [sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum] at h
  have b : 0 ≤ total L w d := sum_nonneg fun i h => mul_nonneg (nw i h) (nd i h)
  unfold small total at lowD
  unfold total at b fat id
  unfold length
  simp only [div_eq_mul_inv] at *
  linarith only [h,b,fat,id,lowD]
#print axioms width
end Single
end
end Erdos104.D6

end
/- End of OneTail5 -/

/- Start of Orbit104 -/
section


/-! Five affine pair sums in one finite matrix orbit would make directions
of disjoint chords alternate around an odd cycle. -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace Pitch104

def angle (a b : ℂ) := conj (a-b) / (a-b)

theorem opposite_angle {a b c d : ℂ} (ab : a ≠ b) (cd : c ≠ d)
    (h : (a-b)*conj (c-d) + (c-d)*conj (a-b) = 0) :
    angle a b = -angle c d := by
  unfold angle
  rw [← neg_div,div_eq_div_iff (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd)]
  linear_combination h

theorem odd_directions {a b c d e : ℂ}
    (ab : a ≠ b)
    (f : angle a b = -angle c d) (g : angle c d = -angle a e)
    (h : angle a e = -angle b c) (i : angle b c = -angle d e)
    (j : angle d e = -angle a b) : False := by
  have z : angle a b = 0 := by linear_combination (f - g + h - i + j) / 2
  have nz := sub_ne_zero.mpr ab
  exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr nz) nz z

theorem no_five (z : Fin 5 → ℂ) (inj : Function.Injective z)
    (hp : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        (z i-z j)*conj (z k-z l)+(z k-z l)*conj (z i-z j)=0) : False := by
  have h (i j k l : Fin 5) (h₁ : i ≠ j) (h₂ : k ≠ l)
      (h₃ : i ≠ k) (h₄ : i ≠ l) (h₅ : j ≠ k) (h₆ : j ≠ l) :
      angle (z i) (z j) = -angle (z k) (z l) :=
    opposite_angle (inj.ne h₁) (inj.ne h₂) (hp i j k l h₃ h₄ h₅ h₆)
  apply odd_directions (a:=z 0) (b:=z 1) (c:=z 2) (d:=z 3) (e:=z 4) (inj.ne (by decide))
  all_goals apply h <;> decide

#print axioms no_five

def energy {G : Type*} [Fintype G] (A B : G → ℂ) (x : ℂ) :=
  ∑ i : G, (A i*x+B i) * conj (A i*x+B i)

lemma energy_cross {G : Type*} [Fintype G] (A B : G → ℂ) (a b c d : ℂ) :
    energy A B (a+c) - energy A B (a+d) - energy A B (b+c) + energy A B (b+d) =
      (∑ i : G, A i * conj (A i)) * ((a-b)*conj (c-d) + (c-d)*conj (a-b)) := by
  unfold energy
  rw [← sum_sub_distrib,← sum_sub_distrib, ← sum_add_distrib, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_add,map_mul,map_sub]
  ring

theorem no_constant_energy {G : Type*} [Fintype G] (A B : G → ℂ)
    (p : ∑ i : G, A i * conj (A i) ≠ 0) (z : Fin 5 → ℂ) (inj : Function.Injective z)
    (y : ℂ) (h : ∀ i j, i ≠ j → energy A B (z i+z j) = y) : False := by
  refine no_five z inj fun i j k l ik il jk jl => ?_
  have eq := energy_cross A B (z i) (z j) (z k) (z l)
  rw [h i k ik,h i l il,h j k jk,h j l jl] at eq
  exact (mul_eq_zero.mp (eq.symm.trans (show y-y-y+y=0 by ring))).resolve_left p

variable {G : Type*} [Group G] [Fintype G]
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "V" => Fin 2 → ℂ
open scoped Matrix

def height (ρ : G →* M) (v : V) :=
  ∑ g : G, ((ρ g *ᵥ v) 0)*conj ((ρ g *ᵥ v) 0)

lemma height_orbit (ρ : G →* M) (v : V) (h : G) :
    height ρ (ρ h *ᵥ v) = height ρ v := by
  unfold height
  simp only [Matrix.mulVec_mulVec, ← map_mul]
  exact (Equiv.sum_comp (Equiv.mulRight h) (fun g => ((ρ g *ᵥ v) 0)*conj ((ρ g *ᵥ v) 0)))

lemma chart (ρ : G →* M) (x : ℂ) : height ρ ![x,1] =
    energy (fun g => ρ g 0 0) (fun g => ρ g 0 1) x := by
  unfold height energy
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem no_orbit (ρ : G →* M) (v : V) (z : Fin 5 → ℂ) (inj : Function.Injective z)
    (h : ∀ i j, i ≠ j → ∃ g, ρ g *ᵥ ![z i+z j,1] = v) : False := by
  refine no_constant_energy (fun g => ρ g 0 0) (fun g => ρ g 0 1) ?pos z inj (height ρ v) ?eq
  case eq =>
    intro i j neq
    obtain ⟨g,he⟩ := h i j neq
    rw [← chart,← he,height_orbit]
  case pos =>
    have pos : 0 < ∑ g : G, Complex.normSq (ρ g 0 0) :=
      sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨1,mem_univ _,by simp⟩
    simp only [Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
    exact pos.ne'

#print axioms no_orbit
end Pitch104

end
end
/- End of Orbit104 -/

/- Start of RoomRows5 -/
section

/-! Single-pair room identity at the public places, on the exact record law.
Uses the divisor definitions of soyo174-aku D2Divisor104 and A0Normalize104. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


open CapVal101
theorem full_height {K:Type} [Field K] [_root_.Algebra RF K] [FiniteDimensional RF K]
    {B:Finset (Spot K)} {v:K} (nv:v ≠ 0) (away:outside B (meters K) v) :
    positive B (meters K) v = A0.hh (functionPrincipal K) v := by
  have off : outside B (meters K) v⁻¹ := by
    intro p hp
    rw [invOrd _ nv,away _ hp,neg_zero]
  rw [← A0.hh_inv, A0.hh_support (Z:=B) _ _ off]
  apply sum_congr rfl
  intro p _
  rw [A0.localPole,A0.ν_inv,neg_neg]
  rfl

def rowHeight (i:↥A) : ℝ :=
  A0.hh (functionPrincipal b.base.K)
    (Triad.disc (b.base.p (r.q i)) (b.base.p (r.u i)))

theorem room_from_rows (full:Complete l) (cover:book b ⊆ S) :
    2 * room b S = (flat A D.links).avg (rowHeight b r) := by
  have sumheights :
      (∑ i∈actual H,positive S (meters b.base.K) (discAt b i)) =
      ∑ i∈actual H,A0.hh (functionPrincipal b.base.K) (discAt b i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨nz,_,a,_⟩ := book_values (b:=b) r.sep cover i hi
    exact full_height nz a
  rw [room_eq b r.sep full,principalMass,volumes,sumheights,
      actual_size,count_eq r.sep full,flat_avg]
  let f := fun (_:X) (y:Y) (z:Z) => A0.hh (functionPrincipal b.base.K)
    (Triad.disc (b.base.p (l.q y)) (b.base.p (l.r z)))
  have eq : (∑ i∈actual H,A0.hh (functionPrincipal b.base.K) (discAt b i)) =
      ∑ i:A, rowHeight b r i := by
    rw [actual,sum_sigma]
    exact (r.total_eq f).symm
  rw [eq]
  ring

#print axioms full_height
#print axioms room_from_rows
end Dial
end
end Erdos104C4.Bridge

end
/- End of RoomRows5 -/

/- Start of Potential5 -/
section

/-! At p=8/5, score squared times the fifth power of the cubed
density parameter equals the number of rows. -/
namespace Circle5
theorem paid (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a^8/b^5)^2 * (b^2/a^3)^5 = a := by
  field_simp

theorem extremal_cost (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (le : c ≤ a)
    (best : a^8/b^5 ≤ c^8/d^5) (latin : 1 ≤ d^2/c^3) :
    d^2/c^3 ≤ b^2/a^3 ∧ a ≤ c*(b^2/a^3)^5 := by
  have comp := pow_le_pow_left₀ (by positivity) best 2
  have p := paid a b ha hb
  have q := paid c d hc hd
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (a^8/b^5)^2 by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right comp (by positivity))
    rwa [p,q]
  · have g : 1 ≤ (d^2/c^3)^5 := one_le_pow₀ latin
    have h : (c^8/d^5)^2 ≤ c := (le_mul_of_one_le_right (by positivity) g).trans_eq q
    exact p.symm.le.trans (mul_le_mul_of_nonneg_right (comp.trans h) (by positivity))
#print axioms extremal_cost
end Circle5

end
/- End of Potential5 -/

/- Start of ProjectionTail104 -/
section



/-!
# Logarithmic rank estimate, scalar part

Here z is the rescaled projection threshold, q = p - 1, δ the loss in the
sum of the two fractions after rounding, and L the negative log tail.
The geometric derivation of the recurrence is an explicit hypothesis.
-/

namespace ThreeTerms104

noncomputable def barrier (r z : ℝ) : ℝ := z ^ r + z - 2

lemma midpoint_bound {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ)^(1-r) * (a+b)^r ≤ a^r + b^r := by
  have j := (convexOn_rpow hr).2
    (show a ∈ Set.Ici 0 from ha) (show b ∈ Set.Ici 0 from hb)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at j
  have h : ((a+b)/2)^r ≤ 1/2*a^r + 1/2*b^r := by
    rw [show (a+b)/2 = 1/2*a+1/2*b by ring]
    exact j
  rw [Real.div_rpow (by positivity : 0 ≤ a+b) (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  rw [show (2:ℝ) / 2^r * (a+b)^r = 2*((a+b)^r/2^r) by ring]
  linarith

lemma barrier_merge {q r a b z δ : ℝ} (hq : 0 < q) (hqu : q ≤ 3/5)
    (hqr : q ≤ (2:ℝ)^(1-r)) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1 - δ)
    (hz : 1 ≤ z) (hd : 0 ≤ δ) (hzδ : δ*z ≤ 1/16) :
    q * barrier r z + z/5 - 4 ≤ barrier r (a*z) + barrier r (b*z) := by
  have hd' : δ ≤ 1/16 := by nlinarith
  have hz0 : 0 ≤ z := by linarith
  have hc : q - 2*δ ≤ a^r + b^r := by
    have h0 : 0 < a+b := by linarith
    have ht : (a+b)^2 ≤ (a+b)^r := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) hr'
    calc
      q - 2*δ ≤ q * (a+b)^2 := by
        rw [hs]
        nlinarith [mul_nonneg hq.le (sq_nonneg δ),mul_le_mul_of_nonneg_right hqu hd]
      _ ≤ (2:ℝ)^(1-r) * (a+b)^r := mul_le_mul hqr ht (sq_nonneg _) (by positivity)
      _ ≤ _ := midpoint_bound hr ha hb
  have hu : z^r ≤ z^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hz hr'
  have hδ : δ*z^r ≤ z/16 := by
    have u := mul_le_mul_of_nonneg_left hu hd
    nlinarith [mul_le_mul_of_nonneg_right hzδ hz0]
  have eq : a*z+b*z = z-δ*z := by rw [← add_mul,hs]; ring
  unfold barrier
  rw [Real.mul_rpow ha hz0,Real.mul_rpow hb hz0]
  linarith only [eq,hδ,mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hz0 r),
    mul_le_mul_of_nonneg_right hqu hz0, hzδ,hz,hq]

/-- The recurrence is needed only where the tested barrier fails. -/
theorem projected_tail {q r Z : ℝ} {L : ℝ → ℝ} {live : ℝ → Prop}
    (hq : 0 < q) (hqu : q ≤ 3/5) (hqr : q ≤ (2:ℝ)^(1-r))
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hZ : 1 ≤ Z)
    (base : ∀ z : ℝ, 0 ≤ z → z ≤ Z → live z → barrier r z ≤ L z)
    (recurrence : ∀ z : ℝ, Z < z → live z → L z < barrier r z →
      ∃ a b δ E : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1-δ ∧
        1/64 ≤ δ*z ∧ δ*z ≤ 1/16 ∧ E + 4 ≤ z/5 ∧ live (a*z) ∧ live (b*z) ∧
        L (a*z) + L (b*z) - E ≤ q * L z) :
    ∀ z : ℝ, 0 ≤ z → live z → barrier r z ≤ L z := by
  have result : ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → 64*z ≤ k → live z → barrier r z ≤ L z := by
    intro k
    induction k with
    | zero =>
      intro z hz h hl
      exact base z hz (by norm_num at h; linarith) hl
    | succ k ih =>
      intro z hz h hl
      by_cases hsmall : z ≤ Z
      · exact base z hz hsmall hl
      replace hsmall := lt_of_not_ge hsmall
      by_contra! fail
      obtain ⟨a,b,δ,E,ha,hb,hs,hd,hd',hE,hla,hlb,step⟩ := recurrence z hsmall hl fail
      have hδ : 0 ≤ δ := by
        by_contra! neg
        linarith [mul_nonpos_of_nonpos_of_nonneg neg.le hz]
      have hu := barrier_merge hq hqu hqr hr hr' ha hb hs (by linarith) hδ hd'
      have he : a*z+b*z = z-δ*z := by rw [← add_mul,hs]; ring
      push_cast at h
      have au := ih (a*z) (mul_nonneg ha hz) (by linarith [mul_nonneg hb hz]) hla
      have bu := ih (b*z) (mul_nonneg hb hz) (by linarith [mul_nonneg ha hz]) hlb
      linarith only [hu,au,bu,hE,step,mul_lt_mul_of_pos_left fail hq]
  intro z hz hl
  obtain ⟨k,hk⟩ := exists_nat_gt (64*z)
  exact result k z hz hk.le hl

#print axioms midpoint_bound
#print axioms barrier_merge
#print axioms projected_tail
end ThreeTerms104

end
/- End of ProjectionTail104 -/

/- Start of Round104 -/
section


/-!
# Passing from many large projections to two smaller projections

Scale the threshold t to 1. On each witness row the rescaled magnitudes
u and v satisfy h*u+h*v ≥ h-1. Discard up to two more units by rounding.
-/
namespace ThreeTerms104
open Finset

theorem round_pair {h : ℕ} (hh : 3 ≤ h) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : (h:ℝ)-1 ≤ h*u + h*v) :
    ∃ i ∈ range h, i ≤ h-3 ∧ (i:ℝ) ≤ h*u ∧ ((h-3-i:ℕ):ℝ) ≤ h*v := by
  have h3 : ((h-3:ℕ):ℝ) = (h:ℝ)-3 := Nat.cast_sub hh |>.trans (by norm_num)
  by_cases hi : ((h-3:ℕ):ℝ) ≤ h*u
  · refine ⟨h-3, mem_range.mpr (by omega), le_rfl, hi, ?_⟩
    simp only [Nat.sub_self, Nat.cast_zero]
    positivity
  · let i := ⌊(h:ℝ)*u⌋₊
    have hx : 0 ≤ (h:ℝ)*u := by
      -- This branch is used with nonnegative u, as for v.
      positivity
    have hl : (i:ℝ) ≤ h*u := Nat.floor_le hx
    have hd : i ≤ h-3 := by exact_mod_cast hl.trans (le_of_not_ge hi)
    refine ⟨i, mem_range.mpr (by omega), hd, hl, ?_⟩
    rw [Nat.cast_sub hd, h3]
    linarith [show (h:ℝ)*u < (i:ℝ)+1 from Nat.lt_floor_add_one _]

variable {E : Type*}

theorem common_pair {h : ℕ} (hh : 3 ≤ h) (s : Finset E) (u v : E → ℝ)
    (hu : ∀ e ∈ s, 0 ≤ u e) (hv : ∀ e ∈ s, 0 ≤ v e)
    (hs : ∀ e ∈ s, (h:ℝ)-1 ≤ h*u e + h*v e) :
    ∃ i j : ℕ, i+j = h-3 ∧ s.card ≤ h *
      (s.filter fun e => (i:ℝ) ≤ h*u e ∧ (j:ℝ) ≤ h*v e).card := by
  classical
  let W (i : ℕ) := s.filter fun e => (i:ℝ) ≤ h*u e ∧ ((h-3-i:ℕ):ℝ) ≤ h*v e
  let I := range (h-3+1)
  have hI : I.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have incl : s ⊆ I.biUnion W := by
    intro e he
    obtain ⟨i,_,hb,hi,hj⟩ := round_pair hh _ _ (hu e he) (hv e he) (hs e he)
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨he,hi,hj⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun i => (W i).card) hI
  have hib : i < h-3+1 := mem_range.mp hi
  refine ⟨i,h-3-i,by omega,?_⟩
  calc
    _ ≤ (I.biUnion W).card := card_le_card incl
    _ ≤ ∑ j ∈ I, (W j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ I, (W i).card := sum_le_sum hm
    _ = I.card * (W i).card := by simp
    _ ≤ h * (W i).card := Nat.mul_le_mul_right _ (by simp only [I,card_range]; omega)

/-- Given a regularity bound on subsets, obtain the two smaller tail
thresholds that are used together in the logarithmic recurrence. -/
theorem smaller_tails {h : ℕ} (hh : 3 ≤ h) (s : Finset E) (u v : E → ℝ)
    {a ξ S p : ℝ} (T : ℕ → ℝ) (ha : 0 < a)
    (hu : ∀ e ∈ s, 0 ≤ u e) (hv : ∀ e ∈ s, 0 ≤ v e)
    (hs : ∀ e ∈ s, (h:ℝ)-1 ≤ h*u e + h*v e)
    (hn : ξ*a*S/6 ≤ (s.card:ℝ))
    (hreg : ∀ i j : ℕ, i+j = h-3 →
      ((s.filter fun e => (i:ℝ) ≤ h*u e ∧ (j:ℝ) ≤ h*v e).card:ℝ) ≤
        a * (S * T i * T j)^(1/p)) :
    ∃ i j : ℕ, i+j = h-3 ∧ ξ*S/(6*h) ≤ (S * T i * T j)^(1/p) := by
  obtain ⟨i,j,he,hc⟩ := common_pair hh s u v hu hv hs
  refine ⟨i,j,he,?_⟩
  have hh' : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  have hcard := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul] at hcard
  linarith [(hn.trans hcard).trans (mul_le_mul_of_nonneg_left (hreg i j he) hh'.le)]

#print axioms smaller_tails
end ThreeTerms104

end
/- End of Round104 -/

/- Start of Tree104 -/
section



/-!
# Finite estimates for a binary recovery tree

Write c = 1+e, z = Δμ, l = loss of first moment, u = loss per step.
The product and exceptional terms are separated in Coupling104.
-/
namespace Query104
open Finset

theorem square_schedule {c z l : ℕ → ℝ} {r u : ℝ}
    (hc : c 0 = 1) (hz : z 0 = r) (hl : l 0 = 0)
    (hC : ∀ i, c (i+1) = c i ^ 2 + 2 * c i * z i)
    (hZ : ∀ i, z (i+1) = (z i)^2)
    (hL : ∀ i, l (i+1) = 2*l i + u) (b : ℕ) :
    c b + z b = (1+r)^(2^b) ∧ z b = r^(2^b) ∧
    l b = ((2:ℝ)^b-1)*u := by
  induction b with
  | zero => simp [hc, hz, hl]
  | succ b ih =>
    obtain ⟨a,d,e⟩ := ih
    rw [hC, hZ, hL, pow_succ (2:ℕ), pow_mul, pow_mul, ← a, ← d, e]
    rw [pow_succ]
    exact ⟨by ring, rfl, by ring⟩

variable {Ω : Type*} [Fintype Ω]

theorem zero_probability (P X : Ω → ℝ) {L H : ℝ}
    (hp : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (hl : 1-L ≤ ∑ ω, P ω * X ω)
    (hu : ∑ ω, P ω * (X ω)^2 ≤ H) :
    ∑ ω ∈ univ.filter (fun ω => X ω = 0), P ω ≤ H - 1 + 2*L := by
  calc
    _ ≤ ∑ ω, P ω * (1 - X ω)^2 := by
      rw [sum_filter]
      refine sum_le_sum fun ω _ => ?_
      split_ifs with h
      · simp [h]
      · exact mul_nonneg (hp _) (sq_nonneg _)
    _ = (∑ ω, P ω * (X ω)^2) + (∑ ω, P ω) - 2*(∑ ω, P ω * X ω) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

theorem miss {c z l : ℕ → ℝ} {r u A : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hc : c 0 = 1) (hz : z 0 = r) (hl : l 0 = 0)
    (hC : ∀ i, c (i+1) = c i ^ 2 + 2 * c i * z i)
    (hZ : ∀ i, z (i+1) = (z i)^2)
    (hL : ∀ i, l (i+1) = 2*l i + u)
    (b : ℕ) (P X : Ω → ℝ) (hp : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (hlow : 1-l b ≤ ∑ ω, P ω * X ω)
    (hhigh : ∑ ω, P ω * (X ω)^2 ≤ c b + A * z b) :
    ∑ ω ∈ univ.filter (fun ω => X ω = 0), P ω ≤
      Real.exp (2^b * r) - 1 + A * r^(2^b) + 2 * 2^b * u := by
  refine (zero_probability P X hp h1 hlow hhigh).trans ?_
  obtain ⟨hd, hzr, hlr⟩ := square_schedule hc hz hl hC hZ hL b
  have h : (1+r)^(2^b) ≤ Real.exp (2^b * r) := by
    calc
      _ ≤ (Real.exp r)^(2^b) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_cast
  rw [hzr, hlr]
  rw [hzr] at hd
  nlinarith [show 0 ≤ r^(2^b) by positivity]

#print axioms square_schedule
#print axioms zero_probability
#print axioms miss
end Query104

end
/- End of Tree104 -/

/- Start of Single104 -/
section


/-! One tail selection, using the public definition of the D6 filter.
Assumes the public sheet mass identities and a single low-density tail.
The geometric input is a separate implication at selected points. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos104.D6

theorem retain_one {T : Type} (L : Finset T) (w d e : T → ℝ) {a B : ℝ}
    (nw : ∀ i ∈ L, 0 ≤ w i) (nd : ∀ i ∈ L, 0 ≤ d i)
    (ud : ∀ i ∈ L, d i ≤ 1) (ne : ∀ i ∈ L, 0 ≤ e i)
    (mass : B ≤ total L w d) (shift : total L w e * (7/8) = total L w d)
    (tail : small L w d a ≤ B / 32) (pos : 0 < B) :
    B / 16 < length L w d (fun i => 3/4*e i + (d i)^2) a (1/32) := by
  let E := fun i => 3/4*e i + (d i)^2
  have localBound (i : T) (hi : i ∈ L) :
      w i * d i - 3/4 * (w i * e i) ≤ w i * low a (d i) + w i * d i / 32 +
        (if window a (1/32) (d i) (E i) then w i else 0) := by
    have wp := nw i hi
    have dp := mul_nonneg wp (nd i hi)
    have ep := mul_nonneg wp (ne i hi)
    by_cases small : d i < a
    · have fail : ¬window a (1/32) (d i) (E i) := fun h => (not_le_of_gt small) h.1
      rw [low,if_pos small,if_neg fail]
      linarith only [dp,ep]
    rw [low,if_neg small]
    by_cases good : window a (1/32) (d i) (E i)
    · rw [if_pos good]
      linarith only [ep,dp,mul_le_mul_of_nonneg_left (ud i hi) wp]
    rw [if_neg good]
    have bound : d i - 3/4 * e i ≤ d i / 32 := by
      have h := le_of_not_gt (fun hh => good ⟨le_of_not_gt small,hh⟩)
      dsimp only [E] at h
      linarith only [h, le_of_not_gt small]
    linarith only [mul_le_mul_of_nonneg_left bound wp]
  have H := Finset.sum_le_sum localBound
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, ← Finset.sum_div] at H
  change total L w d - 3/4 * total L w e ≤
    small L w d a + total L w d / 32 + length L w d E a (1/32) at H
  change B/16 < length L w d E a (1/32)
  linarith only [H, mass, shift, tail, pos]

theorem one_tail_absurd {a C N x y : ℝ} (ha : 0 < a) (hn : 0 < N)
    (hbig : 1000 * C ≤ a*N)
    (pick : window a (1/32) x (3/4*y+x^2))
    (geo : x ≤ 3/4*y + 20*C/N) : False := by
  have e : 20*C/N < a/32 := by
    rw [div_lt_iff₀ hn]
    linarith only [hbig,mul_pos ha hn]
  linarith only [e,geo,pick.2]

#print axioms retain_one
#print axioms one_tail_absurd
end Erdos104.D6

end
end
/- End of Single104 -/

/- Start of After5 -/
section

/-! The one-partition estimate. Write S = n^(3/5), so V = S^2. -/
namespace Counts5
open Finset
set_option maxHeartbeats 700000
variable {α β : Type*}
theorem one_grid (X : Finset α) (Y : Finset β)
    (w : α → β → ℝ) (high : α → α → Prop) [DecidableRel high]
    {P S : ℝ} (hp : 1 ≤ P) (hs : 1 ≤ S)
    (rows : (X.card:ℝ) ≤ P*S^2) (cols : (Y.card:ℝ) ≤ P*S^2)
    (pos : ∀ i ∈ X, ∀ j ∈ Y, 0 ≤ w i j)
    (low : ∀ i ∈ X, ∀ k ∈ X, ¬ high i k → dot Y w i k ≤ P)
    (cap : ∀ i ∈ X, ∀ j ∈ Y,
      ∑ k ∈ X, (if high i k then w i j*w k j else 0) ≤ P*S*w i j) :
    total X Y w ≤ 2*(P^2*S^3) := by
  have a : 0 ≤ P := by linarith
  have b : 0 ≤ S := by linarith
  have c : 0 ≤ total X Y w :=
    sum_nonneg fun j hj => sum_nonneg fun i hi => pos i hi j hj
  apply quadratic (by positivity)
  calc
    _ ≤ (Y.card:ℝ)*∑ j ∈ Y, (∑ i ∈ X, w i j)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (Y.card:ℝ)*(P*(X.card:ℝ)^2 + P*S*total X Y w) :=
      mul_le_mul_of_nonneg_left (local_sum X Y w high a low cap) (by positivity)
    _ ≤ (P*S^2)*(P*(P*S^2)^2 + P*S*total X Y w) := by gcongr
    _ = _ := by ring

theorem group_total {P S m I : ℝ} (hp : 1 ≤ P) (hs : 1 ≤ S) (hm : 0 ≤ m)
    (hi : I ≤ 3*P^2*S^3) (hg : m^2 ≤ (P*S^3)*(2*I+P^2*m)) :
    m ≤ 6*P^3*S^3 := by
  have a : 0 ≤ P := by linarith
  have b : 0 ≤ S := by linarith
  rw [show 6*P^3*S^3 = 2*(3*P^3*S^3) by ring]
  apply quadratic (by positivity)
  calc
    _ ≤ (P*S^3)*(2*I+P^2*m) := hg
    _ ≤ (P*S^3)*(2*(3*P^2*S^3)+P^2*m) := by gcongr
    _ = 6*P^3*S^6 + P^3*S^3*m := by ring
    _ ≤ 9*P^6*S^6 + 3*(P^3*S^3*m) := by
      apply add_le_add
      · gcongr <;> norm_num
      · exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by ring
#print axioms one_grid
#print axioms group_total
end Counts5

end
/- End of After5 -/

/- Start of Shift5 -/
section

/-! Ordered weighted edges and a mass transfer to a nonneighbor. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

def deg (s : Finset α) (e : α → α → Prop) (w : α → ℝ) (x : α) : ℝ :=
  ∑ i ∈ s, if e x i then w i else 0
def score (s : Finset α) (e : α → α → Prop) (w : α → ℝ) : ℝ :=
  ∑ i ∈ s, w i * deg s e w i
def more (w : α → ℝ) (x : α) (r : ℝ) (i : α) := w i + if i=x then r else 0
variable {s : Finset α} {e : α → α → Prop} {w : α → ℝ} {x y : α}
theorem increase (hx : x ∈ s) (hs : ∀ i j, e i j ↔ e j i)
    (hn : ¬ e x x) (r : ℝ) :
    score s e (more w x r) = score s e w + 2*r*deg s e w x := by
  have de (i : α) : deg s e (more w x r) i = deg s e w i + if e i x then r else 0 := by
    unfold deg
    have h (j : α) : (if e i j then more w x r j else 0) =
        (if e i j then w j else 0) + (if j=x then (if e i x then r else 0) else 0) := by
      by_cases q : j=x
      · subst j; by_cases a : e i x <;> simp [a,more]
      · simp [q,more]
    simp_rw [h]
    rw [sum_add_distrib,sum_ite_eq',if_pos hx]
  have h (i : α) : more w x r i * deg s e (more w x r) i =
      w i * deg s e w i + r * (if e x i then w i else 0) +
      (if i=x then r*deg s e w x else 0) := by
    rw [de]
    by_cases g : i=x
    · subst i
      simp [hn,more,add_mul]
    · by_cases f : e x i
      · simp [more,g,f,(hs _ _).mp f]
        ring
      · simp [more,g,f,mt (hs _ _).mpr f]
  unfold score
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos hx,← mul_sum]
  change score s e w + r*deg s e w x + r*deg s e w x = score s e w + 2*r*deg s e w x
  ring

theorem delete_zero (hx : x ∈ s) (z : w x = 0) :
    score (s.erase x) e w = score s e w := by
  have h (i : α) : deg (s.erase x) e w i = deg s e w i := by
    unfold deg
    simpa [z] using add_sum_erase s (fun j => if e i j then w j else 0) hx
  unfold score
  simp_rw [h]
  simpa [z] using add_sum_erase s (fun i => w i * deg s e w i) hx
#print axioms increase
#print axioms delete_zero
end Trace5

end
end
/- End of Shift5 -/

/- Start of Update5 -/
section

/-! Five successive occupancy bounds. Let n = y^25920. The comparison
(M^6 ≤ B^{11}) represents the three-support power without rounding. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {y : ℝ}
def Update (P y a b : ℝ) : Prop :=
  ∃ T : ℝ, T^6 ≤ b^11 ∧ a*y^22680 ≤ P*(y^34560+T)
theorem update_bound {a b : ℝ} (hp : 2 ≤ P) (hy : 1 ≤ y)
    (w : Update P y a b) {r j k : ℕ} (z : b ≤ P^r*y^j) (b0 : 0 ≤ b)
    (e : 11*j ≤ 6*(k+22680)) (d : 34560 ≤ k+22680) :
    a ≤ P^(2*r+2)*y^k := by
  have p : 1 ≤ P := by linarith
  have p0 : 0 ≤ P := by linarith
  have y0 : 0 < y := by linarith
  obtain ⟨T,q,u⟩ := w
  have one : T ≤ P^(2*r)*y^(k+22680) := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by positivity)
    calc
      _ ≤ b^11 := q
      _ ≤ (P^r*y^j)^11 := pow_le_pow_left₀ b0 z _
      _ ≤ _ := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact pow_le_pow_right₀ p (by omega)
        · exact pow_le_pow_right₀ hy (by omega)
  have two : y^34560 ≤ P^(2*r)*y^(k+22680) :=
    (pow_le_pow_right₀ hy d).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p))
  apply (mul_le_mul_iff_left₀ (pow_pos y0 22680)).mp
  calc
    _ ≤ P*(y^34560+T) := u
    _ ≤ P*(2*(P^(2*r)*y^(k+22680))) :=
      mul_le_mul_of_nonneg_left (by linarith only [one,two]) p0
    _ ≤ P*(P*(P^(2*r)*y^(k+22680))) := by gcongr
    _ = _ := by rw [pow_add,pow_add]; ring
#print axioms update_bound
end Counts5

end
end
/- End of Update5 -/

/- Start of Analytic104 -/
section



/-! A continuous form of the final bound. All logarithms here are natural
except for the two integer logarithms in the interface with FastRate104. -/

namespace RealRate104
open Real

lemma log2half : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  norm_num at h
  linarith

lemma log2one : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma log4 {x : ℝ} (hx : 4 ≤ x) : 1 ≤ log x := by
  have h := log_le_log (by norm_num) (show (2:ℝ)^2 ≤ x by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log2half]

lemma cover {n : ℕ} (hn : 1 < n) :
    log (log n) ≤ (Rate104.logs 2 n : ℝ) + 1 := by
  let t := Nat.log 2 n
  let u := Nat.log 2 t
  have a : (n:ℝ) ≤ 2 ^ (t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have b : (t:ℝ)+1 ≤ 2 ^ (u+1) := by
    exact_mod_cast (show t+1 ≤ 2 ^ (u+1) from Nat.lt_pow_succ_log_self (by decide) t)
  have y := log_le_log (show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n)) a
  rw [log_pow, Nat.cast_add, Nat.cast_one] at y
  have upper : log n ≤ (t:ℝ) + 1 :=
    y.trans (mul_le_of_le_one_right (by positivity) log2one)
  have h := log_le_log (log_pos (by exact_mod_cast hn : (1:ℝ) < n)) (upper.trans b)
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) log2one)

lemma length {s : ℕ} (hs : 4 ≤ s) :
    (Nat.log 2 (s+1) : ℝ) + 1 ≤ 5 * log s := by
  have p : (4:ℝ) ≤ s := by exact_mod_cast hs
  have h : (2:ℝ)^(Nat.log 2 (s+1)) ≤ s + (1:ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 (Nat.succ_ne_zero s))
  have a := log_le_log (by positivity) (h.trans (by linarith : (s:ℝ)+1 ≤ 2*s))
  rw [log_mul (by norm_num) (by positivity : (s:ℝ) ≠ 0),log_pow] at a
  have u : 0 ≤ (Nat.log 2 (s+1) : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left log2half u,log2one,log4 p]

lemma compare {C s : ℕ} {Y : ℝ} (hc : 1 ≤ C) (hs : 4 ≤ s) (hy : 4 ≤ Y)
    (hu : Y ≤ C * (((s:ℝ)+1) * ((Nat.log 2 (s+1):ℝ)+1))) :
    Y ≤ 10*(C:ℝ)*s*log Y := by
  have pc : (1:ℝ) ≤ C := by exact_mod_cast hc
  have ps : (4:ℝ) ≤ s := by exact_mod_cast hs
  rcases le_total Y s with h|h
  · have h' : (1:ℝ) ≤ 10*C := by linarith
    have g := mul_le_mul h' (log4 hy) (by norm_num) (by positivity)
    linarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ s)]
  · have v := (length hs).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) h) (by norm_num))
    calc
      _ ≤ _ := hu
      _ ≤ C * (2*(s:ℝ) * (5*log Y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith) v (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring

theorem continuous_bound (f : ℕ → ℕ) {C N : ℕ} (hc : 1 ≤ C)
    (input : ∀ n ≥ N, ∃ s : ℕ, 4 ≤ s ∧
      Rate104.logs 2 n < C*((s+1)*(Nat.log 2 (s+1)+1)) ∧ 2^s * f n < n^2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N' : ℕ, ∀ n : ℕ, N' ≤ n →
      (f n:ℝ) ≤ (n:ℝ)^2 * exp (-(c * log (log n) / log (log (log n)))) := by
  have cp : 0 < (C:ℝ) := by exact_mod_cast hc
  obtain ⟨k,hk⟩ := exists_nat_gt (exp (exp 4))
  use 1 / (20*(C:ℝ))
  refine ⟨by positivity,max (max 2 k) N,?_⟩
  intro n hn
  have np : 1 < n := by omega
  have hp : exp (exp 4) ≤ (n:ℝ) :=
    hk.le.trans (by exact_mod_cast (by omega : k ≤ n))
  have hh := log_le_log (Real.exp_pos _) hp
  rw [log_exp] at hh
  have hy := log_le_log (Real.exp_pos _) hh
  rw [log_exp] at hy
  let Y := log (log n)
  have pos : 0 < log Y := by unfold Y; linarith [log4 hy]
  obtain ⟨s,hs,hu,hf⟩ := input n (by omega)
  have u : (Rate104.logs 2 n:ℝ)+1 ≤ C * (((s:ℝ)+1)*((Nat.log 2 (s+1):ℝ)+1)) := by
    exact_mod_cast (Nat.succ_le_of_lt hu)
  have h := compare hc hs hy ((cover np).trans u)
  have p : 1 / (20*(C:ℝ)) * Y / log Y ≤ (s:ℝ) * log 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left log2half (by positivity : (0:ℝ) ≤ s))
    field_simp
    linarith only [h]
  have conv : (f n:ℝ) * exp ((s:ℝ)*log 2) ≤ (n:ℝ)^2 := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast hf.le
  calc
    _ ≤ (n:ℝ)^2 * exp (-((s:ℝ) * log 2)) := by
      rw [exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ (exp_pos _)).mpr conv
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg p)) (by positivity)

#print axioms cover
#print axioms compare
#print axioms continuous_bound

end RealRate104

end
/- End of Analytic104 -/

/- Start of Power104 -/
section


/-! # An explicit power in the iterated logarithm

All statements separate the two required geometric estimates.
The extra power in the exponent absorbs fixed constants and log losses.
-/

namespace Rate104

/-- Single exponential threshold including the powers of the log. -/
def WindowBound (F : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∃ A : ℕ, ∀ x m : ℕ, 2 ≤ x →
    2^(A*x^p*(Nat.log 2 x+1)^q) ≤ m → x*F m ≤ m^2

/-- Arbitrary fixed improvement at dyadic scales. -/
theorem absorb_window {F : ℕ → ℕ} {p q : ℕ} (h : WindowBound F p q)
    (g : ℕ) (gp : 0 < g) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ m : ℕ, 2^((2^j)^(p+1)) ≤ m → g*2^j*F m ≤ m^2 := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A*g^p*3^q + g + 8*(q+1)^2 + 1,?_⟩
  intro j hj m hm
  have j1 : 1 ≤ j := by omega
  have gj : g ≤ 2^j := (show g ≤ j by omega).trans (Nat.lt_two_pow_self.le)
  have j2 : 2 ≤ 2^j := (by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) j1)
  apply hA (g*2^j) m ((j2.trans (by simpa using Nat.mul_le_mul_right (2^j) (show 1 ≤ g from gp))))
  have ll : Nat.log 2 (g*2^j) + 1 ≤ 3*j := by
    have z := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_right (2^j) gj)
    rw [← pow_add, Nat.log_pow (by decide : 1 < 2)] at z
    omega
  have small : A*g^p*3^q*j^q ≤ 2^j :=
    calc
      _ ≤ j*j^q := Nat.mul_le_mul_right _ (by omega)
      _ = j^(q+1) := by rw [pow_succ, mul_comm]
      _ ≤ 2^j := absorb (by omega) (by omega)
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hm
  calc
    _ ≤ A*(g*2^j)^p*(3*j)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ll _)
    _ = (A*g^p*3^q*j^q)*(2^j)^p := by simp only [mul_pow]; ac_rfl
    _ ≤ (2^j)*(2^j)^p := Nat.mul_le_mul_right _ small
    _ = (2^j)^(p+1) := by rw [pow_succ, mul_comm]

def level (C p j : ℕ) := 2*C*(2^j)^(p+1)

theorem cut {C L : ℕ} (p : ℕ) (c : 1 ≤ C) {J : ℕ} (h : level C p J ≤ L) :
    ∃ j, J ≤ j ∧ level C p j ≤ L ∧ L < level C p (j+1) := by
  classical
  have unbd : ∃ i : ℕ, L < level C p i := by
    refine ⟨L,?_⟩
    unfold level
    exact lt_of_lt_of_le Nat.lt_two_pow_self (calc
      (2:ℕ)^L ≤ (2^L)^(p+1) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega))
  let i := Nat.find unbd
  have f : L < level C p i := Nat.find_spec unbd
  have jlt : J < i := by
    by_contra! le
    have a : level C p i ≤ level C p J :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) le) _)
    exact f.not_ge (le_trans a h)
  refine ⟨i-1, by omega, le_of_not_gt ?_, ?_⟩
  · exact Nat.find_min unbd (show i-1 < i by omega)
  · rwa [Nat.sub_add_cancel (show 1 ≤ i by omega)]

theorem scale_step {C p n j b : ℕ} {F U : ℕ → ℕ}
    (tr : Transfer U F C) (hc : 1 ≤ C) (hb : 1 ≤ b) (hj : 4 ≤ j)
    (big : 1000000*(4*C*b) ≤ j)
    (w : ∀ m : ℕ, 2^((2^j)^(p+1)) ≤ m → 1000000*(4*C*b)*2^j*F m ≤ m^2)
    (hn : tower 2 1 ≤ n) (lo : level C p j ≤ logs 2 n) (hi : logs 2 n < level C p (j+1)) :
    logs 2 n*(b*U n)^(p+1) < (n^2)^(p+1) := by
  let s := 2^j
  let d := 4*C*b*s
  let t := s^(p+1)
  let k := 2^t
  have sp : 0 < s := by unfold s; positivity
  have tp : 1 ≤ t := Nat.pow_pos sp
  have st : s ≤ t := Nat.le_self_pow (by omega) _
  have sj : j ≤ s := Nat.lt_two_pow_self.le
  have fee : 1000000*d ≤ k := by
    calc
      _ = 1000000*(4*C*b)*s := by unfold d; ac_rfl
      _ ≤ s*s := Nat.mul_le_mul_right _ (big.trans sj)
      _ = s^2 := by rw [pow_two]
      _ ≤ 2^s := square_le_exp s (hj.trans sj)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) st
  have dp : 2 ≤ d := by
    have r : 1 ≤ b*s := Nat.mul_pos hb sp
    unfold d
    rw [mul_assoc (4*C)]
    exact (show 2 ≤ 4*C by omega).trans (Nat.le_mul_of_pos_right _ r)
  have ht : 2^((2*k)^C) ≤ n := by
    have h : (t+1)*C ≤ logs 2 n := le_trans (by
      change (t+1)*C ≤ 2*C*t
      nlinarith) lo
    have p' : (2*k)^C = 2^((t+1)*C) := by
      unfold k
      rw [pow_mul, pow_succ, mul_comm]
    rw [p']
    exact le_trans (monotone_tower 2 h) (round_down hn)
  have uf : 1000000*d*F (2*k) ≤ (2*k)^2 := by
    rw [show 1000000*d=1000000*(4*C*b)*2^j from by unfold d s; ac_rfl]
    exact w _ (show k ≤ 2*k by omega)
  have strict : d*U n < n^2 := by
    have dp' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have np' : (0:ℝ) < n := by
      exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) ht)
    have r := scalar dp' np'
      (by exact_mod_cast fee : 1000000*(d:ℝ) ≤ (k:ℝ))
      (by exact_mod_cast uf : 1000000*(d:ℝ)*(F (2*k):ℝ) ≤ (2*(k:ℝ))^2)
      (tr k d n dp fee ht)
    exact_mod_cast r
  have hh : logs 2 n ≤ (4*C*s)^(p+1) := by
    refine le_trans hi.le ?_
    unfold level
    calc
      _ ≤ (2*C)^(p+1)*(2^(j+1))^(p+1) :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = _ := by rw [← mul_pow, pow_succ 2 j]; unfold s; ring
  calc
    _ ≤ (4*C*s)^(p+1)*(b*U n)^(p+1) := Nat.mul_le_mul_right _ hh
    _ = (d*U n)^(p+1) := by rw [← mul_pow]; unfold d; congr 1; ac_rfl
    _ < _ := Nat.pow_lt_pow_left strict (by omega)

#print axioms absorb_window
#print axioms cut
#print axioms scale_step

theorem rate_with_exponent {U F : ℕ → ℕ} {p q C : ℕ}
    (hc : 1 ≤ C) (tr : Transfer U F C) (win : WindowBound F p q) :
    ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      logs 2 n*(b*U n)^(p+1) < (n^2)^(p+1) := by
  intro b hb
  obtain ⟨J,w⟩ := absorb_window win (1000000*(4*C*b))
    (by have cp : 0 < C := hc; have bp : 0 < b := hb; positivity)
  let K := J + 1000000*(4*C*b) + 4
  refine ⟨max (tower 2 1) (tower 2 (level C p K)),?_⟩
  intro n hn
  obtain ⟨hn,hl⟩ := max_le_iff.mp hn
  have a := monotone_logs 2 hl
  rw [logs_inv] at a
  obtain ⟨j,hj,lo,hi⟩ := cut p hc a
  have l : J ≤ j := by unfold K at hj; omega
  exact scale_step tr hc hb (by unfold K at hj; omega)
    (by unfold K at hj; omega) (w j l) hn lo hi

#print axioms rate_with_exponent
end Rate104

end
/- End of Power104 -/

/- Start of AxisMass104 -/
section



/-! The finite-window inequality with four unequal endpoint masses and
one additive error per ordered pair. It includes windows of zero mass. -/

open Finset
noncomputable section
namespace Pitch104

def powerWeight (a : ℝ) := Real.sqrt a * a
def linkMass (a b : ℝ) := powerWeight a * powerWeight b

lemma link_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ linkMass a b := by
  unfold linkMass powerWeight
  positivity

lemma link_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (linkMass a b)^2 = a^3*b^3 := by
  unfold linkMass powerWeight
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  ring

/-- Four separate upper bounds with an equal additive allowance. -/
lemma four_terms {a b c d r μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : μ ≤ a*b*c + r) (h₂ : μ ≤ a*b*d + r)
    (h₃ : μ ≤ a*c*d + r) (h₄ : μ ≤ b*c*d + r) :
    μ ≤ Real.sqrt (linkMass a b)*Real.sqrt (linkMass c d) + r := by
  by_cases h : μ ≤ r
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  let q := μ-r
  have hq : 0 ≤ q := sub_nonneg.mpr (le_of_not_ge h)
  have f : q^4 ≤ (linkMass a b * linkMass c d)^2 := by
    rw [mul_pow,link_sq ha hb,link_sq hc hd]
    calc
      _ = (q*q)*(q*q) := by ring
      _ ≤ (a*b*c*(a*b*d))*(a*c*d*(b*c*d)) := by
        have b₁ : q ≤ a*b*c := sub_le_iff_le_add.mpr h₁
        have b₂ : q ≤ a*b*d := sub_le_iff_le_add.mpr h₂
        have b₃ : q ≤ a*c*d := sub_le_iff_le_add.mpr h₃
        have b₄ : q ≤ b*c*d := sub_le_iff_le_add.mpr h₄
        exact mul_le_mul (mul_le_mul b₁ b₂ hq (by positivity))
          (mul_le_mul b₃ b₄ hq (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have ab := link_nonneg ha hb
  have cd := link_nonneg hc hd
  rw [← Real.sqrt_mul ab, ← sub_le_iff_le_add]
  apply (Real.le_sqrt (by exact hq) (mul_nonneg ab cd)).mpr
  apply (sq_le_sq₀ (sq_nonneg q) (mul_nonneg ab cd)).mp
  rw [← pow_mul]
  exact f

variable {ι E : Type*} [DecidableEq ι]

theorem sum_on_axis (G : ι → ι → Prop) [DecidableRel G]
    (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬G i i)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (cl : ∀ u : Finset ι, u ⊆ s → (∀ i ∈ u, ∀ j ∈ u, i ≠ j → G i j) → u.card ≤ 4)
    (t : Finset E) (e : E → ι × ι) (inj : Set.InjOn e t)
    (mem : ∀ i ∈ t, (e i).1 ∈ s ∧ (e i).2 ∈ s ∧ G (e i).1 (e i).2) :
    ∑ i ∈ t, (Real.sqrt (linkMass (w (e i).1) (w (e i).2)))^2 ≤
        3/4*(∑ i ∈ s,w i)*(∑ i ∈ s,(w i)^2) := by
  let f : ι × ι → ℝ := fun x =>
    if G x.1 x.2 then linkMass (w x.1) (w x.2) else 0
  calc
    _ = ∑ i ∈ t, f (e i) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨a,b,c⟩ := mem i hi
      rw [Real.sq_sqrt (link_nonneg (hw _ a) (hw _ b))]
      exact (if_pos c).symm
    _ = ∑ x ∈ t.image e, f x := (sum_image inj).symm
    _ ≤ ∑ x ∈ s ×ˢ s, f x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact mem_product.mpr ⟨(mem i hi).1,(mem i hi).2.1⟩
      · intro x hx _
        obtain ⟨a,b⟩ := mem_product.mp hx
        dsimp only [f]
        split
        · exact link_nonneg (hw _ a) (hw _ b)
        · exact le_rfl
    _ = wtEdges G (fun i => powerWeight (w i)) s := by
      rw [sum_product]
      simp only [wtEdges,wdeg,f,linkMass,mul_sum,mul_ite,mul_zero]
    _ ≤ _ := axis_three_quarters G w sym irr s hw cl

#print axioms four_terms
#print axioms sum_on_axis
end Pitch104

end
end
/- End of AxisMass104 -/

/- Start of BallRows -/
section




open MvPolynomial
noncomputable section
namespace Ball104
open scoped Classical
variable {ι σ : Type} [Fintype ι]

def rowPoly (P : Nested ι σ) (m : Ix ι) : Nested ι σ :=
  if h : high m then
    monomial (m.val - Finsupp.single h.choose 5) 1 *
      (C (C (6⁻¹ : ℝ)) * pderiv h.choose P)
  else monomial m.val 1 * P

lemma row_bounds {P : Nested ι σ} (hp : Bnd P 6) (m : Ix ι) :
    Bnd (rowPoly P m) 6 := by
  unfold rowPoly
  split
  · apply Bnd.mul (n := 0) (e := 6) (Bnd.mon _ (by simp))
    exact Bnd.mul (n := 0) (Bnd.const _ (by simp)) (hp.derivative _)
  · exact Bnd.mul (n := 0) (Bnd.mon _ (by simp)) hp

lemma row_degree {P : Nested ι σ} (hp : P.totalDegree ≤ 6) (m : Ix ι) :
    (rowPoly P m).totalDegree ≤ orderLimit ι := by
  unfold rowPoly
  split
  next h =>
    have hm : Finsupp.single h.choose 5 ≤ m.val := Finsupp.single_le_iff.mpr h.choose_spec
    have heq := congrArg Finsupp.degree (tsub_add_cancel_of_le hm)
    rw [map_add,Finsupp.degree_single] at heq
    apply le_trans (totalDegree_mul _ _)
    apply le_trans (Nat.add_le_add (totalDegree_monomial_le _ _) (totalDegree_mul _ _))
    rw [totalDegree_C,zero_add]
    refine le_trans (Nat.add_le_add le_rfl ((partial_degree P h.choose).trans
      (Nat.sub_le_sub_right hp 1))) ?_
    exact le_trans (le_of_eq heq) m.property
  next h =>
    apply le_trans (totalDegree_mul _ _)
    exact (Nat.add_le_add (totalDegree_monomial_le _ _) hp).trans
      (Nat.add_le_add (low_degree h) le_rfl)

lemma row_vanish (P : Nested ι σ) (v : σ → ℝ) (m : Ix ι) (x : ι → ℝ)
    (hz : eval x (MvPolynomial.map (eval v) P) = 0)
    (hmin : ∀ w, eval x (MvPolynomial.map (eval v) P) ≤ eval w (MvPolynomial.map (eval v) P)) :
    eval x (MvPolynomial.map (eval v) (rowPoly P m)) = 0 := by
  unfold rowPoly
  split
  · simp only [map_mul,← pderiv_map,critical_point _ hmin,mul_zero]
  · simp only [map_mul,hz,mul_zero]

lemma row_eval {P : Nested ι σ} (hp : P.totalDegree ≤ 6) (v : σ → ℝ)
    (m : Ix ι) (x : ι → ℝ) :
    ∑ n : Ix ι, eval v (coeff n.val (rowPoly P m)) * basisVector x n =
      eval x (MvPolynomial.map (eval v) (rowPoly P m)) := by
  have h : (MvPolynomial.map (eval v) (rowPoly P m)).totalDegree ≤ orderLimit ι := by
    apply le_trans _ (row_degree hp m)
    rw [totalDegree,Finset.sup_le_iff]
    intro j hj
    apply le_totalDegree
    rw [mem_support_iff] at hj ⊢
    intro hh
    apply hj
    rw [coeff_map,hh,map_zero]
  simpa only [coeff_map] using recover_row _ h x

#print axioms row_bounds
#print axioms row_degree
#print axioms row_vanish
#print axioms row_eval
end Ball104

end
end
/- End of BallRows -/

/- Start of BallUniform -/
section


open Set Filter Topology
noncomputable section
namespace Ball104

variable {Y : Type*} [NormedAddCommGroup Y]

/-- A leading coefficient that survives on a fiber guarantees a single target
ball for *all* sufficiently large values of the multiplier. -/
theorem uniform_leading {d : ℕ} (a : ℕ → Y → ℝ) (ha : ∀ i, Continuous (a i))
    {y₀ : Y} (good : a d y₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℝ in atTop, ∀ y ∈ Metric.ball y₀ ε,
      ∑ i ∈ Finset.range (d+1), a i y * L ^ i ≠ 0 := by
  let F := fun p : ℝ × Y => ∑ i ∈ Finset.range (d+1), a i p.2 * p.1 ^ (d-i)
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ =>
      ((ha i).comp continuous_snd).mul (continuous_fst.pow _)
  have h0 : F (0,y₀) = a d y₀ := by
    dsimp [F]
    rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne
      have lt : i < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
      rw [zero_pow (Nat.sub_pos_of_lt lt).ne', mul_zero]
    · simp
  have hn : {p | F p ≠ 0} ∈ 𝓝 ((0:ℝ),y₀) :=
    (isOpen_ne_fun hc continuous_const).mem_nhds (h0 ▸ good : F (0,y₀) ≠ 0)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_gt_atTop (1 / ε),eventually_gt_atTop (0:ℝ)] with L hL hp
  intro y hy hsum
  have lt : (1:ℝ) / L < ε := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hε).mp hL
  have hd : dist (1/L,y) ((0:ℝ),y₀) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0:ℝ) < 1/L)]
    exact ⟨lt,hy⟩
  apply hsub hd
  have eq : F (1/L,y) * L^d = ∑ i ∈ Finset.range (d+1), a i y * L^i := by
    dsimp [F]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have le : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [mul_assoc, div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    congr 1
    rw [div_eq_iff (pow_ne_zero _ hp.ne'),
        ← pow_add, Nat.add_sub_of_le le]
  exact (mul_eq_zero.mp (eq.trans hsum)).resolve_right (pow_ne_zero _ hp.ne')

variable {X : Type*} [TopologicalSpace X] [NormedSpace ℝ Y]

theorem projection_open (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (H : X → Y → ℝ) (hH : Continuous (Function.uncurry H)) (hn : ∀ x y, 0 ≤ H x y)
    {r : ℝ} (hc : IsCompact {x | f x ≤ r})
    {x₀ : X} {y₀ : Y} (h₀ : f x₀ < r) (hz : H x₀ y₀ = 0)
    {d : ℕ} (a : ℕ → Y → ℝ) (ha : ∀ i, Continuous (a i)) (good : a d y₀ ≠ 0)
    (critical : ∀ (L : ℝ) (y : Y) (x : X), f x + L * H x y = r →
      (∀ w, f x + L * H x y ≤ f w + L * H w y) →
      ∑ i ∈ Finset.range (d+1), a i y * L ^ i = 0) :
    {y | ∃ w, f w ≤ r ∧ H w y = 0} ∈ 𝓝 y₀ := by
  obtain ⟨ε,hε,h⟩ := uniform_leading a ha good
  refine Metric.mem_nhds_iff.mpr ⟨ε,hε,?_⟩
  have e := penalty_zero f hf hf0 H hH hn hc (convex_ball y₀ ε).isPreconnected
    (Metric.mem_ball_self hε) h₀ hz
  apply e
  filter_upwards [h] with L hL
  intro y hy x he hg
  exact hL y hy (critical L y x he hg)

#print axioms uniform_leading
#print axioms projection_open
end Ball104

end
end
/- End of BallUniform -/

/- Start of Smooth5 -/
section

/-! A continuous choice on the whole parameter space which is the actual
circumcenter on an open set containing the original triple. -/
open Set Filter Topology
noncomputable section
namespace Circle5.Plane
variable {R : Type} [Fintype R]
abbrev Param (R : Type) := R → ℝ

def limit (d : ℝ) := |d| / 2
def invAt (q t : ℝ) := t / max (limit q ^ 2) (t ^ 2)
def extend (q : ℝ) (a b c : XY) : Eu :=
  WithLp.toLp 2 (fun i => a i + num (b-a) (c-a) i * invAt q (tri a b c))
def onChart (q : ℝ) (a b c : XY) := limit q < |tri a b c|

theorem at_base {d : ℝ} (hd : d ≠ 0) : limit d < |d| :=
  half_lt_self (abs_pos.mpr hd)

theorem nz {q : ℝ} {a b c : XY} (ok : onChart q a b c) : tri a b c ≠ 0 := by
  exact abs_pos.mp (lt_of_le_of_lt (div_nonneg (abs_nonneg q) (by norm_num)) ok)

theorem right_value {q : ℝ} {a b c : XY} (ok : onChart q a b c) :
    (extend q a b c).ofLp = solve a b c := by
  have le : (limit q)^2 ≤ tri a b c ^ 2 := by
    have : 0 ≤ limit q := by unfold limit; positivity
    have lt : limit q < |tri a b c| := ok
    nlinarith [sq_abs (tri a b c)]
  have z := nz ok
  funext i
  change a i + num (b-a) (c-a) i * invAt q (tri a b c) = _
  rw [invAt,max_eq_right le,solve]
  field_simp

variable {A B C : (R → ℝ) → EuclideanSpace ℝ (Fin 2)}

theorem continuous_tri (a : Continuous A) (b : Continuous B) (c : Continuous C) :
    Continuous (fun z => tri (A z).ofLp (B z).ofLp (C z).ofLp) := by
  simp only [tri,det,Pi.sub_apply]
  fun_prop

theorem open_chart (a : Continuous A) (b : Continuous B) (c : Continuous C) (q : ℝ) :
    IsOpen {z | onChart q (A z).ofLp (B z).ofLp (C z).ofLp} :=
  isOpen_lt continuous_const (continuous_tri a b c).abs

theorem continuous_extend (a : Continuous A) (b : Continuous B) (c : Continuous C)
    {q : ℝ} (hq : q ≠ 0) :
    Continuous (fun z => extend q (A z).ofLp (B z).ofLp (C z).ofLp) := by
  have g := continuous_tri a b c
  have h : Continuous (fun z => invAt q (tri (A z).ofLp (B z).ofLp (C z).ofLp)) := by
    exact g.div (continuous_const.max (g.pow 2)) fun z =>
      ne_of_gt ((show 0 < limit q^2 by
        have := abs_pos.mpr hq
        unfold limit
        positivity).trans_le (le_max_left _ _))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  refine Continuous.add ?_ (Continuous.mul ?_ h)
  · fun_prop
  · fin_cases i <;> simp [num,norm2] <;> fun_prop

theorem smooth_extend {V : Set (Param R)}
    (a : ContDiffOn ℝ 1 A V) (b : ContDiffOn ℝ 1 B V) (c : ContDiffOn ℝ 1 C V)
    {q : ℝ} (ok : ∀ z ∈ V, onChart q (A z).ofLp (B z).ofLp (C z).ofLp) :
    ContDiffOn ℝ 1 (fun z => extend q (A z).ofLp (B z).ofLp (C z).ofLp) V := by
  let F (z : Param R) := solve (A z).ofLp (B z).ofLp (C z).ofLp
  have h : ContDiffOn ℝ 1 F V := by
    have ha := contDiffOn_pi.mp (PiLp.contDiff_ofLp.comp_contDiffOn a)
    have hb := contDiffOn_pi.mp (PiLp.contDiff_ofLp.comp_contDiffOn b)
    have hc := contDiffOn_pi.mp (PiLp.contDiff_ofLp.comp_contDiffOn c)
    apply contDiffOn_pi.mpr
    intro i
    refine (ha i).add (ContDiffOn.div ?_ ?_ (fun z hz => nz (ok z hz)))
    · fin_cases i <;> simp [num,norm2] <;> fun_prop
    · simp only [tri,det,Pi.sub_apply]
      fun_prop
  refine (PiLp.contDiff_toLp.comp_contDiffOn h).congr ?_
  intro z hz
  exact congrArg (WithLp.toLp 2) (right_value (ok z hz))

#print axioms right_value
#print axioms continuous_extend
#print axioms smooth_extend
end Circle5.Plane

end
end
/- End of Smooth5 -/

/- Start of TwoUnit5 -/
section

/-! The two intersections of two unit circles. The sign selects the
actual branch without entering the list of polynomial equations. -/
noncomputable section
namespace Circle5.Plane
def side (a b o : XY) : ℝ := (b 0 - a 0)*(2*o 1-a 1-b 1) - (b 1 - a 1)*(2*o 0-a 0-b 0)
def size (a b : XY) := d2 a b * (4 - d2 a b)
def unitPair (a b o : XY) := d2 a o = 1 ∧ d2 b o = 1
def perp (a b : XY) : XY := ![a 1-b 1,b 0-a 0]
def midpointLift (a b : XY) (t : ℝ) : XY :=
  fun i => (a i + b i + t*perp a b i)/2
def intersection (s : ℝ) (a b : XY) :=
  midpointLift a b (s * Real.sqrt (size a b) / d2 a b)

theorem orth {a b o : XY} (h : unitPair a b o) :
    (b 0-a 0)*(2*o 0-a 0-b 0) + (b 1-a 1)*(2*o 1-a 1-b 1) = 0 := by
  simp only [unitPair,d2,norm2,Pi.sub_apply] at h
  linarith only [h.1,h.2]

theorem side_sq {a b o : XY} (h : unitPair a b o) :
    side a b o ^ 2 = size a b := by
  have e := orth h
  have t : (2*o 0-a 0-b 0)^2+(2*o 1-a 1-b 1)^2 = 4 - d2 a b := by
    simp only [unitPair,d2,norm2,Pi.sub_apply] at h ⊢
    linarith only [h.1,h.2]
  unfold size
  rw [← t]
  simp only [side,d2,norm2,Pi.sub_apply]
  linear_combination -congrArg (fun z : ℝ => z^2) e

theorem recover_side {a b o : XY} (h : unitPair a b o) (n : d2 a b ≠ 0) :
    midpointLift a b (side a b o / d2 a b) = o := by
  have e := orth h
  funext i
  unfold midpointLift
  field_simp
  fin_cases i <;> simp [side,perp,d2,norm2]
  · linear_combination -(b 0 - a 0) * e
  · linear_combination -(b 1 - a 1) * e

theorem valid {a b : XY} {t : ℝ} (e : t^2 * d2 a b = 4 - d2 a b) :
    unitPair a b (midpointLift a b t) := by
  simp [unitPair,midpointLift,perp,d2,norm2] at e ⊢
  constructor <;> linear_combination e / 4

theorem good_intersection {a b : XY} (h : 0 < size a b) {s : ℝ} (hs : s^2 = 1) :
    unitPair a b (intersection s a b) := by
  have n : d2 a b ≠ 0 := (mul_ne_zero_iff.mp (ne_of_gt h)).1
  apply valid
  rw [div_pow,mul_pow,hs,Real.sq_sqrt h.le,one_mul]
  unfold size
  field_simp

theorem unique_intersection {a b o : XY} {s : ℝ} (hs : s^2 = 1)
    (pos : 0 < s * side a b o) (hit : unitPair a b o) : intersection s a b = o := by
  have e : Real.sqrt (size a b) = s * side a b o := by
    have h : (s * side a b o)^2 = size a b := by rw [mul_pow,hs,one_mul,side_sq hit]
    rw [← h,Real.sqrt_sq pos.le]
  have n : d2 a b ≠ 0 := by
    have nz := (mul_ne_zero_iff.mp pos.ne').2
    exact (mul_ne_zero_iff.mp (show size a b ≠ 0 by rw [←side_sq hit]; positivity)).1
  rw [intersection,e,←mul_assoc,←sq,hs,one_mul,recover_side hit n]

theorem choose_branch {a b o : XY} (hit : unitPair a b o) (ne : d2 a b ≠ 0) (off : d2 a b ≠ 4) :
    0 < size a b ∧ ∃ s : ℝ, s^2 = 1 ∧ 0 < s * side a b o := by
  have h : size a b ≠ 0 := mul_ne_zero ne (sub_ne_zero.mpr off.symm)
  rw [←side_sq hit] at h
  have ns : side a b o ≠ 0 := by intro u; rw [u] at h; norm_num at h
  refine ⟨by rw [←side_sq hit]; positivity,?_⟩
  rcases lt_or_gt_of_ne ns with n|p
  · exact ⟨-1,by norm_num,by linarith⟩
  · exact ⟨1,by norm_num,by simpa using p⟩
#print axioms recover_side
#print axioms good_intersection
#print axioms unique_intersection
#print axioms choose_branch
end Circle5.Plane

end
end
/- End of TwoUnit5 -/

/- Start of Coset5 -/
section

/-! A finite coset forces orthogonality on disjoint differences. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
variable {ι : Type*} [Fintype ι]
def entry (H : Mat) (z : ℂ) := square (H 0 1 - z*H 1 1)
def cost (R : ι → Mat) (z : ℂ) := ∑ i, entry (R i) z
def mid (z w : ℂ) := (z+w)/2
def Realizes (R : ι → Mat) (N : Mat) (z : ℂ) : Prop :=
  ∃ M : Mat, M 1 0 = 1 ∧ M 1 1 = -z ∧ ∃ σ : Equiv.Perm ι,
    ∀ i, M * R i = N * R (σ i)

theorem same_cost {R : ι → Mat} {N : Mat} {z : ℂ} (h : Realizes R N z) :
    cost R z = ∑ i, square ((N * R i) 1 1) := by
  obtain ⟨M,one,b,σ,e⟩ := h
  unfold cost
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [← e,Matrix.mul_apply,Fin.sum_univ_two,one,b]
  simp only [entry,one_mul,neg_mul,sub_eq_add_neg]

set_option maxHeartbeats 800000
theorem mixed (G : Mat) (x y a b : ℂ) :
    entry G (mid x a) + entry G (mid y b) -
    entry G (mid x b) - entry G (mid y a) =
    square (G 1 1)*(dot (x-y) (a-b)/2) := by
  simp only [entry,mid,square,dot,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
  ring

theorem orthogonal {R : ι → Mat} {N : Mat} (one : ∃ i, R i = 1)
    {x y a b : ℂ} (xa : Realizes R N (mid x a)) (yb : Realizes R N (mid y b))
    (xb : Realizes R N (mid x b)) (ya : Realizes R N (mid y a)) :
    dot (x-y) (a-b) = 0 := by
  have c : 0 < ∑ i, square (R i 1 1) := by
    apply sum_pos'
    · intro i _
      unfold square dot
      nlinarith [sq_nonneg (R i 1 1).re,sq_nonneg (R i 1 1).im]
    · obtain ⟨i,f⟩ := one
      exact ⟨i,mem_univ _,sqpos (by rw [f,Matrix.one_apply]; simp)⟩
  have eq : (∑ i, square (R i 1 1)) * (dot (x-y) (a-b)/2) = 0 := by
    rw [sum_mul]
    simp_rw [← mixed, sum_sub_distrib, sum_add_distrib]
    change cost R (mid x a)+cost R (mid y b)-cost R (mid x b)-cost R (mid y a)=0
    rw [same_cost xa,same_cost yb,same_cost xb,same_cost ya]
    ring
  linarith only [(mul_eq_zero.mp eq).resolve_left c.ne']
#print axioms orthogonal
end Trace5

end
end
/- End of Coset5 -/

/- Start of FiniteDraw104 -/
section


/-!
# Independent draws and finite averages

On a finite set of outcomes the mass function suffices. Sites within
one realization need not be independent. The two draws are independent.
-/

namespace Query104
open Finset
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable {Ω Φ V : Type*} [Fintype Ω] [Fintype Φ] [Fintype V]
variable (P : Law Ω) (Q : Law Φ)

def Law.avg (f : Ω → ℝ) := ∑ ω, P.p ω * f ω
def Law.pair : Law (Ω × Φ) where
  p x := P.p x.1 * Q.p x.2
  pos x := mul_nonneg (P.pos _) (Q.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, Q.total, mul_one, P.total]

theorem Law.le {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (P.pos _)

@[simp] theorem Law.const (a : ℝ) : P.avg (fun _ => a) = a := by
  simp [avg, ← sum_mul, P.total]

theorem Law.nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ P.avg f := sum_nonneg fun _ _ => mul_nonneg (P.pos _) (h _)

theorem Law.add (f g : Ω → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem Law.scale (a : ℝ) (f : Ω → ℝ) :
    P.avg (fun x => a * f x) = a * P.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem Law.sum_avg {I : Type*} [Fintype I] (f : I → Ω → ℝ) :
    P.avg (fun x => ∑ i, f i x) = ∑ i, P.avg (f i) := by
  simp_rw [avg, mul_sum]
  exact sum_comm

theorem Law.indep (f : Ω → ℝ) (g : Φ → ℝ) :
    (P.pair Q).avg (fun x => f x.1 * g x.2) = P.avg f * Q.avg g := by
  unfold avg
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [pair]; ring

variable {δ : ℝ} (T : Transition V V V δ)

theorem Law.through (v : V) (f : V → V → Ω → ℝ) :
    P.avg (fun x => mean T v (fun i j => f i j x)) =
    mean T v (fun i j => P.avg (f i j)) := by
  unfold mean
  rw [sum_avg]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_avg]
  exact sum_congr rfl fun j _ => P.scale _ _

def raw (X : V → Ω → ℝ) (Y : V → Φ → ℝ) (v : V) (x : Ω × Φ) :=
  mean T v fun i j => X i x.1 * Y j x.2

def moment (X : V → Ω → ℝ) (i j : V) :=
  P.avg (fun x => X i x * X j x)

theorem avg_raw (X : V → Ω → ℝ) (Y : V → Φ → ℝ) (v : V) :
    (P.pair Q).avg (raw T X Y v) =
    mean T v (fun i j => P.avg (X i) * Q.avg (Y j)) := by
  unfold raw
  rw [Law.through]
  simp_rw [Law.indep]

lemma mean_pair (v w : V) (F G : V → V → ℝ) :
    mean T v F * mean T w G =
      mean T v (fun i j => mean T w fun k l => F i j * G k l) := by
  simp_rw [scale T]
  rw [mul_comm, ← scale]
  unfold mean
  simp_rw [mul_comm (∑ i, ∑ j, T.K w i j * G i j)]

theorem moment_raw (X : V → Ω → ℝ) (Y : V → Φ → ℝ) (v w : V) :
    moment (P.pair Q) (raw T X Y) v w =
    combine T (moment P X) (moment Q Y) v w := by
  unfold moment raw combine
  simp_rw [mean_pair, Law.through]
  congr 1
  funext i j
  congr 1
  funext k l
  rw [← P.indep Q (fun x => X i x * X k x) (fun y => Y j y * Y l y)]
  congr 1
  funext x
  ring

#print axioms avg_raw
#print axioms moment_raw
end
end Query104

end
/- End of FiniteDraw104 -/

/- Start of Ticket5 -/
section

/-! Finite version of the disk transfers from K0TraceTests104 (soyo174-aku).
No filter, choice of subsequent layers or nonlinear window is required. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial
open Filter


open Erdos104.Sandwich

namespace FiniteTrace
variable (b : FiniteTrace sl γ τ)
abbrev disk (right : Bool) (u : ℝ) (z : b.b.base.K) :=
  near b.b right b.x (u*b.h) z

theorem disks {t : Ticket} (ok : Answer b.b b.r b.D t b.x b.h)
    (d : Bool) (z : b.b.base.K) :
    let C := b.disk d (if d then t.u else t.a) z
    let B := C ∘ b.r.p
    let Q := C ∘ b.r.q
    let R := C ∘ b.r.u
    |b.μ.mass B - b.μ.mass Q| ≤ 2*t.η ∧
    |b.μ.mass B - b.μ.mass R| ≤ 2*t.η ∧
    |b.μ.mass Q - b.μ.mass R| ≤ 2*t.η ∧
    classCost b.μ (firstTest b.r) B (b.μ.mass B) (2*t.η) ∧
    classCost b.μ (secondTest b.r) Q (b.μ.mass Q) (2*t.η) ∧
    classCost b.μ (thirdTest b.r) R (b.μ.mass R) (2*t.η) := by
  have g : Good b.b b.r b.D d b.x ((if d then t.u else t.a)*b.h) t.η := by
    cases d
    · exact ok.first
    · exact ok.second
  obtain ⟨_,a,c,f⟩ := g z
  exact ⟨Final.drift a c b.allP b.allQ,Final.drift a f b.allP b.allR,
    Final.drift c f b.allQ b.allR,a.center b.allP,c.center b.allQ,f.center b.allR⟩

theorem domination
    (f g : ↥b.A → ↥b.V)
    (p : Roster.Role b.V b.s (fun e => (f e).val))
    (q : Roster.Role b.V b.s (fun e => (g e).val))
    (sep : ∀ i j, (f i).val ≠ (g j).val)
    (z : ↥b.V × ↥b.V) :
    (pushed b.μ (fun e => (f e,g e))).wt z ≤
      (1/γ^2) * (independent (pushed b.μ f) (pushed b.μ g)).wt z :=
  Final.atoms (f:=f) (g:=g) b.D p q sep z

#print axioms disks
#print axioms domination
end FiniteTrace
end Dial
end
end Erdos104C4.Bridge

end
/- End of Ticket5 -/

/- Start of LocalFee5 -/
section

/-! Local tariff for the single chosen panel, adapting the payment
calculation of SignedTariff104 (soyo174-aku) to a prescribed threshold. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section


open UnitCircleNetwork.Spectral Erdos104Greedy Erdos104C4.Bridge
private theorem local_pay {b W ε γ n m S x:ℝ} (hb:1<b) (w:0<W) (e:0<ε) (p:0<S)
    (huge:9*W≤b*(ε*γ)) (mass:γ*n^2≤3*m)
    (test:(W*S)⁻¹*x ≤ 3*n^2/b) : x≤ε*S*m := by
  have b₀:=zero_lt_one.trans hb
  have l:= (inv_mul_le_iff₀ (mul_pos w p)).mp test
  refine l.trans ?_
  rw [←mul_div_assoc]
  apply (div_le_iff₀ b₀).mpr
  have i:=mul_le_mul_of_nonneg_right huge (mul_nonneg p.le (sq_nonneg n))
  have j:=mul_le_mul_of_nonneg_left mass (show 0≤b*ε*S by positivity)
  linarith only [i,j]


variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}


set_option maxHeartbeats 1800000 in
theorem local_signal [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {l:Seats V A s H} {M:Finset ℕ} {g p:ℕ}
    (B:Panel sl P C l γ τ M g p) (D:Design A s V γ)
    {t b width:ℝ} {K:ℕ} (ht:0<t) (hb:1<b) (hw:0<W) (pe:0<ε)
    (mul:9*W≤b*(ε*γ)) (nK:K≤V.card)
    (use:LocalRead B (t*W/(6*b)) width)
    (nN:2*b*(2*((width+W)/W))≤(V.card:ℝ)*t)
    (pay:∀ {X Y Z I J α β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq β]
      {H:X→Y→Z→Prop} {T:Chords.Realization ℂ H}
      (U:Finset α), Table T sl U.card → K≤U.card →
      ∀ (L:Finset X) (P:Finset Y) (Q:Finset Z) (x:X→α), (∀i∈L,x i∈U) →
      Set.InjOn x (L:Set X) →
      ∀ (w:I→ℝ) (a c:I→α→β) (lengths:α→ℝ),
      (∀i∈U,‖feature w a c i‖^2≤2*((width+W)/W)) →
      (∀i∈U,∀j∈U,i≠j→0≤defect (feature w a c) lengths i j) →
      (∑i∈U,∑j∈U,|defect (feature w a c) lengths i j|)≤t*(U.card:ℝ)^2/b →
      ∀ (q:ℝ), 0≤q → (Fintype.card J:ℝ)*q≤1 →
      ∀ (z:J→I), Function.Injective z → (∀j,w (z j)=q) →
      ∀ (y:J→β) (g:J→Y→ℝ) (h:J→Z→ℝ),
      (∀j i,(g j i)^2≤1) → (∀j i,(h j i)^2≤1) →
      (∑j:J,q*|sample L P Q H (fun t i=>probe U (a (z t)) (y t) (x i)) g h j|) ≤
        3*(U.card:ℝ)^2/b)
    (L:Finset B.base.Site) (span:(L.card:ℝ)≤W*B.base.S)
    (a:B.base.Site→α⊕E→Frame.Name V) (ok:Channel B.base a) :
    Signal B.base sl L a (ε*B.base.S*A.card) := by
  let R:=2*((width+W)/W)
  have note (S d:ℝ) (p:0<S) (h:d≤(t*W/(6*b))*(V.card:ℝ)^2*S) :
      3*((W*S)⁻¹*d)+V.card*R≤t*(V.card:ℝ)^2/b := by
    have b₀:=zero_lt_one.trans hb
    have g : 2*b*R≤(V.card:ℝ)*t:=nN
    have one:(W*S)⁻¹*d ≤ t*(V.card:ℝ)^2/(6*b):=by
      rw [inv_mul_le_iff₀ (mul_pos hw p)]
      exact h.trans_eq (by ring)
    have two:(V.card:ℝ)*R≤t*(V.card:ℝ)^2/(2*b):=by
      rw [le_div_iff₀ (by positivity : 0<2*b)]
      linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) V.card)]
    calc
      _ ≤ 3*(t*(V.card:ℝ)^2/(6*b))+t*(V.card:ℝ)^2/(2*b) := by gcongr
      _ = _ := by ring
  obtain ⟨T,lo,hi,w,inc⟩:=enlarge B.base L
  obtain ⟨c,key,wd,db⟩:=use w
  let cut:=merge L c
  let I:=cells T lo hi
  have s₀:=B.base.pos
  let q:=(W*B.base.S)⁻¹
  have pq:0≤q:=by unfold q;positivity
  have rad : 2*(q*∑t∈I,keep cut t)≤R:=by
    have h:∑t∈I,keep cut t≤(width+W)*B.base.S:=by
      refine (add_width c inc).trans ?_
      rw [add_mul]
      exact add_le_add wd span
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h pq)
      (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    unfold q R
    field_simp
  have cost:=note B.base.S _ s₀ ((shrink B.base L I c key).trans db)
  have large:1<(V.card:ℝ):=D.large.trans_le (by
    simpa using mul_le_mul_of_nonneg_right B.small (Nat.cast_nonneg (α:=ℝ) V.card))
  have many:2≤V.card:=by
    have h:1<V.card:=by exact_mod_cast large
    omega
  obtain ⟨y,m,uv,nv,fee⟩:=bank w many cut key a ok pq rad cost
  let idx:L→I:=fun j=>⟨j,inc j.property⟩
  have inject:Function.Injective idx:=fun _ _ e=>Subtype.ext (congrArg (fun k : ↥I => k.val) e)
  have ticks (j:L) : q*keep cut (idx j).val=q := by
    change q*keep (merge L c) j.val=q
    rw [marked c j.val j.property,mul_one]
  have amount:(Fintype.card L:ℝ)*q≤1:=by
    rw [Fintype.card_coe,show q=(W*B.base.S)⁻¹ from rfl,mul_comm,inv_mul_le_one₀ (mul_pos hw s₀)]
    exact span
  intro X' Y' Z' _ _ _ H' J table x mem inj label g' h hg hh
  let : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  have out:=pay V table nK univ univ univ x (fun i _=>mem i) inj.injOn
    (fun t:I=>q*keep cut t) (fun (t:I) i=>a t (.inl i)) y m uv nv fee
    q pq amount idx inject ticks (fun t:L=>label t) (fun t:L=>g' t) (fun t:L=>h t)
    (fun _ _=>hg _ _) (fun _ _=>hh _ _)
  apply local_pay hb hw pe s₀ mul B.mass
  rw [mul_sum,←sum_coe_sort L]
  exact out

#print axioms local_signal
end
end Erdos104.Anchor.G2

end
/- End of LocalFee5 -/

/- Start of SheetOne5 -/
section


/-! Apply one tail directly to the common midpoint mesh. Based on
D2Bank104 and D2Schedule104 by soyo174-aku. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104.Sampling.Sweep Erdos104.D6

namespace SingleLayer
open Erdos104.D6.Single
def linear {P : Type} (r : Layers P) : Layers P where
  raw := r.raw
  d := r.d
  e i q := adj (r.d i q) (r.e i q)
  positive := r.positive
  stable i hi j hj x h p := by
    obtain ⟨u,v⟩ := r.stable i hi j hj x h p
    exact ⟨u,congrArg₂ adj u v⟩

variable (b : Panel sl U O l γ τ M g p) {S : Finset (Spot b.base.K)}
theorem length_one {T : Task} {a β : ℝ}
    (tail : rareAt sl γ τ T β (c/32)) (cut : a ≤ β)
    (sep : Separate l) (full : Complete l) (ok : Ready T M g p V.card)
    (inc : book b ⊆ S) (fat : c*b.base.S ≤ room b S)
    (z : Stage (Spot b.base.K)) :
    let r := linear ((sheet b (7/8) S).stage sep (by norm_num) z)
    4*(c*b.base.S/64) ≤ (r.keep a (1/32)).extent := by
  let f := sheet b (7/8) S
  have ht : (0:ℝ) < 7/8 := by norm_num
  let r := f.stage sep ht z
  have d := f.fullD sep ht z inc
  have E := (f.fullE sep ht z inc).trans d.symm
  have ta := tail b sep full ok f.measure a cut
  rw [f.weight] at ta
  have fe : c*b.base.S ≤ Erdos104.D6.total r.all Layers.wt r.dx := by
    rw [d,← room_eq b sep full]
    exact fat
  dsimp only
  rw [Layers.extent]
  refine Erdos104.D6.Single.width (L:=r.all) (w:=Layers.wt) (d:=r.dx) (e:=r.ex) (a:=a) ?_ ?_ ?_ ?_ fe E ?_
  · rintro ⟨p,i⟩ hi
    obtain ⟨a',k⟩ := mem_sigma.mp hi
    exact sub_nonneg.mpr ((f.grid p a').pos i k).le
  · intro i _
    change 0 ≤ density b i.1 (mid i.2)
    rw [density_eq]
    exact (rate_mem ..).1
  · intro i _
    change density b i.1 (mid i.2) ≤ 1
    rw [density_eq]
    exact (rate_mem ..).2
  · intro i _
    exact (rate_mem (actual H) (meters b.base.K) (discAt b) (7/8) i.1 (mid i.2)).1
  · exact ta.trans_eq (by ring)
#print axioms length_one
end SingleLayer
end
end Erdos104C4.Bridge

end
/- End of SheetOne5 -/

/- Start of ProjectionLog104 -/
section


/-! From the projected tails to the logarithmic bound in Appendix A.
The inputs are the initial bound, the scalar recurrence where needed,
and the one lower mass implied by a surviving normalized row. -/
namespace ThreeTerms104

open Real

lemma choice {d : ℝ} (hd : 10 ≤ log d) :
    let q := 1/2 + 1 / log d
    let r := 2 - 4 / log d
    0 < q ∧ q ≤ 3/5 ∧ q ≤ (2:ℝ)^(1-r) ∧ 1 ≤ r ∧ r ≤ 2 := by
  have dl : 0 < log d := by linarith
  have h₁ : 0 < 1 / log d := by positivity
  have h₂ : 1 / log d ≤ 1/10 := by
    rw [div_le_iff₀ dl]
    linarith
  have h₃ : 4 / log d = 4 * (1 / log d) := by ring
  have v : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  dsimp only
  refine ⟨by linarith,by linarith,?_,by linarith,by linarith⟩
  rw [show 1 - (2 - 4 / log d) = 4/log d-1 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have u := Real.add_one_le_exp (log 2 * (4/log d))
  have w := mul_le_mul_of_nonneg_right v h₁.le
  rw [h₃] at u ⊢
  linarith

lemma power_identity {d : ℝ} (hd : 1 < d) :
    (√d) ^ (2 - 4 / log d) = exp (-2) * d := by
  have dp : 0 < d := by linarith
  have hp := Real.log_pos hd
  rw [Real.rpow_def_of_pos (by positivity : 0 < √d), Real.log_sqrt dp.le]
  rw [show log d / 2 * (2 - 4/log d) = -2 + log d by
    field_simp
    ring, Real.exp_add,Real.exp_log dp]

theorem logarithmic_bound {d Z B M : ℝ} {L : ℝ → ℝ} {live : ℝ → Prop}
    (hpos : 1 < d) (hd : 10 ≤ log d) (hB : 1 ≤ B) (hZ : 1 ≤ Z)
    (base : ∀ z : ℝ, 0 ≤ z → z ≤ Z → live z →
      barrier (2 - 4/log d) z ≤ L z)
    (recurrence : ∀ z : ℝ, Z < z → live z → L z < barrier (2 - 4/log d) z →
      ∃ a b δ E : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1-δ ∧
        1/64 ≤ δ*z ∧ δ*z ≤ 1/16 ∧ E + 4 ≤ z/5 ∧ live (a*z) ∧ live (b*z) ∧
        L (a*z) + L (b*z) - E ≤ (1/2 + 1/log d) * L z)
    (survive : live (√d/(3*B))) (row : L (√d/(3*B)) ≤ M) :
    exp (-2) * d ≤ 9 * B^2 * (M + 2) := by
  obtain ⟨hq,hu,hr,h1,h2⟩ := choice hd
  have dp : 0 < d := by linarith
  have bp : 0 < B := by linarith
  let z := √d/(3*B)
  let r := 2 - 4/log d
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : barrier r z ≤ M :=
    (projected_tail hq hu hr h1 h2 hZ base recurrence z hz survive).trans row
  have hk : z^r ≤ M+2 := by unfold barrier at hh; linarith
  have hpow : (3*B)^r ≤ (3*B)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h2
  have mul : √d = 3*B*z := by unfold z; field_simp
  calc
    _ = (√d)^r := (power_identity hpos).symm
    _ = (3*B)^r * z^r := by rw [mul,Real.mul_rpow (by positivity) hz]
    _ ≤ (3*B)^2 * (M+2) := mul_le_mul hpow hk (Real.rpow_nonneg hz r) (by positivity)
    _ = _ := by ring

#print axioms choice
#print axioms power_identity
#print axioms logarithmic_bound
end ThreeTerms104

end
/- End of ProjectionLog104 -/

/- Start of Grid5 -/
section

/-! Restore the rowwise discarded incidences after applying the moment bound. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

def pairs (X : Finset α) (Y : Finset β) (r : α → β → Prop) :=
  (X ×ˢ Y).filter fun t => r t.1 t.2

def wt (r : α → β → Prop) (i : α) (j : β) : ℝ := if r i j then 1 else 0

theorem count (X : Finset α) (Y : Finset β) (r : α → β → Prop) :
    ((pairs X Y r).card:ℝ) = total X Y (wt r) := by
  unfold pairs total wt
  rw [← sum_boole, sum_product, sum_comm]
  
structure Grid (X : Finset α) (Y : Finset β) (w : α → β → Prop)
    (P S : ℝ) where
  retained : α → β → Prop
  high : α → α → Prop
  rows : (X.card:ℝ) ≤ P*S^2
  cols : (Y.card:ℝ) ≤ P*S^2
  deleted : ∀ i ∈ X, ((Y.filter fun j => w i j ∧ ¬ retained i j).card:ℝ) ≤ P*S
  sparse : ∀ i ∈ X, ∀ k ∈ X, ¬ high i k →
    ((Y.filter fun j => retained i j ∧ retained k j).card:ℝ) ≤ P
  dense : ∀ i ∈ X, ∀ j ∈ Y, retained i j →
    ((X.filter fun k => high i k ∧ retained k j).card:ℝ) ≤ P*S

theorem grid_bound {X : Finset α} {Y : Finset β} {w : α → β → Prop}
    (a : 1 ≤ P) (b : 1 ≤ S) (g : Grid X Y w P S) :
    ((pairs X Y w).card:ℝ) ≤ 3*P^2*S^3 := by
  have good : total X Y (wt g.retained) ≤ 2*(P^2*S^3) := by
    apply one_grid X Y _ g.high a b g.rows g.cols
    · intro i hi j hj
      unfold wt
      split <;> norm_num
    · intro i hi k hk nik
      refine le_trans (b := ((Y.filter fun j => g.retained i j ∧ g.retained k j).card:ℝ))
        (le_of_eq ?_) (g.sparse i hi k hk nik)
      rw [← sum_boole]
      refine sum_congr rfl fun j _ => ?_
      by_cases u : g.retained i j <;> simp [wt,u]
    · intro i hi j hj
      by_cases q : g.retained i j
      · have l := g.dense i hi j hj q
        rw [← sum_boole] at l
        rw [show wt g.retained i j = 1 by simp [wt,q], mul_one]
        refine le_trans (le_of_eq ?_) l
        refine sum_congr rfl fun k _ => ?_
        by_cases h : g.high i k <;> simp [wt,h]
      · simp [wt,q]
  have pos : 0 ≤ P := by linarith
  have ps : 0 ≤ S := by linarith
  rw [count]
  have lost : total X Y (wt w) - total X Y (wt g.retained) ≤ P^2*S^3 := by
    calc
      _ = ∑ i ∈ X, ∑ j ∈ Y, (wt w i j - wt g.retained i j) := by
        rw [sum_comm]
        simp only [sum_sub_distrib,total]
      _ ≤ ∑ _i ∈ X, P*S := by
        refine sum_le_sum fun i hi => ?_
        have h := g.deleted i hi
        rw [← sum_boole] at h
        refine le_trans (sum_le_sum fun j _ => ?_) h
        by_cases t : w i j <;> by_cases r : g.retained i j <;> norm_num [wt,t,r]
      _ = (X.card:ℝ)*(P*S) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (P*S^2)*(P*S) := mul_le_mul_of_nonneg_right g.rows (by positivity)
      _ = _ := by ring
  linarith only [good,lost]
#print axioms grid_bound
end Counts5

end
end
/- End of Grid5 -/

/- Start of Merge5 -/
section

/-! Shifting weight preserves the total and removes one vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

variable {s : Finset α} {e : α → α → Prop} {w : α → ℝ} {x y : α}
theorem merge (hx : x ∈ s) (hy : y ∈ s) (he : x ≠ y) (gap : ¬ e y x)
    (h : ∀ i, 0 ≤ w i) (hs : ∀ i j, e i j ↔ e j i)
    (hn : ∀ i, ¬ e i i) (better : deg s e w x ≤ deg s e w y) :
    ∃ v : α → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i ∈ s.erase x, v i) = ∑ i ∈ s, w i ∧
      score s e w ≤ score (s.erase x) e v := by
  let f := more w x (-w x)
  let v := more f y (w x)
  have z : v x = 0 := by simp [v,f,more,he]
  have a : deg s e f y = deg s e w y := by
    apply sum_congr rfl
    intro i _
    by_cases q : i=x
    · simp [q,gap]
    · simp [f,more,q]
  refine ⟨v,?_,?_,?_⟩
  · intro i
    by_cases q : i=x
    · rw [q,z]
    · by_cases l : i=y
      · simp [v,f,more,l,Ne.symm he]
        exact add_nonneg (h _) (h _)
      · simpa [v,f,more,q,l] using h i
  · have d : ∑ i ∈ s.erase x, v i = ∑ i ∈ s, v i := by
      simpa [z] using add_sum_erase s v hx
    rw [d]
    simp only [v,f,more,sum_add_distrib,sum_ite_eq',hx,hy,if_true]
    ring
  · rw [delete_zero hx z]
    change score s e w ≤ score s e (more f y (w x))
    rw [increase hy hs (hn y),a]
    unfold f
    rw [increase hx hs (hn x)]
    nlinarith [mul_le_mul_of_nonneg_left better (h x)]
#print axioms merge
end Trace5

end
end
/- End of Merge5 -/

/- Start of Ladder5 -/
section

/-! The same pruned table throughout five curve-degree updates. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {y : ℝ}
def Ladder (P y : ℝ) (M : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ M i) ∧ M 5 ≤ y^25920 ∧ ∀ i < 5, Update P y (M i) (M (i+1))

theorem five (hp : 2 ≤ P) (hy : 1 ≤ y) {M : ℕ → ℝ} (h : Ladder P y M) :
    M 0 ≤ P^62*y^11880 := by
  obtain ⟨nn,top,u⟩ := h
  have a : M 5 ≤ P^0*y^25920 := by simpa using top
  have b : M 4 ≤ P^2*y^24840 :=
    update_bound (k:=24840) hp hy (u 4 (by decide)) a (nn 5) (by decide) (by decide)
  have c : M 3 ≤ P^6*y^22860 :=
    update_bound (k:=22860) hp hy (u 3 (by decide)) b (nn 4) (by decide) (by decide)
  have d : M 2 ≤ P^14*y^19230 :=
    update_bound (k:=19230) hp hy (u 2 (by decide)) c (nn 3) (by decide) (by decide)
  have e : M 1 ≤ P^30*y^12575 :=
    update_bound (k:=12575) hp hy (u 1 (by decide)) d (nn 2) (by decide) (by decide)
  have f : M 0 ≤ P^62*y^11880 :=
    update_bound (k:=11880) hp hy (u 0 (by decide)) e (nn 1) (by decide) (by decide)
  exact f

theorem budget (hp : 2 ≤ P) (hy : 1 ≤ y) {M : ℕ → ℝ} (h : Ladder P y M) :
    P*M 0 ≤ P^63*y^15552 := by
  have p : 0 ≤ P := by linarith
  calc
    _ ≤ P*(P^62*y^11880) := mul_le_mul_of_nonneg_left (five hp hy h) p
    _ = P^63*y^11880 := by rw [← mul_assoc,← pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (by positivity)
#print axioms five
#print axioms budget
end Counts5

end
end
/- End of Ladder5 -/

/- Start of Original104 -/
section



/-! # Application to the exact original maximum

The two analytic bounds are explicit hypotheses tested separately in the paper.
The last inequality uses integers only. Raising to power 16 avoids any
ambiguity about roots. Quantification over b encodes little o.
-/
open Erdos104
namespace Rate104

theorem conditional_rate_104 {F : ℕ → ℕ} {C : ℕ}
    (hc : 1 ≤ C) (tr : Transfer maxUnitCircleCount F C)
    (win : WindowBound F 15 8) :
    ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.log 2 (Nat.log 2 n) * (b * maxUnitCircleCount n)^16 < (n^2)^16 :=
  rate_with_exponent hc tr win

#print axioms conditional_rate_104
end Rate104

end
/- End of Original104 -/

/- Start of Sharp104 -/
section



/-! # Preserving the leading exponent
The analytic inputs are separate hypotheses. We use integer base-two logs.
The last theorem instantiates the original maximum and takes no rounding limits.
-/

namespace Rate104

def stepCost (A C p q d : ℕ) :=
  2*C*((A+1)*(1000000*d)^p*(Nat.log 2 (1000000*d)+1)^q)

theorem lower_stepCost {A C p q d : ℕ} (hc : 1 ≤ C) (hp : 1 ≤ p) :
    d ≤ stepCost A C p q d := by
  unfold stepCost
  exact calc
    d ≤ 1000000*d := by omega
    _ ≤ (1000000*d)^p := Nat.le_self_pow (by omega) _
    _ ≤ (A+1)*(1000000*d)^p := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (A+1)*(1000000*d)^p*(Nat.log 2 (1000000*d)+1)^q :=
      Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem at_stepCost {U F : ℕ → ℕ} {p q C A n d : ℕ}
    (hc : 1 ≤ C) (hp : 1 ≤ p) (tr : Transfer U F C)
    (win : ∀ x m : ℕ, 2 ≤ x → 2^(A*x^p*(Nat.log 2 x+1)^q) ≤ m → x*F m ≤ m^2)
    (hd : 2 ≤ d) (hn : tower 2 1 ≤ n)
    (lo : stepCost A C p q d ≤ logs 2 n) :
    d*U n < n^2 := by
  let t := (A+1)*(1000000*d)^p*(Nat.log 2 (1000000*d)+1)^q
  let k := 2^t
  have ft : 1000000*d ≤ t := by
    unfold t
    exact (Nat.le_self_pow (show p ≠ 0 by omega) _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos A)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have fee : 1000000*d ≤ k := ft.trans Nat.lt_two_pow_self.le
  have tp : 1 ≤ t := by omega
  have ht : 2^((2*k)^C) ≤ n := by
    have h : (t+1)*C ≤ logs 2 n := le_trans (by
      change (t+1)*C ≤ 2*C*t
      nlinarith) lo
    have p' : (2*k)^C = 2^((t+1)*C) := by
      unfold k
      rw [pow_mul (2:ℕ) (t+1) C, pow_succ 2 t, mul_comm (2:ℕ) (2^t)]
    rw [p']
    exact le_trans (monotone_tower 2 h) (round_down hn)
  have uf : 1000000*d*F (2*k) ≤ (2*k)^2 := by
    apply win _ _ (by omega)
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ A)))) (show k ≤ 2*k by omega)
  have dp' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have np' : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) ht)
  have r := scalar dp' np'
    (by exact_mod_cast fee : 1000000*(d:ℝ) ≤ (k:ℝ))
    (by exact_mod_cast uf : 1000000*(d:ℝ)*(F (2*k):ℝ) ≤ (2*(k:ℝ))^2)
    (tr k d n hd fee ht)
  exact_mod_cast r

theorem nearest_step {A C p q L : ℕ} (hc : 1 ≤ C) (hp : 1 ≤ p)
    (h : stepCost A C p q 2 ≤ L) :
    ∃ d : ℕ, 2 ≤ d ∧ stepCost A C p q d ≤ L ∧ L < stepCost A C p q (d+1) := by
  have u : ∃ i : ℕ, 2 ≤ i ∧ L < stepCost A C p q i :=
    ⟨L+2,by omega,lt_of_lt_of_le (by omega) (lower_stepCost hc hp)⟩
  let i := Nat.find u
  have a : 2 ≤ i ∧ L < stepCost A C p q i := Nat.find_spec u
  have hi : 2 < i := by
    have h' : i ≠ 2 := by
      intro e
      have u' := a.2
      rw [e] at u'
      omega
    omega
  refine ⟨i-1, by omega, le_of_not_gt ?_, ?_⟩
  · exact fun h' => Nat.find_min u (show i-1 < i by omega) ⟨by omega, h'⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2

theorem sharp_rate {U F : ℕ → ℕ} {p q C : ℕ}
    (hc : 1 ≤ C) (hp : 1 ≤ p) (tr : Transfer U F C) (win : WindowBound F p q) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      logs 2 n*(U n)^p ≤ K*(logs 3 n + 1)^q*(n^2)^p := by
  obtain ⟨A,w⟩ := win
  let K := 2*C*(A+1)*2000000^p*22^q
  refine ⟨K,max (tower 2 1) (tower 2 (stepCost A C p q 2)), ?_⟩
  intro n hn
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have a := monotone_logs 2 hn'
  rw [logs_inv] at a
  obtain ⟨d,hd,lo,hi⟩ := nearest_step hc hp a
  have b := at_stepCost hc hp tr w hd hn lo
  have dl := (lower_stepCost hc hp).trans lo
  have logbound : Nat.log 2 (1000000*(d+1))+1 ≤ 22*(logs 3 n+1) := by
    let l := Nat.log 2 (logs 2 n)
    have b₁ : logs 2 n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
    have b₂ : 1000000*(d+1) ≤ 2^(20+(l+1)) := by
      rw [pow_add]
      norm_num
      omega
    have b₃ := Nat.log_mono_right (b:=2) b₂
    rw [Nat.log_pow (by decide : 1 < 2)] at b₃
    change Nat.log 2 (1000000*(d+1))+1 ≤ 22*(l+1)
    omega
  have hi' : logs 2 n ≤ K*(logs 3 n + 1)^q*d^p := by
    refine hi.le.trans ?_
    unfold stepCost
    calc
      _ ≤ 2*C*((A+1)*(2000000*d)^p*(22*(logs 3 n+1))^q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (show 1000000*(d+1) ≤ 2000000*d by omega) _)) (Nat.pow_le_pow_left logbound _))
      _ = _ := by unfold K; simp only [mul_pow]; ac_rfl
  calc
    _ ≤ K*(logs 3 n+1)^q*d^p*(U n)^p := Nat.mul_le_mul_right _ hi'
    _ = K*(logs 3 n+1)^q*(d*U n)^p := by rw [mul_assoc _ (d^p), ← mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _)

open Erdos104

theorem sharp_rate_104 {F : ℕ → ℕ} {C : ℕ}
    (hc : 1 ≤ C) (tr : Transfer maxUnitCircleCount F C)
    (win : WindowBound F 15 8) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      logs 2 n*(maxUnitCircleCount n)^15 ≤ K*(logs 3 n + 1)^8*(n^2)^15 :=
  sharp_rate hc (by decide) tr win

#print axioms sharp_rate_104
end Rate104

end
/- End of Sharp104 -/

/- Start of WindowMass104 -/
section


/-! Sum the four-term bound on a single window. -/

open Finset
noncomputable section
namespace Pitch104

variable {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]

theorem window_total
    (G : ι → ι → Prop) [DecidableRel G] (H : κ → κ → Prop) [DecidableRel H]
    (sym : ∀ i j, G i j → G j i) (irr : ∀ i, ¬G i i)
    (sym' : ∀ i j, H i j → H j i) (irr' : ∀ i, ¬H i i)
    (s : Finset ι) (u : Finset κ) (w : ι → ℝ) (v : κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ u, 0 ≤ v i)
    (cl : ∀ l : Finset ι, l ⊆ s → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → G i j) → l.card ≤ 4)
    (cl' : ∀ l : Finset κ, l ⊆ u → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → H i j) → l.card ≤ 4)
    (t : Finset E) (e : E → ι × ι) (f : E → κ × κ)
    (ex : Set.InjOn e t) (ey : Set.InjOn f t)
    (mx : ∀ i ∈ t, (e i).1 ∈ s ∧ (e i).2 ∈ s ∧ G (e i).1 (e i).2)
    (my : ∀ i ∈ t, (f i).1 ∈ u ∧ (f i).2 ∈ u ∧ H (f i).1 (f i).2)
    (μ : E → ℝ) (r : ℝ)
    (h : ∀ i ∈ t,
       μ i ≤ w (e i).1*w (e i).2*v (f i).1+r ∧
       μ i ≤ w (e i).1*w (e i).2*v (f i).2+r ∧
       μ i ≤ w (e i).1*v (f i).1*v (f i).2+r ∧
       μ i ≤ w (e i).2*v (f i).1*v (f i).2+r) :
    ∑ i ∈ t, μ i ≤ 3/4*((∑ i ∈ s, w i)*(∑ j ∈ u, v j^2) +
                            (∑ j ∈ u, v j)*(∑ i ∈ s, w i^2))/2 + t.card*r := by
  classical
  let X := fun i => Real.sqrt (linkMass (w (e i).1) (w (e i).2))
  let Y := fun i => Real.sqrt (linkMass (v (f i).1) (v (f i).2))
  have a := sum_on_axis G sym irr s w hw cl t e ex mx
  have b := sum_on_axis H sym' irr' u v hv cl' t f ey my
  let W := ∑ i ∈ s, w i
  let V := ∑ i ∈ u, v i
  let P := ∑ i ∈ s, w i^2
  let Q := ∑ i ∈ u, v i^2
  have wp : 0 ≤ W := sum_nonneg hw
  have vp : 0 ≤ V := sum_nonneg hv
  have pp : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg _
  have qp : 0 ≤ Q := sum_nonneg fun i _ => sq_nonneg _
  have sq := (sum_mul_sq_le_sq_mul_sq t X Y).trans
    (mul_le_mul a b (sum_nonneg fun i _ => sq_nonneg _)
       (show 0 ≤ (3:ℝ)/4*W*P by positivity))
  have limit : (∑ i ∈ t, X i*Y i)^2 ≤ (3/4*(W*Q+V*P)/2)^2 := by
    refine sq.trans ?_
    change 3/4*W*P*(3/4*V*Q) ≤ _
    nlinarith only [sq_nonneg (W*Q-V*P)]
  have est : ∑ i ∈ t, X i*Y i ≤ 3/4*(W*Q+V*P)/2 :=
    (sq_le_sq₀ (sum_nonneg fun i _ => by dsimp [X,Y]; positivity) (by positivity)).mp limit
  calc
    _ ≤ ∑ i ∈ t, (X i*Y i + r) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h i hi
      exact four_terms (hw _ (mx i hi).1) (hw _ (mx i hi).2.1)
        (hv _ (my i hi).1) (hv _ (my i hi).2.1) h₁ h₂ h₃ h₄
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add est le_rfl

#print axioms window_total
end Pitch104

end
end
/- End of WindowMass104 -/

/- Start of BallGeometry -/
section


open Set Filter Topology
noncomputable section
namespace Ball104
variable {ι : Type} [Fintype ι]

def cost (c w : ι → ℝ) : ℝ := ∑ i, (w i - c i)^6

theorem continuous_cost : Continuous (Function.uncurry (@cost ι _)) := by
  unfold cost Function.uncurry
  exact continuous_finsetSum _ fun i _ => by fun_prop

theorem cost_nonneg (c w : ι → ℝ) : 0 ≤ cost c w :=
  Finset.sum_nonneg (fun _ _ => by positivity)

@[simp] theorem cost_diag (x : ι → ℝ) : cost x x = 0 := by simp [cost]

theorem cost_ball {c w : ι → ℝ} {δ : ℝ} (hp : 0 ≤ δ) (h : cost c w ≤ δ^6) :
    dist w c ≤ δ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hp]
  intro i
  have hi : (w i - c i)^6 ≤ δ^6 :=
    le_trans (Finset.single_le_sum (f := fun j => (w j - c j)^6)
      (fun _ _ => by positivity) (Finset.mem_univ i)) h
  rw [Pi.sub_apply,Real.norm_eq_abs]
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hp (by decide : (6 : ℕ) ≠ 0)).mp
  rwa [Even.pow_abs (⟨3,rfl⟩ : Even 6)]

set_option maxHeartbeats 380000 in
/-- A nonempty open set of usable centers and radii, even when the
configuration lies on a singular part of the zero set. -/
theorem small_sublevels {x : ι → ℝ} {U : Set (ι → ℝ)} (hu : U ∈ 𝓝 x) :
    ∃ S : Set ((ι → ℝ) × ℝ), IsOpen S ∧ S.Nonempty ∧ ∀ p ∈ S,
      cost p.1 x < p.2 ∧ IsCompact {w | cost p.1 w ≤ p.2} ∧
        {w | cost p.1 w ≤ p.2} ⊆ U := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  have hδ : 0 < ε/2 := half_pos hε
  let R := (ε/2)^6
  have hR : 0 < R := pow_pos hδ _
  let S := {p : (ι → ℝ) × ℝ | dist p.1 x < ε/2 ∧ cost p.1 x < p.2 ∧ p.2 < R}
  have hc : Continuous (fun p : (ι → ℝ) × ℝ => cost p.1 x) :=
    by unfold cost; exact continuous_finsetSum _ fun i _ => by fun_prop
  have hs : IsOpen S := (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
    ((isOpen_lt hc continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  refine ⟨S,hs,⟨(x,R/2),?_⟩,?_⟩
  · exact ⟨by simpa using hδ,by simpa using half_pos hR,half_lt_self hR⟩
  rintro ⟨c,r⟩ ⟨hd,hx,hr⟩
  change dist c x < ε / 2 at hd
  change cost c x < r at hx
  change r < R at hr
  have sub : ∀ w, cost c w ≤ r → dist w c ≤ ε/2 :=
    fun w hw => cost_ball hδ.le (hw.trans hr.le)
  refine ⟨hx,?_,?_⟩
  · have cont : Continuous (fun w => cost c w) :=
      by unfold cost; exact continuous_finsetSum _ fun i _ => by fun_prop
    have cl : IsClosed {w | cost c w ≤ r} := isClosed_le cont (show Continuous (fun _ : ι → ℝ => r) from continuous_const)
    have sub' : {w | cost c w ≤ r} ⊆ Metric.closedBall c (ε/2) :=
      fun w hw => Metric.mem_closedBall.mpr (sub w hw)
    exact (isCompact_closedBall c (ε/2)).of_isClosed_subset cl sub'
  · intro w hw
    apply he
    change dist w x < ε
    apply lt_of_le_of_lt (dist_triangle w c x)
    have hh := add_lt_add_of_le_of_lt (sub w hw) hd
    simpa only [add_halves] using hh

/-- The nonzero locus of a nonzero real polynomial meets every open box.
Allowing all the coordinates to vary is important. -/
theorem poly_meets {g : MvPolynomial ι ℝ} (hg : g ≠ 0)
    {U : Set (ι → ℝ)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, MvPolynomial.eval u g ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
  by_contra! bad
  apply hg
  let J := fun i => Ioo (x i - ε/2) (x i + ε/2)
  apply MvPolynomial.funext_set J (fun i => Set.Ioo_infinite (by linarith))
  intro u hu'
  rw [map_zero]
  apply bad
  apply hb
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (half_pos hε).le]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs,abs_le]
  obtain ⟨ha, hb'⟩ := hu' i (mem_univ i)
  constructor <;> linarith

#print axioms small_sublevels
#print axioms poly_meets
end Ball104

end
end
/- End of BallGeometry -/

/- Start of Offset104 -/
section

/-! Open image from a threshold for an offset maximum. No limit on offsets. -/
open Set Filter Topology
noncomputable section
namespace Minimax104
variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem bridge (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (H : X → Y → ℝ) (hH : Continuous (Function.uncurry H)) (hn : ∀ x y, 0 ≤ H x y)
    {q : ℝ} (hc : IsCompact {x | f x ≤ q})
    {x₀ : X} {y₀ : Y} (h₀ : f x₀ < q) (hz : H x₀ y₀ = 0)
    (K : ℝ → X → Y → ℝ)
    (cont : ∀ L > 0, Continuous (Function.uncurry (K L)))
    (lower : ∀ L > 0, ∀ x y, f x + L * H x y ≤ K L x y)
    (anchor : ∀ L > 0, K L x₀ y₀ < q)
    {d : ℕ} (a : ℕ → Y → ℝ) (ha : ∀ i, Continuous (a i)) (good : a d y₀ ≠ 0)
    (critical : ∀ L > 0, ∀ y x, K L x y = q →
       (∀ w, K L x y ≤ K L w y) →
       ∑ i ∈ Finset.range (d+1), a i y * L ^ i = 0) :
    {y | ∃ w, f w ≤ q ∧ H w y = 0} ∈ 𝓝 y₀ := by
  obtain ⟨ε,hε,h⟩ := Ball104.uniform_leading a ha good
  refine Metric.mem_nhds_iff.mpr ⟨ε,hε,?_⟩
  have ball := (convex_ball y₀ ε).isPreconnected
  have mem : y₀ ∈ Metric.ball y₀ ε := Metric.mem_ball_self hε
  apply Ball104.penalty_zero f hf hf0 H hH hn hc ball mem h₀ hz
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with L hL lp
  have sub : ∀ x y, K L x y ≤ q → x ∈ {z | f z ≤ q} := by
    intro x y hx
    exact (le_add_of_nonneg_right (mul_nonneg lp.le (hn x y))).trans
      ((lower L lp x y).trans hx)
  have drop := Ball104.pass_level (K L) (cont L lp) hc sub ball mem (anchor L lp)
    (fun y hy x e m => hL _ hy (critical L lp _ _ e m))
  intro y hy x eq lo
  obtain ⟨w,hw⟩ := drop y hy
  exact (not_lt_of_ge ((eq.ge.trans (lo w)).trans (lower L lp w y))) hw

#print axioms bridge
end Minimax104

end
end
/- End of Offset104 -/

/- Start of Branch5 -/
section


/-! A branch through either unit neighbor, continuous globally and
smooth near the given input. The cut-off is never used in the equations. -/
open Set Filter Topology
noncomputable section
namespace Circle5.Plane
variable {R : Type} [Fintype R]
variable {A D : (R → ℝ) → EuclideanSpace ℝ (Fin 2)}

def safe (p : ℝ) (a b : XY) := 0 < size a b ∧ p < d2 a b
def branch (s p : ℝ) (a b : XY) : Eu :=
  WithLp.toLp 2 (midpointLift a b (s * Real.sqrt (size a b) / max p (d2 a b)))

theorem branch_eq {p : ℝ} {a b : XY} (s : ℝ) (ok : safe p a b) :
    (branch s p a b).ofLp = intersection s a b := by
  simp [branch,intersection,max_eq_right ok.2.le]

omit [Fintype R] in
theorem continuous_d2 (ha : Continuous A) (hd : Continuous D) :
    Continuous (fun z => d2 (A z).ofLp (D z).ofLp) := by
  simp only [d2,norm2,Pi.sub_apply]; fun_prop

omit [Fintype R] in
theorem safe_open (ha : Continuous A) (hd : Continuous D) (p : ℝ) :
    IsOpen {z | safe p (A z).ofLp (D z).ofLp} := by
  have h := continuous_d2 ha hd
  exact (isOpen_lt continuous_const (h.mul (continuous_const.sub h))).inter
    (isOpen_lt continuous_const h)

omit [Fintype R] in
theorem branch_ct (ha : Continuous A) (hd : Continuous D) (s : ℝ) {p : ℝ} (hp : 0 < p) :
    Continuous (fun z => branch s p (A z).ofLp (D z).ofLp) := by
  have h := continuous_d2 ha hd
  have ct : Continuous (fun z => s * Real.sqrt (size (A z).ofLp (D z).ofLp) /
      max p (d2 (A z).ofLp (D z).ofLp)) :=
    (continuous_const.mul (h.mul (continuous_const.sub h)).sqrt).div
      (continuous_const.max h) (fun _ => ne_of_gt (hp.trans_le (le_max_left _ _)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  refine Continuous.div_const (Continuous.add ?_ (Continuous.mul ct ?_)) 2
  · fun_prop
  · fin_cases i <;> simp [perp] <;> fun_prop

theorem branch_diff {V : Set (Param R)}
    (ha : ContDiffOn ℝ 1 A V) (hd : ContDiffOn ℝ 1 D V)
    (s : ℝ) {p : ℝ} (hp : 0 < p)
    (ok : ∀ z ∈ V, safe p (A z).ofLp (D z).ofLp) :
    ContDiffOn ℝ 1 (fun z => branch s p (A z).ofLp (D z).ofLp) V := by
  have a := contDiffOn_pi.mp (PiLp.contDiff_ofLp.comp_contDiffOn ha)
  have d := contDiffOn_pi.mp (PiLp.contDiff_ofLp.comp_contDiffOn hd)
  have t : ContDiffOn ℝ 1 (fun z => d2 (A z).ofLp (D z).ofLp) V := by
    simp only [d2,norm2,Pi.sub_apply]; fun_prop
  have sq : ContDiffOn ℝ 1 (fun z => Real.sqrt (size (A z).ofLp (D z).ofLp)) V :=
    (t.mul (contDiffOn_const.sub t)).sqrt (fun z hz => (ok z hz).1.ne')
  have coeff := ((contDiffOn_const (c:=s)).mul sq).div t
    (fun z hz => (hp.trans (ok z hz).2).ne')
  have h : ContDiffOn ℝ 1 (fun z => intersection s (A z).ofLp (D z).ofLp) V := by
    apply contDiffOn_pi.mpr
    intro i
    refine ContDiffOn.div_const (((a i).add (d i)).add (coeff.mul ?_)) 2
    fin_cases i <;> simp [perp] <;> fun_prop
  refine (PiLp.contDiff_toLp.comp_contDiffOn h).congr ?_
  intro z hz
  exact congrArg (WithLp.toLp 2) (branch_eq s (ok z hz))

#print axioms branch_ct
#print axioms branch_diff
end Circle5.Plane

end
end
/- End of Branch5 -/

/- Start of Three5 -/
section

/-! Among three distinct unit neighbors of any target, at least two are
neither coincident nor antipodal. -/
namespace Circle5.Plane
theorem antipodal {a b o : XY} (h : unitPair a b o) (bad : d2 a b = 4) :
    ∀ i, b i = 2*o i - a i := by
  have e : (2*o 0-a 0-b 0)^2+(2*o 1-a 1-b 1)^2 = 0 := by
    simp only [unitPair,d2,norm2,Pi.sub_apply] at h bad ⊢
    linarith only [h.1,h.2,bad]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff] at e
  intro i
  fin_cases i
  · exact (sub_eq_zero.mp e.1).symm
  · exact (sub_eq_zero.mp e.2).symm

theorem two_of_three {a b c o : Eu} (bc : b ≠ c)
    (ha : dist a o = 1) (hb : dist b o = 1) (hc : dist c o = 1) :
    dist a b ^ 2 ≠ 4 ∨ dist a c ^ 2 ≠ 4 := by
  by_contra! bad
  have unit (p : Eu) (hp : dist p o = 1) : d2 p.ofLp o.ofLp = 1 := by
    rw [coord,hp,one_pow]
  have first := antipodal (a:=a.ofLp) (b:=b.ofLp) (o:=o.ofLp) ⟨unit a ha,unit b hb⟩
    (by rw [coord,bad.1])
  have second := antipodal (a:=a.ofLp) (b:=c.ofLp) (o:=o.ofLp) ⟨unit a ha,unit c hc⟩
    (by rw [coord,bad.2])
  exact bc (congrArg (WithLp.toLp 2) (funext fun i => (first i).trans (second i).symm))
#print axioms two_of_three
end Circle5.Plane

end
/- End of Three5 -/

/- Start of Affine5 -/
section

/-! A stronger two by three obstruction. The two indices of a row and
the three indices of a column need only be distinct within each side. -/
open Finset
noncomputable section
namespace Trace5
def affine (v u : ℂ) (t : ℝ) : ℂ := u + (t:ℂ)*(v-u)

theorem line {a b u v w : ℂ} (ab : a ≠ b) (uv : v ≠ u)
    (e : dot (v-u) (a-b) = 0) (f : dot (w-u) (a-b) = 0) :
    ∃ t : ℝ, w = affine v u t := by
  have y : 0 < square (a-b) := sqpos (sub_ne_zero.mpr ab)
  have det : (w-u).re*(v-u).im = (w-u).im*(v-u).re := by
    apply (mul_left_cancel₀ y.ne')
    unfold square
    unfold dot at *
    linear_combination ((v-u).im*(a-b).re-(v-u).re*(a-b).im)*f -
      ((w-u).im*(a-b).re-(w-u).re*(a-b).im)*e
  have c : 0 < square (v-u) := sqpos (sub_ne_zero.mpr uv)
  refine ⟨dot (w-u) (v-u)/square (v-u),?_⟩
  apply Complex.ext
  · simp only [affine,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
    rw [← sub_eq_iff_eq_add',← Complex.sub_re,div_mul_eq_mul_div]
    apply (eq_div_iff c.ne').mpr
    unfold square dot
    linear_combination (v-u).im*det
  · simp only [affine,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
    rw [← sub_eq_iff_eq_add',← Complex.sub_im,div_mul_eq_mul_div]
    apply (eq_div_iff c.ne').mpr
    unfold square dot
    linear_combination -(v-u).re*det

theorem entry_curve (G : Mat) (u v a : ℂ) (t : ℝ) :
    entry G (mid (affine v u t) a) - entry G (mid u a) -
    t*(entry G (mid v a) - entry G (mid u a)) =
    square (G 1 1)*(t*(t-1)*square (v-u)/4) := by
  simp only [entry,mid,square,dot,affine,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
#print axioms line
#print axioms entry_curve
end Trace5

end
end
/- End of Affine5 -/

/- Start of NoClique5 -/
section

/-! No five distinct complex labels have every pair midpoint realized by
the bottom row in one finite matrix coset containing a reference matrix. -/
open Finset
noncomputable section
namespace Trace5

theorem exclude {ι : Type*} [Fintype ι] {R : ι → Mat} {N : Mat}
    (one : ∃ i, R i = 1) (z : Fin 5 → ℂ) (distinct : Function.Injective z)
    (fits : ∀ i j : Fin 5, i ≠ j → Realizes R N (mid (z i) (z j))) : False := by
  refine no_five (z 0) (z 1) (z 2) (z 3) (z 4)
    (distinct.ne (by decide)) (distinct.ne (by decide))
    (distinct.ne (by decide)) (distinct.ne (by decide))
    (orthogonal one (fits 2 0 (by decide)) (fits 3 1 (by decide)) (fits 2 1 (by decide)) (fits 3 0 (by decide)))
    (orthogonal one (fits 2 0 (by decide)) (fits 4 1 (by decide)) (fits 2 1 (by decide)) (fits 4 0 (by decide)))
    (orthogonal one (fits 3 0 (by decide)) (fits 4 1 (by decide)) (fits 3 1 (by decide)) (fits 4 0 (by decide)))
    (orthogonal one (fits 2 0 (by decide)) (fits 4 3 (by decide)) (fits 2 3 (by decide)) (fits 4 0 (by decide)))
    (orthogonal one (fits 3 0 (by decide)) (fits 4 2 (by decide)) (fits 3 2 (by decide)) (fits 4 0 (by decide)))

#print axioms exclude
end Trace5

end
end
/- End of NoClique5 -/

/- Start of Clip104 -/
section


/-!
# Cost of clipping large weights and discarding thin supports

All potential witnesses are distinct pairs. The child weights need only
be nonnegative and bounded by the level cutoff.
-/
namespace Query104
open Finset
noncomputable section

variable {Ω Φ V : Type*} [Fintype Ω] [Fintype Φ] [Fintype V]
variable {δ B : ℝ} (T : Transition V V V δ)

def active (v : V) (x y : V → ℝ) :=
  univ.filter fun p : V × V => 0 < T.K v p.1 p.2 * (x p.1 * y p.2)

def update (B : ℝ) (v : V) (x y : V → ℝ) :=
  if 3 ≤ (active T v x y).card then
    min (mean T v fun i j => x i * y j) B
  else 0

lemma mean_pos (v : V) {f : V → V → ℝ} (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ mean T v f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (T.pos _ _ _) (h _ _)

lemma update_spec (v : V) {x y : V → ℝ} (hb : 0 ≤ B)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ update T B v x y ∧ update T B v x y ≤ B ∧
      update T B v x y ≤ mean T v (fun i j => x i * y j) ∧
      (0 < update T B v x y → 3 ≤ (active T v x y).card) := by
  have hm := mean_pos T v (f := fun i j => x i * y j) fun _ _ => mul_nonneg (hx _) (hy _)
  unfold update
  split_ifs with h
  · exact ⟨le_min hm hb, min_le_right _ _, min_le_left _ _, fun _ => h⟩
  · exact ⟨le_rfl, hb, hm, fun h => (lt_irrefl _ h).elim⟩

lemma thin (v : V) {x y : V → ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ B)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ B)
    (h : (active T v x y).card < 3) :
    mean T v (fun i j => x i * y j) ≤ 2*δ*B^2 := by
  let F := fun p : V × V => T.K v p.1 p.2 * (x p.1 * y p.2)
  have hp : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (T.pos _ _ _) (mul_nonneg (hx _).1 (hy _).1)
  have hF : ∀ p, F p ≤ δ * B^2 := by
    rintro ⟨i,j⟩
    have hd : T.K v i j ≤ δ :=
      (single_le_sum (s := univ) (f := T.K v i) (fun k _ => T.pos _ _ _) (mem_univ j)).trans
        (T.left _ _)
    rw [sq]
    exact mul_le_mul hd (mul_le_mul (hx i).2 (hy j).2 (hy j).1 hb)
      (mul_nonneg (hx i).1 (hy j).1) hδ
  calc
    _ = ∑ p, F p := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p ∈ active T v x y, F p := by
      symm
      apply sum_subset (subset_univ _)
      intro p hp' hn
      exact le_antisymm (le_of_not_gt (fun hpos => hn (mem_filter.mpr ⟨hp',hpos⟩))) (hp _)
    _ ≤ ∑ _p ∈ active T v x y, δ * B^2 := sum_le_sum fun p _ => hF p
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (active T v x y).card ≤ 2))
        (by positivity)

lemma one_loss (v : V) {x y : V → ℝ} (hδ : 0 ≤ δ) (hb : 0 < B)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ B) :
    let z := mean T v fun i j => x i*y j
    z ≤ update T B v x y + 2*δ*B^2 + z^2/B := by
  intro z
  unfold update
  split_ifs with h
  · linarith [clip_loss (z := z) hb, show 0 ≤ 2*δ*B^2 by positivity]
  · have hm : z ≤ 2*δ*B^2 := thin T v hδ hb.le hx hy (by omega)
    linarith [show 0 ≤ z^2/B by positivity]

def step (B : ℝ) (X : V → Ω → ℝ) (Y : V → Φ → ℝ) (v : V) (x : Ω × Φ) :=
  update T B v (fun i => X i x.1) (fun j => Y j x.2)

theorem avg_cost (P : Law Ω) (Q : Law Φ) (X : V → Ω → ℝ) (Y : V → Φ → ℝ)
    (hδ : 0 ≤ δ) (hb : 0 < B)
    (hx : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ B) (hy : ∀ j ϕ, 0 ≤ Y j ϕ ∧ Y j ϕ ≤ B)
    (v : V) :
    (P.pair Q).avg (raw T X Y v) ≤ (P.pair Q).avg (step T B X Y v) +
      2*δ*B^2 + moment (P.pair Q) (raw T X Y) v v / B := by
  let Z := raw T X Y v
  calc
    _ ≤ (P.pair Q).avg (fun w => step T B X Y v w + 2*δ*B^2 + B⁻¹ * (Z w * Z w)) := by
      apply Law.le
      intro w
      rw [inv_mul_eq_div, ← sq]
      exact one_loss T v hδ hb (fun i => hx i w.1) (fun j => hy j w.2)
    _ = _ := by
      rw [Law.add, Law.add, Law.const, Law.scale, inv_mul_eq_div]
      rfl

#print axioms avg_cost
#print axioms update_spec
end
end Query104

end
/- End of Clip104 -/

/- Start of Joint5 -/
section

/-! Direct finite two-coordinate error on the same endpoint. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial
open Filter


open Erdos104.Sandwich

namespace FiniteTrace
variable (b : FiniteTrace sl γ τ)
theorem two_axes {t : Ticket} (ok : Answer b.b b.r b.D t b.x b.h)
    (i : ↥b.A → b.α) (endpt : i = b.r.q ∨ i = b.r.u)
    (a d : b.b.base.K) :
    let C := b.disk false t.a a ∘ i
    let E := b.disk true t.u d ∘ i
    |b.μ.mass (fun j => C j ∧ E j) - b.μ.mass C * b.μ.mass E| ≤ t.η := by
  have fine : ¬crossing b.b b.D t i b.x b.h := by
    rcases endpt with rfl|rfl
    · exact ok.q
    · exact ok.u
  unfold crossing at fine
  rw [add_comm (t.a*b.h),add_comm (t.u*b.h)] at fine
  exact le_of_not_gt fun bad => fine ⟨a,d,bad⟩

#print axioms two_axes
end FiniteTrace
end Dial
end
end Erdos104C4.Bridge

end
/- End of Joint5 -/

/- Start of AxesOne5 -/
section


/-! Use three roles on the same table as in soyo174-aku SignedLedger104.lean.
The hypothesis on shape counts M1.sharp is replaced by the displayed local estimate. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready cycleSeats cycle_sep)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}

open UnitCircleNetwork.Spectral Erdos104Greedy Erdos104C4.Bridge
set_option maxHeartbeats 2400000 in
theorem local_axes [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {l:Seats V A s H} {M:Finset ℕ} {g p:ℕ}
    (bP:Panel sl P C l γ τ M g p) (D:Design A s V γ)
    {t b width:ℝ} {K:ℕ} (ht:0<t) (hb:1<b) (hw:0<W) (pe:0<ε)
    (mul:9*W≤b*(ε*γ)) (nK:K≤V.card)
    (use:LocalRead bP (t*W/(6*b)) width)
    (nN:2*b*(2*((width+W)/W))≤(V.card:ℝ)*t)
    (pay:∀ {X Y Z I J α β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq β]
      {H:X→Y→Z→Prop} {T:Chords.Realization ℂ H}
      (U:Finset α), Table T sl U.card → K≤U.card →
      ∀ (L:Finset X) (P:Finset Y) (Q:Finset Z) (x:X→α), (∀i∈L,x i∈U) →
      Set.InjOn x (L:Set X) →
      ∀ (w:I→ℝ) (a c:I→α→β) (lengths:α→ℝ),
      (∀i∈U,‖feature w a c i‖^2≤2*((width+W)/W)) →
      (∀i∈U,∀j∈U,i≠j→0≤defect (feature w a c) lengths i j) →
      (∑i∈U,∑j∈U,|defect (feature w a c) lengths i j|)≤t*(U.card:ℝ)^2/b →
      ∀ (q:ℝ), 0≤q → (Fintype.card J:ℝ)*q≤1 →
      ∀ (z:J→I), Function.Injective z → (∀j,w (z j)=q) →
      ∀ (y:J→β) (g:J→Y→ℝ) (h:J→Z→ℝ),
      (∀j i,(g j i)^2≤1) → (∀j i,(h j i)^2≤1) →
      (∑j:J,q*|sample L P Q H (fun t i=>probe U (a (z t)) (y t) (x i)) g h j|) ≤
        3*(U.card:ℝ)^2/b)
    (r : Roster l) :
    Erdos104C4.Bridge.Dial.Budget bP r D W ε := by
  intro L width right
  let a:=Erdos104C4.Bridge.Dial.axis bP right
  have ok:Channel bP.base a:=by
    cases right
    · exact (both bP.base).1
    exact (both bP.base).2
  have pay : Signal bP.base sl L a (ε*bP.base.S*A.card) := local_signal bP D ht hb hw pe mul nK use nN pay L width a ok
  refine ⟨center V a,⟨envelope r bP.table D.links pay _ (fun _ _ h=>h),?_,?_⟩⟩
  · refine envelope (rotate r) bP.table.rot D.links pay
      (fun _=>Erdos104C4.Bridge.Dial.secondTest r) ?_
    rintro _ e ⟨z,h⟩
    refine ⟨z,fun _=>True,?_⟩
    intro i
    exact (h i).trans ⟨fun hz => ⟨hz,trivial⟩, And.left⟩
  refine envelope (rotate (rotate r)) bP.table.rot.rot D.links pay
    (fun _=>Erdos104C4.Bridge.Dial.thirdTest r) ?_
  rintro _ e ⟨y,h⟩
  refine ⟨fun _=>True,y,?_⟩
  intro i
  exact (h i).trans ⟨fun hy => ⟨trivial,hy⟩, And.right⟩

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.local_axes

end
/- End of AxesOne5 -/

/- Start of SelectOne5 -/
section

/-! A single retained height supporting every paid test. The proof uses
Stage.room and Stage.now, adapting D2Schedule104 of soyo174-aku. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104.Sampling.Sweep Erdos104.D6

namespace SingleLayer
open Erdos104.D6.Single
variable (b : Panel sl U O l γ τ M g p) {S : Finset (Spot b.base.K)}
theorem selected (z : Stage (Spot b.base.K)) {T : Task} {a β : ℝ}
    (tail : rareAt sl γ τ T β (c/32)) (cut : a ≤ β)
    (hc : 0<c) (sep : Separate l) (full : Complete l) (ok : Ready T M g p V.card)
    (inc : book b ⊆ S) (fat : c*b.base.S ≤ room b S)
    {k : ℕ}
    (fixed : z.bD+z.bC ≤ c*b.base.S/64)
    (d2 : Budgeted S z.D2 z.bD) (c4 : Budgeted S z.C4 z.bC)
    (tests : ∀ j<k, Budgeted S (z.tests j) (z.cost j) ∧
      Budgeted S (z.tails j) (z.fees j) ∧
        z.cost j ≤ (1/((k:ℝ)+1))*(c*b.base.S/64))
    (tails : ∑ j∈range k, z.fees j ≤ c*b.base.S/64) (pk : 0<k) :
    ∃ y : Spot b.base.K × ℝ,
      y.1∈S ∧ 0<y.2 ∧ y.2∉z.E y.1 ∧ ¬z.D2 y.1 y.2 ∧ ¬z.C4 y.1 y.2 ∧
      (∀ j<k, ¬z.tests j y.1 y.2 ∧ ¬z.tails j y.1 y.2) ∧
      a ≤ density b y.1 y.2 ∧ a/32 < density b y.1 y.2 - 3/4*shifted b (7/8) y.1 y.2 := by
  let R := linear ((sheet b (7/8) S).stage sep (by norm_num) z)
  have ready : (R.keep a (1/32)).ready (c*b.base.S/64) := by
    have hp := b.base.pos
    exact ⟨by positivity, length_one b tail cut sep full ok inc fat z,fixed,d2,c4⟩
  have good := (R.keep a (1/32)).room (k:=k) ready tests tails
  obtain ⟨y,w⟩ := (R.keep a (1/32)).now good
  have e := (w 0 pk).1
  have t := R.chosen a (1/32) e
  exact ⟨y,e.1,t.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,fun j hj => (w j hj).2,(win _ _ _).mp t.2⟩
#print axioms selected
end SingleLayer
end
end Erdos104C4.Bridge

end
/- End of SelectOne5 -/

/- Start of Groups5 -/
section

/-! Sum over every group, including the smallest groups, with no size cutoff. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {δ : Type*} [DecidableEq γ]
lemma mem_pairs {X : Finset α} {Y : Finset β} {p : α → β → Prop} {v : α × β} :
    v ∈ pairs X Y p ↔ v.1 ∈ X ∧ v.2 ∈ Y ∧ p v.1 v.2 := by
  simp [pairs, and_assoc]
def part (s : Finset δ) (f : δ → γ) (i : γ) := s.filter (fun p => f p = i)

theorem small_loss {bad t p : ℝ} (ht : 0 ≤ t) (h : bad^2 ≤ p^2*t^3) :
    2*bad ≤ t^2 + p^2*t := by
  by_cases z : t = 0
  · rw [z] at h ⊢
    nlinarith [sq_nonneg bad]
  classical
  have d := lt_of_le_of_ne ht (Ne.symm z)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos d)).mp
  nlinarith only [sq_nonneg (bad-t^2),h]

theorem all_groups (s : Finset δ) (f : δ → γ) (ok : δ → δ → Prop)
    {P : ℝ}
    (loss : ∀ i ∈ s.image f,
      let t := part s f i
      ((pairs t t (fun a b => ¬ ok a b)).card:ℝ)^2 ≤ P^2*(t.card:ℝ)^3) :
    let J := pairs s s (fun x y => f x = f y ∧ ok x y)
    (s.card:ℝ)^2 ≤ ((s.image f).card:ℝ)*(2*(J.card:ℝ)+P^2*s.card) := by
  let J := pairs s s (fun x y => f x = f y ∧ ok x y)
  let g := fun i => pairs (part s f i) (part s f i) ok
  have each (i : γ) (hi : i ∈ s.image f) :
      ((part s f i).card:ℝ)^2 ≤ 2*((g i).card:ℝ)+P^2*(part s f i).card := by
    let t := part s f i
    have cnt : ((g i).card:ℝ) + ((pairs t t (fun a b => ¬ ok a b)).card:ℝ)
        = (t.card:ℝ)^2 := by
      have e := card_filter_add_card_filter_not (s := t ×ˢ t)
        (fun x => ok x.1 x.2)
      rw [card_product] at e
      rw [sq]
      norm_cast
      change (pairs t t ok).card + (pairs t t (fun a b => ¬ ok a b)).card = _
      unfold pairs
      convert e using 3
      ext z
      simp
    have q := small_loss (Nat.cast_nonneg t.card) (loss i hi)
    change (t.card:ℝ)^2 ≤ 2*((g i).card:ℝ) + P^2*t.card
    change 2*((pairs t t (fun a b => ¬ ok a b)).card:ℝ) ≤ (t.card:ℝ)^2+P^2*t.card at q
    linarith only [q,cnt]
  have n : ∑ i ∈ s.image f, ((part s f i).card:ℝ) = (s.card:ℝ) := by
    unfold part
    erw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter s (s.image f) f, filter_true_of_mem]
    exact fun x hx => mem_image_of_mem _ hx
  have used : ∑ i ∈ s.image f, ((g i).card:ℝ) ≤ (J.card:ℝ) := by
    have eq (i : γ) : g i = J.filter fun v => f v.1 = i := by
      ext v
      simp only [g,J,part,pairs,mem_filter,mem_product]
      grind
    simp_rw [eq]
    erw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter J (s.image f) (fun v => f v.1)]
    exact_mod_cast card_filter_le J _
  dsimp only
  calc
    _ = (∑ i ∈ s.image f, ((part s f i).card:ℝ))^2 := by rw [n]
    _ ≤ ((s.image f).card:ℝ)*∑ i ∈ s.image f, ((part s f i).card:ℝ)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ ((s.image f).card:ℝ)*∑ i ∈ s.image f, (2*((g i).card:ℝ)+P^2*(part s f i).card) :=
      mul_le_mul_of_nonneg_left (sum_le_sum each) (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,n]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left used (by norm_num)) le_rfl) (by positivity)
#print axioms all_groups
end Counts5

end
end
/- End of Groups5 -/

/- Start of WeightedTrace5 -/
section


/-! Weighted clique bound for a symmetric, irreflexive relation. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

variable {s : Finset α} {e : α → α → Prop} {w : α → ℝ}
def NoFive (s : Finset α) (e : α → α → Prop) : Prop :=
  ∀ z : Fin 5 → α, (∀ i, z i ∈ s) → (∀ i j, i ≠ j → e (z i) (z j)) → False
theorem at_most_four (n : NoFive s e)
    (complete : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i j) : s.card ≤ 4 := by
  by_contra! h
  have a : 5 ≤ Fintype.card ↥s := by rw [Fintype.card_coe]; omega
  let z := fun i : Fin 5 => (Fintype.equivFin ↥s).symm (Fin.castLE a i)
  refine n (fun i => (z i).val) (fun i => (z i).property) ?_
  intro i j ne
  apply complete _ (z i).property _ (z j).property
  intro eq
  have r := (Fintype.equivFin ↥s).symm.injective (show z i = z j from Subtype.ext eq)
  have q := congrArg Fin.val r
  exact ne (Fin.ext q)

theorem clique (h : ∀ i, 0 ≤ w i) (hn : ∀ i, ¬ e i i) (a : s.card ≤ 4) :
    4*score s e w ≤ 3*(∑ i ∈ s, w i)^2 := by
  have d (i : α) (hi : i ∈ s) : deg s e w i + w i ≤ ∑ j ∈ s, w j := by
    calc
      _ = ∑ j ∈ s, ((if e i j then w j else 0)+(if j=i then w i else 0)) := by
        rw [sum_add_distrib,sum_ite_eq',if_pos hi]
        rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases ij : j=i
        · simp [ij,hn]
        · by_cases e' : e i j <;> simp [e',ij,h]
  have u : score s e w + (∑ i ∈ s, (w i)^2) ≤ (∑ i ∈ s, w i)^2 := by
    unfold score
    rw [← sum_add_distrib,sq,sum_mul]
    exact sum_le_sum fun i hi => by
      rw [sq,← mul_add]
      exact mul_le_mul_of_nonneg_left (d i hi) (h _)
  have v : (∑ i ∈ s, w i)^2 ≤ 4*(∑ i ∈ s, (w i)^2) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast a)
      (sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [u,v]

theorem weighted (h : ∀ i, 0 ≤ w i) (hs : ∀ i j, e i j ↔ e j i)
    (hn : ∀ i, ¬ e i i) (n : NoFive s e) :
    4*score s e w ≤ 3*(∑ i ∈ s, w i)^2 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases com : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i j
    · exact clique h hn (at_most_four n com)
    have move {x y : α} (hx : x ∈ s) (hy : y ∈ s) (d : x ≠ y)
        (gap : ¬ e y x) (better : deg s e w x ≤ deg s e w y) :
        4*score s e w ≤ 3*(∑ i ∈ s, w i)^2 := by
      obtain ⟨v,pos,eq,g⟩ := merge hx hy d gap h hs hn better
      have no : NoFive (s.erase x) e :=
        fun z hz => n z (fun i => mem_of_mem_erase (hz i))
      have a := ih (s.erase x) (erase_ssubset hx) pos no
      rw [eq] at a
      exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 4)).trans a
    push Not at com
    obtain ⟨x,hx,y,hy,d,k⟩ := com
    rcases le_total (deg s e w x) (deg s e w y) with l|r
    · exact move hx hy d (mt (hs _ _).mpr k) l
    · exact move hy hx d.symm k r
#print axioms weighted
end Trace5

end
end
/- End of WeightedTrace5 -/

/- Start of Price5 -/
section

/-! Collect all losses and return the exact denominator 8 of ChordPower. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {y : ℝ}
theorem total_loss {P y v w m : ℝ} (hp : 2 ≤ P) (hy : 1 ≤ y)
    (lists : m ≤ w + 6*P*y^38880)
    (trim : w ≤ v + 3*y^25920*y^22680)
    (core : v ≤ 6*(P^63)^3*(y^15552)^3) :
    m ≤ P^193*y^48600 := by
  have h : 1 ≤ P := by linarith
  have b : 0 < y := by linarith
  have a : 0 ≤ P := by linarith
  let T := P^189*y^48600
  have first : v ≤ 6*T := by
    apply core.trans
    unfold T
    rw [← pow_mul,← pow_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hy (by decide)) (by positivity)) (by norm_num)
  have second : 3*y^25920*y^22680 ≤ 3*T := by
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (pow_nonneg b.le 48600) (one_le_pow₀ h)) (by norm_num)
  have third : 6*P*y^38880 ≤ 6*T := by
    rw [mul_assoc]
    unfold T
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul (le_self_pow₀ h (by decide))
      (pow_le_pow_right₀ hy (by decide)) (by positivity) (by positivity)
  have last : 15 ≤ P^4 := by
    exact le_trans (by norm_num : (15:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hp 4)
  calc
    _ ≤ 15*T := by linarith only [first,second,third,lists,trim]
    _ ≤ P^4*T := mul_le_mul_of_nonneg_right last (by unfold T; positivity)
    _ = _ := by unfold T; rw [← mul_assoc,← pow_add]

theorem final_price {C n a r : ℕ} {y : ℝ}
    (scale : (n:ℝ) = y^25920)
    (h : (r:ℝ) ≤ ((C:ℝ)^a)^193*y^48600) :
    r^8*n ≤ (C^(a*193)*n^2)^8 := by
  have d : (r:ℝ)^8*n ≤ ((C:ℝ)^(a*193)*n^2)^8 := by
    calc
      _ ≤ (((C:ℝ)^a)^193*y^48600)^8*n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)
      _ = _ := by
          rw [scale,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_assoc,← pow_add]
          ring
  exact_mod_cast d
#print axioms total_loss
#print axioms final_price
end Counts5

end
end
/- End of Price5 -/

/- Start of Bridge104 -/
section





/-!
# Reduction to explicit geometric statements on the original plane

The finite selection and disjoint-role sweep are due to soyo174-aku (IIS-C-4560).
The new rate is conditional on the three geometric estimates below. In particular,
the test polynomial must be the SAME for deletion and perturbation, on all tables.
-/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

abbrev Test := MvPolynomial (Fin 2) ℂ
abbrev Row (P : Finset ℝ²) := P × P × P

def shape {P : Finset ℝ²} (t : Row P) (i : Fin 2) : ℝ :=
  (dist t.1.val (if i = 0 then t.2.1.val else t.2.2.val)) ^ 2

def passes {P : Finset ℝ²} (G : Test) (t : Row P) : Prop :=
  MvPolynomial.eval (fun i => (shape t i : ℂ)) G ≠ 0

/-- Exactly j selected rows, on at most m physical sites, with disjoint roles,
Latin pair uniqueness, distinct centers and individual shape independence. -/
def Window (m j : ℕ) : Prop :=
  ∃ P : Finset ℝ², P.card ≤ m ∧
    ∃ (H : P → P → P → Prop) (J : Realization ℂ H),
      T4.QE.Table J slice P.card ∧ Actual plane J ∧
      (records H).card = j ∧ ∃ c : P → Fin 3,
        ∀ t ∈ records H, labelled c t ∧ AlgebraicIndependent ℚ (shape t)

def size (m : ℕ) := sSup {j : ℕ | Window m j}

theorem window_le {m j : ℕ} (h : Window m j) : j ≤ m^3 := by
  obtain ⟨P,cp,H,J,_,_,r,_⟩ := h
  rw [←r]
  calc
    _ ≤ Fintype.card (P × P × P) := Finset.card_le_univ _
    _ = P.card^3 := by simp only [Fintype.card_prod, Fintype.card_coe]; ring
    _ ≤ m^3 := Nat.pow_le_pow_left cp _

theorem size_upper {m j : ℕ} (h : Window m j) : j ≤ size m :=
  le_csSup (show BddAbove {j : ℕ | Window m j} from ⟨m^3,fun _ a => window_le a⟩) h

/-- Handwritten §§2–4. Uniform on the original table before localization. -/
def Charge (G : ℕ → Test) (C : ℕ) : Prop :=
  ∀ k x n : ℕ, 2 ≤ x → 1000000*x ≤ k → 2^((2*k)^C) ≤ n →
  ∀ (P : Finset ℝ²), P.card = n →
  ∀ (H : P → P → P → Prop) (J : Realization ℂ H),
    T4.QE.Table J slice n → Actual plane J →
    32*x*((records H).filter (fun t => ¬ passes (G (2*k)) t)).card ≤ n^2

/-- Handwritten §4. The retained rows are assessed only after taking a window.
The new sites need not be identified with the old sites. -/
def Lift (G : ℕ → Test) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
  ∀ U : Finset P, U.card ≤ m → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ passes (G m) t) → Window m w.card

/-- Handwritten §§5–10. This tests all realizations, without a free maximum. -/
def Cost : Prop :=
  ∃ A : ℕ, ∀ x m j : ℕ, 2 ≤ x →
    2^(A*x^15*(Nat.log 2 x + 1)^8) ≤ m → Window m j → x*j ≤ m^2

theorem fromCost (h : Cost) : Rate104.WindowBound size 15 8 := by
  obtain ⟨A,a⟩ := h
  refine ⟨A,?_⟩
  intro x m hx hm
  have hp : 0 < x := by omega
  have b : size m ≤ m^2 / x := by
    unfold size
    apply csSup_le'
    intro j hj
    exact (Nat.le_div_iff_mul_le hp).mpr (by
      rw [Nat.mul_comm]
      exact a x m j hx hm hj)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp b

theorem small_or_window {m k n : ℕ} {P : Finset ℝ²} {H : P → P → P → Prop}
    {G : ℕ → Test} (lift : Lift G) (cp : P.card = n) (J : Realization ℂ H)
    (table : T4.QE.Table J slice n) (act : Actual plane J)
    (s : Finset (Row P)) (sub : ∀ t ∈ s, H t.1 t.2.1 t.2.2 ∧ passes (G (2*k)) t)
    (hk : 0 < k) (hi : k ≤ n) (cm : s.card = m) :
    k*m ≤ 256*n^2 ∨ k^2*m ≤ 7344*size (2*k)*n^2 := by
  subst m
  have bound : s.card ≤ n^2 := by
    let f : Row P → P × P := fun t => (t.1,t.2.1)
    have inj : Set.InjOn f ↑s := by
      rintro ⟨a,b,c⟩ h ⟨a',b',c'⟩ h' e
      change (a,b) = (a',b') at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have eq : c=c' := table.lat.z (sub _ h).1 (sub _ h').1
      rw [eq]
    calc
      _ = (s.image f).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ Fintype.card (P × P) := Finset.card_le_univ _
      _ = n^2 := by simp only [Fintype.card_prod,Fintype.card_coe,cp,sq]
  by_cases sm : s.card = 0
  · left; simp [sm]
  let D := n^2 / s.card + 1
  have dense : n^2 ≤ D*s.card := by
    have dr := Nat.mod_add_div (n^2) s.card
    have lt := Nat.mod_lt (n^2) (Nat.pos_of_ne_zero sm)
    unfold D
    rw [add_mul, one_mul,Nat.mul_comm (n^2/s.card)]
    omega
  have upper : D*s.card ≤ 2*n^2 := by
    unfold D
    rw [add_mul, one_mul]
    have h := Nat.div_mul_le_self (n^2) s.card
    omega
  by_cases lo : 128*D ≤ k
  · right
    obtain ⟨U,cu,w,sw,large,c,ok⟩ := disjoint_cell J act s
      (fun t ht => (sub t ht).1) cp dense hk lo hi
    have fw : w.card ≤ size (2*k) := by
      apply size_upper
      apply lift _ (by omega) P H J (cp.symm ▸ table) act U cu w c
      intro t ht
      obtain ⟨a,b,u,v,r⟩ := ok t ht
      exact ⟨a,b,u,v,r,(sub t (sw ht)).2⟩
    calc
      _ ≤ (3672*D*w.card)*s.card := Nat.mul_le_mul_right _ large
      _ = 3672*w.card*(D*s.card) := by ring
      _ ≤ 3672*size (2*k)*(2*n^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ fw) upper
      _ = _ := by ring
  · left
    calc
      _ ≤ 128*D*s.card := Nat.mul_le_mul_right _ (by omega)
      _ = 128*(D*s.card) := Nat.mul_assoc _ _ _
      _ ≤ 128*(2*n^2) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring

theorem ratios {U f k n d r s : ℕ} (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (H : U ≤ 8*(r+s)) (B : 32*d*r ≤ n^2)
    (L : k*s ≤ 256*n^2 ∨ k^2*s ≤ 7344*f*n^2) :
    (U : ℝ)/(n:ℝ)^2 ≤ 8 * (1/(32*(d:ℝ)) +
        max (256/(k:ℝ)) (29376 * (f:ℝ)/(2*(k:ℝ))^2)) := by
  have hN : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hU : (U:ℝ) ≤ 8*((r:ℝ)+s) := by exact_mod_cast H
  have hB : (r:ℝ)/(n:ℝ)^2 ≤ 1/(32*(d:ℝ)) := by
    rw [div_le_div_iff₀ hN (by positivity), one_mul, mul_comm]
    exact_mod_cast B
  have hS : (s:ℝ)/(n:ℝ)^2 ≤ max (256/(k:ℝ)) (29376*(f:ℝ)/(2*(k:ℝ))^2) := by
    rcases L with a|a
    · apply le_max_of_le_left
      rw [div_le_div_iff₀ hN (by positivity),mul_comm]
      exact_mod_cast a
    · apply le_max_of_le_right
      rw [div_le_div_iff₀ hN (by positivity)]
      have h : (k:ℝ)^2 * s ≤ 7344*(f:ℝ)*(n:ℝ)^2 := by exact_mod_cast a
      linarith
  calc
    _ ≤ 8*((r:ℝ)+s)/(n:ℝ)^2 := div_le_div_of_nonneg_right hU hN.le
    _ = 8*((r:ℝ)/(n:ℝ)^2+(s:ℝ)/(n:ℝ)^2) := by rw [mul_div_assoc,add_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hB hS) (by norm_num)

theorem transfer {G : ℕ → Test} {C : ℕ} (hC : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) :
    Rate104.Transfer maxUnitCircleCount size C := by
  classical
  intro k x n hx hxk hn
  have hk : 0 < k := by omega
  have kn : k ≤ n := by
    have r : 2*k ≤ (2*k)^C := by
      simpa using Nat.pow_le_pow_right (show 0 < 2*k by omega) hC
    exact (show k ≤ (2*k)^C by omega).trans (Nat.lt_two_pow_self.le.trans hn)
  have np : 0 < n := hk.trans_le kn
  obtain ⟨P,cp,best⟩ := maxUnitCircleCount_attained n
  rw [← best]
  by_cases pos : 0 < unitCircleCount P
  · obtain ⟨H,J,tab,act,l,nd,all,_,count⟩ := raw slice plane plane_injective
      plane_real on_sphere np P cp pos
    rw [← records_eq H l nd all] at count
    let s := (records H).filter fun t => passes (G (2*k)) t
    have sub : ∀ t ∈ s, H t.1 t.2.1 t.2.2 ∧ passes (G (2*k)) t := by
      intro t ht
      obtain ⟨hs,good⟩ := Finset.mem_filter.mp ht
      exact ⟨(Finset.mem_filter.mp hs).2,good⟩
    have small := small_or_window lift cp J tab act s sub hk kn rfl
    refine ratios np hk (show 0 < x by omega) ?_ (charge k x n hx hxk hn P cp H J tab act) small
    have add := Finset.card_filter_add_card_filter_not (s:=records H)
      (fun t => passes (G (2*k)) t)
    unfold s
    rw [add_comm,add]
    exact count
  · rw [Nat.eq_zero_of_not_pos pos, Nat.cast_zero,zero_div]
    positivity

/-- The displayed rate for the original unit-circle maximum, raised to 15. -/
theorem geometric_rate {G : ℕ → Test} {C : ℕ} (hC : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (cost : Cost) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n*(maxUnitCircleCount n)^15 ≤
        K*(Rate104.logs 3 n + 1)^8*(n^2)^15 :=
  Rate104.sharp_rate_104 hC (transfer hC charge lift) (fromCost cost)

theorem geometric_little_o {G : ℕ → Test} {C : ℕ} (hC : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (cost : Cost) :
    ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.log 2 (Nat.log 2 n)*(b*maxUnitCircleCount n)^16 < (n^2)^16 :=
  Rate104.conditional_rate_104 hC (transfer hC charge lift) (fromCost cost)

#print axioms small_or_window
#print axioms fromCost
#print axioms transfer
#print axioms geometric_rate
#print axioms geometric_little_o

end Bridge104

end
end
/- End of Bridge104 -/

/- Start of BallCoefficient -/
section

open Set Filter Topology MvPolynomial
noncomputable section
namespace Ball104

variable {σ τ : Type}

theorem plug_degree (p : MvPolynomial σ ℝ) (g : σ → MvPolynomial τ ℝ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂ C g p).totalDegree ≤ p.totalDegree := by
  classical
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum ?_) (le_totalDegree hd)
  intro i _
  calc
    ((g i) ^ d i).totalDegree ≤ d i * (g i).totalDegree := totalDegree_pow ..
    _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = d i := mul_one _

theorem plug_eval (p : MvPolynomial σ ℝ) (g : σ → MvPolynomial τ ℝ) (u : τ → ℝ) :
    eval u (eval₂ C g p) = eval (fun i => eval u (g i)) p := by
  rw [eval_eval₂]
  have idc : (eval u).comp (C : ℝ →+* MvPolynomial τ ℝ) = RingHom.id ℝ := by
    ext r
    simp
  rw [idc, eval₂_id]

/-- First choose one auxiliary specialization witnessing a nonzero polynomial in
the output. At every passing output, auxiliary parameters can then vary in any
nonempty open set. -/
theorem sliced [Fintype σ] {p : MvPolynomial (σ ⊕ τ) ℝ} (hp : p ≠ 0) :
    ∃ g : MvPolynomial τ ℝ, g ≠ 0 ∧ g.totalDegree ≤ p.totalDegree ∧
      ∀ y : τ → ℝ, eval y g ≠ 0 → ∀ S : Set (σ → ℝ), IsOpen S → S.Nonempty →
        ∃ b ∈ S, eval (Sum.elim b y) p ≠ 0 := by
  classical
  have ex : ∃ z : σ ⊕ τ → ℝ, eval z p ≠ 0 := by
    by_contra! bad
    exact hp (MvPolynomial.funext fun z => (bad z).trans (map_zero _).symm)
  obtain ⟨z,hz⟩ := ex
  let b₀ := fun i : σ => z (.inl i)
  let y₀ := fun j : τ => z (.inr j)
  let f : σ ⊕ τ → MvPolynomial τ ℝ := Sum.elim (fun i => C (b₀ i)) X
  have ev (y : τ → ℝ) : eval y (eval₂ C f p) = eval (Sum.elim b₀ y) p := by
    rw [plug_eval]
    congr 2
    funext i
    cases i <;> simp [f]
  refine ⟨eval₂ C f p,?_,plug_degree p f (by rintro (i|i) <;> simp [f]),?_⟩
  · intro h
    have e := ev y₀
    have he : Sum.elim b₀ y₀ = z := by funext i; cases i <;> rfl
    rw [h,map_zero,he] at e
    exact hz e.symm
  intro y hy S hs hn
  rw [ev] at hy
  let h : σ ⊕ τ → MvPolynomial σ ℝ := Sum.elim X (fun j => C (y j))
  have eh (b : σ → ℝ) : eval b (eval₂ C h p) = eval (Sum.elim b y) p := by
    rw [plug_eval]
    congr 2
    funext i
    cases i <;> simp [h]
  have good : eval₂ C h p ≠ 0 := by
    intro hf
    rw [← eh,hf,map_zero] at hy
    exact hy rfl
  obtain ⟨b,hb,hg⟩ := poly_meets good hs hn
  exact ⟨b,hb,by rwa [eh] at hg⟩

/-- View the certificate as a polynomial in the multiplier. The top coefficient
remains a polynomial of bounded degree in all the other parameters. -/
theorem take_leading {p : MvPolynomial (Option σ) ℝ} (hp : p ≠ 0) :
    ∃ d : ℕ, ∃ a : ℕ → MvPolynomial σ ℝ, a d ≠ 0 ∧ (a d).totalDegree ≤ p.totalDegree ∧
      ∀ (z : σ → ℝ) (L : ℝ), eval (fun i => i.elim L z) p =
        ∑ i ∈ Finset.range (d+1), eval z (a i) * L ^ i := by
  let P := optionEquivLeft ℝ σ p
  have hn : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℝ σ).injective).mpr hp
  refine ⟨P.natDegree,P.coeff,Polynomial.leadingCoeff_ne_zero.mpr hn,?_,?_⟩
  · exact totalDegree_coeff_optionEquivLeft_le _ _ p P.natDegree
  · intro z L
    rw [optionEquivLeft_elim_eval]
    have h : (P.map (eval z)).natDegree < P.natDegree+1 :=
      Nat.lt_succ_of_le Polynomial.natDegree_map_le
    change (P.map (eval z)).eval L = _
    rw [Polynomial.eval_eq_sum_range' h]
    simp only [Polynomial.coeff_map]

#print axioms sliced
#print axioms take_leading
end Ball104

end
end
/- End of BallCoefficient -/

/- Start of Rectangle5 -/
section

/-! No two by three product of midpoints occurs in one finite coset. -/
open Finset
noncomputable section
namespace Trace5
theorem no_rectangle {ι : Type*} [Fintype ι] {R : ι → Mat} {N : Mat}
    (one : ∃ i, R i = 1) {a b u v w : ℂ}
    (ab : a ≠ b) (vu : v ≠ u) (wu : w ≠ u) (wv : w ≠ v)
    (ua : Realizes R N (mid u a)) (va : Realizes R N (mid v a)) (wa : Realizes R N (mid w a))
    (ub : Realizes R N (mid u b)) (vb : Realizes R N (mid v b)) (wb : Realizes R N (mid w b)) :
    False := by
  obtain ⟨t,f⟩ := line ab vu (orthogonal one va ub vb ua) (orthogonal one wa ub wb ua)
  have nz : t ≠ 0 := by intro e; simp [affine,e] at f; exact wu f
  have ne : t-1 ≠ 0 := by
    intro h
    have e := sub_eq_zero.mp h
    simp [affine,e] at f
    exact wv f
  have c : 0 < ∑ i, square (R i 1 1) := by
    apply sum_pos'
    · intro i _
      unfold square dot
      nlinarith [sq_nonneg (R i 1 1).re,sq_nonneg (R i 1 1).im]
    · obtain ⟨i,k⟩ := one
      exact ⟨i,mem_univ _,sqpos (by rw [k,Matrix.one_apply]; simp)⟩
  have eq := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => entry_curve (R i) u v a t)
  simp only [← f,sum_sub_distrib,← mul_sum,← sum_mul] at eq
  change cost R (mid w a)-cost R (mid u a)-t*(cost R (mid v a)-cost R (mid u a)) = _ at eq
  rw [same_cost wa,same_cost ua,same_cost va,sub_self,mul_zero,sub_zero] at eq
  exact mul_ne_zero c.ne' (div_ne_zero (mul_ne_zero (mul_ne_zero nz ne)
    (sqpos (sub_ne_zero.mpr vu)).ne') (by norm_num)) eq.symm
#print axioms no_rectangle
end Trace5

end
end
/- End of Rectangle5 -/

/- Start of Good104 -/
section


/-!
# Preservation of all moment bounds at once
-/

namespace Query104
open Finset
noncomputable section
variable {Ω V : Type*} [Fintype Ω] [Fintype V]
variable {δ B H R c L : ℝ} (T : Transition V V V δ)

structure Good (P : Law Ω) (X : V → Ω → ℝ) (B c L H R : ℝ) : Prop where
  bounds : ∀ i x, 0 ≤ X i x ∧ X i x ≤ B
  avg : ∀ i, 1-L ≤ P.avg (X i) ∧ P.avg (X i) ≤ 1
  err : ∃ A : V → V → ℝ, Envelope A H R ∧
    ∀ i j, moment P X i j ≤ c + A i j

lemma Good.mono {P : Law Ω} {X : V → Ω → ℝ}
    (h : Good P X B c L H R) {L' : ℝ} (hl : L ≤ L') :
    Good P X B c L' H R := by
  refine ⟨h.bounds, ?_, h.err⟩
  intro i
  exact ⟨(sub_le_sub_left hl 1).trans (h.avg i).1, (h.avg i).2⟩

lemma Good.mom {P : Law Ω} {X : V → Ω → ℝ}
    (h : Good P X B c L H R) (v : V) :
    P.avg (fun w => (X v w)^2) ≤ c+H := by
  obtain ⟨A,a,m⟩ := h.err
  simp_rw [sq]
  exact (m v v).trans (add_le_add le_rfl (a.entry v v))

theorem Good.prod {P : Law Ω} {X : V → Ω → ℝ} (h : Good P X B c L H R)
    (hδ : 0 ≤ δ) (hb : 0 < B) (hc : 0 ≤ c) (hH : 0 ≤ H) (hR : 0 ≤ R) :
    let c' := c^2 + 2*c*δ*R
    let H' := δ*R*H
    Good (P.pair P) (step T B X X) B c' (2*L + (2*δ*B^2 + (c'+H')/B)) H' (δ*R*R) := by
  intro c' H'
  obtain ⟨A,ha,he⟩ := h.err
  have hA := propagate T hδ hH hR ha ha
  let Z := raw T X X
  let Y := step T B X X
  let Q := P.pair P
  have hs : ∀ v t, (0 ≤ Y v t ∧ Y v t ≤ B) ∧ Y v t ≤ Z v t := by
    intro v t
    obtain ⟨h1,h2,h3,_⟩ := update_spec T v (x := fun i => X i t.1)
      (y := fun j => X j t.2) hb.le (fun i => (h.bounds i _).1) (fun j => (h.bounds j _).1)
    exact ⟨⟨h1,h2⟩,h3⟩
  have pos : ∀ i j, 0 ≤ moment P X i j :=
    fun i j => P.nonneg fun _ => mul_nonneg (h.bounds i _).1 (h.bounds j _).1
  have hm : ∀ v w, moment Q Z v w ≤ c' + combine T A A v w := by
    intro v w
    exact (moment_raw P P T X X v w).trans_le
      (product_step T hδ hc ha ha pos pos he he v w)
  refine ⟨fun v t => (hs v t).1, ?_, combine T A A, hA, ?_⟩
  · intro v
    have hpre : 1 - 2*L ≤ Q.avg (Z v) ∧ Q.avg (Z v) ≤ 1 := by
      dsimp only [Q, Z]
      rw [avg_raw]
      constructor
      · nth_rw 1 [← const T v (1-2*L)]
        refine Query104.mono T v ?_
        intro i j
        nlinarith [(h.avg i).1, (h.avg j).1, mul_nonneg (sub_nonneg.mpr (h.avg i).2)
          (sub_nonneg.mpr (h.avg j).2)]
      · nth_rw 1 [← const T v 1]
        refine Query104.mono T v ?_
        intro i j
        exact (mul_le_mul (h.avg i).2 (h.avg j).2
          (P.nonneg fun _ => (h.bounds j _).1) zero_le_one).trans_eq (one_mul _)
    have hd := (hm v v).trans (add_le_add le_rfl (hA.entry v v))
    have hcost : Q.avg (Z v) ≤ Q.avg (Y v) + 2*δ*B^2 + (c'+H')/B :=
      (avg_cost T P P X X hδ hb h.bounds h.bounds v).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right hd hb.le))
    refine ⟨?_, (Q.le fun i => (hs v i).2).trans hpre.2⟩
    change 1 - _ ≤ Q.avg (Y v)
    linarith [hpre.1]
  · intro v w
    refine le_trans (b := moment Q Z v w) ?_ (hm v w)
    exact Q.le fun x => mul_le_mul (hs v x).2 (hs w x).2 (hs w x).1.1
      ((hs v x).1.1.trans (hs v x).2)

#print axioms Good.prod
end
end Query104

end
/- End of Good104 -/

/- Start of SeatOne5 -/
section


/-! A point giving actual tests and a linear gap at the same height.
Adapted from soyo174-aku D2Seat104 with the one-tail filter. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}

def listFee (c : ℝ) (k : ℕ) : ℝ := (1/((k:ℝ)+1))*(c/64)

set_option maxHeartbeats 2400000 in
theorem single_seat {T : Task} {a β : ℝ}
    (tail : rareAt sl γ τ T β (c/32)) (cut : a ≤ β) (ha : 0 < a)
    (hc : 0<c) (full : Complete l) (allowed : Ready T M g p V.card)
    (inc:book b⊆S) (w:Erdos104.Anchor.Frame.Window b.base S lo hi)
    (fat:c*b.base.S≤room b S) (request:ℕ→Ticket) {k:ℕ} (pk:0<k)
    (pay:∀ j<k, Order b r D S a (listFee c k) (request j)) :
    ∃ (x : Spot b.base.K) (h : ℝ), x ∈ S ∧ 0 < h ∧
      a ≤ density b x h ∧ a/32 < density b x h - 3/4*shifted b (7/8) x h ∧
      (∀ j<k, Answer b r D (request j) x h) ∧
      ∀ j<k, ¬loss b r D (c/64) j x h := by
  have make (j:ℕ) : ∃ f:Spot b.base.K→ℝ→Prop, j<k →
      Budgeted S f (listFee c k*b.base.S) ∧
        ∀ x∈S,∀h:ℝ, 0<h → a≤density b x h → ¬f x h → Answer b r D (request j) x h := by
    by_cases h:j<k
    · obtain ⟨f,v⟩ := collect b r D inc ha (pay j h)
      exact ⟨f,fun _=>v⟩
    exact ⟨fun _ _=>False,fun m=>(h m).elim⟩
  choose f ok using make
  have hp : 0<c/64 := by positivity
  obtain ⟨price,total⟩:=moments b r D w hp
  let z : Stage (Spot b.base.K) :=
    {S:=S, L:=(sheet b (7/8) S).L, grid:=(sheet b (7/8) S).grid,
     E:=fun _=>∅, D2:=fun _ _=>False, C4:=fun _ _=>False,
     bD:=0, bC:=0, tests:=f, tails:=loss b r D (c/64),
     cost:=fun _=>listFee c k*b.base.S, fees:=A0.D4.fee b.base.S (c/64)}
  have u : (∑j∈range k,z.fees j)≤c*b.base.S/64 :=
    (total k).trans_eq (by ring)
  have v (j:ℕ) (hj:j<k) : Budgeted S (z.tests j) (z.cost j) ∧
      Budgeted S (z.tails j) (z.fees j) ∧
        z.cost j≤(1/((k:ℝ)+1))*(c*b.base.S/64) := by
    refine ⟨(ok j hj).1,price j,le_of_eq ?_⟩
    change listFee c k*b.base.S=_
    unfold listFee
    ring
  have fixed : z.bD+z.bC≤c*b.base.S/64 := by
    change (0:ℝ)+0≤_
    have fb := b.base.pos
    rw [zero_add]
    positivity
  obtain ⟨y,hx,ph,_,_,_,check,result,gap⟩ :=
    SingleLayer.selected b z tail cut hc r.sep full allowed inc fat
      fixed (Budgeted.none S) (Budgeted.none S) v u pk
  exact ⟨y.1,y.2,hx,ph,result,gap,
    fun j hj=>(ok j hj).2 y.1 hx y.2 ph result (check j hj).1,
    fun j hj=>(check j hj).2⟩

#print axioms single_seat
end Dial
end
end Erdos104C4.Bridge

end
/- End of SeatOne5 -/

/- Start of Atlas5 -/
section

/-! The ordered pair of triples is determined by its incidence, including
the case of overlapping physical roles. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

abbrev Triple (α : Type*) := α × α × α
def envelope (p : Triple α × Triple α) : (α × α) × (α × α) :=
  ((p.1.1,p.2.1),(p.1.2.1,p.2.2.1))
def origin (p : Triple α) := (p.1,p.2.1)
def label (u v : α → ℕ) (p : Triple α) := (p.2.2,u p.1,v p.2.1)

structure Atlas (t : Finset (Triple α)) (ok : α → α → Prop) (P S : ℝ) where
  u : α → ℕ
  v : α → ℕ
  x : Finset (α × α)
  y : Finset (α × α)
  w : α × α → α × α → Prop
  regular : Grid x y w P S
  groups : ((t.image (label u v)).card:ℝ) ≤ P*S^3
  hit : ∀ a ∈ t, ∀ b ∈ t, label u v a = label u v b → ok a.1 b.1 →
    (a.1,b.1) ∈ x ∧ (a.2.1,b.2.1) ∈ y ∧ w (a.1,b.1) (a.2.1,b.2.1)

theorem assemble {t : Finset (Triple α)} {ok : α → α → Prop}
    (hp : 1 ≤ P) (hs : 1 ≤ S) (l : Set.InjOn (origin (α := α)) (↑t : Set (Triple α)))
    (g : Atlas t ok P S)
    (loss : ∀ i ∈ t.image (label g.u g.v),
      let e := part t (label g.u g.v) i
      ((pairs e e (fun a b => ¬ ok a.1 b.1)).card:ℝ)^2 ≤ P^2*(e.card:ℝ)^3) :
    (t.card:ℝ) ≤ 6*P^3*S^3 := by
  let f := label g.u g.v
  let J := pairs t t (fun a b => f a = f b ∧ ok a.1 b.1)
  let L := pairs g.x g.y g.w
  have le : J.card ≤ L.card := by
    apply card_le_card_of_injOn envelope
    · rintro ⟨a,b⟩ h
      obtain ⟨ta,tb,eq,k⟩ := mem_pairs.mp h
      obtain ⟨r,s,z⟩ := g.hit a ta b tb eq k
      exact mem_pairs.mpr ⟨r,s,z⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ j eq
      obtain ⟨ha,hb,_⟩ := mem_pairs.mp h
      obtain ⟨hc,hd,_⟩ := mem_pairs.mp j
      simp only [envelope,Prod.mk.injEq] at eq
      exact Prod.ext (l ha hc (Prod.ext eq.1.1 eq.2.1))
        (l hb hd (Prod.ext eq.1.2 eq.2.2))
  apply group_total hp hs (Nat.cast_nonneg _) (grid_bound hp hs g.regular)
  have q : (J.card:ℝ) ≤ (L.card:ℝ) := by exact_mod_cast le
  refine (all_groups (P := P) t f (fun a b => ok a.1 b.1) loss).trans ?_
  change ((t.image f).card:ℝ)*(2*(J.card:ℝ)+P^2*t.card) ≤
    (P*S^3)*(2*(L.card:ℝ)+P^2*t.card)
  have z := g.groups
  have m : 0 ≤ P := by linarith
  have n : 0 ≤ S := by linarith
  gcongr
#print axioms assemble
end Counts5

end
end
/- End of Atlas5 -/

/- Start of Axis5 -/
section


/-! Restrict the ordered-edge sum to any injected set of records. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

structure Axis (s : Finset γ) (α : Type*) where
  labels : Finset α
  mass : α → ℝ
  pos : ∀ i, 0 ≤ mass i
  edge : α → α → Prop
  sym : ∀ i j, edge i j ↔ edge j i
  irr : ∀ i, ¬ edge i i
  small : NoFive labels edge
  code : γ → α × α
  allowed : ∀ g ∈ s, (code g).1 ∈ labels ∧ (code g).2 ∈ labels ∧ edge (code g).1 (code g).2
  inj : Set.InjOn code ↑s

variable {s : Finset γ}
namespace Axis
variable (r : Axis s α)
def W := ∑ i ∈ r.labels, r.mass i
def V := ∑ i ∈ r.labels, (r.mass i)^2
def root (i : α) := Real.sqrt (r.mass i) * r.mass i
def fee (g : γ) := r.root (r.code g).1 * r.root (r.code g).2

lemma root_pos (i : α) : 0 ≤ r.root i := mul_nonneg (Real.sqrt_nonneg _) (r.pos i)
lemma root_sq (i : α) : r.root i ^ 2 = (r.mass i)^3 := by
  unfold root
  rw [mul_pow, Real.sq_sqrt (r.pos i)]
  ring

theorem sum_fee :
    (∑ g ∈ s, r.fee g) ≤ score r.labels r.edge r.root := by
  let f := fun p : α × α =>
    if r.edge p.1 p.2 then r.root p.1 * r.root p.2 else 0
  have h : s.image r.code ⊆ r.labels ×ˢ r.labels := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(r.allowed _ hg).1,(r.allowed _ hg).2.1⟩
  calc
    _ = ∑ p ∈ s.image r.code, f p := by
      rw [sum_image r.inj]
      exact sum_congr rfl fun g hg => (if_pos (r.allowed g hg).2.2).symm
    _ ≤ ∑ p ∈ r.labels ×ˢ r.labels, f p := by
      apply sum_le_sum_of_subset_of_nonneg h
      intro p _ _
      unfold f
      split
      · exact mul_nonneg (r.root_pos _) (r.root_pos _)
      · exact le_rfl
    _ = _ := by simp only [sum_product,f,score,deg,mul_sum,mul_ite,mul_zero]

theorem bound : 4*(∑ g ∈ s, r.fee g) ≤ 3*(r.W*r.V) := by
  have t := weighted r.root_pos r.sym r.irr r.small
  have c := sum_mul_sq_le_sq_mul_sq r.labels (fun i => Real.sqrt (r.mass i)) r.mass
  simp_rw [fun i => Real.sq_sqrt (r.pos i)] at c
  exact (mul_le_mul_of_nonneg_left r.sum_fee (by norm_num : (0:ℝ) ≤ 4)).trans
    (t.trans (mul_le_mul_of_nonneg_left c (by norm_num)))
#print axioms bound
end Axis
end Trace5

end
end
/- End of Axis5 -/

/- Start of BallWindow -/
section


/-! Realizing a displaced partial Latin table on the actual new finite set of points. -/

open Set EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

private theorem sep_plane (P : Finset ℝ²) :
    ∀ s, Function.Injective (fun i : P => Strata.coord s (plane i.val)) := by
  let f (i : P) := plane i.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (plane_injective e)
  have phys : ∀ i, (f i).2 = slice.star (f i).1 := fun i => plane_real i.val
  intro s
  cases s with
  | false => exact fun _ _ e => slice.yInj f inj phys e
  | true => exact fun _ _ e => slice.xInj f inj phys e

theorem physical_window {m : ℕ} (P : Finset ℝ²) (pm : P.card ≤ m) (pos : 0 < P.card)
    (H : P → P → P → Prop) (lat : Latin H) (Y : Row P → ℝ²)
    (hy : ∀ a b : Row P, H a.1 a.2.1 a.2.2 → H b.1 b.2.1 b.2.2 → Y a = Y b → a = b)
    (hi : ∀ a b c : P, H a b c →
      dist a.val (Y (a,b,c)) = 1 ∧ dist b.val (Y (a,b,c)) = 1 ∧ dist c.val (Y (a,b,c)) = 1)
    (clr : P → Fin 3)
    (hl : ∀ t : Row P, H t.1 t.2.1 t.2.2 → labelled clr t ∧ AlgebraicIndependent ℚ (shape t)) :
    Window m (records H).card := by
  let f (i : P) := plane i.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (plane_injective e)
  have ne (a b c : P) (h : H a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    obtain ⟨ha,hb,hc⟩ : clr a = 0 ∧ clr b = 1 ∧ clr c = 2 := (hl (a,b,c) h).1
    exact ⟨fun e => (show (0 : Fin 3) ≠ 1 by decide) (ha.symm.trans ((congrArg clr e).trans hb)),
      fun e => (show (1 : Fin 3) ≠ 2 by decide) (hb.symm.trans ((congrArg clr e).trans hc)),
      fun e => (show (0 : Fin 3) ≠ 2 by decide) (ha.symm.trans ((congrArg clr e).trans hc))⟩
  let J : Realization ℂ H := {
    p := f
    q := f
    r := f
    c := fun a b c => plane (Y (a,b,c))
    tri := by
      intro a b c h
      obtain ⟨u,v,w⟩ := hi _ _ _ h
      obtain ⟨r,s,t⟩ := ne _ _ _ h
      exact ⟨(on_iff _ _).mpr u,(on_iff _ _).mpr v,(on_iff _ _).mpr w,
        fun e => r (inj e),fun e => s (inj e),fun e => t (inj e)⟩
    distinct := by
      intro a b c i j k h g e
      have eq := hy (a,b,c) (i,j,k) h g (plane_injective e)
      simpa only [Prod.mk.injEq] using eq
  }
  let eqv := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let labels : Labels P P.card := ⟨eqv,eqv.injective⟩
  have phys : ∀ i, (f i).2 = slice.star (f i).1 := fun i => plane_real i.val
  have sep := sep_plane P
  refine ⟨P,pm,H,J,⟨⟨sep,sep,sep⟩,phys,phys,phys,lat,⟨labels⟩,⟨labels⟩,⟨labels⟩,pos⟩,
    ⟨rfl,rfl,rfl,?_⟩,rfl,clr,?_⟩
  · intro a b c h
    obtain ⟨u,v,w⟩ := hi _ _ _ h
    obtain ⟨r,s,t⟩ := ne _ _ _ h
    let ball : Sphere ℝ² := ⟨Y (a,b,c),1⟩
    have ha : a.val ∈ ball := mem_sphere.mpr u
    have hb : b.val ∈ ball := mem_sphere.mpr v
    have hc : c.val ∈ ball := mem_sphere.mpr w
    have hh : ball ∈ circles P := by
      refine ⟨rfl,(Set.two_lt_ncard_iff (Set.Finite.subset P.finite_toSet
        (fun _ h => h.1))).mpr ?_⟩
      exact ⟨a.val,b.val,c.val,⟨a.property,ha⟩,⟨b.property,hb⟩,⟨c.property,hc⟩,
        fun e => r (Subtype.ext e),fun e => t (Subtype.ext e),fun e => s (Subtype.ext e)⟩
    exact ⟨⟨ball,hh⟩,rfl,ha,hb,hc⟩
  · intro t ht
    exact hl t (by simpa [records] using ht)

#print axioms physical_window
end Bridge104

end
end
/- End of BallWindow -/

/- Start of Chart104 -/
section


/-! Simultaneous avoidance for the real charts of Section 4.
The geometric input here is local. Each individual nonzero rational
polynomial on one row is required to be nonzero on an open dense set.
The chart, the density and the degree bound are still to be proved. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

abbrev RationalTest := {p : MvPolynomial (Fin 2) ℚ // p ≠ 0}

variable {X I : Type} [TopologicalSpace X] [BaireSpace X] [Countable I]

def avoids (S : X → I → Fin 2 → ℝ) (i : I) (q : RationalTest) : Set X :=
  { x | MvPolynomial.aeval (S x i) q.val ≠ 0 }

/-- Independence is inside each pair of chord lengths. No independence
between the shapes of different rows is asserted. -/
theorem simultaneous (S : X → I → Fin 2 → ℝ)
    (hopen : ∀ i q, IsOpen (avoids S i q))
    (hdense : ∀ i q, Dense (avoids S i q)) :
    Dense { x | ∀ i, AlgebraicIndependent ℚ (S x i) } := by
  have : Countable (MvPolynomial (Fin 2) ℚ) := by
    let f : MvPolynomial (Fin 2) ℚ → ((Fin 2 →₀ ℕ) →₀ ℚ) := fun p => AddMonoidAlgebra.coeff p
    have hf : Function.Injective f := by
      intro p q h
      cases p
      cases q
      exact congrArg (fun u : ((Fin 2 →₀ ℕ) →₀ ℚ) => AddMonoidAlgebra.ofCoeff u) h
    exact hf.countable
  have h : Dense (⋂ t : I × RationalTest, avoids S t.1 t.2) :=
    dense_iInter_of_isOpen (fun t => hopen t.1 t.2) (fun t => hdense t.1 t.2)
  apply h.mono
  intro x hx i
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  have good : x ∈ avoids S i ⟨p,hne⟩ := Set.mem_iInter.mp hx (i,⟨p,hne⟩)
  exact good hp

/-- One actual table whose shapes are among the indicated list.
The finite set of physical points may change with the parameter. -/
def realizedList (m j : ℕ) (s : I → Fin 2 → ℝ) : Prop :=
  ∃ P : Finset ℝ², P.card ≤ m ∧
    ∃ (H : P → P → P → Prop) (J : Realization ℂ H),
      T4.QE.Table J slice P.card ∧ Actual plane J ∧
      (records H).card = j ∧ ∃ c : P → Fin 3,
        ∀ t ∈ records H, labelled c t ∧ ∃ i, shape t = s i

/-- A nonempty family of actual realizations together with one-test
avoidance gives the precise window required by the transfer theorem. -/
theorem chart_window [Nonempty X] {m j : ℕ} (S : X → I → Fin 2 → ℝ)
    (hopen : ∀ i q, IsOpen (avoids S i q))
    (hdense : ∀ i q, Dense (avoids S i q))
    (hreal : ∀ x, realizedList m j (S x)) : Window m j := by
  obtain ⟨x,hx⟩ := (simultaneous S hopen hdense).nonempty
  obtain ⟨P,cp,H,J,table,actual,count,c,hc⟩ := hreal x
  refine ⟨P,cp,H,J,table,actual,count,c,?_⟩
  intro t ht
  obtain ⟨lab,i,hi⟩ := hc t ht
  exact ⟨lab,hi.symm ▸ hx i⟩

#print axioms Bridge104.simultaneous
#print axioms Bridge104.chart_window

end Bridge104

end
end
/- End of Chart104 -/

/- Start of Moment104 -/
section


/-!
Rate for a power 14 and ten logarithms in the site threshold.
Only the conversion of explicit geometric inputs is asserted here.
The physical sweep used by Bridge104 is due to soyo174-aku (IIS-C-4560).
-/
open Erdos104
namespace Bridge104

def Price (p q : ℕ) : Prop :=
  ∃ A : ℕ, ∀ x m j : ℕ, 2 ≤ x →
    2^(A*x^p*(Nat.log 2 x + 1)^q) ≤ m → Window m j → x*j ≤ m^2

theorem window_price {p q : ℕ} (h : Price p q) : Rate104.WindowBound size p q := by
  obtain ⟨A,a⟩ := h
  refine ⟨A,?_⟩
  intro x m hx hm
  have hp : 0 < x := by omega
  have b : size m ≤ m^2 / x := by
    unfold size
    apply csSup_le'
    intro j hj
    exact (Nat.le_div_iff_mul_le hp).mpr (by
      rw [Nat.mul_comm]
      exact a x m j hx hm hj)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp b

/-- The bound in the supplementary paper on Gaussian moments. -/
theorem moment_rate {G : ℕ → Test} {C : ℕ} (hc : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (price : Price 14 10) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n*(maxUnitCircleCount n)^14 ≤
        K*(Rate104.logs 3 n + 1)^10*(n^2)^14 :=
  Rate104.sharp_rate hc (by decide) (transfer hc charge lift) (window_price price)

/-- Raising both sides to power 15 gives the little-o form. -/
theorem moment_little_o {G : ℕ → Test} {C : ℕ} (hc : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (price : Price 14 10) :
    ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.log 2 (Nat.log 2 n)*(b*maxUnitCircleCount n)^15 < (n^2)^15 :=
  Rate104.rate_with_exponent hc (transfer hc charge lift) (window_price price)

#print axioms window_price
#print axioms moment_rate
#print axioms moment_little_o
end Bridge104

end
/- End of Moment104 -/

/- Start of OriginalSites5 -/
section



/-! Actual retained rows. Reuse the cyclic role convention and M1.Shape
of soyo174-aku without changing the underlying point type or centers. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Panel5
open Bridge104 Finset
set_option maxHeartbeats 1400000
variable {B : Finset ℝ²} {H : B → B → B → Prop} (J : Realization ℂ H)
    {V: Finset B} {A : Finset (Row B)} {col:B→Fin 3} {γ:ℝ}

def pt (i:B) := plane i.val
def coord (t:Row B) := J.c t.1 t.2.1 t.2.2

theorem shape_at {e:Row B} (h:AlgebraicIndependent ℚ (shape e)) :
    AlgebraicIndependent ℚ ![A0.chord (pt e.1) (pt e.2.1),
      A0.chord (pt e.1) (pt e.2.2)] := by
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have eq : ![A0.chord (pt e.1) (pt e.2.1),A0.chord (pt e.1) (pt e.2.2)]
      = f ∘ shape e := by
    unfold pt
    rw [M2.plane_chord,M2.plane_chord]
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact h.map (f:=f) f.injective.injOn

theorem shapes (thin : ∀ e∈A, AlgebraicIndependent ℚ (shape e)) :
    M1.Shape A M2.supp pt := by
  intro e he
  have a := (M2.mem_supp e e.1).mpr (.inl rfl)
  exact ⟨e.1,a,e.2.1,(M2.mem_supp _ _).mpr (.inr (.inl rfl)),e.1,a,e.2.2,
    (M2.mem_supp _ _).mpr (.inr (.inr rfl)),shape_at (thin e he)⟩

theorem actual_rows (act:Actual plane J) (sub:A ⊆ records H) :
    A0.Physical A M2.supp V pt (coord J) ∧
    (∀i∈V, (pt i).2=star (pt i).1) ∧
    (∀e∈A, (coord J e).2=star (coord J e).1) := by
  have pick (e:Row B) (he:e∈A) : H e.1 e.2.1 e.2.2 := (mem_filter.mp (sub he)).2
  obtain ⟨p,q,r,c⟩ := act
  refine ⟨⟨?_,?_,?_⟩,fun i _=>plane_real i.val,?_⟩
  · exact fun _ _ _ _ eq => Subtype.ext (plane_injective eq)
  · intro e he f hf eq
    obtain ⟨x,y,z⟩ := J.distinct _ _ _ _ _ _ (pick _ he) (pick _ hf) eq
    exact Prod.ext x (Prod.ext y z)
  · intro e he v h
    have t := J.tri _ _ _ (pick e he)
    rw [p,q,r] at t
    rcases (M2.mem_supp _ _).mp h with rfl|rfl|rfl
    · exact t.1
    · exact t.2.1
    exact t.2.2.1
  · intro e he
    obtain ⟨s,eq,_⟩ := c _ _ _ (pick e he)
    unfold coord
    rw [eq]
    exact plane_real _
#print axioms shape_at
#print axioms shapes
#print axioms actual_rows
end Panel5

end
end
/- End of OriginalSites5 -/

/- Start of BallProjection -/
section

open Set Filter Topology MvPolynomial
noncomputable section
namespace Ball104
variable {ι τ : Type} [Fintype ι] [Fintype τ]

abbrev Vars (ι τ : Type) := Option (Option ι ⊕ τ)

def atPoint (b : Option ι → ℝ) (y : τ → ℝ) (L : ℝ) : Vars ι τ → ℝ :=
  fun i => i.elim L (Sum.elim b y)

def valCost (b : Option ι → ℝ) (x : ι → ℝ) := cost (fun i => b (some i)) x

def Cert (H : (ι → ℝ) → (τ → ℝ) → ℝ) (D : MvPolynomial (Vars ι τ) ℝ) : Prop :=
  ∀ (b : Option ι → ℝ) (y : τ → ℝ) (L : ℝ) (x : ι → ℝ),
    valCost b x + L * H x y = b none →
    (∀ w, valCost b x + L * H x y ≤ valCost b w + L * H w y) →
    eval (atPoint b y L) D = 0

/-- A single exceptional polynomial gives an image neighborhood at every passing
point and every prescribed scale. The test does not depend on the scale. -/
theorem from_certificate (H : (ι → ℝ) → (τ → ℝ) → ℝ)
    (hH : Continuous (Function.uncurry H)) (hpos : ∀ x y, 0 ≤ H x y)
    {D : MvPolynomial (Vars ι τ) ℝ} (hne : D ≠ 0) (hc : Cert H D) :
    ∃ g : MvPolynomial τ ℝ, g ≠ 0 ∧ g.totalDegree ≤ D.totalDegree ∧
      ∀ (x : ι → ℝ) (y : τ → ℝ), H x y = 0 → eval y g ≠ 0 →
        ∀ U ∈ 𝓝 x, {y' | ∃ z ∈ U, H z y' = 0} ∈ 𝓝 y := by
  obtain ⟨d,a,hnd,had,eq⟩ := take_leading hne
  obtain ⟨g,hg,hd,good⟩ := sliced hnd
  refine ⟨g,hg,hd.trans had,?_⟩
  intro x y hxy pass U hu
  obtain ⟨S,hS,hs,inside⟩ := small_sublevels hu
  let pr : (Option ι → ℝ) → (ι → ℝ) × ℝ := fun b => (fun i => b (some i),b none)
  have cont : Continuous pr := by unfold pr; fun_prop
  have aux : (pr ⁻¹' S).Nonempty := by
    obtain ⟨⟨c,r⟩,hr⟩ := hs
    exact ⟨fun i => i.elim r c,hr⟩
  obtain ⟨b,hb,nonzero⟩ := good y pass (pr ⁻¹' S) (hS.preimage cont) aux
  obtain ⟨h₀,hcomp,hsub⟩ := inside (pr b) hb
  let p : ℕ → (τ → ℝ) → ℝ := fun i s => eval (Sum.elim b s) (a i)
  have hp (i : ℕ) : Continuous (p i) := by
    have c : Continuous (fun s : τ → ℝ => (Sum.elim b s : Option ι ⊕ τ → ℝ)) := by
      apply continuous_pi
      rintro (j|j)
      · exact continuous_const
      · exact continuous_apply _
    exact (continuous_eval (a i)).comp c
  have hcost : Continuous (valCost b) := by
    unfold valCost cost
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have e := projection_open (valCost b) hcost (cost_nonneg _) H hH hpos
    (r := b none) (x₀ := x) (y₀ := y) hcomp h₀ hxy (d := d) p hp nonzero (by
      intro L t u he hmin
      change ∑ i ∈ Finset.range (d+1), eval (Sum.elim b t) (a i) * L ^ i = 0
      rw [← eq]
      exact hc b t L u he hmin)
  apply Filter.mem_of_superset e
  rintro t ⟨w,hw,hh⟩
  exact ⟨w,hsub hw,hh⟩

#print axioms from_certificate
end Ball104

end
end
/- End of BallProjection -/

/- Start of Schedule104 -/
section



/-!
# Existence of a tree missing at most a prescribed total weight

Leaf is a predicate on weight vectors. At an internal vertex the two
children need not agree on the choices of leaves they use.
-/
namespace Query104
open Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω]
variable {δ B r A u : ℝ} (T : Transition V V V δ)

inductive Allowed (T : Transition V V V δ) (B : ℝ) (Leaf : (V → ℝ) → Prop) : ℕ → (V → ℝ) → Prop where
  | base (x : V → ℝ) (ok : Leaf x) : Allowed T B Leaf 0 x
  | next {b : ℕ} {x y : V → ℝ}
      (hx : Allowed T B Leaf b x) (hy : Allowed T B Leaf b y) :
      Allowed T B Leaf (b+1) (fun i => update T B i x y)

def levelZ (r : ℝ) (b : ℕ) := r^(2^b)
def levelC (r : ℝ) (b : ℕ) := (1+r)^(2^b) - levelZ r b
def levelL (u : ℝ) (b : ℕ) := ((2:ℝ)^b-1)*u

lemma zstep (r : ℝ) (i : ℕ) : levelZ r (i+1) = (levelZ r i)^2 := by
  unfold levelZ; rw [pow_succ, pow_mul]

lemma cstep (r : ℝ) (i : ℕ) :
    levelC r (i+1) = levelC r i ^ 2 + 2 * levelC r i * levelZ r i := by
  unfold levelC
  rw [zstep, pow_succ (2:ℕ), pow_mul]
  ring

lemma lstep (u : ℝ) (i : ℕ) : levelL u (i+1) = 2*levelL u i + u := by
  unfold levelL; rw [pow_succ]; ring

lemma level_bounds (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ A) {i b : ℕ}
    (hi : i ≤ b) :
    levelC r i + A * levelZ r i ≤ (1+r)^(2^b) + A*r := by
  have hm : levelZ r i ≤ r := by
    simpa [levelZ] using pow_le_pow_of_le_one hr hr1
      (show 1 ≤ (2:ℕ)^i from Nat.succ_le_iff.mpr (by positivity))
  have hn : (1+r)^(2^i) ≤ (1+r)^(2^b) :=
    pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hi)
  have hz : 0 ≤ levelZ r i := by unfold levelZ; positivity
  unfold levelC
  linarith [mul_le_mul_of_nonneg_left hm ha]

theorem level_prod (P : Law Ω) (X : V → Ω → ℝ)
    (hδ : 0 < δ) (hb : 0 < B) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ A)
    {i b : ℕ} (hi : i+1 ≤ b)
    (hu : 2*δ*B^2 + ((1+r)^(2^b)+A*r)/B ≤ u)
    (h : Good P X B (levelC r i) (levelL u i) (A * levelZ r i) (levelZ r i / δ)) :
    Good (P.pair P) (step T B X X) B (levelC r (i+1)) (levelL u (i+1))
        (A * levelZ r (i+1)) (levelZ r (i+1) / δ) := by
  have hz : 0 ≤ levelZ r i := by unfold levelZ; positivity
  have hc : 0 ≤ levelC r i :=
    sub_nonneg.mpr (pow_le_pow_left₀ hr (by linarith) _)
  have hd := h.prod T hδ.le hb hc (by positivity) (by positivity)
  have hc' : levelC r i ^ 2 + 2*levelC r i*δ*(levelZ r i/δ) = levelC r (i+1) := by
    rw [cstep]
    field_simp
  have hH' : δ*(levelZ r i/δ)*(A*levelZ r i) = A * levelZ r (i+1) := by
    rw [zstep]
    field_simp
  have hR' : δ*(levelZ r i/δ)*(levelZ r i/δ) = levelZ r (i+1)/δ := by
    rw [zstep]
    field_simp
  dsimp only at hd
  rw [hc', hH', hR'] at hd
  refine hd.mono ?_
  rw [lstep]
  exact add_le_add le_rfl ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (level_bounds hr hr1 ha hi) hb.le)).trans hu)

theorem tree_law (P : Law Ω) (X : V → Ω → ℝ)
    (hδ : 0 < δ) (hb : 0 < B) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ A)
    (b : ℕ) (hu : 2*δ*B^2 + ((1+r)^(2^b)+A*r)/B ≤ u)
    (h : Good P X B 1 0 (A*r) (r/δ))
    (Leaf : (V → ℝ) → Prop) (ok : ∀ x, Leaf (fun v => X v x))
    (i : ℕ) (hi : i ≤ b) :
    ∃ (Φ : Type) (inst : Fintype Φ), letI := inst
      ∃ (Q : Law Φ) (Y : V → Φ → ℝ),
      Good Q Y B (levelC r i) (levelL u i) (A * levelZ r i) (levelZ r i / δ) ∧
        ∀ x, Allowed T B Leaf i (fun v => Y v x) := by
  induction i with
  | zero =>
    refine ⟨Ω, inferInstance, P, X, ?_, fun x => .base _ (ok x)⟩
    simpa [levelC, levelL, levelZ] using h
  | succ i ih =>
    obtain ⟨Φ,inst,Q,Y,hq,good⟩ := ih (by omega)
    let _ : Fintype Φ := inst
    exact ⟨Φ × Φ, inferInstance, Q.pair Q, step T B Y Y,
      level_prod T Q Y hδ hb hr hr1 ha hi hu hq, fun x => .next (good x.1) (good x.2)⟩

#print axioms tree_law
end
end Query104

end
/- End of Schedule104 -/

/- Start of Seed104 -/
section


/-!
# Sampling one class with its probability and averaging independent batches
-/
namespace Query104
open Finset
noncomputable section
variable {V Ω Φ : Type} [Fintype V] [Fintype Ω] [Fintype Φ]
variable {B H R : ℝ}
variable (P : Law Ω) (X : V → Ω → ℝ)

def blend (x y : ℝ) : ℝ := (x+y)/2
def doubles (v : V) (t : Ω × Ω) := blend (X v t.1) (X v t.2)

lemma Law.left_only (f : Ω → ℝ) :
    (P.pair P).avg (fun z => f z.1) = P.avg f := by
  simpa using P.indep P f (fun _ => 1)

lemma Law.right_only (f : Ω → ℝ) :
    (P.pair P).avg (fun z => f z.2) = P.avg f := by
  simpa using P.indep P (fun _ => 1) f

omit [Fintype V] in
theorem doubles_mean (i : V) :
    (P.pair P).avg (doubles X i) = P.avg (X i) := by
  have H : doubles X i = fun z => (1/2:ℝ)*(X i z.1+X i z.2) := by
    funext z; unfold doubles blend; ring
  rw [H, Law.scale, Law.add, Law.left_only, Law.right_only]
  ring

omit [Fintype V] in
theorem doubles_moment (i j : V) :
    moment (P.pair P) (doubles X) i j =
      (moment P X i j + P.avg (X i) * P.avg (X j))/2 := by
  let Z := fun x => X i x * X j x
  have H : (fun t => doubles X i t * doubles X j t) =
      fun t => (1/4:ℝ) * (Z t.1 + Z t.2 + X i t.1 * X j t.2 + X j t.1 * X i t.2) := by
    funext z
    unfold Z doubles blend
    ring
  unfold moment
  rw [H, Law.scale, Law.add, Law.add, Law.add, Law.left_only,
    Law.right_only, Law.indep, Law.indep]
  dsimp only [Z]
  ring

lemma Good.double {P : Law Ω} {X : V → Ω → ℝ}
    (g : Good P X B 1 0 H R) :
    Good (P.pair P) (doubles X) B 1 0 (H/2) (R/2) := by
  have hx : ∀ i, P.avg (X i) = 1 := by
    intro i
    exact le_antisymm (g.avg i).2 (by simpa using (g.avg i).1)
  obtain ⟨M, hm, hu⟩ := g.err
  refine ⟨?_, ?_, (fun i j => M i j / 2), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i t
    unfold doubles blend
    obtain ⟨h1,h2⟩ := g.bounds i t.1
    obtain ⟨h3,h4⟩ := g.bounds i t.2
    constructor <;> linarith
  · intro i
    simpa [doubles_mean] using g.avg i
  · exact fun i j => div_nonneg (hm.pos i j) (by norm_num)
  · intro i j
    exact div_le_div_of_nonneg_right (hm.entry i j) (by norm_num)
  · intro i
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (hm.row i) (by norm_num)
  · intro i j
    rw [doubles_moment, hx, hx]
    linarith [hu i j]

variable [DecidableEq Ω] (tag : V → Ω)
def draw (i : V) (x : Ω) := if x = tag i then (P.p (tag i))⁻¹ else 0
def errors (i j : V) := if tag j = tag i then (P.p (tag i))⁻¹ else 0

theorem one_draw (hp : ∀ i, 0 < P.p (tag i)) (hb : 0 ≤ B)
    (hcut : H ≤ B) (hmax : ∀ i, (P.p (tag i))⁻¹ ≤ H)
    (hd : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ R * P.p (tag i)) :
    Good P (draw P tag) B 1 0 H R := by
  have hp' : ∀ i, P.p (tag i) ≠ 0 := fun i => (hp i).ne'
  refine ⟨?_,?_,errors P tag,⟨?_,?_,?_⟩,?_⟩
  · intro i t
    unfold draw
    split
    · exact ⟨inv_nonneg.mpr (hp i).le, (hmax i).trans hcut⟩
    · exact ⟨le_rfl, hb⟩
  · intro i
    simp [Law.avg, draw, mul_ite, hp' i]
  · intro i j
    unfold errors
    split
    · exact inv_nonneg.mpr (hp i).le
    · exact le_rfl
  · intro i j
    unfold errors
    split
    · exact hmax _
    · exact (inv_nonneg.mpr (hp i).le).trans (hmax _)
  · intro i
    unfold errors
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ (hp i)).mpr (hd i)
  · intro i j
    have he : moment P (draw P tag) i j = errors P tag i j := by
      unfold moment Law.avg errors draw
      rw [sum_eq_single (tag i)]
      · by_cases hij : tag j = tag i
        · simp [hij, hp' i]
        · simp [hij, Ne.symm hij]
      · intro x _ hx
        simp [hx]
      · simp
    rw [he]
    linarith

#print axioms one_draw
#print axioms Good.double
end
end Query104

end
/- End of Seed104 -/

/- Start of DepthOne5 -/
section

/-! A single moment in the prescribed prefix pays the entire depth tail. -/
namespace Erdos104.A0.D4
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
theorem one_moment {N c γ:ℝ} {k:ℕ}
    (big : 1000 ≤ N) (count : N ≤ (k:ℝ))
    (first : 1 ≤ root γ c 0) (low : root γ c 0 ≤ N) :
    ∃ j < k, N ≤ root γ c j ∧ root γ c j ^ 2 ≤ N ^ 3 := by
  have p : 0 < N := by linarith
  have h0 : 0 < k := by exact_mod_cast lt_of_lt_of_le p count
  have h (i:ℕ) : ((i:ℝ)+1) ≤ 2^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
  have w : N ≤ root γ c (k-1) := by
    have t : (k:ℝ) = ((k-1:ℕ):ℝ)+1 := by
      exact_mod_cast (show k=k-1+1 by omega)
    have e : root γ c (k-1) = root γ c 0 * 2^(k-1) := by simp [root]
    rw [e]
    exact count.trans (t.le.trans ((h _).trans (le_mul_of_one_le_left (by positivity) first)))
  have x : ∃ j:ℕ, N ≤ root γ c j := ⟨_,w⟩
  let j := Nat.find x
  have y : N ≤ root γ c j := Nat.find_spec x
  have m (i:ℕ) (u : N ≤ root γ c i) : j ≤ i := Nat.find_min' x u
  refine ⟨j,lt_of_le_of_lt (m _ w) (by omega),y,?_⟩
  have z : root γ c j ≤ 2*N := by
    clear y
    generalize j = u at m ⊢
    cases u with
    | zero => linarith
    | succ i =>
      have r : root γ c i < N := lt_of_not_ge (fun o => (Nat.not_succ_le_self i) (m i o))
      unfold root at r ⊢
      rw [pow_succ,←mul_assoc]
      linarith only [r]
  calc
    _ ≤ (2*N)^2 := pow_le_pow_left₀ (by linarith) z _
    _ = N^2*4 := by ring
    _ ≤ N^3 := by rw [pow_succ N 2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
#print axioms one_moment
end
end Erdos104.A0.D4

end
/- End of DepthOne5 -/

/- Start of Reuse5 -/
section


/-! Reuse one axis bound and one strip bound throughout a finite list. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


theorem budget_raise {W F u v : ℝ}
    (cost : Budget b r D W F) (w : u ≤ W) (f : F ≤ v) :
    Budget b r D u v := by
  intro L h right
  have nn := b.base.pos.le
  obtain ⟨z,e⟩ := cost L (h.trans (mul_le_mul_of_nonneg_right w nn)) right
  have up := mul_le_mul_of_nonneg_right f nn
  exact ⟨z,⟨fun a i g => (e.first a i g).trans up,
    fun a i g => (e.second a i g).trans up,
    fun a i g => (e.third a i g).trans up⟩⟩

theorem strip_raise {u : ℝ}
    (cost : Strip.Both b r S (flat A D.links) η ε) (f : ε ≤ u) :
    Strip.Both b r S (flat A D.links) η u := by
  have up := mul_le_mul_of_nonneg_right f b.base.pos.le
  exact ⟨fun a u v z C nn h=> raise (cost.1 a u v z C nn h) (mul_le_mul_of_nonneg_left up nn),
    fun a u v z C nn h=> raise (cost.2 a u v z C nn h) (mul_le_mul_of_nonneg_left up nn)⟩

theorem from_two {W F a : ℝ} {t : Ticket}
    (axis_cost : Budget b r D W F)
    (strip : Strip.Both b r S (flat A D.links) η ε)
    (score : t.η = η)
    (bound : ∀ q, q=t.a ∨ q=t.u → guardWidth γ a q ≤ W ∧ F ≤ chargeAxis δ η q)
    (upper : ε ≤ threshold t δ) :
    Order b r D S a δ t := by
  have x := bound _ (.inl rfl)
  have y := bound _ (.inr rfl)
  constructor
  · rw [score]; exact budget_raise b r D axis_cost x.1 x.2
  · rw [score]; exact budget_raise b r D axis_cost y.1 y.2
  · rw [score]; exact strip_raise b r D strip upper

#print axioms budget_raise
#print axioms strip_raise
#print axioms from_two
end Dial
end
end Erdos104C4.Bridge

end
/- End of Reuse5 -/

/- Start of GridData5 -/
section


/-! Hypotheses on the partition, not on the total number of incidences. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

structure Cells (t : Finset (Triple α)) (ok : α → α → Prop) (P S U : ℝ) where
  u : α → ℕ
  v : α → ℕ
  x : Finset (α × α)
  y : Finset (α × α)
  w : α × α → α × α → Prop
  retained : α × α → α × α → Prop
  high : α × α → α × α → Prop
  rows : (x.card:ℝ) ≤ P*S^2
  cols : (y.card:ℝ) ≤ P*S^2
  groups : ((t.image (label u v)).card:ℝ) ≤ P*S^3
  hit : ∀ a ∈ t, ∀ b ∈ t, label u v a = label u v b → ok a.1 b.1 →
    (a.1,b.1) ∈ x ∧ (a.2.1,b.2.1) ∈ y ∧ w (a.1,b.1) (a.2.1,b.2.1)
  deleted : ∀ i ∈ x, ((y.filter fun j => w i j ∧ ¬ retained i j).card:ℝ) ≤ P*U
  sparse : ∀ i ∈ x, ∀ k ∈ x, ¬ high i k →
    ((y.filter fun j => retained i j ∧ retained k j).card:ℝ) ≤ P
  dense : ∀ i ∈ x, ∀ j ∈ y, retained i j →
    ((x.filter fun k => high i k ∧ retained k j).card:ℝ) ≤ P*U

def board {t : Finset (Triple α)} {ok : α → α → Prop} {y : ℝ}
    (hp : 2 ≤ P) (hy : 1 ≤ y) {M : ℕ → ℝ} (h : Ladder P y M)
    (g : Cells t ok P (y^15552) (M 0)) : Atlas t ok (P^63) (y^15552) := by
  have a : 0 < y := by linarith
  have p : P ≤ P^63 := le_self_pow₀ (by linarith) (by decide)
  exact ⟨g.u,g.v,g.x,g.y,g.w,
    ⟨g.retained,g.high,
      g.rows.trans (mul_le_mul_of_nonneg_right p (by positivity)),
      g.cols.trans (mul_le_mul_of_nonneg_right p (by positivity)),
      fun i hi => (g.deleted i hi).trans (budget hp hy h),
      fun i hi k hk o => (g.sparse i hi k hk o).trans p,
      fun i hi j hj a => (g.dense i hi j hj a).trans (budget hp hy h)⟩,
    g.groups.trans (mul_le_mul_of_nonneg_right p (by positivity)),g.hit⟩
#print axioms board
end Counts5

end
end
/- End of GridData5 -/

/- Start of Prune5 -/
section

/-! Delete a low-degree site at most once in each role. -/
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

def Dense (s : Finset α) (r : α → β → Prop) (b : ℝ) : Prop :=
  ∀ x, (s.filter fun t => r t x).Nonempty →
    b ≤ ((s.filter fun t => r t x).card:ℝ)

theorem prune (Z : Finset β) (s : Finset α) (r : α → β → Prop) {b : ℝ}
    (p : 0 ≤ b) (h : ∀ t ∈ s, ∀ x, r t x → x ∈ Z) :
    ∃ v ⊆ s, Dense v r b ∧ (s.card:ℝ) ≤ v.card+(Z.card:ℝ)*b := by
  induction Z using Finset.strongInductionOn generalizing s with
  | _ Z ih =>
    by_cases ok : Dense s r b
    · exact ⟨s,Subset.rfl,ok,le_add_of_nonneg_right (by positivity)⟩
    unfold Dense at ok
    push Not at ok
    obtain ⟨x,⟨a,ha⟩,small⟩ := ok
    obtain ⟨as',ax⟩ := mem_filter.mp ha
    have zx := h a as' _ ax
    let u := s.filter fun t => ¬ r t x
    have yes (t) (ht : t ∈ u) (y) (j : r t y) : y ∈ Z.erase x := by
      obtain ⟨ts,e⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨fun eq => e (eq ▸ j),h t ts y j⟩
    obtain ⟨v,vu,d,bd⟩ := ih (Z.erase x) (erase_ssubset zx) u yes
    refine ⟨v,vu.trans (filter_subset _ _),d,?_⟩
    have c : (Z.card:ℝ) = (Z.erase x).card+(1:ℝ) := by
      exact_mod_cast (card_erase_add_one zx).symm
    have e : ((s.filter fun t => r t x).card:ℝ) + (u.card:ℝ) = s.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := s) (fun t => r t x)
    rw [c,add_mul,one_mul]
    linarith only [small,e,bd]

#print axioms prune
end Counts5

end
end
/- End of Prune5 -/

/- Start of Four5 -/
section

/-! Use all four bounds on one oriented edge. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

variable {s : Finset γ}
def Four (r : Axis s α) (t : Axis s β) (g : γ) (m : ℝ) : Prop :=
  let a := r.mass (r.code g).1
  let b := r.mass (r.code g).2
  let c := t.mass (t.code g).1
  let d := t.mass (t.code g).2
  m ≤ a*b*c ∧ m ≤ a*b*d ∧ m ≤ a*c*d ∧ m ≤ b*c*d

lemma product {m a b c d : ℝ} (hm : 0 ≤ m) (p : m ≤ a*b*c) (q : m ≤ a*b*d)
    (u : m ≤ a*c*d) (v : m ≤ b*c*d) :
    m^4 ≤ (a^3*b^3)*(c^3*d^3) := by
  calc
    m^4 = (m*m)*(m*m) := by ring
    _ ≤ (a*b*c*(a*b*d))*(a*c*d*(b*c*d)) := by
      exact mul_le_mul (mul_le_mul p q hm (hm.trans p)) (mul_le_mul u v hm (hm.trans u))
        (mul_nonneg hm hm) (mul_nonneg (hm.trans p) (hm.trans q))
    _ = _ := by ring
lemma fee_pos (r : Axis s α) (g : γ) : 0 ≤ r.fee g :=
  mul_nonneg (r.root_pos _) (r.root_pos _)

theorem fee_max {r : Axis s α} {t : Axis s β} {g : γ} {m : ℝ} (h : Four r t g m) :
    m ≤ Real.sqrt (r.fee g) * Real.sqrt (t.fee g) := by
  by_cases p : 0 ≤ m
  · obtain ⟨u,v,w,x⟩ := h
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, mul_pow,Real.sq_sqrt (fee_pos _ _),
      Real.sq_sqrt (fee_pos _ _)]
    simp only [Axis.fee, mul_pow, Axis.root_sq]
    rw [← pow_mul]
    exact product p u v w x
  · exact le_trans (le_of_not_ge p) (by positivity)
#print axioms fee_max
end Trace5

end
end
/- End of Four5 -/

/- Start of BallRelabel -/
section


/-! Index transport from a retained subtable to a finite set of real sites. -/

open Set EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

theorem displaced {m : ℕ} {P : Finset ℝ²} {H : P → P → P → Prop} (lat : Latin H)
    (U : Finset P) (w : Finset (Row P)) (clr : P → Fin 3)
    (hu : U.card ≤ m) (un : U.Nonempty)
    (rows : ∀ t ∈ w, labelled clr t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U)
    (X : P → ℝ²) (Y : Row P → ℝ²)
    (ix : Set.InjOn X (U : Set P)) (iy : Set.InjOn Y (w : Set (Row P)))
    (hi : ∀ t ∈ w, dist (X t.1) (Y t) = 1 ∧ dist (X t.2.1) (Y t) = 1 ∧
      dist (X t.2.2) (Y t) = 1)
    (hs : ∀ t ∈ w, AlgebraicIndependent ℚ
      (fun i : Fin 2 => dist (X t.1) (if i = 0 then X t.2.1 else X t.2.2) ^ 2)) :
    Window m w.card := by
  let Q := U.image X
  have cp : Q.card ≤ m := Finset.card_image_le.trans hu
  have qp : 0 < Q.card := Finset.card_pos.mpr (un.image X)
  have sur (z : Q) : ∃ x ∈ U, X x = z.val := Finset.mem_image.mp z.property
  choose f hf eq using sur
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((eq a).symm.trans ((congrArg X h).trans (eq b)))
  have hit (a : P) (ha : a ∈ U) : ∃ z : Q, f z = a := by
    let z : Q := ⟨X a,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    exact ⟨z,ix (hf _) ha (eq z)⟩
  let r : Row Q → Row P := fun t => (f t.1,f t.2.1,f t.2.2)
  let K : Q → Q → Q → Prop := fun a b c => (f a,f b,f c) ∈ w
  have sub (a b c : Q) (h : K a b c) : H (f a) (f b) (f c) :=
    (rows (r (a,b,c)) h).2.1
  have kl : Latin K := {
    x := fun h g => inj (lat.x (sub _ _ _ h) (sub _ _ _ g))
    y := fun h g => inj (lat.y (sub _ _ _ h) (sub _ _ _ g))
    z := fun h g => inj (lat.z (sub _ _ _ h) (sub _ _ _ g))
  }
  have ir : Function.Injective r := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
    simp only [r,Prod.mk.injEq] at h ⊢
    exact ⟨inj h.1,inj h.2.1,inj h.2.2⟩
  have rwcard : (records K).card = w.card := by
    have he : (records K).image r = w := by
      ext t
      rw [Finset.mem_image]
      constructor
      · rintro ⟨z,hz,rfl⟩
        simpa [records,K,r] using hz
      · intro ht
        obtain ⟨_,_,h1,h2,h3⟩ := rows t ht
        obtain ⟨a,ha⟩ := hit _ h1
        obtain ⟨b,hb⟩ := hit _ h2
        obtain ⟨c,hc⟩ := hit _ h3
        refine ⟨(a,b,c),?_,?_⟩
        · simpa [records,K,ha,hb,hc] using ht
        · simp [r,ha,hb,hc]
    exact (Finset.card_image_of_injective _ ir).symm.trans (congrArg Finset.card he)
  rw [← rwcard]
  refine physical_window Q cp qp K kl (fun t => Y (r t)) ?_ ?_ (fun a => clr (f a)) ?_
  · intro a b ha hb e
    exact ir (iy ha hb e)
  · intro a b c h
    have q := hi (r (a,b,c)) h
    simpa only [r,eq] using q
  · intro t ht
    refine ⟨(rows (r t) ht).1,?_⟩
    simpa only [r,eq] using! hs (r t) ht

#print axioms displaced
end Bridge104

end
end
/- End of BallRelabel -/

/- Start of BallBaire -/
section


/-! Simultaneous approximation on the nonsingular images of possibly singular fibers. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Ball104

lemma rational_ne (q : Bridge104.RationalTest) :
    MvPolynomial.map (algebraMap ℚ ℝ) q.val ≠ 0 := by
  have inj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  intro h
  apply q.property
  ext i
  have hc := congrArg (coeff i) h
  rw [coeff_map,coeff_zero] at hc
  rw [coeff_zero]
  exact inj (hc.trans (map_zero _).symm)

lemma rational_eval (q : Bridge104.RationalTest) (x : Fin 2 → ℝ) :
    eval x (MvPolynomial.map (algebraMap ℚ ℝ) q.val) = aeval x q.val := by
  rw [eval_map, aeval_eq_eval₂Hom]
  rfl

variable {ι I : Type} [Fintype ι] [Countable I]

/-- A neighborhood in the closed fiber suffices for simultaneous avoidance.
The open restriction carries all separation and nonzero-test constraints. -/
theorem chart_dense (C O : Set (ι → ℝ)) (hc : IsClosed C) (ho : IsOpen O)
    (hint : (C ∩ O).Nonempty) (S : (ι → ℝ) → I → Fin 2 → ℝ)
    (hs : ∀ i, Continuous (fun x => S x i))
    (hopen : ∀ (x : ι → ℝ), x ∈ C → x ∈ O → ∀ i,
      ∀ U ∈ 𝓝 x, {y | ∃ z ∈ U ∩ C, S z i = y} ∈ 𝓝 (S x i)) :
    ∃ x ∈ C ∩ O, ∀ i, AlgebraicIndependent ℚ (S x i) := by
  let W : Set C := Subtype.val ⁻¹' O
  have hw : IsOpen W := ho.preimage continuous_subtype_val
  have : IsClosed C := hc
  have : CompleteSpace C := inferInstance
  have : BaireSpace W := hw.baireSpace
  have : Nonempty W := by
    obtain ⟨x,hc',ho'⟩ := hint
    exact ⟨⟨⟨x,hc'⟩,ho'⟩⟩
  let f : W → ι → ℝ := fun x => x.val.val
  have cont : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  let g (x : W) := S (f x)
  have op (i : I) (q : Bridge104.RationalTest) : IsOpen (Bridge104.avoids g i q) := by
    have ct : Continuous (fun x : W => aeval (g x i) q.val) := by
      simp_rw [← rational_eval q]
      exact (continuous_eval _).comp ((hs i).comp cont)
    exact isOpen_ne_fun ct continuous_const
  have de (i : I) (q : Bridge104.RationalTest) : Dense (Bridge104.avoids g i q) := by
    rw [dense_iff_inter_open]
    intro V hv hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨V',hv',eq⟩ := isOpen_induced_iff.mp hv
    obtain ⟨U,hu,eq'⟩ := isOpen_induced_iff.mp hv'
    have xu : f x ∈ U := by rw [← eq,← eq'] at hx; exact hx
    have nn := hopen (f x) x.val.property x.property i (U ∩ O)
      ((hu.inter ho).mem_nhds ⟨xu,x.property⟩)
    obtain ⟨B,sub,hb,yb⟩ := mem_nhds_iff.mp nn
    obtain ⟨y,yin,hy⟩ := poly_meets (rational_ne q) hb ⟨_,yb⟩
    obtain ⟨z,⟨⟨zu,zo⟩,zc⟩,ez⟩ := sub yin
    let w : W := ⟨⟨z,zc⟩,zo⟩
    have wv : w ∈ V := by rw [← eq,← eq']; exact zu
    have ok : w ∈ Bridge104.avoids g i q := by
      change aeval (S z i) q.val ≠ 0
      rw [ez,← rational_eval q]
      exact hy
    exact ⟨w,wv,ok⟩
  obtain ⟨x,hx⟩ := (Bridge104.simultaneous g op de).nonempty
  exact ⟨f x,⟨x.val.property,x.property⟩,hx⟩

#print axioms chart_dense
end Ball104

end
end
/- End of BallBaire -/

/- Start of Slow104 -/
section


/-! Inversion without rounding the slow term to an integer log power.
The hypotheses on growth are confined to a single finite window. -/

namespace Rate104

def slow (A l : ℕ) := 2 ^ (A * (Nat.sqrt (Nat.log 2 l) + 1))

def wage (A x : ℕ) :=
  (A+1)*x^2*(Nat.log 2 x+1)^2*slow A (Nat.log 2 x+1)

def fee (A C d : ℕ) := 2*C*wage A (1000000*d)

theorem wage_le {A x : ℕ} : x ≤ wage A x := by
  unfold wage slow
  calc
    x ≤ x^2 := Nat.le_self_pow (by decide) _
    _ ≤ (A+1)*x^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (A+1)*x^2*(Nat.log 2 x+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem fee_le {A C d : ℕ} (hc : 1 ≤ C) : d ≤ fee A C d := by
  unfold fee
  exact (show d ≤ 1000000*d by omega).trans
    (wage_le.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem at_fee {U F : ℕ → ℕ} {C A n d : ℕ}
    (hc : 1 ≤ C) (tr : Transfer U F C)
    (win : ∀ x m : ℕ, 2 ≤ x → 2^(wage A x) ≤ m → x*F m ≤ m^2)
    (hd : 2 ≤ d) (hn : tower 2 1 ≤ n)
    (lo : fee A C d ≤ logs 2 n) :
    d*U n < n^2 := by
  let t := wage A (1000000*d)
  let k := 2^t
  have ft : 1000000*d ≤ t := wage_le
  have afford : 1000000*d ≤ k := ft.trans Nat.lt_two_pow_self.le
  have tp : 1 ≤ t := by omega
  have ht : 2^((2*k)^C) ≤ n := by
    have h : (t+1)*C ≤ logs 2 n := le_trans (by
      change (t+1)*C ≤ 2*C*t
      nlinarith) lo
    have p' : (2*k)^C = 2^((t+1)*C) := by
      unfold k
      rw [pow_mul (2:ℕ) (t+1) C, pow_succ 2 t, mul_comm (2:ℕ) (2^t)]
    rw [p']
    exact le_trans (monotone_tower 2 h) (round_down hn)
  have uf : 1000000*d*F (2*k) ≤ (2*k)^2 := by
    exact win _ _ (by omega) (show k ≤ 2*k by omega)
  have dp' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have np' : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) ht)
  have r := scalar dp' np'
    (by exact_mod_cast afford : 1000000*(d:ℝ) ≤ (k:ℝ))
    (by exact_mod_cast uf : 1000000*(d:ℝ)*(F (2*k):ℝ) ≤ (2*(k:ℝ))^2)
    (tr k d n hd afford ht)
  exact_mod_cast r

theorem nearest_fee {A C L : ℕ} (hc : 1 ≤ C)
    (h : fee A C 2 ≤ L) :
    ∃ d : ℕ, 2 ≤ d ∧ fee A C d ≤ L ∧ L < fee A C (d+1) := by
  have u : ∃ i : ℕ, 2 ≤ i ∧ L < fee A C i :=
    ⟨L+2,by omega,lt_of_lt_of_le (by omega) (fee_le hc)⟩
  let i := Nat.find u
  have a : 2 ≤ i ∧ L < fee A C i := Nat.find_spec u
  have hi : 2 < i := by
    have h' : i ≠ 2 := by
      intro e
      have u' := a.2
      rw [e] at u'
      omega
    omega
  refine ⟨i-1, by omega, le_of_not_gt ?_, ?_⟩
  · exact fun h' => Nat.find_min u (show i-1 < i by omega) ⟨by omega, h'⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2

theorem retain_slow {U F : ℕ → ℕ} {C A : ℕ}
    (hc : 1 ≤ C) (tr : Transfer U F C)
    (win : ∀ x m : ℕ, 2 ≤ x → 2^(wage A x) ≤ m → x*F m ≤ m^2) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      logs 2 n * (U n)^2 ≤ K*(logs 3 n+1)^2*slow A (22*(logs 3 n+1))*(n^2)^2 := by
  let K := 2*C*(A+1)*2000000^2*22^2
  refine ⟨K,max (tower 2 1) (tower 2 (fee A C 2)), ?_⟩
  intro n hn
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have a := monotone_logs 2 hn'
  rw [logs_inv] at a
  obtain ⟨d,hd,lo,hi⟩ := nearest_fee hc a
  have b := at_fee hc tr win hd hn lo
  have dl := (fee_le hc).trans lo
  have logbound : Nat.log 2 (1000000*(d+1))+1 ≤ 22*(logs 3 n+1) := by
    let l := Nat.log 2 (logs 2 n)
    have b₁ : logs 2 n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
    have b₂ : 1000000*(d+1) ≤ 2^(20+(l+1)) := by
      rw [pow_add]
      norm_num
      omega
    have b₃ := Nat.log_mono_right (b:=2) b₂
    rw [Nat.log_pow (by decide : 1 < 2)] at b₃
    change Nat.log 2 (1000000*(d+1))+1 ≤ 22*(l+1)
    omega
  let z := logs 3 n+1
  have sl : slow A (Nat.log 2 (1000000*(d+1))+1) ≤ slow A (22*z) :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.sqrt_le_sqrt (Nat.log_mono_right logbound)) _))
  have hi' : logs 2 n ≤ K*z^2*slow A (22*z)*d^2 := by
    refine hi.le.trans ?_
    unfold fee wage
    calc
      _ ≤ 2*C*((A+1)*(2000000*d)^2*(22*z)^2*slow A (22*z)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show 1000000*(d+1) ≤ 2000000*d by omega) _))
          (Nat.pow_le_pow_left logbound _)) sl)
      _ = _ := by unfold K; simp only [mul_pow]; ac_rfl
  calc
    _ ≤ K*z^2*slow A (22*z)*d^2*(U n)^2 := Nat.mul_le_mul_right _ hi'
    _ = K*z^2*slow A (22*z)*(d*U n)^2 := by rw [mul_assoc _ (d^2), ← mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _)

#print axioms retain_slow
end Rate104

namespace Bridge104

def SlowPrice : Prop :=
  ∃ A : ℕ, ∀ x m j : ℕ, 2 ≤ x →
    2^(Rate104.wage A x) ≤ m → Window m j → x*j ≤ m^2

theorem slow_price (h : SlowPrice) :
    ∃ A : ℕ, ∀ x m : ℕ, 2 ≤ x →
      2^(Rate104.wage A x) ≤ m → x*size m ≤ m^2 := by
  obtain ⟨A,a⟩ := h
  refine ⟨A,?_⟩
  intro x m hx hm
  have hp : 0 < x := by omega
  have b : size m ≤ m^2 / x := by
    unfold size
    apply csSup_le'
    intro j hj
    exact (Nat.le_div_iff_mul_le hp).mpr (by
      rw [Nat.mul_comm]
      exact a x m j hx hm hj)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp b

#print axioms slow_price
end Bridge104

end
/- End of Slow104 -/

/- Start of Square104 -/
section


/-! Numerical implications of the reduced height cost, with a fixed bound
on the variable moment factor. The input Price bounds are hypotheses. -/
open Erdos104
namespace Bridge104

theorem price_rate {G : ℕ → Test} {C p q : ℕ} (hc : 1 ≤ C) (hp : 1 ≤ p)
    (charge : Charge G C) (lift : Lift G) (price : Price p q) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n * (maxUnitCircleCount n)^p ≤
        K*(Rate104.logs 3 n + 1)^q*(n^2)^p :=
  Rate104.sharp_rate hc hp (transfer hc charge lift) (window_price price)

theorem square_rate {G : ℕ → Test} {C : ℕ} (hc : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (price : Price 2 3) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n * (maxUnitCircleCount n)^2 ≤
        K*(Rate104.logs 3 n + 1)^3*(n^2)^2 :=
  price_rate hc (by decide) charge lift price

theorem square_little_o {G : ℕ → Test} {C : ℕ} (hc : 1 ≤ C)
    (charge : Charge G C) (lift : Lift G) (price : Price 2 3) :
    ∀ b : ℕ, 1 ≤ b → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.log 2 (Nat.log 2 n)*(b*maxUnitCircleCount n)^3 < (n^2)^3 :=
  Rate104.rate_with_exponent hc (transfer hc charge lift) (window_price price)

#print axioms price_rate
#print axioms square_rate
#print axioms square_little_o
end Bridge104

end
/- End of Square104 -/

/- Start of BallPenalty -/
section



open MvPolynomial
noncomputable section
namespace Ball104

variable {ι τ : Type}

def embedSite : (ι ⊕ τ) → Nested ι (Vars ι τ) :=
  Sum.elim X (fun j => C (X (some (.inr j))))

def nest (P : MvPolynomial (ι ⊕ τ) ℝ) : Nested ι (Vars ι τ) :=
  eval₂ (baseRing ι _) embedSite P

theorem nest_degree (P : MvPolynomial (ι ⊕ τ) ℝ) :
    Bnd (nest P) P.totalDegree ∧ (nest P).totalDegree ≤ P.totalDegree := by
  apply nest_substitute
  · rintro (i|j)
    · exact Bnd.var i
    · exact Bnd.const _ (by simp)
  · rintro (i|j) <;> simp [embedSite]

theorem eval_nest (P : MvPolynomial (ι ⊕ τ) ℝ) (x : ι → ℝ) (b : Option ι → ℝ)
    (y : τ → ℝ) (L : ℝ) :
    eval x (MvPolynomial.map (eval (atPoint b y L)) (nest P)) =
      eval (Sum.elim x y) P := by
  unfold nest
  induction P using MvPolynomial.induction_on with
  | C a => simp [baseRing,eval₂_C]
  | add p q hp hq => simp [eval₂_add,hp,hq]
  | mul_X p j hp =>
    rw [eval₂_mul,map_mul,map_mul,map_mul,hp,eval₂_X]
    cases j <;> simp [embedSite,atPoint]

variable [Fintype ι]

def penalty (P : MvPolynomial (ι ⊕ τ) ℝ) : Nested ι (Vars ι τ) :=
  (∑ i : ι, (X i - C (X (some (.inl (some i)))))^6) +
    C (X none) * nest P - C (X (some (.inl none)))

def testPoint (ι τ : Type) : Vars ι τ → ℝ :=
  atPoint (fun i => i.elim 1 (fun _ => 0)) (fun _ => 0) 0

theorem normalized (P : MvPolynomial (ι ⊕ τ) ℝ) :
    MvPolynomial.map (eval (testPoint ι τ)) (penalty P) =
    (∑ i : ι, (X i : MvPolynomial ι ℝ)^6) - 1 := by
  simp [penalty,testPoint,atPoint]

theorem penalty_eval (P : MvPolynomial (ι ⊕ τ) ℝ) (x : ι → ℝ) (b : Option ι → ℝ)
    (y : τ → ℝ) (L : ℝ) :
    eval x (MvPolynomial.map (eval (atPoint b y L)) (penalty P)) =
      valCost b x + L * eval (Sum.elim x y) P - b none := by
  simp only [penalty,map_sub,map_add,map_sum,map_mul,map_pow,map_X,map_C,eval_X,eval_C,eval_nest]
  rfl

theorem penalty_degree (P : MvPolynomial (ι ⊕ τ) ℝ) (hp : P.totalDegree ≤ 4) :
    Bnd (penalty P) 6 ∧ (penalty P).totalDegree ≤ 6 := by
  obtain ⟨h,d⟩ := nest_degree P
  unfold penalty
  constructor
  · apply Bnd.sub
    · apply Bnd.add
      · apply Bnd.sum
        intro i _
        exact (Bnd.sub (n := 1) (Bnd.var i) (Bnd.const _ (by simp))).pow 6
      · apply (Bnd.mul (n := 1) (Bnd.const _ (by simp)) h).mono
        omega
    · exact Bnd.const _ (by simp)
  · apply le_trans (totalDegree_sub _ _)
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) (by simp)
    · apply totalDegree_finsetSum_le
      intro i _
      apply le_trans (totalDegree_pow _ _)
      exact Nat.mul_le_mul_left _ ((totalDegree_sub _ _).trans (by simp : _ ≤ 1))
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; omega)

#print axioms penalty_degree
#print axioms normalized
#print axioms penalty_eval
end Ball104

end
end
/- End of BallPenalty -/

/- Start of Pick104 -/
section


/-! # Weighted selection from the tree law -/
namespace Query104
open Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω]
variable {δ B r A u : ℝ} (T : Transition V V V δ)

def uncovered (w x : V → ℝ) := ∑ v, w v * (if x v = 0 then 1 else 0)

theorem extract {c L H R : ℝ} (Q : Law Ω) (Y : V → Ω → ℝ)
    (h : Good Q Y B c L H R) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ t, uncovered w (fun v => Y v t) ≤
      (∑ v, w v) * (c+H-1+2*L) := by
  have hm : ∀ i, Q.avg (fun t => if Y i t = 0 then 1 else 0) ≤ c+H-1+2*L := by
    intro i
    have m := zero_probability Q.p (Y i) Q.pos Q.total (h.avg i).1 (h.mom i)
    rw [sum_filter] at m
    simpa [Law.avg, mul_ite] using m
  let F := fun t => uncovered w (fun v => Y v t)
  have havg : Q.avg F ≤ (∑ v, w v)*(c+H-1+2*L) := by
    unfold F uncovered
    rw [Law.sum_avg, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Law.scale]
    exact mul_le_mul_of_nonneg_left (hm _) (hw _)
  have hex : (univ : Finset Ω).Nonempty := by
    by_contra hem
    have t := Q.total
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at t
    exact zero_ne_one t
  obtain ⟨t, _, ht⟩ := exists_min_image univ F hex
  exact ⟨t,(show F t ≤ Q.avg F by
    exact (Q.const (F t)).symm.le.trans (Q.le fun x => ht x (mem_univ _))).trans havg⟩

theorem select_tree (P : Law Ω) (X : V → Ω → ℝ)
    (hδ : 0 < δ) (hb : 0 < B) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ A)
    (b : ℕ) (hu : 2*δ*B^2 + ((1+r)^(2^b)+A*r)/B ≤ u)
    (h : Good P X B 1 0 (A*r) (r/δ))
    (Leaf : (V → ℝ) → Prop) (ok : ∀ x, Leaf (fun v => X v x))
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ y, Allowed T B Leaf b y ∧ uncovered w y ≤
      (∑ v, w v) * ((1+r)^(2^b)-1+(A-1)*r^(2^b) + 2*((2:ℝ)^b-1)*u) := by
  obtain ⟨Φ,inst,Q,Y,hg,hy⟩ := tree_law T P X hδ hb hr hr1 ha b hu h Leaf ok b le_rfl
  let _ : Fintype Φ := inst
  obtain ⟨t, ht⟩ := extract Q Y hg w hw
  refine ⟨_, hy t, ht.trans_eq ?_⟩
  unfold levelC levelZ levelL
  ring

#print axioms select_tree
end
end Query104

end
/- End of Pick104 -/

/- Start of DepthTrace5 -/
section


/-! Apply the finite prefix to the actual two endpoint law. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster



namespace Dial.FiniteTrace
open A0.D4 CapVal101
variable (m : FiniteTrace sl γ τ)

def horizontal (i:↥m.A) : ℝ :=
  axisX (functionPlaces m.b.base.K) m.b.base.m m.b.base.p m.x (m.r.q i) (m.r.u i) / m.h

theorem depth {k:ℕ} {N:ℝ} (big : 1000 ≤ N) (count : N ≤ (k:ℝ))
    (first : 1 ≤ root γ c 0) (low : root γ c 0 ≤ N)
    (paid : ∀ j<k, ¬ loss m.b m.r m.D c j m.x m.h) :
    m.μ.mass (fun i => N^3 < |m.horizontal i|) ≤ 1/N := by
  obtain ⟨j,hj,high,r⟩ := one_moment big count first low
  have bad := paid j hj
  let z := A0.D4.both (functionPlaces m.b.base.K) m.b.base.m m.b.base.p m.r.q m.r.u m.x
  have h : m.μ.mass (fun i => root γ c j ^ 2 * m.h < |z i|) ≤ (root γ c j)⁻¹ :=
    le_of_not_gt (fun g => bad ⟨m.pos,g⟩)
  apply le_trans _ (h.trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) high))
  apply m.μ.mono
  intro i hi
  unfold horizontal at hi
  rw [abs_div,abs_of_pos m.pos,lt_div_iff₀ m.pos] at hi
  unfold z A0.D4.both
  apply lt_of_lt_of_le _ (le_abs_self _)
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right r m.pos.le) hi).trans_le
    (le_add_of_nonneg_right (abs_nonneg _))

#print axioms depth
end Dial.FiniteTrace
end
end Erdos104C4.Bridge

end
/- End of DepthTrace5 -/

/- Start of TicketPrice5 -/
section

/-! Uniform prices at the mesh scales of Sections 9 and 10. -/
namespace Erdos104C4.Bridge.Dial
noncomputable section
set_option maxHeartbeats 1600000

variable {N c δ a γ q : ℝ} {k : ℕ}

theorem list_bound (big : 1000 ≤ N) (size : (k:ℝ) ≤ N^1612)
    (coarse : 1/N ≤ c/64) : 1/N^1614 ≤ listFee c k := by
  have p : 0<N := by linarith
  have one : 1 ≤ N := by linarith
  have step : (k:ℝ)+1 ≤ N^1613 := by
    rw [pow_succ]
    have h : 1 ≤ N^1612 := one_le_pow₀ one
    exact (add_le_add size h).trans (by
      rw [←mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc
    _ = 1/N^1613*(1/N) := by rw [div_mul_div_comm,one_mul,pow_succ]
    _ ≤ _ := mul_le_mul (one_div_le_one_div_of_le (by positivity) step)
      coarse (by positivity) (by positivity)

theorem axis_bound (big : 1000 ≤ N) (price : 1/N^1614 ≤ δ) (lo : 1/N^802 ≤ |q|) :
    1/N^6417 ≤ chargeAxis δ (1/N^4000) q := by
  have p : 0<N := by linarith
  have h : 1/N^6417 ≤ (1/N^1614*(1/N^4000)*(1/N^802))/12 := by
    rw [div_mul_div_comm,div_mul_div_comm,one_mul,one_mul,div_div,
        ←pow_add,←pow_add]
    exact one_div_le_one_div_of_le (by positivity) (by
      change N^6416 * 12 ≤ N^6417
      rw [pow_succ N 6416]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right price (by positivity)) lo
      (by positivity) (mul_nonneg (le_trans (by positivity) price) (by positivity))) (by norm_num))

theorem joint_bound (big : 1000 ≤ N) (price : 1/N^1614 ≤ δ) (t:Ticket)
    (l : 1/N^802 ≤ |t.a|) (u : 1/N^802 ≤ |t.u|) :
    1/N^2417 ≤ threshold t δ := by
  have p : 0<N := by linarith
  have ep := expense_pos t
  have h (x:ℝ) (m:1/N^802 ≤ |x|) : 1/|x| ≤ N^802 := by
    simpa using one_div_le_one_div_of_le (show 0<(1:ℝ)/N^802 by positivity) m
  have two : 4 * expense t ≤ 8*N^802 := by
    unfold expense
    linarith only [h _ l,h _ u]
  apply (le_div_iff₀ (by positivity : 0 < 4*expense t)).mpr
  refine le_trans (mul_le_mul_of_nonneg_left two (by positivity)) (le_trans ?_ price)
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_assoc,←pow_add,show 802+1614=2416 by decide,pow_succ N 2416,mul_comm (N^2416)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms list_bound
#print axioms axis_bound
#print axioms joint_bound
end
end Erdos104C4.Bridge.Dial

end
/- End of TicketPrice5 -/

/- Start of WindowSum5 -/
section

/-! The estimate for one window including the entire ticket error.
No equality of masses or reversal of an observed edge is required. -/
open Finset
open scoped Classical
noncomputable section
namespace Trace5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

variable {s : Finset γ}

theorem product_cost (r : Axis s α) (t : Axis s β) :
    8*(∑ i ∈ s, Real.sqrt (r.fee i)*Real.sqrt (t.fee i)) ≤ 3*(t.W*r.V+r.W*t.V) := by
  have a := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (r.fee i))
    (fun i => Real.sqrt (t.fee i))
  simp_rw [fun i => Real.sq_sqrt (fee_pos r i), fun i => Real.sq_sqrt (fee_pos t i)] at a
  have p : 0 ≤ ∑ i ∈ s, r.fee i := sum_nonneg fun i _ => fee_pos r i
  have q : 0 ≤ ∑ i ∈ s, t.fee i := sum_nonneg fun i _ => fee_pos t i
  have b := mul_le_mul r.bound t.bound (by positivity) (le_trans (by positivity) r.bound)
  have pos (u : Axis s α) : 0 ≤ u.W := sum_nonneg fun i _ => u.pos i
  have pr := pos r
  have pt : 0 ≤ t.W := sum_nonneg fun i _ => t.pos i
  have vr : 0 ≤ r.V := sum_nonneg fun _ _ => sq_nonneg _
  have vt : 0 ≤ t.V := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  nlinarith only [a,b,sq_nonneg (t.W*r.V-r.W*t.V)]

def ideal (r : Axis s α) (t : Axis s β) : ℝ := (t.W*r.V+r.W*t.V)/2

theorem window (r : Axis s α) (t : Axis s β) (m : γ → ℝ) (ε : ℝ)
    (h : ∀ g ∈ s, Four r t g (m g - 5*ε)) :
    (∑ i ∈ s, m i) ≤ 3/4*ideal r t + s.card*(5*ε) := by
  have a := sum_le_sum (s:=s) fun i hi => fee_max (h i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at a
  unfold ideal
  linarith only [a,product_cost r t]

theorem add_cells (r : Axis s α) (t : Axis s β) :
    (∑ i ∈ r.labels, ∑ j ∈ t.labels,
      r.mass i*t.mass j*(r.mass i+t.mass j)/2) = ideal r t := by
  have e (a b : ℝ) : a*b*(a+b)/2 = (a^2*b+a*b^2)/2 := by ring
  simp only [e,div_eq_mul_inv, sum_add_distrib,← mul_sum,← sum_mul,ideal,Axis.W,Axis.V]
  ring
#print axioms window
#print axioms add_cells
end Trace5

end
end
/- End of WindowSum5 -/

/- Start of BallResultant -/
section




open Filter Topology MvPolynomial
noncomputable section
namespace Ball104
open scoped Classical
variable {ι σ : Type} [Fintype ι]

def basic (ι : Type) [Fintype ι] : MvPolynomial ι ℝ :=
  (∑ i : ι, X i ^ 6) - 1

lemma basic_derivative (i : ι) :
    C (6⁻¹ : ℝ) * pderiv i (basic ι) = X i ^ 5 := by
  unfold basic
  rw [map_sub,pderiv_one,sub_zero,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_pow,pderiv_X_self,mul_one,← mul_assoc]
    have h : C (6⁻¹ : ℝ) * (↑(6 : ℕ) : MvPolynomial ι ℝ) = 1 := by
      have e : (↑(6 : ℕ) : MvPolynomial ι ℝ) = C (6:ℝ) := by
        simpa only [Nat.cast_ofNat] using (map_natCast (C : ℝ →+* MvPolynomial ι ℝ) 6).symm
      rw [e,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
    rw [h,one_mul]
  · intro j _ h
    rw [pderiv_pow,pderiv_X_of_ne h,mul_zero]
  · simp

lemma row_high {P : Nested ι σ} {v : σ → ℝ}
    (hn : MvPolynomial.map (eval v) P = basic ι)
    (m : Ix ι) (h : high m) (n : Ix ι) :
    eval v (coeff n.val (rowPoly P m)) = if m = n then 1 else 0 := by
  have hm : Finsupp.single h.choose 5 ≤ m.val := Finsupp.single_le_iff.mpr h.choose_spec
  rw [← coeff_map,rowPoly,dif_pos h,map_mul,map_monomial,map_one,map_mul,map_C,eval_C,
    ← pderiv_map,hn,basic_derivative,X_pow_eq_monomial,monomial_mul,tsub_add_cancel_of_le hm,
    one_mul,coeff_monomial]
  by_cases e : m = n
  · subst n; simp
  · have ne : m.val ≠ n.val := fun eq => e (Subtype.ext eq)
    simp [e,ne]

lemma row_low {P : Nested ι σ} {v : σ → ℝ}
    (hn : MvPolynomial.map (eval v) P = basic ι)
    (m : Ix ι) (h : ¬high m) (n : Ix ι) (hn' : ¬high n) :
    eval v (coeff n.val (rowPoly P m)) = if m = n then -1 else 0 := by
  rw [← coeff_map,rowPoly,dif_neg h,map_mul,map_monomial,map_one,hn,basic,
    mul_sub,mul_one,coeff_sub,Finset.mul_sum,coeff_sum]
  have he (i : ι) : m.val + Finsupp.single i 6 ≠ n.val := by
    intro hh
    refine hn' ⟨i,?_⟩
    rw [← hh,Finsupp.add_apply,Finsupp.single_eq_same]
    omega
  rw [Finset.sum_eq_zero]
  · rw [zero_sub,coeff_monomial]
    by_cases e : m = n
    · subst n; simp
    · have ne : m.val ≠ n.val := fun eq => e (Subtype.ext eq)
      simp [e,ne]
  · intro i _
    rw [X_pow_eq_monomial,monomial_mul,coeff_monomial]
    simp [he i]

theorem resultant (P : Nested ι σ) (v : σ → ℝ) (hn : MvPolynomial.map (eval v) P = basic ι)
    (hb : Bnd P 6) (hd : P.totalDegree ≤ 6) :
    ∃ D : MvPolynomial σ ℝ, D ≠ 0 ∧ D.totalDegree ≤ 6 * (4 * Fintype.card ι + 7)^Fintype.card ι ∧
      ∀ (z : σ → ℝ) (x : ι → ℝ), eval x (MvPolynomial.map (eval z) P) = 0 →
      (∀ w, eval x (MvPolynomial.map (eval z) P) ≤ eval w (MvPolynomial.map (eval z) P)) →
      eval z D = 0 := by
  let M : Matrix (Ix ι) (Ix ι) (MvPolynomial σ ℝ) := fun m n => coeff n.val (rowPoly P m)
  obtain ⟨ne,d,zero⟩ := matrix_certificate M high v 6
    (fun m n => row_bounds hb m n.val) (row_high hn) (row_low hn)
  refine ⟨M.det,ne,d.trans ?_,?_⟩
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ index_bound
  · intro z x hz hmin
    apply zero z _ (basis_ne x)
    intro i
    exact (row_eval hd z i x).trans (row_vanish P z i x hz hmin)

theorem projection {τ : Type} [Fintype τ]
    (P : MvPolynomial (ι ⊕ τ) ℝ) (hp : P.totalDegree ≤ 4)
    (hpos : ∀ (w : ι → ℝ) (y : τ → ℝ), 0 ≤ eval (Sum.elim w y) P) :
    ∃ g : MvPolynomial τ ℝ, g ≠ 0 ∧
      g.totalDegree ≤ 6 * (4 * Fintype.card ι + 7)^Fintype.card ι ∧
      ∀ (x : ι → ℝ) (y : τ → ℝ), eval (Sum.elim x y) P = 0 → eval y g ≠ 0 →
        ∀ U ∈ nhds x, {y' | ∃ z ∈ U, eval (Sum.elim z y') P = 0} ∈ nhds y := by
  let H (w : ι → ℝ) (y : τ → ℝ) := eval (Sum.elim w y) P
  have hcont : Continuous (Function.uncurry H) := by
    have ha : Continuous (fun a : (ι → ℝ) × (τ → ℝ) => Sum.elim a.1 a.2) := by
      apply continuous_pi
      rintro (i|j)
      · exact (continuous_apply i).comp continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    exact (continuous_eval P).comp ha
  obtain ⟨hb,hd⟩ := penalty_degree P hp
  obtain ⟨D,ne,d,c⟩ :=
    resultant (penalty P) (testPoint ι τ) (normalized P) hb hd
  have he : Cert H D := by
    intro b y L x hz hm
    apply c _ x
    · rw [penalty_eval,sub_eq_zero]
      exact hz
    · intro w
      rw [penalty_eval,penalty_eval]
      exact sub_le_sub (hm w) le_rfl
  obtain ⟨g,hg,dg,l⟩ := from_certificate H hcont hpos ne he
  exact ⟨g,hg,dg.trans d,l⟩

#print axioms resultant
#print axioms projection
end Ball104

end
end
/- End of BallResultant -/

/- Start of Batch104 -/
section



/-!
# A finite coverage theorem for class sampling
-/

namespace Query104
open Finset
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω]
variable {δ B H R A r u : ℝ} (T : Transition V V V δ)
variable [DecidableEq Ω] (P : Law Ω) (tag : V → Ω)

/-- Nonzero sites are supplied by at most m selected classes. -/
def Supplied (m : ℕ) (x : V → ℝ) :=
  ∃ L : Finset Ω, L.card ≤ m ∧ ∀ v, x v ≠ 0 → tag v ∈ L

omit [Fintype V] [Fintype Ω] in
lemma join_batch {m : ℕ} {x y : V → ℝ}
    (hx : Supplied tag m x) (hy : Supplied tag m y) :
    Supplied tag (m*2) (fun i => blend (x i) (y i)) := by
  obtain ⟨S,hs,cs⟩ := hx
  obtain ⟨U,hu,cu⟩ := hy
  refine ⟨S ∪ U, ?_, ?_⟩
  · have := card_union_le S U
    omega
  · intro v hv
    rw [mem_union]
    by_cases h : x v ≠ 0
    · exact Or.inl (cs v h)
    · push Not at h
      exact Or.inr (cu v (by intro hh; simp [blend, h, hh] at hv))

theorem batch_exists (g : Good P (draw P tag) B 1 0 H R) (k : ℕ) :
    ∃ (Φ : Type) (inst : Fintype Φ), letI := inst
      ∃ (Q : Law Φ) (X : V → Φ → ℝ),
        Good Q X B 1 0 (H/2^k) (R/2^k) ∧
        ∀ t, Supplied tag (2^k) (fun v => X v t) := by
  induction k with
  | zero =>
    refine ⟨Ω, inferInstance, P, draw P tag, by simpa using g, ?_⟩
    intro t
    refine ⟨{t},by simp,?_⟩
    intro v hv
    by_cases h : t = tag v
    · simp [h]
    · simp [draw, h] at hv
  | succ k ih =>
    obtain ⟨Φ,inst,Q,X,gq,ok⟩ := ih
    let _ : Fintype Φ := inst
    refine ⟨Φ × Φ, inferInstance, Q.pair Q, doubles X, ?_, ?_⟩
    · simpa only [pow_succ, div_mul_eq_div_div] using gq.double
    · intro t
      rw [pow_succ]
      exact join_batch tag (ok t.1) (ok t.2)

/-- Recover a site by three different positive pairs in the two child roles. -/
def Ready (L : Finset Ω) : ℕ → V → Prop
  | 0, v => tag v ∈ L
  | b+1, v => ∃ S : Finset (V × V), 3 ≤ S.card ∧ ∀ a ∈ S,
      0 < T.K v a.1 a.2 ∧ Ready L b a.1 ∧ Ready L b a.2

omit [Fintype Ω] [DecidableEq Ω] in
lemma ready_mono {L U : Finset Ω} (sub : L ⊆ U) (b : ℕ) (v : V)
    (h : Ready T tag L b v) : Ready T tag U b v := by
  induction b generalizing v with
  | zero => exact sub h
  | succ b ih =>
    rw [Ready] at h ⊢
    obtain ⟨S,hs,h⟩ := h
    exact ⟨S,hs,fun a ha => ⟨(h a ha).1, ih _ (h a ha).2.1, ih _ (h a ha).2.2⟩⟩

theorem witness {m b : ℕ} {x : V → ℝ}
    (h : Allowed T B (Supplied tag m) b x) :
    ∃ L : Finset Ω, L.card ≤ 2^b*m ∧ ∀ i, x i ≠ 0 → Ready T tag L b i := by
  induction h with
  | base x hx =>
    obtain ⟨L,hL,ok⟩ := hx
    exact ⟨L, by simpa using hL, fun i hi => by rw [Ready]; exact ok _ hi⟩
  | @next b x y _ _ hx hy =>
    obtain ⟨L,hL,okL⟩ := hx
    obtain ⟨U,hU,okU⟩ := hy
    refine ⟨L ∪ U, ?_, ?_⟩
    · rw [pow_succ, mul_right_comm]
      have := card_union_le L U
      omega
    · intro v hv
      have hh : 3 ≤ (active T v x y).card := by
        by_contra hn
        simp [update,hn] at hv
      rw [Ready]
      refine ⟨_,hh,?_⟩
      rintro ⟨i,j⟩ hp
      have hpos : 0 < T.K v i j * (x i * y j) := (mem_filter.mp hp).2
      have hK := (T.pos v i j).lt_of_ne (by intro he; simp [← he] at hpos)
      exact ⟨hK, ready_mono T tag subset_union_left _ _ (okL i (by
        intro hzero; simp [hzero] at hpos)),
        ready_mono T tag subset_union_right _ _ (okU j (by
          intro hzero; simp [hzero] at hpos))⟩

theorem sample_classes
    (hp : ∀ i, 0 < P.p (tag i)) (hb : 0 < B)
    (hcut : H ≤ B) (hmax : ∀ i, (P.p (tag i))⁻¹ ≤ H)
    (hd : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ R * P.p (tag i))
    (hδ : 0 < δ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ A)
    (k b : ℕ) (hu : 2*δ*B^2 + ((1+r)^(2^b)+A*r)/B ≤ u)
    (hH : H/2^k = A*r) (hR : R/2^k = r/δ)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ L : Finset Ω, L.card ≤ 2^b*2^k ∧
      ∃ y, (∀ i, y i ≠ 0 → Ready T tag L b i) ∧ uncovered w y ≤
      (∑ v, w v) * ((1+r)^(2^b)-1+(A-1)*r^(2^b) + 2*((2:ℝ)^b-1)*u) := by
  have g := one_draw P tag hp hb.le hcut hmax hd
  obtain ⟨Φ,inst,Q,X,hx,ok⟩ := batch_exists P tag g k
  let _ : Fintype Φ := inst
  rw [hH,hR] at hx
  obtain ⟨y, tree, cost⟩ := select_tree T Q X hδ hb hr hr1 ha b hu hx
    (Supplied tag (2^k)) ok w hw
  obtain ⟨L,sz,ready⟩ := witness T tag tree
  exact ⟨L,sz,y,ready,cost⟩

#print axioms sample_classes
end
end Query104

end
/- End of Batch104 -/

/- Start of GuardOne5 -/
section

/-! The two prices are independent of the number of requests. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial


set_option maxHeartbeats 900000
theorem mesh_width {N a q:ℝ} (big : 1000 ≤ N)
    (ba : base γ ≤ N^4) (ha : 0 < a) (ra : 1/a ≤ N/16000) (hi : |q| ≤ N^3+3) :
    guardWidth γ a q ≤ N^8 := by
  have p : 0<N := by linarith
  have v : 4 ≤ N^3 := (by linarith : 4 ≤ N).trans (le_self_pow₀ (by linarith) (by decide))
  have ad : |q|+1 ≤ 2*N^3 := by linarith
  have nn := (base_pos γ).le
  calc
    _ = 8*(|q|+1)*base γ * (1/a) := by unfold guardWidth; ring
    _ ≤ 8*(2*N^3)*N^4*(N/16000) := by gcongr
    _ = N^8/1000 := by ring
    _ ≤ N^8 := div_le_self (by positivity) (by norm_num)



variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


def OnMesh (N:ℝ) (t:Ticket) : Prop :=
  t.η = 1/N^4000 ∧ ∀ q, q = t.a ∨ q = t.u → 1/N^802 ≤ |q| ∧ |q| ≤ N^3+3

theorem mesh_order {N a:ℝ} {t:Ticket} {k:ℕ}
    (big:1000≤N) (ba : base γ ≤ N^4) (ha : 0 < a) (ra : 1/a ≤ N/16000)
    (size : (k:ℝ) ≤ N^1612) (coarse : 1/N ≤ c/64) (ok:OnMesh N t)
    (ax : Budget b r D (N^8) (1/N^6417))
    (strip : Strip.Both b r S (flat A D.links) (1/N^4000) (1/N^2417)) :
    Order b r D S a (listFee c k) t := by
  have price := list_bound big size coarse
  refine from_two b r D ax strip ok.1 ?_
    (joint_bound big price t (ok.2 _ (.inl rfl)).1 (ok.2 _ (.inr rfl)).1)
  intro q m
  exact ⟨mesh_width big ba ha ra (ok.2 _ m).2, axis_bound big price (ok.2 _ m).1⟩
#print axioms mesh_width
#print axioms mesh_order
end Dial
end
end Erdos104C4.Bridge

end
/- End of GuardOne5 -/

/- Start of PitchAgain5 -/
section

/- Reuse the earlier Pitch104 scalar estimates on the same weighted windows. -/

/-! # The last weighted estimate in the finite pitch argument

D and E denote the large and small chord masses, respectively.
Per-window upper and lower estimates are inputs.
-/

open Finset
namespace Pitch104

variable {ι : Type*}

/-- Weighted Cauchy inequality in tangent-line form, including zero total mass. -/
theorem weighted (s : Finset ι) (m u : ι → ℝ) (p : ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) :
    2*p*(∑ i ∈ s, m i*u i) - p^2*(∑ i ∈ s, m i) ≤ ∑ i ∈ s, m i*(u i)^2 := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i hi => by
    nlinarith [mul_nonneg (hm i hi) (sq_nonneg (u i - p))]

/-- The moment bound needed for the sum of third powers on a single axis. -/
theorem axis (s : Finset ι) (a : ι → ℝ) (u : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (eq : (∑ i ∈ s, (a i)^2) = (∑ i ∈ s, a i)*u)
    (mass : (∑ i ∈ s, a i) ≤ 1) :
    (∑ i ∈ s, a i)*(∑ i ∈ s, (a i)^2) - (∑ i ∈ s, (a i)^3)
      ≤ (∑ i ∈ s, a i)^2*u*(1-u) := by
  have hv := weighted s a a u ha
  simp only [← pow_two, show ∀ x : ℝ, x*x^2=x^3 from fun x => by ring] at hv
  rw [eq] at hv ⊢
  have h0 := sum_nonneg ha
  nlinarith [mul_nonneg (sq_nonneg u) (mul_nonneg h0 (sub_nonneg.mpr mass))]

theorem close (s : Finset ι) (m u : ι → ℝ) {D E C N : ℝ}
    (hd : 0 ≤ D) (hd' : D ≤ 1) (hc : 1 ≤ C) (hn : 1 ≤ N)
    (hm : ∀ i ∈ s, 0 ≤ m i)
    (mass : (∑ i ∈ s, m i) ≤ 1 + (1/N)^2)
    (small : (∑ i ∈ s, m i*u i) ≤ E + (1/N)^2)
    (large : D ≤ (∑ i ∈ s, m i*u i*(1-u i)) + 12*C/N) :
    D + D^2 - E ≤ 38*C/N := by
  have hN : 0 < N := by linarith
  have hC : 0 < C := by linarith
  have fee : (1/N)^2 ≤ C/N := by
    field_simp
    nlinarith
  have h : (∑ i ∈ s, m i*u i*(1-u i)) =
      (∑ i ∈ s, m i*u i) - ∑ i ∈ s, m i*(u i)^2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,mul_div_assoc] at large
  rw [mul_div_assoc]
  have p : 0 ≤ ∑ i ∈ s, m i*(u i)^2 := sum_nonneg fun i hi =>
    mul_nonneg (hm i hi) (sq_nonneg _)
  have w : D - 12*(C/N) ≤ ∑ i ∈ s, m i*u i := by linarith
  have d1 : D^2 ≤ 1 := by nlinarith
  linarith [weighted s m u D hm, mul_le_mul_of_nonneg_left w hd,
    mul_le_mul_of_nonneg_left mass (sq_nonneg D),
    mul_le_mul_of_nonneg_right d1 (sq_nonneg (1/N)),
    mul_le_mul_of_nonneg_right hd' (show 0 ≤ C/N by positivity)]

#print axioms axis
#print axioms close
end Pitch104

end
/- End of PitchAgain5 -/

/- Start of Active104 -/
section


/-! A polynomial for a maximum at a minimizing point.
The active equations alone suffice if their private coordinates lift locally. -/

open Set Filter Topology MvPolynomial
noncomputable section
namespace Minimax104

variable {ι τ I X : Type} [Fintype ι] [Fintype τ] [Fintype I] [TopologicalSpace X]

def Captures (P : MvPolynomial (ι ⊕ τ) ℝ) (w₀ : ι → ℝ) (y : ℝ → τ → ℝ)
    (K : I → X → ℝ) (x : X) (q : ℝ) : Prop :=
  eval (Sum.elim w₀ (y q)) P = 0 ∧
  ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 w₀, ∀ w ∈ U, ∀ b < q,
    eval (Sum.elim w (y b)) P = 0 →
    ∃ z ∈ V, ∀ i, K i x = q → K i z ≤ b

/-- A single polynomial for every minimum represented by this template.
No convexity, uniqueness of minimizer or regularity of the feasible set is assumed. -/
theorem active_polynomial (P : MvPolynomial (ι ⊕ τ) ℝ) (hp : P.totalDegree ≤ 4)
    (hpos : ∀ (w : ι → ℝ) (y : τ → ℝ), 0 ≤ eval (Sum.elim w y) P) :
    ∃ g : MvPolynomial τ ℝ, g ≠ 0 ∧
      g.totalDegree ≤ 6 * (4 * Fintype.card ι + 7)^Fintype.card ι ∧
      ∀ (w₀ : ι → ℝ) (y : ℝ → τ → ℝ) (K : I → X → ℝ) (x : X) (q : ℝ),
        Continuous y → (∀ i, Continuous (K i)) →
        (∀ i, K i x ≤ q) → (∀ z, ∃ i, q ≤ K i z) →
        Captures P w₀ y K x q → eval (y q) g = 0 := by
  obtain ⟨g,ng,dg,op⟩ := Ball104.projection P hp hpos
  refine ⟨g,ng,dg,?_⟩
  intro w₀ y K x q hy hc hmax hmin rep
  by_contra bad
  let V := {z : X | ∀ i, K i x ≠ q → K i z < q}
  have hv : V ∈ 𝓝 x := by
    change ∀ᶠ z in 𝓝 x, ∀ i, K i x ≠ q → K i z < q
    refine eventually_all.mpr (fun i => ?_)
    by_cases e : K i x = q
    · exact Eventually.of_forall (fun _ a => False.elim (a e))
    have h : ∀ᶠ z in 𝓝 x, K i z < q :=
      (isOpen_lt (hc i) continuous_const).mem_nhds (lt_of_le_of_ne (hmax i) e)
    filter_upwards [h] with z hz using fun _ => hz
  obtain ⟨U,hu,go⟩ := rep.2 V hv
  have near := op w₀ (y q) rep.1 bad U hu
  have ev : ∀ᶠ b in 𝓝[<] q, y b ∈ {y' | ∃ z ∈ U, eval (Sum.elim z y') P = 0} :=
    ((hy.continuousAt.continuousWithinAt : ContinuousWithinAt y (Iio q) q).eventually near)
  obtain ⟨b,⟨w,hw,zero⟩,lt⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨z,hz,hit⟩ := go w hw b lt zero
  obtain ⟨i,hi⟩ := hmin z
  by_cases e : K i x = q
  · exact (not_le_of_gt (show b < q from lt)) (hi.trans (hit i e))
  · exact (not_lt_of_ge hi) (hz i e)

#print axioms active_polynomial
end Minimax104

end
end
/- End of Active104 -/

/- Start of BallFamily -/
section



/-! A single test polynomial for all patterns on a fixed set of slots. -/

open Set Filter Topology MvPolynomial
noncomputable section
namespace Ball104

variable {ι I : Type} [Fintype ι] [Fintype I]

def degreeLimit (s m : ℕ) : ℕ := (2^m * m) * (6 * (4*s+7)^s)

abbrev ShapePoly := MvPolynomial (Fin 2) ℝ
abbrev Law (ι : Type) := MvPolynomial (ι ⊕ Fin 2) ℝ

def Universal (A : Finset I → Set (ι → ℝ)) (S : I → (ι → ℝ) → Fin 2 → ℝ)
    (g : ShapePoly) :=
  ∀ (J : Finset I) (x : ι → ℝ), x ∈ A J → (∀ i ∈ J, eval (S i x) g ≠ 0) →
    ∀ O ∈ 𝓝 x, ∃ w ∈ O ∩ A J, ∀ i ∈ J, AlgebraicIndependent ℚ (S i w)

theorem uniform_test (A : Finset I → Set (ι → ℝ)) (S : I → (ι → ℝ) → Fin 2 → ℝ)
    (p : Finset I → I → Law ι) (hc : ∀ J, IsClosed (A J))
    (hs : ∀ i, Continuous (S i)) (hd : ∀ J i, (p J i).totalDegree ≤ 4)
    (hn : ∀ J i w y, 0 ≤ eval (Sum.elim w y) (p J i))
    (he : ∀ J i w y, eval (Sum.elim w y) (p J i) = 0 ↔ w ∈ A J ∧ S i w = y) :
    ∃ G : ShapePoly, G ≠ 0 ∧ G.totalDegree ≤ degreeLimit (Fintype.card ι) (Fintype.card I) ∧
      Universal A S G := by
  classical
  let T := Finset I × I
  have hp (t : T) := projection (p t.1 t.2) (hd _ _) (hn _ _)
  choose g hg dg ag using hp
  let G := ∏ t : T, g t
  refine ⟨G,Finset.prod_ne_zero_iff.mpr (fun i _ => hg i),?_,?_⟩
  · apply le_trans (totalDegree_finsetProd _ _)
    apply le_trans (Finset.sum_le_sum (fun t _ => dg t))
    simp [T,degreeLimit,Fintype.card_prod,Fintype.card_finset]
  intro J x hx pass O ho
  obtain ⟨V,hV,hv,hxv⟩ := mem_nhds_iff.mp ho
  let B : Set (ι → ℝ) := ⋂ i : J, {w | eval (S i.val w) G ≠ 0}
  have hb : IsOpen B := isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_eval G).comp (hs i.val)) continuous_const
  have xb : x ∈ B := mem_iInter.mpr (fun i => pass _ i.property)
  have op (z : ι → ℝ) (hz : z ∈ A J) (go : z ∈ V ∩ B)
      (i : J) (U : Set (ι → ℝ)) (hu : U ∈ 𝓝 z) :
      {y | ∃ w ∈ U ∩ A J, S i.val w = y} ∈ 𝓝 (S i.val z) := by
    have gp : eval (S i.val z) G ≠ 0 := mem_iInter.mp go.2 i
    unfold G at gp
    rw [map_prod,Finset.prod_ne_zero_iff] at gp
    have loc := ag (J,i.val) z (S i.val z) ((he _ _ _ _).mpr ⟨hz,rfl⟩)
      (gp _ (Finset.mem_univ _)) U hu
    apply mem_of_superset loc
    rintro y ⟨w,wu,hw⟩
    obtain ⟨wa,ws⟩ := (he _ _ _ _).mp hw
    exact ⟨w,⟨wu,wa⟩,ws⟩
  obtain ⟨w,⟨wa,wv,_⟩,hw⟩ :=
    chart_dense (A J) (V ∩ B) (hc J) (hv.inter hb) ⟨x,hx,hxv,xb⟩
      (fun w (i : J) => S i.val w) (fun i => hs i.val) op
  exact ⟨w,⟨hV wv,wa⟩,fun i h => hw ⟨i,h⟩⟩

lemma real_test (g : ShapePoly) (hg : g ≠ 0) :
    ∃ G : Bridge104.Test, G ≠ 0 ∧ G.totalDegree ≤ g.totalDegree ∧
      ∀ y : Fin 2 → ℝ, eval (fun j => (y j : ℂ)) G ≠ 0 → eval y g ≠ 0 := by
  let f := Complex.ofRealHom
  refine ⟨MvPolynomial.map f g,?_,?_,?_⟩
  · intro h
    apply hg
    ext i
    have hc := congrArg (coeff i) h
    rw [coeff_map,coeff_zero] at hc
    rw [coeff_zero]
    exact Complex.ofReal_injective (hc.trans (map_zero f).symm)
  · rw [totalDegree,Finset.sup_le_iff]
    intro j hj
    apply le_totalDegree
    rw [mem_support_iff] at hj ⊢
    intro hh
    apply hj
    rw [coeff_map,hh,map_zero]
  · intro y hy h
    apply hy
    change eval (f ∘ y) _ = 0
    rw [← map_eval,h,map_zero]

#print axioms uniform_test
#print axioms real_test
end Ball104

end
end
/- End of BallFamily -/

/- Start of Ties104 -/
section

/-! More tied costs than input dimensions cannot realize an open set of offsets. -/
open Set Filter Topology MvPolynomial MeasureTheory
noncomputable section
namespace Minimax104

variable {ι τ : Type} [Fintype ι] [Fintype τ]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem tied_polynomial (P : MvPolynomial (ι ⊕ τ) ℝ) (hp : P.totalDegree ≤ 4)
    (hpos : ∀ (w : ι → ℝ) (y : τ → ℝ), 0 ≤ eval (Sum.elim w y) P) :
    ∃ g : MvPolynomial τ ℝ, g ≠ 0 ∧
      g.totalDegree ≤ 6 * (4 * Fintype.card ι + 7)^Fintype.card ι ∧
      ∀ (w₀ : ι → ℝ) (y : F → τ → ℝ) (b : F) (V : Set E) (f : E → F),
      Continuous y → Convex ℝ V → ContDiffOn ℝ 1 f V →
      Module.finrank ℝ E < Module.finrank ℝ F →
      eval (Sum.elim w₀ (y b)) P = 0 →
      (∃ U ∈ 𝓝 w₀, ∀ w ∈ U, ∀ b' : F, eval (Sum.elim w (y b')) P = 0 → b' ∈ f '' V) →
      eval (y b) g = 0 := by
  obtain ⟨g,ng,dg,op⟩ := Ball104.projection P hp hpos
  refine ⟨g,ng,dg,?_⟩
  rintro w₀ y b V f hy cv hf small zero ⟨U,hu,lift⟩
  by_contra bad
  have near := op w₀ (y b) zero bad U hu
  have image : f '' V ∈ 𝓝 b := by
    apply Filter.mem_of_superset (hy.continuousAt.preimage_mem_nhds near)
    rintro b' ⟨w,hw,eq⟩
    exact lift w hw b' eq
  have upper := (hf.dimH_image_le cv (show V ⊆ V from Subset.rfl)).trans
    (dimH_mono (subset_univ V))
  rw [Real.dimH_of_mem_nhds image,Real.dimH_univ_eq_finrank] at upper
  have contra : Module.finrank ℝ F ≤ Module.finrank ℝ E := by exact_mod_cast upper
  exact (not_le_of_gt small) contra

#print axioms tied_polynomial
end Minimax104

end
end
/- End of Ties104 -/

/- Start of Rows104 -/
section


/-!
# From a partial Latin relation to the three transition estimates

Take the disjoint union V of the three roles and include the three cyclic
rotations of each triple. Every two coordinates determine at most one row.
-/
namespace Query104
open Finset
noncomputable section

variable {V Ω : Type} [Fintype V]

structure Rows (V : Type) where
  has : V → V → V → Bool
  ij : ∀ {v w i j}, has v i j → has w i j → v = w
  vi : ∀ {v i j l}, has v i j → has v i l → j = l
  vj : ∀ {v i j k}, has v i j → has v k j → i = k

variable (E : Rows V)
def Rows.degree (v : V) : ℝ :=
  ∑ i, ∑ j, if E.has v i j then (1:ℝ) else 0

def Rows.enough (δ : ℝ) := ∀ v, 1 ≤ δ * E.degree v

lemma one_entry {s : V → Bool} {a : V → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hu : ∀ i j, s i → s j → i = j) (hb : ∀ i, a i ≤ δ) :
    (∑ i, if s i then a i else 0) ≤ δ := by
  by_cases h : ∃ i, s i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · simpa [hi] using hb i
    · intro j _ hne
      have : ¬s j := fun h => hne (hu j i h hi)
      simp [this]
    · simp
  · push Not at h
    simpa [h] using hd

variable {δ : ℝ}
lemma Rows.degree_pos (hd : 0 < δ) (h : E.enough δ) (v : V) : 0 < E.degree v := by
  by_contra! hz
  linarith [h v,mul_nonpos_of_nonneg_of_nonpos hd.le hz]

lemma Rows.limit (hd : 0 < δ) (h : E.enough δ) (v : V) : (E.degree v)⁻¹ ≤ δ := by
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (E.degree_pos hd h v)).mpr (h v)

def Rows.prob (hd : 0 < δ) (h : E.enough δ) : Transition V V V δ where
  K v i j := if E.has v i j then (E.degree v)⁻¹ else 0
  pos v i j := by
    split
    · exact inv_nonneg.mpr (E.degree_pos hd h v).le
    · exact le_rfl
  mass v := by
    calc
      _ = E.degree v * (E.degree v)⁻¹ := by
        conv => rhs; lhs; unfold Rows.degree
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        split <;> simp
      _ = _ := mul_inv_cancel₀ (E.degree_pos hd h v).ne'
  left v i := one_entry (s := E.has v i) (a := fun _ => (E.degree v)⁻¹) hd.le
    (fun _ _ h1 h2 => E.vi h1 h2) (fun _ => E.limit hd h v)
  right v j := one_entry (s := fun i => E.has v i j) (a := fun _ => (E.degree v)⁻¹) hd.le
    (fun _ _ h1 h2 => E.vj h1 h2) (fun _ => E.limit hd h v)
  pairs i j := one_entry (s := fun v => E.has v i j) (a := fun v => (E.degree v)⁻¹) hd.le
    (fun _ _ h1 h2 => E.ij h1 h2) (E.limit hd h)

variable (tag : V → Ω)
def Known (L : Finset Ω) : ℕ → V → Prop
  | 0, v => tag v ∈ L
  | b+1, v => ∃ S : Finset (V × V), 3 ≤ S.card ∧ ∀ a ∈ S,
      E.has v a.1 a.2 ∧ Known L b a.1 ∧ Known L b a.2

theorem ready_known (hd : 0 < δ) (h : E.enough δ) (L : Finset Ω)
    (b : ℕ) (v : V) (hr : Ready (E.prob hd h) tag L b v) :
    Known E tag L b v := by
  induction b generalizing v with
  | zero => exact hr
  | succ b ih =>
    rw [Ready] at hr
    rw [Known]
    obtain ⟨S,hs,hp⟩ := hr
    refine ⟨S,hs,?_⟩
    intro pair hpair
    obtain ⟨hk,hi,hj⟩ := hp pair hpair
    refine ⟨?_,ih _ hi,ih _ hj⟩
    by_contra hbad
    simp [Rows.prob,hbad] at hk

#print axioms Rows.prob
#print axioms ready_known
end
end Query104

end
/- End of Rows104 -/

/- Start of TreeFee104 -/
section


/-!
# Numerical specialization of the recovery bound

The site count parameter is z^12, the cap z^4, the entry bound z^3,
and t is the number of leaves in the binary tree.
-/
namespace Query104
open Finset
noncomputable section

lemma small_power {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : (n:ℝ)*s ≤ 1/2) :
    (1+s)^n ≤ 1+2*n*s := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hns : (n:ℝ)*s ≤ 1/2 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih hns) (by positivity : 0 ≤ 1+s)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hns hs]

variable {z D r : ℝ}

lemma preliminary {t : ℕ} (ht : 2 ≤ (t:ℝ)) (hz : (t:ℝ)^4 ≤ z)
    (hr : 0 ≤ r) (hr4 : (t:ℝ)^4 * r ≤ 1) :
    1 ≤ z ∧ r ≤ 1/2 ∧ (1+r)^t ≤ 2 ∧ (1+r)^t-1 ≤ 2/(t:ℝ)^3 := by
  have ht1 : (1:ℝ) ≤ t := by linarith
  have h13 : (t:ℝ) ≤ (t:ℝ)^3 := by
    simpa using pow_le_pow_right₀ ht1 (by decide : 1 ≤ 3)
  have h14 : (t:ℝ) ≤ (t:ℝ)^4 := by
    simpa using pow_le_pow_right₀ ht1 (by decide : 1 ≤ 4)
  have htr : (t:ℝ)*r ≤ 1/2 := by
    have hs : 2*(t:ℝ) ≤ (t:ℝ)^4 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (ht.trans h13) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hs hr]
  have hp := small_power hr t htr
  refine ⟨ht1.trans (h14.trans hz), ?_, by linarith, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right ht1 hr]
  · rw [le_div_iff₀ (pow_pos (by linarith : 0 < (t:ℝ)) 3)]
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t:ℝ)^3)]

lemma fee_bound {t : ℕ} (hz : 1 ≤ z) (hd : 1 ≤ D) (hdz : D ≤ z^2)
    (hr1 : r ≤ 1) (hp : (1+r)^t ≤ 2) :
    2*(D/z^12)*(z^4)^2 + ((1+r)^t + z^3/D*r)/z^4 ≤ 5/z := by
  have hz0 : 0 < z := by linarith
  have hd0 : 0 < D := by linarith
  have hA : z^3/D ≤ z^3 := (div_le_iff₀ hd0).mpr (le_mul_of_one_le_right (by positivity) hd)
  have hAr : z^3/D*r ≤ z^3 :=
    (mul_le_of_le_one_right (by positivity) hr1).trans hA
  have ha : (1+r)^t + z^3/D*r ≤ 3*z^3 := by
    linarith [one_le_pow₀ hz (n := 3)]
  have h1 : 2*(D/z^12)*(z^4)^2 ≤ 2/z := by
    calc
      _ = 2*D/z^4 := by field_simp
      _ ≤ 2*z^3/z^4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdz.trans (pow_le_pow_right₀ hz (by decide : 2 ≤ 3))) (by norm_num))
          (by positivity)
      _ = _ := by field_simp
  refine (add_le_add h1 (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ z^4))).trans ?_
  field_simp
  norm_num

lemma error_bound {t : ℕ} (ht : 2 ≤ (t:ℝ)) (hz : (t:ℝ)^4 ≤ z)
    (hn : z^12 ≤ (2:ℝ)^t) (hd : 1 ≤ D)
    (hr : 0 ≤ r) (hr4 : (t:ℝ)^4 * r ≤ 1) :
    (1+r)^t-1 + (z^3/D-1)*r^t + 2*((t:ℝ)-1)*(5/z) ≤ 13/(t:ℝ)^3 := by
  obtain ⟨hz1,hr1,_,hfirst⟩ := preliminary ht hz hr hr4
  have ht0 : 0 < (t:ℝ) := by linarith
  have hz0 : 0 < z := by linarith
  have hd0 : 0 < D := by linarith
  have htz : (t:ℝ)^3 ≤ z := (pow_le_pow_right₀ (by linarith : 1 ≤ (t:ℝ))
    (by decide : 3 ≤ 4)).trans hz
  have hA : z^3/D ≤ z^3 := (div_le_iff₀ hd0).mpr (le_mul_of_one_le_right (by positivity) hd)
  have h1 : (z^3/D-1)*r^t ≤ 1/(t:ℝ)^3 := by
    calc
      _ ≤ z^3*(1/2:ℝ)^t := mul_le_mul (by linarith) (pow_le_pow_left₀ hr hr1 _)
        (by positivity) (by positivity)
      _ = z^3 / 2^t := by rw [div_pow,one_pow,← div_eq_mul_one_div]
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc
          _ ≤ z^3*z := mul_le_mul_of_nonneg_left htz (by positivity)
          _ = z^4 := by ring
          _ ≤ _ := (pow_le_pow_right₀ hz1 (by decide : 4 ≤ 12)).trans hn
  have h2 : 2*((t:ℝ)-1)*(5/z) ≤ 10/(t:ℝ)^3 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hz0 (by positivity)]
    linarith [show 0 ≤ (t:ℝ)^3 by positivity]
  exact (add_le_add (add_le_add hfirst h1) h2).trans_eq (by ring)

#print axioms fee_bound
#print axioms error_bound
end
end Query104

end
/- End of TreeFee104 -/

/- Start of ScaleOne5 -/
section

/-! All mesh requirements from one size inequality, at the manuscript scale.
The real number N may be any upper rounding of the stated expression. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104
noncomputable section
set_option maxHeartbeats 1400000

def costC (γ:ℝ) : ℝ := max 1 (1/γ^2)
def gapRequest (γ a c:ℝ) : ℝ := a*c/(16*base γ)

structure MeshSize (γ a c N : ℝ) : Prop where
  big : 1000 ≤ N
  width : base γ ≤ N^4
  cutoff : 1/a ≤ N/16000
  coarse : 1/N ≤ c/64
  first : 1 ≤ A0.D4.root γ (c/64) 0
  low : A0.D4.root γ (c/64) 0 ≤ N
  small : 20*costC γ/N ≤ a/32

theorem enough {γ a c N : ℝ} (hg : 0<γ) (ha : 0<a) (ua : a≤1)
    (hc : 0<c) (uc : c≤1)
    (h : 1000 * costC γ / gapRequest γ a c ≤ N) : MeshSize γ a c N := by
  have f : 0 ≤ A0.factor γ := by unfold A0.factor; positivity
  have b : 1 ≤ base γ := le_add_of_nonneg_right (abs_nonneg _)
  have C : 1 ≤ costC γ := le_max_left _ _
  have bp := base_pos γ
  have cp : 0 < costC γ := by linarith
  have gap : 0 < gapRequest γ a c := by unfold gapRequest; positivity
  have pos : 0 < N := lt_of_lt_of_le (by positivity) h
  have u : 16000 * costC γ * base γ ≤ N*a*c := by
    have z := (div_le_iff₀ gap).mp h
    unfold gapRequest at z
    rw [← mul_div_assoc] at z
    linarith only [(le_div_iff₀ (show 0 < 16*base γ by positivity)).mp z]
  have uc' : N*a*c ≤ N*a := mul_le_of_le_one_right (by positivity) uc
  have ua' : N*a ≤ N := mul_le_of_le_one_right pos.le ua
  have v : 16000 * base γ ≤ N*a*c := by
    apply le_trans _ u
    exact mul_le_mul_of_nonneg_right (by linarith) bp.le
  have w : 16000 * costC γ ≤ N*a := by
    exact (le_mul_of_one_le_right (by positivity) b).trans (u.trans uc')
  have big : 1000 ≤ N := by linarith
  have ineq : N*a*c ≤ N*c := mul_le_mul_of_nonneg_right ua' hc.le
  have low : 16000*base γ ≤ N*c := v.trans ineq
  have bound : A0.D4.root γ (c/64) 0 ≤ N := by
    unfold A0.D4.root A0.D4.constant
    rw [pow_zero,mul_one,div_le_iff₀ (by positivity)]
    unfold base at low
    rw [abs_of_nonneg (by positivity)] at low
    linarith
  refine ⟨big,?_,?_,?_,?_,bound,?_⟩
  · exact (by linarith : base γ ≤ N).trans (le_self_pow₀ (by linarith) (by decide))
  · rw [div_le_div_iff₀ ha (by norm_num)]
    linarith
  · rw [div_le_div_iff₀ pos (by norm_num)]
    linarith
  · unfold A0.D4.root A0.D4.constant
    rw [pow_zero,mul_one,le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_div_iff₀ pos (by norm_num)]
    linarith
#print axioms enough
end
end Erdos104C4.Bridge.Dial

end
/- End of ScaleOne5 -/

/- Start of Distinct5 -/
section


/-! Restrict the ordered-edge sum to any injected set of records. -/
open Finset
open scoped Classical
noncomputable section
namespace Diagonal5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

structure Axis (s : Finset γ) (α : Type*) where
  labels : Finset α
  mass : α → ℝ
  pos : ∀ i, 0 ≤ mass i
  total : (∑ i ∈ labels, mass i) ≤ 1
  code : γ → α × α
  allowed : ∀ g ∈ s, (code g).1 ∈ labels ∧ (code g).2 ∈ labels ∧ (code g).1 ≠ (code g).2
  inj : Set.InjOn code ↑s

variable {s : Finset γ}
namespace Axis
variable (r : Axis s α)
def W := ∑ i ∈ r.labels, r.mass i
def V := ∑ i ∈ r.labels, (r.mass i)^2
def fee (g : γ) := (r.mass (r.code g).1)^2 * r.mass (r.code g).2
lemma fee_pos (g : γ) : 0 ≤ r.fee g := mul_nonneg (sq_nonneg _) (r.pos _)
theorem sum_fee :
    (∑ g ∈ s, r.fee g) ≤ r.W*r.V - ∑ i ∈ r.labels, r.mass i^3 := by
  let f := fun p : α × α =>
    if p.1 = p.2 then 0 else (r.mass p.1)^2 * r.mass p.2
  have h : s.image r.code ⊆ r.labels ×ˢ r.labels := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(r.allowed _ hg).1,(r.allowed _ hg).2.1⟩
  calc
    _ = ∑ p ∈ s.image r.code, f p := by
      rw [sum_image r.inj]
      exact sum_congr rfl fun g hg => (if_neg (r.allowed g hg).2.2).symm
    _ ≤ ∑ p ∈ r.labels ×ˢ r.labels, f p := by
      apply sum_le_sum_of_subset_of_nonneg h
      intro p _ _
      unfold f
      split
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _) (r.pos _)
    _ = _ := by
      unfold W V
      rw [sum_product, mul_comm, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have g : (∑ j ∈ r.labels, if i = j then (r.mass i)^2 * r.mass j else 0) = r.mass i ^ 3 := by
        simp [hi, pow_succ]
      rw [mul_sum, ← g, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold f
      by_cases h : i=j <;> simp [h]

theorem bound {v : ℝ} (h : r.V = r.W*v) :
    (∑ g ∈ s, r.fee g) ≤ r.W^2*(v-v^2) := by
  calc
    _ ≤ _ := r.sum_fee
    _ ≤ _ := Pitch104.axis r.labels r.mass v (fun i _ => r.pos i) h r.total
    _ = _ := by unfold W; ring

#print axioms bound
end Axis
end Diagonal5

end
end
/- End of Distinct5 -/

/- Start of LossEight5 -/
section


/-! The loss over all retained blocks, with no clique assumption. -/
open Finset
namespace Diagonal5
open Trace5
noncomputable section
set_option maxHeartbeats 1200000

theorem close {ι:Type} {s:Finset ι} {m u:ι→ℝ} {N C D E T V x y : ℝ}
    (big:1000≤N) (hc:1≤C) (d0:0≤D) (d1:D≤1)
    (px : x≤4*N^501) (py : y≤N^1001)
    (entry : D ≤ T + 11*C/N) (exit : V ≤ E)
    (nn : ∀i∈s, 0≤ m i)
    (mass : (∑i∈s,m i) ≤ 1+x*(1/N^4000))
    (value : (∑i∈s,m i*u i) ≤ V+x*(5*(1/N^4000)+8*N^250*(1/N^4000)))
    (total : T ≤ (∑i∈s,m i*u i*(1-u i)) + y*(3*(3*(1/N^4000)))) :
    D + D^2 - E ≤ 38*C/N := by
  have p : 0<N := by linarith
  have hu : 1 ≤ N^250 := one_le_pow₀ (by linarith)
  have b : x*(5*(1/N^4000)+8*N^250*(1/N^4000)) ≤ 1/N^2 := by
    calc
      _ ≤ 4*N^501*(5*(1/N^4000)+8*N^250*(1/N^4000)) :=
        mul_le_mul_of_nonneg_right px (by positivity)
      _ ≤ 4*N^501*(5*N^250*(1/N^4000)+8*N^250*(1/N^4000)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)) le_rfl
      _ = 52*N^751*(1/N^4000) := by
        rw [show 751=501+250 by decide, pow_add]
        ring
      _ ≤ 1/N^2 := small_powers big (by norm_num) (by decide)
  have d : y*(3*(3*(1/N^4000))) ≤ 1/N^2 := by
    calc
      _ ≤ N^1001*(3*(3*(1/N^4000))) := mul_le_mul_of_nonneg_right py (by positivity)
      _ = 9*N^1001*(1/N^4000) := by ring
      _ ≤ 1/N^2 := small_powers big (by norm_num) (by decide)
  have cost : 1/N^2 ≤ C/N :=
    (one_div_le_one_div_of_le p (le_self_pow₀ (by linarith) (by decide))).trans
      (div_le_div_of_nonneg_right hc p.le)

  have a : x*(1/N^4000) ≤ 1/N^2 :=
    (mul_le_mul_of_nonneg_right px (by positivity)).trans
      (small_powers big (by norm_num) (by decide))
  apply Pitch104.close s m u d0 d1 hc (by linarith) nn
  · rw [div_pow,one_pow]
    linarith only [mass,a]
  · rw [div_pow,one_pow]
    linarith only [value,b,exit]
  · rw [mul_div_assoc 11] at entry
    rw [mul_div_assoc 12]
    linarith only [entry,total,d,cost]

#print axioms close
end
end Diagonal5

end
/- End of LossEight5 -/

/- Start of BallCode -/
section



/-! Choosing one complex polynomial for every retained table of each given size. -/

open Set Filter Topology MvPolynomial
open scoped Classical
noncomputable section
namespace Ball104.Physical

def degree (m : ℕ) : ℕ := degreeLimit (2*m+2*m^3) (m^3)

def Works (m : ℕ) (g : Bridge104.Test) : Prop :=
  ∀ (J : Finset (Triple m)) (w : Space m), w ∈ inc J →
    (∀ t ∈ J, eval (fun i => (shape t w i : ℂ)) g ≠ 0) →
    ∀ O ∈ 𝓝 w, ∃ z ∈ O ∩ inc J, ∀ t ∈ J, AlgebraicIndependent ℚ (shape t z)

theorem get_test (m : ℕ) :
    ∃ G : Bridge104.Test, G ≠ 0 ∧ G.totalDegree ≤ degree m ∧ Works m G := by
  obtain ⟨g,ng,dg,ug⟩ := uniform_test (inc (m := m)) shape equation inc_closed
    shape_ct eq_degree eq_nonneg eq_zero
  obtain ⟨G,n,d,pass⟩ := real_test g ng
  have he : Fintype.card (Dim m) = 2*m+2*m^3 := by
    simp [Dim,Label,Triple,Fintype.card_prod,Fintype.card_sum]
    ring
  have ht : Fintype.card (Triple m) = m^3 := by
    simp [Triple,Fintype.card_prod]
    ring
  rw [he,ht] at dg
  refine ⟨G,n,d.trans dg,?_⟩
  intro J w hw h
  exact ug J w hw (fun t tJ => pass _ (h t tJ))

variable {α β W : Type}

theorem label_map {m : ℕ} (hm : 0 < m) (U : Finset α) (u : U.card ≤ m) :
    ∃ f : α → Fin m, InjOn f (U : Set α) := by
  let b := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let e : U ↪ Fin m := ⟨fun a => ⟨(b a).val, (b a).isLt.trans_le u⟩,
    fun _ _ h => b.injective (Fin.ext (congrArg (@Fin.val m) h))⟩
  let f (a : α) := if ha : a ∈ U then e ⟨a,ha⟩ else ⟨0,hm⟩
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  change x ∈ U at hx
  change y ∈ U at hy
  simp only [f,dif_pos hx,dif_pos hy] at hxy
  exact congrArg Subtype.val (e.injective hxy)

theorem extend_points (A : Finset α) (f : α → β) (hf : InjOn f (A : Set α))
    (g : α → Point) : ∃ h : β → Point, ∀ a ∈ A, h (f a) = g a := by
  let T (b : β) (a : α) := a ∈ A ∧ f a = b
  let h (b : β) := if hb : ∃ a, T b a then g hb.choose else 0
  refine ⟨h,?_⟩
  intro a ha
  have ex : ∃ z, T (f a) z := ⟨a,ha,rfl⟩
  rw [show h (f a) = g ex.choose from dif_pos ex]
  exact congrArg g (hf ex.choose_spec.1 ha ex.choose_spec.2)

theorem near_injective [TopologicalSpace W] (A : Finset α) (F : W → α → Point)
    (hc : ∀ i, Continuous (fun z => F z i)) (x : W) (hi : InjOn (F x) (A : Set α)) :
    {z | InjOn (F z) (A : Set α)} ∈ 𝓝 x := by
  have ev : ∀ᶠ z in 𝓝 x, ∀ i j : A, i ≠ j → F z i.val ≠ F z j.val := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · subst j
      exact Eventually.of_forall fun _ hh => False.elim (hh rfl)
    have he : F x i.val ≠ F x j.val := fun e =>
      h (Subtype.ext (hi i.property j.property e))
    filter_upwards [(isOpen_ne_fun (hc i.val) (hc j.val)).mem_nhds he] with z hz
    exact fun _ => hz
  apply mem_of_superset ev
  intro z hz a ha b hb eq
  by_contra ne
  exact hz ⟨a,ha⟩ ⟨b,hb⟩ (fun e => ne (congrArg Subtype.val e)) eq

#print axioms get_test
#print axioms near_injective
#print axioms label_map
#print axioms extend_points
end Ball104.Physical

end
end
/- End of BallCode -/

/- Start of Boxes104 -/
section



open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5
open Ball104
variable {R I : Type} [Fintype R] [Fintype I]
abbrev Aux (R I : Type) := Option R ⊕ I
abbrev Par (R I : Type) := Option (Aux R I ⊕ Fin 2)
abbrev Input (R : Type) := R → ℝ
abbrev Out := Fin 2 → ℝ
abbrev Resid (R I : Type) := I → Input R → Out → ℝ

def pt (b : Aux R I → ℝ) (y : Out) (L : ℝ) : Par R I → ℝ :=
    fun i => i.elim L (Sum.elim b y)
def radius (b : Aux R I → ℝ) := b (.inl none)
def center (b : Aux R I → ℝ) (i : R) := b (.inl (some i))
def ofs (b : Aux R I → ℝ) (i : I) := b (.inr i)
def row (h : Resid R I) (b : Aux R I → ℝ) (L : ℝ) (x : Input R) (y : Out) (i : I) :=
    cost (center b) x + L * h i x y + ofs b i

theorem boxes {x : Input R} {U : Set (Input R)} (hu : U ∈ 𝓝 x) (I : Type) [Fintype I] :
    ∃ S : Set (Aux R I → ℝ), IsOpen S ∧ S.Nonempty ∧
    ∀ b ∈ S, cost (center b) x < radius b ∧
      IsCompact {w | cost (center b) w ≤ radius b} ∧
      {w | cost (center b) w ≤ radius b} ⊆ U ∧
      ∀ i, 0 < ofs b i ∧ cost (center b) x + ofs b i < radius b := by
  obtain ⟨T,ht,⟨⟨c,q⟩,mem⟩,good⟩ := small_sublevels hu
  let pr : (Aux R I → ℝ) → Input R × ℝ := fun b => (center b,radius b)
  let A (i : I) := {b : Aux R I → ℝ | 0 < ofs b i ∧ cost (center b) x + ofs b i < radius b}
  refine ⟨pr ⁻¹' T ∩ ⋂ i, A i, ?_, ?_, ?_⟩
  · have ct : Continuous pr := by unfold pr center radius; fun_prop
    refine (ht.preimage ct).inter (isOpen_iInter_of_finite fun i => ?_)
    have h1 : Continuous (fun b : Aux R I → ℝ => ofs b i) := continuous_apply _
    have h2 : Continuous (fun b : Aux R I → ℝ => cost (center b) x) := by
      unfold cost center
      exact continuous_finsetSum _ fun j _ => by fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt (h2.add h1) (continuous_apply _))
  · let b : Aux R I → ℝ := Sum.elim (fun k => k.elim q c) (fun _ => (q - cost c x)/2)
    have g : cost c x < q := (good (c,q) mem).1
    refine ⟨b,mem,mem_iInter.mpr fun i => ?_⟩
    change 0 < (q - cost c x)/2 ∧ cost c x + (q - cost c x)/2 < q
    constructor <;> linarith
  · intro b hb
    obtain ⟨hx,hc,hs⟩ := good (pr b) hb.1
    exact ⟨hx,hc,hs,fun i => mem_iInter.mp hb.2 i⟩

variable [Nonempty I]
def peak (a : I → ℝ) := Finset.univ.sup' Finset.univ_nonempty a
theorem below (a : I → ℝ) (i : I) : a i ≤ peak a :=
  Finset.le_sup' a (Finset.mem_univ i)
theorem reaches (a : I → ℝ) : ∃ i, a i = peak a := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨i,e.symm⟩
theorem peak_ct {X : Type} [TopologicalSpace X] {f : X → I → ℝ}
    (hf : ∀ i, Continuous (fun x => f x i)) : Continuous (fun x => peak (f x)) := by
  exact Continuous.finset_sup'_apply (f := fun i x => f x i) Finset.univ_nonempty (fun i _ => hf i)
def loss (h : Resid R I) (x : Input R) (y : Out) : ℝ := peak (fun i => h i x y)
def objective (h : Resid R I) (b : Aux R I → ℝ) (L : ℝ) (x : Input R) (y : Out) : ℝ :=
    peak (row h b L x y)
omit [Fintype R] in
theorem loss_zero {h : Resid R I} (hn : ∀ i x y, 0 ≤ h i x y) (x : Input R) (y : Out) :
    loss h x y = 0 ↔ ∀ i, h i x y = 0 := by
  constructor
  · intro e i
    exact le_antisymm ((below (fun j => h j x y) i).trans e.le) (hn _ _ _)
  · intro z
    obtain ⟨i,e⟩ := reaches (fun j => h j x y)
    exact e.symm.trans (z i)
#print axioms boxes
#print axioms loss_zero
end Circle5

open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5
open Ball104
variable {R I : Type} [Fintype R] [Fintype I] [Nonempty I]

def Barrier (D : MvPolynomial (Par R I) ℝ) (h : Resid R I) (V : Set (Input R)) : Prop :=
  ∀ b y L x, 0 < L → x ∈ V →
    objective h b L x y = radius b →
    (∀ w, objective h b L x y ≤ objective h b L w y) → eval (pt b y L) D = 0

theorem threshold {D : MvPolynomial (Par R I) ℝ} (nd : D ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ D.totalDegree ∧
    ∀ (h : Resid R I) (V : Set (Input R)), (∀ i, Continuous (Function.uncurry (h i))) →
      (∀ i x y, 0 ≤ h i x y) → Barrier D h V →
      ∀ x y, V ∈ 𝓝 x → (∀ i, h i x y = 0) → eval y G ≠ 0 →
      ∀ U ∈ 𝓝 x, {y' | ∃ w ∈ U, ∀ i, h i w y' = 0} ∈ 𝓝 y := by
  obtain ⟨d,a,hnd,had,eq⟩ := take_leading nd
  obtain ⟨g,hg,hd,good⟩ := sliced hnd
  refine ⟨g,hg,hd.trans had,?_⟩
  intro h V hc hn cert x y hv hz pass U hu
  obtain ⟨T,ht,nt,ok⟩ := boxes (inter_mem hv hu) I
  obtain ⟨b,hb,ad⟩ := good y pass T ht nt
  obtain ⟨h₀,comp,sub,small⟩ := ok b hb
  let p : ℕ → Out → ℝ := fun i s => eval (Sum.elim b s) (a i)
  have hp (i : ℕ) : Continuous (p i) := by
    have c : Continuous (fun s : Out => (Sum.elim b s : Aux R I ⊕ Fin 2 → ℝ)) := by
      apply continuous_pi
      rintro (j|j)
      · exact continuous_const
      · exact continuous_apply _
    exact (continuous_eval (a i)).comp c
  have fc : Continuous (cost (center b)) := by
    unfold cost
    exact continuous_finsetSum _ fun i _ => by fun_prop
  have cont : Continuous (Function.uncurry (loss h)) :=
    peak_ct (f := fun z : Input R × Out => fun i => h i z.1 z.2) hc
  have pos (w : Input R) (v : Out) : 0 ≤ loss h w v := by
    obtain ⟨i,e⟩ := reaches (fun i => h i w v)
    exact (hn _ _ _).trans e.le
  have ct (L : ℝ) (_ : 0 < L) : Continuous (Function.uncurry (objective h b L)) := by
    apply peak_ct (f := fun z : Input R × Out => row h b L z.1 z.2)
    intro i
    exact ((fc.comp continuous_fst).add (continuous_const.mul (hc i))).add continuous_const
  have lower (L : ℝ) (_ : 0 < L) (w : Input R) (v : Out) :
      cost (center b) w + L * loss h w v ≤ objective h b L w v := by
    obtain ⟨i,e⟩ := reaches (fun i => h i w v)
    change h i w v = loss h w v at e
    rw [← e]
    apply le_trans _ (below (row h b L w v) i)
    exact le_add_of_nonneg_right (small i).1.le
  have anchor (L : ℝ) (_ : 0 < L) : objective h b L x y < radius b := by
    obtain ⟨i,e⟩ := reaches (row h b L x y)
    change peak (row h b L x y) < radius b
    rw [← e, row, hz i, mul_zero, add_zero]
    exact (small i).2
  have res := Minimax104.bridge (cost (center b)) fc (cost_nonneg _) (loss h) cont pos
    comp h₀ ((loss_zero hn x y).mpr hz) (objective h b) ct lower anchor (d := d) p hp ad (by
      intro L hL v w e mi
      have hw : cost (center b) w ≤ radius b :=
        (le_add_of_nonneg_right (mul_nonneg hL.le (pos w v))).trans ((lower L hL w v).trans e.le)
      change ∑ i ∈ Finset.range (d+1), eval (Sum.elim b v) (a i) * L ^ i = 0
      rw [← eq]
      exact cert b v L w hL (sub hw).1 e mi)
  apply Filter.mem_of_superset res
  rintro v ⟨w,hw,zero⟩
  exact ⟨w,(sub hw).2,(loss_zero hn w v).mp zero⟩

#print axioms threshold
end Circle5

end
end
end
/- End of Boxes104 -/

/- Start of Cover104 -/
section



/-!
# Recovery on partial Latin tables, quantitative finite version

Let N = z^12 be the count before pruning. Each class is assigned its
pre-pruning size divided by N. A null class can absorb unused mass.
D is the degree loss (called Δ in the paper). Write t = 2^b.
Choosing at most t * 2^k classes recovers all but a 13/t^3 share
of the prescribed site weight, with three distinct row witnesses.
-/
namespace Query104
open Finset
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω] [DecidableEq Ω]

def missing (E : Rows V) (tag : V → Ω) (b : ℕ) (L : Finset Ω) (w : V → ℝ) : ℝ := by
  classical
  exact ∑ i, if Known E tag L b i then (0:ℝ) else w i

theorem coverage (E : Rows V) (P : Law Ω) (tag : V → Ω)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {z D : ℝ} (b k : ℕ)
    (ht : 2 ≤ (2:ℝ)^b) (hz : ((2:ℝ)^b)^4 ≤ z)
    (hn : z^12 ≤ (2:ℝ)^(2^b))
    (hd : 1 ≤ D) (hdz : D ≤ z^2) (hm : D*((2:ℝ)^b)^4 ≤ (2:ℝ)^k)
    (hdeg : ∀ i, z^12 ≤ D * E.degree i)
    (hp : ∀ i, 1 ≤ z^3 * P.p (tag i))
    (hs : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ z^12 * P.p (tag i)) :
    ∃ L : Finset Ω, L.card ≤ 2^b * 2^k ∧
      missing E tag b L w ≤ (∑ i, w i) * (13 / ((2:ℝ)^b)^3) := by
  classical
  let r := D/(2:ℝ)^k
  let δ := D/z^12
  have hd0 : 0 < D := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : 2 ≤ ((2^b:ℕ):ℝ) := by simpa using ht
  have hz' : ((2^b:ℕ):ℝ)^4 ≤ z := by simpa using hz
  have hr4 : ((2^b:ℕ):ℝ)^4*r ≤ 1 := by
    simp only [r, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity), one_mul, mul_comm]
    exact hm
  obtain ⟨hz1,hrh,hpow,_⟩ := preliminary ht' hz' hr hr4
  have hz0 : 0 < z := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have he : E.enough δ := by
    intro i
    dsimp [δ]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact hdeg _
  have hpos : ∀ i, 0 < P.p (tag i) := by
    intro i
    by_contra! hneg
    linarith [hp i,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ z^3) hneg]
  have hbnd : ∀ i, (P.p (tag i))⁻¹ ≤ z^3 := by
    intro i
    rw [inv_eq_one_div, div_le_iff₀ (hpos i)]
    exact hp i
  have hr1 : r ≤ 1 := by linarith
  have hfee := fee_bound hz1 hd hdz hr1 hpow
  have hA : z^3/(2:ℝ)^k = (z^3/D)*r := by unfold r; field_simp
  have hR : z^12/(2:ℝ)^k = r/δ := by unfold r δ; field_simp
  obtain ⟨L,sz,y,ready,cost⟩ := sample_classes (E.prob hδ he) P tag hpos
    (by positivity : 0 < z^4) (pow_le_pow_right₀ hz1 (by decide : 3 ≤ 4))
    hbnd hs hδ hr hr1 (by positivity : 0 ≤ z^3/D) k b hfee hA hR w hw
  refine ⟨L,sz,?_⟩
  have err := error_bound ht' hz' hn hd hr hr4
  simp only [Nat.cast_pow,Nat.cast_ofNat] at err
  refine le_trans (b := uncovered w y) ?_
    (cost.trans (mul_le_mul_of_nonneg_left err (sum_nonneg fun i _ => hw i)))
  unfold missing uncovered
  refine sum_le_sum fun i _ => ?_
  by_cases h : y i = 0
  · split <;> simp [hw i]
  · simp [h,ready_known E tag hδ he L b i (ready i h)]

#print axioms coverage
end
end Query104

end
/- End of Cover104 -/

/- Start of OneTrace5 -/
section




/-! Simultaneous tests at one actual place. The hypotheses explicitly retain
the panel mass and three local estimates. The principal mass, degree and
cardinality costs have to be proved separately. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


structure Tested (z:FiniteTrace sl γ τ) (a N:ℝ) (k:ℕ) (request:ℕ→Ticket) : Prop where
  retained : a ≤ z.d
  gap : a/32 < z.d - 3/4*z.e (7/8)
  tail : z.μ.mass (fun i => N^3 < |z.horizontal i|) ≤ 1/N
  answers : ∀ j<k, Answer z.b z.r z.D (request j) z.x z.h

set_option maxHeartbeats 1800000 in
theorem one_trace {T:Task} {a β N:ℝ}
    (tail : rareAt sl γ τ T β (c/32)) (cut:a≤β) (ha:0<a)
    (hc:0<c) (full:Complete l) (ready:Ready T M g p V.card)
    (fat:c*b.base.S ≤ room b (book b)) (scale:MeshSize γ a c N)
    (axes:Budget b r D (N^8) (1/N^6417))
    (strip:Strip.Both b r (book b) (flat A D.links) (1/N^4000) (1/N^2417))
    (request:ℕ→Ticket) {k:ℕ} (count:N ≤ (k:ℝ))
    (size:(k:ℝ) ≤ N^1612) (ok:∀j<k, OnMesh N (request j)) :
    ∃ z : FiniteTrace sl γ τ, Tested z a N k request := by
  have pos : (0:ℝ) < k := by linarith [scale.big]
  have pk : 0 < k := by exact_mod_cast pos
  have pay := fun j hj => mesh_order b r D scale.big scale.width ha scale.cutoff
    size scale.coarse (ok j hj) axes strip
  obtain ⟨x,h,_,hp,d,gap,ans,avoid⟩ :=
    single_seat b r D tail cut ha hc full ready (Subset.refl _)
      (b.base.symmetric (book_pos b)) fat request pk pay
  let z : FiniteTrace sl γ τ := {
    α:=α,E:=E,X:=X,Y:=Y,Z:=Z,V:=V,A:=A,s:=s,H:=H,l:=l,U:=U,O:=O,
    M:=M,g:=g,p:=p,b:=b,r:=r,D:=D,full:=full,x:=x,h:=h,pos:=hp}
  exact ⟨z,d,gap,z.depth scale.big count scale.first scale.low avoid,ans⟩

#print axioms one_trace
end Dial
end
end Erdos104C4.Bridge

end
/- End of OneTrace5 -/

/- Start of TwoFees5 -/
section

/-! Use all four bounds on one oriented edge. -/
open Finset
open scoped Classical
noncomputable section
namespace Diagonal5
variable {α β γ : Type*}
set_option maxHeartbeats 800000

variable {s : Finset γ}
def Two (r : Axis s α) (t : Axis s β) (g : γ) (m : ℝ) : Prop :=
  let a := r.mass (r.code g).1
  let b := r.mass (r.code g).2
  let c := t.mass (t.code g).1
  let d := t.mass (t.code g).2
  m ≤ a*c*b ∧ m ≤ a*c*d

theorem fee_max {r : Axis s α} {t : Axis s β} {g : γ} {m : ℝ} (h : Two r t g m) :
    m ≤ Real.sqrt (r.fee g) * Real.sqrt (t.fee g) := by
  by_cases p : 0 ≤ m
  · obtain ⟨u,v⟩ := h
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,Real.sq_sqrt (r.fee_pos _),Real.sq_sqrt (t.fee_pos _),sq]
    exact (mul_le_mul u v p (p.trans u)).trans (le_of_eq (by unfold Axis.fee;ring))
  · exact le_trans (le_of_not_ge p) (by positivity)

def mean (r : Axis s α) := r.V/r.W

lemma normalized (r : Axis s α) : r.V = r.W * mean r := by
  unfold mean
  by_cases h : r.W=0
  · have z (i) (hi : i∈r.labels) : r.mass i = 0 :=
      le_antisymm ((single_le_sum (f:=r.mass) (fun i _ => r.pos i) hi).trans h.le) (r.pos i)
    rw [h, zero_mul]
    exact sum_eq_zero fun i hi => by rw [z _ hi]; norm_num
  · field_simp


lemma ok (v : Axis s α) : 0 ≤ mean v - mean v^2 := by
    by_cases g : v.W=0
    · simp [mean,g]
    · have nn := (sum_nonneg (s:=s) (fun i _ => v.fee_pos i)).trans (v.bound (normalized v))
      exact nonneg_of_mul_nonneg_right nn (sq_pos_of_ne_zero g)

theorem window (r : Axis s α) (t : Axis s β) (m : γ → ℝ) (ε : ℝ)
    (h : ∀ g ∈ s, Two r t g (m g - 3*ε)) :
    let u := (mean r + mean t)/2
    (∑ i ∈ s, m i) ≤ r.W*t.W*(u-u^2) + s.card*(3*ε) := by
  intro u
  have a := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (r.fee i))
    (fun i => Real.sqrt (t.fee i))
  simp_rw [fun i => Real.sq_sqrt (r.fee_pos i), fun i => Real.sq_sqrt (t.fee_pos i)] at a
  have p : 0 ≤ ∑ i ∈ s, r.fee i := sum_nonneg fun i _ => r.fee_pos i
  have q : 0 ≤ ∑ i ∈ s, t.fee i := sum_nonneg fun i _ => t.fee_pos i
  have b := a.trans (mul_le_mul (r.bound (normalized r)) (t.bound (normalized t)) q (p.trans (r.bound (normalized r))))
  have pr : 0 ≤ r.W := sum_nonneg fun i _ => r.pos i
  have pt : 0 ≤ t.W := sum_nonneg fun i _ => t.pos i
  let f := fun x : ℝ => x-x^2
  have k : (∑ i ∈ s, Real.sqrt (r.fee i)*Real.sqrt (t.fee i)) ≤
      r.W*t.W*((f (mean r)+f (mean t))/2) := by
    have x : 0 ≤ f (mean r) := ok r
    have y : 0 ≤ f (mean t) := ok t
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    refine b.trans ?_
    change r.W^2*f (mean r)*(t.W^2*f (mean t)) ≤ _
    have d := mul_nonneg (sq_nonneg (r.W*t.W)) (sq_nonneg (f (mean r)-f (mean t)))
    linarith only [d]
  have e : (f (mean r)+f (mean t))/2 ≤ u-u^2 := by
    dsimp [u,f]
    linarith only [sq_nonneg (mean r-mean t)]
  have c := sum_le_sum (s:=s) fun i hi => fee_max (h i hi)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at c
  exact sub_le_iff_le_add.mp (c.trans (k.trans (mul_le_mul_of_nonneg_left e (mul_nonneg pr pt))))

#print axioms window
end Diagonal5

end
end
/- End of TwoFees5 -/

/- Start of BallCharge -/
section



/-! The chord estimate and the size of the perturbation polynomial. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Ball104.Physical
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104

def ChordPower : Prop :=
  ∃ A t : ℕ, 0 < t ∧
  ∀ (n : ℕ) (P : Finset ℝ²), P.card = n →
  ∀ (H : P → P → P → Prop) (R : Realization ℂ H),
    T4.QE.Table R slice n → Actual plane R →
    ∀ G : Test, G ≠ 0 →
      ((records H).filter (fun e => ¬ passes G e)).card ^ t * n ≤
        ((G.totalDegree + 2)^A * n^2)^t

lemma power_size {m : ℕ} (hm : 2 ≤ m) : degree m + 2 ≤ 2 ^ (m^13) := by
  let s := 2*m + 2*m^3
  have hm3 : m ≤ m^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 1 ≤ 3)
  have hs : s ≤ 4*m^3 := by dsimp [s]; omega
  have hb : 4*s+7 ≤ 23*m^3 := by omega
  have hp : (4*s+7)^s ≤ 2 ^ (23*m^3 * (4*m^3)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (hb.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) hs)
  let a := m^3 + m^3 + (3 + 23*m^3 * (4*m^3))
  have h1 : degree m ≤ 2^a := by
    dsimp [degree,Ball104.degreeLimit,a]
    rw [pow_add 2 (m^3+m^3), pow_add 2 (m^3), pow_add 2 3]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl Nat.lt_two_pow_self.le)
      (Nat.mul_le_mul (by decide) hp)
  have ha : a+1 ≤ m^13 := by
    have h6 : m^3 ≤ m^6 := Nat.pow_le_pow_right (by omega) (by decide)
    have lb : 128 ≤ m^7 := Nat.pow_le_pow_left hm 7
    calc
      _ = m^3 + m^3 + 4 + 92*m^6 := by dsimp [a]; ring
      _ ≤ m^6 * 128 := by omega
      _ ≤ m^6 * m^7 := Nat.mul_le_mul_left _ lb
      _ = m^13 := (pow_add m 6 7).symm
  have h2 : 2 ≤ 2^a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by dsimp [a]; omega)
  calc
    degree m + 2 ≤ 2^a + 2^a := Nat.add_le_add h1 h2
    _ = 2^(a+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ha

lemma chord_threshold {m x b : ℕ} (A t : ℕ) (hm : 2 ≤ m)
    (hx : 32*x ≤ m) (hb : b ≤ degree m) :
    (32*x*(b+2)^A)^t ≤ 2^(m^(13+(1+A)*t)) := by
  have h1 : 32*x ≤ 2^(m^13) := hx.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by
      simpa using Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 1 ≤ 13))))
  have h2 : b+2 ≤ 2^(m^13) := (Nat.add_le_add hb le_rfl).trans (power_size hm)
  have h3 : (1+A)*t ≤ m^((1+A)*t) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)
  calc
    _ ≤ (2^(m^13)*(2^(m^13))^A)^t :=
      Nat.pow_le_pow_left (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 A)) t
    _ = 2^(m^13*((1+A)*t)) := by
      rw [← pow_mul,← pow_add,← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [pow_add m 13]
      exact Nat.mul_le_mul_left _ h3)

theorem charge_of_power (chord : ChordPower) (G : ℕ → Test)
    (good : ∀ m, G m ≠ 0 ∧ (G m).totalDegree ≤ degree m) :
    ∃ C : ℕ, 1 ≤ C ∧ Charge G C := by
  obtain ⟨A,t,ht,h⟩ := chord
  refine ⟨13+(1+A)*t,by omega,?_⟩
  intro k x n hx hk hn P cp H R T real
  have hp := h n P cp H R T real (G (2*k)) (good _).1
  have hm : 2 ≤ 2*k := by omega
  have hl := (chord_threshold A t hm (by omega : 32*x ≤ 2*k) (good _).2).trans hn
  let M := ((records H).filter (fun e => ¬ passes (G (2*k)) e)).card
  have hpos : 0 < n := T.pos
  have le : (32*x*M)^t * n ≤ (n^2)^t * n := by
    rw [mul_pow]
    calc
      _ = (32*x)^t * (M^t*n) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left ((32*x)^t) hp
      _ = (n^2)^t * (32*x*((G (2*k)).totalDegree+2)^A)^t := by
        rw [mul_pow (((G (2*k)).totalDegree+2)^A),mul_pow (32*x)]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  exact (Nat.pow_le_pow_iff_left ht.ne').mp (Nat.le_of_mul_le_mul_right le hpos)

#print axioms power_size
#print axioms charge_of_power
end Bridge104

end
end
/- End of BallCharge -/

/- Start of BallLift -/
section



/-! From the label-independent polynomial to the exact perturbation premise
of the physical sweep, retaining every selected row. -/

open Set EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Ball104.Physical

variable {P : Finset ℝ²} {H : P → P → P → Prop}

theorem centers (R : Realization ℂ H) (real : Actual plane R)
    (w : Finset (Bridge104.Row P)) (sub : ∀ t ∈ w, H t.1 t.2.1 t.2.2) :
    ∃ Y : Bridge104.Row P → Point, InjOn Y (w : Set (Bridge104.Row P)) ∧
    ∀ t ∈ w, dist t.1.val (Y t) = 1 ∧ dist t.2.1.val (Y t) = 1 ∧
      dist t.2.2.val (Y t) = 1 := by
  have h (t : Bridge104.Row P) : ∃ v : Point, t ∉ w ∨
      R.c t.1 t.2.1 t.2.2 = plane v ∧ dist t.1.val v = 1 ∧
        dist t.2.1.val v = 1 ∧ dist t.2.2.val v = 1 := by
    by_cases ht : t ∈ w
    · obtain ⟨s,eq,ha,hb,hc⟩ := real.2.2.2 _ _ _ (sub t ht)
      exact ⟨s.val.center,Or.inr ⟨eq,(mem_sphere.mp ha).trans s.property.1,
        (mem_sphere.mp hb).trans s.property.1,(mem_sphere.mp hc).trans s.property.1⟩⟩
    · exact ⟨0,Or.inl ht⟩
  choose Y prior using h
  have hy (t : Bridge104.Row P) (ht : t ∈ w) := (prior t).resolve_left (not_not.mpr ht)
  refine ⟨Y,?_,fun t ht => (hy t ht).2⟩
  intro a ha b hb eq
  have same := (hy a ha).1.trans ((congrArg plane eq).trans (hy b hb).1.symm)
  obtain ⟨x,y,z⟩ := R.distinct _ _ _ _ _ _ (sub a ha) (sub b hb) same
  exact Prod.ext x (Prod.ext y z)

theorem move {m : ℕ} {G : Bridge104.Test} (work : Works m G) (hm : 0 < m)
    (lat : Latin H) (U : Finset P) (u : U.card ≤ m) (un : U.Nonempty)
    (w : Finset (Bridge104.Row P)) (clr : P → Fin 3)
    (rows : ∀ t ∈ w, labelled clr t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ Bridge104.passes G t)
    (Y : Bridge104.Row P → Point) (iy : InjOn Y (w : Set (Bridge104.Row P)))
    (hi : ∀ t ∈ w, dist t.1.val (Y t) = 1 ∧ dist t.2.1.val (Y t) = 1 ∧
      dist t.2.2.val (Y t) = 1) : Bridge104.Window m w.card := by
  obtain ⟨f,hf⟩ := label_map hm U u
  let r (t : Bridge104.Row P) : Triple m := (f t.1,f t.2.1,f t.2.2)
  have hr : InjOn r (w : Set (Bridge104.Row P)) := by
    intro a ha b hb eq
    have ⟨_,_,a1,a2,a3,_⟩ := rows a ha
    have ⟨_,_,b1,b2,b3,_⟩ := rows b hb
    exact Prod.ext (hf a1 b1 (congrArg Prod.fst eq))
      (Prod.ext (hf a2 b2 (congrArg (fun t => t.2.1) eq))
        (hf a3 b3 (congrArg (fun t => t.2.2) eq)))
  obtain ⟨X0,hX⟩ := extend_points U f hf (fun a => a.val)
  obtain ⟨Y0,hY⟩ := extend_points w r hr Y
  let x : Space m := fun u => (Sum.elim X0 Y0 u.1) u.2
  let X (z : Space m) (a : P) := pt z (.inl (f a))
  let Z (z : Space m) (t : Bridge104.Row P) := pt z (.inr (r t))
  have ep (a : P) (ha : a ∈ U) : X x a = a.val := hX _ ha
  have ec (t : Bridge104.Row P) (ht : t ∈ w) : Z x t = Y t := hY _ ht
  have ix : InjOn (X x) (U : Set P) := by
    intro a ha b hb eq
    exact Subtype.ext ((ep a ha).symm.trans (eq.trans (ep b hb)))
  have iz : InjOn (Z x) (w : Set (Bridge104.Row P)) := by
    intro a ha b hb eq
    exact iy ha hb ((ec a ha).symm.trans (eq.trans (ec b hb)))
  have loc := Filter.inter_mem (near_injective U X (fun _ => pt_ct _) x ix)
    (near_injective w Z (fun _ => pt_ct _) x iz)
  let J := w.image r
  have valid : x ∈ inc J := by
    intro e he i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a,b,c⟩ := hi t ht
    obtain ⟨_,_,a1,a2,a3,_⟩ := rows t ht
    fin_cases i
    · change dist (X x t.1) (Z x t) = 1
      rw [ep _ a1,ec _ ht,a]
    · change dist (X x t.2.1) (Z x t) = 1
      rw [ep _ a2,ec _ ht,b]
    · change dist (X x t.2.2) (Z x t) = 1
      rw [ep _ a3,ec _ ht,c]
  have same (z : Space m) (t : Bridge104.Row P) : shape (r t) z = fun i =>
      dist (X z t.1) (if i = 0 then X z t.2.1 else X z t.2.2) ^ 2 := by
    funext i
    by_cases b : i = 0 <;> simp [shape,endPt,r,b,X]
  have ok (e : Triple m) (he : e ∈ J) :
      MvPolynomial.eval (fun i => (shape e x i : ℂ)) G ≠ 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_,_,a,b,c,pass⟩ := rows t ht
    simp only [same,ep _ a,ep _ b,ep _ c]
    exact pass
  obtain ⟨z,⟨⟨hx,hz⟩,hv⟩,ha⟩ := work J x valid ok _ loc
  refine Bridge104.displaced lat U w clr u un ?_ (X z) (Z z) hx hz ?_ ?_
  · intro t ht
    obtain ⟨a,b,c,d,e,_⟩ := rows t ht
    exact ⟨a,b,c,d,e⟩
  · intro t ht
    have h := hv (r t) (Finset.mem_image_of_mem r ht)
    exact ⟨h 0,h 1,h 2⟩
  · intro t ht
    rw [← same]
    exact ha _ (Finset.mem_image_of_mem r ht)

/-- All tables and all choices of the retained rows use the same polynomial
at each size. Equality of centers is forbidden only among these rows. -/
theorem lift_exists :
    ∃ G : ℕ → Bridge104.Test, (∀ m, G m ≠ 0 ∧ (G m).totalDegree ≤ degree m) ∧
      Bridge104.Lift G := by
  choose G hn hd work using get_test
  refine ⟨G,fun m => ⟨hn m,hd m⟩,?_⟩
  intro m hm P H R T real U u w clr rows
  obtain ⟨Y,iy,hy⟩ := centers R real w (fun t ht => (rows t ht).2.1)
  by_cases un : U.Nonempty
  · exact move (work m) (by omega) T.lat U u un w clr rows Y iy hy
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < P.card from T.pos)
  let V : Finset P := {⟨a,ha⟩}
  have cp : V.card ≤ m := by simpa [V] using (show 1 ≤ m by omega)
  refine move (work m) (by omega) T.lat V cp (by simp [V]) w clr ?_ Y iy hy
  intro t ht
  exact False.elim (un ⟨_,(rows t ht).2.2.1⟩)

#print axioms centers
#print axioms move
#print axioms lift_exists
end Ball104.Physical

end
end
/- End of BallLift -/

/- Start of Adjust104 -/
section

open Set Filter Topology MvPolynomial MeasureTheory
noncomputable section
namespace Circle5
open Ball104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T]
abbrev Schema (R I W : Type) := MvPolynomial (W ⊕ Par R I) ℝ

structure Menu (R I W T : Type) where
  law : T → Schema R I W
  deg : ∀ t, (law t).totalDegree ≤ 4
  pos : ∀ t (w : W → ℝ) (p : Par R I → ℝ), 0 ≤ eval (Sum.elim w p) (law t)

def Described (M : Menu R I W T) (h : Resid R I) (V : Set (Input R)) : Prop :=
  ∀ (x : Input R), x ∈ V → ∀ b y L (J : Finset I), J.Nonempty →
    J.card ≤ Fintype.card R + 1 → (∀ i ∈ J, row h b L x y i = radius b) →
    ∃ t w, eval (Sum.elim w (pt b y L)) (M.law t) = 0 ∧
      ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 w, ∀ w' ∈ N, ∀ b',
        eval (Sum.elim w' (pt b' y L)) (M.law t) = 0 →
        ∃ z ∈ U ∩ V, ∀ i ∈ J, row h b' L z y i = radius b'

def Adjust (h : Resid R I) (V : Set (Input R)) (x : Input R)
    (b : Aux R I → ℝ) (y : Out) (L : ℝ) :=
  ∀ J : Finset I, J.Nonempty → J.card ≤ Fintype.card R + 1 →
    (∀ i ∈ J, row h b L x y i = radius b) →
    ∀ U ∈ 𝓝 x, ∀ᶠ b' in 𝓝 b, ∃ z ∈ U ∩ V, ∀ i ∈ J, row h b' L z y i = radius b'

def price (w t : ℕ) := t * (6 * (4*w+7)^w)

theorem adjust_menu (M : Menu R I W T) :
    ∃ D : MvPolynomial (Par R I) ℝ, D ≠ 0 ∧ D.totalDegree ≤ price (Fintype.card W) (Fintype.card T) ∧
      ∀ h V, Described M h V → ∀ x ∈ V, ∀ b y L, eval (pt b y L) D ≠ 0 → Adjust h V x b y L := by
  classical
  have ex (t : T) := projection (M.law t) (M.deg t) (M.pos t)
  choose g n d op using ex
  refine ⟨∏ t, g t,Finset.prod_ne_zero_iff.mpr (fun i _ => n i),?_,?_⟩
  · apply le_trans (totalDegree_finsetProd _ _)
    apply le_trans (Finset.sum_le_sum (fun t _ => d t))
    simp [price]
  intro h V desc x xv b y L pass J nj cj tie U hu
  obtain ⟨t,w,hw,lift⟩ := desc x xv b y L J nj cj tie
  obtain ⟨N,hn,loc⟩ := lift U hu
  rw [map_prod,Finset.prod_ne_zero_iff] at pass
  have B := op t _ _ hw (pass t (Finset.mem_univ _)) N hn
  have ct : Continuous (fun a : Aux R I → ℝ => pt a y L) := by
    apply continuous_pi
    rintro (_|j)
    · exact continuous_const
    cases j
    · exact continuous_apply _
    · exact continuous_const
  apply Filter.mem_of_superset (ct.continuousAt.preimage_mem_nhds B)
  rintro b' ⟨w',nw,zero⟩
  exact loc w' nw b' zero

def shifted (b : Aux R I → ℝ) (q : ℝ) : Aux R I → ℝ :=
  Sum.elim (fun j => j.elim q (center b)) (ofs b)

theorem smaller {h : Resid R I} {V : Set (Input R)} {x b y L}
    (adj : Adjust h V x b y L)
    (J : Finset I) (hj : J.Nonempty) (cj : J.card ≤ Fintype.card R + 1)
    (tie : ∀ i ∈ J, row h b L x y i = radius b) (U : Set (Input R)) (hu : U ∈ 𝓝 x) :
    ∃ z ∈ U, ∀ i ∈ J, row h b L z y i < radius b := by
  have ct : Continuous (shifted b) := by
    apply continuous_pi
    rintro (j|i)
    · cases j
      · exact continuous_id
      · exact continuous_const
    · exact continuous_const
  have same : shifted b (radius b) = b := by
    funext i
    rcases i with j|i
    · cases j <;> rfl
    · rfl
  have tend : Tendsto (shifted b) (𝓝[<] (radius b)) (𝓝 b) := by
    simpa only [same] using (ct.continuousWithinAt : ContinuousWithinAt (shifted b)
      (Iio (radius b)) (radius b)).tendsto
  obtain ⟨q,⟨z,hz,eq⟩,lt⟩ := ((tend.eventually (adj J hj cj tie U hu)).and self_mem_nhdsWithin).exists
  exact ⟨z,hz.1,fun i hi => lt_of_eq_of_lt (show row h b L z y i = q from eq i hi) lt⟩

theorem few {h : Resid R I} {V : Set (Input R)} {x b y L}
    (adj : Adjust h V x b y L) (cv : Convex ℝ V)
    (diff : ∀ i, ContDiffOn ℝ 1 (fun z => h i z y) V)
    (J : Finset I) (cj : J.card = Fintype.card R + 1)
    (tie : ∀ i ∈ J, row h b L x y i = radius b) : False := by
  classical
  let a : J → ℝ := fun j => ofs b j
  let vary : (J → ℝ) → Aux R I → ℝ := fun u =>
    Sum.elim (fun j => b (.inl j)) (fun i => if h : i ∈ J then u ⟨i,h⟩ else ofs b i)
  have ct : Continuous vary := by
    apply continuous_pi
    rintro (i|i)
    · exact continuous_const
    · by_cases hi : i ∈ J
      · simp only [vary,Sum.elim_inr,dif_pos hi]
        exact continuous_apply _
      · simp only [vary,Sum.elim_inr,dif_neg hi]
        exact continuous_const
  have same : vary a = b := by
    ext i
    rcases i with i|i
    · rfl
    · by_cases hi : i ∈ J <;> simp [vary,hi,a,ofs]
  have lim : Tendsto vary (𝓝 a) (𝓝 b) := by
    simpa only [same] using (ct.tendsto a)
  let f : Input R → J → ℝ := fun z i => radius b - (cost (center b) z + L * h i z y)
  have image : f '' V ∈ 𝓝 a := by
    have ev := adj J (Finset.card_pos.mp (by omega)) cj.le tie univ univ_mem
    filter_upwards [lim.eventually ev] with u hit
    obtain ⟨z,hz,e⟩ := hit
    refine ⟨z,hz.2,?_⟩
    funext i
    have ee := e i i.property
    have it : ofs (vary u) i = u i := by simp [ofs,vary,i.property]
    unfold row at ee
    rw [it] at ee
    change cost (center b) z + L * h i z y + u i = radius b at ee
    unfold f
    exact sub_eq_of_eq_add' ee.symm
  have df : ContDiffOn ℝ 1 f V := by
    apply contDiffOn_pi.mpr
    intro i
    have c : ContDiff ℝ 1 (cost (center b)) := by
      unfold cost
      fun_prop
    exact contDiffOn_const.sub (c.contDiffOn.add (contDiffOn_const.mul (diff i)))
  have upper := (df.dimH_image_le cv (show V ⊆ V from Subset.rfl)).trans
    (dimH_mono (subset_univ V))
  rw [Real.dimH_of_mem_nhds image,Real.dimH_univ_eq_finrank] at upper
  have contra : Module.finrank ℝ (J → ℝ) ≤ Module.finrank ℝ (Input R) := by exact_mod_cast upper
  simp only [Input, Module.finrank_pi, Fintype.card_coe] at contra
  omega

#print axioms adjust_menu
#print axioms smaller
#print axioms few
end Circle5

end
end
/- End of Adjust104 -/

/- Start of MeshList5 -/
section


/-! Enumerating the entire finite set of questions. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}

open Finset MeshInteger5

def Reaches (N:ℕ) (k:ℕ) (request:ℕ→Ticket) : Prop :=
  ∀ i ∈ integers N, ∀ u ∈ integers N, ∃ j < k,
    (request j).a = slope N i ∧ (request j).u = slope N u

set_option maxHeartbeats 1200000 in
theorem enumerate_mesh {N:ℕ} (big:1000≤N) :
    ∃ (k:ℕ) (request:ℕ→Ticket), N ≤ k ∧ k ≤ N^1612 ∧
      (∀ j<k, OnMesh N (request j)) ∧ Reaches N k request := by
  obtain ⟨_,lk,uk,_,bound,f,ok,full⟩ := mesh big
  let k := (pairs N).card
  have p : 0 < k := (show 0 < N by omega).trans_le lk
  let g (j:ℕ) := if j < k then f j else f 0
  have mem (j:ℕ) : (g j).1 ∈ integers N ∧ (g j).2 ∈ integers N := by
    apply mem_product.mp
    unfold g
    split
    · exact ok _ (by assumption)
    · exact ok _ p
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have nz (i:ℤ) (h:i∈integers N) : slope N i ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (bound _ h).1)
  let t (j:ℕ) : Ticket :=
    ⟨slope N (g j).1,slope N (g j).2,1/(N:ℝ)^4000,
      nz _ (mem j).1,nz _ (mem j).2,by positivity⟩
  refine ⟨k,t,lk,uk,?_,?_⟩
  · intro j _
    refine ⟨rfl,?_⟩
    rintro q (rfl | rfl)
    · exact bound _ (mem j).1
    · exact bound _ (mem j).2
  intro i hi u hu
  obtain ⟨j,hj,e⟩ := full (i,u) (mem_product.mpr ⟨hi,hu⟩)
  have a : g j = (i,u) := (if_pos (show j < k from hj)).trans e
  exact ⟨j,hj,congrArg (fun r:ℤ×ℤ => slope N r.1) a,congrArg (fun r:ℤ×ℤ => slope N r.2) a⟩
#print axioms enumerate_mesh
end
end Erdos104C4.Bridge.Dial

end
/- End of MeshList5 -/

/- Start of PatchFive5 -/
section

/-! Four bounds measured on actual endpoint disks. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace
structure Patch (z : FiniteTrace sl γ τ) (η : ℝ) where
  ticket : Ticket
  accepted : Answer z.b z.r z.D ticket z.x z.h
  tol : ticket.η = η
  horiz : z.b.base.K
  vert : z.b.base.K

namespace Patch
variable {z : FiniteTrace sl γ τ} (p : Patch z η)

def side (d : Bool) : z.α → Prop :=
  z.disk d (if d then p.ticket.u else p.ticket.a) (if d then p.vert else p.horiz)

def area (x:z.α) := p.side false x ∧ p.side true x
def q (d : Bool) := z.μ.mass (p.side d ∘ z.r.q)
def r (d : Bool) := z.μ.mass (p.side d ∘ z.r.u)
def cell (i:↥z.A → z.α) := z.μ.mass (p.area ∘ i)

theorem pair (i:↥z.A → z.α) (hi : i=z.r.q ∨ i=z.r.u) :
    |p.cell i - z.μ.mass (p.side false ∘ i) * z.μ.mass (p.side true ∘ i)| ≤ η :=
  (z.two_axes p.accepted i hi p.horiz p.vert).trans_eq p.tol

theorem read (d:Bool) :
    |p.q d-p.r d| ≤ 2*η ∧
    classCost z.μ (secondTest z.r) (p.side d ∘ z.r.q) (p.q d) (2*η) ∧
    classCost z.μ (thirdTest z.r) (p.side d ∘ z.r.u) (p.r d) (2*η) := by
  have v := z.disks p.accepted d (if d then p.vert else p.horiz)
  rw [p.tol] at v
  exact ⟨v.2.2.1,v.2.2.2.2⟩

theorem as_Q : thirdTest z.r (p.area ∘ z.r.q) :=
  ⟨p.area ∘ z.l.q, fun _ => Iff.rfl⟩
theorem as_R : secondTest z.r (p.area ∘ z.r.u) :=
  ⟨p.area ∘ z.l.r, fun _ => Iff.rfl⟩

#print axioms pair
#print axioms read
#print axioms as_Q
#print axioms as_R
end Patch
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of PatchFive5 -/

/- Start of Finite104 -/
section



/-! From two explicitly quantified finite counting bounds to an estimate
on the exact original Erdős #104 maximum. Both counting bounds are
explicit hypotheses of the final theorem. -/

open Erdos104 Ball104.Physical
namespace Bridge104

/-- The full localization and real perturbation argument uses the same
test in the large-table count and on every restricted window. -/
theorem transfer_of_chord (chord : ChordPower) :
    ∃ C : ℕ, 1 ≤ C ∧ Rate104.Transfer maxUnitCircleCount size C := by
  obtain ⟨G,deg,lift⟩ := lift_exists
  obtain ⟨C,hc,charge⟩ := charge_of_power chord G deg
  exact ⟨C,hc,transfer hc charge lift⟩

theorem rate_from_counts {p q : ℕ} (hp : 1 ≤ p)
    (chord : ChordPower) (price : Price p q) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n * (maxUnitCircleCount n)^p ≤
        K*(Rate104.logs 3 n + 1)^q*(n^2)^p := by
  obtain ⟨G,deg,lift⟩ := lift_exists
  obtain ⟨C,hc,charge⟩ := charge_of_power chord G deg
  exact price_rate hc hp charge lift price

theorem square_from_counts (chord : ChordPower) (price : Price 2 3) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n * (maxUnitCircleCount n)^2 ≤
        K*(Rate104.logs 3 n + 1)^3*(n^2)^2 :=
  rate_from_counts (by decide) chord price

#print axioms transfer_of_chord
#print axioms rate_from_counts
#print axioms square_from_counts
end Bridge104

end
/- End of Finite104 -/

/- Start of MinLaw104 -/
section

open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]

structure Chart (M : Menu R I W T) (h : Resid R I) (V : Set (Input R)) : Prop where
  code : Described M h V
  convex : Convex ℝ V
  smooth : ∀ i y, ContDiffOn ℝ 1 (fun x => h i x y) V
  cont : ∀ i, Continuous (Function.uncurry (h i))
  pos : ∀ i x y, 0 ≤ h i x y

theorem no_min {M : Menu R I W T} {h : Resid R I} {V : Set (Input R)}
    (ch : Chart M h V) {x b y L} (adj : Adjust h V x b y L)
    (eq : objective h b L x y = radius b)
    (mi : ∀ z, objective h b L x y ≤ objective h b L z y) : False := by
  classical
  let J : Finset I := Finset.univ.filter (fun i => row h b L x y i = radius b)
  have ij (i : I) : i ∈ J ↔ row h b L x y i = radius b := by simp [J]
  have hj : J.Nonempty := by
    obtain ⟨i,e⟩ := reaches (row h b L x y)
    exact ⟨i,(ij i).mpr (e.trans eq)⟩
  by_cases small : J.card ≤ Fintype.card R
  · let U := {z : Input R | ∀ i, i ∉ J → row h b L z y i < radius b}
    have hu : U ∈ 𝓝 x := by
      change ∀ᶠ z in 𝓝 x, ∀ i, i ∉ J → row h b L z y i < radius b
      refine eventually_all.mpr (fun i => ?_)
      by_cases e : i ∈ J
      · exact Eventually.of_forall (fun _ a => False.elim (a e))
      have s : row h b L x y i < radius b :=
        lt_of_le_of_ne ((below _ i).trans eq.le) (mt (ij i).mpr e)
      have c : Continuous (fun z => row h b L z y i) := by
        have c1 : Continuous (fun z => h i z y) :=
          (ch.cont i).comp (continuous_id.prodMk continuous_const)
        have c2 : Continuous (Ball104.cost (center b)) := by
          unfold Ball104.cost
          exact continuous_finsetSum _ fun j _ => by fun_prop
        exact (c2.add (continuous_const.mul c1)).add continuous_const
      have ev : ∀ᶠ z in 𝓝 x, row h b L z y i < radius b :=
        (isOpen_lt c continuous_const).mem_nhds s
      filter_upwards [ev] with z hz using fun _ => hz
    obtain ⟨z,zu,drop⟩ := smaller adj J hj (Nat.le_succ_of_le small) (fun i hi => (ij i).mp hi) U hu
    obtain ⟨i,e⟩ := reaches (row h b L z y)
    have lo : radius b ≤ row h b L z y i := eq.ge.trans ((mi z).trans e.ge)
    by_cases h : i ∈ J
    · exact (not_lt_of_ge lo) (drop i h)
    · exact (not_lt_of_ge lo) (zu i h)
  obtain ⟨A,sub,ca⟩ := Finset.exists_subset_card_eq (show Fintype.card R + 1 ≤ J.card by omega)
  exact few adj ch.convex (fun i => ch.smooth i y) A ca (fun i hi => (ij i).mp (sub hi))

theorem one_polynomial (M : Menu R I W T) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ price (Fintype.card W) (Fintype.card T) ∧
    ∀ (h : Resid R I) (V : Set (Input R)), Chart M h V →
      ∀ x y, V ∈ 𝓝 x → (∀ i, h i x y = 0) → eval y G ≠ 0 →
      ∀ U ∈ 𝓝 x, {y' | ∃ w ∈ U, ∀ i, h i w y' = 0} ∈ 𝓝 y := by
  obtain ⟨D,nd,dd,adjust⟩ := adjust_menu M
  obtain ⟨G,ng,dg,go⟩ := threshold nd
  refine ⟨G,ng,dg.trans dd,?_⟩
  intro h V ch
  apply go h V ch.cont ch.pos
  intro b y L x _ xv eq mi
  by_contra pass
  exact no_min ch (adjust _ _ ch.code x xv b y L pass) eq mi

#print axioms one_polynomial
end Circle5

end
end
/- End of MinLaw104 -/

/- Start of ActualFour5 -/
section


/-! Four bounds measured on actual endpoint disks. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

namespace Patch
variable {z : FiniteTrace sl γ τ} (p t : Patch z η)
set_option maxHeartbeats 1500000
def overlap := z.μ.mass (fun i => p.area (z.r.q i) ∧ t.area (z.r.u i))

theorem q_first (d:Bool) :
    p.overlap t - 9*η ≤ p.q false * p.q true * t.q d := by
  have pos := (lt_of_lt_of_eq t.ticket.pos t.tol).le
  have a := (t.read d).2.2 _ p.as_Q
  have h : p.overlap t ≤ z.μ.mass (fun i => p.area (z.r.q i) ∧ t.side d (z.r.u i)) := by
    apply z.μ.mono
    intro i hi
    exact ⟨hi.1, by cases d; exact hi.2.1; exact hi.2.2⟩
  have b : p.overlap t - t.r d * p.cell z.r.q ≤ 2*η :=
    (sub_le_sub h le_rfl).trans (le_trans (le_abs_self _) a)
  have equal (x:ℝ) : x-x ≤ 2*η := by rw [sub_self]; positivity
  have drift (x:Bool) : t.r x - t.q x ≤ 2*η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact (t.read x).1)
  exact Trace5.patch_price pos b ((le_abs_self _).trans (p.pair _ (.inl rfl)))
    (z.μ.mass_nonneg _) (z.μ.mass_le_one _) (z.μ.mass_nonneg _) (z.μ.mass_le_one _)
    (z.μ.mass_nonneg _) (z.μ.mass_le_one _) (z.μ.mass_nonneg _) (z.μ.mass_le_one _)
    (equal _) (equal _) (drift d)

theorem r_first (d:Bool) :
    p.overlap t - 9*η ≤ t.q false * t.q true * p.q d := by
  have pos := (lt_of_lt_of_eq t.ticket.pos t.tol).le
  have a := (p.read d).2.1 _ t.as_R
  have h : p.overlap t ≤ z.μ.mass (fun i => t.area (z.r.u i) ∧ p.side d (z.r.q i)) := by
    apply z.μ.mono
    intro i hi
    exact ⟨hi.2, by cases d; exact hi.1.1; exact hi.1.2⟩
  have b : p.overlap t - p.q d * t.cell z.r.u ≤ 2*η :=
    (sub_le_sub h le_rfl).trans (le_trans (le_abs_self _) a)
  have equal (x:ℝ) : x-x ≤ 2*η := by rw [sub_self]; positivity
  have drift (x:Bool) : t.r x - t.q x ≤ 2*η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact (t.read x).1)
  exact Trace5.patch_price pos b ((le_abs_self _).trans (t.pair _ (.inr rfl)))
    (z.μ.mass_nonneg _) (z.μ.mass_le_one _) (z.μ.mass_nonneg _) (z.μ.mass_le_one _)
    (z.μ.mass_nonneg _) (z.μ.mass_le_one _) (z.μ.mass_nonneg _) (z.μ.mass_le_one _)
    (drift _) (drift _) (equal _)

#print axioms q_first
#print axioms r_first
end Patch
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of ActualFour5 -/

/- Start of FinalTrace5 -/
section


/-! The finite trace has all the requested disks and the tail simultaneously. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}



open MeshInteger5

structure AllTests (z:FiniteTrace sl γ τ) (N:ℕ) : Prop where
  far : z.μ.mass (fun i => (N:ℝ)^3 < |z.horizontal i|) ≤ 1/(N:ℝ)
  mesh : ∀ i∈integers N, ∀ u∈integers N,
    ∃ t:Ticket, t.a = slope N i ∧ t.u = slope N u ∧ t.η = 1/(N:ℝ)^4000 ∧
      Answer z.b z.r z.D t z.x z.h

set_option maxHeartbeats 2100000 in
theorem final_trace {T:Task} {a β:ℝ} {N:ℕ}
    (tail : rareAt sl γ τ T β (c/32)) (cut:a≤β) (ha:0<a) (ua:a≤1)
    (hc:0<c) (uc:c≤1) (full:Complete l) (ready:Ready T M g p V.card)
    (fat:c*b.base.S ≤ room b (book b))
    (size:1000 * costC γ / gapRequest γ a c ≤ (N:ℝ))
    (axes:Budget b r D ((N:ℝ)^8) (1/(N:ℝ)^6417))
    (strip:Strip.Both b r (book b) (flat A D.links) (1/(N:ℝ)^4000) (1/(N:ℝ)^2417)) :
    ∃ z : FiniteTrace sl γ τ, AllTests z N ∧
      a ≤ z.d ∧ a/32 < z.d - 3/4*z.e (7/8) := by
  have scale := enough D.pos ha ua hc uc size
  obtain ⟨k,R,lk,uk,h,all⟩ := enumerate_mesh (N:=N) (by exact_mod_cast scale.big)
  obtain ⟨z,ok⟩ := one_trace b r D tail cut ha hc full ready fat scale axes strip R
    (by exact_mod_cast lk) (by exact_mod_cast uk) h
  refine ⟨z,⟨ok.tail,?_⟩,ok.retained,ok.gap⟩
  intro i hi u hu
  obtain ⟨j,hj,v,w⟩ := all i hi u hu
  exact ⟨R j,v,w,(h j hj).1,ok.answers j hj⟩

theorem AllTests.patches {z:FiniteTrace sl γ τ} {N:ℕ} (ok:AllTests z N)
    (i u:ℤ) (hi:i∈integers N) (hu:u∈integers N) (x y:z.b.base.K) :
    ∃ P : FiniteTrace.Patch z (1/(N:ℝ)^4000),
      P.side false = z.disk false (slope N i) x ∧
      P.side true = z.disk true (slope N u) y := by
  obtain ⟨t,l,r,e,H⟩ := ok.mesh i hi u hu
  rw [←l,←r]
  exact ⟨⟨t,H,e,x,y⟩,rfl,rfl⟩

#print axioms final_trace
#print axioms AllTests.patches
end Dial
end
end Erdos104C4.Bridge

end
/- End of FinalTrace5 -/

/- Start of SmallCell5 -/
section

/-! Convert one matching condition per axis into a contribution to E. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

namespace Patch
variable {z : FiniteTrace sl γ τ} (p : Patch z η)
set_option maxHeartbeats 1800000
def short (z : FiniteTrace sl γ τ) (i:↥z.A) :=
  z.v.inside (2*((7/8)*z.h)) (Triad.disc (z.b.base.p (z.r.q i)) (z.b.base.p (z.r.u i)))
def charge := z.μ.mass (fun i => p.area (z.r.q i) ∧ short z i)
def missing (d:Bool) := z.μ.mass (fun i =>
    (p.area (z.r.q i) ∧ p.side d (z.r.u i)) ∧ ¬ short z i)

theorem matching (d:Bool) :
    p.q false * p.q true * p.q d ≤ p.charge + 5*η + p.missing d := by
  let A := fun i => p.area (z.r.q i) ∧ p.side d (z.r.u i)
  have cover : z.μ.mass A ≤ p.charge + p.missing d := by
    refine le_trans (z.μ.mono ?_) (z.μ.union _ _)
    intro i hi
    by_cases hs : short z i
    · exact Or.inl ⟨hi.1,hs⟩
    · exact Or.inr ⟨hi,hs⟩
  have h : p.r d * p.cell z.r.q - z.μ.mass A ≤ 2*η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact (p.read d).2.2 _ p.as_Q)
  have x : p.q false * p.q true - p.cell z.r.q ≤ η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact p.pair _ (.inl rfl))
  have y : p.q d - p.r d ≤ 2*η := (le_abs_self _).trans (p.read d).1
  have nn := (lt_of_lt_of_eq p.ticket.pos p.tol).le
  have a : (p.q false*p.q true - p.cell z.r.q)*p.q d ≤ η :=
    (mul_le_mul_of_nonneg_right x (z.μ.mass_nonneg _)).trans
      (mul_le_of_le_one_right nn (z.μ.mass_le_one _))
  have b : (p.q d-p.r d)*p.cell z.r.q ≤ 2*η :=
    (mul_le_mul_of_nonneg_right y (z.μ.mass_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (z.μ.mass_le_one _))
  linarith only [cover,h,a,b]

theorem average {e:ℝ} (m : ∀ d, p.missing d ≤ e) :
    p.q false * p.q true * (p.q false + p.q true) / 2 ≤ p.charge + (5*η+e) := by
  linarith only [p.matching true,p.matching false,m true,m false]
#print axioms matching
#print axioms average
end Patch
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of SmallCell5 -/

/- Start of LogRate104 -/
section

/-! The revised Gaussian estimate permits the threshold Price 2 2 on paper.
The two counting inputs are explicit hypotheses in Lean. -/
open Erdos104
namespace Bridge104

theorem rate_22 (chord : ChordPower) (price : Price 2 2) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Rate104.logs 2 n * (maxUnitCircleCount n)^2 ≤
        K*(Rate104.logs 3 n + 1)^2*(n^2)^2 :=
  rate_from_counts (by decide) chord price

#print ChordPower
#print Price
#print Window
#check rate_22
#print axioms rate_22
end Bridge104

end
/- End of LogRate104 -/

/- Start of Quantitative104 -/
section



/-! Quantitative extension, conditional only on the two counting estimates.
Wage and slow are defined in Slow104. The exact cost, with floors on log
and square root, is preserved up to absolute constants. -/
open Erdos104 Rate104
namespace Bridge104

theorem sharp_from_counts (chord : ChordPower) (price : SlowPrice) :
    ∃ A K N : ℕ, ∀ n : ℕ, N ≤ n →
      logs 2 n * (maxUnitCircleCount n)^2 ≤
        K*(logs 3 n+1)^2*slow A (22*(logs 3 n+1))*(n^2)^2 := by
  obtain ⟨C,hc,tr⟩ := transfer_of_chord chord
  obtain ⟨A,w⟩ := slow_price price
  exact ⟨A, retain_slow hc tr w⟩

#print ChordPower
#print SlowPrice
#print wage
#print slow
#check sharp_from_counts
#print axioms sharp_from_counts
end Bridge104

end
/- End of Quantitative104 -/

/- Start of Root104 -/
section


/-! A stretched exponential of the second logarithm.
This file uses the exact maximum and two finite counting hypotheses. -/

open Erdos104 Rate104

namespace Bridge104

def RootPrice (p : ℕ) : Prop :=
  ∃ A : ℕ, ∀ s m j : ℕ, 4 ≤ s →
    2^(A*s^p) ≤ m → Window m j → 1000000*2^s*j ≤ m^2

theorem root_size {p : ℕ} (price : RootPrice p) :
    ∃ A : ℕ, ∀ s m : ℕ, 4 ≤ s →
      2^(A*s^p) ≤ m → 1000000*2^s*size m ≤ m^2 := by
  obtain ⟨A,a⟩ := price
  refine ⟨A,?_⟩
  intro s m hs hm
  have hp : 0 < 1000000*2^s := by positivity
  have b : size m ≤ m^2 / (1000000*2^s) := by
    unfold size
    apply csSup_le'
    intro j hj
    exact (Nat.le_div_iff_mul_le hp).mpr (by
      rw [Nat.mul_comm]
      exact a s m j hs hm hj)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp b

theorem root_step {p : ℕ} (hp : 1 ≤ p)
    (chord : ChordPower) (price : RootPrice p) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ s n : ℕ, 4 ≤ s → tower 2 (B*s^p) ≤ n →
      2^s*maxUnitCircleCount n < n^2 := by
  obtain ⟨C,hc,tr⟩ := transfer_of_chord chord
  obtain ⟨A,win⟩ := root_size price
  refine ⟨(A+22)*C,Nat.mul_pos (by omega) hc,?_⟩
  intro s n hs hn
  let t := (A+21)*s^p
  let k := 2^t
  let d := 2^s
  have le : s ≤ s^p := Nat.le_self_pow (by omega) _
  have hd : 2 ≤ d :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s by omega)
  have fee : 1000000*d ≤ k := by
    have hx : 20+s ≤ t := by unfold t; nlinarith
    calc
      1000000*d ≤ 2^20 * 2^s := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(20+s) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hx
  have ht : 2^((2*k)^C) ≤ n := by
    have h : (t+1)*C ≤ (A+22)*C*s^p := by
      rw [mul_right_comm (A+22) C (s^p)]
      exact Nat.mul_le_mul_right C (by unfold t; nlinarith)
    have p' : (2*k)^C = 2^((t+1)*C) := by
      unfold k
      rw [pow_mul (2:ℕ) (t+1) C, pow_succ 2 t, mul_comm (2:ℕ) (2^t)]
    rw [p']
    exact le_trans (monotone_tower 2 h) hn
  have uf : 1000000*d*size (2*k) ≤ (2*k)^2 := by
    apply win s (2*k) hs
    have h : A*s^p ≤ t := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (show k ≤ 2*k by omega)
  have dp' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have np' : (0:ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) ht)
  have r := scalar dp' np'
    (by exact_mod_cast fee : 1000000*(d:ℝ) ≤ (k:ℝ))
    (by exact_mod_cast uf : 1000000*(d:ℝ)*(size (2*k):ℝ) ≤ (2*(k:ℝ))^2)
    (tr k d n hd fee ht)
  change d*maxUnitCircleCount n < n^2
  exact_mod_cast r

theorem root_rate {p : ℕ} (hp : 1 ≤ p)
    (chord : ChordPower) (price : RootPrice p) :
    ∃ B N : ℕ, 1 ≤ B ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      B*s^p ≤ logs 2 n ∧ logs 2 n < B*(s+1)^p ∧
      2^s*maxUnitCircleCount n < n^2 := by
  obtain ⟨B,hb,r⟩ := root_step hp chord price
  refine ⟨B,tower 2 (B*4^p),hb,?_⟩
  intro n hn
  have w := monotone_logs 2 hn
  rw [logs_inv] at w
  have u : ∃ i : ℕ, 4 ≤ i ∧ logs 2 n < B*i^p := by
    refine ⟨logs 2 n + 4,by omega,?_⟩
    exact lt_of_lt_of_le (by omega : logs 2 n < logs 2 n + 4)
      ((Nat.le_self_pow (by omega : p ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hb))
  let i := Nat.find u
  have a : 4 ≤ i ∧ logs 2 n < B*i^p := Nat.find_spec u
  have hi : 4 < i := by
    have h' : i ≠ 4 := by
      intro e
      have u' := a.2
      rw [e] at u'
      omega
    omega
  have hs : B*(i-1)^p ≤ logs 2 n :=
    le_of_not_gt fun h => Nat.find_min u (show i-1 < i by omega) ⟨by omega,h⟩
  refine ⟨i-1,by omega,hs,?_,r _ _ (by omega) ?_⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2
  · exact (monotone_tower 2 hs).trans
      (round_down ((monotone_tower 2 (show 1 ≤ B*4^p from Nat.mul_pos hb (by positivity))).trans hn))

theorem fifth_rate (chord : ChordPower) (price : RootPrice 5) :
    ∃ B N : ℕ, 1 ≤ B ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      B*s^5 ≤ logs 2 n ∧ logs 2 n < B*(s+1)^5 ∧
      2^s*maxUnitCircleCount n < n^2 :=
  root_rate (by decide) chord price

#print ChordPower
#print RootPrice
#check fifth_rate
#print axioms fifth_rate
end Bridge104

end
/- End of Root104 -/

/- Start of Family104 -/
section


open Set Filter Topology MvPolynomial
open scoped Classical
noncomputable section
namespace Circle5
open Ball104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]

structure Family (M : Menu R I W T) {E : Type} (C V : Set (Input R))
    (S : E → Input R → Out) : Prop where
  closed : IsClosed C
  inside : IsOpen V
  cont : ∀ e, Continuous (S e)
  graph : ∀ e, ∃ h : Resid R I, Chart M h V ∧
    ∀ x ∈ V, ∀ y, (∀ i, h i x y = 0) ↔ x ∈ C ∧ S e x = y

def Frees (M : Menu R I W T) (G : Bridge104.Test) : Prop :=
  ∀ (E : Type) [Fintype E] (C V : Set (Input R)) (S : E → Input R → Out),
    Family M C V S → ∀ x ∈ C ∩ V,
    (∀ e, eval (fun i => (S e x i : ℂ)) G ≠ 0) →
    ∀ U ∈ 𝓝 x, ∃ z ∈ (U ∩ V) ∩ C, ∀ e, AlgebraicIndependent ℚ (S e z)

theorem free_menu (M : Menu R I W T) :
    ∃ G : Bridge104.Test, G ≠ 0 ∧ G.totalDegree ≤ price (Fintype.card W) (Fintype.card T) ∧
      Frees M G := by
  obtain ⟨g,ng,dg,go⟩ := one_polynomial M
  obtain ⟨G,n,d,pass⟩ := real_test g ng
  refine ⟨G,n,d.trans dg,?_⟩
  intro E inst C V S law x hx ok U hu
  obtain ⟨O,sub,op,xo⟩ := mem_nhds_iff.mp hu
  let B : Set (Input R) := ⋂ e, {w | eval (S e w) g ≠ 0}
  have bo : IsOpen B := isOpen_iInter_of_finite fun e =>
    isOpen_ne_fun ((continuous_eval g).comp (law.cont e)) continuous_const
  have xb : x ∈ B := mem_iInter.mpr (fun e => pass (S e x) (ok e))
  have moves (z : Input R) (zc : z ∈ C) (hz : z ∈ (O ∩ V) ∩ B)
      (e : E) (N : Set (Input R)) (hn : N ∈ 𝓝 z) :
      {y | ∃ w ∈ N ∩ C, S e w = y} ∈ 𝓝 (S e z) := by
    obtain ⟨h,ch,he⟩ := law.graph e
    have gv : eval (S e z) g ≠ 0 := mem_iInter.mp hz.2 e
    have zv := law.inside.mem_nhds hz.1.2
    have zero := (he z hz.1.2 (S e z)).mpr ⟨zc,rfl⟩
    have localMove := go h V ch z (S e z) zv zero gv (N ∩ V) (inter_mem hn zv)
    apply Filter.mem_of_superset localMove
    rintro y ⟨w,⟨wn,wv⟩,hit⟩
    obtain ⟨wc,ws⟩ := (he w wv y).mp hit
    exact ⟨w,⟨wn,wc⟩,ws⟩
  obtain ⟨z,⟨zc,⟨zo,zv⟩,_⟩,free⟩ := chart_dense C ((O ∩ V) ∩ B)
    law.closed ((op.inter law.inside).inter bo) ⟨x,hx.1,⟨xo,hx.2⟩,xb⟩
    (fun w e => S e w) law.cont moves
  exact ⟨z,⟨⟨sub zo,zv⟩,zc⟩,free⟩

#print axioms free_menu
end Circle5

end
end
/- End of Family104 -/

/- Start of Programs104 -/
section

/-! A single finite menu of all programs made from quadratic equations.
Each instruction is stored by one of four tags and three variable names.
No coefficients from a particular real configuration occur in the menu. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5
abbrev NameSet (R I W : Type) := W ⊕ Par R I
abbrev Instr (D : Type) := Fin 4 × D × D × D
abbrev Program (D : Type) (d : ℕ) := Fin d → Instr D
variable {D R I W : Type} {d : ℕ}

def line (a : Instr D) : MvPolynomial D ℝ :=
  let u := X a.2.1
  let v := X a.2.2.1
  let w := X a.2.2.2
  if a.1 = 0 then u else if a.1 = 1 then u - C 1 else
  if a.1 = 2 then u - (v + w) else u - v*w

def poly (p : Program D d) : MvPolynomial D ℝ :=
  ∑ i, line (p i) ^ 2

theorem line_deg (a : Instr D) : (line a).totalDegree ≤ 2 := by
  unfold line
  dsimp only
  split
  · simp
  split
  · exact (totalDegree_sub _ _).trans (by simp)
  split
  · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans (by simp)))
  · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))

theorem poly_deg (p : Program D d) : (poly p).totalDegree ≤ 4 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (line_deg _))

theorem poly_zero (p : Program D d) (z : D → ℝ) :
    eval z (poly p) = 0 ↔ ∀ i, eval z (line (p i)) = 0 := by
  simp only [poly,map_sum,map_pow]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sq_eq_zero_iff]

def programs (R I W : Type) (d : ℕ) :
    Menu R I W (Program (NameSet R I W) d) where
  law := poly
  deg := poly_deg
  pos := by
    intro p w y
    simp only [poly,map_sum,map_pow]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem program_count (r i w d : ℕ) :
    Fintype.card (Program (NameSet (Fin r) (Fin i) (Fin w)) d) =
      (4*(w+r+i+4)^3)^d := by
  simp [Program,Instr,NameSet,Par,Aux,Fintype.card_fun,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_option]
  ring

#print axioms poly_deg
#print axioms poly_zero
#print axioms program_count
end Circle5

end
end
/- End of Programs104 -/

/- Start of BlocksEight5 -/
section


/-! Convert one matching condition per axis into a contribution to E. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

namespace Patch
variable {z : FiniteTrace sl γ τ} (p : Patch z η)
set_option maxHeartbeats 1800000
def splitAtT (t : ℝ) (z : FiniteTrace sl γ τ) (i:↥z.A) :=
  z.v.inside (2*(t*z.h)) (Triad.disc (z.b.base.p (z.r.q i)) (z.b.base.p (z.r.u i)))
def price (t : ℝ) := z.μ.mass (fun i => p.area (z.r.q i) ∧ splitAtT t z i)
def unpaid (t:ℝ) (d:Bool) := z.μ.mass (fun i =>
    (p.area (z.r.q i) ∧ p.side d (z.r.u i)) ∧ ¬ splitAtT t z i)

theorem matchingAt (t:ℝ) (d:Bool) :
    p.q false * p.q true * p.q d ≤ p.price t + 5*η + p.unpaid t d := by
  let A := fun i => p.area (z.r.q i) ∧ p.side d (z.r.u i)
  have cover : z.μ.mass A ≤ p.price t + p.unpaid t d := by
    refine le_trans (z.μ.mono ?_) (z.μ.union _ _)
    intro i hi
    by_cases hs : splitAtT t z i
    · exact Or.inl ⟨hi.1,hs⟩
    · exact Or.inr ⟨hi,hs⟩
  have h : p.r d * p.cell z.r.q - z.μ.mass A ≤ 2*η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact (p.read d).2.2 _ p.as_Q)
  have x : p.q false * p.q true - p.cell z.r.q ≤ η :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact p.pair _ (.inl rfl))
  have y : p.q d - p.r d ≤ 2*η := (le_abs_self _).trans (p.read d).1
  have nn := (lt_of_lt_of_eq p.ticket.pos p.tol).le
  have a : (p.q false*p.q true - p.cell z.r.q)*p.q d ≤ η :=
    (mul_le_mul_of_nonneg_right x (z.μ.mass_nonneg _)).trans
      (mul_le_of_le_one_right nn (z.μ.mass_le_one _))
  have b : (p.q d-p.r d)*p.cell z.r.q ≤ 2*η :=
    (mul_le_mul_of_nonneg_right y (z.μ.mass_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (z.μ.mass_le_one _))
  linarith only [cover,h,a,b]

theorem avgAt (t:ℝ) {e:ℝ} (m : ∀ d, p.unpaid t d ≤ e) :
    p.q false * p.q true * (p.q false + p.q true) / 2 ≤ p.price t + (5*η+e) := by
  linarith only [p.matchingAt t true,p.matchingAt t false,m true,m false]
#print axioms matchingAt
#print axioms avgAt
end Patch
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

/-! Apply only the two forward tests to the measured window. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 2200000

structure Block8 (z : FiniteTrace sl γ τ) (η : ℝ) where
  edges : Finset ℕ
  x : Diagonal5.Axis edges ℕ
  y : Diagonal5.Axis edges ℕ
  cell : ℕ → ℕ → Patch z η
  margins : ∀ i∈x.labels, ∀ j∈y.labels,
    (cell i j).q false = x.mass i ∧ (cell i j).q true = y.mass j

namespace Block8
variable {z : FiniteTrace sl γ τ} (R : Block8 z η)

def src (e:ℕ) := R.cell (R.x.code e).1 (R.y.code e).1
def tgt (e:ℕ) := R.cell (R.x.code e).2 (R.y.code e).2
def rectangle (e:ℕ) (j:↥z.A) :=
  (R.src e).area (z.r.q j) ∧ (R.tgt e).area (z.r.u j)
def total := ∑ e ∈ R.edges, z.μ.mass (R.rectangle e)
def value (t:ℝ) := ∑ i ∈ R.x.labels, ∑ j ∈ R.y.labels, (R.cell i j).price t
def boxes : ℝ := (R.x.labels.card:ℝ)*R.y.labels.card

theorem actual (e:ℕ) (h:e∈R.edges) :
    Diagonal5.Two R.x R.y e (z.μ.mass (R.rectangle e) - 3*(3*η)) := by
  have u := R.x.allowed e h
  have v := R.y.allowed e h
  obtain ⟨a,c⟩ := R.margins _ u.1 _ v.1
  obtain ⟨b,d⟩ := R.margins _ u.2.1 _ v.2.1
  change (R.src e).q false = _ at a
  change (R.src e).q true = _ at c
  change (R.tgt e).q false = _ at b
  change (R.tgt e).q true = _ at d
  have s : z.μ.mass (R.rectangle e) - 3*(3*η) ≤
      (R.src e).overlap (R.tgt e) - 9*η := by
    change (R.src e).overlap (R.tgt e)-_ ≤ _
    linarith only [lt_of_lt_of_eq (R.src e).ticket.pos (R.src e).tol]
  have p := fun i => s.trans ((R.src e).q_first (R.tgt e) i)
  unfold Diagonal5.Two
  rw [←a,←b,←c,←d]
  exact ⟨p false,p true⟩

def mass := R.x.W*R.y.W
def mean := (Diagonal5.mean R.x + Diagonal5.mean R.y) / 2

theorem upper :
    R.total ≤ R.mass * R.mean * (1-R.mean) + R.edges.card*(3*(3*η)) := by
  refine (Diagonal5.window R.x R.y (fun e=>z.μ.mass (R.rectangle e)) (3*η) R.actual).trans ?_
  unfold mean mass
  exact le_of_eq (by ring)

theorem identity :
    R.mass * R.mean = ∑ i ∈ R.x.labels, ∑ j ∈ R.y.labels,
      R.x.mass i * R.y.mass j * (R.x.mass i + R.y.mass j)/2 := by
  have e (a b : ℝ) : a*b*(a+b)/2 = (a^2*b+a*b^2)/2 := by ring
  simp only [e,div_eq_mul_inv, sum_add_distrib,← mul_sum,← sum_mul]
  unfold mass mean
  have h : (R.x.V * R.y.W + R.x.W * R.y.V) * (2:ℝ)⁻¹ =
      R.x.W * R.y.W * ((Diagonal5.mean R.x+Diagonal5.mean R.y)/2) := by
    rw [Diagonal5.normalized R.x, Diagonal5.normalized R.y]
    ring
  unfold Diagonal5.Axis.V Diagonal5.Axis.W at *
  linarith only [h]

theorem lower (t:ℝ) {loss:ℝ}
    (fees : ∀ i∈R.x.labels, ∀ j∈R.y.labels, ∀ d, (R.cell i j).unpaid t d ≤ loss) :
    R.mass * R.mean ≤ R.value t + R.boxes*(5*η+loss) := by
  rw [R.identity]
  have h := sum_le_sum (s:=R.x.labels) fun i hi => sum_le_sum (s:=R.y.labels) fun j hj =>
    (R.cell i j).avgAt t (fees i hi j hj)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  unfold value boxes
  rw [mul_assoc (R.x.labels.card:ℝ),mul_add (R.y.labels.card:ℝ),mul_add (R.x.labels.card:ℝ)]
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [(R.margins i hi j hj).1,(R.margins i hi j hj).2]

#print axioms actual
#print axioms lower
#print axioms upper
end Block8
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of BlocksEight5 -/

/- Start of Duplex5 -/
section

/-! Reuse the two-tail selection of soyo174-aku with explicit costs and the full grid. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}



open MeshInteger5


def menu (d:Duplex sl γ c τ) (hc:0<c) : Schedule sl γ c τ := by
  let ρ := c*d.a/(16*base γ)
  have pos := d.pos
  have bp := base_pos γ
  have h : 0<ρ := by unfold ρ; positivity
  have t : 0<1+ρ := by linarith
  refine ⟨d,1/(1+ρ),ρ,by positivity,?_,h,?_⟩
  · rw [div_lt_iff₀ t]; linarith
  intro P S bound
  have price : ρ*P ≤ c*d.a*S/8 := by
    refine (mul_le_mul_of_nonneg_left bound h.le).trans ?_
    exact le_of_eq (by unfold ρ;field_simp;ring)
  refine ⟨?_,price⟩
  have a : 1-1/(1+ρ) = 1/(1+ρ)*ρ := by field_simp;ring
  rw [a,mul_assoc]
  exact mul_le_mul_of_nonneg_left price (by positivity)

set_option maxHeartbeats 2200000 in
theorem two_trace (d:Duplex sl γ c τ) {N:ℕ}
    (hc:0<c) (uc:c≤1) (full:Complete l)
    (left:Ready d.first M g p V.card) (right:Ready d.second M g p V.card)
    (fat:c*b.base.S ≤ room b (book b))
    (size:1000 * costC γ / gapRequest γ d.b (c*d.a) ≤ (N:ℝ))
    (axes:Budget b r D ((N:ℝ)^8) (1/(N:ℝ)^6417))
    (strip:Strip.Both b r (book b) (flat A D.links) (1/(N:ℝ)^4000) (1/(N:ℝ)^2417)) :
    ∃ z : FiniteTrace sl γ τ, AllTests z N ∧
      d.b ≤ z.d ∧ gapRequest γ d.b (c*d.a) < z.d+z.d^2-z.e (menu d hc).t := by
  let A' := menu d hc
  have scale := enough D.pos d.cut (d.order.trans d.cap) (mul_pos hc d.pos)
    (mul_le_one₀ uc d.pos.le d.cap) size
  obtain ⟨k,R,lk,uk,h,all⟩ := enumerate_mesh (N:=N) (by exact_mod_cast scale.big)
  have count : (N:ℝ) ≤ (k:ℝ) := by exact_mod_cast lk
  have pk : 0 < k := by
    have : 0 < (k:ℝ) := by linarith [scale.big]
    exact_mod_cast this
  have pay : ∀ j<k, Order b r D (book b) A'.b (headPrice A' k) (R j) := by
    intro j hj
    exact mesh_order b r D scale.big scale.width d.cut scale.cutoff
      (by exact_mod_cast uk) scale.coarse (h j hj) axes strip
  obtain ⟨x,h',_,hp,⟨gd,gap⟩,ans,avoid⟩ :=
    seat b r D A' hc full left right (Subset.refl _)
      (b.base.symmetric (book_pos b)) fat R pk pay
  let z : FiniteTrace sl γ τ := {
    α:=α,E:=E,X:=X,Y:=Y,Z:=Z,V:=V,A:=A,s:=s,H:=H,l:=l,U:=U,O:=O,
    M:=M,g:=g,p:=p,b:=b,r:=r,D:=D,full:=full,x:=x,h:=h',pos:=hp}
  refine ⟨z,⟨z.depth scale.big count scale.first scale.low avoid,?_⟩,gd,?_⟩
  · intro i hi u hu
    obtain ⟨j,hj,v,w⟩ := all i hi u hu
    exact ⟨R j,v,w,(h j hj).1,ans j hj⟩
  · have eq : gapRequest γ d.b (c*d.a) = A'.ρ*A'.b := by
      change _ = c*d.a/(16*base γ) * d.b
      unfold gapRequest; ring
    rw [eq]
    exact gap

#print axioms two_trace
end Dial
end
end Erdos104C4.Bridge

end
/- End of Duplex5 -/

/- Start of Regions5 -/
section



/-! Insert the measured patch bounds into the weighted graph estimate. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 2200000

structure Region (z : FiniteTrace sl γ τ) (η : ℝ) where
  edges : Finset ℕ
  x : Trace5.Axis edges ℕ
  y : Trace5.Axis edges ℕ
  cell : ℕ → ℕ → Patch z η
  margins : ∀ i∈x.labels, ∀ j∈y.labels,
    (cell i j).q false = x.mass i ∧ (cell i j).q true = y.mass j

namespace Region
variable {z : FiniteTrace sl γ τ} (R : Region z η)

def src (e:ℕ) := R.cell (R.x.code e).1 (R.y.code e).1
def tgt (e:ℕ) := R.cell (R.x.code e).2 (R.y.code e).2
def rectangle (e:ℕ) (j:↥z.A) :=
  (R.src e).area (z.r.q j) ∧ (R.tgt e).area (z.r.u j)
def total := ∑ e ∈ R.edges, z.μ.mass (R.rectangle e)
def value := ∑ i ∈ R.x.labels, ∑ j ∈ R.y.labels, (R.cell i j).charge
def boxes : ℝ := (R.x.labels.card:ℝ)*R.y.labels.card

theorem actual (e:ℕ) (h:e∈R.edges) :
    Trace5.Four R.x R.y e (z.μ.mass (R.rectangle e) - 5*(2*η)) := by
  have u := R.x.allowed e h
  have v := R.y.allowed e h
  obtain ⟨a,c⟩ := R.margins _ u.1 _ v.1
  obtain ⟨b,d⟩ := R.margins _ u.2.1 _ v.2.1
  change (R.src e).q false = _ at a
  change (R.src e).q true = _ at c
  change (R.tgt e).q false = _ at b
  change (R.tgt e).q true = _ at d
  have s : z.μ.mass (R.rectangle e) - 5*(2*η) ≤
      (R.src e).overlap (R.tgt e) - 9*η := by
    change (R.src e).overlap (R.tgt e)-_ ≤ _
    linarith only [lt_of_lt_of_eq (R.src e).ticket.pos (R.src e).tol]
  have p := fun i => s.trans ((R.src e).q_first (R.tgt e) i)
  have q := fun i => s.trans ((R.src e).r_first (R.tgt e) i)
  unfold Trace5.Four
  rw [←a,←b,←c,←d]
  exact ⟨by linarith only [p false],by linarith only [q false],
    by linarith only [p true],by linarith only [q true]⟩

theorem estimate {loss:ℝ}
    (fees : ∀ i∈R.x.labels, ∀ j∈R.y.labels, ∀ d, (R.cell i j).missing d ≤ loss) :
    R.total ≤ 3/4 * (R.value + R.boxes*(5*η+loss)) + R.edges.card*(5*(2*η)) := by
  refine (Trace5.window R.x R.y (fun e=>z.μ.mass (R.rectangle e)) (2*η) R.actual).trans ?_
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Trace5.add_cells]
  have h := sum_le_sum (s:=R.x.labels) fun i hi => sum_le_sum (s:=R.y.labels) fun j hj =>
    (R.cell i j).average (fees i hi j hj)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  unfold value boxes
  rw [mul_assoc (R.x.labels.card:ℝ),mul_add (R.y.labels.card:ℝ),mul_add (R.x.labels.card:ℝ)]
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [(R.margins i hi j hj).1,(R.margins i hi j hj).2]

#print axioms actual
#print axioms estimate
end Region
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of Regions5 -/

/- Start of Dense104 -/
section


/-! A quantitative compression of a dense table. This is the new geometric
input in addition to the uniform chord count and independent shape bound. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

open Rate104

def scaleIndex (s : ℕ) := s * (Nat.log 2 s + 1)

def DenseLift (A s k : ℕ) (G : Test) : Prop :=
  ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
  ∀ U : Finset P, U.card ≤ 2*k → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ passes G t) →
    (2*k)^2 ≤ 1000000*2^s*w.card →
    ∃ m j : ℕ, 2^(A*(64*s)^4) ≤ m ∧ Window m j ∧ m^2 ≤ 2^(64*s)*j

def Compression : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ (k : ℕ) (G : Test), 1000000*2^s ≤ k ∧
    k ≤ tower 2 (B * scaleIndex s) ∧ G ≠ 0 ∧
    G.totalDegree+2 ≤ tower 2 (B * scaleIndex s) ∧ DenseLift A s k G

theorem sparse_good {A s k : ℕ} {G : Test} (hs : 4 ≤ s)
    (price : ∀ r m j : ℕ, 4 ≤ r → 2^(A*r^4) ≤ m →
        Window m j → 1000000*2^r*j ≤ m^2)
    (lift : DenseLift (A+1) s k G)
    (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H) (table : T4.QE.Table J slice P.card) (act : Actual plane J)
    (U : Finset P) (hu : U.card ≤ 2*k) (w : Finset (Row P)) (c : P → Fin 3)
    (ok : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ passes G t) :
    1000000*2^s*w.card < (2*k)^2 := by
  by_contra! dense
  obtain ⟨m,j,hm,hj,r⟩ := lift P H J table act U hu w c ok dense
  have u := price (64*s) m j (by omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ (Nat.le_succ A))).trans hm) hj
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [mul_assoc] at u
  have : 0 < m^2 := by positivity
  omega

theorem from_cell {A s k n : ℕ} {G : Test} (hs : 4 ≤ s)
    (hk : 1000000*2^s ≤ k) (hkn : k ≤ n)
    (price : ∀ r m j : ℕ, 4 ≤ r → 2^(A*r^4) ≤ m →
        Window m j → 1000000*2^r*j ≤ m^2)
    (lift : DenseLift (A+1) s k G)
    {P : Finset ℝ²} (cp : P.card = n) {H : P → P → P → Prop}
    (J : Realization ℂ H) (table : T4.QE.Table J slice n) (act : Actual plane J)
    (a : Finset (Row P))
    (sub : ∀ t ∈ a, H t.1 t.2.1 t.2.2 ∧ passes G t) :
    32*2^s*a.card < n^2 := by
  by_contra! d
  have hp : 0 < 2^s := by positivity
  obtain ⟨U,cu,w,sw,large,c,ok⟩ := disjoint_cell J act a
    (fun t ht => (sub _ ht).1) cp d (by omega : 0 < k)
    (by omega : 128*(32*2^s) ≤ k) hkn
  have fw : 1000000*2^s*w.card < (2*k)^2 := by
    apply sparse_good hs price lift P H J (cp.symm ▸ table) act U cu w c
    intro t ht
    obtain ⟨x,y,z,u,r⟩ := ok t ht
    exact ⟨x,y,z,u,r,(sub t (sw ht)).2⟩
  have : (2*k)^2 ≤ 470016*(2^s*w.card) := by
    calc
      _ = 4*k^2 := by ring
      _ ≤ 4*(3672*(32*2^s)*w.card) := Nat.mul_le_mul_left _ large
      _ = _ := by ring
  rw [mul_assoc] at fw
  omega

#print axioms sparse_good
#print axioms from_cell
end Bridge104

end
end
/- End of Dense104 -/

/- Start of Quarter104 -/
section


/-! The quarter power under the first two counting hypotheses. -/

open Erdos104 Rate104

namespace Bridge104

theorem quarter_rate (chord : ChordPower) (price : RootPrice 4) :
    ∃ B N : ℕ, 1 ≤ B ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      B*s^4 ≤ logs 2 n ∧ logs 2 n < B*(s+1)^4 ∧
      2^s*maxUnitCircleCount n < n^2 :=
  root_rate (by decide) chord price

#print ChordPower
#print RootPrice
#print Window
#check quarter_rate
#print axioms quarter_rate
end Bridge104

end
/- End of Quarter104 -/

/- Start of Physical104 -/
section

open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}

abbrev Sites (P : Finset ℝ²) (R : Type) := Input R → P → ℝ²
abbrev Centers (P : Finset ℝ²) (R : Type) := Input R → Row P → ℝ²

def chords (X : Sites P R) (e : Row P) (z : Input R) (j : Fin 2) :=
  dist (X z e.1) (if j = 0 then X z e.2.1 else X z e.2.2) ^ 2

def hit (X : Sites P R) (Y : Centers P R) (z : Input R) (t : Row P) :=
  dist (X z t.1) (Y z t) = 1 ∧ dist (X z t.2.1) (Y z t) = 1 ∧
    dist (X z t.2.2) (Y z t) = 1

def error1 (u v : ℝ²) := (dist u v ^ 2 - 1) ^ 2

def checkRow (X : Sites P R) (Y : Centers P R) (e t : Row P) (z : Input R) (y : Out) :=
  error1 (X z t.1) (Y z t) + error1 (X z t.2.1) (Y z t) +
  error1 (X z t.2.2) (Y z t) + ((chords X e z 0 - y 0)^2 + (chords X e z 1 - y 1)^2)

theorem check_zero (X : Sites P R) (Y : Centers P R) (e t : Row P) (z : Input R) (y : Out) :
    checkRow X Y e t z y = 0 ↔ hit X Y z t ∧ chords X e z = y := by
  have unit (u v : ℝ²) : error1 u v = 0 ↔ dist u v = 1 := by
    unfold error1
    constructor
    · intro h
      have a : dist u v ^ 2 - 1 = 0 := sq_eq_zero_iff.mp h
      nlinarith [show 0 ≤ dist u v from dist_nonneg]
    · intro h; rw [h]; norm_num
  have pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨rfl,rfl⟩; simp
  unfold checkRow hit
  rw [pair _ _ (by unfold error1; positivity) (by positivity),
      pair _ _ (by unfold error1; positivity) (by unfold error1; positivity),
      pair _ _ (by unfold error1; positivity) (by unfold error1; positivity),
      pair _ _ (by positivity) (by positivity)]
  simp only [unit,sq_eq_zero_iff,sub_eq_zero,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,by funext i; fin_cases i; exact d; exact e⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,congrFun d _,congrFun d _⟩

/-- All physical sites and centers are functions of the same inputs. At this
stage only a base configuration, without an independent shape, is required. -/
structure Recovery (M : Menu R I W T) (U : Finset P) (w : Finset (Row P)) where
  X : Sites P R
  Y : Centers P R
  x : Input R
  V : Set (Input R)
  xv : x ∈ V
  op : IsOpen V
  cv : Convex ℝ V
  sites : ∀ a ∈ U, X x a = a.val
  sep : InjOn (Y x) (w : Set (Row P))
  base : ∀ e ∈ w, hit X Y x e
  site_ct : ∀ a, Continuous (fun z => X z a)
  ctr_ct : ∀ e, Continuous (fun z => Y z e)
  idx : I → Row P
  onto : ∀ t, t ∈ w ↔ ∃ i, idx i = t
  smooth : ∀ e ∈ w, ∀ i y, ContDiffOn ℝ 1 (fun z => checkRow X Y e (idx i) z y) V
  code : ∀ e ∈ w, Described M (fun i => checkRow X Y e (idx i)) V

variable {M : Menu R I W T} {U : Finset P} {w : Finset (Row P)}
def feasible (r : Recovery M U w) := {z | ∀ t ∈ w, hit r.X r.Y z t}

theorem family_real (r : Recovery M U w) :
    Family M (feasible r) r.V (fun e : w => chords r.X e) := by
  have cont (e : Row P) : Continuous (chords r.X e) := by
    apply continuous_pi
    intro i
    unfold chords
    by_cases e0 : i = 0 <;> simp only [e0,if_true,if_false]
    · exact ((r.site_ct _).dist (r.site_ct _)).pow _
    · exact ((r.site_ct _).dist (r.site_ct _)).pow _
  refine ⟨?_,r.op,fun e => cont e,?_⟩
  · unfold feasible hit
    simp only [setOf_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    have cl (a : P) : IsClosed {z | dist (r.X z a) (r.Y z t) = 1} :=
      isClosed_eq ((r.site_ct a).dist (r.ctr_ct t)) continuous_const
    exact (cl t.1).inter ((cl t.2.1).inter (cl t.2.2))
  intro e
  refine ⟨fun i => checkRow r.X r.Y e (r.idx i),⟨r.code e e.property,r.cv,
    r.smooth e e.property,?_,?_⟩,?_⟩
  · intro i
    have h (a : P) := (r.site_ct a).comp (continuous_fst : Continuous (Prod.fst : Input R × Out → Input R))
    have u := (r.ctr_ct (r.idx i)).comp (continuous_fst : Continuous (Prod.fst : Input R × Out → Input R))
    have s := (cont e).comp (continuous_fst : Continuous (Prod.fst : Input R × Out → Input R))
    have k (j : Fin 2) := (continuous_apply j).comp s
    have he (a : P) : Continuous (fun z : Input R × Out => error1 (r.X z.1 a) (r.Y z.1 (r.idx i))) :=
      ((((h a).dist u).pow 2).sub continuous_const).pow 2
    have hd (j : Fin 2) :=
      ((k j).sub ((continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : Input R × Out → Out)))).pow 2
    exact (((he _).add (he _)).add (he _)).add ((hd 0).add (hd 1))
  · intro i x y; unfold checkRow error1; positivity
  · intro z _ y
    constructor
    · intro hz
      have g (i : I) := (check_zero r.X r.Y e (r.idx i) z y).mp (hz i)
      refine ⟨?_,(g (Classical.arbitrary I)).2⟩
      intro t ht
      obtain ⟨i,rfl⟩ := (r.onto t).mp ht
      exact (g i).1
    · rintro ⟨hz,eq⟩ i
      exact (check_zero r.X r.Y e (r.idx i) z y).mpr
        ⟨hz _ ((r.onto _).mpr ⟨i,rfl⟩),eq⟩

#print axioms check_zero
#print axioms family_real
end Circle5

end
end
/- End of Physical104 -/

/- Start of Gate5 -/
section

/-! Composition of local descriptions through a quadratic computation.
One private block per input. The real branch is never part of the code. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5
abbrev Coord (R W : Type) := W ⊕ R ⊕ Fin 2
abbrev Val (R : Type) := Input R → ℝ

structure Book (R W T : Type) where
  eq : T → MvPolynomial (Coord R W) ℝ
  output : W
  deg : ∀ t, (eq t).totalDegree ≤ 4
  pos : ∀ t z, 0 ≤ eval z (eq t)

variable {R W T K C : Type}
namespace Book
def val (B : Book R W T) (t : T) (w : Input W) (x : Input R) (y : Out) : ℝ :=
  eval (Sum.elim w (Sum.elim x y)) (B.eq t)

def Reads (B : Book R W T) (x : Input R) (y : Out) (f : Val R) : Prop :=
  ∃ t w, B.val t w x y = 0 ∧
    ∀ᶠ z : Input W × Input R in 𝓝 (w,x),
      B.val t z.1 z.2 y = 0 → z.1 B.output = f z.2

structure Gate (K C : Type) where
  form : C → MvPolynomial (K ⊕ Fin 2) ℝ
  deg : ∀ c, (form c).totalDegree ≤ 2

abbrev Extra (K W : Type) := Option (K × W)
def wire (k : K) : Coord R W → Coord R (Extra K W) :=
  Sum.elim (fun w => .inl (some (k,w))) Sum.inr
def feed (o : W) : (K ⊕ Fin 2) → Coord R (Extra K W) :=
  Sum.elim (fun k => .inl (some (k,o))) (fun j => .inr (.inr j))
def read (k : K) (w : Input (Extra K W)) : Input W :=
  fun i => w (some (k,i))

variable [Fintype K]
def join (B : Book R W T) (g : Gate K C) : Book R (Extra K W) (C × (K → T)) where
  eq := fun t => (∑ k, rename (wire k) (B.eq (t.2 k))) +
    (X (.inl none) - rename (feed B.output) (g.form t.1))^2
  output := none
  deg := by
    intro t
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact totalDegree_finsetSum_le fun k _ => (totalDegree_rename_le _ _).trans (B.deg _)
    · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
      exact (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_rename_le _ _).trans (g.deg _)))
  pos := by
    intro t z
    simp only [map_add,map_sum,map_pow,eval_rename]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => B.pos _ _) (sq_nonneg _)

theorem join_zero (B : Book R W T) (g : Gate K C) (c : C) (p : K → T)
    (w : Input (Extra K W)) (x : Input R) (y : Out) :
    (B.join g).val (c,p) w x y = 0 ↔
    (∀ k, B.val (p k) (read k w) x y = 0) ∧
      w none = eval (Sum.elim (fun k => read k w B.output) y) (g.form c) := by
  simp only [val,join,map_add,map_sum,map_pow,map_sub,eval_rename,eval_X,Sum.elim_inl]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => B.pos _ _) (sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => B.pos _ _),sq_eq_zero_iff,sub_eq_zero]
  have e (k : K) : (Sum.elim w (Sum.elim x y)) ∘ (wire k) =
      Sum.elim (read k w) (Sum.elim x y) := by funext i; cases i <;> rfl
  have h : (Sum.elim w (Sum.elim x y)) ∘ (feed B.output) =
      Sum.elim (fun k => read k w B.output) y := by funext i; cases i <;> rfl
  simp only [e,h,Finset.mem_univ,forall_true_left]

theorem many {B : Book R W T} {x : Input R} {y : Out}
    (p : K → T) (w : Input (Extra K W)) (f : K → Val R)
    (near : ∀ k, ∀ᶠ z : Input W × Input R in 𝓝 (read k w,x),
      B.val (p k) z.1 z.2 y = 0 → z.1 B.output = f k z.2) :
    ∀ᶠ z : Input (Extra K W) × Input R in 𝓝 (w,x), ∀ k,
      B.val (p k) (read k z.1) z.2 y = 0 → read k z.1 B.output = f k z.2 := by
  apply eventually_all.mpr
  intro k
  have ct : Continuous (fun z : Input (Extra K W) × Input R => (read k z.1,z.2)) :=
    (continuous_pi (fun i => (continuous_apply (some (k,i))).comp continuous_fst)).prodMk continuous_snd
  exact (ct.tendsto (w,x)).eventually (near k)

theorem data_join {B : Book R W T} {x : Input R} {y : Out}
    (g : Gate K C) (c : C) (f : K → Val R) (p : K → T) (w : Input (Extra K W))
    (eq : ∀ k, B.val (p k) (read k w) x y = 0)
    (initial : w none = eval (Sum.elim (fun k => read k w B.output) y) (g.form c))
    (near : ∀ᶠ z : Input (Extra K W) × Input R in 𝓝 (w,x), ∀ k,
      B.val (p k) (read k z.1) z.2 y = 0 → read k z.1 B.output = f k z.2) :
    (B.join g).Reads x y (fun z => eval (Sum.elim (fun k => f k z) y) (g.form c)) := by
  refine ⟨(c,p),w,(join_zero B g c p w x y).mpr ⟨eq,initial⟩,?_⟩
  refine Filter.Eventually.mono near ?_
  intro z hz zero
  obtain ⟨l,r⟩ := (join_zero B g c p z.1 z.2 y).mp zero
  have t (k : K) : read k z.1 B.output = f k z.2 := by
    have u := hz k
    have v := l k
    exact u v
  have e : (fun k => read k z.1 B.output) = (fun k => f k z.2) := funext t
  rw [e] at r
  exact r

theorem compose {B : Book R W T} {x : Input R} {y : Out}
    (g : Gate K C) (c : C) (f : K → Val R) (h : ∀ k, B.Reads x y (f k)) :
    (B.join g).Reads x y (fun z => eval (Sum.elim (fun k => f k z) y) (g.form c)) := by
  unfold Reads at h
  choose p v eq near using h
  let w : Input (Extra K W) := fun j =>
    j.elim (eval (Sum.elim (fun k => v k B.output) y) (g.form c)) (fun i => v i.1 i.2)
  have e (k : K) : read k w = v k := rfl
  refine data_join g c f p w ?_ ?_ (many p w f ?_)
  · intro k; rw [e]; exact eq k
  · simp only [e]; rfl
  · intro k; rw [e]; exact near k

#print axioms compose
end Book
end Circle5

end
end
/- End of Gate5 -/

/- Start of ChargeAll5 -/
section


/-! Disjoint charging within and across windows. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 1600000
namespace Region
variable {z:FiniteTrace sl γ τ} (R:Region z η)

def live (w:↥z.A) := ∃ e∈R.edges, R.rectangle e w
def charged (w:↥z.A) := ∃ i∈R.x.labels, ∃ j∈R.y.labels, (R.cell i j).area (z.r.q w)

def Unique : Prop :=
  ∀ w:↥z.A, ∀ i∈R.x.labels, ∀ j∈R.y.labels, ∀ k∈R.x.labels, ∀ l∈R.y.labels,
    (R.cell i j).area (z.r.q w) → (R.cell k l).area (z.r.q w) → i=k ∧ j=l

theorem paid (h : R.Unique) : R.value ≤ z.μ.mass (fun w => R.charged w ∧ Patch.short z w) := by
  unfold value Patch.charge
  rw [←sum_product']
  apply z.μ.paid_once
  · rintro ⟨i,j⟩ hx w ⟨t,q⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    exact ⟨⟨i,hi,j,hj,t⟩,q⟩
  · rintro w ⟨i,j⟩ hx ⟨k,l⟩ hy ⟨t,_⟩ ⟨u,_⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    obtain ⟨hk,hl⟩ := mem_product.mp hy
    exact Prod.ext (h w i hi j hj k hk l hl t u).1 (h w i hi j hj k hk l hl t u).2

theorem cover : z.μ.mass R.live ≤ R.total :=
  z.μ.upper_cover R.edges R.rectangle R.live (fun _ h => h)

end Region
variable {z:FiniteTrace sl γ τ} {I:Type} (s:Finset I) (R:I→Region z η)

def diameter (z:FiniteTrace sl γ τ) (w:↥z.A) :=
  z.v.inside (2*z.h) (Triad.disc (z.b.base.p (z.r.q w)) (z.b.base.p (z.r.u w))-4)

theorem active {d:ℝ}
    (h:z.μ.mass (fun w => diameter z w ∧ ¬(∃i∈s, (R i).live w)) ≤ d) :
    z.d ≤ (∑i∈s,(R i).total) + d := by
  rw [z.d_eq]
  have t : z.μ.mass (fun w => ∃i∈s, (R i).live w) ≤ ∑i∈s,(R i).total :=
    (z.μ.upper_cover s (fun i=>(R i).live) _ (fun _ k=>k)).trans
      (sum_le_sum fun i _ => (R i).cover)
  refine le_trans (z.μ.mono ?_) ((z.μ.union _ _).trans (add_le_add t h))
  intro w hw
  by_cases yes:∃i∈s,(R i).live w
  · exact Or.inl yes
  exact Or.inr ⟨hw,yes⟩

theorem paid_all (unique : ∀i∈s, (R i).Unique)
    (once : ∀ w, ∀i∈s, ∀j∈s, (R i).charged w → (R j).charged w → i=j) :
    (∑i∈s,(R i).value) ≤ z.e (7/8) := by
  rw [z.e_eq]
  refine (sum_le_sum (s:=s) fun i hi => (R i).paid (unique i hi)).trans ?_
  exact z.μ.paid_once s _ (Patch.short z) (fun _ _ _ h=>h.2)
    (fun w i hi j hj t u => once w i hi j hj t.1 u.1)

#print axioms Region.paid
#print axioms Region.cover
#print axioms active
#print axioms paid_all
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of ChargeAll5 -/

/- Start of FastRate104 -/
section


/-! Obtaining a subquadratic estimate from the three named geometric inputs. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Bridge104

open Rate104

lemma pay_degree {t a D M B u : ℕ} (hu : 1 ≤ u)
    (hd : D ≤ tower 2 (B*u)) (hm : M ≤ tower 2 (B*u)) :
    (D*M^a)^t ≤ tower 2 ((B+(1+a)*t)*u) := by
  let x := (1+a)*t
  have hx : x ≤ 2^(x*u) := (show x ≤ 2^x from Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right x hu))
  calc
    _ ≤ (tower 2 (B*u)*(tower 2 (B*u))^a)^t :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hd (Nat.pow_le_pow_left hm a)) t
    _ = 2^(2^(B*u)*x) := by
      change (2^(2^(B*u)) * (2^(2^(B*u)))^a)^t = _
      rw [← pow_mul, ← pow_add, ← pow_mul]
      unfold x
      congr 1
      ring
    _ ≤ 2^(2^(B*u)*2^(x*u)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hx)
    _ = _ := by
      rw [← pow_add,← add_mul]
      rfl

theorem fast_step (chord : ChordPower) (price : RootPrice 4) (compact : Compression) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s n : ℕ, 4 ≤ s →
    tower 2 (C * scaleIndex s) ≤ n → 2^s * maxUnitCircleCount n < n^2 := by
  obtain ⟨A,price⟩ := price
  obtain ⟨a,t,ht,fee⟩ := chord
  obtain ⟨B,hb,h⟩ := compact (A+1) (by omega)
  refine ⟨B+(1+a)*t, by omega, ?_⟩
  intro s n hs hn
  obtain ⟨k,G,hk,ku,nz,deg,lift⟩ := h s hs
  have kn : k ≤ n := ku.trans ((monotone_tower 2
    (Nat.mul_le_mul_right _ (Nat.le_add_right B ((1+a)*t)))).trans hn)
  have hp : 0 < 2^s := by positivity
  have np : 0 < n := by omega
  have u : 1 ≤ scaleIndex s := Nat.mul_pos (by omega : 0 < s) (Nat.succ_pos (Nat.log 2 s))
  have hl : (32*2^s*(G.totalDegree+2)^a)^t ≤ n :=
    (pay_degree u ((by omega : 32*2^s ≤ k).trans ku) deg).trans hn
  obtain ⟨P,cp,best⟩ := maxUnitCircleCount_attained n
  rw [← best]
  by_cases pos : 0 < unitCircleCount P
  · obtain ⟨H,J,tab,act,l,nd,all,_,count⟩ := raw slice plane plane_injective
      plane_real on_sphere np P cp pos
    rw [← records_eq H l nd all] at count
    let good := (records H).filter fun e => passes G e
    let bad := (records H).filter fun e => ¬ passes G e
    have sub : ∀ e ∈ good, H e.1 e.2.1 e.2.2 ∧ passes G e := by
      intro e he
      obtain ⟨a,b⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_filter.mp a).2,b⟩
    have small := from_cell hs hk kn price lift cp J tab act good sub
    have big := fee n P cp H J tab act G nz
    have le : (32*2^s*bad.card)^t * n ≤ (n^2)^t * n := by
      rw [mul_pow]
      calc
        _ = (32*2^s)^t * (bad.card^t*n) := mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left ((32*2^s)^t) big
        _ = (n^2)^t * (32*2^s*(G.totalDegree+2)^a)^t := by
          rw [mul_pow ((G.totalDegree+2)^a),mul_pow (32*2^s)]
          ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have low := (Nat.pow_le_pow_iff_left ht.ne').mp (Nat.le_of_mul_le_mul_right le np)
    have total : good.card + bad.card = (records H).card :=
      Finset.card_filter_add_card_filter_not _
    have q := Nat.mul_le_mul_left (2^s) count
    rw [← total, mul_left_comm (2^s) 8, mul_add (2^s)] at q
    rw [mul_assoc] at small low
    omega
  · rw [Nat.eq_zero_of_not_pos pos,mul_zero]
    positivity

theorem fast_rate (chord : ChordPower) (price : RootPrice 4) (compact : Compression) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      C * scaleIndex s ≤ logs 2 n ∧ logs 2 n < C * scaleIndex (s+1) ∧
      2^s*maxUnitCircleCount n < n^2 := by
  obtain ⟨B,hb,r⟩ := fast_step chord price compact
  refine ⟨B,tower 2 (B * scaleIndex 4),hb,?_⟩
  intro n hn
  have w := monotone_logs 2 hn
  rw [logs_inv] at w
  have ge (j : ℕ) : j ≤ B * scaleIndex j :=
    le_trans (Nat.le_mul_of_pos_right j (Nat.succ_pos (Nat.log 2 j))) (Nat.le_mul_of_pos_left _ hb)
  have u : ∃ i : ℕ, 4 ≤ i ∧ logs 2 n < B * scaleIndex i := by
    refine ⟨logs 2 n + 4,by omega,?_⟩
    exact lt_of_lt_of_le (by omega : logs 2 n < logs 2 n + 4) (ge _)
  let i := Nat.find u
  have a : 4 ≤ i ∧ logs 2 n < B * scaleIndex i := Nat.find_spec u
  have hi : 4 < i := by
    have h' : i ≠ 4 := by
      intro e
      have h := a.2
      rw [e] at h
      omega
    omega
  have hs : B * scaleIndex (i-1) ≤ logs 2 n :=
    le_of_not_gt fun h => Nat.find_min u (show i-1 < i by omega) ⟨by omega,h⟩
  refine ⟨i-1,by omega,hs,?_,r _ _ (by omega) ?_⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2
  · exact (monotone_tower 2 hs).trans
      (round_down ((monotone_tower 2 ((by decide : 1 ≤ 4).trans (ge 4))).trans hn))

#print ChordPower
#print Compression
#print DenseLift
#print RootPrice
#print scaleIndex
#check fast_rate
#print axioms fast_step
#print axioms fast_rate
end Bridge104

end
end
/- End of FastRate104 -/

/- Start of PairBound104 -/
section


/-! A weaker secondary bound using the uncompressed real transfer. -/
namespace Bridge104
open Erdos104 Rate104

lemma power_pay (s : ℕ) (hs : 4 ≤ s) : (s+1)^4 ≤ 1024*2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rcases eq_or_lt_of_le hj with hj | hj
    · subst j
      decide
    have h : (j+2)*6 ≤ (j+1)*7 := by omega
    have z := Nat.pow_le_pow_left h 4
    rw [mul_pow,mul_pow] at z
    rw [pow_succ 2 j]
    change (j+2)^4 ≤ _
    nlinarith only [z, ih, show 0 ≤ (j+1)^4 from Nat.zero_le _]

theorem four_sevenths (chord : ChordPower) (price : RootPrice 4) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      (logs 2 n)^4 * (maxUnitCircleCount n)^7 ≤ K * (n^2)^7 := by
  obtain ⟨B,N,_,f⟩ := quarter_rate chord price
  refine ⟨(B*1024)^4,N,?_⟩
  intro n hn
  obtain ⟨s,hs,_,hi,hj⟩ := f n hn
  have c : logs 2 n ≤ B*1024*2^s := hi.le.trans
    (by rw [mul_assoc B 1024]; exact Nat.mul_le_mul_left _ (power_pay s hs))
  calc
    _ ≤ (B*1024*2^s)^4 * (maxUnitCircleCount n)^7 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c _)
    _ ≤ (B*1024)^4 * (2^s)^7 * (maxUnitCircleCount n)^7 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by positivity) (by decide : 4 ≤ 7)))
    _ = (B*1024)^4 * (2^s * maxUnitCircleCount n)^7 := by rw [mul_assoc, mul_pow (2^s)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj.le _)

#print axioms power_pay
#print axioms four_sevenths
end Bridge104

end
/- End of PairBound104 -/

/- Start of Transfer104 -/
section


open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}
variable {M : Menu R I W T} {U : Finset P} {w : Finset (Row P)}

/-- No rows are discarded in the passage from recovered real coordinates to
the independent-shape table used by the rate proof. -/
theorem real_window {G : Test} (free : Frees M G)
    (r : Recovery M U w) (lat : Latin H) (clr : P → Fin 3) (un : U.Nonempty)
    (rows : ∀ t ∈ w, labelled clr t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ passes G t) :
    Window U.card w.card := by
  have ix : InjOn (r.X r.x) (U : Set P) := by
    intro a ha b hb eq
    exact Subtype.ext ((r.sites a ha).symm.trans (eq.trans (r.sites b hb)))
  have sep := inter_mem
    (Ball104.Physical.near_injective U r.X r.site_ct r.x ix)
    (Ball104.Physical.near_injective w r.Y r.ctr_ct r.x r.sep)
  have pass (e : w) : eval (fun i => (chords r.X e r.x i : ℂ)) G ≠ 0 := by
    obtain ⟨_,_,a,b,c,go⟩ := rows e e.property
    simp only [chords,r.sites _ a,r.sites _ b,r.sites _ c]
    exact go
  obtain ⟨z,⟨⟨⟨sx,sy⟩,_⟩,hz⟩,ai⟩ :=
    free w (feasible r) r.V (fun e => chords r.X e) (family_real r) r.x
      ⟨r.base,r.xv⟩ pass _ sep
  exact displaced lat U w clr le_rfl un
    (fun t ht => by
      obtain ⟨a,b,c,d,e,_⟩ := rows t ht
      exact ⟨a,b,c,d,e⟩)
    (r.X z) (r.Y z) sx sy hz (fun t ht => ai ⟨t,ht⟩)

def guardPoly : Test :=
  (X 0 - C 4) * (X 1 - C 4) * (X 0 + X 1 - C 4)

theorem guard_ne : guardPoly ≠ 0 := by
  intro h
  have e := congrArg (eval (fun _ : Fin 2 => (0 : ℂ))) h
  norm_num [guardPoly] at e

theorem guard_deg : guardPoly.totalDegree ≤ 3 := by
  have a (i : Fin 2) : (X i - C (4 : ℂ)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have b : (X (0 : Fin 2) + X 1 - C (4 : ℂ)).totalDegree ≤ 1 := by
    apply le_trans (totalDegree_sub _ _)
    exact max_le ((totalDegree_add _ _).trans (by simp)) (by simp)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (a 0) (a 1))) b)

def regular (t : Row P) :=
  shape t 0 ≠ 4 ∧ shape t 1 ≠ 4 ∧ shape t 0 + shape t 1 ≠ 4

theorem guard_ok (t : Row P) {G : Test} (pass : passes (G * guardPoly) t) :
    passes G t ∧ regular t := by
  unfold passes at pass
  rw [map_mul,mul_ne_zero_iff] at pass
  refine ⟨pass.1,?_⟩
  have h := pass.2
  simp only [guardPoly,map_mul,map_sub,map_add,eval_X,eval_C,mul_ne_zero_iff,sub_ne_zero] at h
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast h.1.1
  · exact_mod_cast h.1.2
  · exact_mod_cast h.2

/-- The selected subtable is a subset of the given rows, before perturbation.
The recovery data do not depend on any exceptional polynomial. -/
def Recovers (M : Menu R I W T) (A s k : ℕ) : Prop :=
  ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
    ∀ U : Finset P, U.card ≤ 2*k → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ regular t) →
    (2*k)^2 ≤ 1000000*2^s*w.card →
    ∃ (V : Finset P) (a : Finset (Row P)), V ⊆ U ∧ a ⊆ w ∧ V.Nonempty ∧
      (∀ t ∈ a, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V) ∧
      2^(A*(64*s)^4) ≤ V.card ∧ V.card^2 ≤ 2^(64*s)*a.card ∧ Nonempty (Recovery M V a)

theorem from_recovery {A s k : ℕ} (recov : Recovers M A s k) :
    ∃ G : Test, G ≠ 0 ∧ G.totalDegree ≤ price (Fintype.card W) (Fintype.card T) + 3 ∧
      DenseLift A s k G := by
  obtain ⟨G,ng,dg,free⟩ := free_menu M
  refine ⟨G * guardPoly,mul_ne_zero ng guard_ne,
    (totalDegree_mul _ _).trans (Nat.add_le_add dg guard_deg),?_⟩
  intro P H J T real U u w c rows dense
  have info (t : Row P) (ht : t ∈ w) := guard_ok t (rows t ht).2.2.2.2.2
  obtain ⟨V,a,_,aw,vn,mem,large,rich,⟨rc⟩⟩ := recov P H J T real U u w c
    (fun t ht => by
      obtain ⟨l,h,x,y,z,_⟩ := rows t ht
      exact ⟨l,h,x,y,z,(info t ht).2⟩) dense
  refine ⟨V.card,a.card,large,real_window free rc T.lat c vn ?_,rich⟩
  intro t ht
  obtain ⟨l,h,_⟩ := rows t (aw ht)
  obtain ⟨x,y,z⟩ := mem t ht
  exact ⟨l,h,x,y,z,(info t (aw ht)).1⟩

#print axioms guard_ne
#print axioms guard_deg
#print axioms guard_ok
#print axioms real_window
#print axioms from_recovery
end Circle5

end
end
/- End of Transfer104 -/

/- Start of Bundle5 -/
section

/-! Packing multiple scalar descriptions into one tied level equation.
The number of auxiliary blocks depends on the input dimension alone. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book

abbrev Slot (R : Type) := Option R
abbrev Scratch (R W : Type) := R ⊕ R ⊕ R ⊕ (Slot R × W)
abbrev Selection (R I T : Type) := Slot R → I × T
abbrev Labels (R I W : Type) := Scratch R W ⊕ Par R I
variable {R I W T : Type}

def first (a : R) : Labels R I W := .inl (.inl a)
def sq1 (a : R) : Labels R I W := .inl (.inr (.inl a))
def sq2 (a : R) : Labels R I W := .inl (.inr (.inr (.inl a)))
def auxi (a : Aux R I) : Labels R I W := .inr (some (.inl a))
def piece (k : Slot R) (w : W) : Labels R I W := .inl (.inr (.inr (.inr (k,w))))
def replace (k : Slot R) : Coord R W → Labels R I W :=
  Sum.elim (piece k) (Sum.elim first (fun i => .inr (some (.inr i))))

def arg (z : Input (Scratch R W)) : Input R := fun a => z (.inl a)
def sub (z : Input (Scratch R W)) (k : Slot R) : Input W :=
  fun w => z (.inr (.inr (.inr (k,w))))
def u (z : Input (Scratch R W)) : Input R := fun a => z (.inr (.inl a))
def v (z : Input (Scratch R W)) : Input R := fun a => z (.inr (.inr (.inl a)))

variable [Fintype R]
def pen : MvPolynomial (Labels R I W) ℝ := ∑ a : R, X (sq1 a)*X (sq2 a)
def link (a : R) : MvPolynomial (Labels R I W) ℝ :=
  (X (sq1 a) - (X (first a) - X (auxi (.inl (some a))))^2)^2 +
  (X (sq2 a) - X (sq1 a)^2)^2
def gap (B : Book R W T) (i : I) (k : Slot R) : MvPolynomial (Labels R I W) ℝ :=
  pen + X (.inr none)*X (piece k B.output) + X (auxi (.inr i)) - X (auxi (.inl none))
def pack (B : Book R W T) (e : Selection R I T) : MvPolynomial (Labels R I W) ℝ :=
  (∑ a : R, link a) +
    ∑ k : Slot R, (rename (replace k) (B.eq (e k).2) + gap B (e k).1 k ^ 2)

theorem link_degree (a : R) : (link a : MvPolynomial (Labels R I W) ℝ).totalDegree ≤ 4 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
      ((totalDegree_sub _ _).trans (max_le (by simp : _ ≤ 2) ?_)))
  · exact (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left 2 ((totalDegree_sub _ _).trans (by simp : _ ≤ 1)))
  · exact (totalDegree_pow _ _).trans (by simp)

theorem gap_degree (B : Book R W T) (i : I) (k : Slot R) :
    (gap B i k).totalDegree ≤ 2 := by
  apply le_trans (totalDegree_sub _ _)
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ (by simp))) (by simp)
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans (by simp)))
  exact totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)

theorem pack_degree (B : Book R W T) (e : Selection R I T) : (B.pack e).totalDegree ≤ 4 := by
  refine (totalDegree_add _ _).trans (max_le
    (totalDegree_finsetSum_le fun a _ => link_degree a) (totalDegree_finsetSum_le fun k _ => ?_))
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans (B.deg _))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (gap_degree _ _ _))))

def packed (B : Book R W T) : Menu R I (Scratch R W) (Selection R I T) where
  law := B.pack
  deg := B.pack_degree
  pos := by
    intro e w p
    simp only [pack,link,map_add,map_sum,map_pow,eval_rename]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => add_nonneg (B.pos _ _) (sq_nonneg _))

#print axioms pack_degree
end Circle5.Book

end
end
/- End of Bundle5 -/

/- Start of Distance5 -/
section


/-! Five squared distances from the recovered scalar coordinates. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open scoped EuclideanGeometry
noncomputable section
namespace Circle5.Book
open Bridge104

abbrev End := Bool × Fin 2
def difference : Gate End (Option (Fin 2)) where
  form := fun j => (∑ i : Fin 2, (X (.inl (false,i)) - X (.inl (true,i)))^2) -
    j.elim 1 (fun k => X (.inr k))
  deg := by
    intro j
    refine (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun i _ => ?_) ?_)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
        ((totalDegree_sub _ _).trans (by simp : _ ≤ 1)))
    · cases j <;> simp

def sqsum : Gate (Fin 5) Unit where
  form := fun _ => ∑ i, X (.inl i)^2
  deg := fun _ => totalDegree_finsetSum_le fun _ _ => (totalDegree_pow _ _).trans (by simp)

variable {R W T : Type} {B : Book R W T} {x : Input R} {y : Out}
abbrev PointRead (B : Book R W T) (x : Input R) (y : Out) (F : Input R → ℝ²) :=
  ∀ i, B.Reads x y (fun z => F z i)
theorem dist_read {F G : Input R → ℝ²}
    (hf : B.PointRead x y F) (hg : B.PointRead x y G) (j : Option (Fin 2)) :
    (B.join difference).Reads x y (fun z => dist (F z) (G z) ^ 2 - j.elim 1 y) := by
  let f : End → Val R := fun k z => if k.1 then G z k.2 else F z k.2
  have h : ∀ k, B.Reads x y (f k) := by
    rintro ⟨b,i⟩; cases b
    · exact hf i
    · exact hg i
  have e (z : Input R) :
      eval (Sum.elim (fun k => f k z) y) (difference.form j) =
      dist (F z) (G z)^2 - j.elim 1 y := by
    cases j <;> simp [difference,f,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  simpa only [e] using compose difference j f h

abbrev GeoW (W : Type) := Extra (Fin 5) (Extra End W)
abbrev GeoT (T : Type) := Unit × (Fin 5 → Option (Fin 2) × (End → T))
def geom (B : Book R W T) : Book R (GeoW W) (GeoT T) := (B.join difference).join sqsum

set_option maxHeartbeats 600000 in
theorem check_read {P : Finset ℝ²} {F : Sites P R} {G : Centers P R} (e t : Row P)
    (fa : B.PointRead x y (fun z => F z t.1))
    (fb : B.PointRead x y (fun z => F z t.2.1))
    (fc : B.PointRead x y (fun z => F z t.2.2))
    (fd : B.PointRead x y (fun z => G z t))
    (ga : B.PointRead x y (fun z => F z e.1))
    (gb : B.PointRead x y (fun z => F z e.2.1))
    (gc : B.PointRead x y (fun z => F z e.2.2)) :
    B.geom.Reads x y (fun z => checkRow F G e t z y) := by
  let w : Fin 5 → Val R := ![fun z => dist (F z t.1) (G z t) ^ 2 - 1,
    fun z => dist (F z t.2.1) (G z t) ^ 2 - 1,fun z => dist (F z t.2.2) (G z t) ^ 2 - 1,
    fun z => dist (F z e.1) (F z e.2.1) ^ 2 - y 0,fun z => dist (F z e.1) (F z e.2.2) ^ 2 - y 1]
  have h : ∀ i, (B.join difference).Reads x y (w i) := by
    intro i
    fin_cases i
    · exact dist_read fa fd none
    · exact dist_read fb fd none
    · exact dist_read fc fd none
    · exact dist_read ga gb (some 0)
    · exact dist_read ga gc (some 1)
  have eq : (fun z => eval (Sum.elim (fun k => w k z) y) (sqsum.form ())) =
      (fun z => checkRow F G e t z y) := by
    funext z
    simp [sqsum,Fin.sum_univ_succ,w,checkRow,chords,error1,add_assoc]
  exact eq ▸ compose sqsum () w h

#print axioms dist_read
#print axioms check_read
end Circle5.Book

end
end
/- End of Distance5 -/

/- Start of PairGate5 -/
section

/-! Two simultaneous quadratic equations in the two possible output slots. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
abbrev Plus (K W : Type) := Fin 2 ⊕ (K × W)
abbrev Names2 (K : Type) := Fin 2 ⊕ K
variable {R K W T C : Type}
structure PairGate (K C : Type) where
  law : C → Fin 2 → MvPolynomial (Names2 K) ℝ
  deg : ∀ c i, (law c i).totalDegree ≤ 2

def taps (k : K) : Coord R W → Coord R (Plus K W) :=
  Sum.elim (fun w => .inl (.inr (k,w))) Sum.inr
def send (o : W) : Names2 K → Coord R (Plus K W) :=
  Sum.elim (fun i => .inl (.inl i)) (fun k => .inl (.inr (k,o)))
def part (k : K) (w : Input (Plus K W)) : Input W :=
  fun i => w (.inr (k,i))
def answer (w : Input (Plus K W)) : Out := fun i => w (.inl i)
def satisfies (g : PairGate K C) (c : C) (p : Input K) (r : Out) : Prop :=
    ∀ i, eval (Sum.elim r p) (g.law c i) = 0
variable [Fintype K]
def joint (B : Book R W T) (g : PairGate K C) : Book R (Plus K W) (C × (K → T)) where
  eq := fun t => (∑ k, rename (taps k) (B.eq (t.2 k))) +
    ∑ i, (rename (send B.output) (g.law t.1 i))^2
  output := .inl 0
  deg := by
    intro t
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun i _ => ?_))
    · exact totalDegree_finsetSum_le fun k _ => (totalDegree_rename_le _ _).trans (B.deg _)
    · exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left 2 ((totalDegree_rename_le _ _).trans (g.deg _ _)))
  pos := by
    intro t z
    simp only [map_add,map_sum,map_pow,eval_rename]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => B.pos _ _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem joint_zero (B : Book R W T) (g : PairGate K C) (c : C) (p : K → T)
    (w : Input (Plus K W)) (x : Input R) (y : Out) :
    (B.joint g).val (c,p) w x y = 0 ↔
    (∀ k, B.val (p k) (part k w) x y = 0) ∧
      satisfies g c (fun k => part k w B.output) (answer w) := by
  simp only [val,joint,map_add,map_sum,map_pow,eval_rename]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => B.pos _ _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => B.pos _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  have e (k : K) : (Sum.elim w (Sum.elim x y)) ∘ (taps k) =
      Sum.elim (part k w) (Sum.elim x y) := by funext i; cases i <;> rfl
  have h : (Sum.elim w (Sum.elim x y)) ∘ (send B.output) =
      Sum.elim (answer w) (fun k => part k w B.output) := by funext i; cases i <;> rfl
  simp only [e,h,Finset.mem_univ,forall_true_left,sq_eq_zero_iff,satisfies]

theorem joint_near {B : Book R W T} {x : Input R} {y : Out}
    (p : K → T) (w : Input (Plus K W)) (f : K → Val R)
    (near : ∀ k, ∀ᶠ z : Input W × Input R in 𝓝 (part k w,x),
      B.val (p k) z.1 z.2 y = 0 → z.1 B.output = f k z.2) :
    ∀ᶠ z : Input (Plus K W) × Input R in 𝓝 (w,x), ∀ k,
      B.val (p k) (part k z.1) z.2 y = 0 → part k z.1 B.output = f k z.2 := by
  apply eventually_all.mpr
  intro k
  have ct : Continuous (fun z : Input (Plus K W) × Input R => (part k z.1,z.2)) :=
    (continuous_pi (fun i => (continuous_apply (Sum.inr (k,i) : Plus K W)).comp continuous_fst)).prodMk continuous_snd
  exact (ct.tendsto (w,x)).eventually (near k)

theorem pair_read {B : Book R W T} {x : Input R} {y : Out}
    (g : PairGate K C) (c : C) (f : K → Val R) (h : ∀ k, B.Reads x y (f k))
    (r : Out) (sol : satisfies g c (fun k => f k x) r)
    (u : Val R) (uniq : ∀ᶠ z in 𝓝 x, ∀ t, satisfies g c (fun k => f k z) t → t 0 = u z) :
    (B.joint g).Reads x y u := by
  unfold Reads at h
  choose p v eq near using h
  let w : Input (Plus K W) := Sum.elim r (fun k => v k.1 k.2)
  have e (k : K) : part k w = v k := rfl
  have o : (fun k => part k w B.output) = (fun k => f k x) := by
    funext k
    rw [e]
    exact (near k).self_of_nhds (eq k)
  have init : (B.joint g).val (c,p) w x y = 0 := by
    apply (joint_zero _ _ _ _ _ _ _).mpr
    rw [o]; refine ⟨?_,sol⟩
    intro k; rw [e]; exact eq k
  have all := joint_near (B:=B) (x:=x) (y:=y) p w f (fun k => by rw [e]; exact near k)
  have cond := (continuous_snd.tendsto (w,x)).eventually uniq
  refine ⟨(c,p),w,init,?_⟩
  filter_upwards [all,cond] with z hz hc
  intro zero
  obtain ⟨l,main⟩ := (joint_zero B g c p z.1 z.2 y).mp zero
  have t (k : K) : part k z.1 B.output = f k z.2 := by
    have i := hz k
    have j := l k
    exact i j
  have ok : (fun k => part k z.1 B.output) = (fun k => f k z.2) := funext t
  rw [ok] at main
  exact hc (answer z.1) main

#print axioms pair_read
end Circle5.Book

end
end
/- End of PairGate5 -/

/- Start of FiniteBill5 -/
section



/-! Complete weighted count conditional only on the finite geometric decomposition. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 2100000
/-- Geometric data still needed from the disjointness, transport and projection arguments. -/
structure Decomposition (z : FiniteTrace sl γ τ) (N : ℝ) where
  I : Type
  s : Finset I
  R : I → Region z (1/N^4000)
  within : ∀ i∈s, (R i).Unique
  apart : ∀ w, ∀i∈s, ∀j∈s, (R i).charged w → (R j).charged w → i=j
  loss : z.μ.mass (fun w => diameter z w ∧ ¬(∃i∈s, (R i).live w)) ≤ 11*costC γ/N
  boxes : (∑ i∈s, (R i).boxes) ≤ 4*N^501
  edges : (∑ i∈s, ((R i).edges.card:ℝ)) ≤ N^1001
  missing : ∀ i∈s, ∀ u∈(R i).x.labels, ∀ v∈(R i).y.labels, ∀ d,
    ((R i).cell u v).missing d ≤ 8*N^250*(1/N^4000)

theorem rate_from_regions {z : FiniteTrace sl γ τ} {N:ℝ}
    (big : 1000 ≤ N) (w : Decomposition z N) :
    z.d - 3/4*z.e (7/8) ≤ 20*costC γ/N := by
  refine Trace5.fees_total big (le_max_left _ _) w.boxes w.edges
    (active w.s w.R w.loss) (paid_all w.s w.R w.within w.apart) ?_
  have h := sum_le_sum (s:=w.s) (fun i hi => (w.R i).estimate (w.missing i hi))
  simp only [sum_add_distrib, ←mul_sum,←sum_mul] at h
  exact h

#print axioms rate_from_regions
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of FiniteBill5 -/

/- Start of PaidEight5 -/
section



/-! Disjoint charging within and across windows. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 1600000
namespace Block8
variable {z:FiniteTrace sl γ τ} (R:Block8 z η)

def live (w:↥z.A) := ∃ e∈R.edges, R.rectangle e w
def charged (w:↥z.A) := ∃ i∈R.x.labels, ∃ j∈R.y.labels, (R.cell i j).area (z.r.q w)

def Unique : Prop :=
  ∀ w:↥z.A, ∀ i∈R.x.labels, ∀ j∈R.y.labels, ∀ k∈R.x.labels, ∀ l∈R.y.labels,
    (R.cell i j).area (z.r.q w) → (R.cell k l).area (z.r.q w) → i=k ∧ j=l

theorem paid (t:ℝ) (h : R.Unique) : R.value t ≤ z.μ.mass (fun w => R.charged w ∧ Patch.splitAtT t z w) := by
  unfold value Patch.price
  rw [←sum_product']
  apply z.μ.paid_once
  · rintro ⟨i,j⟩ hx w ⟨t,q⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    exact ⟨⟨i,hi,j,hj,t⟩,q⟩
  · rintro w ⟨i,j⟩ hx ⟨k,l⟩ hy ⟨t,_⟩ ⟨u,_⟩
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    obtain ⟨hk,hl⟩ := mem_product.mp hy
    exact Prod.ext (h w i hi j hj k hk l hl t u).1 (h w i hi j hj k hk l hl t u).2

theorem only_once (h : R.Unique) :
    R.mass ≤ z.μ.mass R.charged + R.boxes*η := by
  have e : R.mass ≤ (∑ i∈R.x.labels, ∑ j∈R.y.labels, (R.cell i j).cell z.r.q) + R.boxes*η := by
    have a := sum_le_sum (s:=R.x.labels) (fun i hi=>sum_le_sum (s:=R.y.labels) (fun j hj=>
      show R.x.mass i * R.y.mass j ≤ (R.cell i j).cell z.r.q + η from by
        rw [←(R.margins i hi j hj).1,←(R.margins i hi j hj).2]
        have b := ((R.cell i j).pair z.r.q (.inl rfl))
        change |(R.cell i j).cell z.r.q - (R.cell i j).q false * (R.cell i j).q true| ≤ η at b
        linarith only [(neg_le_abs _).trans b]))
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,nsmul_eq_mul] at a
    unfold mass boxes Diagonal5.Axis.W
    rw [mul_comm (R.x.labels.card:ℝ),mul_assoc (R.y.labels.card:ℝ)]
    exact a
  refine e.trans (add_le_add ?_ le_rfl)
  unfold Patch.cell
  rw [←sum_product']
  apply z.μ.paid_once
  · rintro ⟨i,j⟩ hx w u
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    exact ⟨i,hi,j,hj,u⟩
  · rintro w ⟨i,j⟩ hx ⟨k,l⟩ hy t u
    obtain ⟨hi,hj⟩ := mem_product.mp hx
    obtain ⟨hk,hl⟩ := mem_product.mp hy
    exact Prod.ext (h w i hi j hj k hk l hl t u).1 (h w i hi j hj k hk l hl t u).2

theorem cover : z.μ.mass R.live ≤ R.total :=
  z.μ.upper_cover R.edges R.rectangle R.live (fun _ h => h)

end Block8
variable {z:FiniteTrace sl γ τ} {I:Type} (s:Finset I) (R:I→Block8 z η)

theorem active8 {d:ℝ}
    (h:z.μ.mass (fun w => diameter z w ∧ ¬(∃i∈s, (R i).live w)) ≤ d) :
    z.d ≤ (∑i∈s,(R i).total) + d := by
  rw [z.d_eq]
  have t : z.μ.mass (fun w => ∃i∈s, (R i).live w) ≤ ∑i∈s,(R i).total :=
    (z.μ.upper_cover s (fun i=>(R i).live) _ (fun _ k=>k)).trans
      (sum_le_sum fun i _ => (R i).cover)
  refine le_trans (z.μ.mono ?_) ((z.μ.union _ _).trans (add_le_add t h))
  intro w hw
  by_cases yes:∃i∈s,(R i).live w
  · exact Or.inl yes
  exact Or.inr ⟨hw,yes⟩

theorem paid_all8 (t:ℝ) (unique : ∀i∈s, (R i).Unique)
    (once : ∀ w, ∀i∈s, ∀j∈s, (R i).charged w → (R j).charged w → i=j) :
    (∑i∈s,(R i).value t) ≤ z.e t := by
  rw [z.e_eq]
  refine (sum_le_sum (s:=s) fun i hi => (R i).paid t (unique i hi)).trans ?_
  exact z.μ.paid_once s _ (Patch.splitAtT t z) (fun _ _ _ h=>h.2)
    (fun w i hi j hj t u => once w i hi j hj t.1 u.1)

theorem mass_all8 (unique : ∀i∈s, (R i).Unique)
    (once : ∀ w, ∀i∈s, ∀j∈s, (R i).charged w → (R j).charged w → i=j) :
    (∑i∈s,(R i).mass) ≤ 1 + (∑i∈s,(R i).boxes)*η := by
  have a := sum_le_sum (s:=s) fun i hi => (R i).only_once (unique i hi)
  rw [sum_add_distrib,←sum_mul] at a
  exact a.trans (add_le_add ((z.μ.paid_once s (fun i=>(R i).charged)
    (fun _=>True) (fun _ _ _ _=>trivial) once).trans (z.μ.mass_le_one _)) le_rfl)
#print axioms mass_all8
#print axioms Block8.paid
#print axioms Block8.cover
#print axioms active8
#print axioms paid_all8
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

end
/- End of PaidEight5 -/

/- Start of Real104 -/
section



/-!
# Quantitative Erdős 104

Here the integer-valued maximum is the one in the original statement.
The three displayed arguments carry the unformalized geometric inputs.
-/

open Erdos104 Real
namespace Bridge104

theorem analytic_rate (chord : ChordPower) (price : RootPrice 4) (compact : Compression) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        exp (-(c * log (log n) / log (log (log n)))) := by
  obtain ⟨C,N,hc,h⟩ := fast_rate chord price compact
  apply RealRate104.continuous_bound maxUnitCircleCount (N := N) hc
  intro n hn
  obtain ⟨s,hs,_,hi,hj⟩ := h n hn
  exact ⟨s,hs,hi,hj⟩

#print Compression
#print DenseLift
#print ChordPower
#print RootPrice
#check analytic_rate
#print axioms analytic_rate
end Bridge104

end
/- End of Real104 -/

/- Start of Interpret5 -/
section

/-! Exact interpretation of the packed polynomial. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
variable {R I W T : Type} [Fintype R]
variable (z : Input (Scratch R W)) (b : Input (Aux R I)) (y : Out) (L : ℝ)
abbrev acc := Sum.elim z (pt b y L)

def Correct : Prop :=
  ∀ a, u z a = (arg z a - center b a)^2 ∧ v z a = (u z a)^2

theorem good_left : (∑ a : R, eval (acc z b y L) (link a)) = 0 ↔ Correct z b := by
  have e (a : R) : eval (acc z b y L) (link a) =
      (u z a - (arg z a - center b a)^2)^2 + (v z a - (u z a)^2)^2 := by
    simp only [link,map_add,map_pow,map_sub,eval_X]; rfl
  simp only [e,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),Finset.mem_univ,forall_true_left,Correct]
  refine forall_congr' fun a => ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero,sub_eq_zero]

theorem pen_value (ok : Correct z b) :
    eval (acc z b y L) pen = Ball104.cost (center b) (arg z) := by
  simp only [pen,map_sum,map_mul,eval_X,Ball104.cost]
  apply Finset.sum_congr rfl
  intro a _
  change u z a * v z a = _
  rw [(ok a).2,(ok a).1]
  ring

variable (B : Book R W T) (e : Selection R I T)
omit [Fintype R] in
theorem term_value (k : Slot R) :
    eval (acc z b y L) (rename (replace k) (B.eq (e k).2)) =
      B.val (e k).2 (sub z k) (arg z) y := by
  rw [eval_rename]
  have eq : (acc z b y L) ∘ (replace k) = Sum.elim (sub z k) (Sum.elim (arg z) y) := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  rw [eq]; rfl

theorem gap_value (k : Slot R) (ok : Correct z b) :
    eval (acc z b y L) (gap B (e k).1 k) = 0 ↔
      Ball104.cost (center b) (arg z) + L*sub z k B.output + ofs b (e k).1 = radius b := by
  simp only [gap,map_add,map_sub,map_mul,eval_X,pen_value z b y L ok,sub_eq_zero]
  rfl

theorem packed_zero :
    eval (acc z b y L) (pack B e) = 0 ↔
      Correct z b ∧ ∀ k, B.val (e k).2 (sub z k) (arg z) y = 0 ∧
      Ball104.cost (center b) (arg z) + L*sub z k B.output + ofs b (e k).1 = radius b := by
  have n1 (a : R) : 0 ≤ eval (acc z b y L) (link a) := by
    simp only [link,map_add,map_pow]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have n2 (k : Slot R) : 0 ≤ eval (acc z b y L) (rename (replace k) (B.eq (e k).2)) := by
    rw [eval_rename]; exact B.pos _ _
  unfold pack
  simp only [map_add,map_sum,map_pow]
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun a _ => n1 a)
    (Finset.sum_nonneg fun k _ => add_nonneg (n2 k) (sq_nonneg _)),
    good_left,Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (n2 k) (sq_nonneg _)]
  refine and_congr_right fun ok => ?_
  refine forall_congr' fun k => ?_
  simp only [Finset.mem_univ,true_implies]
  rw [add_eq_zero_iff_of_nonneg (n2 k) (sq_nonneg _),
    term_value,sq_eq_zero_iff,gap_value z b y L B e k ok]

#print axioms packed_zero
end Circle5.Book

end
end
/- End of Interpret5 -/

/- Start of CenterCode5 -/
section



/-! One fixed list for any of six input coordinates or either coordinate
of the point equidistant from the three sites. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
open Plane
abbrev Pins := Fin 3 × Fin 2
abbrev Tag := Option (Fin 2)
def turn (k j : Fin 2) := if k = 0 then j else 1 - j
def orient (k : Fin 2) (p : XY) : XY := fun j => p (turn k j)
theorem undo (k : Fin 2) (p : XY) : orient k (orient k p) = p := by
  funext j; fin_cases k <;> fin_cases j <;> rfl
theorem first_orient (k : Fin 2) (p : XY) : orient k p 0 = p k := by
  fin_cases k <;> rfl
def readSite (d : Input Pins) (i : Fin 3) : XY := fun j => d (i,j)
def spanSq (k : Fin 2) (i : Fin 3) : MvPolynomial (Names2 Pins) ℝ :=
  ∑ j : Fin 2, (X (.inl (turn k j)) - X (.inr (i,j))) ^ 2
theorem span_deg (k : Fin 2) (i : Fin 3) : (spanSq k i).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left 2 ((totalDegree_sub _ _).trans (by simp : _ ≤ 1)))
theorem span_eval (k : Fin 2) (i : Fin 3) (p : Input Pins) (o : Out) :
    eval (Sum.elim o p) (spanSq k i) = d2 (readSite p i) (orient k o) := by
  simp [spanSq,d2,readSite,orient,norm2,Fin.sum_univ_two]

def recover : PairGate Pins Tag where
  law := fun t j => match t with
    | none => X (.inl j) - X (.inr (0,0))
    | some k => spanSq k 0 - spanSq k (if j = 0 then 1 else 2)
  deg := by
    intro t j
    cases t
    · exact (totalDegree_sub _ _).trans (by simp)
    · exact (totalDegree_sub _ _).trans (max_le (span_deg _ _) (span_deg _ _))

theorem centered (k : Fin 2) (p : Input Pins) (o : Out) :
    satisfies recover (some k) p o ↔
      same (readSite p 0) (readSite p 1) (readSite p 2) (orient k o) := by
  simp only [satisfies,recover,map_sub,span_eval,sub_eq_zero,Plane.same]
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · intro h i; fin_cases i; exact h.1; exact h.2

variable {R W T : Type} {B : Book R W T} {x : Input R} {y : Out}
abbrev ReW (W : Type) := Plus Pins W
abbrev ReT (T : Type) := Tag × (Pins → T)
def both (B : Book R W T) : Book R (ReW W) (ReT T) := B.joint recover

theorem keep_read {f : Val R} (h : B.Reads x y f) : B.both.Reads x y f := by
  refine pair_read recover none (fun _ => f) (fun _ => h) (fun _ => f x) ?_ f ?_
  · intro i; simp [recover]
  · filter_upwards with z o ho
    have := ho 0
    simpa [recover,sub_eq_zero] using this

theorem center_read {A D E F : Input R → Eu}
    (ha : B.PointRead x y A) (hd : B.PointRead x y D) (he : B.PointRead x y E)
    (nz : ∀ᶠ z in 𝓝 x, tri (A z).ofLp (D z).ofLp (E z).ofLp ≠ 0)
    (eq : ∀ᶠ z in 𝓝 x, (F z).ofLp = solve (A z).ofLp (D z).ofLp (E z).ofLp) :
    B.both.PointRead x y F := by
  let G : Fin 3 → Input R → Eu := ![A,D,E]
  let f : Pins → Val R := fun k z => G k.1 z k.2
  have h : ∀ k, B.Reads x y (f k) := by
    rintro ⟨j,i⟩
    fin_cases j
    · exact ha i
    · exact hd i
    · exact he i
  intro i
  refine pair_read recover (some i) f h (orient i (F x).ofLp) ?_ (fun z => F z i) ?_
  · rw [centered,undo,eq.self_of_nhds]
    exact solution nz.self_of_nhds
  · filter_upwards [nz,eq] with z zt ze o ok
    have xx := (centered i _ _).mp ok
    have yo : (F z).ofLp = orient i o := ze.trans (unique zt xx)
    change o 0 = (F z).ofLp i
    rw [yo,← first_orient i (orient i o),undo]

#print axioms keep_read
#print axioms center_read
end Circle5.Book

end
end
/- End of CenterCode5 -/

/- Start of LocalPair5 -/
section

/-! Local choices of a solution to two quadratic equations. Only uniqueness
in a neighborhood of the chosen solution is required. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
variable {R K W T C : Type} [Fintype K]
theorem pair_local {B : Book R W T} {x : Input R} {y : Out}
    (g : PairGate K C) (c : C) (f : K → Val R) (h : ∀ k, B.Reads x y (f k))
    (r : Out) (sol : satisfies g c (fun k => f k x) r)
    (u : Val R) (uniq : ∀ᶠ z : Out × Input R in 𝓝 (r,x),
      satisfies g c (fun k => f k z.2) z.1 → z.1 0 = u z.2) :
    (B.joint g).Reads x y u := by
  unfold Reads at h
  choose p v eq near using h
  let w : Input (Plus K W) := Sum.elim r (fun k => v k.1 k.2)
  have e (k : K) : part k w = v k := rfl
  have o : (fun k => part k w B.output) = (fun k => f k x) := by
    funext k
    rw [e]
    exact (near k).self_of_nhds (eq k)
  have init : (B.joint g).val (c,p) w x y = 0 := by
    apply (joint_zero _ _ _ _ _ _ _).mpr
    rw [o]; refine ⟨?_,sol⟩
    intro k; rw [e]; exact eq k
  have all := joint_near (B:=B) (x:=x) (y:=y) p w f (fun k => by rw [e]; exact near k)
  have ct : Continuous (fun z : Input (Plus K W) × Input R => (answer z.1,z.2)) :=
    (continuous_pi (fun i => (continuous_apply (Sum.inl i : Plus K W)).comp continuous_fst)).prodMk continuous_snd
  have cond := (ct.tendsto (w,x)).eventually uniq
  refine ⟨(c,p),w,init,?_⟩
  filter_upwards [all,cond] with z hz hc
  intro zero
  obtain ⟨l,main⟩ := (joint_zero B g c p z.1 z.2 y).mp zero
  have t (k : K) : part k z.1 B.output = f k z.2 := by
    have i := hz k
    have j := l k
    exact i j
  have ok : (fun k => part k z.1 B.output) = (fun k => f k z.2) := funext t
  rw [ok] at main
  exact hc main

#print axioms pair_local
end Circle5.Book

end
end
/- End of LocalPair5 -/

/- Start of NoPanel5 -/
section

/-! End of the one-layer argument, with the remaining geometric obligations visible. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}



open MeshInteger5

def HasRegions (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (N:ℕ) : Prop :=
  ∀ z : FiniteTrace sl γ τ, AllTests z N → Nonempty (FiniteTrace.Decomposition z N)

set_option maxHeartbeats 2100000 in
theorem no_panel {T:Task} {a β:ℝ} {N:ℕ}
    (tail : rareAt sl γ τ T β (c/32)) (cut:a≤β) (ha:0<a) (ua:a≤1)
    (hc:0<c) (uc:c≤1) (full:Complete l) (ready:Ready T M g p V.card)
    (fat:c*b.base.S ≤ room b (book b))
    (size:1000 * costC γ / gapRequest γ a c ≤ (N:ℝ))
    (axes:Budget b r D ((N:ℝ)^8) (1/(N:ℝ)^6417))
    (strip:Strip.Both b r (book b) (flat A D.links) (1/(N:ℝ)^4000) (1/(N:ℝ)^2417))
    (geometric : HasRegions sl γ τ N) : False := by
  obtain ⟨z,tests,_,gap⟩ := final_trace b r D tail cut ha ua hc uc full ready fat size axes strip
  obtain ⟨w⟩ := geometric z tests
  have scale := enough D.pos ha ua hc uc size
  exact (not_lt_of_ge ((FiniteTrace.rate_from_regions scale.big w).trans scale.small)) gap

#print HasRegions
#print FiniteTrace.Decomposition
#print axioms no_panel
end Dial
end
end Erdos104C4.Bridge

end
/- End of NoPanel5 -/

/- Start of EndEight5 -/
section



/-! Avoid five-clique rigidity by charging the omitted diagonal. -/
namespace Erdos104C4.Bridge.Dial
open Erdos104 Erdos104.Anchor Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {sl : RealSlice ℂ} {γ η : ℝ} {τ : ℕ → ℕ}
namespace FiniteTrace

open Finset
set_option maxHeartbeats 2100000
/-- Geometric data still needed from the disjointness, transport and projection arguments. -/
structure Split8 (z : FiniteTrace sl γ τ) (t N : ℝ) where
  I : Type
  s : Finset I
  R : I → Block8 z (1/N^4000)
  within : ∀ i∈s, (R i).Unique
  apart : ∀ w, ∀i∈s, ∀j∈s, (R i).charged w → (R j).charged w → i=j
  loss : z.μ.mass (fun w => diameter z w ∧ ¬(∃i∈s, (R i).live w)) ≤ 11*costC γ/N
  boxes : (∑ i∈s, (R i).boxes) ≤ 4*N^501
  edges : (∑ i∈s, ((R i).edges.card:ℝ)) ≤ N^1001
  missing : ∀ i∈s, ∀ u∈(R i).x.labels, ∀ v∈(R i).y.labels, ∀ d,
    ((R i).cell u v).unpaid t d ≤ 8*N^250*(1/N^4000)


theorem rate8 {z : FiniteTrace sl γ τ} {N t:ℝ}
    (big : 1000 ≤ N) (w : Split8 z t N) :
    z.d + z.d^2 - z.e t ≤ 38*costC γ/N := by
  have d0 : 0 ≤ z.d := by rw [z.d_eq];exact z.μ.mass_nonneg _
  have d1 : z.d ≤ 1 := by rw [z.d_eq];exact z.μ.mass_le_one _
  refine Diagonal5.close (m:=fun i=>(w.R i).mass) (u:=fun i=>(w.R i).mean)
    big (le_max_left _ _) d0 d1 w.boxes w.edges
    (active8 w.s w.R w.loss) (paid_all8 w.s w.R t w.within w.apart)
    ?_ (mass_all8 w.s w.R w.within w.apart) ?_ ?_
  · intro i hi
    exact mul_nonneg (sum_nonneg fun j _ => (w.R i).x.pos j)
      (sum_nonneg fun j _ => (w.R i).y.pos j)
  · have h := sum_le_sum (s:=w.s) (fun i hi => (w.R i).lower t (w.missing i hi))
    rw [sum_add_distrib, ←sum_mul] at h
    exact h
  · have h := sum_le_sum (s:=w.s) (fun i _ => (w.R i).upper)
    rw [sum_add_distrib, ←sum_mul] at h
    exact h

#print axioms rate8
end FiniteTrace
end
end Erdos104C4.Bridge.Dial

namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}



open MeshInteger5



set_option maxHeartbeats 2200000 in
theorem no_panel8 (d:Duplex sl γ c τ) {N:ℕ}
    (hc:0<c) (uc:c≤1) (full:Complete l)
    (left:Ready d.first M g p V.card) (right:Ready d.second M g p V.card)
    (fat:c*b.base.S ≤ room b (book b))
    (size:1000 * costC γ / gapRequest γ d.b (c*d.a) ≤ (N:ℝ))
    (axes:Budget b r D ((N:ℝ)^8) (1/(N:ℝ)^6417))
    (strip:Strip.Both b r (book b) (flat A D.links) (1/(N:ℝ)^4000) (1/(N:ℝ)^2417))
    (geometric : ∀ z:FiniteTrace sl γ τ, AllTests z N →
      Nonempty (FiniteTrace.Split8 z (menu d hc).t N)) : False := by
  obtain ⟨z,tests,_,gap⟩ := two_trace b r D d hc uc full left right fat size axes strip
  obtain ⟨w⟩ := geometric z tests
  have scale := enough D.pos d.cut (d.order.trans d.cap) (mul_pos hc d.pos)
    (mul_le_one₀ uc d.pos.le d.cap) size
  have pay : 38*costC γ/(N:ℝ) ≤ gapRequest γ d.b (c*d.a) := by
    have cp : 0 < costC γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have gp : 0 < gapRequest γ d.b (c*d.a) := by
      have := d.pos
      have := d.cut
      have := base_pos γ
      unfold gapRequest
      positivity
    rw [div_le_iff₀ (by linarith [scale.big] : 0 < (N:ℝ))]
    linarith only [cp, (div_le_iff₀ gp).mp size]
  exact (not_lt_of_ge ((FiniteTrace.rate8 scale.big w).trans pay)) gap

#print FiniteTrace.Split8
#print axioms no_panel8
end Dial
end
end Erdos104C4.Bridge

end
/- End of EndEight5 -/

/- Start of Degree5 -/
section



/-! Explicit size cost of all short equations, including the offset indices. -/
noncomputable section
namespace Circle5

theorem count_price {q r i w d : ℕ} (hq : 4 ≤ q)
    (hr : r ≤ q) (hi : i ≤ 2^q) (hw : w ≤ q) (hd : d ≤ q) :
    price w ((4*(w+r+i+4)^3)^d) + 5 ≤ 2^(32*q^2) := by
  have e : q < 2^q := Nat.lt_two_pow_self
  have u : w + r + i + 4 ≤ 2^(q+2) := by rw [pow_add]; omega
  have v : 4*w + 7 ≤ 2^(q+3) := by rw [pow_add]; omega
  have a : (4*(w+r+i+4)^3)^d ≤ 2^((2+(q+2)*3)*q) := by
    rw [pow_mul,pow_add,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left u 3)) d).trans
      (Nat.pow_le_pow_right (by positivity) hd)
  have b : 6*(4*w+7)^w ≤ 2^(3+(q+3)*q) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (by decide : 6 ≤ 2^3)
      ((Nat.pow_le_pow_left v w).trans (Nat.pow_le_pow_right (by positivity) hw))
  have ex : (2+(q+2)*3)*q + (3+(q+3)*q) ≤ 20*q^2 := by nlinarith
  have ab : price w ((4*(w+r+i+4)^3)^d) ≤ 2^(20*q^2) := by
    apply le_trans (Nat.mul_le_mul a b)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) ex
  have ge : 5 ≤ 2^(20*q^2) := by
    exact le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have range : 20*q^2+1 ≤ 32*q^2 := by nlinarith
  refine (Nat.add_le_add ab ge).trans ?_
  rw [← two_mul, mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) range

theorem price_bound {b r i w d : ℕ} (hb : 2 ≤ b)
    (hr : r ≤ 2^b) (hi : i ≤ 2^(2^b)) (hw : w ≤ 2^b) (hd : d ≤ 2^b) :
    price w ((4*(w+r+i+4)^3)^d) + 5 ≤ 2^(2^(5*b)) := by
  have ub : 4 ≤ 2^b := Nat.pow_le_pow_right (n := 2) (by decide) hb
  refine (count_price ub hr hi hw hd).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    32*(2^b)^2 = 2^(5+b*2) := by rw [pow_add,pow_mul]; rfl
    _ ≤ 2^(5*b) := Nat.pow_le_pow_right (by decide) (by omega)

#print axioms price_bound
end Circle5

/-! The precise quantitative target follows from short arithmetic descriptions
on a dense subtable and the two independent geometric estimates. -/
open Erdos104 Rate104 Bridge104
noncomputable section
namespace Circle5

def ShortCharts : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ k r i w d : ℕ, 1000000*2^s ≤ k ∧
      k ≤ tower 2 (B * scaleIndex s) ∧ r ≤ 2^(B * scaleIndex s) ∧
      i+1 ≤ tower 2 (B * scaleIndex s) ∧ w ≤ 2^(B * scaleIndex s) ∧
      d ≤ 2^(B * scaleIndex s) ∧
      Recovers (programs (Fin r) (Fin (i+1)) (Fin w) d) A s k

theorem compression (charts : ShortCharts) : Compression := by
  intro A ha
  obtain ⟨B,hb,go⟩ := charts A ha
  refine ⟨5*B,by omega,?_⟩
  intro s hs
  obtain ⟨k,r,i,w,d,lk,hk,hr,hi,hw,hd,recov⟩ := go s hs
  obtain ⟨G,ng,dg,lift⟩ := from_recovery recov
  rw [Fintype.card_fin,program_count] at dg
  have ge : s ≤ B * scaleIndex s :=
    (Nat.le_mul_of_pos_right s (Nat.succ_pos (Nat.log 2 s))).trans
      (Nat.le_mul_of_pos_left _ hb)
  have h2 : 2 ≤ B * scaleIndex s := by omega
  have p := price_bound h2 hr hi hw hd
  refine ⟨k,G,lk,hk.trans (monotone_tower 2 (Nat.mul_le_mul_right _ (show B ≤ 5*B by omega))),ng,?_,lift⟩
  rw [mul_assoc]
  exact (Nat.add_le_add_right dg 2).trans p

theorem quantitative (incidence : ChordPower) (motions : RootPrice 4) (charts : ShortCharts) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  analytic_rate incidence motions (compression charts)

#print ShortCharts
#print axioms compression
#print axioms quantitative
end Circle5

end
end
end
/- End of Degree5 -/

/- Start of Size104 -/
section



/-! Finite-size transfer using the disjoint-cell theorem of soyo174-aku (IIS-C-4560). -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

lemma pad_euclidean (Q : Finset ℝ²) {m : ℕ} (h : Q.card ≤ m) :
    ∃ V : Finset ℝ², Q ⊆ V ∧ V.card = m := by
  obtain ⟨W, _, hw⟩ := (Set.infinite_univ (α := ℝ²)).exists_subset_card_eq m
  obtain ⟨V,sub,_,eq⟩ := Finset.exists_subsuperset_card_eq
    (show Q ⊆ Q ∪ W from Finset.subset_union_left) h
    (hw.ge.trans (Finset.card_le_card (show W ⊆ Q ∪ W from Finset.subset_union_right)))
  exact ⟨V,sub,eq⟩

theorem witness_count {m : ℕ} {P : Finset ℝ²} {H : P → P → P → Prop}
    (J : Realization ℂ H) (act : Actual plane J)
    (U : Finset P) (cu : U.card ≤ m) (w : Finset (Row P)) (c : P → Fin 3)
    (ok : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) :
    w.card ≤ maxUnitCircleCount m := by
  obtain ⟨Y,inj,hit⟩ := Ball104.Physical.centers J act w (fun t ht => (ok t ht).2.1)
  obtain ⟨V,sub,cv⟩ := pad_euclidean (U.image (fun a => a.val)) (Finset.card_image_le.trans cu)
  have sm (a : P) (h : a ∈ U) : a.val ∈ V := sub (Finset.mem_image_of_mem _ h)
  have bound : unitCircleCount V ≤ maxUnitCircleCount m :=
    le_csSup (possible_bddAbove m) ⟨V, cv, rfl⟩
  apply le_trans _ bound
  rw [unitCircleCount_eq, Set.ncard_eq_toFinset_card _ (centersAtLeast_finite V (k := 3) (by decide))]
  refine Finset.card_le_card_of_injOn Y ?_ inj
  intro t ht
  simp only [Finset.mem_coe,Set.Finite.mem_toFinset]
  obtain ⟨⟨a,b,d⟩,_,x,y,z⟩ := ok t ht
  obtain ⟨f,g,h⟩ := hit t ht
  have xy : t.1.val ≠ t.2.1.val := by
    intro e
    have := congrArg c (Subtype.ext e : t.1 = t.2.1)
    rw [a,b] at this
    contradiction
  have xz : t.1.val ≠ t.2.2.val := by
    intro e
    have := congrArg c (Subtype.ext e : t.1 = t.2.2)
    rw [a,d] at this
    contradiction
  have yz : t.2.1.val ≠ t.2.2.val := by
    intro e
    have := congrArg c (Subtype.ext e : t.2.1 = t.2.2)
    rw [b,d] at this
    contradiction
  have incl : ({t.1.val,t.2.1.val,t.2.2.val} : Finset ℝ²) ⊆ incident V (Y t) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_incident]
    exact ⟨⟨sm _ x,f⟩,⟨sm _ y,g⟩,sm _ z,h⟩
  change 3 ≤ (incident V (Y t)).card
  exact le_trans (by simp [xy,xz,yz]) (Finset.card_le_card incl)

/-- A single witnessed deficit at 2k controls every configuration of n ≥ k sites. -/
theorem one_size {d k : ℕ} (hd : 0 < d) (hk : 1024*d ≤ k)
    (at_size : 117504*d*maxUnitCircleCount (2*k) < (2*k)^2) :
    ∀ n : ℕ, k ≤ n → d * maxUnitCircleCount n < n^2 := by
  intro n hn
  have np : 0 < n := by omega
  obtain ⟨P,cp,best⟩ := maxUnitCircleCount_attained n
  rw [← best]
  by_cases pos : 0 < unitCircleCount P
  · obtain ⟨H,J,_,act,l,nd,all,_,count⟩ := raw slice plane plane_injective
      plane_real on_sphere np P cp pos
    rw [← records_eq H l nd all] at count
    by_contra! fail
    have h : n^2 ≤ (8*d)*(records H).card := by
      apply le_trans fail
      exact (Nat.mul_le_mul_left d count).trans_eq (by ring)
    obtain ⟨U,cu,w,_,large,c,ok⟩ := disjoint_cell J act (records H)
      (fun _ ht => (Finset.mem_filter.mp ht).2) cp h (by omega : 0 < k)
      (by omega : 128*(8*d) ≤ k) hn
    have small := witness_count J act U cu w c ok
    apply (not_le_of_gt at_size)
    calc
      _ = 4*k^2 := by ring
      _ ≤ 4*(3672*(8*d)*w.card) := Nat.mul_le_mul_left 4 large
      _ = 117504*d*w.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  · rw [Nat.eq_zero_of_not_pos pos, mul_zero]
    positivity

#print axioms witness_count
#print axioms one_size
end Bridge104

end
end
/- End of Size104 -/

/- Start of Tariff104 -/
section


/-! Integer bookkeeping from the two-round schedule to the exact independent-shape price. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

def ScheduleCost : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L m j : ℕ, 1 ≤ L → Window m j → m^2 < 2^L*j →
  ∃ y z t H : ℕ, y ≤ C*L ∧ z ≤ C*L*y ∧ t ≤ C*L*z ∧ H ≤ C*(L^2+L*t) ∧ m < 2^H

lemma schedule_degree {C L y z t H : ℕ} (hl : 1 ≤ L) (a : y ≤ C*L)
    (b : z ≤ C*L*y) (d : t ≤ C*L*z) (e : H ≤ C*(L^2+L*t)) :
    H ≤ (C+C^4)*L^4 := by
  have step := d.trans (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ a)))
  calc
    _ ≤ C*(L^2+L*t) := e
    _ ≤ C*(L^4+L*(C*L*(C*L*(C*L)))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.pow_le_pow_right hl (by decide))
        (Nat.mul_le_mul_left _ step))
    _ = _ := by ring

theorem price_of_schedule (h : ScheduleCost) : RootPrice 4 := by
  obtain ⟨C,_,ch⟩ := h
  refine ⟨(C+C^4)*6^4,?_⟩
  intro s m j hs large w
  by_contra! high
  have shift : 1000000*2^s ≤ 2^(6*s) := by
    calc
      _ ≤ 2^(s+20) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have L : 1 ≤ 6*s := by omega
  obtain ⟨y,z,t,H,a,b,d,e,f⟩ := ch (6*s) m j L w
    (high.trans_le (Nat.mul_le_mul_right _ shift))
  have q := schedule_degree L a b d e
  rw [mul_pow, ← mul_assoc] at q
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) q).trans large)) f

/-- A converse checks exactly the scale of the required condition. -/
theorem schedule_iff_price : ScheduleCost ↔ RootPrice 4 := by
  refine ⟨price_of_schedule,?_⟩
  rintro ⟨A,h⟩
  refine ⟨256*(A+1),by omega,?_⟩
  intro L m j hL win dense
  have q : m < 2^(A*(4*L)^4) := by
    by_contra! large
    have top := h (4*L) m j (by omega) large win
    have low : 2^L ≤ 1000000*2^(4*L) := by
      exact (Nat.pow_le_pow_right (by decide) (show L ≤ 4*L by omega)).trans
        (Nat.le_mul_of_pos_left _ (by decide))
    exact (not_le_of_gt dense) ((Nat.mul_le_mul_right _ low).trans top)
  let C := 256*(A+1)
  have cp : 1 ≤ C := by unfold C; omega
  refine ⟨L,L*L,L*(L*L),A*(4*L)^4,?_,?_,?_,?_,q⟩
  · exact Nat.le_mul_of_pos_left _ cp
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ cp)
  · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ cp)
  · calc
      _ = 256*A*(L*(L*(L*L))) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)

#print axioms schedule_degree
#print axioms price_of_schedule
#print axioms schedule_iff_price
end Bridge104

end
end
/- End of Tariff104 -/

/- Start of Wedge104 -/
section



/-! Elementary distance bounds in the original Euclidean plane. The incidence double count follows Counts104. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

namespace Chord
section
variable (r : ℝ)
def adj (P : Finset ℝ²) (c : ℝ²) := P.filter fun p => dist p c = r
@[simp] lemma mem_adj {P : Finset ℝ²} {c p : ℝ²} : p ∈ adj r P c ↔ p ∈ P ∧ dist p c = r := Finset.mem_filter

theorem two (C : Finset ℝ²) {p q : ℝ²} (hne : p ≠ q) :
    (C.filter (fun c => dist p c = r ∧ dist q c = r)).card ≤ 2 := by
  let D := C.filter (fun c => dist p c = r ∧ dist q c = r)
  by_cases h : 1 < D.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    have hd : Module.finrank ℝ ℝ² = 2 := Fact.out
    let s : Sphere ℝ² := ⟨p, r⟩
    let t : Sphere ℝ² := ⟨q, r⟩
    have hst : s ≠ t := fun e => hne (congrArg Sphere.center e)
    have hm : ∀ c ∈ D, c ∈ s ∧ c ∈ t := by
      intro c hc
      simp only [mem_sphere']
      exact (Finset.mem_filter.mp hc).2
    apply le_trans _ (Finset.card_le_two (a := a) (b := b))
    apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two hd hst hab
      (hm a ha).1 (hm b hb).1 (hm c hc).1 (hm a ha).2 (hm b hb).2 (hm c hc).2
  · exact le_trans (le_of_not_gt h) (by decide)

def both (c : ℝ²) (xy : ℝ² × ℝ²) : Prop :=
  dist xy.1 c = r ∧ dist xy.2 c = r

/-- Count ordered pairs of distinct incident points in two ways. -/
theorem wedge_count (P C : Finset ℝ²) :
    (∑ c ∈ C, (adj r P c).card * ((adj r P c).card - 1)) ≤
      P.card * (P.card - 1) * 2 := by
  have ha (c : ℝ²) : P.offDiag.bipartiteAbove (both r) c = (adj r P c).offDiag := by
    ext xy
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, mem_adj, both]
    tauto
  have he (c : ℝ²) : (adj r P c).card * ((adj r P c).card - 1) =
      (P.offDiag.bipartiteAbove (both r) c).card := by
    rw [ha, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  simp_rw [he]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  calc
    (∑ xy ∈ P.offDiag, (C.bipartiteBelow (both r) xy).card) ≤ ∑ _xy ∈ P.offDiag, 2 := by
      apply Finset.sum_le_sum
      intro xy hxy
      apply le_trans _ (two r C (Finset.mem_offDiag.mp hxy).2.2)
      apply Finset.card_le_card
      intro c hc
      simpa only [Finset.mem_filter, Finset.mem_bipartiteBelow, both] using hc
    _ = P.card * (P.card - 1) * 2 := by
      rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]

end

lemma square_budget (P : Finset ℝ²) (r : ℝ) :
    (∑ c ∈ P, (adj r P c).card)^2 ≤ 3*P.card^3 := by
  let d (c : ℝ²) := (adj r P c).card
  have sq (c : ℝ²) : d c ^ 2 = d c * (d c - 1) + d c := by
    cases d c with
    | zero => simp
    | succ i => rw [Nat.add_sub_cancel]; ring
  have lin : (∑ c ∈ P, d c) ≤ P.card * P.card := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul P d P.card
      (fun _ _ => Finset.card_filter_le _ _)
  have top : (∑ c ∈ P, d c ^ 2) ≤ 3*P.card^2 := by
    simp_rw [sq]
    rw [Finset.sum_add_distrib]
    apply (Nat.add_le_add (wedge_count r P P) lin).trans
    have e := Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1)
    nlinarith
  have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℕ)) d
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h.trans ((Nat.mul_le_mul_left _ top).trans_eq (by ring))

theorem fixed_chord {P : Finset ℝ²} {H : P → P → P → Prop}
    (lat : Latin H) (w : Finset (Row P)) (q : ℝ)
    (sub : ∀ t ∈ w, H t.1 t.2.1 t.2.2 ∧ shape t 0 = q) :
    w.card ^ 2 ≤ 3 * P.card ^ 3 := by
  have mp : Set.MapsTo (fun t : Row P => t.1.val) ↑w ↑P := fun t _ => t.1.property
  have le : w.card ≤ ∑ c ∈ P, (adj (Real.sqrt q) P c).card := by
    rw [Finset.card_eq_sum_card_fiberwise mp]
    apply Finset.sum_le_sum
    intro c _
    apply Finset.card_le_card_of_injOn (fun t : Row P => t.2.1.val)
    · intro t ht
      obtain ⟨ht,et⟩ := Finset.mem_filter.mp ht
      apply (mem_adj _).mpr
      refine ⟨t.2.1.property,?_⟩
      have f : dist t.1.val t.2.1.val ^ 2 = q := by simpa [shape] using (sub t ht).2
      rw [← et,dist_comm,← f,Real.sqrt_sq dist_nonneg]
    · rintro ⟨a,b,c'⟩ ht ⟨a',b',d⟩ hu e
      obtain ⟨ht,ea⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu,eb⟩ := Finset.mem_filter.mp hu
      have aa : a = a' := Subtype.ext (ea.trans eb.symm)
      have bb : b = b' := Subtype.ext e
      subst a'
      subst b'
      have eq : c' = d := lat.z (sub _ ht).1 (sub _ hu).1
      rw [eq]
  exact (Nat.pow_le_pow_left le 2).trans (square_budget _ _)

theorem list_chord {P : Finset ℝ²} {H : P → P → P → Prop}
    (lat : Latin H) (w : Finset (Row P)) (S : Finset ℝ)
    (sub : ∀ t ∈ w, H t.1 t.2.1 t.2.2 ∧ shape t 0 ∈ S) :
    w.card ^ 2 ≤ 3 * S.card ^ 2 * P.card ^ 3 := by
  let f (t : Row P) := shape t 0
  let a (q : ℝ) := (w.filter (fun t => f t = q)).card
  have mp : Set.MapsTo f ↑w ↑S := fun t ht => (sub _ ht).2
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℕ)) a
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at h
  have b : ∀ q ∈ S, a q ^ 2 ≤ 3 * P.card ^ 3 := by
    intro q _
    apply fixed_chord lat _ q
    intro t ht
    obtain ⟨ht,e⟩ := Finset.mem_filter.mp ht
    exact ⟨(sub t ht).1,e⟩
  have e := Finset.sum_le_card_nsmul S (fun q => a q ^ 2) _ b
  rw [smul_eq_mul] at e
  rw [Finset.card_eq_sum_card_fiberwise mp]
  exact h.trans ((Nat.mul_le_mul_left _ e).trans_eq (by ring))

theorem polynomial_chord {P : Finset ℝ²} {H : P → P → P → Prop}
    (lat : Latin H) (w : Finset (Row P)) (g : Polynomial ℝ) (nz : g ≠ 0)
    (ok : ∀ t ∈ w, H t.1 t.2.1 t.2.2 ∧ g.eval (shape t 0) = 0) :
    w.card ^ 2 * P.card ≤ ((g.natDegree + 2)^2 * P.card^2)^2 := by
  have b : w.card^2 ≤ 3*g.roots.toFinset.card^2*P.card^3 := by
    apply list_chord lat w g.roots.toFinset
    intro t ht
    exact ⟨(ok t ht).1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (ok t ht).2)⟩
  have le : g.roots.toFinset.card ≤ g.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have cost : 3 * g.roots.toFinset.card^2 ≤ ((g.natDegree + 2)^2)^2 := by
    apply (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left le 2)).trans
    nlinarith [Nat.zero_le (g.natDegree^4),Nat.zero_le (g.natDegree^3)]
  apply (Nat.mul_le_mul_right _ b).trans
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cost)).trans_eq (by ring)

#print axioms polynomial_chord
#print axioms list_chord
end Chord
end Bridge104

end
end
/- End of Wedge104 -/

/- Start of Satisfy5 -/
section

/-! Passing from one-row graphs to a common finite menu for all tied rows. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
variable {R I W T : Type} [Fintype R]

def fill (x : Input R) (c : Input R) (w : Slot R → Input W) : Input (Scratch R W) :=
  Sum.elim x (Sum.elim (fun i => (x i - c i)^2)
   (Sum.elim (fun i => ((x i - c i)^2)^2) (fun i => w i.1 i.2)))

theorem choose_slots (J : Finset I) (ne : J.Nonempty)
    (card : J.card ≤ Fintype.card R + 1) :
    ∃ p : Slot R → I, (∀ k, p k ∈ J) ∧ ∀ i ∈ J, ∃ k, p k = i := by
  classical
  have subc : Fintype.card J ≤ Fintype.card (Slot R) := by
    simpa [Slot] using card
  let a : J ↪ Slot R := ((Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb subc)).trans
    (Fintype.equivFin (Slot R)).symm.toEmbedding
  obtain ⟨j,jm⟩ := ne
  let : Nonempty ↥J := ⟨⟨j,jm⟩⟩
  refine ⟨fun k => (Function.invFun a k).val,fun k => (Function.invFun a k).property,?_⟩
  intro i hi
  refine ⟨a ⟨i,hi⟩,?_⟩
  exact congrArg Subtype.val (Function.leftInverse_invFun a.injective ⟨i,hi⟩)

theorem initial {B : Book R W T} {x : Input R} {y : Out}
    (b : Input (Aux R I)) (L : ℝ) (h : Resid R I) (e : Selection R I T)
    (w : Slot R → Input W)
    (eq : ∀ k, B.val (e k).2 (w k) x y = 0)
    (same : ∀ k, w k B.output = h (e k).1 x y)
    (tie : ∀ k, row h b L x y (e k).1 = radius b) :
    eval (acc (fill x (center b) w) b y L) (pack B e) = 0 := by
  apply (packed_zero _ _ _ _ _ _).mpr
  refine ⟨fun _ => ⟨rfl,rfl⟩,fun k => ⟨eq k,?_⟩⟩
  change Ball104.cost (center b) x + L*w k B.output + ofs b (e k).1 = _
  rw [same]
  exact tie k

theorem nearby {B : Book R W T} {x : Input R} {y : Out} {V : Set (Input R)}
    (h : Resid R I) (e : Selection R I T) (w : Slot R → Input W)
    (near : ∀ k, ∀ᶠ z : Input W × Input R in 𝓝 (w k,x),
      B.val (e k).2 z.1 z.2 y = 0 → z.1 B.output = h (e k).1 z.2 y)
    (b : Input (Aux R I)) (hv : V ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (fill x (center b) w), arg z ∈ V ∧ ∀ k,
      B.val (e k).2 (sub z k) (arg z) y = 0 → sub z k B.output = h (e k).1 (arg z) y := by
  have a : Continuous (arg (W:=W) (R:=R)) := continuous_pi fun _ => continuous_apply _
  refine Filter.Eventually.and ((a.tendsto _).eventually (show ∀ᶠ z in 𝓝 x, z ∈ V from hv))
    (eventually_all.mpr fun k => ?_)
  have ct : Continuous (fun z : Input (Scratch R W) => (sub z k,arg z)) :=
    (continuous_pi (fun _ => continuous_apply _)).prodMk a
  exact (ct.tendsto (fill x (center b) w)).eventually (near k)

theorem describe {B : Book R W T} {h : Resid R I} {V : Set (Input R)}
    (op : IsOpen V) (reads : ∀ x ∈ V, ∀ i y, B.Reads x y (fun z => h i z y)) :
    Described B.packed h V := by
  intro x xv b y L J nj cj tied
  obtain ⟨p,mem,onto⟩ := choose_slots J nj cj
  have all (k : Slot R) := reads x xv (p k) y
  unfold Reads at all
  choose t w eq near using all
  let e : Selection R I T := fun k => (p k,t k)
  have init := initial (B:=B) (x:=x) (y:=y) b L h e w eq
    (fun k => (near k).self_of_nhds (eq k)) (fun k => tied (p k) (mem k))
  refine ⟨e,fill x (center b) w,init,?_⟩
  intro U hu
  have good := nearby (B:=B) (x:=x) (y:=y) h e w near b (inter_mem hu (op.mem_nhds xv))
  refine ⟨_,good,?_⟩
  intro z hs b' hz
  obtain ⟨argz,act⟩ := hs
  have zero := ((packed_zero z b' y L B e).mp hz).2
  refine ⟨arg z,argz,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := onto i hi
  have goal := (zero k).2
  rw [act k (zero k).1] at goal
  exact goal

#print axioms choose_slots
#print axioms describe
end Circle5.Book

end
end
/- End of Satisfy5 -/

/- Start of Origins5 -/
section



/-! Recovering all assigned centers from the individual site charts. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}
variable {U : Finset P} {w : Finset (Row P)} {B : Book R W T}

structure SiteData (B : Book R W T) (U : Finset P) where
  X : Sites P R
  x : Input R
  V : Set (Input R)
  op : IsOpen V
  mem : x ∈ V
  sites : ∀ a ∈ U, X x a = a.val
  cont : ∀ a, Continuous (fun z => X z a)
  diff : ∀ a ∈ U, ContDiffOn ℝ 1 (fun z => X z a) V
  scalar : ∀ a ∈ U, ∀ z ∈ V, ∀ y, B.PointRead z y (fun u => X u a)

structure CenterData (S : SiteData B U) (w : Finset (Row P)) where
  Y : Centers P R
  V : Set (Input R)
  op : IsOpen V
  sub : V ⊆ S.V
  mem : S.x ∈ V
  convex : Convex ℝ V
  sep : InjOn (Y S.x) (w : Set (Row P))
  base : ∀ e ∈ w, hit S.X Y S.x e
  cont : ∀ e, Continuous (fun z => Y z e)
  diff : ∀ e ∈ w, ContDiffOn ℝ 1 (fun z => Y z e) V
  scalar : ∀ e ∈ w, ∀ z ∈ V, ∀ y, B.both.PointRead z y (fun u => Y u e)

theorem off_diagonal {c : P → Fin 3} {t : Row P} (good : labelled c t) :
    t.1.val ≠ t.2.1.val ∧ t.1.val ≠ t.2.2.val ∧ t.2.1.val ≠ t.2.2.val := by
  obtain ⟨a,b,d⟩ := good
  refine ⟨?_,?_,?_⟩
  all_goals
    intro e
    have f := congrArg c (Subtype.ext e)
    simp [a,b,d] at f

open Plane
set_option maxHeartbeats 750000 in
theorem build_centers (S : SiteData B U) (J : Realization ℂ H) (real : Actual plane J)
    (c : P → Fin 3)
    (law : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) :
    Nonempty (CenterData S w) := by
  obtain ⟨Y,sep,hits⟩ := Ball104.Physical.centers J real w (fun t ht => (law t ht).2.1)
  let A (e : Row P) (z : Input R) := S.X z e.1
  let D (e : Row P) (z : Input R) := S.X z e.2.1
  let E (e : Row P) (z : Input R) := S.X z e.2.2
  let q (e : Row P) := tri e.1.val.ofLp e.2.1.val.ofLp e.2.2.val.ofLp
  have geom (e : Row P) (he : e ∈ w) :
      q e ≠ 0 ∧ solve e.1.val.ofLp e.2.1.val.ofLp e.2.2.val.ofLp = (Y e).ofLp := by
    obtain ⟨a,d,f⟩ := off_diagonal (law e he).1
    obtain ⟨h,i,j⟩ := hits e he
    exact Plane.actual a d f h i j
  let V := S.V ∩ ⋂ e : w, {z | onChart (q e) (A e z).ofLp (D e z).ofLp (E e z).ofLp}
  have op : IsOpen V := S.op.inter (isOpen_iInter_of_finite fun e =>
    open_chart (S.cont e.val.1) (S.cont e.val.2.1) (S.cont e.val.2.2) (q e))
  have mem : S.x ∈ V := by
    refine ⟨S.mem,mem_iInter.mpr fun e => ?_⟩
    obtain ⟨_,_,a,d,f⟩ := law e e.property
    simp only [mem_setOf,A,D,E,S.sites _ a,S.sites _ d,S.sites _ f]
    exact at_base (geom e e.property).1
  obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp op S.x mem
  let V' := Metric.ball S.x r
  have small : V' ⊆ S.V := fun _ h => (sub h).1
  have on (e : Row P) (he : e ∈ w) (z : Input R) (hz : z ∈ V') :
      onChart (q e) (A e z).ofLp (D e z).ofLp (E e z).ofLp :=
    mem_iInter.mp (sub hz).2 ⟨e,he⟩
  let F : Centers P R := fun z e => if e ∈ w then
    extend (q e) (A e z).ofLp (D e z).ofLp (E e z).ofLp else 0
  have x0 : S.x ∈ V' := Metric.mem_ball_self pr
  have eq (e : Row P) (he : e ∈ w) (z : Input R) (hz : z ∈ V') :
      (F z e).ofLp = solve (A e z).ofLp (D e z).ofLp (E e z).ofLp := by
    simp only [F,if_pos he]
    exact right_value (on e he z hz)
  have base (e : Row P) (he : e ∈ w) : F S.x e = Y e := by
    obtain ⟨_,_,a,d,f⟩ := law e he
    have b := eq e he S.x x0
    simp only [A,D,E,S.sites _ a,S.sites _ d,S.sites _ f] at b
    exact congrArg (WithLp.toLp 2) (b.trans (geom e he).2)
  refine ⟨⟨F,V',Metric.isOpen_ball,small,x0,convex_ball _ _,?_,?_,?_,?_,?_⟩⟩
  · intro a ha b hb f
    exact sep ha hb ((base a ha).symm.trans (f.trans (base b hb)))
  · intro e he
    obtain ⟨_,_,a,d,f⟩ := law e he
    unfold hit
    rw [base e he,S.sites _ a,S.sites _ d,S.sites _ f]
    exact hits e he
  · intro e
    by_cases he : e ∈ w
    · simp only [F,if_pos he]
      exact continuous_extend (S.cont e.1) (S.cont e.2.1) (S.cont e.2.2) (geom e he).1
    · simp only [F,if_neg he]; exact continuous_const
  · intro e he
    obtain ⟨_,_,a,d,f⟩ := law e he
    simp only [F,if_pos he]
    exact smooth_extend ((S.diff _ a).mono small) ((S.diff _ d).mono small)
      ((S.diff _ f).mono small) (on e he)
  · intro e he z hz y
    obtain ⟨_,_,a,d,f⟩ := law e he
    have n : V' ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    exact Book.center_read (S.scalar _ a z (small hz) y) (S.scalar _ d z (small hz) y)
      (S.scalar _ f z (small hz) y)
      (Filter.eventually_of_mem n fun u h => Plane.nz (on e he u h))
      (Filter.eventually_of_mem n (eq e he))

#print axioms off_diagonal
#print axioms build_centers
end Circle5

end
end
/- End of Origins5 -/

/- Start of UnitGate5 -/
section



/-! Unit-neighbor reconstruction, with the same two equations for both
branches. The extra tag carries a previously recovered coordinate. -/
open Set Filter Topology MvPolynomial
noncomputable section
namespace Circle5.Book
open Plane
def vertex (p : Input End) (b : Bool) : XY := fun j => p (b,j)
def unitSq (k : Fin 2) (b : Bool) : MvPolynomial (Names2 End) ℝ :=
  ∑ j : Fin 2, (X (.inl (turn k j)) - X (.inr (b,j))) ^ 2
theorem unit_deg (k : Fin 2) (b : Bool) : (unitSq k b).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left 2 ((totalDegree_sub _ _).trans (by simp : _ ≤ 1)))
theorem unit_eval (k : Fin 2) (b : Bool) (p : Input End) (o : Out) :
    eval (Sum.elim o p) (unitSq k b) = d2 (vertex p b) (orient k o) := by
  simp [unitSq,d2,vertex,orient,norm2,Fin.sum_univ_two]

def step : PairGate End Tag where
  law := fun t j => match t with
    | none => X (.inl j) - X (.inr (false,0))
    | some k => unitSq k (j != 0) - 1
  deg := by
    intro t j
    cases t
    · exact (totalDegree_sub _ _).trans (by simp)
    · exact (totalDegree_sub _ _).trans (max_le (unit_deg _ _) (by simp))

theorem hit_eq (k : Fin 2) (p : Input End) (o : Out) :
    satisfies step (some k) p o ↔ unitPair (vertex p false) (vertex p true) (orient k o) := by
  simp only [satisfies,step,map_sub,unit_eval,sub_eq_zero,map_one,unitPair]
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · intro h i; fin_cases i; exact h.1; exact h.2

variable {R W T : Type} {B : Book R W T} {x : Input R} {y : Out}

theorem copy {f : Val R} (h : B.Reads x y f) : (B.joint step).Reads x y f := by
  refine pair_read step none (fun _ => f) (fun _ => h) (fun _ => f x) ?_ f ?_
  · intro i; simp [step]
  · filter_upwards with z o ho
    have := ho 0
    simpa [step,sub_eq_zero] using this

theorem common_neighbor {A D F : (R → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (ha : B.PointRead x y A) (hd : B.PointRead x y D)
    (ca : Continuous A) (cd : Continuous D)
    (hit : unitPair (A x).ofLp (D x).ofLp (F x).ofLp)
    {s : ℝ} (hs : s^2 = 1) (ps : 0 < s * side (A x).ofLp (D x).ofLp (F x).ofLp)
    (eq : ∀ᶠ z in 𝓝 x, (F z).ofLp = intersection s (A z).ofLp (D z).ofLp) :
    (B.joint step).PointRead x y F := by
  let f : End → Val R := fun k z => if k.1 then D z k.2 else A z k.2
  have h : ∀ k, B.Reads x y (f k) := by
    rintro ⟨b,i⟩; cases b; exact ha i; exact hd i
  intro i
  refine pair_local step (some i) f h (orient i (F x).ofLp) ?_ (fun z => F z i) ?_
  · rw [hit_eq,undo]; exact hit
  · let g (z : Out × Input R) := s * side (A z.2).ofLp (D z.2).ofLp (orient i z.1)
    have cg : Continuous g := by
      unfold g side orient
      fun_prop
    have hp : 0 < g (orient i (F x).ofLp,x) := by
      simp only [g,undo]
      exact ps
    have ev : ∀ᶠ z in 𝓝 (orient i (F x).ofLp,x), 0 < g z :=
      (isOpen_lt continuous_const cg).mem_nhds hp
    have also := (continuous_snd.tendsto (orient i (F x).ofLp,x)).eventually eq
    filter_upwards [ev,also] with z pos he
    intro ok
    have hh : unitPair (A z.2).ofLp (D z.2).ofLp (orient i z.1) := (hit_eq _ _ _).mp ok
    have a : (F z.2).ofLp = orient i z.1 := he.trans (unique_intersection hs pos hh)
    change z.1 0 = (F z.2).ofLp i
    rw [a,← first_orient i (orient i z.1),undo]

#print axioms copy
#print axioms common_neighbor
end Circle5.Book

end
end
/- End of UnitGate5 -/

/- Start of PaidData5 -/
section



/-! Local estimates that are used on the prescribed panel, before the
weighted count. In particular, the spectral input is a finite estimate
and no hypothesis of global sharpness is used here. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready cycleSeats cycle_sep)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}

open UnitCircleNetwork.Spectral Erdos104Greedy Erdos104C4.Bridge

set_option maxHeartbeats 2500000
open Dial

def SpectralCost (sl:RealSlice ℂ) (t b width W:ℝ) (K:ℕ) : Prop :=
  ∀ {X Y Z I J α β:Type} [Fintype I] [Fintype J] [Fintype β] [DecidableEq β]
      {H:X→Y→Z→Prop} {T:Chords.Realization ℂ H}
      (U:Finset α), Table T sl U.card → K≤U.card →
      ∀ (L:Finset X) (P:Finset Y) (Q:Finset Z) (x:X→α), (∀i∈L,x i∈U) →
      Set.InjOn x (L:Set X) →
      ∀ (w:I→ℝ) (a c:I→α→β) (lengths:α→ℝ),
      (∀i∈U,‖feature w a c i‖^2≤2*((width+W)/W)) →
      (∀i∈U,∀j∈U,i≠j→0≤defect (feature w a c) lengths i j) →
      (∑i∈U,∑j∈U,|defect (feature w a c) lengths i j|)≤t*(U.card:ℝ)^2/b →
      ∀ (q:ℝ), 0≤q → (Fintype.card J:ℝ)*q≤1 →
      ∀ (z:J→I), Function.Injective z → (∀j,w (z j)=q) →
      ∀ (y:J→β) (g:J→Y→ℝ) (h:J→Z→ℝ),
      (∀j i,(g j i)^2≤1) → (∀j i,(h j i)^2≤1) →
      (∑j:J,q*|sample L P Q H (fun t i=>probe U (a (z t)) (y t) (x i)) g h j|) ≤
        3*(U.card:ℝ)^2/b

variable [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {l:Seats V A s H} {M:Finset ℕ} {g p:ℕ}
    (B:Panel sl P C l γ τ M g p)

def OneAxis (W ε:ℝ) : Prop :=
  ∃ (t b width:ℝ) (K:ℕ), 0<t ∧ 1<b ∧ 9*W≤b*(ε*γ) ∧ K≤V.card ∧
    LocalRead B (t*W/(6*b)) width ∧ 2*b*(2*((width+W)/W))≤(V.card:ℝ)*t ∧
    SpectralCost sl t b width W K

def TwoAxes (δ ε:ℝ) : Prop :=
  ∃ (η width:ℝ) (f:Strip.Limits γ δ ε η width),
    Strip.Fits f g p V.card ∧ LocalRead B η width

def PaidData (D:Design A s V γ) (c:ℝ) (N:ℕ) : Prop :=
  (∃ r:Roster l, 2*c*B.base.S ≤ (flat A D.links).avg (rowHeight B r)) ∧
  OneAxis B ((N:ℝ)^8) (1/(N:ℝ)^6417) ∧ TwoAxes B (1/(N:ℝ)^4000) (1/(N:ℝ)^2417)

theorem need_decomposition {T:Task} {a β c:ℝ} {N:ℕ}
    (D:Design A s V γ) (full:Complete l) (paid:PaidData B D c N)
    (tail : rareAt sl γ τ T β (c/32)) (cut:a≤β) (ha:0<a) (ua:a≤1)
    (hc:0<c) (uc:c≤1) (ready:Ready T M g p V.card)
    (size:1000 * costC γ / gapRequest γ a c ≤ (N:ℝ))
    (geo:1000 * costC γ ≤ (N:ℝ) → HasRegions sl γ τ N) : False := by
  obtain ⟨⟨r,fat⟩,⟨t,b,u,K,ht,hb,mul,nK,use,nN,spec⟩,⟨v,w,f,ok,good⟩⟩ := paid
  have scale := enough D.pos ha ua hc uc size
  have pN : 0 < (N:ℝ) := by linarith [scale.big]
  have h : c * B.base.S ≤ room B (book B) := by
    linarith only [fat,room_from_rows B r D full (Finset.Subset.refl _)]
  have sz : 1000 * costC γ ≤ (N:ℝ) := by
    have bp := base_pos γ
    have gap : 0 < gapRequest γ a c := by unfold gapRequest; positivity
    have small : gapRequest γ a c ≤ 1 := by
      rw [gapRequest,div_le_iff₀ (by positivity)]
      have above : 1 ≤ base γ := le_add_of_nonneg_right (abs_nonneg _)
      linarith only [above,ua,mul_le_of_le_one_right ha.le uc]
    exact ((div_le_iff₀ gap).mp size).trans (mul_le_of_le_one_right pN.le small)
  refine no_panel B r D tail cut ha ua hc uc full ready h size ?_ ?_ (geo sz)
  · exact local_axes B D ht hb (by positivity) (by positivity) mul nK use nN spec r
  · exact Strip.local_both B r D (by positivity) f ok good (B.base.symmetric (book_pos B))
#print axioms need_decomposition
end
end Erdos104.Anchor.G2

end
/- End of PaidData5 -/

/- Start of Band104 -/
section


/-! The exact role of Compression in the dyadic rate. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

def Dyadic104 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ s n : ℕ, 4 ≤ s →
    tower 2 (B * scaleIndex s) ≤ n → 2^s * maxUnitCircleCount n < n^2

def Sample104 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ s : ℕ, 4 ≤ s → ∃ k : ℕ,
    1000000*2^s ≤ k ∧ k ≤ tower 2 (B * scaleIndex s) ∧
    1000000*2^s*maxUnitCircleCount (2*k) < (2*k)^2

lemma shift_twenty {s : ℕ} (h : 4 ≤ s) :
    scaleIndex (s+20) ≤ 24 * scaleIndex s := by
  have a : s < 2^(Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
  have b : s + 20 < 2^(Nat.log 2 s + 1 + 3) := by
    rw [pow_add]
    omega
  have c := Nat.log_lt_of_lt_pow (by omega : s+20 ≠ 0) b
  unfold scaleIndex
  calc
    _ ≤ (6*s)*(4*(Nat.log 2 s+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem sample_iff_dyadic : Sample104 ↔ Dyadic104 := by
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro s n hs hn
    obtain ⟨k,hk,ku,low⟩ := h s hs
    apply one_size (d := 2^s) (by positivity) (by omega : 1024*2^s ≤ k) _ n (ku.trans hn)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : 117504 ≤ 1000000))) low
  · rintro ⟨B,hB,h⟩
    refine ⟨B*24,by omega,?_⟩
    intro s hs
    let k := tower 2 (B*24 * scaleIndex s)
    have h1 : s+20 ≤ B*24 * scaleIndex s := by
      apply le_trans _ (Nat.mul_le_mul_right (scaleIndex s)
        (show 24 ≤ B*24 by omega))
      have hl : s ≤ scaleIndex s := Nat.le_mul_of_pos_right s (Nat.succ_pos _)
      omega
    have lo : 1000000*2^s ≤ 2^(s+20) := by
      rw [pow_add, mul_comm (2^s)]
      exact Nat.mul_le_mul_right _ (by decide)
    have mid : 2^(s+20) ≤ k := Nat.pow_le_pow_right (by decide)
      (h1.trans Nat.lt_two_pow_self.le)
    have high : tower 2 (B * scaleIndex (s+20)) ≤ k := by
      apply monotone_tower
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (shift_twenty hs)
    refine ⟨k,lo.trans mid,le_rfl,?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lo)
      (h (s+20) (2*k) (by omega) (by omega))

theorem sample_compression (input : Sample104) : Compression := by
  obtain ⟨B,hb,h⟩ := input
  intro A _
  refine ⟨B,hb,?_⟩
  intro s hs
  obtain ⟨k,hk,ku,low⟩ := h s hs
  have hp : 0 < 2^s := by positivity
  refine ⟨k,1,hk,ku,one_ne_zero,?_,?_⟩
  · rw [MvPolynomial.totalDegree_one]
    omega
  intro P H J _ act U cu w c ok dense
  have b := witness_count J act U cu w c (fun t ht => by
    obtain ⟨x,y,z,u,r,_⟩ := ok t ht
    exact ⟨x,y,z,u,r⟩)
  exact False.elim ((not_le_of_gt low) (dense.trans (Nat.mul_le_mul_left _ b)))

theorem compression_iff_dyadic (h : ChordPower) (p : RootPrice 4) :
    Compression ↔ Dyadic104 :=
  ⟨fast_step h p, fun d => sample_compression (sample_iff_dyadic.mpr d)⟩

theorem sample_rate (h : Sample104) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      C * scaleIndex s ≤ logs 2 n ∧ logs 2 n < C * scaleIndex (s+1) ∧
      2^s*maxUnitCircleCount n < n^2 := by
  obtain ⟨B,hb,r⟩ := sample_iff_dyadic.mp h
  refine ⟨B,tower 2 (B * scaleIndex 4),hb,?_⟩
  intro n hn
  have w := monotone_logs 2 hn
  rw [logs_inv] at w
  have ge (j : ℕ) : j ≤ B * scaleIndex j :=
    le_trans (Nat.le_mul_of_pos_right j (Nat.succ_pos (Nat.log 2 j))) (Nat.le_mul_of_pos_left _ hb)
  have u : ∃ i : ℕ, 4 ≤ i ∧ logs 2 n < B * scaleIndex i := by
    refine ⟨logs 2 n + 4,by omega,?_⟩
    exact lt_of_lt_of_le (by omega : logs 2 n < logs 2 n + 4) (ge _)
  let i := Nat.find u
  have a : 4 ≤ i ∧ logs 2 n < B * scaleIndex i := Nat.find_spec u
  have hi : 4 < i := by
    have h' : i ≠ 4 := by
      intro e
      have h := a.2
      rw [e] at h
      omega
    omega
  have hs : B * scaleIndex (i-1) ≤ logs 2 n :=
    le_of_not_gt fun h => Nat.find_min u (show i-1 < i by omega) ⟨by omega,h⟩
  refine ⟨i-1,by omega,hs,?_,r _ _ (by omega) ?_⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2
  · exact (monotone_tower 2 hs).trans
      (round_down ((monotone_tower 2 ((by decide : 1 ≤ 4).trans (ge 4))).trans hn))

theorem sample_real (h : Sample104) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) := by
  obtain ⟨C,N,hc,step⟩ := sample_rate h
  apply RealRate104.continuous_bound maxUnitCircleCount (N := N) hc
  intro n hn
  obtain ⟨s,hs,_,hi,hj⟩ := step n hn
  exact ⟨s,hs,hi,hj⟩

#print axioms sample_iff_dyadic
#print axioms sample_compression
#print axioms compression_iff_dyadic
#print axioms sample_real
end Bridge104

end
end
/- End of Band104 -/

/- Start of Short104 -/
section


/-! Independent shapes at one finite size per precision. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

def ShortRoot : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ s : ℕ, 4 ≤ s → ∃ k : ℕ,
    128*(1000000*2^s) ≤ k ∧ k ≤ 2^(B*s^4) ∧
    ∀ j, Window (2*k) j → 14688*(1000000*2^s)*j < (2*k)^2

theorem scale_root {D k m j : ℕ} (hd : 0 < D) (hk : 128*D ≤ k) (hm : k^2 ≤ m)
    (thin : ∀ l, Window (2*k) l → 14688*D*l < (2*k)^2) (win : Window m j) :
    D*j ≤ m^2 := by
  obtain ⟨P,pm,H,J,tab,act,r,c,shape_ind⟩ := win
  rw [← r]
  have kp : 0 < k := by omega
  by_cases cp : P.card < k
  · have le : (records H).card ≤ P.card^2 := by
      let f : Row P → P × P := fun t => (t.1,t.2.1)
      have inj : Set.InjOn f ↑(records H) := by
        rintro ⟨a,b,c⟩ h ⟨a',b',c'⟩ h' e
        change (a,b) = (a',b') at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        have eq : c=c' := tab.lat.z (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2
        rw [eq]
      calc
        _ = ((records H).image f).card := (Finset.card_image_of_injOn inj).symm
        _ ≤ Fintype.card (P × P) := Finset.card_le_univ _
        _ = P.card^2 := by simp only [Fintype.card_prod,Fintype.card_coe]; ring
    have je := le.trans ((Nat.pow_le_pow_left cp.le 2).trans hm)
    have dm : D ≤ m := (show D ≤ k by omega).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) k).trans hm)
    simpa only [sq] using Nat.mul_le_mul dm je
  by_contra! high
  have dense := (Nat.pow_le_pow_left pm 2).trans high.le
  obtain ⟨U,cu,w,sub,large,col,ok⟩ := disjoint_cell J act (records H)
    (fun _ ht => (Finset.mem_filter.mp ht).2) rfl dense kp hk (not_lt.mp cp)
  have un : U.Nonempty := by
    have wp : w.Nonempty := Finset.card_pos.mp (by
      by_contra! hz
      rw [show w.card = 0 by omega,mul_zero] at large
      exact (not_le_of_gt (by positivity : 0 < k^2)) large)
    obtain ⟨t,ht⟩ := wp
    exact ⟨t.1,(ok t ht).2.2.1⟩
  obtain ⟨Y,inj,hit⟩ := Ball104.Physical.centers J act w (fun t ht => (ok t ht).2.1)
  have newwin : Window (2*k) w.card := by
    refine displaced tab.lat U w col cu un ok (fun a => a.val) Y
      (fun _ _ _ _ h => Subtype.ext h) inj hit ?_
    intro t ht
    exact (shape_ind t (sub ht)).2
  have low := thin _ newwin
  apply not_le_of_gt low
  calc
    (2*k)^2 = 4*k^2 := by ring
    _ ≤ 4*(3672*D*w.card) := Nat.mul_le_mul_left 4 large
    _ = _ := by ring

theorem short_implies_price (q : ShortRoot) : RootPrice 4 := by
  obtain ⟨B,_,h⟩ := q
  refine ⟨2*B,?_⟩
  intro s m j hs hm w
  obtain ⟨k,hk,ku,thin⟩ := h s hs
  apply scale_root (by positivity) hk _ thin w
  apply (Nat.pow_le_pow_left ku 2).trans
  rw [← pow_mul,show B*s^4*2 = 2*B*s^4 by ring]
  exact hm

theorem short_iff_price : ShortRoot ↔ RootPrice 4 := by
  refine ⟨short_implies_price,?_⟩
  rintro ⟨A,h⟩
  refine ⟨(A+1)*625,by omega,?_⟩
  intro s hs
  let k := 2^((A+1)*(s+14)^4)
  have hi : k ≤ 2^((A+1)*625*s^4) := by
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ (A+1)*(5*s)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
      _ = _ := by ring
  have lo : 128*(1000000*2^s) ≤ k := by
    calc
      _ ≤ 2^(s+27) := by rw [pow_add]; omega
      _ ≤ k := by
        apply Nat.pow_le_pow_right (by decide)
        apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
        have le : (s+14)^2 ≤ (s+14)^4 := Nat.pow_le_pow_right (by omega) (by decide)
        exact le_trans (by nlinarith) le
  refine ⟨k,lo,hi,?_⟩
  intro j w
  have kp : 0 < k := by unfold k; positivity
  have big : 2^(A*(s+14)^4) ≤ 2*k :=
    (show 2^(A*(s+14)^4) ≤ k from Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans (by omega)
  have top := h (s+14) (2*k) j (by omega) big w
  by_cases z : j = 0
  · rw [z,mul_zero]
    positivity
  apply lt_of_lt_of_le _ top
  rw [pow_add]
  have pos : 0 < 2^s*j := by positivity
  nlinarith only [pos]

#print axioms scale_root
#print axioms short_iff_price
end Bridge104

end
end
/- End of Short104 -/

/- Start of OffList104 -/
section


/-! Remove polynomially many exceptional first chords from the geometric estimate. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

def OffList : Prop :=
  ∃ A t : ℕ, 0 < t ∧
  ∀ (n : ℕ) (P : Finset ℝ²), P.card = n →
  ∀ (H : P → P → P → Prop) (R : Realization ℂ H),
    T4.QE.Table R slice n → Actual plane R →
    ∀ G : Test, G ≠ 0 → ∃ S : Finset ℝ, S.card ≤ (G.totalDegree+2)^A ∧
      (((records H).filter (fun e => ¬ passes G e)).filter
        (fun e => shape e 0 ∉ S)).card ^ t * n ≤
        ((G.totalDegree + 2)^A * n^2)^t

lemma raise_charge {M B n q : ℕ} (h : M^q*n ≤ B^q) {s : ℕ} (p : 0 < s) :
    M^(q*s)*n ≤ B^(q*s) := by
  rw [pow_mul,pow_mul]
  have u := Nat.pow_le_pow_left h s
  rw [mul_pow] at u
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow p.ne' _)).trans u

lemma add_charge {m j n B t : ℕ} (ht : 0 < t)
    (u : m^t*n ≤ B^t) (v : j^2*n ≤ B^2) :
    (m+j)^(t*2)*n ≤ (2*B)^(t*2) := by
  have a := raise_charge u (by decide : 0 < 2)
  have b := raise_charge v ht
  rw [mul_comm 2 t] at b
  have g : (max m j)^(t*2)*n ≤ B^(t*2) := by
    rcases le_total m j with l|l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  apply le_trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left
    (show m+j ≤ 2*max m j by omega) _))
  rw [mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ g

theorem offlist_iff_chord : OffList ↔ ChordPower := by
  constructor
  · rintro ⟨A,t,tp,h⟩
    refine ⟨A+2,t*2,by positivity,?_⟩
    intro n P cp H R tab act G nz
    obtain ⟨S,cs,small⟩ := h n P cp H R tab act G nz
    let bad := (records H).filter (fun e => ¬ passes G e)
    let inside := bad.filter (fun e => shape e 0 ∉ S)
    let outside := bad.filter (fun e => ¬ shape e 0 ∉ S)
    let D := G.totalDegree + 2
    let B := D^(A+1)*n^2
    have u : inside.card^t*n ≤ B^t := by
      apply small.trans
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ A))) t
    have sub : ∀ e ∈ outside, H e.1 e.2.1 e.2.2 ∧ shape e 0 ∈ S := by
      intro e he
      obtain ⟨hb,f⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2,not_not.mp f⟩
    have le := Chord.list_chord tab.lat outside S sub
    rw [cp] at le
    have w : 3*S.card^2 ≤ (D^(A+1))^2 := by
      rw [pow_succ D A,mul_pow,mul_comm ((D^A)^2)]
      exact Nat.mul_le_mul ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left (show 2 ≤ D by unfold D; omega) 2)) (Nat.pow_le_pow_left cs 2)
    have v : outside.card^2*n ≤ B^2 := by
      apply (Nat.mul_le_mul_right n le).trans
      apply (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (n^3) w)).trans
      unfold B
      exact le_of_eq (by ring)
    have eq : inside.card + outside.card = bad.card := Finset.card_filter_add_card_filter_not _
    have q := add_charge tp u v
    rw [eq] at q
    apply q.trans
    apply Nat.pow_le_pow_left
    change 2 * (D^(A+1)*n^2) ≤ D^(A+1+1)*n^2
    rw [pow_succ D (A+1), ← mul_assoc, mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold D; omega))
  · rintro ⟨A,t,tp,h⟩
    refine ⟨A,t,tp,?_⟩
    intro n P cp H R tab act G nz
    refine ⟨∅,by simp,?_⟩
    simpa using h n P cp H R tab act G nz

#print axioms offlist_iff_chord
end Bridge104

end
end
/- End of OffList104 -/

/- Start of Radius5 -/
section


/-! Finite lists of radii, covering any two roles including group losses. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Bridge104
open scoped EuclideanGeometry
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

open Bridge104.Chord

theorem radius {B : Finset ℝ²} {w : Finset α} {f g : α → ℝ²}
    (inj : Set.InjOn (fun x => (f x,g x)) ↑w) (r : ℝ)
    (sub : ∀ x ∈ w, f x ∈ B ∧ g x ∈ B ∧ dist (f x) (g x) = r) :
    w.card ^ 2 ≤ 3 * B.card ^ 3 := by
  have mp : Set.MapsTo f ↑w ↑B := fun t h => (sub t h).1
  have le : w.card ≤ ∑ c ∈ B, (adj r B c).card := by
    rw [card_eq_sum_card_fiberwise mp]
    refine sum_le_sum fun c _ => ?_
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact (mem_adj _).mpr ⟨(sub _ h).2.1,by rw [← e,dist_comm,(sub _ h).2.2]⟩
    · intro x hx y hy eq
      obtain ⟨h,e⟩ := mem_filter.mp hx
      obtain ⟨k,u⟩ := mem_filter.mp hy
      exact inj h k (Prod.ext (e.trans u.symm) eq)
  exact (Nat.pow_le_pow_left le 2).trans (square_budget _ _)

theorem radii {B : Finset ℝ²} {w : Finset α} {f g : α → ℝ²}
    (inj : Set.InjOn (fun x => (f x,g x)) ↑w) {D : Finset ℝ}
    (sub : ∀ x ∈ w, f x ∈ B ∧ g x ∈ B ∧ dist (f x) (g x) ∈ D) :
    w.card ^ 2 ≤ 3 * D.card^2 * B.card ^ 3 := by
  let u := fun x => dist (f x) (g x)
  let n := fun r => (w.filter fun x => u x = r).card
  have mp : Set.MapsTo u ↑w ↑D := fun x h => (sub x h).2.2
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) n
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
  have b : ∀ r ∈ D, n r ^ 2 ≤ 3 * B.card ^ 3 := by
    intro r _
    apply radius (f := f) (g := g) (w := w.filter fun x => u x = r) _ r
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact ⟨(sub x m).1,(sub x m).2.1,e⟩
    · exact inj.mono (filter_subset _ _)
  have e := sum_le_card_nsmul D (fun r => n r ^ 2) _ b
  rw [smul_eq_mul] at e
  rw [card_eq_sum_card_fiberwise mp]
  exact h.trans ((Nat.mul_le_mul_left _ e).trans_eq (by ring))
#print axioms radii
end Counts5

end
end
/- End of Radius5 -/

/- Start of RowRead5 -/
section


/-! From site readings alone to the simultaneous real perturbation theorem. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}
variable {U : Finset P} {w : Finset (Row P)} {B : Book R W T}

abbrev NumW (W : Type) := Book.GeoW (Book.ReW W)
abbrev NumT (T : Type) := Book.GeoT (Book.ReT T)
def derived (I : Type) (B : Book R W T) :
    Menu R I (Book.Scratch R (NumW W)) (Book.Selection R I (NumT T)) :=
  B.both.geom.packed

theorem smooth_err {V : Set (Input R)} {X Y : Input R → ℝ²}
    (a : ContDiffOn ℝ 1 X V) (b : ContDiffOn ℝ 1 Y V) (c : ℝ) :
    ContDiffOn ℝ 1 (fun z => (dist (X z) (Y z)^2-c)^2) V := by
  simp only [dist_eq_norm]
  exact (((a.sub b).norm_sq ℝ).sub contDiffOn_const).pow 2

theorem make_recovery (S : SiteData B U) (D : CenterData S w) (f : I → Row P)
    (idx : ∀ t, t ∈ w ↔ ∃ i, f i = t)
    (mem : ∀ t ∈ w, t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) :
    Nonempty (Recovery (derived I B) U w) := by
  have inc (i : I) : f i ∈ w := (idx (f i)).mpr ⟨i,rfl⟩
  refine ⟨⟨S.X,D.Y,S.x,D.V,D.mem,D.op,D.convex,S.sites,D.sep,D.base,S.cont,D.cont,f,idx,?_,?_⟩⟩
  · intro e he i y
    obtain ⟨a,b,c⟩ := mem (f i) (inc i)
    obtain ⟨d,j,k⟩ := mem e he
    have sc (t) (ht : t ∈ U) := (S.diff t ht).mono D.sub
    have g := D.diff _ (inc i)
    simp only [checkRow,error1,chords,if_true,if_false,one_ne_zero]
    exact (((smooth_err (sc _ a) g 1).add (smooth_err (sc _ b) g 1)).add
      (smooth_err (sc _ c) g 1)).add ((smooth_err (sc _ d) (sc _ j) (y 0)).add
        (smooth_err (sc _ d) (sc _ k) (y 1)))
  · intro e he
    apply Book.describe D.op
    intro z hz i y
    obtain ⟨a,b,c⟩ := mem (f i) (inc i)
    obtain ⟨d,j,k⟩ := mem e he
    have read (t) (ht : t ∈ U) : B.both.PointRead z y (fun u => S.X u t) :=
      fun l => Book.keep_read (S.scalar _ ht z (D.sub hz) y l)
    exact Book.check_read (F:=S.X) (G:=D.Y) e (f i)
      (read _ a) (read _ b) (read _ c) (D.scalar _ (inc i) z hz y)
      (read _ d) (read _ j) (read _ k)

#print axioms make_recovery
end Circle5

end
end
/- End of RowRead5 -/

/- Start of Scaffold5 -/
section

/-! A fixed list of local descriptions for each intersection depth.
Unused branches of a computation require no real coefficients. -/
open Set Filter Topology MvPolynomial
open scoped Classical
noncomputable section
namespace Circle5
open Plane

inductive Builds {M : Type} (u : M → Eu) : ℕ → Eu → Prop where
  | start (i : M) : Builds u 0 (u i)
  | carry {d a} (first : Builds u d a) : Builds u (d+1) a
  | meet {d a b o} (a0 : Builds u d a) (b0 : Builds u d b)
      (ne : a ≠ b) (off : dist a b ^ 2 ≠ 4)
      (left : dist a o = 1) (right : dist b o = 1) : Builds u (d+1) o

abbrev PairArgs (M : Type) := M × Fin 2
def give {M : Type} (u : M → Eu) : Input (PairArgs M) := fun i => u i.1 i.2
def takePt {M : Type} (i : M) (x : Input (PairArgs M)) : Eu :=
  WithLp.toLp 2 (fun j => x (i,j))

structure ListAt (R : Type) where
  W : Type
  T : Type
  [fw : Fintype W]
  [ft : Fintype T]
  table : Book R W T
attribute [instance] ListAt.fw ListAt.ft

namespace ListAt
variable {R : Type} [Fintype R]
def single (R : Type) : Book R Unit R where
  eq := fun i => (X (.inl ()) - X (.inr (.inl i)))^2
  output := ()
  deg := fun _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2
    ((totalDegree_sub _ _).trans (by simp : _ ≤ 2)))
  pos := by intro _ _; rw [map_pow]; exact sq_nonneg _

omit [Fintype R] in
theorem input (x : Input R) (i : R) (y : Out) :
    (single R).Reads x y (fun z => z i) := by
  refine ⟨i,fun _ => x i,?_,?_⟩
  · simp [Book.val,single]
  · filter_upwards with z
    simp [Book.val,single,sq_eq_zero_iff,sub_eq_zero]

def advance (L : ListAt R) : ListAt R :=
  { W := Book.Plus Book.End L.W
    T := Book.Tag × (Book.End → L.T)
    table := L.table.joint Book.step }

def atDepth (R : Type) [Fintype R] : ℕ → ListAt R
  | 0 => { W := Unit, T := R, table := single R }
  | d+1 => (atDepth R d).advance

theorem width (d : ℕ) :
    Fintype.card (atDepth R d).W + 1 ≤ 2^(2*d+1) := by
  induction d with
  | zero => change Fintype.card Unit + 1 ≤ 2^(2*0+1); simp
  | succ d ih =>
    have c : Fintype.card (atDepth R (d+1)).W = 2+4*Fintype.card (atDepth R d).W := by
      change Fintype.card (Book.Plus Book.End (atDepth R d).W) = _
      simp [Book.Plus,Book.End]
    rw [c,show 2*(d+1)+1 = (2*d+1)+2 by omega,pow_add]
    omega

theorem codes (d : ℕ) :
    Fintype.card (atDepth R d).T ≤ 2^((Fintype.card R + 1)*4^d-1) := by
  induction d with
  | zero =>
    change Fintype.card R ≤ 2^((Fintype.card R + 1)*4^0-1)
    simpa using (show Fintype.card R < 2^Fintype.card R from Nat.lt_two_pow_self).le
  | succ d ih =>
    have c : Fintype.card (atDepth R (d+1)).T = 3*Fintype.card (atDepth R d).T^4 := by
      change Fintype.card (Book.Tag × (Book.End → (atDepth R d).T)) = _
      simp [Book.Tag,Book.End]
    have a : 1 ≤ (Fintype.card R + 1)*4^d := Nat.succ_le_of_lt (by positivity)
    rw [c]
    apply le_trans (Nat.mul_le_mul (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_left ih 4))
    rw [←pow_mul,←pow_add,pow_succ 4 d,←mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms input
#print axioms width
#print axioms codes
end ListAt
end Circle5

end
end
/- End of Scaffold5 -/

/- Start of Subtable5 -/
section



/-! Supply the two local estimates and the height bound on the very same
frame of a selected subtable of the input. Cyclic seats are those of
soyo174-aku M2Seats104. No enlargement to all realizable triples. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Panel5
open Bridge104 Finset
set_option maxHeartbeats 3500000
variable {B : Finset ℝ²} {H : B → B → B → Prop} (J : Realization ℂ H)
    {V: Finset B} {A : Finset (Row B)} {col:B→Fin 3} {γ:ℝ}


open Erdos104C4.Bridge

structure Plan where
  γ : ℝ
  fee : ℕ → ℕ
  T : Task
  U : Task
  W : Task
  N : ℕ
  c : ℝ
  a : ℝ
  β : ℝ
  pos : 0 < γ
  hc : 0 < c
  uc : c ≤ 1
  ha : 0 < a
  ua : a ≤ 1
  cut : a ≤ β
  tail : rareAt slice γ fee T β (c/32)
  big : 1000 * Dial.costC γ / Dial.gapRequest γ a c ≤ (N:ℝ)

namespace Plan
variable (f:Plan)
def menu := [f.T,f.U,f.W]
def orders := M2.jets f.menu
def d := max 2 (M2.degrees f.menu)
def p := M2.margins f.menu

theorem ready {n:ℕ} (h:M2.lengths f.menu ≤ n) :
    ∀ t∈f.menu, Ready t f.orders f.d f.p n := by
  intro t ht
  obtain ⟨j,k,r,u⟩ := M2.menu_ready f.menu n h t ht
  exact ⟨j,k.trans (le_max_right _ _),r,u⟩

def Covers (V:Finset B) (A:Finset (Row B)) (col:B→Fin 3) (i:Fin 3)
    (D:A0.Design A M2.supp V f.γ) : Prop :=
  ∃ d:Anchor.Frame V A M2.supp pt (coord J) 2 (f.fee 2) f.γ,
    ∃ extra:∀ j∈f.orders, Anchor.Extra d j (f.fee j),
    ∀ b:Anchor.Panel slice pt (coord J) (M2.seats V A col i) f.γ f.fee f.orders f.d f.p,
      b.base=d → HEq b.lane extra → Anchor.G2.PaidData b D f.c f.N

def Subtable (col:B→Fin 3) : Prop :=
  ∃ (V:Finset B) (A:Finset (Row B)) (i:Fin 3) (ε:ℝ) (D:A0.Design A M2.supp V f.γ),
    A ⊆ records H ∧ M2.lengths f.menu ≤ V.card ∧ (f.p:ℝ)*ε ≤ 1 ∧
    Anchor.Scarce V pt (fun v=>col v=M2.next i) f.d ε ∧
    Anchor.Scarce V pt (fun v=>col v=M2.last i) f.d ε ∧
    f.Covers J V A col i D

theorem sparse (act:Actual plane J)
    (ind:∀e∈records H, labelled col e ∧ AlgebraicIndependent ℚ (shape e))
    (geo:1000 * Dial.costC f.γ ≤ (f.N:ℝ) → Dial.HasRegions slice f.γ f.fee f.N) :
    ¬ f.Subtable J col := by
  rintro ⟨V,A,i,ε,D,sub,length,price,q,r,d,extra,pay⟩
  obtain ⟨ph,_,_⟩ := actual_rows J (V:=V) act sub
  have tags : ∀ e∈A, M2.Tags col e := fun _ h => (ind _ (sub h)).1
  have shp := shapes (A:=A) (fun _ h => (ind _ (sub h)).2)
  let l := M2.seats V A col i
  have sep : Anchor.Separate l := M2.separate _ _ _ i
  have full : Anchor.Complete l := M2.seat_cover i D.ground tags
  obtain ⟨b,base,lane⟩ := Anchor.with_fixed_frame (S:=slice) (fee:=f.fee) (M:=f.orders)
    price D ph shp (fun _ => rfl) l sep full
    (Q:=fun v=>col v=M2.next i) (R:=fun v=>col v=M2.last i)
    (fun y=>y.property.2) (fun z=>z.property.2) q r d extra
  exact Anchor.G2.need_decomposition b D full (pay b base lane)
    f.tail f.cut f.ha f.ua f.hc f.uc (f.ready length f.T (by simp [menu])) f.big geo

#print axioms ready
#print axioms sparse
end Plan
end Panel5

end
end
/- End of Subtable5 -/

/- Start of Mix104 -/
section


/-! A finite two-colour test. The colouring and the sizes may depend on the given table. -/

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Bridge104
open Rate104

def Avoid {P : Finset ℝ²} (D k : ℕ) (a : Finset (Row P)) : Prop :=
  ∀ U : Finset P, U.card ≤ 2*k → ∀ w ⊆ a, ∀ c : P → Fin 3,
    (∀ t ∈ w, labelled c t ∧ t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) →
    3672*D*w.card < k^2

def TestScale (s : ℕ) := 16*(1000000*2^s)

def TwoTests : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ s : ℕ, 4 ≤ s → ∃ K : ℕ,
    1000000*2^s ≤ K ∧ K ≤ tower 2 (B * scaleIndex s) ∧
    ∀ (P : Finset ℝ²), P.card = 2*K → ∀ (H : P → P → P → Prop)
      (J : Realization ℂ H), T4.QE.Table J slice (2*K) → Actual plane J →
      ∃ (red : Row P → Prop) (k l : ℕ),
      128*TestScale s ≤ k ∧ k ≤ 2*K ∧ 128*TestScale s ≤ l ∧ l ≤ 2*K ∧
      Avoid (TestScale s) k ((records H).filter red) ∧
      Avoid (TestScale s) l ((records H).filter (fun t => ¬ red t))

theorem avoid_small {P : Finset ℝ²} {H : P → P → P → Prop} {n D k : ℕ}
    (J : Realization ℂ H) (act : Actual plane J)
    (cp : P.card = n) (a : Finset (Row P)) (sub : a ⊆ records H)
    (p : 0 < D) (lo : 128*D ≤ k) (hi : k ≤ n) (q : Avoid D k a) :
    D*a.card < n^2 := by
  by_contra! d
  obtain ⟨U,cu,w,sw,large,c,ok⟩ := disjoint_cell J act a
    (fun _ ht => (Finset.mem_filter.mp (sub ht)).2) cp d (by omega : 0 < k) lo hi
  apply (not_lt_of_ge large)
  apply q U cu w sw c
  intro t ht
  exact ⟨(ok t ht).1,(ok t ht).2.2⟩

theorem tests_suffice (x : TwoTests) : Sample104 := by
  obtain ⟨B,b,x⟩ := x
  refine ⟨B,b,?_⟩
  intro s hs
  obtain ⟨K,lo,hi,z⟩ := x s hs
  refine ⟨K,lo,hi,?_⟩
  obtain ⟨P,cp,best⟩ := maxUnitCircleCount_attained (2*K)
  rw [← best]
  have p : 0 < 2^s := by positivity
  have np : 0 < 2*K := by omega
  by_cases pos : 0 < unitCircleCount P
  · obtain ⟨H,J,tab,act,l,nd,all,_,count⟩ := raw slice plane plane_injective
      plane_real on_sphere np P cp pos
    rw [← records_eq H l nd all] at count
    obtain ⟨r,k,u,hk,hk',hu,hu',a,b'⟩ := z P cp H J tab act
    have dp : 0 < TestScale s := by unfold TestScale; positivity
    have qa := avoid_small J act cp _ (Finset.filter_subset _ _) dp hk hk' a
    have qb := avoid_small J act cp _ (Finset.filter_subset _ _) dp hu hu' b'
    have q := Nat.add_lt_add qa qb
    rw [← mul_add, Finset.card_filter_add_card_filter_not] at q
    have f := Nat.mul_le_mul_left (1000000*2^s) count
    unfold TestScale at q
    rw [mul_assoc] at q
    rw [mul_left_comm] at f
    omega
  · rw [Nat.eq_zero_of_not_pos pos, mul_zero]
    positivity

theorem tests_iff_dyadic : TwoTests ↔ Dyadic104 := by
  constructor
  · exact fun x => sample_iff_dyadic.mp (tests_suffice x)
  intro x
  obtain ⟨B,hb,h⟩ := sample_iff_dyadic.mpr x
  refine ⟨B*24,by omega,?_⟩
  intro s hs
  obtain ⟨K,lo,hi,low⟩ := h (s+20) (by omega)
  have hu : K ≤ tower 2 (B*24*scaleIndex s) := by
    apply hi.trans
    apply monotone_tower
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shift_twenty hs)
  rw [pow_add] at lo low
  refine ⟨K,by omega,hu,?_⟩
  intro P cp H J tab act
  have minsize : 128 * TestScale s ≤ K := by unfold TestScale; omega
  have av (color : Row P → Prop) : Avoid (TestScale s) K ((records H).filter color) := by
    intro U u w sw c ok
    have wle : w.card ≤ maxUnitCircleCount (2*K) := by
      apply witness_count J act U u w c
      intro t ht
      exact ⟨(ok t ht).1, (Finset.mem_filter.mp (Finset.mem_filter.mp (sw ht)).1).2, (ok t ht).2⟩
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ wle)
    have q : 4*(3672*TestScale s*maxUnitCircleCount (2*K)) ≤
         1000000*(2^s*2^20)*maxUnitCircleCount (2*K) := by
      rw [← mul_assoc 4]
      apply Nat.mul_le_mul_right
      unfold TestScale
      omega
    have v := lt_of_le_of_lt q low
    rw [show (2*K)^2 = 4*K^2 by ring] at v
    omega
  refine ⟨fun _ => True,K,K,minsize,by omega,minsize,by omega,av _,?_⟩
  simpa using av (fun _ => False)

theorem tests_real (h : TwoTests) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  sample_real (tests_suffice h)

#print axioms tests_suffice
#print axioms tests_iff_dyadic
#print axioms tests_real
end Bridge104

end
end
/- End of Mix104 -/

/- Start of Cross5 -/
section


/-! Pruning on three copies of the same real point set. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Bridge104
open scoped EuclideanGeometry
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {B : Finset ℝ²} {H : B → B → B → Prop}
def site (t : Row B) (i : Fin 3) := ![t.1,t.2.1,t.2.2] i
def other (t : Row B) (i : Fin 3) := ![t.2.1,t.2.2,t.1] i
def length (t : Row B) (i : Fin 3) : ℝ := dist (site t i).val (other t i).val
def touches (t : Row B) (u : Fin 3 × B) := site t u.1 = u.2

theorem proj (i : Fin 3) {w : Finset (Row B)} (lat : Latin H)
    (l : ∀ t ∈ w, H t.1 t.2.1 t.2.2) :
    Set.InjOn (fun x : Row B => ((site x i).val,(other x i).val)) ↑w := by
  rintro ⟨a,b,c⟩ h ⟨d,e,f⟩ k eq
  have u : H a b c := l _ h
  have v : H d e f := l _ k
  have p := Subtype.ext (Prod.mk.inj eq).1
  have q := Subtype.ext (Prod.mk.inj eq).2
  fin_cases i <;> simp [site,other] at p q
  all_goals subst_vars
  all_goals first | rw [lat.z u v] | rw [lat.x u v] | rw [lat.y u v]

theorem short_list {w : Finset (Row B)} (lat : Latin H)
    (l : ∀ t ∈ w, H t.1 t.2.1 t.2.2) {D : Finset ℝ} {y : ℝ}
    (hy : 1 ≤ y) (scale : (B.card:ℝ) = y^25920) (q : (D.card:ℝ) ≤ P)
    (i : Fin 3) (meet : ∀ t ∈ w, length t i ∈ D) :
    (w.card:ℝ) ≤ 2*P*y^38880 := by
  have b := radii (B := B) (proj i lat l) (D := D)
    (fun x h => ⟨(site x i).property,(other x i).property,meet x h⟩)
  have r : (w.card:ℝ)^2 ≤ 3*(D.card:ℝ)^2*B.card^3 := by exact_mod_cast b
  have py : 0 < y := by linarith
  have pp : 0 ≤ P := (Nat.cast_nonneg _).trans q
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [scale] at r
  calc
    _ ≤ 3*(D.card:ℝ)^2*(y^25920)^3 := r
    _ ≤ 4*P^2*(y^25920)^3 := by gcongr <;> norm_num
    _ = _ := by ring

theorem trim {w : Finset (Row B)} (lat : Latin H)
    (l : ∀ t ∈ w, H t.1 t.2.1 t.2.2) {D : Finset ℝ} {y : ℝ}
    (hy : 1 ≤ y) (scale : (B.card:ℝ) = y^25920) (q : (D.card:ℝ) ≤ P) :
    ∃ v ⊆ w, (∀ t ∈ v, ∀ i, length t i ∉ D) ∧ Dense v touches (y^22680) ∧
      ∃ m : ℝ, (w.card:ℝ) ≤ m+6*P*y^38880 ∧ m ≤ v.card+3*y^25920*y^22680 := by
  let s := w.filter fun t => ∀ i, length t i ∉ D
  let X := fun i => w.filter fun t => length t i ∈ D
  have h (i : Fin 3) : ((X i).card:ℝ) ≤ 2*P*y^38880 :=
    short_list lat (fun x a => l x (mem_filter.mp a).1) hy scale q i (fun _ a => (mem_filter.mp a).2)
  have inc : w ⊆ s ∪ univ.biUnion X := by
    intro t ht
    by_cases g : ∀ i, length t i ∉ D
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,g⟩)
    · push Not at g
      obtain ⟨i,o⟩ := g
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨ht,o⟩⟩)
  have w1 := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le) s.card))
  have pp : 0 < y := by linarith
  obtain ⟨v,vs,d,cd⟩ := prune univ s touches (b:=y^22680) (by positivity)
    (fun _ _ _ _ => mem_univ _)
  refine ⟨v,vs.trans (filter_subset _ _),fun t a => (mem_filter.mp (vs a)).2,d,s.card,?_,?_⟩
  · have w2 : (w.card:ℝ) ≤ s.card + ∑ i, ((X i).card:ℝ) := by exact_mod_cast w1
    refine w2.trans (add_le_add le_rfl ?_)
    refine (sum_le_sum fun i _ => h i).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
      Nat.cast_mul,Nat.cast_ofNat,scale] using cd
#print axioms short_list
#print axioms trim
end Counts5

end
end
/- End of Cross5 -/

/- Start of Positions5 -/
section

/-! Nonexceptional ordered row pairs must avoid a finite list of distances. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Bridge104
open scoped EuclideanGeometry
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

variable {B : Finset ℝ²} {H : B → B → B → Prop}
def okList (B : Finset ℝ²) (D : Finset ℝ) (x y : B) := dist x.val y.val ∉ D

theorem positions {t : Finset (Row B)} (lat : Latin H)
    (sub : ∀ e ∈ t, H e.1 e.2.1 e.2.2) {D : Finset ℝ}
    (hp : 1 ≤ P) (hs : 1 ≤ S) (small : 2*(D.card:ℝ) ≤ P)
    (g : Atlas t (okList B D) P S) :
    (t.card:ℝ) ≤ 6*P^3*S^3 := by
  have l : Set.InjOn (origin (α := ↥B)) (↑t : Set (Row B)) := by
    rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ u eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    change a = p at e
    change b = q at f
    subst p q
    exact Prod.ext rfl (Prod.ext rfl (lat.z (sub _ h) (sub _ u)))
  apply assemble hp hs l g
  intro i _
  letI : DecidableEq ↥B := fun a b => Classical.propDecidable (a=b)
  let f := label g.u g.v
  let e := part t f i
  let A : Row B → ℝ² := fun x => x.1.val
  have one : Set.InjOn A ↑e := by
    rintro ⟨a,b,c⟩ h ⟨p,q,r⟩ k ae
    obtain ⟨h',d⟩ := mem_filter.mp h
    obtain ⟨k',v⟩ := mem_filter.mp k
    have j : a = p := Subtype.ext ae
    have m : c = r := congrArg Prod.fst (d.trans v.symm)
    subst p r
    exact Prod.ext rfl (Prod.ext (lat.y (sub _ h') (sub _ k')) rfl)
  let bad := pairs e e (fun a b => ¬ okList B D a.1 b.1)
  let R := e.image A
  have est : bad.card^2 ≤ 3 * D.card^2 * R.card^3 := by
    apply radii (f := fun v : Row B × Row B => A v.1) (g := fun v => A v.2)
    · intro x hx y hy eq
      obtain ⟨xp,xq,_⟩ := mem_pairs.mp hx
      obtain ⟨yp,yq,_⟩ := mem_pairs.mp hy
      exact Prod.ext (one xp yp (congrArg Prod.fst eq)) (one xq yq (congrArg Prod.snd eq))
    · intro x hx
      obtain ⟨xp,xq,n⟩ := mem_pairs.mp hx
      exact ⟨mem_image_of_mem _ xp,mem_image_of_mem _ xq,not_not.mp n⟩
  have eq : R.card = e.card := card_image_of_injOn one
  rw [eq] at est
  have up : (3:ℝ)*D.card^2 ≤ P^2 := by
    nlinarith [sq_nonneg (D.card:ℝ)]
  change (bad.card:ℝ)^2 ≤ P^2*(e.card:ℝ)^3
  calc
    _ ≤ 3 * (D.card:ℝ)^2 * (e.card:ℝ)^3 := by exact_mod_cast est
    _ ≤ _ := mul_le_mul_of_nonneg_right up (by positivity)
#print axioms positions
end Counts5

end
end
/- End of Positions5 -/

/- Start of FromSites5 -/
section

/-! The logical order is book, polynomial, table, selected rows and scalar charts.
There is no assumption on the independence or variation of any shape. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}
variable {U : Finset P} {w : Finset (Row P)} {B : Book R W T}

def ShortSites (B : Book R W T) (A s k : ℕ) : Prop :=
  ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
    ∀ U : Finset P, U.card ≤ 2*k → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ regular t) →
    (2*k)^2 ≤ 1000000*2^s*w.card →
    ∃ (V : Finset P) (a : Finset (Row P)), V ⊆ U ∧ a ⊆ w ∧ V.Nonempty ∧
      (∀ t ∈ a, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V) ∧
      2^(A*(64*s)^4) ≤ V.card ∧ V.card^2 ≤ 2^(64*s)*a.card ∧ Nonempty (SiteData B V)


abbrev Roles (k : ℕ) := Option (Fin ((2*k)^3))

theorem recover_short {A s k : ℕ} (sites : ShortSites B A s k) :
    Recovers (derived (Roles k) B) A s k := by
  intro P H J table real U hu w c law dense
  obtain ⟨V,a,vu,aw,vn,mem,lo,many,⟨S⟩⟩ := sites P H J table real U hu w c law dense
  have card : a.card ≤ (2*k)^3 := by
    have sub : a ⊆ V ×ˢ V ×ˢ V := by
      intro t ht
      simpa only [Finset.mem_product] using mem t ht
    have u := Finset.card_le_card sub
    simp only [Finset.card_product] at u
    rw [← mul_assoc,← pow_two,← pow_succ] at u
    exact u.trans (Nat.pow_le_pow_left ((Finset.card_le_card vu).trans hu) 3)
  have an : a.Nonempty := by
    have z : 0 < V.card := Finset.card_pos.mpr vn
    have p : 0 < V.card^2 := by positivity
    by_contra n
    rw [Finset.not_nonempty_iff_eq_empty.mp n,Finset.card_empty,mul_zero] at many
    omega
  have cols (t) (ht : t ∈ a) := law t (aw ht)
  obtain ⟨D⟩ := build_centers (w:=a) S J real c
    (fun t ht => ⟨(cols t ht).1,(cols t ht).2.1,mem _ ht⟩)
  obtain ⟨f,m,onto⟩ := Book.choose_slots (R:=Fin ((2*k)^3)) a an
    (by rw [Fintype.card_fin]; omega)
  have ok : ∀ t, t ∈ a ↔ ∃ i, f i = t := by
    intro t; refine ⟨onto t,?_⟩
    rintro ⟨i,rfl⟩; exact m i
  exact ⟨V,a,vu,aw,vn,mem,lo,many,make_recovery S D f ok mem⟩

set_option synthInstance.maxSize 512 in
theorem from_sites {A s k : ℕ} (sites : ShortSites B A s k) :
    ∃ G : Test, G ≠ 0 ∧
      G.totalDegree ≤ price (Fintype.card (Book.Scratch R (NumW W)))
        (Fintype.card (Book.Selection R (Roles k) (NumT T))) + 3 ∧ DenseLift A s k G :=
  from_recovery (recover_short sites)

#print axioms recover_short
#print axioms from_sites
end Circle5

end
end
/- End of FromSites5 -/

/- Start of Sizes5 -/
section


/-! Input dimension and scalar vocabulary after all circle operations. -/
open scoped Classical
namespace Circle5
open Book
set_option synthInstance.maxSize 512
variable (R W T : Type) [Fintype R] [Fintype W] [Fintype T]

theorem scratch_card :
    Fintype.card (Scratch R (NumW W)) =
      3 * Fintype.card R + (Fintype.card R + 1) * (46 + 120 * Fintype.card W) := by
  simp [Scratch,Slot,NumW,GeoW,ReW,Extra,Plus,End,Pins,Fintype.card_prod]
  ring

theorem selection_card (k : ℕ) :
    Fintype.card (Selection R (Option (Fin ((2*k)^3))) (NumT T)) =
    (((2*k)^3+1)*(3*(3*Fintype.card T^6)^4)^5)^(Fintype.card R + 1) := by
  simp [Selection,Slot,NumT,GeoT,ReT,End,Pins,Tag,Fintype.card_prod]

theorem width {q r w : ℕ} (hq : 1 ≤ q) (hr : r ≤ q) (hw : w ≤ q) :
    3*r+(r+1)*(46+120*w) ≤ 512*q^2 := by
  calc
    _ ≤ 3*q+(q+1)*(46+120*q) := by gcongr
    _ ≤ 512*q^2 := by nlinarith

theorem code_count {q r t k : ℕ} (hq : 1 ≤ q) (hr : r ≤ q) (ht : t ≤ 2^q) (hk : k ≤ 2^q) :
    (((2*k)^3+1)*(3*(3*t^6)^4)^5)^(r+1) ≤ 2^(512*q^2) := by
  have a : 2*k ≤ 2^(q+1) := by rw [pow_succ]; omega
  have b : (2*k)^3+1 ≤ 2^((q+1)*3+1) := by
    rw [pow_succ 2 ((q+1)*3),pow_mul 2 (q+1)]
    have ge : 1 ≤ (2^(q+1))^3 := Nat.succ_le_of_lt (by positivity)
    have u := Nat.pow_le_pow_left a 3
    omega
  have d : 3*t^6 ≤ 2^(2+q*6) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ht 6)
  have e : 3*(3*t^6)^4 ≤ 2^(2+(2+q*6)*4) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left d 4)
  have f : ((2*k)^3+1)*(3*(3*t^6)^4)^5 ≤ 2^(((q+1)*3+1)+(2+(2+q*6)*4)*5) := by
    rw [pow_add,pow_mul]; exact Nat.mul_le_mul b (Nat.pow_le_pow_left e 5)
  refine (Nat.pow_le_pow_left f (r+1)).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr 1))
  nlinarith

theorem enlarge {b : ℕ} (hb : 3 ≤ b) :
    512 * (2^b)^2 ≤ 2^(5*b) := by
  rw [show 512 = 2^9 by decide,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem compact_price {b w n : ℕ} (hb : 3 ≤ b)
    (hw : w ≤ 512*(2^b)^2) (ht : n ≤ 2^(512*(2^b)^2)) :
    price w n + 5 ≤ 2^(2^(25*b)) := by
  have t : n ≤ 2^(2^(5*b)) := ht.trans (Nat.pow_le_pow_right (by decide) (enlarge hb))
  have e := price_bound (r:=0) (d:=1) (show 2 ≤ 5*b by omega)
    (Nat.zero_le _) t (hw.trans (enlarge hb)) (Nat.succ_le_of_lt (by positivity))
  have a : n ≤ (4*(w+0+n+4)^3)^1 := by
    rw [pow_one]
    have p : w+0+n+4 ≤ (w+0+n+4)^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < w+0+n+4) (by decide : 1 ≤ 3)
    omega
  rw [show 25*b = 5*(5*b) by ring]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _).trans e

#print axioms selection_card
#print axioms code_count
#print axioms compact_price
end Circle5

end
/- End of Sizes5 -/

/- Start of Grow5 -/
section


/-! Any sequence of circle intersections of bounded depth gives a local
scalar chart through the original real solution. -/
open Set Filter Topology MvPolynomial
open scoped Classical
noncomputable section
namespace Circle5
open Plane Book ListAt
variable {R M : Type} [Fintype R] [Fintype M]
structure Local (L : ListAt R) (x : Input R) (p : Eu) where
  F : (R → ℝ) → EuclideanSpace ℝ (Fin 2)
  V : Set (Input R)
  op : IsOpen V
  mem : x ∈ V
  eval : F x = p
  ct : Continuous F
  diff : ContDiffOn ℝ 1 F V
  read : ∀ z ∈ V, ∀ y, L.table.PointRead z y F

namespace Local
variable {L : ListAt R} {x : Input R} {a b o : Eu}

def preserve (h : Local L x a) : Local L.advance x a :=
  ⟨h.F,h.V,h.op,h.mem,h.eval,h.ct,h.diff,fun z hz y j => Book.copy (h.read z hz y j)⟩

set_option maxHeartbeats 600000 in
theorem combine (A : Local L x a) (D : Local L x b)
    (ne : a ≠ b) (off : dist a b ^ 2 ≠ 4)
    (left : dist a o = 1) (right : dist b o = 1) : Nonempty (Local L.advance x o) := by
  have n : 0 < d2 a.ofLp b.ofLp := by rw [coord]; exact pow_pos (dist_pos.mpr ne) _
  have hit : unitPair a.ofLp b.ofLp o.ofLp := by
    unfold unitPair
    rw [coord,coord,left,right,one_pow]
    exact ⟨rfl,rfl⟩
  obtain ⟨pos,s,hs,ps⟩ := choose_branch hit n.ne' (by rw [coord]; exact off)
  let p := d2 a.ofLp b.ofLp / 2
  let V := (A.V ∩ D.V) ∩ {z | safe p (A.F z).ofLp (D.F z).ofLp}
  have op : IsOpen V := (A.op.inter D.op).inter (safe_open A.ct D.ct p)
  have good : safe p a.ofLp b.ofLp := ⟨pos,half_lt_self n⟩
  have mem : x ∈ V := ⟨⟨A.mem,D.mem⟩,by simp only [Set.mem_ofPred,A.eval,D.eval]; exact good⟩
  let F (z : R → ℝ) := branch s p (A.F z).ofLp (D.F z).ofLp
  have eq (z) (hz : z ∈ V) : (F z).ofLp = intersection s (A.F z).ofLp (D.F z).ofLp :=
    branch_eq s hz.2
  have val : F x = o := by
    have j := eq x mem
    rw [A.eval,D.eval,unique_intersection hs ps hit] at j
    exact congrArg (WithLp.toLp 2) j
  let ev (z : Input R) := 0 < s * side (A.F z).ofLp (D.F z).ofLp (F z).ofLp
  have fc : Continuous F := branch_ct A.ct D.ct s (half_pos n)
  have txt : Continuous (fun z => s * side (A.F z).ofLp (D.F z).ofLp (F z).ofLp) := by
    have ac := A.ct
    have dc := D.ct
    unfold side
    fun_prop
  let U := V ∩ {z | ev z}
  have ou : IsOpen U := op.inter (isOpen_lt continuous_const txt)
  have goodx : ev x := by unfold ev; rw [A.eval,D.eval,val]; exact ps
  refine ⟨⟨F,U,ou,⟨mem,goodx⟩,val,fc,?_,?_⟩⟩
  · exact branch_diff (A.diff.mono (fun _ h => h.1.1.1)) (D.diff.mono (fun _ h => h.1.1.2))
      s (half_pos n) (fun _ h => h.1.2)
  · intro z hz y
    have unit : unitPair (A.F z).ofLp (D.F z).ofLp (F z).ofLp := by
      rw [eq _ hz.1]
      exact good_intersection hz.1.2.1 hs
    exact common_neighbor (A.read z hz.1.1.1 y) (D.read z hz.1.1.2 y) A.ct D.ct unit hs
      hz.2 (Filter.eventually_of_mem (op.mem_nhds hz.1) eq)
end Local

theorem builds_local {u : M → Eu} {d : ℕ} {p : Eu} (e : Builds u d p) :
    Nonempty (Local (atDepth (PairArgs M) d) (give u) p) := by
  induction e with
  | start i =>
    have diff : ContDiff ℝ 1 (takePt i) := by
      apply PiLp.contDiff_toLp.comp
      apply contDiff_pi.mpr
      intro j
      exact contDiff_apply ℝ ℝ (i,j)
    refine ⟨⟨takePt i,univ,isOpen_univ,mem_univ _,rfl,diff.continuous,diff.contDiffOn,?_⟩⟩
    intro z _ y j
    exact ListAt.input z (i,j) y
  | carry _ ih =>
    obtain ⟨A⟩ := ih
    exact ⟨A.preserve⟩
  | meet _ _ ne off left right ih jh =>
    obtain ⟨A⟩ := ih
    obtain ⟨D⟩ := jh
    exact A.combine D ne off left right

#print axioms Local.combine
#print axioms builds_local
end Circle5

end
end
/- End of Grow5 -/

/- Start of Wheels5 -/
section



/-! Interpreting three incidence witnesses as two rounds of literal unit
circle intersections on a labeled physical configuration. -/
open Set Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M Ω : Type} {u : M → Eu} {d b : ℕ}

structure Wheels (E : Query104.Rows V) (p : V → Eu) where
  center : V → V × V → Eu
  hits : ∀ v i j, E.has v i j →
    p i ≠ p j ∧ dist (p i) (p j)^2 ≠ 4 ∧
    dist (p i) (center v (i,j)) = 1 ∧ dist (p j) (center v (i,j)) = 1 ∧
    dist (p v) (center v (i,j)) = 1
  separate : ∀ v, InjOn (center v) {a | E.has v a.1 a.2}

theorem pick3 {S : Finset V} (size : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ma⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have big : 1 < (S.erase a).card := by rw [card_erase_of_mem ma]; omega
  obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp big
  exact ⟨a,ma,b,(mem_erase.mp hb).2,c,(mem_erase.mp hc).2,
    (mem_erase.mp hb).1.symm,(mem_erase.mp hc).1.symm,bc⟩

variable {E : Rows V} {p : V → Eu}
theorem step2 (h : Wheels E p) (v : V) (S : Finset (V × V)) (n : 3 ≤ S.card)
    (legs : ∀ a ∈ S, E.has v a.1 a.2 ∧ Builds u d (p a.1) ∧ Builds u d (p a.2)) :
    Builds u (d+2) (p v) := by
  have g (a : V × V) (ha : a ∈ S) : Builds u (d+1) (h.center v a) ∧
      dist (h.center v a) (p v) = 1 := by
    obtain ⟨ok,i,j⟩ := legs a ha
    obtain ⟨ne,off,aa,ab,av⟩ := h.hits v a.1 a.2 ok
    exact ⟨.meet i j ne off aa ab,(dist_comm _ _).trans av⟩
  have sep (a b : V × V) (ha : a ∈ S) (hb : b ∈ S) (nf : a ≠ b) :
      h.center v a ≠ h.center v b :=
    fun eq => nf (h.separate v (legs a ha).1 (legs b hb).1 eq)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := pick3 n
  obtain ⟨x,xv⟩ := g a ha
  obtain ⟨y,yv⟩ := g b hb
  obtain ⟨z,zv⟩ := g c hc
  rcases two_of_three (sep _ _ hb hc bc) xv yv zv with n|n
  · exact .meet x y (sep _ _ ha hb ab) n xv yv
  · exact .meet x z (sep _ _ ha hc ac) n xv zv

theorem tree_real (h : Wheels E p) (tag : V → Ω) (L : Finset Ω)
    (seed : ∀ i, tag i ∈ L → Builds u d (p i))
    (v : V) (hv : Known E tag L b v) :
    Builds u (d+2*b) (p v) := by
  induction b generalizing v with
  | zero => exact seed _ hv
  | succ b ih =>
    rw [Known] at hv
    obtain ⟨S,n,legs⟩ := hv
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply step2 h v S n
    intro a ha
    obtain ⟨e,i,j⟩ := legs a ha
    exact ⟨e,ih _ i,ih _ j⟩

#print axioms step2
#print axioms tree_real
end Circle5

end
end
/- End of Wheels5 -/

/- Start of ChordLocal5 -/
section




/-! How the local geometric estimates of Sections 2 and 3 imply ChordPower.
Here y = n^(1/25920), S = n^(3/5). The geometric estimates themselves
are explicit inputs, including uniformity in all coefficients of G. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open Bridge104
open scoped EuclideanGeometry
open Finset
open scoped Classical
noncomputable section
namespace Counts5
set_option maxHeartbeats 720000
variable {α β γ : Type*} {P S : ℝ}

def failing {B : Finset ℝ²} (H : B → B → B → Prop) (G : Test) :=
  (records H).filter (fun e => ¬ passes G e)

def Geometric (A : ℕ) : Prop :=
  ∀ (B : Finset ℝ²) (H : B → B → B → Prop) (J : Realization ℂ H),
    T4.QE.Table J slice B.card → Actual plane J →
    ∀ G : Test, G ≠ 0 → ∀ y : ℝ, 1 ≤ y → (B.card:ℝ) = y^25920 →
    let P := ((G.totalDegree+2:ℕ):ℝ)^A
    ∃ D : Finset ℝ, (D.card:ℝ) ≤ P ∧
      ∀ v ⊆ failing H G, (∀ t ∈ v, ∀ i, length t i ∉ D) → Dense v touches (y^22680) →
        ∃ (M : ℕ → ℝ) (E : Finset ℝ), Ladder P y M ∧ 2*(E.card:ℝ) ≤ P ∧
          Nonempty (Cells v (okList B E) P (y^15552) (M 0))

theorem exact_price {A : ℕ} (ha : 0 < A) (geo : Geometric A)
    (B : Finset ℝ²) (H : B → B → B → Prop) (J : Realization ℂ H)
    (tab : T4.QE.Table J slice B.card) (act : Actual plane J)
    (G : Test) (nz : G ≠ 0) :
    (failing H G).card^8*B.card ≤ ((G.totalDegree + 2)^(A*193) * B.card^2)^8 := by
  by_cases zero : B.card = 0
  · simp [zero]
  let y := (B.card:ℝ)^((25920:ℝ)⁻¹)
  have h : (1:ℝ) ≤ B.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have hy : 1 ≤ y := Real.one_le_rpow h (by positivity)
  have scale : (B.card:ℝ) = y^25920 := by
    unfold y
    exact (Real.rpow_inv_natCast_pow (n:=25920) (Nat.cast_nonneg _) (by decide)).symm
  let P := ((G.totalDegree+2:ℕ):ℝ)^A
  have p : 2 ≤ P := by
    unfold P
    exact_mod_cast (show 2 ≤ (G.totalDegree+2)^A from
      le_trans (by omega : 2 ≤ G.totalDegree+2) (Nat.le_self_pow ha.ne' _))
  obtain ⟨D,small,step⟩ := geo B H J tab act G nz y hy scale
  have sub : ∀ t ∈ failing H G, H t.1 t.2.1 t.2.2 := by
    intro t ht
    exact (mem_filter.mp (mem_filter.mp ht).1).2
  obtain ⟨v,vs,all,d,m,c,r⟩ := trim tab.lat sub hy scale small
  obtain ⟨M,E,up,q,⟨g⟩⟩ := step v vs all d
  have hP : 1 ≤ P := by linarith
  have j := positions tab.lat (fun e k => sub e (vs k))
    (P:=P^63) (D:=E) (one_le_pow₀ hP) (one_le_pow₀ hy)
    (q.trans (le_self_pow₀ hP (by decide))) (board p hy up g)
  exact final_price scale (total_loss p hy c r j)

theorem chord_of_local {A : ℕ} (ha : 0 < A) (geo : Geometric A) : ChordPower := by
  refine ⟨A*193,8,by decide,?_⟩
  intro n B hn H J tab act G nz
  subst n
  exact exact_price ha geo B H J tab act G nz
#print axioms exact_price
#print axioms chord_of_local
end Counts5

end
end
/- End of ChordLocal5 -/

/- Start of ListCost5 -/
section


/-! With at most 2^b generating points and b levels, all coordinate
descriptions fit a common budget with exponent 5b. -/
namespace Circle5.ListAt

theorem sizes {b m d : ℕ} (hb : 3 ≤ b) (hm : m ≤ 2^b) (hd : d ≤ b) :
    let L := atDepth (PairArgs (Fin m)) d
    Fintype.card (PairArgs (Fin m)) ≤ 2^(5*b) ∧
    Fintype.card L.W ≤ 2^(5*b) ∧ Fintype.card L.T ≤ 2^(2^(5*b)) := by
  let R := PairArgs (Fin m)
  have r : Fintype.card R = m*2 := by simp [R,PairArgs]
  have f : Fintype.card R + 1 ≤ 2^(b+2) := by
    rw [r,pow_add]
    have : 0 < 2^b := by positivity
    omega
  refine ⟨(Nat.le_succ _).trans (f.trans (Nat.pow_le_pow_right (by decide) (by omega))),?_,?_⟩
  · exact (Nat.le_succ _).trans ((width (R:=R) d).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · refine (codes (R:=R) d).trans (Nat.pow_le_pow_right (by decide) ?_)
    apply (Nat.sub_le _ 1).trans
    apply le_trans (Nat.mul_le_mul_right (4^d) f)
    rw [show 4 = (2:ℕ)^2 by decide,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms sizes
end Circle5.ListAt

end
/- End of ListCost5 -/

/- Start of QuantSites5 -/
section


/-! By a finite scalar vocabulary we mean a finite family of nonnegative
quartics reading single site coordinates, independently of the given table. -/
open Erdos104 Rate104 Bridge104
open scoped Classical
noncomputable section
namespace Circle5
set_option synthInstance.maxSize 512

def SiteBound : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ k r w t : ℕ, 1000000*2^s ≤ k ∧
      k ≤ tower 2 (B * scaleIndex s) ∧ r ≤ 2^(B * scaleIndex s) ∧
      w ≤ 2^(B * scaleIndex s) ∧ t ≤ tower 2 (B * scaleIndex s) ∧
      ∃ F : Book (Fin r) (Fin w) (Fin t), ShortSites F A s k

theorem from_site_bound (charts : SiteBound) : Compression := by
  intro A ha
  obtain ⟨B,hb,go⟩ := charts A ha
  refine ⟨25*B,by omega,?_⟩
  intro s hs
  obtain ⟨k,r,w,t,lk,hk,hr,hw,ht,F,site⟩ := go s hs
  obtain ⟨G,ng,dg,lift⟩ := from_sites site
  have ge : s ≤ B * scaleIndex s :=
    (Nat.le_mul_of_pos_right s (Nat.succ_pos (Nat.log 2 s))).trans
      (Nat.le_mul_of_pos_left _ hb)
  have h3 : 3 ≤ B * scaleIndex s := by omega
  have hq : 1 ≤ 2^(B * scaleIndex s) := Nat.succ_le_of_lt (by positivity)
  have p := compact_price h3 (width hq hr hw) (code_count hq hr ht hk)
  unfold Roles at dg
  rw [scratch_card,selection_card,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at dg
  refine ⟨k,G,lk,hk.trans (monotone_tower 2 (Nat.mul_le_mul_right _ (show B ≤ 25*B by omega))),ng,?_,lift⟩
  rw [mul_assoc]
  exact (Nat.add_le_add_right dg 2).trans p

theorem quantitative_sites (incidence : ChordPower) (motions : RootPrice 4) (charts : SiteBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  analytic_rate incidence motions (from_site_bound charts)


#print SiteBound
#print axioms from_site_bound
#print axioms quantitative_sites
end Circle5

end
end
/- End of QuantSites5 -/

/- Start of BuiltTable5 -/
section


/-! All physical labels use the same input space. Each may choose its
construction separately through the given configuration. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
variable {R I W T : Type} [Fintype R] [Fintype I] [Fintype W] [Fintype T] [Nonempty I]
variable {P : Finset ℝ²} {H : P → P → P → Prop}
variable {U : Finset P} {w : Finset (Row P)} {B : Book R W T}

open Plane ListAt
variable {M : Type} [Fintype M]
theorem from_construction (u : M → Eu) (d : ℕ)
    (known : ∀ p ∈ U, Builds u d p.val) :
    Nonempty (SiteData (atDepth (PairArgs M) d).table U) := by
  have all (a : ↥U) := builds_local (known a a.property)
  let A (a : ↥U) := Classical.choice (all a)
  let V := ⋂ a : ↥U, (A a).V
  let F : Sites P (PairArgs M) := fun z a =>
    if ha : a ∈ U then (A ⟨a,ha⟩).F z else a.val
  have op : IsOpen V := isOpen_iInter_of_finite fun a => (A a).op
  have small (a : ↥U) : V ⊆ (A a).V := iInter_subset _ a
  refine ⟨⟨F,give u,V,op,mem_iInter.mpr (fun a => (A a).mem),?_,?_,?_,?_⟩⟩
  · intro a ha
    simp only [F,dif_pos ha]; exact (A ⟨a,ha⟩).eval
  · intro a
    by_cases ha : a ∈ U
    · simp only [F,dif_pos ha]; exact (A ⟨a,ha⟩).ct
    · simp only [F,dif_neg ha]; exact continuous_const
  · intro a ha
    simp only [F,dif_pos ha]; exact (A ⟨a,ha⟩).diff.mono (small _)
  · intro a ha z hz y
    simp only [F,dif_pos ha]; exact (A ⟨a,ha⟩).read z (small _ hz) y

/-- A finite geometric condition. Its quantifiers contain no smooth maps,
fields of rational functions, polynomial tests or exceptional loci. -/
def BuildTable (A s k m d : ℕ) : Prop :=
  ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
    ∀ U : Finset P, U.card ≤ 2*k → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ regular t) →
    (2*k)^2 ≤ 1000000*2^s*w.card →
    ∃ (V : Finset P) (a : Finset (Row P)), V ⊆ U ∧ a ⊆ w ∧ V.Nonempty ∧
      (∀ t ∈ a, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V) ∧
      2^(A*(64*s)^4) ≤ V.card ∧ V.card^2 ≤ 2^(64*s)*a.card ∧
      ∃ u : Fin m → Eu, ∀ p ∈ V, Builds u d p.val


theorem to_sites {A s k m d : ℕ} (h : BuildTable A s k m d) :
    ShortSites (atDepth (PairArgs (Fin m)) d).table A s k := by
  intro P H J table real U hu w c law dense
  obtain ⟨V,a,vu,aw,vn,mem,lo,many,u,g⟩ := h P H J table real U hu w c law dense
  exact ⟨V,a,vu,aw,vn,mem,lo,many,from_construction u d g⟩

#print axioms from_construction
#print axioms to_sites
end Circle5

end
end
/- End of BuiltTable5 -/

/- Start of CoverReal5 -/
section

/-! Real recovery under the original numerical assumptions of Query104.coverage. -/
open Set Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V Ω : Type} [Fintype V] [Fintype Ω] [DecidableEq Ω]
theorem physical_coverage (E : Rows V) (p : V → Eu) (physical : Wheels E p) (P : Law Ω) (tag : V → Ω)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {z D : ℝ} (b k : ℕ)
    (ht : 2 ≤ (2:ℝ)^b) (hz : ((2:ℝ)^b)^4 ≤ z)
    (hn : z^12 ≤ (2:ℝ)^(2^b))
    (hd : 1 ≤ D) (hdz : D ≤ z^2) (hm : D*((2:ℝ)^b)^4 ≤ (2:ℝ)^k)
    (hdeg : ∀ i, z^12 ≤ D * E.degree i)
    (hp : ∀ i, 1 ≤ z^3 * P.p (tag i))
    (hs : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ z^12 * P.p (tag i)) :
    ∃ L : Finset Ω, L.card ≤ 2^b * 2^k ∧
      ∀ {M : Type} (u : M → Eu) (d : ℕ), (∀ i, tag i ∈ L → Builds u d (p i)) →
      (∑ i, if Builds u (d+2*b) (p i) then (0:ℝ) else w i) ≤ (∑ i, w i) * (13 / ((2:ℝ)^b)^3) := by
  obtain ⟨L,small,loss⟩ := coverage E P tag w hw b k ht hz hn hd hdz hm hdeg hp hs
  refine ⟨L,small,?_⟩
  intro M u d base
  apply le_trans _ loss
  unfold missing
  apply Finset.sum_le_sum
  intro i _
  by_cases yes : Known E tag L b i
  · simp only [if_pos yes,if_pos (tree_real physical tag L base i yes),le_refl]
  · simp only [if_neg yes]
    split
    · exact hw i
    · exact le_rfl

#print axioms physical_coverage
end Circle5

end
end
/- End of CoverReal5 -/

/- Start of FiniteRate5 -/
section


/-! The only recovery hypothesis is a finite construction by circles. -/
open Erdos104 Rate104 Bridge104
open scoped Classical
noncomputable section
namespace Circle5
set_option synthInstance.maxSize 512

def Generation : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ k m d : ℕ, 1000000*2^s ≤ k ∧
      k ≤ tower 2 (B * scaleIndex s) ∧ m ≤ 2^(B * scaleIndex s) ∧
      d ≤ B * scaleIndex s ∧ BuildTable A s k m d

theorem generation (charts : Generation) : Compression := by
  intro A ha
  obtain ⟨B,hb,go⟩ := charts A ha
  refine ⟨125*B,by omega,?_⟩
  intro s hs
  obtain ⟨k,m,d,lk,hk,hm,hd,h⟩ := go s hs
  obtain ⟨G,ng,dg,lift⟩ := from_sites (to_sites h)
  have ge : s ≤ B * scaleIndex s :=
    (Nat.le_mul_of_pos_right s (Nat.succ_pos (Nat.log 2 s))).trans
      (Nat.le_mul_of_pos_left _ hb)
  let b := B * scaleIndex s
  have h3 : 3 ≤ b := by unfold b; omega
  obtain ⟨hr,hw,ht⟩ := ListAt.sizes h3 hm hd
  have hq : 1 ≤ 2^(5*b) := Nat.succ_le_of_lt (by positivity)
  have kg : k ≤ 2^(2^(5*b)) := hk.trans (monotone_tower 2 (show b ≤ 5*b by omega))
  have p := compact_price (show 3 ≤ 5*b by omega) (width hq hr hw) (code_count hq hr ht kg)
  unfold Roles at dg
  rw [scratch_card,selection_card] at dg
  refine ⟨k,G,lk,hk.trans (monotone_tower 2
    (Nat.mul_le_mul_right _ (show B ≤ 125*B by omega))),ng,?_,lift⟩
  rw [show 125*B*scaleIndex s=25*(5*b) by unfold b;ring]
  exact (Nat.add_le_add_right dg 2).trans p

theorem quantitative_construction (incidence : ChordPower) (motions : RootPrice 4) (build : Generation) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  analytic_rate incidence motions (generation build)



#print Generation
#print axioms generation
#print axioms quantitative_construction
end Circle5

end
end
/- End of FiniteRate5 -/

/- Start of Missing5 -/
section

/-! A vertex still missing after two more circle steps has at most two
incident rows with both other sites already recovered. -/
open Set Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}
def unavailable (p : V → Eu) (u : M → Eu) (d : ℕ) : Finset V :=
  univ.filter (fun v => ¬Builds u d (p v))
def incident (E : Rows V) (v : V) : Finset (V × V) :=
  univ.filter fun a => E.has v a.1 a.2
def risk (E : Rows V) (S : Finset V) (v : V) : ℝ :=
  ((incident E v).filter (fun a => a.1 ∈ S ∨ a.2 ∈ S)).card
def mass (w : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, w i
def totalRisk (E : Rows V) (S : Finset V) : ℝ := ∑ v ∈ S, risk E S v

theorem risk_nonneg (S : Finset V) (v : V) : 0 ≤ risk E S v := by unfold risk; positivity

theorem fewer (u : M → Eu) : Antitone (unavailable p u) := by
  intro a b h i hi
  simp only [unavailable,mem_filter,Finset.mem_univ,true_and] at hi ⊢
  intro k
  apply hi
  clear hi
  induction b,h using Nat.le_induction with
  | base => exact k
  | succ i _ ih => exact Builds.carry ih

theorem incident_count (v : V) : ((incident E v).card:ℝ) = E.degree v := by
  unfold incident Rows.degree
  rw [← Finset.sum_boole]
  rw [Fintype.sum_prod_type]

theorem two_missing (phys : Wheels E p) (u : M → Eu) (d : ℕ) (v : V)
    (hv : v ∈ unavailable p u (d+2)) :
    E.degree v - 2 ≤ risk E (unavailable p u d) v := by
  let S := unavailable p u d
  let bad (a : V × V) := a.1 ∈ S ∨ a.2 ∈ S
  let G := (incident E v).filter fun a => ¬bad a
  have bound : G.card ≤ 2 := by
    by_contra! n
    have no := (mem_filter.mp hv).2
    apply no
    apply step2 phys v G n
    intro a ha
    simp only [G,bad,S,unavailable,incident,mem_filter,Finset.mem_univ,true_and,not_or,not_not] at ha
    exact ha
  have cost : (incident E v).card ≤ ((incident E v).filter bad).card + 2 := by
    have t : ((incident E v).filter bad).card + G.card = (incident E v).card :=
      Finset.card_filter_add_card_filter_not bad
    omega
  rw [←incident_count]
  apply sub_le_iff_le_add.mpr
  change ((incident E v).card:ℝ) ≤ (((incident E v).filter bad).card:ℝ) + 2
  exact_mod_cast cost

omit [Fintype V] in
theorem mass_mono {S T : Finset V} {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (st : S ⊆ T) :
    mass w S ≤ mass w T := Finset.sum_le_sum_of_subset_of_nonneg st (fun i _ _ => hw i)

theorem risk_lower (phys : Wheels E p) (u : M → Eu) (d : ℕ) (w : V → ℝ) (J : ℝ)
    (floor : ∀ i, J*w i ≤ E.degree i - 2) :
    J*mass w (unavailable p u (d+2)) ≤ totalRisk E (unavailable p u d) := by
  unfold mass totalRisk
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => (floor i).trans (two_missing phys u d i hi)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fewer u (Nat.le_add_right _ 2))
      (fun i _ _ => risk_nonneg _ _))
#print axioms two_missing
#print axioms risk_lower
end Circle5

end
end
/- End of Missing5 -/

/- Start of SweepBand5 -/
section

/-! Adapted from soyo174-aku, Erdos104Sweep.lean in the pinned archive.
We use the two extreme ranks to retain the whole intervening interval. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {X : Type} [Fintype X] {m n k A D : ℕ}
theorem whole_slot (T : Rank X) (hk : 0 < k)
    (cap : ∀ j t, t < m → (univ.filter fun x => T t x=j).card ≤ k)
    (p q r : ℕ → X) (w : Finset ℕ) (nw : w.Nonempty)
    (sub : w ⊆ good m T p q r)
    (c : Slot) (hc : ∀ i ∈ w, key T k p i = c) :
    ∃ U : Finset X, U.card ≤ 2*k ∧
      ∀ t ∈ w, ∀ x, T t x = T t (p t) → x ∈ U := by
  classical
  obtain ⟨j,d⟩ := c
  have ev (i : ℕ) (hi : i∈w) :
      i < m ∧ T i (p i)=j ∧ T i (q i)=j ∧ T i (r i)=j ∧ money T j i / k=d := by
    obtain ⟨a,b,c⟩ := mem_filter.mp (sub hi)
    have e : T i (p i)=j := congrArg Sigma.fst (hc i hi)
    have f : money T (T i (p i)) i / k=d := congrArg (fun t : Slot => t.snd) (hc i hi)
    rw [e] at f
    exact ⟨mem_range.mp a,e,b.symm.trans e,c.symm.trans e,f⟩
  let a := w.min' nw
  let b := w.max' nw
  have ha := ev a (min'_mem _ _)
  have hb := ev b (max'_mem _ _)
  refine ⟨seen T j a b,?_,?_⟩
  · have h := seen_bound T j a b (min'_le _ _ (max'_mem _ _)) (cap j a ha.1)
    have l : d*k ≤ money T j a := (Nat.le_div_iff_mul_le hk).mp ha.2.2.2.2.ge
    have u : money T j b < d*k+k := by
      have x := Nat.lt_div_mul_add (a:=money T j b) hk
      rwa [hb.2.2.2.2] at x
    omega
  · intro t ht
    have mem (x : X) (e : T t x = j) : x ∈ seen T j a b := by
      exact mem_filter.mpr ⟨mem_univ _,t,min'_le _ _ ht,le_max' _ _ ht,e⟩
    intro x hx
    exact mem x (hx.trans (ev t ht).2.1)

theorem keep_interval (T : Rank X) (p q r : ℕ → X)
    (inj : ∀ t, t < m → Function.Injective (T t))
    (cap : ∀ t, t < m → ∀ x, T t x<2*n)
    (cost : total m T p q r gap ≤ A*n^2) (dense : n^2 ≤ D*m)
    (hk : 0 < k) (lo : 2*A*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset ℕ, w ⊆ range m ∧ k^2 ≤ 2*D*(A+4)*w.card ∧
      ∃ U : Finset X, U.card≤2*k ∧ ∀ t ∈ w, ∀ x, T t (p t) ≤ T t x → T t x ≤ T t (q t) → x ∈ U := by
  obtain ⟨s,sk,mc⟩ := bestShift hk T p q r cost
  let Y := band k s T
  let g := good m Y p q r
  have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos (hk.trans_le hi)) dense)
  have twog : m ≤ 2*g.card := by
    have e : 2 * total m Y p q r miss ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ hk
      calc
        _ = 2*(k * total m Y p q r miss) := by ac_rfl
        _ ≤ 2*(A*(D*m)) := Nat.mul_le_mul_left 2 (le_trans mc (Nat.mul_le_mul_left A dense))
        _ = 2*A*D*m := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ lo
    have l : m ≤ g.card + total m Y p q r miss := good_loss _ _ _ _ _
    omega
  have pg : 0 < g.card := by omega
  let b := (2*n)/k+2
  have cap' : ∀ t, t < m → Y t (p t) < b := by
    intro t ht
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have u := Nat.lt_div_mul_add (a:=2*n) hk
    have v := cap _ ht (p t)
    unfold b
    rw [add_mul]
    omega
  obtain ⟨w,nw,sub,⟨c,hc⟩,sz⟩ := heavy_slot Y p q r b cap' pg k
  have bc : b*k ≤ 4*n := by
    unfold b
    rw [add_mul]
    have z := Nat.div_mul_le_self (2*n) k
    omega
  have sc : k^2*(slots Y m b k).card ≤ (A+4)*n^2 := by
    have j : k*jumps m Y miss ≤ A*n^2 := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) mc
      change jumps m Y miss ≤ total m Y p q r miss
      unfold total
      omega
    calc
      _ = k*((slots Y m b k).card*k) := by ring
      _ ≤ k*(jumps m Y miss + b*k) := Nat.mul_le_mul_left _ (slots_cost _ _ _ _)
      _ ≤ A*n^2 + n*(4*n) := by rw [mul_add]; exact Nat.add_le_add j (Nat.mul_le_mul hi bc)
      _ = _ := by ring
  obtain ⟨U,small,yes⟩ := whole_slot Y hk (band_cap T inj hk s) p q r w nw sub c hc
  have ev (i : ℕ) (hi : i ∈ w) (x : X) (l : T i (p i) ≤ T i x)
      (h : T i x ≤ T i (q i)) : x ∈ U := by
    apply yes i hi x
    have mn : Y i (p i) ≤ Y i x := Nat.div_le_div_right (Nat.add_le_add_right l _)
    have mx : Y i x ≤ Y i (q i) := Nat.div_le_div_right (Nat.add_le_add_right h _)
    exact le_antisymm (mx.trans_eq (mem_filter.mp (sub hi)).2.1.symm) mn
  refine ⟨w,fun _ e => (mem_filter.mp (sub e)).1,?_,U,small,ev⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (hk.trans_le hi))
  calc
    _ ≤ k^2 * (D * (2 * ((slots Y m b k).card * w.card))) :=
      Nat.mul_le_mul_left _ (dense.trans (Nat.mul_le_mul_left _ (twog.trans (Nat.mul_le_mul_left _ sz))))
    _ = 2*D*w.card*(k^2*(slots Y m b k).card) := by ring
    _ ≤ 2*D*w.card*((A+4)*n^2) := Nat.mul_le_mul_left _ sc
    _ = _ := by ring
#print axioms keep_interval
end Circle5.Copies

end
end
/- End of SweepBand5 -/

/- Start of SweepCopies5 -/
section

/-! Adapts real_swaps from the pinned Erdos104Sweep of soyo174-aku.
Repeated arcs at the same site may tie identically. They never swap. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {X K : Type} [Fintype K] {m : ℕ}
def underlying (π : K → X) (x : Arc K) : Arc X := (π x.1,x.2)
theorem lifted_swaps (P : X → Point) (pair : Pairs P) (π : K → X) (z : ℕ → ℝ)
    (mono : ∀ a b, a ≤ b → b < m → z a ≤ z b) (x y : Arc K) :
    swaps (fun t => level (P ∘ π) (z t)) m x y ≤ 12 := by
  classical
  let Q := P ∘ π
  by_cases same : underlying π x = underlying π y
  · have id (t : ℝ) : level (P ∘ π) t x = level (P ∘ π) t y :=
      congrArg (level P t) same
    simp [swaps,delta,tag,Prod.Lex.toLex_lt_toLex,id]
  obtain ⟨U,cnt,j⟩ := joint P pair (underlying π y) (underlying π x) (Ne.symm same)
  let ends := fun u : Arc K => ({(Q u.1).1-1,(Q u.1).1+1} : Finset ℝ)
  let B := (ends y ∪ ends x) ∪ U.image Prod.fst
  have lim : B.card ≤ 6 := by
    have h := (card_union_le (ends y) (ends x)).trans (Nat.add_le_add card_le_two card_le_two)
    have k := (card_union_le _ (U.image Prod.fst)).trans
      (Nat.add_le_add h (card_image_le.trans cnt))
    exact k
  apply crossings z mono (level Q) x y B lim
  intro a b lt e
  by_contra h
  have active (u : Arc K) (sr : ends u ⊆ B) : alive (Q u.1) a ↔ alive (Q u.1) b := by
    exact fixed_alive lt.le (fun t => h ⟨_,sr (by simp [ends]),t⟩)
      (fun t => h ⟨_,sr (by simp [ends]),t⟩)
  apply e
  apply quiet Q y x lt.le
    (active y (fun _ t => mem_union_left _ (mem_union_left _ t)))
    (active x (fun _ t => mem_union_left _ (mem_union_right _ t)))
  intro t ab v u w
  exact h ⟨t,mem_union_right _ (mem_image.mpr ⟨(t,v),j (t,v) u w,rfl⟩),ab⟩

#print axioms lifted_swaps
end Circle5.Copies

end
end
/- End of SweepCopies5 -/

/- Start of SweepTies5 -/
section

/-! Counts distinct physical arcs in the second coordinate only.
Adapted from tie_sum of soyo174-aku in Erdos104Sweep. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {X Y K : Type} [Fintype X] [LinearOrder Y] [Fintype K] {m : ℕ}
theorem ties (π : K → X) (f : ℕ → X → Y) (v : ℕ → Y)
    (hits : ∀ x y, x ≠ y →
      ((range m).filter fun t => f t x = v t ∧ f t y = v t).card ≤ 2)
    (pair : ∀ t, t < m → ∃ x y, x ≠ y ∧ f t x=v t ∧ f t y=v t) :
    (∑ t ∈ range m, (univ.filter fun x => f t (π x)=v t).card)
      ≤ Fintype.card K * (Fintype.card X * 2) := by
  classical
  have one (t : ℕ) (ht : t < m) (z : K) :
      (if f t (π z)=v t then 1 else 0 : ℕ) ≤
        ∑ y, if π z ≠ y ∧ f t (π z)=v t ∧ f t y=v t then 1 else 0 := by
    let x := π z
    split
    next e =>
      obtain ⟨a,b,n,u,w⟩ := pair t ht
      have z : ∃ y, x ≠ y ∧ f t x=v t ∧ f t y=v t := by
        by_cases c : x=a
        · exact ⟨b, c.symm ▸ n,e,w⟩
        · exact ⟨a,c,e,u⟩
      rw [←card_filter]
      obtain ⟨y,h⟩ := z
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    next => exact Nat.zero_le _
  simp only [card_filter]
  refine le_trans (sum_le_sum fun t h => sum_le_sum fun x _ => one t (mem_range.mp h) x) ?_
  rw [sum_comm]
  have e : (∑ _x : K, ∑ _y : X, (2 : ℕ)) = Fintype.card K * (Fintype.card X * 2) := by simp
  rw [←e]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  by_cases n : π x=y
  · simp [← n]
  · simp only [n, ne_eq, not_false_eq_true,true_and]
    rw [←card_filter]
    exact hits (π x) y n
#print axioms ties
end Circle5.Copies

end
end
/- End of SweepTies5 -/

/- Start of Clean5 -/
section


/-! Finish deterministically from one partial recovery. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

structure Tail (E : Rows V) (w : V → ℝ) (J : ℝ) : Prop where
  pos : 0 < J
  nn : ∀ i, 0 ≤ w i
  floor : ∀ i, J*w i ≤ E.degree i - 2
  small : ∀ S, mass w S ≤ 1/2 → totalRisk E S ^ 4 ≤ J^4*mass w S ^5

theorem Tail.finish {w : V → ℝ} {J : ℝ} (h : Tail E w J) (phys : Wheels E p)
    (u : M → Eu) (d b : ℕ) (ini : mass w (unavailable p u d) ≤ 1/2)
    (enough : ∀ v, (1/2:ℝ)^(2^b) < w v) :
    ∀ v, Builds u (d+8*b) (p v) := by
  let s (j : ℕ) := mass w (unavailable p u (d+2*j))
  have nn (j) : 0 ≤ s j := Finset.sum_nonneg fun i _ => h.nn i
  have mono : Antitone s := fun _ _ le => mass_mono h.nn (fewer u (by omega))
  have start : s 0 ≤ 1/2 := by simpa [s] using ini
  have step (j) : s (j+1)^4 ≤ s j ^5 := by
    have valid := (mono (Nat.zero_le j)).trans start
    have k : J*s (j+1) ≤ totalRisk E (unavailable p u (d+2*j)) := by
      dsimp only [s]
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact risk_lower phys u _ w J h.floor
    have l := pow_le_pow_left₀ (mul_nonneg h.pos.le (nn _)) k 4
    rw [mul_pow] at l
    exact le_of_mul_le_mul_left (l.trans (h.small _ valid)) (pow_pos h.pos _)
  have last : mass w (unavailable p u (d+8*b)) ≤ (1/2:ℝ)^(2^b) := by
    rw [show 8*b = 2*(4*b) by omega]
    exact squaring s nn mono start step b
  intro v
  by_contra hn
  have mem : v ∈ unavailable p u (d+8*b) := mem_filter.mpr ⟨mem_univ _,hn⟩
  exact (enough v).not_ge ((Finset.single_le_sum (f := w) (fun i _ => h.nn i) mem).trans last)

#print axioms Tail.finish
end Circle5

end
end
/- End of Clean5 -/

/- Start of SweepAll5 -/
section

/-! Use both extreme ranks to keep every label tied at a chosen event. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {K Y : Type} [Fintype K] [LinearOrder Y] {m n k D : ℕ}

theorem all_ties [Nonempty K] (f : ℕ → K → Y) (v : ℕ → Y)
    (has : ∀ t, t < m → ∃ x, f t x = v t)
    (widths_bound : (∑ t ∈ range m, (univ.filter fun x => f t x = v t).card)
      ≤ Fintype.card K * (Fintype.card K * 2))
    (geom : ∀ x y, swaps f m x y ≤ 12) (card : Fintype.card K=2*n)
    (dense : n^2 ≤ D*m) (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset ℕ, w ⊆ range m ∧ k^2 ≤ 136*D*w.card ∧
      ∃ U : Finset K, U.card≤2*k ∧ ∀ t ∈ w, ∀ x, f t x = v t → x ∈ U := by
  classical
  have extremes (t : ℕ) : ∃ p q : K, t < m → f t p = v t ∧ f t q = v t ∧
      ∀ x, f t x = v t → sequence f t p ≤ sequence f t x ∧ sequence f t x ≤ sequence f t q := by
    by_cases h : t < m
    · let S := univ.filter fun x => f t x = v t
      obtain ⟨x,hx⟩ := has t h
      have ne : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      obtain ⟨p,hp,small⟩ := exists_min_image S (sequence f t) ne
      obtain ⟨q,hq,big⟩ := exists_max_image S (sequence f t) ne
      exact ⟨p,q,fun _ => ⟨(mem_filter.mp hp).2,(mem_filter.mp hq).2,fun y hy =>
        ⟨small _ (mem_filter.mpr ⟨mem_univ _,hy⟩),big _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩⟩⟩
    exact ⟨Classical.arbitrary _, Classical.arbitrary _,fun e => False.elim (h e)⟩
  choose p q bound using extremes
  have width (u : ℕ → K) (act : ∀ t, t < m → f t (u t)=v t) :
      widths m (sequence f) p u gap ≤ Fintype.card K * (Fintype.card K * 2) := by
    refine le_trans (sum_le_sum ?_) widths_bound
    intro t ht
    have ex := (bound t (mem_range.mp ht)).1
    have ey := act t (mem_range.mp ht)
    rw [←ex]
    exact tied_width (ex.trans ey.symm)
  have cost : total m (sequence f) p q p gap ≤ 64*n^2 := by
    unfold total
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add (travel f geom) (width q (fun t u => (bound t u).2.1)))
      (width p (fun t u => (bound t u).1))) ?_
    rw [card]
    exact le_of_eq (by ring)
  obtain ⟨w,e,h,U,small,ev⟩ := keep_interval (sequence f) p q p
    (fun t _ => number_inj _) (fun t _ x => (number_lt _ x).trans_eq card)
    cost dense hk lo hi
  refine ⟨w,e,?_,U,small,?_⟩
  · convert h using 1
    ring
  intro t ht x hit
  obtain ⟨l,r⟩ := (bound t (mem_range.mp (e ht))).2.2 x hit
  exact ev _ ht x l r
#print axioms all_ties
end Circle5.Copies

end
end
/- End of SweepAll5 -/

/- Start of Parent5 -/
section

/-! The fourth power eliminates irrational exponents in the regularity
bound for pairs of small sets. Each role is normalized separately. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

def unitWeight : ℝ := 32^4
def scaled (w : V → ℝ) (i : V) : ℝ := unitWeight*w i
theorem scaled_mass (w : V → ℝ) (S : Finset V) :
    mass (scaled w) S = unitWeight*mass w S := by simp only [mass,scaled,mul_sum]

structure Tight (E : Rows V) (w : V → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  nn : ∀ i, 0 ≤ w i
  large : ∀ i, 4 ≤ E.degree i
  floor : ∀ i, (5/8)*a*w i ≤ E.degree i
  thin : ∀ S, mass w S ≤ 1 →
    totalRisk E S ^ 4 ≤ (9*a)^4*mass w S ^5

theorem Tight.endgame {w : V → ℝ} {a : ℝ} (h : Tight E w a) :
    Tail E (scaled w) (5*a/(16*unitWeight)) := by
  have pos := h.pos
  refine ⟨by unfold unitWeight; positivity,fun i => mul_nonneg (by unfold unitWeight; positivity)
    (h.nn _),?_,?_⟩
  · intro i
    unfold scaled unitWeight
    linarith [h.floor i,h.large i]
  · intro S ok
    rw [scaled_mass] at ok ⊢
    unfold unitWeight at ok ⊢
    apply (h.thin S (by linarith)).trans
    have good : 0 ≤ mass w S := sum_nonneg (fun i _ => h.nn i)
    have kn : 0 ≤ a^4*(mass w S)^5 := by positivity
    linarith
#print axioms Tight.endgame
end Circle5

end
end
/- End of Parent5 -/

/- Start of Residue5 -/
section

/-! Removing low-degree sites and recovering the survivors. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

theorem miss_sum (p : V → Eu) (u : M → Eu) (d : ℕ) (w : V → ℝ) :
    mass w (unavailable p u d) =
    ∑ i, if Builds u d (p i) then (0:ℝ) else w i := by
  rw [mass,unavailable,Finset.sum_filter]
  simp

theorem restore (p : V → Eu) (u : M → Eu) (d : ℕ) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (R : Finset V) :
    mass w (unavailable p u d) ≤ mass w (univ \ R) +
      ∑ i : ↥R, if Builds u d (p i.val) then (0:ℝ) else w i.val := by
  let g (v : V) := if Builds u d (p v) then (0:ℝ) else w v
  rw [miss_sum]
  have eq : (∑ i : ↥R, g i.val) = ∑ i ∈ R, g i := by
    rw [← Finset.sum_attach R g]
    simp
  change ∑ i, g i ≤ mass w (univ \ R) + ∑ i : ↥R, g i.val
  rw [eq,←Finset.sum_sdiff (subset_univ R)]
  refine add_le_add_left ?_ _
  apply sum_le_sum
  intro i _
  unfold g
  split
  · exact hw i
  · exact le_rfl
#print axioms restore
end Circle5

end
end
/- End of Residue5 -/

/- Start of SweepReal5 -/
section



/-! Weighted sweep for genuine plane centers, with all tied copies kept.
The original two-site hypothesis on event centers suffices. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {X K : Type} [Fintype X] [Fintype K] {m n k D : ℕ}

theorem weighted_sorted [Nonempty K] (P : X → Point) (pair : Pairs P)
    (π : K → X) (cover : Function.Surjective π) (c : ℕ → Point)
    (mono : ∀ a b, a ≤ b → b < m → (c a).1 ≤ (c b).1)
    (inj : Set.InjOn c ↑(range m))
    (events : ∀ t, t < m → ∃ x y, x ≠ y ∧ unitAt (P x) (c t) ∧ unitAt (P y) (c t))
    (card : Fintype.card K=n) (dense : n^2 ≤ D*m)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset ℕ, w ⊆ range m ∧ k^2 ≤ 136*D*w.card ∧
      ∃ U : Finset K, U.card ≤ 2*k ∧
      ∀ t ∈ w, ∀ i, unitAt (P (π i)) (c t) → i ∈ U := by
  classical
  let f := fun t => level P (c t).1
  let h := fun t => (↑(c t).2 : WithBot ℝ)
  let g := fun t => level (P ∘ π) (c t).1
  have hits (a b : Arc X) (ne : a ≠ b) :
      ((range m).filter fun t => f t a = h t ∧ f t b = h t).card ≤ 2 := by
    obtain ⟨U,cc,l⟩ := joint P pair a b ne
    refine le_trans (card_le_card_of_injOn c ?_ (inj.mono (filter_subset _ _))) cc
    intro t z
    exact l (c t) (mem_filter.mp z).2.1 (mem_filter.mp z).2.2
  have two (t : ℕ) (ht : t < m) :
      ∃ x y, x ≠ y ∧ f t x = h t ∧ f t y = h t := by
    obtain ⟨x,y,ne,hx,hy⟩ := events t ht
    exact ⟨pick P (c t) x,pick P (c t) y,fun e => ne (congrArg Prod.fst e),picked P hx,picked P hy⟩
  have one (t : ℕ) (ht : t < m) : ∃ x, g t x = h t := by
    obtain ⟨x,y,_,hx,_⟩ := events t ht
    obtain ⟨i,rfl⟩ := cover x
    exact ⟨pick (P ∘ π) (c t) i,picked _ hx⟩
  have ar : Fintype.card (Arc K) = 2*n := by
    rw [Fintype.card_prod,card,Fintype.card_bool,Nat.mul_comm]
  have div : Fintype.card (Arc X) ≤ Fintype.card (Arc K) := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Fintype.card_le_of_surjective π cover)
  have price : (∑ t ∈ range m, (univ.filter fun x => g t x=h t).card)
      ≤ Fintype.card (Arc K) * (Fintype.card (Arc K) * 2) :=
    (ties (underlying π) f h hits two).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ div))
  obtain ⟨w,sub,size,U,uc,all⟩ := all_ties g h one price
    (lifted_swaps P pair π (fun t => (c t).1) mono) ar dense hk lo hi
  refine ⟨w,sub,size,U.image Prod.fst,card_image_le.trans uc,?_⟩
  intro t ht i hit
  exact mem_image.mpr ⟨pick (P ∘ π) (c t) i,all _ ht _ (picked _ hit),rfl⟩
#print axioms weighted_sorted
end Circle5.Copies

end
end
/- End of SweepReal5 -/

/- Start of Subrows5 -/
section

/-! Induced rows on the survivors. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

def induced (E : Rows V) (R : Finset V) : Rows ↥R where
  has v i j := E.has v.val i.val j.val
  ij x y := Subtype.ext (E.ij x y)
  vi x y := Subtype.ext (E.vi x y)
  vj x y := Subtype.ext (E.vj x y)

def Wheels.restrict (h : Wheels E p) (R : Finset V) :
    Wheels (induced E R) (fun v => p v.val) where
  center v a := h.center v.val (a.1.val,a.2.val)
  hits _ _ _ e := h.hits _ _ _ e
  separate v := by
    intro x hx y hy k
    have e : (x.1.val,x.2.val) = (y.1.val,y.2.val) := h.separate v.val hx hy k
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem raised (S : Finset V) (v : ↥(univ \ S)) :
    (induced E (univ \ S)).degree v = E.degree v.val - risk E S v.val := by
  let R : Finset V := univ \ S
  let bad (a : V × V) := a.1 ∈ S ∨ a.2 ∈ S
  let G := (incident E v.val).filter fun a => ¬bad a
  have eq : (incident (induced E R) v).card = G.card := by
    apply card_bij (fun x _ => (x.1.val,x.2.val))
    · intro x hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,?_⟩
      exact not_or.mpr ⟨(mem_sdiff.mp x.1.property).2,(mem_sdiff.mp x.2.property).2⟩
    · intro x _ y _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro y hy
      have ok := mem_filter.mp hy
      have nn := not_or.mp ok.2
      refine ⟨(⟨y.1,mem_sdiff.mpr ⟨mem_univ _,nn.1⟩⟩,⟨y.2,mem_sdiff.mpr ⟨mem_univ _,nn.2⟩⟩),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ok.1).2⟩
  have n : ((incident E v.val).filter bad).card + G.card = (incident E v.val).card :=
    Finset.card_filter_add_card_filter_not bad
  rw [←incident_count,←incident_count,eq,eq_sub_iff_add_eq,add_comm]
  unfold risk
  exact_mod_cast n
#print axioms raised
#print axioms Wheels.restrict
end Circle5

end
end
/- End of Subrows5 -/

/- Start of Tags5 -/
section

/-! Sample a class by drawing a site uniformly before the trimming step.
The null class accounts for uncovered sites. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

variable {Ω : Type} [Fintype Ω]
def size (tag : V → Ω) (i : Ω) : ℝ := (univ.filter fun v => tag v = i).card
theorem size_sum (tag : V → Ω) : ∑ i, size tag i = (Fintype.card V:ℝ) := by
  unfold size
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  simp

def tagged (tag : V → Ω) {z : ℝ} (hz : 0 < z) (card : (Fintype.card V:ℝ) = z^12) :
    Law Ω where
  p i := size tag i / z^12
  pos _ := by unfold size; positivity
  total := by rw [← Finset.sum_div,size_sum,card,div_self (by positivity)]

theorem tagged_size (tag : V → Ω) {z : ℝ} (hz : 0 < z)
    (card : (Fintype.card V:ℝ) = z^12) (i : Ω) :
    z^12*(tagged tag hz card).p i = size tag i := by
  change z^12*(size tag i/z^12) = _
  field_simp

theorem tagged_floor (tag : V → Ω) {z : ℝ} (hz : 0 < z)
    (card : (Fintype.card V:ℝ) = z^12) {i : Ω} (lower : z^9 ≤ size tag i) :
    1 ≤ z^3*(tagged tag hz card).p i := by
  change 1 ≤ z^3*(size tag i/z^12)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact (show z^12=z^3*z^9 by ring).le.trans (mul_le_mul_of_nonneg_left lower (by positivity))

theorem tagged_count (tag : V → Ω) {z : ℝ} (hz : 0 < z)
    (card : (Fintype.card V:ℝ) = z^12) (R : Finset V) (i : Ω) :
    ((univ.filter fun j : ↥R => tag j.val = i).card:ℝ) ≤ z^12*(tagged tag hz card).p i := by
  rw [tagged_size, size]
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn Subtype.val (fun _ h => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp h).2⟩) Subtype.val_injective.injOn
#print axioms tagged_count
#print axioms tagged_floor
end Circle5

end
end
/- End of Tags5 -/

/- Start of TrimGap5 -/
section

/-! Quantitative exclusion of a first large set of discarded sites. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

def cut : ℝ := 1/(2^32)
theorem cut_pos : 0 < cut := by unfold cut; positivity

theorem small_loss {a r s : ℝ} (ha : 0 < a) (hs : s ≤ 2*cut)
    (lo : (3/8)*a*(s-cut/2) ≤ r) (hi : r^4 ≤ (9*a)^4*s^5) : s < cut := by
  by_contra! h
  have p := cut_pos
  have cost : 3/16*a*s ≤ r := by nlinarith [mul_le_mul_of_nonneg_left h ha.le]
  have y : 0 < s := p.trans_le h
  have k : (3/16*a*s)^4 ≤ (9*a)^4*s^5 := (pow_le_pow_left₀ (by positivity) cost 4).trans hi
  have m : 0 < a^4*s^4 := by positivity
  have b := mul_le_mul_of_nonneg_left hs m.le
  unfold cut at b
  linarith only [k,b,m]

theorem risk_grows {S T : Finset V} (le : S ⊆ T) (v : V) :
    risk E S v ≤ risk E T v := by
  unfold risk
  exact_mod_cast card_le_card (show (incident E v).filter (fun a => a.1 ∈ S ∨ a.2 ∈ S) ⊆
    (incident E v).filter (fun a => a.1 ∈ T ∨ a.2 ∈ T) from
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, Or.imp (fun h => le h) (fun h => le h) (mem_filter.mp hi).2⟩)

theorem increase {S : Finset V} {v : V} (hv : v ∉ S) :
    risk E S v + totalRisk E S ≤ totalRisk E (insert v S) := by
  unfold totalRisk
  rw [sum_insert hv]
  exact add_le_add (risk_grows (subset_insert v S) v)
    (sum_le_sum fun i _ => risk_grows (subset_insert v S) i)
#print axioms small_loss
#print axioms increase
end Circle5

end
end
/- End of TrimGap5 -/

/- Start of Finish5 -/
section


/-! Passing from the selected child classes to the full parent.
All witnesses are points of the original configuration. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
theorem fill {a : ℝ} {w : V → ℝ} (phys : Wheels E p) (par : Tight E w a)
    (R : Finset V) (G : Rows ↥R) (inner : Wheels G fun i => p i.val)
    (P : Law Ω) (tag : ↥R → Ω) {z D : ℝ} (b k : ℕ)
    (ht : 2 ≤ (2:ℝ)^b) (hz : ((2:ℝ)^b)^4 ≤ z)
    (hn : z^12 ≤ (2:ℝ)^(2^b))
    (hd : 1 ≤ D) (hdz : D ≤ z^2) (hm : D*((2:ℝ)^b)^4 ≤ (2:ℝ)^k)
    (hdeg : ∀ i, z^12 ≤ D * G.degree i)
    (hp : ∀ i, 1 ≤ z^3 * P.p (tag i))
    (hs : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ z^12 * P.p (tag i))
    (loss : mass w (univ \ R) + (∑ i : ↥R, w i.val) * (13 / ((2:ℝ)^b)^3)
      ≤ 1/(2*unitWeight))
    (small : ∀ v, (1/2:ℝ)^(2^b) < scaled w v) :
    ∃ L : Finset Ω, L.card ≤ 2^b*2^k ∧
      ∀ {M : Type} (u : M → Eu) (d : ℕ), (∀ i : ↥R, tag i ∈ L → Builds u d (p i.val)) →
      ∀ v, Builds u (d+10*b) (p v) := by
  obtain ⟨L,sz,h⟩ := physical_coverage G (fun i => p i.val) inner P tag
    (fun i => w i.val) (fun _ => par.nn _) b k ht hz hn hd hdz hm hdeg hp hs
  refine ⟨L,sz,?_⟩
  intro M u d base
  have ini : mass (scaled w) (unavailable p u (d+2*b)) ≤ 1/2 := by
    have k1 := (restore p u (d+2*b) w par.nn R).trans
      ((add_le_add_right (h u d base) _).trans loss)
    rw [scaled_mass]
    unfold unitWeight at k1 ⊢
    linarith
  rw [show d+10*b=d+2*b+8*b by omega]
  exact par.endgame.finish phys u _ b ini small

#print axioms fill
end Circle5

end
end
/- End of Finish5 -/

/- Start of Weighted5 -/
section

/-! Weighted version of real_cell in the Erdos104Sweep archive of
soyo174-aku. The output covers every incidence at every retained center. -/
open Finset Erdos104.Sweep
noncomputable section
namespace Circle5.Copies
variable {X I : Type} [Fintype X] [Fintype I]
theorem weighted (P : X → Point) (pair : Pairs P) (f : X → ℕ) (pos : ∀ i, 0 < f i)
    (s : Finset I) (c : I → Point) (inj : Set.InjOn c ↑s)
    (valid : ∀ t ∈ s, ∃ x y, x ≠ y ∧ unitAt (P x) (c t) ∧ unitAt (P y) (c t))
    {n k D : ℕ} (card : ∑ i, f i = n) (dense : n^2 ≤ D*s.card)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset I, w ⊆ s ∧ k^2 ≤ 136*D*w.card ∧
      ∃ V : Finset X, (∑ i ∈ V, f i) ≤ 2*k ∧ ∀ t ∈ w, ∀ x, unitAt (P x) (c t) → x ∈ V := by
  classical
  let K := Σ i, Fin (f i)
  let π := fun i : K => i.1
  have cover : Function.Surjective π := fun x => ⟨⟨x,⟨0,pos x⟩⟩,rfl⟩
  have cn : Fintype.card K = n := by simpa [K,Fintype.card_sigma] using card
  letI : Nonempty K := Fintype.card_pos_iff.mp (by rw [cn]; exact hk.trans_le hi)
  have ns : 0 < s.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos (hk.trans_le hi)) dense)
  obtain ⟨e,mem,ie,mono⟩ := times s c (card_pos.mp ns)
  have j : Set.InjOn (c ∘ e) ↑(range s.card) := by
    intro x hx y hy h
    exact ie hx hy (inj (mem _ (mem_range.mp hx)) (mem _ (mem_range.mp hy)) h)
  obtain ⟨w,sub,b,U,uc,l⟩ := weighted_sorted P pair π cover (c ∘ e) mono j
    (fun t g => valid _ (mem t g)) cn dense hk lo hi
  let V := univ.filter fun x => ∀ j : Fin (f x), (⟨x,j⟩ : K) ∈ U
  have kept : V.sigma (fun x => (univ : Finset (Fin (f x)))) ⊆ U := by
    rintro ⟨x,i⟩ h
    exact (mem_filter.mp (mem_sigma.mp h).1).2 i
  have charge : (∑ i ∈ V, f i) ≤ 2*k := by
    simpa [card_sigma] using (card_le_card kept).trans uc
  refine ⟨w.image e,?_,?_,V,charge,?_⟩
  · intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem _ (mem_range.mp (sub hu))
  · rw [card_image_of_injOn (ie.mono sub)]
    exact b
  · intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun j => l u hu ⟨x,j⟩ hx⟩
#print axioms weighted
end Circle5.Copies

end
end
/- End of Weighted5 -/

/- Start of Trim5 -/
section

/-! Maximize the number of discarded vertices, subject to a small
weight budget and a lower bound on collisions with them. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

theorem Tight.trim {w : V → ℝ} {a : ℝ} (h : Tight E w a)
    (atom : ∀ i, w i ≤ cut) (I : Finset V) (loss : mass w I ≤ cut/2) :
    ∃ S : Finset V, I ⊆ S ∧ mass w S < cut ∧
      ∀ v, v ∉ S → a*w v/4 ≤ E.degree v - risk E S v := by
  classical
  let R (S : Finset V) := I ⊆ S ∧ mass w S ≤ 2*cut ∧
      (3/8)*a*(mass w S-cut/2) ≤ totalRisk E S
  let F := univ.filter R
  have p := cut_pos
  have seed : I ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,Subset.rfl,by linarith,?_⟩
    have t : 0 ≤ totalRisk E I := sum_nonneg fun i _ => risk_nonneg _ _
    exact (mul_nonpos_of_nonneg_of_nonpos (by have := h.pos; positivity)
      (sub_nonpos.mpr loss)).trans t
  obtain ⟨S,ok,best⟩ := exists_max_image F Finset.card ⟨I,seed⟩
  obtain ⟨inc,bd,pay⟩ := (mem_filter.mp ok).2
  have bot := small_loss h.pos bd pay (h.thin S (bd.trans (by unfold cut;norm_num)))
  refine ⟨S,inc,bot,?_⟩
  intro v hv
  by_contra! bad
  have eq : mass w (insert v S) = w v + mass w S := by simp only [mass,sum_insert hv]
  have good : insert v S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,inc.trans (subset_insert _ _),?_,?_⟩
    · rw [eq]; linarith [atom v]
    · rw [eq]
      apply le_trans _ (increase hv)
      linarith [h.floor v]
  have big := best _ good
  rw [card_insert_of_notMem hv] at big
  omega
#print axioms Tight.trim
end Circle5

end
end
/- End of Trim5 -/

/- Start of Union5 -/
section

/-! Monotonicity, padding and concatenation of genuine starting lists. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

variable {W : Type} {u : M → Eu} {d e : ℕ} {x : Eu}
theorem Builds.grow {f : W → Eu} (g : ∀ i, ∃ j, f j = u i) (h : Builds u d x) :
    Builds f d x := by
  induction h with
  | start i =>
    obtain ⟨j,hj⟩ := g i
    rw [← hj]
    exact .start _
  | carry _ ih => exact .carry ih
  | meet _ _ n o l r ih jh => exact .meet ih jh n o l r

theorem Builds.pad (le : d ≤ e) (h : Builds u d x) : Builds u e x := by
  induction e,le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact .carry ih

theorem pad_inputs [Fintype M] (u : M → Eu) (n : ℕ) (sz : Fintype.card M ≤ n) :
    ∃ f : Fin n → Eu, ∀ i, ∃ j, f j = u i := by
  have card : Fintype.card M ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le card
  let f := Function.extend j u (fun _ => 0)
  refine ⟨f,fun i => ⟨j i,?_⟩⟩
  exact j.injective.extend_apply _ _ _

theorem combine {Ω : Type} (L : Finset Ω) (m n : ℕ) (sz : L.card*m ≤ n)
    (q : ↥L → Fin m → Eu) :
    ∃ f : Fin n → Eu, ∀ i : ↥L, ∀ j, ∃ k, f k = q i j := by
  obtain ⟨f,h⟩ := pad_inputs (fun t : ↥L × Fin m => q t.1 t.2) n (by simpa)
  exact ⟨f,fun i j => h (i,j)⟩

#print axioms Builds.grow
#print axioms combine
end Circle5

end
end
/- End of Union5 -/

/- Start of Role5 -/
section

/-! In applications choose f(x) to be the ceiling of N divided by
the size of the role of x. The total weight n is then at most 4N. -/
open Finset Erdos104.Sweep
open scoped Classical
noncomputable section
namespace Circle5.Copies
variable {X I : Type} [Fintype X] [Fintype I]
theorem block (P : X → Point) (pair : Pairs P) (f : X → ℕ) (pos : ∀ i, 0 < f i)
    (s : Finset I) (c : I → Point) (inj : Set.InjOn c ↑s)
    (valid : ∀ t ∈ s, ∃ x y, x ≠ y ∧ unitAt (P x) (c t) ∧ unitAt (P y) (c t))
    {n k N : ℕ} (card : ∑ i, f i = n) (total : n ≤ 4*N)
    (atmost : s.card ≤ n^2) (enough : 256*n^2 ≤ k*s.card)
    (hk : 0 < k) (hi : k ≤ n) :
    ∃ w : Finset I, w ⊆ s ∧ k^2*s.card ≤ 4352*N^2*w.card ∧
      ∃ V : Finset X, (∀ R : Finset X, (∀ i ∈ R, N ≤ R.card * f i) →
        N*(V ∩ R).card ≤ R.card*(2*k)) ∧
        ∀ t ∈ w, ∀ x, unitAt (P x) (c t) → x ∈ V := by
  classical
  have nn : 0 < n := hk.trans_le hi
  have ps : 0 < s.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) enough)
  let D := n^2 / s.card + 1
  have low : n^2 ≤ D*s.card := by
    unfold D
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add (a:=n^2) ps).le
  have high : D*s.card ≤ 2*n^2 := by
    unfold D
    rw [add_mul,one_mul]
    have h := Nat.div_mul_le_self (n^2) s.card
    omega
  have q : 128*D ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ ps
    rw [Nat.mul_assoc]
    omega
  obtain ⟨w,h,b,V,small,ev⟩ := weighted P pair f pos s c inj valid card low hk q hi
  refine ⟨w,h,?_,V,?_,ev⟩
  · calc
      _ ≤ 136*D*w.card*s.card := Nat.mul_le_mul_right _ b
      _ = 136*(D*s.card)*w.card := by ring
      _ ≤ 136*(2*(4*N)^2)*w.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (high.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _))))
      _ = _ := by ring
  · intro R cover
    calc
      _ = ∑ _i ∈ V ∩ R, N := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ V ∩ R, R.card*f i := sum_le_sum fun i h => cover i (mem_inter.mp h).2
      _ = R.card * ∑ i ∈ V ∩ R, f i := (mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (inter_subset_left)).trans small)
#print axioms block
end Circle5.Copies

end
end
/- End of Role5 -/

/- Start of Stage5 -/
section

/-! Data for one step of a deterministic partition, without a
selection of seed sites or any assumed geometric reconstruction. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

structure Stage (B H : ℕ) where
  V : Type
  Ω : Type
  [vfin : Fintype V]
  [ofin : Fintype Ω]
  p : V → Eu
  E : Rows V
  phys : Wheels E p
  w : V → ℝ
  a : ℝ
  par : Tight E w a
  R : Finset V
  G : Rows ↥R
  inner : Wheels G fun i => p i.val
  P : Law Ω
  tag : ↥R → Ω
  z : ℝ
  D : ℝ
  b : ℕ
  k : ℕ
  ht : 2 ≤ (2:ℝ)^b
  hz : ((2:ℝ)^b)^4 ≤ z
  hn : z^12 ≤ (2:ℝ)^(2^b)
  hd : 1 ≤ D
  hdz : D ≤ z^2
  hm : D*((2:ℝ)^b)^4 ≤ (2:ℝ)^k
  hdeg : ∀ i, z^12 ≤ D * G.degree i
  hp : ∀ i, 1 ≤ z^3 * P.p (tag i)
  hs : ∀ i, ((univ.filter fun j => tag j = tag i).card:ℝ) ≤ z^12 * P.p (tag i)
  loss : mass w (univ \ R) + (∑ i : ↥R, w i.val) * (13 / ((2:ℝ)^b)^3) ≤ 1/(2*unitWeight)
  small : ∀ v, (1/2:ℝ)^(2^b) < scaled w v
  count : 2^b*2^k ≤ B
  latency : b ≤ H
  child : Ω → Finset Eu
  mem : ∀ i : ↥R, p i.val ∈ child (tag i)

attribute [instance] Stage.vfin Stage.ofin
variable {B H m d : ℕ}
def Stage.sites (g : Stage B H) : Finset Eu := univ.image g.p
def AllSites (m d : ℕ) (A : Finset Eu) : Prop :=
  ∃ f : Fin m → Eu, ∀ x ∈ A, Builds f d x

theorem Stage.join (g : Stage B H) (h : ∀ i, AllSites m d (g.child i)) :
    AllSites (B*m) (d+10*H) g.sites := by
  obtain ⟨L,small,go⟩ := fill g.phys g.par g.R g.G g.inner g.P g.tag g.b g.k g.ht g.hz
    g.hn g.hd g.hdz g.hm g.hdeg g.hp g.hs g.loss g.small
  choose q witness using h
  obtain ⟨f,inc⟩ := combine L m (B*m) (Nat.mul_le_mul_right m (small.trans g.count))
    (fun i => q i.val)
  have step : ∀ i : ↥g.R, g.tag i ∈ L → Builds f d (g.p i.val) := fun i hi =>
    Builds.grow (inc ⟨g.tag i,hi⟩) (witness _ _ (g.mem i))
  refine ⟨f,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (go f d step i).pad (Nat.add_le_add_left (Nat.mul_le_mul_left _ g.latency) _)
#print axioms Stage.join
end Circle5

end
end
/- End of Stage5 -/

/- Start of Tree5 -/
section

/-! Selection is made simultaneously across the whole parent.
No choice of successful samples is part of the input partition tree. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

inductive Parts (C B H : ℕ) : ℕ → Finset Eu → Prop where
  | last {j : ℕ} {S : Finset Eu} (few : S.card ≤ C) : Parts C B H j S
  | group {j : ℕ} (g : Stage B H) (next : ∀ i, Parts C B H j (g.child i)) :
      Parts C B H (j+1) g.sites

variable {C B H j : ℕ} {S : Finset Eu}
theorem Parts.build (hb : 1 ≤ B) (t : Parts C B H j S) :
    AllSites (B^j*C) (10*H*j) S := by
  induction t with
  | @last j S few =>
    obtain ⟨f,hi⟩ := pad_inputs (fun x : ↥S => x.val) (B^j*C)
      (by rw [Fintype.card_coe];exact few.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    refine ⟨f,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := hi ⟨x,hx⟩
    change f i = x at hi
    rw [← hi]
    exact Builds.pad (Nat.zero_le _) (.start _)
  | @group j g _ ih =>
    rw [pow_succ', Nat.mul_assoc B, Nat.mul_succ]
    exact g.join ih

#print axioms Parts.build
end Circle5

end
end
/- End of Tree5 -/

/- Start of Partition5 -/
section


/-! Only partition data are required. In particular we need no successful
random choices, prescribed seed set, inferred site, or displacement. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104 Rate104
open Plane
def Stages (C s : ℕ) (S : Finset Eu) : Prop :=
  Parts (2^(C*s)) (2^(C*s)) (C*s) (C * (Nat.log 2 s + 1)) S

def cost (C : ℕ) := 10*C*C+C
theorem make {C s : ℕ} {S : Finset Eu} (g : Stages C s S) :
    AllSites (2^(cost C * scaleIndex s)) (cost C * scaleIndex s) S := by
  obtain ⟨u,gen⟩ := Parts.build (by exact Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^(C*s))) g
  have sm : (2^(C*s))^(C*(Nat.log 2 s+1))*2^(C*s) ≤ 2^(cost C*scaleIndex s) := by
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    unfold cost scaleIndex
    have p : C*s ≤ C*s*(Nat.log 2 s+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith [show 0 ≤ 9*C^2*s*(Nat.log 2 s+1) from Nat.zero_le _]
  have sd : 10*(C*s)*(C*(Nat.log 2 s+1)) ≤ cost C*scaleIndex s := by
    unfold cost scaleIndex
    rw [add_mul]
    exact le_trans (by ring_nf;exact le_rfl) (Nat.le_add_right _ _)
  obtain ⟨f,hi⟩ := pad_inputs u (2^(cost C*scaleIndex s)) (by rw [Fintype.card_fin]; exact sm)
  exact ⟨f,fun x hx => ((gen x hx).grow hi).pad sd⟩

def PartitionTable (A s k C : ℕ) : Prop :=
  ∀ (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H), T4.QE.Table J slice P.card → Actual plane J →
    ∀ U : Finset P, U.card ≤ 2*k → ∀ (w : Finset (Row P)) (c : P → Fin 3),
    (∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ regular t) →
    (2*k)^2 ≤ 1000000*2^s*w.card →
    ∃ (V : Finset P) (a : Finset (Row P)), V ⊆ U ∧ a ⊆ w ∧ V.Nonempty ∧
      (∀ t ∈ a, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V) ∧
      2^(A*(64*s)^4) ≤ V.card ∧ V.card^2 ≤ 2^(64*s)*a.card ∧
      Stages C s (V.image fun i => i.val)

def Partitioned : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧
    ∀ s : ℕ, 4 ≤ s → ∃ k : ℕ, 1000000*2^s ≤ k ∧
      k ≤ tower 2 (C * scaleIndex s) ∧ PartitionTable A s k C

theorem produce (div : Partitioned) : Generation := by
  intro A ha
  obtain ⟨C,hC,rows⟩ := div A ha
  have cb : C ≤ cost C := Nat.le_add_left _ _
  refine ⟨cost C,hC.trans cb,?_⟩
  intro s hs
  obtain ⟨k,lk,hk,work⟩ := rows s hs
  refine ⟨k,2^(cost C*scaleIndex s),cost C*scaleIndex s,lk,
    hk.trans (monotone_tower 2 (Nat.mul_le_mul_right _ cb)),le_rfl,le_rfl,?_⟩
  intro P H J table real U hu w c law dense
  obtain ⟨V,a,vu,aw,vn,mem,lo,many,st⟩ := work P H J table real U hu w c law dense
  obtain ⟨u,h⟩ := make st
  exact ⟨V,a,vu,aw,vn,mem,lo,many,u,fun i hi => h _ (Finset.mem_image_of_mem _ hi)⟩

theorem quantitative_partition (incidence : ChordPower) (motions : RootPrice 4) (div : Partitioned) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  quantitative_construction incidence motions (produce div)

#print axioms produce
#print axioms quantitative_partition
end Circle5

end
end
/- End of Partition5 -/

/- Start of StageBounds5 -/
section




/-! Verifying the three error and degree conditions before sampling. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

theorem exponent_stop (w : V → ℝ) {b : ℕ} {z : ℝ}
    (hn : z^12 ≤ (2:ℝ)^(2^b)) (hw : ∀ i, 0 ≤ w i)
    (floor : ∀ i, 1 ≤ z^12*w i) (v : V) :
    (1/2:ℝ)^(2^b) < scaled w v := by
  have lo := (floor v).trans (mul_le_mul_of_nonneg_right hn (hw v))
  have hi : 1 < (2:ℝ)^(2^b)*scaled w v := by
    unfold scaled unitWeight
    linarith
  rw [one_div, inv_pow,inv_lt_iff_one_lt_mul₀ (by positivity)]
  rwa [mul_comm]

theorem retained {a D z : ℝ} {w : V → ℝ}
    (nn : ∀ i, 0 ≤ w i) (floor : ∀ i, 1 ≤ z^12*w i)
    (dense : 4*(z^12)^2 ≤ D*a) (ge : 1 ≤ D)
    (S : Finset V) (low : ∀ v, v ∉ S → a*w v/4 ≤ E.degree v - risk E S v)
    (i : ↥(univ \ S)) : z^12 ≤ D * (induced E (univ \ S)).degree i := by
  rw [raised]
  have q := mul_le_mul_of_nonneg_right dense (nn i.val)
  have r := mul_le_mul_of_nonneg_left (floor i.val) (show 0 ≤ z^12 by positivity)
  have t := mul_le_mul_of_nonneg_left (low i.val (mem_sdiff.mp i.property).2)
    (show 0 ≤ D by linarith)
  linarith only [q,r,t]

theorem tag_loss {b : ℕ} (t : 1024 ≤ (2:ℝ)^b) (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (all : mass w univ ≤ 3) (S : Finset V) (small : mass w S < cut) :
    mass w (univ \ (univ \ S)) + (∑ i : ↥(univ \ S), w i.val) *
      (13 / ((2:ℝ)^b)^3) ≤ 1/(2*unitWeight) := by
  have eq : univ \ (univ \ S) = S := by ext i; simp
  have le : (∑ i : ↥(univ \ S), w i.val) ≤ 3 := by
    rw [Finset.sum_coe_sort]
    exact (mass_mono nn (subset_univ _)).trans all
  have h : ((1024:ℝ)^3) ≤ ((2:ℝ)^b)^3 := pow_le_pow_left₀ (by norm_num) t _
  have c : (∑ i : ↥(univ \ S), w i.val) * (13 / ((2:ℝ)^b)^3) ≤ 3*(13/1024^3) :=
    mul_le_mul le (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h)
      (by positivity) (by norm_num)
  rw [eq]
  unfold unitWeight
  unfold cut at small
  linarith only [small,c]
#print axioms retained
#print axioms tag_loss
variable {B C H j : ℕ} {a z : ℝ} {w : V → ℝ}
structure Numbers (a z : ℝ) (B H : ℕ) where
  D : ℝ
  b : ℕ
  k : ℕ
  big : 1024 ≤ (2:ℝ)^b
  hz : ((2:ℝ)^b)^4 ≤ z
  hn : z^12 ≤ (2:ℝ)^(2^b)
  hd : 1 ≤ D
  hdz : D ≤ z^2
  hm : D*((2:ℝ)^b)^4 ≤ (2:ℝ)^k
  dense : 4*(z^12)^2 ≤ D*a
  count : 2^b*2^k ≤ B
  latency : b ≤ H

structure Supply (p : V → Eu) (w : V → ℝ) (z : ℝ) (C B H j : ℕ) where
  Ω : Type
  [ofin : Fintype Ω]
  I : Finset V
  loss : mass w I ≤ cut/2
  tag : V → Ω
  child : Ω → Finset Eu
  long : ∀ v, v ∉ I → z^9 ≤ size tag (tag v)
  hits : ∀ v, v ∉ I → p v ∈ child (tag v)
  parts : ∀ i, Parts C B H j (child i)

attribute [instance] Supply.ofin
theorem assemble (phys : Wheels E p) (h : Tight E w a)
    (zp : 0 < z) (sz : (Fintype.card V:ℝ) = z^12)
    (atom : ∀ i, w i ≤ cut) (floor : ∀ i, 1 ≤ z^12*w i)
    (total : mass w univ ≤ 3)
    (nums : Numbers a z B H) (fam : Supply p w z C B H j) :
    Parts C B H (j+1) (univ.image p) := by
  obtain ⟨S,inc,small,low⟩ := h.trim atom fam.I fam.loss
  let R := univ \ S
  have left (v : ↥R) : v.val ∉ fam.I := fun hv => (mem_sdiff.mp v.property).2 (inc hv)
  let node : Stage B H := {
    V := V, Ω := fam.Ω, p := p, E := E, phys := phys, w := w, a := a, par := h,
    R := R, G := induced E R, inner := phys.restrict R,
    P := tagged fam.tag zp sz, tag := fun i => fam.tag i.val,
    z := z, D := nums.D, b := nums.b, k := nums.k,
    ht := le_trans (by norm_num : (2:ℝ) ≤ 1024) nums.big,
    hz := nums.hz, hn := nums.hn, hd := nums.hd, hdz := nums.hdz, hm := nums.hm,
    hdeg := retained h.nn floor nums.dense nums.hd S low,
    hp := fun i => tagged_floor fam.tag zp sz (fam.long i.val (left i)),
    hs := fun i => tagged_count fam.tag zp sz R (fam.tag i.val),
    loss := tag_loss nums.big w h.nn total S small,
    small := exponent_stop w nums.hn h.nn floor,
    count := nums.count, latency := nums.latency,
    child := fam.child, mem := fun i => fam.hits i.val (left i) }
  exact Parts.group node fam.parts
#print axioms assemble
end Circle5

end
end
/- End of StageBounds5 -/

/- Start of Dyadic5 -/
section


/-! Dyadic size and depth bounds for the partition construction. -/

namespace Circle5
open Bridge104 Rate104

private theorem dyadicExponent (A s l : ℕ) (hsl : s ≤ 2^l) :
    A*(64*s)^4+(s+20)*8+1 ≤ 2^(A+25+4*l) := by
  let d := A+24+4*l
  have hp : 1 ≤ (2:ℕ)^l := Nat.succ_le_of_lt (by positivity)
  have hquartic : A*(64*s)^4 ≤ 2^d := calc
    _ ≤ (2^A)*(64*2^l)^4 := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsl) 4)
    _ = 2^d := by
      rw [show (64:ℕ) = 2^6 by decide, ← pow_add, ← pow_mul, ← pow_add]
      congr 1
      dsimp [d]
      omega
  have hlinear : (s+20)*8+1 ≤ 2^d := calc
    _ ≤ 169*2^l := by omega
    _ ≤ (2^24)*2^l := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 2^d := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      dsimp [d]
      omega
  calc
    _ ≤ 2^d+2^d := by
      simpa only [Nat.add_assoc] using Nat.add_le_add hquartic hlinear
    _ = 2^(d+1) := by rw [pow_succ (2:ℕ) d, Nat.mul_two]
    _ = 2^(A+25+4*l) := by
      congr 1
      dsimp only [d]
      omega

private theorem dyadicCost (A s b : ℕ) (hs : 1 ≤ s) (hb : b ≤ (A+33)*s) :
    12*(6*(3*(s+20)+160*(8*b))+4*b+1000) ≤ (1000000*(A+64))*s := by
  have hwindow : s+20 ≤ 21*s := by omega
  have hdepth := Nat.add_le_add (Nat.mul_le_mul_left 3 hwindow)
    (Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left 8 hb))
  let D := 12*(6*(63+160*(8*(A+33)))+4*(A+33)+1000)
  have hD : D ≤ 1000000*(A+64) := by dsimp only [D]; omega
  calc
    _ ≤ 12*(6*(3*(21*s)+160*(8*((A+33)*s)))+4*((A+33)*s)+1000*s) :=
      Nat.mul_le_mul_left 12 (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left 6 hdepth) (Nat.mul_le_mul_left 4 hb))
        (Nat.le_mul_of_pos_right _ hs))
    _ = D*s := by dsimp only [D]; ring
    _ ≤ (1000000*(A+64))*s := Nat.mul_le_mul_right s hD

theorem dyadic (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 4 ≤ s → ∃ k b : ℕ,
      1000000*2^s ≤ k ∧ k ≤ tower 2 (C * scaleIndex s) ∧
      2^(A*(64*s)^4)*(2^(s+20))^8 ≤ 2*k ∧ 2*k ≤ 2^(2^b) ∧
      10 ≤ b ∧ 8*b ≤ C*(Nat.log 2 s+1) ∧
      12*(6*(3*(s+20)+160*(8*b))+4*b+1000) ≤ C*s := by
  let C := 1000000*(A+64)
  have hC : 1 ≤ C := ha.trans (by dsimp only [C]; omega)
  have hCl : 8*(A+29) ≤ C := by dsimp only [C]; omega
  have hCs : A+33 ≤ C := by dsimp only [C]; omega
  refine ⟨C, hC, ?_⟩
  intro s hs
  let l := Nat.log 2 s+1
  let b := A+25+4*l
  let e := A*(64*s)^4+(s+20)*8
  let k := 2^e
  have hpos : 1 ≤ s := by omega
  have hl : 1 ≤ l := Nat.succ_pos _
  have hl' : l ≤ 2*s := by
    have hlog : Nat.log 2 s ≤ s :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only [l]
    omega
  have hsl : s ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hb10 : 10 ≤ b := by dsimp only [b]; omega
  have hbl : b ≤ (A+29)*l := calc
    b ≤ (A+25)*l+4*l :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hl) _
    _ = (A+29)*l := by ring
  have hbs : b ≤ (A+33)*s := calc
    b ≤ (A+25)*s+4*(2*s) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos) (Nat.mul_le_mul_left 4 hl')
    _ = (A+33)*s := by ring
  have hsC : b ≤ C * scaleIndex s := calc
    b ≤ (A+33)*s := hbs
    _ ≤ C*s := Nat.mul_le_mul_right s hCs
    _ ≤ C*scaleIndex s := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hl)
  have hk : 2*k ≤ 2^(2^b) := by
    change 2*2^e ≤ 2^(2^b)
    rw [mul_comm 2, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (dyadicExponent A s l hsl)
  refine ⟨k, b, ?_, ?_, ?_, hk, hb10, ?_, ?_⟩
  · calc
      _ ≤ (2^20)*2^s := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ k := by
        change (2^20)*2^s ≤ 2^e
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [Nat.add_comm 20 s]
        exact (Nat.le_mul_of_pos_right (s+20) (by decide : 0 < 8)).trans (Nat.le_add_left _ _)
  · calc
      k ≤ 2*k := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 2^(2^b) := hk
      _ ≤ tower 2 (C * scaleIndex s) := by
        change 2^(2^b) ≤ 2^(2^(C * scaleIndex s))
        exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hsC)
  · rw [← pow_mul (2:ℕ) (s+20) 8, ← pow_add (2:ℕ) (A*(64*s)^4) ((s+20)*8)]
    change k ≤ 2*k
    exact Nat.le_mul_of_pos_left _ (by decide)
  · calc
      8*b ≤ (8*(A+29))*l := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ hbl
      _ ≤ C*l := Nat.mul_le_mul_right l hCl
  · exact dyadicCost A s b hpos hbs

#print axioms dyadic
end Circle5

end
/- End of Dyadic5 -/

/- Start of Level5 -/
section

/-! Exact integer recursion depth and padding. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

theorem Parts.pad {B C H j l : ℕ} {S : Finset Eu} (t : Parts C B H j S)
    (le : j ≤ l) : Parts C B H l S := by
  induction t generalizing l with
  | last small => exact .last small
  | group g _ ih =>
    cases l with
    | zero => omega
    | succ n => exact .group g (fun i => ih i (by omega))

def Height (N j : ℕ) : Prop := N^(11^j) ≤ 2^(12^j)

theorem high {N b : ℕ} (sz : N ≤ 2^(2^b)) : Height N (8*b) := by
  have ex : 2^b*11^(8*b) ≤ 12^(8*b) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_left sz _).trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) ex)

theorem lower {n N j : ℕ} (h : Height N (j+1)) (drop : n^12 ≤ N^11) : Height n j := by
  unfold Height at *
  apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) (Nat.zero_le _)
  rw [←pow_mul,←pow_mul,Nat.mul_comm (11^j),pow_mul]
  apply (Nat.pow_le_pow_left drop _).trans
  rw [←pow_mul,← pow_succ',←pow_succ]
  exact h

theorem choose_z (N : ℝ) (nn : 0 ≤ N) :
    ∃ z : ℝ, 0 ≤ z ∧ z^12 = N := by
  refine ⟨N ^ ((12:ℝ)⁻¹), Real.rpow_nonneg nn _,?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul nn]
  norm_num
#print axioms high
#print axioms lower
#print axioms choose_z
end Circle5

end
end
/- End of Level5 -/

/- Start of Octic5 -/
section


/-! Dyadic size and depth bounds for the partition construction. -/

namespace Diagonal5
open Bridge104 Rate104

private theorem dyadicExponent (A s l : ℕ) (hsl : s ≤ 2^l) :
    A*(64*s)^8+(s+20)*8+1 ≤ 2^(A+49+8*l) := by
  let d := A+48+8*l
  have hp : 1 ≤ (2:ℕ)^l := Nat.succ_le_of_lt (by positivity)
  have hoctic : A*(64*s)^8 ≤ 2^d := calc
    _ ≤ (2^A)*(64*2^l)^8 := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsl) 8)
    _ = 2^d := by
      rw [show (64:ℕ) = 2^6 by decide, ← pow_add, ← pow_mul, ← pow_add]
      congr 1
      dsimp [d]
      omega
  have hlinear : (s+20)*8+1 ≤ 2^d := calc
    _ ≤ 169*2^l := by omega
    _ ≤ (2^48)*2^l := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 2^d := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      dsimp [d]
      omega
  calc
    _ ≤ 2^d+2^d := by
      simpa only [Nat.add_assoc] using Nat.add_le_add hoctic hlinear
    _ = 2^(d+1) := by rw [pow_succ (2:ℕ) d, Nat.mul_two]
    _ = 2^(A+49+8*l) := by
      congr 1
      dsimp only [d]
      omega

private theorem dyadicCost (A s b : ℕ) (hs : 1 ≤ s) (hb : b ≤ (A+65)*s) :
    12*(6*(3*(s+20)+160*(8*b))+4*b+1000) ≤ (1000000*(A+128))*s := by
  have hwindow : s+20 ≤ 21*s := by omega
  have hdepth := Nat.add_le_add (Nat.mul_le_mul_left 3 hwindow)
    (Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left 8 hb))
  let D := 12*(6*(63+160*(8*(A+65)))+4*(A+65)+1000)
  have hD : D ≤ 1000000*(A+128) := by dsimp only [D]; omega
  calc
    _ ≤ 12*(6*(3*(21*s)+160*(8*((A+65)*s)))+4*((A+65)*s)+1000*s) :=
      Nat.mul_le_mul_left 12 (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left 6 hdepth) (Nat.mul_le_mul_left 4 hb))
        (Nat.le_mul_of_pos_right _ hs))
    _ = D*s := by dsimp only [D]; ring
    _ ≤ (1000000*(A+128))*s := Nat.mul_le_mul_right s hD

theorem dyadic8 (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 4 ≤ s → ∃ k b : ℕ,
      1000000*2^s ≤ k ∧ k ≤ tower 2 (C * scaleIndex s) ∧
      2^(A*(64*s)^8)*(2^(s+20))^8 ≤ 2*k ∧ 2*k ≤ 2^(2^b) ∧
      10 ≤ b ∧ 8*b ≤ C*(Nat.log 2 s+1) ∧
      12*(6*(3*(s+20)+160*(8*b))+4*b+1000) ≤ C*s := by
  let C := 1000000*(A+128)
  have hC : 1 ≤ C := ha.trans (by dsimp only [C]; omega)
  have hCl : 8*(A+57) ≤ C := by dsimp only [C]; omega
  have hCs : A+65 ≤ C := by dsimp only [C]; omega
  refine ⟨C, hC, ?_⟩
  intro s hs
  let l := Nat.log 2 s+1
  let b := A+49+8*l
  let e := A*(64*s)^8+(s+20)*8
  let k := 2^e
  have hpos : 1 ≤ s := by omega
  have hl : 1 ≤ l := Nat.succ_pos _
  have hl' : l ≤ 2*s := by
    have hlog : Nat.log 2 s ≤ s :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only [l]
    omega
  have hsl : s ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hb10 : 10 ≤ b := by dsimp only [b]; omega
  have hbl : b ≤ (A+57)*l := calc
    b ≤ (A+49)*l+8*l :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hl) _
    _ = (A+57)*l := by ring
  have hbs : b ≤ (A+65)*s := calc
    b ≤ (A+49)*s+8*(2*s) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos) (Nat.mul_le_mul_left 8 hl')
    _ = (A+65)*s := by ring
  have hsC : b ≤ C * scaleIndex s := calc
    b ≤ (A+65)*s := hbs
    _ ≤ C*s := Nat.mul_le_mul_right s hCs
    _ ≤ C*scaleIndex s := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hl)
  have hk : 2*k ≤ 2^(2^b) := by
    change 2*2^e ≤ 2^(2^b)
    rw [mul_comm 2, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (dyadicExponent A s l hsl)
  refine ⟨k, b, ?_, ?_, ?_, hk, hb10, ?_, ?_⟩
  · calc
      _ ≤ (2^20)*2^s := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ k := by
        change (2^20)*2^s ≤ 2^e
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide : 0 < 2)
        rw [Nat.add_comm 20 s]
        exact (Nat.le_mul_of_pos_right (s+20) (by decide : 0 < 8)).trans (Nat.le_add_left _ _)
  · calc
      k ≤ 2*k := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 2^(2^b) := hk
      _ ≤ tower 2 (C * scaleIndex s) := by
        change 2^(2^b) ≤ 2^(2^(C * scaleIndex s))
        exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hsC)
  · rw [← pow_mul (2:ℕ) (s+20) 8, ← pow_add (2:ℕ) (A*(64*s)^8) ((s+20)*8)]
    change k ≤ 2*k
    exact Nat.le_mul_of_pos_left _ (by decide)
  · calc
      8*b ≤ (8*(A+57))*l := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ hbl
      _ ≤ C*l := Nat.mul_le_mul_right l hCl
  · exact dyadicCost A s b hpos hbs

#print axioms dyadic8
end Diagonal5

end
/- End of Octic5 -/

/- Start of Choose5 -/
section

/-! Build classes without imposing disjointness on the larger children.
Only the covered tags need to partition the physical vertices. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V M : Type} [Fintype V] {E : Rows V} {p : V → Eu}

variable {B C H j : ℕ} {z : ℝ} {w : V → ℝ}
structure PartialClasses (p : V → Eu) (z : ℝ) (C B H j : ℕ) (I : Finset V) where
  Ω : Type
  [ofin : Fintype Ω]
  tag : V → Ω
  child : Ω → Finset Eu
  long : ∀ v, v ∉ I → ∃ A : Finset V, z^9 ≤ (A.card:ℝ) ∧ ∀ x ∈ A, x ∉ I ∧ tag x = tag v
  hits : ∀ v, v ∉ I → p v ∈ child (tag v)
  parts : ∀ i, Parts C B H j (child i)
attribute [instance] PartialClasses.ofin
variable {I A : Finset V} {S : Finset Eu}
theorem PartialClasses.extend (g : PartialClasses p z C B H j I)
    (sub : A ⊆ I) (many : z^9 ≤ (A.card:ℝ)) (seen : ∀ v ∈ A, p v ∈ S)
    (bld : Parts C B H j S) :
    Nonempty (PartialClasses p z C B H j (I \ A)) := by
  let tag := fun i => if i ∈ A then none else some (g.tag i)
  let child : Option g.Ω → Finset Eu := fun i => Option.elim i S g.child
  refine ⟨⟨Option g.Ω,tag,child,?_,?_,?_⟩⟩
  · intro v hv
    by_cases a : v ∈ A
    · exact ⟨A,many,fun x hx => ⟨fun k => (mem_sdiff.mp k).2 hx,by simp [tag,a,hx]⟩⟩
    have vout : v ∉ I := fun i => hv (mem_sdiff.mpr ⟨i,a⟩)
    obtain ⟨T,sz,eq⟩ := g.long v vout
    refine ⟨T,sz,?_⟩
    intro x hx
    obtain ⟨out,same⟩ := eq x hx
    have no : x ∉ A := fun ha => out (sub ha)
    exact ⟨fun e => out (mem_sdiff.mp e).1,by simp [tag,no,a,same]⟩
  · intro v hv
    by_cases a : v ∈ A
    · simpa [tag,child,a] using seen v a
    · have no : v ∉ I := fun i => hv (mem_sdiff.mpr ⟨i,a⟩)
      simpa [tag,child,a] using g.hits v no
  · intro i
    cases i with
    | none => exact bld
    | some i => exact g.parts i

def Draw (p : V → Eu) (w : V → ℝ) (z : ℝ) (C B H j : ℕ) : Prop :=
  ∀ I : Finset V, cut/2 < mass w I →
    ∃ (A : Finset V) (S : Finset Eu), A ⊆ I ∧ z^9 ≤ (A.card:ℝ) ∧
      (∀ v ∈ A, p v ∈ S) ∧ Parts C B H j S

theorem from_draw (pos : 0 < z) (ready : Draw p w z C B H j) :
    Nonempty (Supply p w z C B H j) := by
  let F := univ.filter fun I => Nonempty (PartialClasses p z C B H j I)
  have start : (univ : Finset V) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,⟨⟨Unit,fun _ => (),fun _ => ∅,?_,?_,?_⟩⟩⟩
    · simp
    · simp
    · exact fun _ => .last (by simp)
  obtain ⟨I,hi,best⟩ := exists_min_image F Finset.card ⟨_,start⟩
  obtain ⟨g⟩ := (mem_filter.mp hi).2
  have loss : mass w I ≤ cut/2 := by
    by_contra! high
    obtain ⟨A,S,sub,many,seen,bld⟩ := ready I high
    have k := best (I \ A) (mem_filter.mpr ⟨mem_univ _,g.extend sub many seen bld⟩)
    have ac : 0 < A.card := by exact_mod_cast (show 0 < (A.card:ℝ) from lt_of_lt_of_le (by positivity) many)
    rw [card_sdiff_of_subset sub] at k
    have le := card_le_card sub
    omega
  refine ⟨⟨g.Ω,I,loss,g.tag,g.child,?_,g.hits,g.parts⟩⟩
  intro i h
  obtain ⟨A,many,l⟩ := g.long i h
  exact many.trans (Nat.cast_le.mpr (card_le_card
    (fun x hx => mem_filter.mpr ⟨mem_univ _,(l x hx).2⟩)))
#print axioms from_draw
end Circle5

end
end
/- End of Choose5 -/

/- Start of SizesTree5 -/
section

/-! Uniform parameters at all internal nodes. R is the binary exponent
of the upper bound on D cubed. -/
namespace Circle5
def nodeLimit (R b : ℕ) : ℝ := 2^(6*R+4*b+1000)
theorem wall {z : ℝ} {R b : ℕ} (big : nodeLimit R b ≤ z)
    {e : ℕ} (le : e ≤ 6*R+4*b+1000) : (2:ℝ)^e ≤ z :=
  (pow_le_pow_right₀ (by norm_num) le).trans big

theorem numbers {R b D : ℕ} {N a z : ℝ} (eq : z^12 = N)
    (big : nodeLimit R b ≤ z) (ge : 10 ≤ b) (up : N ≤ (2:ℝ)^(2^b))
    (le : 12*(6*R+4*b+1000) ≤ D)
    (low : N^2 ≤ 9*2^R*a) (a0 : 0 ≤ a) : Nonempty (Numbers a z (2^D) D) := by
  have zp : 1 ≤ z := (show 1 ≤ nodeLimit R b by unfold nodeLimit; exact one_le_pow₀ (by norm_num)).trans big
  refine ⟨⟨2^(R+6),b,R+6+4*b,?_,?_,eq.le.trans up,one_le_pow₀ (by norm_num),?_,?_,?_,?_,by omega⟩⟩
  · exact (show (1024:ℝ)=2^10 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) ge)
  · rw [←pow_mul]; exact wall big (by omega)
  · exact (wall big (by omega : R+6 ≤ 6*R+4*b+1000)).trans (le_self_pow₀ zp (by decide))
  · rw [←pow_mul, Nat.mul_comm b 4, ← pow_add]
  · rw [eq,pow_add]
    have k : 0 ≤ (2:ℝ)^R*a := by positivity
    linarith only [k,low]
  · rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem margin {N a : ℝ} {R b : ℕ} (np : 0 < N)
    (big : nodeLimit R b ≤ N) (low : N^2 ≤ 9*2^R*a) : 2^32*N ≤ a := by
  have fee : (9:ℝ)*2^R*2^32 ≤ N := by
    calc
      _ ≤ (2:ℝ)^4*2^R*2^32 := by gcongr;norm_num
      _ ≤ _ := by rw [←pow_add,←pow_add];exact wall big (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (9:ℝ)*2^R by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right fee np.le).trans (by rw [←sq];exact low)
#print axioms numbers
#print axioms margin
end Circle5

end
/- End of SizesTree5 -/

/- Start of Cells5 -/
section

/-! One assigned center per row and one site per role. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5
open Plane
variable {V L : Type} [Fintype V] [Fintype L]
structure Frame (V L : Type) where
  col : V → Fin 3
  row : L → Fin 3 → V
  role : ∀ t i, col (row t i) = i
  latin : ∀ {t u : L} {i j : Fin 3}, i ≠ j → row t i = row u i → row t j = row u j → t = u
namespace Frame
variable (F : Frame V L)
structure Placement (p : V → Eu) where
  injective : Function.Injective p
  center : L → Eu
  distinct : Function.Injective center
  hit : ∀ t i, dist (p (F.row t i)) (center t) = 1
  off : ∀ t i j, i ≠ j → dist (p (F.row t i)) (p (F.row t j)) ^ 2 ≠ 4

def through (v : V) : Finset L := univ.filter fun t => F.row t (F.col v) = v
def legs (v : V) (t : L) : V × V := (F.row t (F.col v+1),F.row t (F.col v+2))
def onRow (v i j : V) (t : L) : Prop := t ∈ F.through v ∧ F.legs v t = (i,j)

theorem role_ne (i : Fin 3) : i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by decide +revert
theorem coords {v i j : V} {t : L} (h : F.onRow v i j t) :
    F.row t (F.col v) = v ∧ F.row t (F.col v+1) = i ∧ F.row t (F.col v+2) = j := by
  exact ⟨(mem_filter.mp h.1).2,congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩

theorem legs_inj (v : V) : Function.Injective (F.legs v) := by
  intro t u eq
  exact F.latin (role_ne (F.col v)).2.2 (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem front {v w i j : V} {t u : L} (g : F.onRow v i j t) (h : F.onRow w i j u) :
    v = w := by
  obtain ⟨a,b,c⟩ := F.coords g
  obtain ⟨d,e,f⟩ := F.coords h
  have l := (F.role t (F.col v+1)).symm.trans
    ((congrArg F.col (b.trans e.symm)).trans (F.role u (F.col w+1)))
  have eq : F.col v = F.col w := add_right_cancel l
  rw [eq] at a b c
  have same := F.latin (role_ne (F.col w)).2.2 (b.trans e.symm) (c.trans f.symm)
  rw [same] at a
  exact a.symm.trans d

def rows : Rows V where
  has v i j := decide (∃ t, F.onRow v i j t)
  ij := by
    intro v w i j a b
    obtain ⟨t,h⟩ := of_decide_eq_true a
    obtain ⟨u,g⟩ := of_decide_eq_true b
    exact F.front h g
  vi := by
    intro v i j l a b
    obtain ⟨t,h⟩ := of_decide_eq_true a
    obtain ⟨u,g⟩ := of_decide_eq_true b
    obtain ⟨x,y,z⟩ := F.coords h
    obtain ⟨x',y',z'⟩ := F.coords g
    have eq := F.latin (role_ne (F.col v)).1 (x.trans x'.symm) (y.trans y'.symm)
    rw [eq] at z
    exact z.symm.trans z'
  vj := by
    intro v i j k a b
    obtain ⟨t,h⟩ := of_decide_eq_true a
    obtain ⟨u,g⟩ := of_decide_eq_true b
    obtain ⟨x,y,z⟩ := F.coords h
    obtain ⟨x',y',z'⟩ := F.coords g
    have eq := F.latin (role_ne (F.col v)).2.1 (x.trans x'.symm) (z.trans z'.symm)
    rw [eq] at y
    exact y.symm.trans y'

#print axioms rows
#print axioms legs_inj
end Frame
end Circle5

end
end
/- End of Cells5 -/

/- Start of Width5 -/
section

/-! Use a band just below the tenth power of the twelfth root of N. -/
namespace Circle5
theorem band_width {R b : ℕ} {z : ℝ} {N Q : ℕ} {a : ℝ}
    (big : nodeLimit R b ≤ z) (eq : z^12 = N)
    (square : (N:ℝ)^2 ≤ 9*2^R*a) (hit : a ≤ 2^36*(Q:ℝ)) :
    ∃ K : ℕ, 0 < K ∧ K ≤ N ∧ z^10 ≤ 2*(K:ℝ) ∧ 2*(K:ℝ) ≤ z^11 ∧
      4096*N^2 ≤ K*Q := by
  let K := ⌊z^10⌋₊
  have two : 2 ≤ z := by simpa using (wall big (by omega : 1 ≤ 6*R+4*b+1000))
  have one : 1 ≤ z := by linarith
  have v : z ≤ z^10 := by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 10)
  have zt : 2 ≤ z^10 := two.trans v
  have k : (K:ℝ) ≤ z^10 := Nat.floor_le (by positivity)
  have half : z^10 ≤ 2*(K:ℝ) := by
    have x : z^10 < (K:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have pos : 0 < (K:ℝ) := by linarith
  have cap : (K:ℝ) ≤ N := k.trans ((pow_le_pow_right₀ one (by decide : 10 ≤ 12)).trans_eq eq)
  refine ⟨K, Nat.cast_pos.mp pos,Nat.cast_le.mp cap,half,?_,?_⟩
  · calc
      _ ≤ z*z^10 := mul_le_mul two k pos.le (by linarith)
      _ = _ := by ring
  · have g : 4096*(9:ℝ)*2^R*2^36 ≤ (K:ℝ) := by
      have huge := (wall big (by omega : R+54 ≤ 6*R+4*b+1000)).trans v
      rw [pow_add] at huge
      linarith only [half,huge,show (0:ℝ) ≤ 2^R by positivity]
    have pp := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) Q)
    have tt := mul_le_mul_of_nonneg_left hit (show (0:ℝ) ≤ 2^R by positivity)
    have last : 4096*(N:ℝ)^2 ≤ (K:ℝ)*Q := by linarith only [square,pp,tt]
    exact_mod_cast last
#print axioms band_width
end Circle5

end
/- End of Width5 -/

/- Start of ActiveCells5 -/
section

/-! All three roles are interpreted by the same physical centers.
A repeated center is ruled out by the input injectivity. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem event_iff (v i j : V) :
    F.rows.has v i j ↔ ∃ t, F.onRow v i j t := by simp [rows]
def wheels {p : V → Eu} (g : F.Placement p) : Wheels F.rows p := by
  let o (v : V) (a : V × V) := if h : ∃ t, F.onRow v a.1 a.2 t then g.center h.choose else 0
  have at_row (v : V) (a : V × V) (h : F.rows.has v a.1 a.2) :
      ∃ t, F.onRow v a.1 a.2 t ∧ o v a = g.center t := by
    have q := (F.event_iff _ _ _).mp h
    exact ⟨q.choose,q.choose_spec,by simp only [o,dif_pos q]⟩
  refine ⟨o,?_,?_⟩
  · intro v i j hit
    obtain ⟨t,h,e⟩ := at_row v (i,j) hit
    obtain ⟨a,b,c⟩ := F.coords h
    change F.row t (F.col v+1) = i at b
    change F.row t (F.col v+2) = j at c
    have ne : i ≠ j := by
      intro eq
      have d := congrArg F.col ((b.trans eq).trans c.symm)
      rw [F.role,F.role] at d
      exact (role_ne _).2.2 d
    have ok := g.off t _ _ (role_ne (F.col v)).2.2
    have hi := g.hit t (F.col v+1)
    have hj := g.hit t (F.col v+2)
    have hv := g.hit t (F.col v)
    rw [a] at hv
    rw [b] at hi ok
    rw [c] at hj ok
    rw [e]
    exact ⟨g.injective.ne ne,ok,hi,hj,hv⟩
  · intro v a ha b hb eq
    obtain ⟨t,h,c⟩ := at_row v a ha
    obtain ⟨u,k,d⟩ := at_row v b hb
    have same := g.distinct (c.symm.trans (eq.trans d))
    exact h.2.symm.trans ((congrArg (F.legs v) same).trans k.2)

theorem event_image (v : V) :
    incident F.rows v = (F.through v).image (F.legs v) := by
  ext x
  simp only [incident,mem_filter,mem_univ,true_and,event_iff,onRow,mem_image,Prod.mk.eta]

theorem degree_eq (v : V) : F.rows.degree v = ((F.through v).card:ℝ) := by
  rw [← incident_count,F.event_image,card_image_of_injective _ (F.legs_inj _)]
#print axioms wheels
#print axioms degree_eq
end Circle5.Frame

end
end
/- End of ActiveCells5 -/

/- Start of Normal5 -/
section

/-! Normalization at p=8/5. Exponents are cleared before counting. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def volume (S : Finset V) := univ.filter (fun t : L => ∀ i, F.row t i ∈ S)
def piece (S : Finset V) (i : Fin 3) := S.filter fun v => F.col v = i
def weight (w : V → ℝ) (S : Finset V) (i : Fin 3) := mass w (F.piece S i)
def prod (w : V → ℝ) (S : Finset V) :=
  F.weight w S 0 * F.weight w S 1 * F.weight w S 2

structure Regular (w : V → ℝ) : Prop where
  positive : 0 < Fintype.card L
  nn : ∀ i, 0 ≤ w i
  norm : ∀ i, F.weight w univ i = 1
  maximized : ∀ S, ((F.volume S).card:ℝ)^8 ≤ (Fintype.card L:ℝ)^8 * (F.prod w S)^5

theorem young (q : ℝ) (p : 0 ≤ q) : q^5 ≤ ((3+5*q)/8)^8 := by
  have eq : ((3+5*q)/8)^8-q^5 =
      (1-q)^2*(6561*q^0 + 100602*q^1 + 704943*q^2 + 3010284*q^3 + 8859375*q^4 + 2656250*q^5 + 390625*q^6)/8^8 := by ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

theorem singleton_cost (N q b : ℝ) (p : 0 ≤ q) (n : 0 ≤ N)
    (h : b^8 ≤ N^8*q^5) : (5/8)*N*(1-q) ≤ N - b := by
  have k : b ≤ N*((3+5*q)/8) := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_left (young _ p) (by positivity))
  linarith

omit [Fintype V] [Fintype L] in
theorem mass₃ (w : V → ℝ) (S : Finset V) :
    mass w S = F.weight w S 0 + F.weight w S 1 + F.weight w S 2 := by
  unfold weight piece mass
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  generalize F.col x = i
  fin_cases i <;> simp +decide
#print axioms singleton_cost
#print axioms mass₃
end Circle5.Frame

end
end
/- End of Normal5 -/

/- Start of PairRisk5 -/
section

/-! Each row in the risk sum has two different marked sites.
We tag it by the third role. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def twice (S : Finset V) (t : L) : Prop :=
  ∃ i j, i ≠ j ∧ F.row t i ∈ S ∧ F.row t j ∈ S

def bill (S : Finset V) (v : V) :=
  (F.through v).filter fun t => F.twice S t

theorem risk_paid (S : Finset V) (v : V) (hv : v ∈ S) :
    risk F.rows S v ≤ ((F.bill S v).card:ℝ) := by
  unfold risk
  rw [F.event_image]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (f := F.legs v))
  apply card_le_card
  intro x hx
  obtain ⟨mem,hit⟩ := mem_filter.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
  refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩
  have here : F.row t (F.col v) ∈ S := (mem_filter.mp ht).2.symm ▸ hv
  rcases hit with l|r
  · exact ⟨F.col v,F.col v+1,(role_ne _).1,here,l⟩
  · exact ⟨F.col v,F.col v+2,(role_ne _).2.1,here,r⟩

theorem row_count (t : L) :
    (univ.filter fun v => t ∈ F.through v).card ≤ 3 := by
  have sub : (univ.filter fun v => t ∈ F.through v) ⊆ univ.image (F.row t) :=
    fun v h => mem_image.mpr ⟨F.col v,mem_univ _,(mem_filter.mp (mem_filter.mp h).2).2⟩
  simpa using (card_le_card sub).trans card_image_le

theorem dual_risk (S : Finset V) :
    totalRisk F.rows S ≤ 3*((univ.filter (F.twice S)).card:ℝ) := by
  apply le_trans (sum_le_sum (fun v h => F.risk_paid S v h))
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  have cnt (v : V) : ((F.bill S v).card:ℝ) =
      ∑ t ∈ univ.filter (F.twice S), if t ∈ F.through v then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext t
    simp [bill,and_comm]
  simp_rw [cnt]
  rw [sum_comm]
  have eq (t : L) : (∑ v, if t ∈ F.through v then (1:ℝ) else 0) ≤ 3 := by
    rw [Finset.sum_boole]
    exact_mod_cast F.row_count t
  refine (sum_le_sum fun t _ => eq t).trans ?_
  simp [mul_comm]
#print axioms dual_risk
end Circle5.Frame

end
end
/- End of PairRisk5 -/

/- Start of PairPower5 -/
section

/-! Lift any two restricted roles to a three-role rectangle. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

variable {w : V → ℝ}
def lift (S : Finset V) (i : Fin 3) := S ∪ F.piece univ i
theorem piece_of_lift (h : F.Regular w) (S : Finset V) (i j : Fin 3) :
    F.weight w (F.lift S i) j = if i = j then 1 else F.weight w S j := by
  by_cases eq : i = j
  · subst i
    rw [if_pos rfl,← h.norm j]
    unfold weight
    have sub : F.piece (F.lift S j) j = F.piece univ j := by
      ext; simp [lift,piece] <;> tauto
    rw [sub]
  · rw [if_neg eq]
    have sub : F.piece (F.lift S i) j = F.piece S j := by
      ext x
      simp [lift,piece]
      by_cases e : F.col x = j
      · simp [e,Ne.symm eq]
      · simp [e]
    unfold weight; rw [sub]

theorem joint_limit (h : F.Regular w) (S : Finset V) (i : Fin 3) :
    ((F.volume (F.lift S i)).card:ℝ)^4 ≤ (Fintype.card L:ℝ)^4*(mass w S)^5 := by
  have gt (j : Fin 3) : 0 ≤ F.weight w S j := sum_nonneg fun _ _ => h.nn _
  have le (j : Fin 3) : F.weight w S j ≤ mass w S := mass_mono h.nn (filter_subset _ _)
  have p : 0 ≤ mass w S := sum_nonneg fun _ _ => h.nn _
  have cap (x y) : F.weight w S x * F.weight w S y ≤ mass w S ^ 2 := by
    rw [sq]; exact mul_le_mul (le _) (le _) (gt _) p
  have u : F.prod w (F.lift S i) ≤ mass w S ^ 2 := by
    simp only [prod,F.piece_of_lift h]
    fin_cases i <;> simp +decide <;> apply cap
  have q : 0 ≤ F.prod w (F.lift S i) := by
    have r (j : Fin 3) : 0 ≤ F.weight w (F.lift S i) j := sum_nonneg fun _ _ => h.nn _
    exact mul_nonneg (mul_nonneg (r _) (r _)) (r _)
  have a := (h.maximized (F.lift S i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q u 5) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
  rw [show (mass w S ^ 2)^5 = mass w S ^ 10 by ring] at a
  exact a
#print axioms joint_limit
end Circle5.Frame

end
end
/- End of PairPower5 -/

/- Start of Removed5 -/
section


/-! Apply the regularity inequality after removing one site. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

variable {w : V → ℝ}
theorem weight_delete (h : F.Regular w) (v : V) (i : Fin 3) :
    F.weight w (univ.erase v) i = if F.col v = i then 1 - w v else 1 := by
  have eq : F.piece (univ.erase v) i = (F.piece univ i).erase v := by
    ext; simp [piece]
  have r := h.norm i
  unfold weight mass at r ⊢
  rw [eq]
  split
  next y =>
    have m : v ∈ F.piece univ i := mem_filter.mpr ⟨mem_univ _,y⟩
    rw [sum_erase_eq_sub m, r]
  next n =>
    rw [erase_eq_of_notMem (by simp [piece,n]),r]

theorem remaining (v : V) :
    ((F.volume (univ.erase v)).card:ℝ) + F.rows.degree v = Fintype.card L := by
  have eq : F.volume (univ.erase v) = univ \ F.through v := by
    ext t
    simp only [volume,through,mem_filter,mem_erase,mem_univ,mem_sdiff,true_and,and_true]
    constructor
    · intro h
      exact h _
    · intro n i e
      have eq : i = F.col v := (F.role t i).symm.trans (congrArg F.col e)
      exact n (eq ▸ e)
  rw [F.degree_eq,eq,← Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

theorem degree_floor (h : F.Regular w) (v : V) :
    5/8*(Fintype.card L:ℝ)*w v ≤ F.rows.degree v := by
  have q : 0 ≤ 1 - w v := by
    have yes : 0 ≤ F.weight w (univ.erase v) (F.col v) := sum_nonneg fun i _ => h.nn _
    simpa [F.weight_delete h] using yes
  have eq : F.prod w (univ.erase v) = 1 - w v := by
    simp only [prod,F.weight_delete h]
    generalize F.col v = i
    fin_cases i <;> simp +decide
  have k := h.maximized (univ.erase v)
  rw [eq] at k
  have l := singleton_cost _ _ _ q (by positivity) k
  linarith [F.remaining v]
#print axioms degree_floor
end Circle5.Frame

end
end
/- End of Removed5 -/

/- Start of Tight5 -/
section



/-! The simultaneous small-set estimate and degree floor come from the
same extremal property. In particular they do not assume recovery. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

variable {w : V → ℝ}
theorem marked_pair (S : Finset V) :
    (univ.filter (F.twice S)).card ≤ ∑ i, (F.volume (F.lift S i)).card := by
  let A (i : Fin 3) := F.volume (F.lift S i)
  apply le_trans _ (show (univ.biUnion A).card ≤ ∑ i, (A i).card from card_biUnion_le)
  apply card_le_card
  intro t ht
  obtain ⟨i,j,ij,l,r⟩ := (mem_filter.mp ht).2
  have avail : ∃ k : Fin 3, ∀ q : Fin 3, q = i ∨ q = j ∨ q = k := by
    revert ij
    exact (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ q : Fin 3, q = i ∨ q = j ∨ q = k) i j
  obtain ⟨k,cov⟩ := avail
  refine mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro q
  rcases cov q with e|e|e
  · exact mem_union_left _ (e.symm ▸ l)
  · exact mem_union_left _ (e.symm ▸ r)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(F.role t q).trans e⟩)

theorem cap_risk (h : F.Regular w) (S : Finset V) :
    totalRisk F.rows S ^4 ≤ (9*(Fintype.card L:ℝ))^4*mass w S ^5 := by
  let N (i : Fin 3) := (F.volume (F.lift S i)).card
  obtain ⟨i,_,big⟩ := exists_max_image univ N univ_nonempty
  have b : (univ.filter (F.twice S)).card ≤ 3*N i := by
    apply (F.marked_pair S).trans
    change (∑ i, N i) ≤ _
    exact (sum_le_sum big).trans (by simp)
  have r : totalRisk F.rows S ≤ 9*(N i:ℝ) := by
    have c : ((univ.filter (F.twice S)).card:ℝ) ≤ 3*(N i:ℝ) := by exact_mod_cast b
    linarith [F.dual_risk S]
  have non : 0 ≤ totalRisk F.rows S := sum_nonneg fun _ _ => risk_nonneg _ _
  apply (pow_le_pow_left₀ non r 4).trans
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.joint_limit h S i) (by norm_num)

theorem tight (h : F.Regular w)
    (big : ∀ v, 32 ≤ 5*(Fintype.card L:ℝ)*w v) :
    Tight F.rows w (Fintype.card L) where
  pos := by exact_mod_cast h.positive
  nn := h.nn
  large v := by linarith [big v,F.degree_floor h v]
  floor := F.degree_floor h
  thin S _ := F.cap_risk h S
#print axioms tight
end Circle5.Frame

end
end
/- End of Tight5 -/

/- Start of ActualRows5 -/
section

/-! Interpret the original Latin table of the public problem as a frame.
The table remains ordered throughout. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
open Plane
variable {P : Finset ℝ²} {H : P → P → P → Prop} {w : Finset (Row P)}

def ord (t : Row P) (i : Fin 3) := ![t.1,t.2.1,t.2.2] i

theorem law_latin (J : Realization ℂ H) (tab : T4.QE.Table J slice P.card)
    (t u : Row P) (a : H t.1 t.2.1 t.2.2) (b : H u.1 u.2.1 u.2.2)
    {i j : Fin 3} (ne : i ≠ j) (k : ord t i = ord u i) (l : ord t j = ord u j) :
    t = u := by
  rcases t with ⟨x,y,z⟩
  rcases u with ⟨p,q,r⟩
  change H x y z at a
  change H p q r at b
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | skip
  all_goals simp [ord] at k l
  all_goals subst_vars
  all_goals first | rw [tab.lat.x a b] | rw [tab.lat.y a b] | rw [tab.lat.z a b]

def physicalRows (J : Realization ℂ H) (tab : T4.QE.Table J slice P.card)
    (c : P → Fin 3) (rows : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2) : Frame P ↥w where
  col := c
  row t := ord t.val
  role t i := by
    obtain ⟨a,b,d⟩ := (rows t t.property).1
    fin_cases i <;> simp [ord,a,b,d]
  latin := by
    intro t u i j ne k l
    exact Subtype.ext (law_latin J tab _ _ (rows _ t.property).2 (rows _ u.property).2 ne k l)

#print axioms physicalRows
end Circle5

end
end
/- End of ActualRows5 -/

/- Start of Diameter5 -/
section


/-! The third chord is a diameter only if the two tested lengths
have squares summing to four. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
open Plane
variable {P : Finset ℝ²} {H : P → P → P → Prop} {w : Finset (Row P)}

theorem diameter_eq (a b c o : Eu) (ha : dist a o = 1)
    (hb : dist b o = 1) (hc : dist c o = 1) (bad : dist b c ^ 2 = 4) :
    dist a b ^ 2 + dist a c ^ 2 = 4 := by
  have unit (p : Eu) (hp : dist p o = 1) : d2 p.ofLp o.ofLp = 1 := by
    rw [coord,hp,one_pow]
  have e := antipodal (a:=b.ofLp) (b:=c.ofLp) (o:=o.ofLp) ⟨unit b hb,unit c hc⟩
    (by rw [coord,bad])
  have x := unit a ha
  have y := unit b hb
  rw [← coord,← coord]
  simp only [d2,norm2,Pi.sub_apply,e] at x y ⊢
  linarith only [x,y]

theorem no_diam (t : Row P) (o : Eu) (r : regular t)
    (ha : dist t.1.val o = 1) (hb : dist t.2.1.val o = 1) (hc : dist t.2.2.val o = 1) :
    dist t.1.val t.2.1.val ^ 2 ≠ 4 ∧ dist t.1.val t.2.2.val ^ 2 ≠ 4 ∧
    dist t.2.1.val t.2.2.val ^ 2 ≠ 4 := by
  simp +decide [regular, Bridge104.shape] at r
  exact ⟨r.1,r.2.1,fun e => r.2.2 (diameter_eq _ _ _ o ha hb hc e)⟩
#print axioms no_diam
end Circle5

end
end
/- End of Diameter5 -/

/- Start of Restrict5 -/
section

/-! Physical restrictions keep the original labels and rows. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def keep (U : Finset V) (Q : Finset L) := Q ∩ F.volume U

def child (U : Finset V) (Q : Finset L) : Frame ↥U ↥(F.keep U Q) where
  col v := F.col v.val
  row t i := ⟨F.row t.val i,(mem_filter.mp (mem_inter.mp t.property).2).2 i⟩
  role t i := F.role t.val i
  latin := by
    intro t u i j neq a b
    exact Subtype.ext (F.latin neq (congrArg Subtype.val a) (congrArg Subtype.val b))

def placed {p : V → Eu} (x : F.Placement p) (U : Finset V) (Q : Finset L) :
    (F.child U Q).Placement (fun v => p v.val) where
  injective := x.injective.comp Subtype.val_injective
  center t := x.center t.val
  distinct := x.distinct.comp Subtype.val_injective
  hit t i := x.hit t.val i
  off t i j eq := x.off t.val i j eq

theorem keep_mono {S U : Finset V} {Q : Finset L} (su : S ⊆ U) :
    F.keep S Q ⊆ F.keep U Q := by
  intro t h
  have e := mem_inter.mp h
  exact mem_inter.mpr ⟨e.1,mem_filter.mpr ⟨mem_univ _,fun i => su ((mem_filter.mp e.2).2 i)⟩⟩

theorem child_piece (U : Finset V) (Q : Finset L) (S : Finset ↥U) (i : Fin 3) :
    ((F.child U Q).piece S i).card = (F.piece (S.image Subtype.val) i).card := by
  have eq : F.piece (S.image Subtype.val) i =
      ((F.child U Q).piece S i).image Subtype.val := by
    ext x
    simp only [piece,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,e⟩; exact ⟨a,⟨ha,e⟩,rfl⟩
    · rintro ⟨a,⟨ha,e⟩,rfl⟩; exact ⟨⟨a,ha,rfl⟩,e⟩
  rw [eq,card_image_of_injective _ Subtype.val_injective]

theorem child_vol (U : Finset V) (Q : Finset L) (S : Finset ↥U) :
    ((F.child U Q).volume S).card ≤ (F.keep (S.image Subtype.val) Q).card := by
  letI : DecidableEq ↥U := fun _ _ => Classical.propDecidable _
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro t h
  have g := (mem_filter.mp h).2
  refine mem_inter.mpr ⟨(mem_inter.mp t.property).1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact fun i => mem_image.mpr ⟨_,g i,rfl⟩
#print axioms placed
#print axioms child_piece
#print axioms child_vol
end Circle5.Frame

end
end
/- End of Restrict5 -/

/- Start of Placement5 -/
section


/-! A concrete physical frame on every eligible set of actual records. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
open Plane
variable {P : Finset ℝ²} {H : P → P → P → Prop} {w : Finset (Row P)}

theorem as_placed (J : Realization ℂ H) (tab : T4.QE.Table J slice P.card)
    (real : Actual plane J) (c : P → Fin 3)
    (rows : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2) (clean : ∀ t ∈ w, regular t) :
    Nonempty ((physicalRows J tab c rows).Placement (fun a => a.val)) := by
  obtain ⟨Y,sep,hits⟩ := Ball104.Physical.centers J real w (fun t ht => (rows t ht).2)
  refine ⟨⟨Subtype.val_injective,fun t => Y t.val,?_,?_,?_⟩⟩
  · intro a b eq
    exact Subtype.ext (sep a.property b.property eq)
  · intro t i
    obtain ⟨a,b,d⟩ := hits t t.property
    change dist (ord t.val i).val (Y t.val) = 1
    fin_cases i
    · exact a
    · exact b
    · exact d
  · intro t i j ne
    obtain ⟨a,b,d⟩ := hits t t.property
    obtain ⟨l,m,n⟩ := no_diam _ _ (clean t t.property) a b d
    change dist (ord t.val i).val (ord t.val j).val ^ 2 ≠ 4
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact l | exact m | exact n | (rw [dist_comm]; first | exact l | exact m | exact n)
#print axioms as_placed
end Circle5

end
end
/- End of Placement5 -/

/- Start of Population5 -/
section

/-! Role counts and canonical fractions. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def pop (U : Finset V) (i : Fin 3) : ℝ := (F.piece U i).card
def box (U : Finset V) := F.pop U 0 * F.pop U 1 * F.pop U 2
def per (v : V) : ℝ := 1/F.pop univ (F.col v)
def cnt (U : Finset V) (Q : Finset L) : ℝ := (F.keep U Q).card
def score (U : Finset V) (Q : Finset L) := (F.cnt U Q)^8/(F.box U)^5
def ratio (U : Finset V) (Q : Finset L) := (F.box U)^2/(F.cnt U Q)^3

theorem pop_pos {U : Finset V} {Q : Finset L} (p : (F.keep U Q).Nonempty) (i : Fin 3) :
    0 < F.pop U i := by
  obtain ⟨t,ht⟩ := p
  have sub := (mem_filter.mp (mem_inter.mp ht).2).2
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨F.row t i,mem_filter.mpr ⟨sub i,F.role t i⟩⟩)

theorem box_pos {U : Finset V} {Q : Finset L} (p : (F.keep U Q).Nonempty) :
    0 < F.box U := mul_pos (mul_pos (F.pop_pos p _) (F.pop_pos p _)) (F.pop_pos p _)

theorem fraction (U : Finset V) (i : Fin 3) :
    F.weight F.per U i = F.pop U i / F.pop univ i := by
  unfold weight mass
  have e : (∑ v ∈ F.piece U i, F.per v) = ∑ _v ∈ F.piece U i, 1/F.pop univ i := by
    apply sum_congr rfl
    intro v hv
    simp only [per,(mem_filter.mp hv).2]
  rw [e]
  simp [pop,div_eq_mul_inv]

theorem child_pop (U : Finset V) (Q : Finset L) (S : Finset ↥U) (i : Fin 3) :
    (F.child U Q).pop S i = F.pop (S.image Subtype.val) i := by
  rw [pop,pop,F.child_piece]

theorem child_norm (U : Finset V) (Q : Finset L) (i : Fin 3) :
    (F.child U Q).pop univ i = F.pop U i := by
  rw [F.child_pop]
  simp

theorem child_prod (U : Finset V) (Q : Finset L) (S : Finset ↥U) :
    (F.child U Q).prod (F.child U Q).per S = F.box (S.image Subtype.val) / F.box U := by
  simp only [prod,fraction,F.child_norm,F.child_pop,box,div_eq_mul_inv,mul_inv]
  ring
#print axioms child_prod
end Circle5.Frame

end
end
/- End of Population5 -/

/- Start of Maximal5 -/
section

/-! Maximizing the score makes the actual induced subtable regular.
All tested subsets have their original role denominators. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

variable {U : Finset V} {Q : Finset L}
theorem max_regular (live : (F.keep U Q).Nonempty)
    (best : ∀ S ⊆ U, F.score S Q ≤ F.score U Q) :
    (F.child U Q).Regular (F.child U Q).per := by
  refine ⟨by rw [Fintype.card_coe];exact card_pos.mpr live,?_,?_,?_⟩
  · intro i
    unfold per pop
    positivity
  · intro i
    rw [fraction, F.child_norm]
    exact div_self (F.pop_pos live i).ne'
  intro S
  rw [F.child_prod,Fintype.card_coe]
  let T := S.image Subtype.val
  have sub : T ⊆ U := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact v.property
  have h : (((F.child U Q).volume S).card:ℝ) ≤ F.cnt T Q := Nat.cast_le.mpr (F.child_vol U Q S)
  apply (pow_le_pow_left₀ (by positivity) h 8).trans
  have b := F.box_pos live
  by_cases ne : (F.keep T Q).Nonempty
  · have d := F.box_pos ne
    have e := best T sub
    rw [score,score,div_le_div_iff₀ (by positivity) (by positivity)] at e
    change F.cnt T Q ^ 8 ≤ F.cnt U Q ^ 8 * (F.box T / F.box U)^5
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact e
  · have zero : F.cnt T Q = 0 := by simp [cnt,not_nonempty_iff_eq_empty.mp ne]
    have nn : 0 ≤ F.box T := by unfold box pop; positivity
    change F.cnt T Q ^ 8 ≤ F.cnt U Q ^ 8 * (F.box T / F.box U)^5
    rw [zero,zero_pow (by decide : (8:ℕ) ≠ 0)]
    positivity
#print axioms max_regular
end Circle5.Frame

end
end
/- End of Maximal5 -/

/- Start of PairsMax5 -/
section

/-! Two sites in different roles determine the row. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem cnt_upper (U : Finset V) (Q : Finset L) {i j : Fin 3} (ne : i ≠ j) :
    F.cnt U Q ≤ F.pop U i * F.pop U j := by
  have h : (F.keep U Q).card ≤ ((F.piece U i) ×ˢ F.piece U j).card := by
    apply card_le_card_of_injOn (fun t => (F.row t i,F.row t j))
    · intro t ht
      have sub := (mem_filter.mp (mem_inter.mp ht).2).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨sub _,F.role _ _⟩,mem_filter.mpr ⟨sub _,F.role _ _⟩⟩
    · intro t ht u hu e
      exact F.latin ne (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [card_product] at h
  unfold cnt pop
  exact_mod_cast h

theorem ratio_one {U : Finset V} {Q : Finset L} (n : (F.keep U Q).Nonempty) :
    1 ≤ F.ratio U Q := by
  have p : 0 < F.cnt U Q := Nat.cast_pos.mpr (card_pos.mpr n)
  have u := F.cnt_upper U Q (by decide : (0:Fin 3) ≠ 1)
  have v := F.cnt_upper U Q (by decide : (1:Fin 3) ≠ 2)
  have w := F.cnt_upper U Q (by decide : (0:Fin 3) ≠ 2)
  rw [ratio,le_div_iff₀ (by positivity),one_mul]
  calc
    _ = F.cnt U Q * F.cnt U Q * F.cnt U Q := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul u v p.le (p.le.trans u)) w p.le
      (mul_nonneg (p.le.trans u) (p.le.trans v))
    _ = _ := by unfold box; ring

theorem role_sq {U : Finset V} {Q : Finset L} (n : (F.keep U Q).Nonempty) (i : Fin 3) :
    (F.pop U i)^2 ≤ F.ratio U Q*F.cnt U Q := by
  have p : 0 < F.cnt U Q := Nat.cast_pos.mpr (card_pos.mpr n)
  have u := F.cnt_upper U Q (by decide : (0:Fin 3) ≠ 1)
  have v := F.cnt_upper U Q (by decide : (1:Fin 3) ≠ 2)
  have w := F.cnt_upper U Q (by decide : (0:Fin 3) ≠ 2)
  have pp := F.pop_pos n i
  have cap : F.pop U i * F.cnt U Q ≤ F.box U := by
    have aux (j : Fin 3) := F.pop_pos n j
    fin_cases i
    · simpa [box,mul_assoc] using mul_le_mul_of_nonneg_left v (aux 0).le
    · simpa [box,mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left w (aux 1).le
    · simpa [box,mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_right u (aux 2).le
  have h := pow_le_pow_left₀ (mul_nonneg pp.le p.le) cap 2
  rw [ratio,show F.box U^2/F.cnt U Q^3*F.cnt U Q=F.box U^2/F.cnt U Q^2 by field_simp,
    le_div_iff₀ (by positivity),← mul_pow]
  exact h
#print axioms ratio_one
#print axioms role_sq
end Circle5.Frame

end
end
/- End of PairsMax5 -/

/- Start of Whole5 -/
section

/-! Integer rank labels in inverse proportion to the size of each role. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def copies (v : V) := ⌈(Fintype.card V:ℝ)*F.per v⌉₊

theorem per_pos (v : V) : 0 < F.per v := by
  have p : 0 < F.pop univ (F.col v) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  unfold per
  positivity
theorem copies_pos (v : V) : 0 < F.copies v := by
  have n : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact Nat.ceil_pos.mpr (mul_pos (by positivity) (F.per_pos v))

theorem copies_bill (i : Fin 3) (v : V) (hv : v ∈ F.piece univ i) :
    Fintype.card V ≤ (F.piece univ i).card * F.copies v := by
  have lower : (Fintype.card V:ℝ)*F.per v ≤ F.copies v := Nat.le_ceil _
  have p : 0 < F.pop univ i := Nat.cast_pos.mpr (card_pos.mpr ⟨v,hv⟩)
  rw [per,(mem_filter.mp hv).2,← mul_div_assoc,mul_one,div_le_iff₀ p,mul_comm] at lower
  unfold pop at lower
  exact_mod_cast lower

theorem per_total (h : F.Regular F.per) : mass F.per univ = 3 := by
  rw [F.mass₃,h.norm,h.norm,h.norm];norm_num

theorem copies_small (h : F.Regular F.per) : ∑ v, F.copies v ≤ 4*Fintype.card V := by
  have eq : (∑ v, F.per v) = 3 := F.per_total h
  have p (v : V) : (F.copies v:ℝ) ≤ (Fintype.card V:ℝ)*F.per v + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (F.per_pos v).le)).le
  have sum := sum_le_sum (s:=univ) fun i _ => p i
  rw [sum_add_distrib,←mul_sum,eq] at sum
  have e : (∑ v, (F.copies v:ℝ)) ≤ 4*(Fintype.card V:ℝ) := by
    simp only [sum_const,card_univ,nsmul_eq_mul] at sum
    linarith
  exact_mod_cast e
#print axioms copies_bill
#print axioms copies_small
end Circle5.Frame

end
end
/- End of Whole5 -/

/- Start of Regularize5 -/
section



/-! The regularization step retains many rows, preserves all physical
placements by restriction, and does not increase the density ratio. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem regularize (U : Finset V) (Q : Finset L) (live : (F.keep U Q).Nonempty) :
    ∃ S ⊆ U, (F.keep S Q).Nonempty ∧ (F.child S Q).Regular (F.child S Q).per ∧
      F.ratio S Q ≤ F.ratio U Q ∧ F.cnt U Q ≤ F.cnt S Q*(F.ratio U Q)^5 := by
  obtain ⟨S,mem,best⟩ := exists_max_image U.powerset (fun S => F.score S Q) (powerset_nonempty _)
  have sub := mem_powerset.mp mem
  have low : 0 < F.cnt U Q := Nat.cast_pos.mpr (card_pos.mpr live)
  have hi := F.box_pos live
  have win := best U (mem_powerset.mpr (Subset.refl U))
  have pos : 0 < F.score S Q := lt_of_lt_of_le (by unfold score; positivity) win
  have slive : (F.keep S Q).Nonempty := by
    by_contra neg
    simp [score,cnt,not_nonempty_iff_eq_empty.mp neg] at pos
  have reg := F.max_regular slive (fun T ts => best T (mem_powerset.mpr (ts.trans sub)))
  have row : 0 < F.cnt S Q := Nat.cast_pos.mpr (card_pos.mpr slive)
  have le : F.cnt S Q ≤ F.cnt U Q := Nat.cast_le.mpr (card_le_card (F.keep_mono sub))
  exact ⟨S,sub,slive,reg,extremal_cost _ _ _ _ low hi row (F.box_pos slive) le win
    (F.ratio_one slive)⟩

theorem trio (U : Finset V) : (U.card:ℝ) = F.pop U 0 + F.pop U 1 + F.pop U 2 := by
  simpa [weight,mass,pop] using F.mass₃ (fun _ => 1) U

theorem size_square {U : Finset V} {Q : Finset L} (live : (F.keep U Q).Nonempty) :
    (U.card:ℝ)^2 ≤ 9 * F.ratio U Q * F.cnt U Q := by
  rw [F.trio]
  nlinarith only [F.role_sq live 0,F.role_sq live 1,F.role_sq live 2,
    sq_nonneg (F.pop U 0-F.pop U 1),sq_nonneg (F.pop U 1-F.pop U 2),
    sq_nonneg (F.pop U 2-F.pop U 0)]
#print axioms regularize
#print axioms size_square
end Circle5.Frame

end
end
/- End of Regularize5 -/

/- Start of Descend5 -/
section


/-! Original and restricted size and density data. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

@[simp] theorem all_used : F.keep univ univ = univ := by ext; simp [keep,volume]
@[simp] theorem cnt_all : F.cnt univ univ = Fintype.card L := by simp [cnt]
@[simp] theorem ratio_sub (S : Finset V) (Q : Finset L) :
    (F.child S Q).ratio univ univ = F.ratio S Q := by
  rw [ratio,cnt_all,Fintype.card_coe,box,F.child_norm,F.child_norm,F.child_norm]
  rfl

theorem positions (p : V → Eu) (S : Finset V) :
    (univ.image (fun i : ↥S => p i.val)) = S.image p := by
  ext x
  simp

theorem full (reg : F.Regular F.per) : (F.keep univ univ).Nonempty := by
  rw [F.all_used]
  exact card_pos.mp (by simpa using reg.positive)
theorem whole_sq {R : ℕ} (reg : F.Regular F.per)
    (price : F.ratio univ univ ≤ 2^R) :
    (Fintype.card V:ℝ)^2 ≤ 9*2^R*Fintype.card L := by
  have q := F.size_square (F.full reg)
  rw [card_univ,F.cnt_all] at q
  exact q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left price (by norm_num)) (by positivity))

theorem pop_limit (U : Finset V) (i : Fin 3) :
    F.pop U i ≤ U.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem coverage (i : Fin 3) :
    (Fintype.card L:ℝ) ≤ F.pop univ i * Fintype.card V := by
  have h := F.cnt_upper univ univ (role_ne i).1
  rw [F.cnt_all] at h
  have x := F.pop_limit univ (i+1)
  rw [card_univ] at x
  exact h.trans (mul_le_mul_of_nonneg_left x (by unfold pop; positivity))

theorem per_one (i : V) : 1 ≤ (Fintype.card V:ℝ)*F.per i := by
  have x := F.pop_limit univ (F.col i)
  have p : 0 < F.pop univ (F.col i) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  rw [card_univ] at x
  rw [per,←mul_div_assoc,mul_one,le_div_iff₀ p,one_mul]
  exact x
#print axioms ratio_sub
#print axioms whole_sq
#print axioms per_one
theorem parent_budget (h : F.Regular F.per) (pay : 2^32*(Fintype.card V:ℝ) ≤ Fintype.card L)
    (np : 0 < (Fintype.card V:ℝ)) :
    (∀ i, F.per i ≤ cut) ∧ Tight F.rows F.per (Fintype.card L) := by
  have floor (i : V) : 2^32 ≤ F.pop univ (F.col i) := by
    apply le_of_mul_le_mul_right _ np
    exact pay.trans (F.coverage _)
  refine ⟨?_,F.tight h ?_⟩
  · intro i
    exact one_div_le_one_div_of_le (by norm_num) (floor i)
  intro v
  have p := F.per_pos v
  have a := mul_le_mul_of_nonneg_right pay p.le
  have e := F.per_one v
  linarith only [a,e]

#print axioms parent_budget
end Circle5.Frame

end
end
/- End of Descend5 -/

/- Start of Marked5 -/
section

/-! A single marked set suffices, even when it meets several roles.
One row is charged at most three times, once at each site. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

def met (I : Finset V) := univ.filter fun t : L => ∃ i, F.row t i ∈ I
theorem met_lower (r : F.Regular F.per) (I : Finset V) :
    5/8*(Fintype.card L:ℝ)*mass F.per I ≤ 3*((F.met I).card:ℝ) := by
  unfold mass
  rw [mul_sum]
  apply le_trans (sum_le_sum fun i _ => F.degree_floor r i)
  have eq (v : V) (hv : v ∈ I) :
      F.rows.degree v = ∑ t ∈ F.met I, if t ∈ F.through v then (1:ℝ) else 0 := by
    rw [F.degree_eq,Finset.sum_boole]
    have p : (F.met I).filter (fun t => t ∈ F.through v) = F.through v := by
      ext t
      rw [mem_filter]
      refine ⟨And.right,fun e => ⟨?_,e⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,F.col v,by rwa [(mem_filter.mp e).2]⟩
    rw [p]
  rw [sum_congr rfl eq,sum_comm]
  have one (t : L) : (∑ v ∈ I, if t ∈ F.through v then (1:ℝ) else 0) ≤ 3 := by
    rw [Finset.sum_boole]
    have le : (I.filter fun v => t ∈ F.through v) ⊆ (univ.filter fun v => t ∈ F.through v) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact_mod_cast (card_le_card le).trans (F.row_count t)
  exact (sum_le_sum fun t _ => one t).trans (by simp [mul_comm])

theorem met_upper {S I : Finset V} {Q : Finset L} (sub : Q ⊆ F.met I) :
    (F.keep S Q).card ≤ (I ∩ S).card * S.card := by
  have get (t : L) (ht : t ∈ F.keep S Q) :
      ∃ i, F.row t i ∈ I := (mem_filter.mp (sub (mem_inter.mp ht).1)).2
  let d (t : ↥(F.keep S Q)) := (get _ t.property).choose
  let f (t : ↥(F.keep S Q)) := (F.row t.val (d t), F.row t.val (d t+1))
  have ok (t : ↥(F.keep S Q)) : f t ∈ (I ∩ S) ×ˢ S := by
    have inS := (mem_filter.mp (mem_inter.mp t.property).2).2
    exact mem_product.mpr ⟨mem_inter.mpr ⟨(get _ t.property).choose_spec,inS _⟩,inS _⟩
  have inj : Function.Injective f := by
    intro t u eq
    have e : F.row t.val (d t) = F.row u.val (d u) := congrArg Prod.fst eq
    have q : F.row t.val (d t+1) = F.row u.val (d u+1) := congrArg Prod.snd eq
    have he : d t = d u := by simpa only [F.role] using congrArg F.col e
    rw [he] at e q
    exact Subtype.ext (F.latin (role_ne _).1 e q)
  have h := card_le_card_of_injOn (s:=univ) f (fun t _ => ok t) inj.injOn
  simpa using h
#print axioms met_lower
#print axioms met_upper
end Circle5.Frame

end
end
/- End of Marked5 -/

/- Start of SitesSweep5 -/
section


/-! Reindex the public geometric two-intersection lemma on an arbitrary
finite list of distinct points, preserving ordinary Euclidean distance. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)
open Erdos104.Sweep UnitCircleNetwork.T4.QE.Concrete
theorem pair_rule {p : V → Eu} (inj : Function.Injective p) :
    Pairs (realPos ∘ p) := by
  let P := univ.image p
  let f : V → ↥P := fun x => ⟨p x,mem_image_of_mem _ (mem_univ _)⟩
  intro i j ne
  exact realPairs (P:=P) (f i) (f j) (fun e => ne (inj (congrArg Subtype.val e)))

theorem on_pair (a c : Eu) (hit : dist a c = 1) : unitAt (realPos a) (realPos c) := by
  rw [← is_unit,embedded,embedded,on_iff]
  exact hit

theorem inj_positions : Function.Injective realPos := by
  intro x y eq
  exact plane_injective (congrArg embed eq)

theorem seen {p : V → Eu} (h : F.Placement p) (t : L) :
    ∃ x y, x ≠ y ∧ unitAt (realPos (p x)) (realPos (h.center t)) ∧
      unitAt (realPos (p y)) (realPos (h.center t)) := by
  have n : F.row t 0 ≠ F.row t 1 := by
    intro eq
    have a := congrArg F.col eq
    rw [F.role,F.role] at a
    exact (by decide : (0:Fin 3) ≠ 1) a
  exact ⟨_,_,n,on_pair _ _ (h.hit t 0),on_pair _ _ (h.hit t 1)⟩
#print axioms pair_rule
#print axioms seen
end Circle5.Frame

end
end
/- End of SitesSweep5 -/

/- Start of RootCost5 -/
section

/-! Uniform numerical costs at the initial table. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem box_card (U : Finset V) : F.box U ≤ (U.card:ℝ)^3 := by
  have p (i : Fin 3) : 0 ≤ F.pop U i := by unfold pop; positivity
  have l := F.pop_limit U
  rw [box, pow_succ,sq]
  exact mul_le_mul (mul_le_mul (l _) (l _) (p _) (by positivity)) (l _) (p _) (by positivity)

theorem ratio_root (U : Finset V) {Q : Finset L} {s : ℕ} (live : (F.keep U Q).Nonempty)
    (dense : (U.card:ℝ)^2 ≤ (2:ℝ)^(s+20)*F.cnt U Q) :
    F.ratio U Q ≤ 2^(3*(s+20)) := by
  have p : 0 < F.cnt U Q := Nat.cast_pos.mpr (card_pos.mpr live)
  have g : 0 < F.box U := F.box_pos live
  rw [ratio, div_le_iff₀ (by positivity), Nat.mul_comm 3, pow_mul, ← mul_pow]
  exact (pow_le_pow_left₀ g.le (F.box_card U) 2).trans
    ((show ((U.card:ℝ)^3)^2=((U.card:ℝ)^2)^3 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) dense 3))

theorem row_cap (U : Finset V) (Q : Finset L) :
    F.cnt U Q ≤ (U.card:ℝ)^2 := by
  rw [sq]
  apply (F.cnt_upper U Q (by decide : (0:Fin 3) ≠ 1)).trans
  exact mul_le_mul (F.pop_limit _ _) (F.pop_limit _ _) (by unfold pop; positivity) (by positivity)

theorem retained_size {X M m a d n : ℝ} (np : 0 ≤ n) (xp : 0 < X)
    (start : M*X^8 ≤ m) (dense : m^2 ≤ X*a)
    (rows : a ≤ d*(X^3)^5) (cap : d ≤ n^2) : M ≤ n := by
  have g : m^2 ≤ (n*X^8)^2 := by
    calc
      _ ≤ X * (n^2*(X^3)^5) := dense.trans
        (mul_le_mul_of_nonneg_left (rows.trans
          (mul_le_mul_of_nonneg_right cap (by positivity))) xp.le)
      _ = _ := by ring
  have e := le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) g
  exact le_of_mul_le_mul_right (start.trans e) (by positivity)
#print axioms ratio_root
#print axioms retained_size
end Circle5.Frame

end
end
/- End of RootCost5 -/

/- Start of ChildSweep5 -/
section


/-! Arbitrary deletions of original physical rows are allowed. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)
open Erdos104.Sweep
theorem weighted_child {p : V → Eu} (g : F.Placement p)
    (reg : F.Regular F.per) (Q : Finset L) (k : ℕ)
    (many : 4096 * (Fintype.card V)^2 ≤ k*Q.card) (hk : 0 < k) (hi : k ≤ Fintype.card V) :
    ∃ (U : Finset V) (T : Finset L), T ⊆ Q ∧
      k^2*Q.card ≤ 4352*(Fintype.card V)^2*T.card ∧
      (∀ i, (Fintype.card V:ℝ)*F.pop U i ≤ F.pop univ i*(2*k)) ∧
      F.keep U T = T := by
  let N := Fintype.card V
  let n := ∑ i, F.copies i
  have up : n ≤ 4*N := F.copies_small reg
  have low : N ≤ n := by
    have h : (∑ _i : V, (1:ℕ)) ≤ n := sum_le_sum fun i _ => F.copies_pos i
    simpa using h
  have plenty : 256*n^2 ≤ k*Q.card :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2)).trans
      ((show 256*(4*N)^2 = 4096*N^2 by ring).le.trans many)
  have e : Q.card ≤ n^2 := by
    have len : Q.card ≤ (univ : Finset (V×V)).card := by
      apply card_le_card_of_injOn (fun t => (F.row t 0,F.row t 1)) (fun _ _ => mem_univ _)
      intro t _ s _ he
      exact F.latin (by decide : (0:Fin 3) ≠ 1) (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [card_univ,Fintype.card_prod] at len
    rw [sq]
    exact len.trans (Nat.mul_le_mul low low)
  obtain ⟨T,sub,fee,U,mass,every⟩ := Copies.block (realPos ∘ p) (pair_rule g.injective)
    F.copies F.copies_pos Q (realPos ∘ g.center)
    (inj_positions.comp g.distinct).injOn (fun t _ => F.seen g t)
    rfl up e plenty hk (hi.trans low)
  refine ⟨U,T,sub,fee,?_,?_⟩
  · intro i
    have bill := mass _ (F.copies_bill i)
    have eq : U ∩ F.piece univ i = F.piece U i := by ext; simp [piece]
    rw [eq] at bill
    unfold pop
    exact_mod_cast bill
  · apply inter_eq_left.mpr
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,fun i => every t ht _ (on_pair _ _ (g.hit t i))⟩
#print axioms weighted_child
end Circle5.Frame

end
end
/- End of ChildSweep5 -/

/- Start of RootGroup5 -/
section

/-! Exact thresholds for the initial induced group. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem initial {A s k : ℕ} (hs : 4 ≤ s)
    (min : 2^(A*(64*s)^4)*(2^(s+20))^8 ≤ 2*k)
    (U : Finset V) (small : U.card ≤ 2*k)
    (inside : F.keep U univ = univ) (dense : (2*k)^2 ≤ 1000000*2^s*Fintype.card L) :
    ∃ S ⊆ U, S.Nonempty ∧ 2^(A*(64*s)^4) ≤ S.card ∧
      S.card^2 ≤ 2^(64*s)*(F.keep S univ).card ∧
      (F.child S univ).Regular (F.child S univ).per ∧
      F.ratio S univ ≤ 2^(3*(s+20)) := by
  have pk : 0 < 2*k := lt_of_lt_of_le (by positivity) min
  have pl : 0 < Fintype.card L := Nat.pos_of_mul_pos_left ((Nat.pow_pos pk).trans_le dense)
  have live : (F.keep U univ).Nonempty := by rw [inside]; exact card_pos.mp (by simpa)
  have d : (2*(k:ℝ))^2 ≤ 2^(s+20)*F.cnt U univ := by
    rw [cnt,inside,card_univ]
    have eq : 1000000*2^s ≤ (2:ℕ)^(s+20) := by
      rw [pow_add,Nat.mul_comm 1000000]; exact Nat.mul_le_mul_left _ (by decide)
    exact_mod_cast dense.trans (Nat.mul_le_mul_right _ eq)
  have sc : (U.card:ℝ) ≤ 2*k := by exact_mod_cast small
  have price := F.ratio_root U live ((pow_le_pow_left₀ (by positivity) sc 2).trans d)
  obtain ⟨S,sub,n,reg,cost,rows⟩ := F.regularize U univ live
  have tag := cost.trans price
  have low : 2^(A*(64*s)^4) ≤ S.card := by
    have m : (2:ℝ)^(A*(64*s)^4)*(2^(s+20))^8 ≤ 2*k := by exact_mod_cast min
    rw [Nat.mul_comm 3, pow_mul] at price
    have nn : 0 ≤ F.ratio U univ := (by norm_num : (0:ℝ) ≤ 1).trans (F.ratio_one live)
    have a := rows.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn price 5)
      (by unfold cnt; positivity))
    have b := retained_size (Nat.cast_nonneg S.card) (by positivity) m d a (F.row_cap S univ)
    exact_mod_cast b
  refine ⟨S,sub,card_pos.mp (lt_of_lt_of_le (by positivity) low),low,?_,reg,tag⟩
  have cap : 9*F.ratio S univ ≤ 2^(64*s) := by
    calc
      _ ≤ (2:ℝ)^4*2^(3*(s+20)) := mul_le_mul (by norm_num) tag
        ((by norm_num : (0:ℝ) ≤ 1).trans (F.ratio_one n)) (by norm_num)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := (F.size_square n).trans (mul_le_mul_of_nonneg_right cap (by unfold cnt; positivity))
  unfold cnt at h
  exact_mod_cast h
#print axioms initial
end Circle5.Frame

end
end
/- End of RootGroup5 -/

/- Start of CutMarked5 -/
section


/-! Cost of choosing a single marked child with unequal part sizes. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem hit_lower (reg : F.Regular F.per) (I : Finset V) (fee : cut/2 < mass F.per I) :
    (Fintype.card L : ℝ) ≤ 2^36*((F.met I).card:ℝ) := by
  have h := mul_le_mul_of_nonneg_left fee.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card L))
  unfold cut at h
  linarith only [h,F.met_lower reg I, Nat.cast_nonneg (α:=ℝ) (F.met I).card]

theorem span_limit {K : ℕ} {U : Finset V} (pos : 0 < Fintype.card V)
    (law : ∀ i, (Fintype.card V:ℝ)*F.pop U i ≤ F.pop univ i*(2*K)) :
    U.card ≤ 2*K ∧ (Fintype.card V:ℝ)^3 * F.box U ≤ (2*(K:ℝ))^3 * F.box univ := by
  have l (i) : 0 ≤ (Fintype.card V:ℝ) * F.pop U i := by unfold pop; positivity
  have r (i) := (l i).trans (law i)
  constructor
  · have h : (U.card:ℝ) ≤ 2*K := by
      apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0 < (Fintype.card V:ℝ))
      have t := F.trio univ
      rw [card_univ] at t
      rw [F.trio U]
      linarith only [law 0,law 1,law 2,congrArg (fun a : ℝ => a*(2*K)) t]
    exact_mod_cast h
  · have t := mul_le_mul (mul_le_mul (law 0) (law 1) (l 1) (r 0)) (law 2) (l 2)
      (mul_nonneg (r 0) (r 1))
    unfold box
    linarith only [t]

theorem group_cost {K Q T N : ℕ} {a : ℝ} (l : a ≤ 2^36*(Q:ℝ))
    (lower : K^2*Q ≤ 4352*N^2*T) :
    (K:ℝ)^2*a ≤ 2^50*(N:ℝ)^2*(T:ℝ) := by
  have e : (K:ℝ)^2*Q ≤ 4352*(N:ℝ)^2*T := by exact_mod_cast lower
  have h := mul_le_mul_of_nonneg_left l (sq_nonneg (K:ℝ))
  have g : 0 ≤ (N:ℝ)^2*T := by positivity
  linarith only [e,h,g]
#print axioms hit_lower
#print axioms span_limit
#print axioms group_cost
end Circle5.Frame

end
end
/- End of CutMarked5 -/

/- Start of Award5 -/
section



/-! A quantitative marked family before maximizing within the group. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem award {p : V → Eu} (g : F.Placement p) (reg : F.Regular F.per)
    {R b : ℕ} {z : ℝ} (big : nodeLimit R b ≤ z) (eq : z^12 = Fintype.card V)
    (price : F.ratio univ univ ≤ 2^R) (I : Finset V) (fee : cut/2 < mass F.per I) :
    ∃ (K : ℕ) (U : Finset V) (T : Finset L),
      0 < K ∧ z^10 ≤ 2*(K:ℝ) ∧ 2*(K:ℝ) ≤ z^11 ∧ U.card ≤ 2*K ∧
      T ⊆ F.met I ∧ (F.keep U T).Nonempty ∧
      (K:ℝ)^2*Fintype.card L ≤ 2^50*(Fintype.card V:ℝ)^2*F.cnt U T ∧
      (Fintype.card V:ℝ)^3 * F.box U ≤ (2*(K:ℝ))^3 * F.box univ := by
  have hit := F.hit_lower reg I fee
  have sq := F.whole_sq reg price
  obtain ⟨K,k,le,lo,hi,many⟩ := band_width big eq sq hit
  obtain ⟨U,T,sub,sz,inrole,all⟩ := F.weighted_child g reg (F.met I) K many k le
  obtain ⟨small,cap⟩ := F.span_limit (k.trans_le le) inrole
  have cost := group_cost hit sz
  have p : 0 < (Fintype.card L:ℝ) := by exact_mod_cast reg.positive
  have live : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at cost
    exact (not_le.mpr (by positivity)) cost
  refine ⟨K,U,T,k,lo,hi,small,sub,by rwa [all],?_,cap⟩
  rw [cnt,all]
  exact cost
#print axioms award
end Circle5.Frame

end
end
/- End of Award5 -/

/- Start of TakeChild5 -/
section


/-! Uniform subtable for an arbitrary previously uncovered set. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

theorem take_child {p : V → Eu} (g : F.Placement p) (reg : F.Regular F.per)
    {R b : ℕ} {z : ℝ} (big : nodeLimit R b ≤ z) (eq : z^12 = Fintype.card V)
    (price : F.ratio univ univ ≤ 2^R) (I : Finset V) (fee : cut/2 < mass F.per I) :
    ∃ (S : Finset V) (T : Finset L),
      (F.child S T).Regular (F.child S T).per ∧
      F.ratio S T ≤ 2^(R+160) ∧ (S.card:ℝ) ≤ z^11 ∧ z^9 ≤ ((I ∩ S).card:ℝ) := by
  obtain ⟨K,U,T,k,lo,hi,small,sub,live,hit,box⟩ := F.award g reg big eq price I fee
  have n : 0 < (Fintype.card V:ℝ) := by
    have pos := wall big (by omega : 1 ≤ 6*R+4*b+1000)
    rw [←eq]; positivity
  have a : 0 < (Fintype.card L:ℝ) := by exact_mod_cast reg.positive
  have kh : 0 < (K:ℝ) := by exact_mod_cast k
  have c : 0 < F.cnt U T := Nat.cast_pos.mpr (card_pos.mpr live)
  have upper : F.ratio U T ≤ 2^(R+160) := by
    rw [ratio,F.cnt_all] at price
    exact cube_price n a kh c (F.box_pos live).le price hit box
  obtain ⟨S,su,has,ok,rate,rows⟩ := F.regularize U T live
  have sc := (card_le_card su).trans small
  have cap : (S.card:ℝ) ≤ 2*K := by exact_mod_cast sc
  refine ⟨S,T,ok,rate.trans upper,cap.trans hi,?_⟩
  have loss := rows.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1).trans (F.ratio_one live)) upper 5)
    (by unfold cnt;positivity))
  have marked : F.cnt S T ≤ ((I ∩ S).card:ℝ)*(2*K) := by
    unfold cnt
    exact_mod_cast (F.met_upper (S:=S) sub).trans (Nat.mul_le_mul_left _ sc)
  exact seed_floor eq (wall big (by omega)) kh lo (F.whole_sq reg price) hit loss marked
#print axioms take_child
end Circle5.Frame

end
end
/- End of TakeChild5 -/

/- Start of Divide5 -/
section


/-! Uniform descent through genuine real tables, including unequal
part sizes and all deletions from the original assignment. -/
open Finset Query104
open scoped Classical
noncomputable section
namespace Circle5.Frame
open Circle5.Plane
variable {V L : Type} [Fintype V] [Fintype L] (F : Frame V L)

private theorem allowance {R b j D : ℕ}
    (pay : 12*(6*(R+160*(j+1))+4*b+1000) ≤ D) :
    12*(6*R+4*b+1000) ≤ D ∧ 12*(6*(R+160+160*j)+4*b+1000) ≤ D := by
  constructor
  · exact le_trans (by gcongr <;> omega) pay
  · rw [show R+160+160*j=R+160*(j+1) by ring]
    exact pay

private theorem bound_leaf {D R b : ℕ}
    (le : 12*(6*R+4*b+1000) ≤ D) :
    (2:ℝ)^( (6*R+4*b+1000)*12 ) ≤ 2^D := by
  rw [Nat.mul_comm]
  exact pow_le_pow_right₀ (by norm_num) le

set_option maxHeartbeats 650000 in
theorem recurse {b D j R : ℕ} (bge : 10 ≤ b) {p : V → Eu} (phys : F.Placement p)
    (regular : F.Regular F.per) (cost : F.ratio univ univ ≤ 2^R)
    (h : Height (Fintype.card V) j) (up : Fintype.card V ≤ 2^(2^b))
    (budget : 12*(6*(R+160*j)+4*b+1000) ≤ D) :
    Parts (2^D) (2^D) D j (univ.image p) := by
  induction j generalizing V L R with
  | zero =>
    simp only [Height,pow_zero,pow_one] at h
    exact .last (card_image_le.trans (by
      rw [card_univ]
      exact h.trans (by simpa using Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 1 ≤ D))))
  | succ j ih =>
    obtain ⟨le,childle⟩ := allowance budget
    obtain ⟨z,nn,eq⟩ := choose_z (Fintype.card V) (by positivity)
    by_cases leaf : z ≤ nodeLimit R b
    · apply Parts.last
      apply card_image_le.trans
      rw [card_univ]
      have bd : (Fintype.card V:ℝ) ≤ 2^D := by
        rw [←eq]
        apply (pow_le_pow_left₀ nn leaf 12).trans
        unfold nodeLimit
        rw [←pow_mul]
        exact bound_leaf le
      exact_mod_cast bd
    have big := (not_le.mp leaf).le
    have zp : 1 ≤ z := by simpa using (wall big (Nat.zero_le _))
    have cover : nodeLimit R b ≤ Fintype.card V := by
      rw [←eq]
      exact big.trans (by simpa using pow_le_pow_right₀ zp (by decide : 1 ≤ 12))
    have pos : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by unfold nodeLimit; positivity) cover
    have sq := F.whole_sq regular cost
    have m := margin pos cover sq
    obtain ⟨atom,tight⟩ := F.parent_budget regular m pos
    obtain ⟨nums⟩ := numbers eq big bge (by exact_mod_cast up) le sq (by positivity)
    have draw : Draw p F.per z (2^D) (2^D) D j := by
      intro I fee
      obtain ⟨S,T,r,t,l,u⟩ := F.take_child phys regular big eq cost I fee
      have shr : S.card^12 ≤ (Fintype.card V)^11 := by
        have a : (S.card:ℝ)^12 ≤ (Fintype.card V:ℝ)^11 := by
          apply (pow_le_pow_left₀ (by positivity) l 12).trans
          rw [←eq,←pow_mul,←pow_mul]
        exact_mod_cast a
      have childprice : (F.child S T).ratio univ univ ≤ 2^(R+160) := by rwa [F.ratio_sub]
      have childheight : Height (Fintype.card ↥S) j := by
        rw [Fintype.card_coe];exact lower h shr
      have bound : Fintype.card ↥S ≤ 2^(2^b) := by
        rw [Fintype.card_coe];exact (card_le_univ _).trans up
      have child : Parts (2^D) (2^D) D j (univ.image (fun i : ↥S => p i.val)) :=
        ih (F.child S T) (F.placed phys S T) r childprice childheight bound childle
      rw [positions] at child
      exact ⟨I ∩ S,S.image p,inter_subset_left,u,
        fun v hv => mem_image_of_mem p (mem_inter.mp hv).2,child⟩
    obtain ⟨fam⟩ := from_draw (show 0 < z by linarith) draw
    exact assemble (F.wheels phys) tight (by linarith) eq.symm atom
      (by rw [eq]; exact F.per_one) (F.per_total regular).le nums fam
#print axioms recurse
end Circle5.Frame

end
end
/- End of Divide5 -/

/- Start of RootStage5 -/
section



/-! Interface of the original public table to the constructed partition tree. -/
open Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Circle5
open Bridge104
open Plane
variable {P : Finset ℝ²} {H : P → P → P → Prop} {w : Finset (Row P)}

open Rate104 Finset
set_option maxHeartbeats 800000 in
theorem partition_at {A s k b C : ℕ} (hs : 4 ≤ s)
    (start : 2^(A*(64*s)^4)*(2^(s+20))^8 ≤ 2*k) (up : 2*k ≤ 2^(2^b))
    (ten : 10 ≤ b) (j : 8*b ≤ C*(Nat.log 2 s+1))
    (le : 12*(6*(3*(s+20)+160*(8*b))+4*b+1000) ≤ C*s) :
    PartitionTable A s k C := by
  intro P H J tab real U small w c law dense
  have rows (t) (ht : t ∈ w) := And.intro (law t ht).1 (law t ht).2.1
  have good (t) (ht : t ∈ w) := (law t ht).2.2.2.2.2
  let F := physicalRows J tab c rows
  obtain ⟨g⟩ := as_placed J tab real c rows good
  have inside : F.keep U Finset.univ = Finset.univ := by
    ext t
    simp only [Frame.keep,Finset.mem_inter,Frame.volume,Finset.mem_filter,Finset.mem_univ,true_and,
      iff_true]
    intro i
    obtain ⟨_,_,x,y,z,_⟩ := law t t.property
    change ord t.val i ∈ U
    fin_cases i
    · exact x
    · exact y
    · exact z
  obtain ⟨S,sub,ne,sz,ratio,reg,fee⟩ := F.initial hs start U small inside
    (by rwa [Fintype.card_coe])
  let T := F.keep S Finset.univ
  have size : Fintype.card ↥S ≤ 2^(2^b) := by
    rw [Fintype.card_coe];exact (Finset.card_le_card sub).trans (small.trans up)
  have price : (F.child S Finset.univ).ratio Finset.univ Finset.univ ≤ 2^(3*(s+20)) := by
    rwa [F.ratio_sub]
  have tree := (F.child S Finset.univ).recurse ten (F.placed g S Finset.univ) reg price (high size) size le
  rw [Frame.positions] at tree
  refine ⟨S,T.image Subtype.val,sub,?_,ne,?_,sz,?_,tree.pad j⟩
  · intro t h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact u.property
  · intro t h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    letI : DecidableEq ↥P := fun _ _ => Classical.propDecidable _
    letI : DecidableEq ↥w := fun _ _ => Classical.propDecidable _
    have ok := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    exact ⟨ok 0,ok 1,ok 2⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact ratio
#print axioms partition_at
end Circle5

end
end
/- End of RootStage5 -/

/- Start of RateTwo5 -/
section


/-! Unconditional recovery for arbitrary actual ordered tables. -/
open Erdos104 Rate104 Bridge104
open scoped Classical
noncomputable section
namespace Circle5
theorem full_partition : Partitioned := by
  intro A ha
  obtain ⟨C,hC,table⟩ := dyadic A ha
  refine ⟨C,hC,?_⟩
  intro s hs
  obtain ⟨k,b,lk,hk,start,up,ten,j,le⟩ := table s hs
  exact ⟨k,lk,hk,partition_at hs start up ten j le⟩
theorem full_recovery : Generation := produce full_partition
theorem full_compression : Compression := generation full_recovery

theorem quantitative_two (incidence : ChordPower) (motions : RootPrice 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  analytic_rate incidence motions full_compression
#print Compression
#print ChordPower
#print RootPrice
#print axioms full_partition
#print axioms full_recovery
#print axioms full_compression
#print axioms quantitative_two
end Circle5

end
end
/- End of RateTwo5 -/

/- Start of AllLocal5 -/
section




/-! From three local geometric inputs to a bound on actual circles.
The inputs are explicit hypotheses of the final theorem. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Panel5
open Bridge104 Finset
open Erdos104C4.Bridge
/-- Construct a suitable subtable of the input, with costs set before the table. -/
def Extraction : Prop :=
  ∃ C:ℕ, 1 ≤ C ∧ ∀ L:ℕ, 1 ≤ L → ∃ (f:Plan) (y z t h:ℕ),
    y ≤ C*L ∧ z ≤ C*L*y ∧ t ≤ C*L*z ∧ h ≤ C*(L^2+L*t) ∧
    ∀ (m:ℕ) (B:Finset ℝ²) (H:B → B → B → Prop) (J:Realization ℂ H),
      2^h ≤ m → B.card ≤ m → T4.QE.Table J slice B.card → Actual plane J →
        ∀ col:B→Fin 3, (∀e∈records H, labelled col e ∧ AlgebraicIndependent ℚ (shape e)) →
          m^2 < 2^L*(records H).card → f.Subtable J col

/-- Finite transport, matching, injectivity, clique exclusion and disjointness. -/
def FiniteGeometry : Prop :=
  ∀ (γ:ℝ), 0<γ → ∀ (τ:ℕ→ℕ) (N:ℕ), 1000*Dial.costC γ ≤ (N:ℝ) →
    Dial.HasRegions slice γ τ N

theorem local_schedule (extract : Extraction) (geometry : FiniteGeometry) : ScheduleCost := by
  obtain ⟨C,hC,g⟩ := extract
  refine ⟨C,hC,?_⟩
  intro L m j hL win high
  obtain ⟨f,y,z,t,h,u,v,w,k,make⟩ := g L hL
  refine ⟨y,z,t,h,u,v,w,k,?_⟩
  by_contra! large
  obtain ⟨B,small,H,J,tab,act,rows,col,ind⟩ := win
  rw [← rows] at high
  exact f.sparse J act ind (geometry f.γ f.pos f.fee f.N)
    (make m B H J large small tab act col ind high)

theorem local_price (extract : Extraction) (geometry : FiniteGeometry) : RootPrice 4 :=
  price_of_schedule (local_schedule extract geometry)

theorem from_local {A:ℕ} (ha:0<A) (chords:Counts5.Geometric A)
    (extract:Extraction) (geometry:FiniteGeometry) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  Circle5.quantitative_two (Counts5.chord_of_local ha chords) (local_price extract geometry)

#print Extraction
#print FiniteGeometry
#print Counts5.Geometric
#check from_local
#print axioms local_schedule
#print axioms local_price
#print axioms from_local
end Panel5

end
end
/- End of AllLocal5 -/

/- Start of LiftEight5 -/
section



/-! Uniform compression with an eighth power in the required output size. -/
open Set Filter Topology MvPolynomial EuclideanGeometry Erdos104
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Diagonal5
open Circle5
open Bridge104 Rate104
open Plane

def Compression8 : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ (k : ℕ) (G : Test), 1000000*2^s ≤ k ∧
    k ≤ tower 2 (B * scaleIndex s) ∧ G ≠ 0 ∧
    G.totalDegree+2 ≤ tower 2 (B * scaleIndex s) ∧ DenseLift (A*(64*s)^4) s k G


def Generation8 : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ B : ℕ, 1 ≤ B ∧
    ∀ s : ℕ, 4 ≤ s → ∃ k m d : ℕ, 1000000*2^s ≤ k ∧
      k ≤ tower 2 (B * scaleIndex s) ∧ m ≤ 2^(B * scaleIndex s) ∧
      d ≤ B * scaleIndex s ∧ BuildTable (A*(64*s)^4) s k m d

private theorem generation8 (charts : Generation8) : Compression8 := by
  intro A ha
  obtain ⟨B,hb,go⟩ := charts A ha
  refine ⟨125*B,by omega,?_⟩
  intro s hs
  obtain ⟨k,m,d,lk,hk,hm,hd,h⟩ := go s hs
  obtain ⟨G,ng,dg,lift⟩ := from_sites (to_sites h)
  have ge : s ≤ B * scaleIndex s :=
    (Nat.le_mul_of_pos_right s (Nat.succ_pos (Nat.log 2 s))).trans
      (Nat.le_mul_of_pos_left _ hb)
  let b := B * scaleIndex s
  have h3 : 3 ≤ b := by unfold b; omega
  obtain ⟨hr,hw,ht⟩ := ListAt.sizes h3 hm hd
  have hq : 1 ≤ 2^(5*b) := Nat.succ_le_of_lt (by positivity)
  have kg : k ≤ 2^(2^(5*b)) := hk.trans (monotone_tower 2 (show b ≤ 5*b by omega))
  have p := compact_price (show 3 ≤ 5*b by omega) (width hq hr hw) (code_count hq hr ht kg)
  unfold Roles at dg
  rw [scratch_card,selection_card] at dg
  refine ⟨k,G,lk,hk.trans (monotone_tower 2
    (Nat.mul_le_mul_right _ (show B ≤ 125*B by omega))),ng,?_,lift⟩
  rw [show 125*B*scaleIndex s=25*(5*b) by unfold b;ring]
  exact (Nat.add_le_add_right dg 2).trans p


private theorem produce8 : Generation8 := by
  intro A ha
  obtain ⟨C,hC,rows⟩ := dyadic8 A ha
  have cb : C ≤ cost C := Nat.le_add_left _ _
  refine ⟨cost C,hC.trans cb,?_⟩
  intro s hs
  obtain ⟨k,b,lk,hk,start,up,ten,j,le⟩ := rows s hs
  have work : PartitionTable (A*(64*s)^4) s k C := by
    apply partition_at (b:=b) hs _ up ten j le
    rw [mul_assoc A, ← pow_add]
    exact start
  refine ⟨k,2^(cost C*scaleIndex s),cost C*scaleIndex s,lk,
    hk.trans (monotone_tower 2 (Nat.mul_le_mul_right _ cb)),le_rfl,le_rfl,?_⟩
  intro P H J table real U hu w c law dense
  obtain ⟨V,a,vu,aw,vn,mem,lo,many,st⟩ := work P H J table real U hu w c law dense
  obtain ⟨u,h⟩ := make st
  exact ⟨V,a,vu,aw,vn,mem,lo,many,u,fun i hi => h _ (Finset.mem_image_of_mem _ hi)⟩


theorem compression8 : Compression8 := generation8 produce8
#print axioms compression8
end Diagonal5

end
end
/- End of LiftEight5 -/

/- Start of PriceEight5 -/
section


/-! The two-tail argument still gives the same rate on genuine finite plane sets. -/
open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section

namespace Diagonal5
open Bridge104

open Rate104


theorem sparse_good8 {A s k : ℕ} {G : Test} (hs : 4 ≤ s)
    (price : ∀ r m j : ℕ, 4 ≤ r → 2^(A*r^8) ≤ m →
        Window m j → 1000000*2^r*j ≤ m^2)
    (lift : DenseLift ((A+1)*(64*s)^4) s k G)
    (P : Finset ℝ²) (H : P → P → P → Prop)
    (J : Realization ℂ H) (table : T4.QE.Table J slice P.card) (act : Actual plane J)
    (U : Finset P) (hu : U.card ≤ 2*k) (w : Finset (Row P)) (c : P → Fin 3)
    (ok : ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧
      t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧ passes G t) :
    1000000*2^s*w.card < (2*k)^2 := by
  by_contra! dense
  obtain ⟨m,j,hm,hj,r⟩ := lift P H J table act U hu w c ok dense
  rw [mul_assoc (A+1), ← pow_add] at hm
  have u := price (64*s) m j (by omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ (Nat.le_succ A))).trans hm) hj
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [mul_assoc] at u
  have : 0 < m^2 := by positivity
  omega

theorem from_cell8 {A s k n : ℕ} {G : Test} (hs : 4 ≤ s)
    (hk : 1000000*2^s ≤ k) (hkn : k ≤ n)
    (price : ∀ r m j : ℕ, 4 ≤ r → 2^(A*r^8) ≤ m →
        Window m j → 1000000*2^r*j ≤ m^2)
    (lift : DenseLift ((A+1)*(64*s)^4) s k G)
    {P : Finset ℝ²} (cp : P.card = n) {H : P → P → P → Prop}
    (J : Realization ℂ H) (table : T4.QE.Table J slice n) (act : Actual plane J)
    (a : Finset (Row P))
    (sub : ∀ t ∈ a, H t.1 t.2.1 t.2.2 ∧ passes G t) :
    32*2^s*a.card < n^2 := by
  by_contra! d
  have hp : 0 < 2^s := by positivity
  obtain ⟨U,cu,w,sw,large,c,ok⟩ := disjoint_cell J act a
    (fun t ht => (sub _ ht).1) cp d (by omega : 0 < k)
    (by omega : 128*(32*2^s) ≤ k) hkn
  have fw : 1000000*2^s*w.card < (2*k)^2 := by
    apply sparse_good8 hs price lift P H J (cp.symm ▸ table) act U cu w c
    intro t ht
    obtain ⟨x,y,z,u,r⟩ := ok t ht
    exact ⟨x,y,z,u,r,(sub t (sw ht)).2⟩
  have : (2*k)^2 ≤ 470016*(2^s*w.card) := by
    calc
      _ = 4*k^2 := by ring
      _ ≤ 4*(3672*(32*2^s)*w.card) := Nat.mul_le_mul_left _ large
      _ = _ := by ring
  rw [mul_assoc] at fw
  omega


theorem fast_step8 (chord : ChordPower) (price : RootPrice 8) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s n : ℕ, 4 ≤ s →
    tower 2 (C * scaleIndex s) ≤ n → 2^s * maxUnitCircleCount n < n^2 := by
  obtain ⟨A,price⟩ := price
  obtain ⟨a,t,ht,fee⟩ := chord
  obtain ⟨B,hb,h⟩ := compression8 (A+1) (by omega)
  refine ⟨B+(1+a)*t, by omega, ?_⟩
  intro s n hs hn
  obtain ⟨k,G,hk,ku,nz,deg,lift⟩ := h s hs
  have kn : k ≤ n := ku.trans ((monotone_tower 2
    (Nat.mul_le_mul_right _ (Nat.le_add_right B ((1+a)*t)))).trans hn)
  have hp : 0 < 2^s := by positivity
  have np : 0 < n := by omega
  have u : 1 ≤ scaleIndex s := Nat.mul_pos (by omega : 0 < s) (Nat.succ_pos (Nat.log 2 s))
  have hl : (32*2^s*(G.totalDegree+2)^a)^t ≤ n :=
    (pay_degree u ((by omega : 32*2^s ≤ k).trans ku) deg).trans hn
  obtain ⟨P,cp,best⟩ := maxUnitCircleCount_attained n
  rw [← best]
  by_cases pos : 0 < unitCircleCount P
  · obtain ⟨H,J,tab,act,l,nd,all,_,count⟩ := raw slice plane plane_injective
      plane_real on_sphere np P cp pos
    rw [← records_eq H l nd all] at count
    let good := (records H).filter fun e => passes G e
    let bad := (records H).filter fun e => ¬ passes G e
    have sub : ∀ e ∈ good, H e.1 e.2.1 e.2.2 ∧ passes G e := by
      intro e he
      obtain ⟨a,b⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_filter.mp a).2,b⟩
    have small := from_cell8 hs hk kn price lift cp J tab act good sub
    have big := fee n P cp H J tab act G nz
    have le : (32*2^s*bad.card)^t * n ≤ (n^2)^t * n := by
      rw [mul_pow]
      calc
        _ = (32*2^s)^t * (bad.card^t*n) := mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_left ((32*2^s)^t) big
        _ = (n^2)^t * (32*2^s*(G.totalDegree+2)^a)^t := by
          rw [mul_pow ((G.totalDegree+2)^a),mul_pow (32*2^s)]
          ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have low := (Nat.pow_le_pow_iff_left ht.ne').mp (Nat.le_of_mul_le_mul_right le np)
    have total : good.card + bad.card = (records H).card :=
      Finset.card_filter_add_card_filter_not _
    have q := Nat.mul_le_mul_left (2^s) count
    rw [← total, mul_left_comm (2^s) 8, mul_add (2^s)] at q
    rw [mul_assoc] at small low
    omega
  · rw [Nat.eq_zero_of_not_pos pos,mul_zero]
    positivity

theorem fast_rate8 (chord : ChordPower) (price : RootPrice 8) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 4 ≤ s ∧
      C * scaleIndex s ≤ logs 2 n ∧ logs 2 n < C * scaleIndex (s+1) ∧
      2^s*maxUnitCircleCount n < n^2 := by
  obtain ⟨B,hb,r⟩ := fast_step8 chord price
  refine ⟨B,tower 2 (B * scaleIndex 4),hb,?_⟩
  intro n hn
  have w := monotone_logs 2 hn
  rw [logs_inv] at w
  have ge (j : ℕ) : j ≤ B * scaleIndex j :=
    le_trans (Nat.le_mul_of_pos_right j (Nat.succ_pos (Nat.log 2 j))) (Nat.le_mul_of_pos_left _ hb)
  have u : ∃ i : ℕ, 4 ≤ i ∧ logs 2 n < B * scaleIndex i := by
    refine ⟨logs 2 n + 4,by omega,?_⟩
    exact lt_of_lt_of_le (by omega : logs 2 n < logs 2 n + 4) (ge _)
  let i := Nat.find u
  have a : 4 ≤ i ∧ logs 2 n < B * scaleIndex i := Nat.find_spec u
  have hi : 4 < i := by
    have h' : i ≠ 4 := by
      intro e
      have h := a.2
      rw [e] at h
      omega
    omega
  have hs : B * scaleIndex (i-1) ≤ logs 2 n :=
    le_of_not_gt fun h => Nat.find_min u (show i-1 < i by omega) ⟨by omega,h⟩
  refine ⟨i-1,by omega,hs,?_,r _ _ (by omega) ?_⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact a.2
  · exact (monotone_tower 2 hs).trans
      (round_down ((monotone_tower 2 ((by decide : 1 ≤ 4).trans (ge 4))).trans hn))


open Real
theorem analytic_rate8 (chord : ChordPower) (price : RootPrice 8) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        exp (-(c * log (log n) / log (log (log n)))) := by
  obtain ⟨C,N,hc,h⟩ := fast_rate8 chord price
  apply RealRate104.continuous_bound maxUnitCircleCount (N := N) hc
  intro n hn
  obtain ⟨s,hs,_,hi,hj⟩ := h n hn
  exact ⟨s,hs,hi,hj⟩


#print axioms fast_step8
#print axioms analytic_rate8
end Diagonal5

end
end
/- End of PriceEight5 -/

/- Start of LocalEight5 -/
section



/-! The alternative reaches the same unrestricted theorem from geometric
data on the actual input table, without a bound on clique size. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready cycleSeats cycle_sep)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}

open UnitCircleNetwork.Spectral Erdos104Greedy Erdos104C4.Bridge

set_option maxHeartbeats 2500000
open Dial


variable [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {l:Seats V A s H} {M:Finset ℕ} {g p:ℕ}
    (B:Panel sl P C l γ τ M g p)


theorem need_diagonal {c:ℝ} (d:Duplex sl γ c τ) {N:ℕ}
    (D:Design A s V γ) (full:Complete l) (paid:PaidData B D c N)
    (hc:0<c) (uc:c≤1) (left:Ready d.first M g p V.card) (right:Ready d.second M g p V.card)
    (size:1000 * costC γ / gapRequest γ d.b (c*d.a) ≤ (N:ℝ))
    (geo:∀ z:FiniteTrace sl γ τ, AllTests z N →
      Nonempty (FiniteTrace.Split8 z (menu d hc).t N)) : False := by
  obtain ⟨⟨r,fat⟩,⟨t,b,u,K,ht,hb,mul,nK,use,nN,spec⟩,⟨v,w,f,ok,good⟩⟩ := paid
  have scale := enough D.pos d.cut (d.order.trans d.cap) (mul_pos hc d.pos) (mul_le_one₀ uc d.pos.le d.cap) size
  have pN : 0 < (N:ℝ) := by linarith [scale.big]
  have h : c * B.base.S ≤ room B (book B) := by
    linarith only [fat,room_from_rows B r D full (Finset.Subset.refl _)]

  refine no_panel8 B r D d hc uc full left right h size ?_ ?_ geo
  · exact local_axes B D ht hb (by positivity) (by positivity) mul nK use nN spec r
  · exact Strip.local_both B r D (by positivity) f ok good (B.base.symmetric (book_pos B))
#print axioms need_diagonal
end
end Erdos104.Anchor.G2

open EuclideanGeometry Erdos104 UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4.QE.Concrete Erdos104.Extract Erdos104.Sweep E104Counts
open scoped EuclideanGeometry Classical
noncomputable section
namespace Panel5
open Bridge104 Finset
set_option maxHeartbeats 3500000
variable {B : Finset ℝ²} {H : B → B → B → Prop} (J : Realization ℂ H)
    {V: Finset B} {A : Finset (Row B)} {col:B→Fin 3} {γ:ℝ}


open Erdos104C4.Bridge


structure Plan8 where
  γ : ℝ
  fee : ℕ → ℕ
  U : Task
  W : Task
  N : ℕ
  c : ℝ
  pos : 0 < γ
  hc : 0 < c
  uc : c ≤ 1
  d0 : Duplex slice γ c fee
  big : 1000 * Dial.costC γ / Dial.gapRequest γ d0.b (c*d0.a) ≤ (N:ℝ)

namespace Plan8
variable (f:Plan8)
def menu := [f.d0.first,f.d0.second,f.U,f.W]
def orders := M2.jets f.menu
def d := max 2 (M2.degrees f.menu)
def p := M2.margins f.menu

theorem ready {n:ℕ} (h:M2.lengths f.menu ≤ n) :
    ∀ t∈f.menu, Ready t f.orders f.d f.p n := by
  intro t ht
  obtain ⟨j,k,r,u⟩ := M2.menu_ready f.menu n h t ht
  exact ⟨j,k.trans (le_max_right _ _),r,u⟩

def Covers (V:Finset B) (A:Finset (Row B)) (col:B→Fin 3) (i:Fin 3)
    (D:A0.Design A M2.supp V f.γ) : Prop :=
  ∃ d:Anchor.Frame V A M2.supp pt (coord J) 2 (f.fee 2) f.γ,
    ∃ extra:∀ j∈f.orders, Anchor.Extra d j (f.fee j),
    ∀ b:Anchor.Panel slice pt (coord J) (M2.seats V A col i) f.γ f.fee f.orders f.d f.p,
      b.base=d → HEq b.lane extra → Anchor.G2.PaidData b D f.c f.N

def Subtable (col:B→Fin 3) : Prop :=
  ∃ (V:Finset B) (A:Finset (Row B)) (i:Fin 3) (ε:ℝ) (D:A0.Design A M2.supp V f.γ),
    A ⊆ records H ∧ M2.lengths f.menu ≤ V.card ∧ (f.p:ℝ)*ε ≤ 1 ∧
    Anchor.Scarce V pt (fun v=>col v=M2.next i) f.d ε ∧
    Anchor.Scarce V pt (fun v=>col v=M2.last i) f.d ε ∧
    f.Covers J V A col i D

theorem sparse (act:Actual plane J)
    (ind:∀e∈records H, labelled col e ∧ AlgebraicIndependent ℚ (shape e))

    (geo:∀ z:Dial.FiniteTrace slice f.γ f.fee, Dial.AllTests z f.N →
      Nonempty (Dial.FiniteTrace.Split8 z (Dial.menu f.d0 f.hc).t f.N)) :
    ¬ f.Subtable J col := by
  rintro ⟨V,A,i,ε,D,sub,length,price,q,r,d,extra,pay⟩
  obtain ⟨ph,_,_⟩ := actual_rows J (V:=V) act sub
  have tags : ∀ e∈A, M2.Tags col e := fun _ h => (ind _ (sub h)).1
  have shp := shapes (A:=A) (fun _ h => (ind _ (sub h)).2)
  let l := M2.seats V A col i
  have sep : Anchor.Separate l := M2.separate _ _ _ i
  have full : Anchor.Complete l := M2.seat_cover i D.ground tags
  obtain ⟨b,base,lane⟩ := Anchor.with_fixed_frame (S:=slice) (fee:=f.fee) (M:=f.orders)
    price D ph shp (fun _ => rfl) l sep full
    (Q:=fun v=>col v=M2.next i) (R:=fun v=>col v=M2.last i)
    (fun y=>y.property.2) (fun z=>z.property.2) q r d extra

  exact Anchor.G2.need_diagonal b f.d0 D full (pay b base lane)
    f.hc f.uc (f.ready length f.d0.first (by simp [menu])) (f.ready length f.d0.second (by simp [menu])) f.big geo

#print axioms sparse
end Plan8

def Extraction8 : Prop :=
  ∃ C:ℕ, 1 ≤ C ∧ ∀ L:ℕ, 1 ≤ L → ∃ f:Plan8,
    ∀ (m:ℕ) (B:Finset ℝ²) (H:B → B → B → Prop) (J:Realization ℂ H),
      2^(C*L^8) ≤ m → B.card ≤ m → T4.QE.Table J slice B.card → Actual plane J →
        ∀ col:B→Fin 3, (∀e∈records H, labelled col e ∧ AlgebraicIndependent ℚ (shape e)) →
          m^2 < 2^L*(records H).card → f.Subtable J col

def Geometry8 : Prop :=
  ∀ (f:Plan8) (z:Dial.FiniteTrace slice f.γ f.fee), Dial.AllTests z f.N →
    Nonempty (Dial.FiniteTrace.Split8 z (Dial.menu f.d0 f.hc).t f.N)

theorem price8 (extract:Extraction8) (geo:Geometry8) : RootPrice 8 := by
  obtain ⟨C,hC,q⟩ := extract
  refine ⟨C*6^8,?_⟩
  intro s m j hs large w
  by_contra! high
  have shift : 1000000*2^s ≤ 2^(6*s) := by
    calc
      _ ≤ 2^(s+20) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨f,make⟩ := q (6*s) (by omega)
  obtain ⟨B,small,H,J,tab,act,rows,col,ind⟩ := w
  rw [← rows] at high
  have big : 2^(C*(6*s)^8) ≤ m := by rw [mul_pow,←mul_assoc];exact large
  exact f.sparse J act ind (geo f)
    (make m B H J big small tab act col ind (high.trans_le (Nat.mul_le_mul_right _ shift)))

theorem from_local8 {A:ℕ} (ha:0<A) (chords:Counts5.Geometric A)
    (extract:Extraction8) (geometry:Geometry8) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxUnitCircleCount n:ℝ) ≤ (n:ℝ)^2 *
        Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n)))) :=
  Diagonal5.analytic_rate8 (Counts5.chord_of_local ha chords) (price8 extract geometry)


#print Extraction8
#print Geometry8
#print axioms price8
#print axioms from_local8
end Panel5

end
end
/- End of LocalEight5 -/
