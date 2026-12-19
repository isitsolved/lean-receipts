import OrderDet104
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-! A graded reduction in two variables.  We charge the depth of reductions,
not the number of intermediate monomials; no algebraic extension is needed. -/
namespace Erdos104D1

open Finset Erdos104.OrderDet
noncomputable section
abbrev Idx := ℕ × ℕ

def wt (b : ℕ) (i : Idx) := i.1 + (b+1)*i.2

theorem wt_lo (b : ℕ) (i : Idx) : i.1+i.2 ≤ wt b i := by
  simp [wt,add_mul]

theorem wt_add (b : ℕ) (i j : Idx) : wt b (i+j) = wt b i + wt b j := by
  simp [wt,mul_add]; omega

def strip (b N : ℕ) : Finset Idx :=
  (range b ×ˢ range (N+1)) ∪ (range (N+1) ×ˢ range b)

theorem strip_bound (b N : ℕ) : (strip b N).card ≤ 2*b*(N+1) := by
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_range,card_range]
  exact le_of_eq (by ring)

variable {K : Type*} [Field K]

def eval2 (x y : K) (e : Idx) := x^e.1 * y^e.2

theorem eval2_add (x y : K) (e f : Idx) :
    eval2 x y (e+f) = eval2 x y e * eval2 x y f := by
  unfold eval2
  rw [Prod.fst_add,Prod.snd_add,pow_add,pow_add]
  ring

theorem eval2_high (w : Filtration K) (b : ℕ) (e : Idx) {x y : K} {p : ℝ} (hp : 0 ≤ p)
    (hx : w.high (-p) x) (hy : w.high (-p) y) :
    w.high (-(wt b e:ℝ)*p) (eval2 x y e) := by
  apply w.down _ (w.mul (w.power hx e.1) (w.power hy e.2))
  have h : (e.1:ℝ)+e.2 ≤ (wt b e:ℝ) := by exact_mod_cast wt_lo b e
  nlinarith only [mul_le_mul_of_nonneg_right h hp]

structure Rule (K : Type*) [Field K] (b : ℕ) where
  top : Idx
  fst : top.1 ≤ b
  snd : top.2 ≤ b
  more : Finset Idx
  c : Idx → K
  lt : ∀ i ∈ more, wt b i < wt b top

namespace Rule
variable {b : ℕ} (r : Rule K b)

def value (x y : K) := eval2 x y r.top - ∑ i ∈ r.more, r.c i * eval2 x y i

def costs (w : Filtration K) (g : ℝ) := ∀ i ∈ r.more, w.high (-g) (r.c i)

theorem reduce (N : ℕ) (m : Idx) (le : wt b m ≤ N) :
    ∃ a : Idx → K, ∀ (w : Filtration K) (g : ℝ), 0 ≤ g → r.costs w g →
      (∀ j, w.high (-(wt b m:ℝ)*g) (a j)) ∧
      ∀ (x y : K) (p h : ℝ), 0 ≤ p → w.high (-p) x → w.high (-p) y →
        w.high h (r.value x y) → w.high (h-(wt b m:ℝ)*(g+p))
          (eval2 x y m - ∑ j ∈ strip b N, a j * eval2 x y j) := by
  induction m using WellFounded.induction (measure (wt b)).wf with
  | h m ih =>
    by_cases hit : r.top.1 ≤ m.1 ∧ r.top.2 ≤ m.2
    · let u : Idx := (m.1-r.top.1,m.2-r.top.2)
      have ume : u + r.top = m := Prod.ext (Nat.sub_add_cancel hit.1) (Nat.sub_add_cancel hit.2)
      have we : wt b u + wt b r.top = wt b m := by rw [←wt_add,ume]
      have step (i : Idx) (hi : i ∈ r.more) : wt b (u+i) < wt b m := by
        rw [wt_add]
        have := r.lt i hi
        omega
      choose! a f using fun i (hi : i ∈ r.more) => ih (u+i) (step i hi) ((step i hi).le.trans le)
      refine ⟨fun j => ∑ i ∈ r.more, r.c i * a i j,?_⟩
      intro w g hg c
      have sep (i) (hi : i ∈ r.more) : (wt b (u+i):ℝ)+1 ≤ (wt b m:ℝ) := by
        exact_mod_cast step i hi
      constructor
      · intro j
        apply w.sum
        intro i hi
        apply w.down _ (w.mul (c i hi) ((f i hi w g hg c).1 j))
        linarith only [mul_le_mul_of_nonneg_right (sep i hi) hg]
      intro x y p h hp hx hy hh
      let E := eval2 x y
      have eq : E m - ∑ j ∈ strip b N, (∑ i ∈ r.more, r.c i * a i j) * E j =
          E u * r.value x y + ∑ i ∈ r.more, r.c i *
            (E (u+i) - ∑ j ∈ strip b N, a i j * E j) := by
        simp only [E,value,eval2_add,mul_sub,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
        rw [←ume,eval2_add]
        rw [Finset.sum_comm (s:=strip b N)]
        simp only [←mul_assoc]
        have commute : ∀ i, r.c i * eval2 x y u = eval2 x y u * r.c i := fun _ => mul_comm _ _
        simp_rw [commute]
        ring
      rw [eq]
      apply w.add
      · apply w.down _ (w.mul (eval2_high w b u hp hx hy) hh)
        have uw : (wt b u:ℝ) ≤ (wt b m:ℝ) := by exact_mod_cast show wt b u ≤ wt b m by omega
        linarith only [mul_le_mul_of_nonneg_right uw hp,show 0 ≤ (wt b m:ℝ)*g by positivity]
      · apply w.sum
        intro i hi
        apply w.down _ (w.mul (c i hi) ((f i hi w g hg c).2 x y p h hp hx hy hh))
        linarith only [mul_le_mul_of_nonneg_right (sep i hi) (add_nonneg hg hp), hp]
    · have ms : m ∈ strip b N := by
        have s := wt_lo b m
        have l := r.fst
        have k := r.snd
        simp [strip]
        omega
      refine ⟨fun j => if j=m then 1 else 0,?_⟩
      intro w g hg _
      constructor
      · intro j
        dsimp only
        split
        · apply w.down _ w.one
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hg
        exact w.zero _
      · intro x y p h _ _ _ _
        simpa [ite_mul,ms] using (w.zero (h-(wt b m:ℝ)*(g+p)))
end Rule
end
end Erdos104D1
#print axioms Erdos104D1.Rule.reduce
