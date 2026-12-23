import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Module
set_option linter.unusedSectionVars false
namespace Wheel
noncomputable section
open Finset
variable {p : ℕ} [Fact p.Prime]
abbrev Seq (p : ℕ) := ℕ → ZMod p
abbrev Op (p : ℕ) := Module.End (ZMod p) (Seq p)
def E : Op p where
  toFun w i := w (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D : Op p := E - 1

theorem diff (w : Seq p) (i : ℕ) : D w i = w (i+1) - w i := rfl

theorem shift (w : Seq p) (k i : ℕ) : ((E ^ k : Op p) w) i = w (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (E ^ k : Op p) w (i+1) = _
    rw [ih, show i+1+k=i+k.succ by omega]

theorem diffOnto (w : Seq p) : ∃ v, D v = w := by
  refine ⟨fun i => ∑ j ∈ range i, w j, ?_⟩
  funext i
  rw [diff, sum_range_succ, add_sub_cancel_left]

theorem fresh : (D : Op p)^p = (E : Op p)^p - 1 := by
  let _ : CharP (Op p) p := by
    constructor
    intro n
    have e : (n : Op p) = (n : ZMod p) • (1 : Op p) := by
      simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
    rw [e, ← CharP.cast_eq_zero_iff (ZMod p) p]
    constructor
    · intro he
      have hh := congrArg (fun F : Op p => F (fun _ => 1) 0) he
      change (n : ZMod p)*1 = 0 at hh
      simpa using hh
    · intro h
      rw [h,zero_smul]
  rw [D, sub_pow_char_of_commute p (Commute.one_right _), one_pow]

theorem traceOp : (D : Op p)^(p-1) = ∑ i ∈ range p, (E : Op p)^i := by
  have hp := (Fact.out : p.Prime).pos
  have e : (D : Op p)^(p-1)*D = (∑ i ∈ range p, (E : Op p)^i)*D := by
    rw [← pow_succ, Nat.sub_add_cancel hp, fresh]
    exact (geom_sum_mul E p).symm
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := diffOnto w
  exact DFunLike.congr_fun e v

theorem topDigit (w : Seq p) (j : ℕ) :
    (D^(p-1) : Op p) w j = ∑ i ∈ range p, w (j+i) := by
  rw [traceOp]
  suffices ∀ n : ℕ, (∑ i ∈ range n, (E : Op p)^i) w j =
      ∑ i ∈ range n, w (j+i) from this p
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    change (∑ i ∈ range n, (E : Op p)^i) w j + (E ^ n : Op p) w j = _
    rw [ih,shift]
end
end Wheel
namespace Wheel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def level (w : Seq p) (j : ℕ) := (D ^ j : Op p) w

theorem step (w : Seq p) (j t : ℕ) :
    level w (j+1) t = level w j (t+1) - level w j t := by
  unfold level
  rw [pow_succ', Module.End.mul_apply, diff]

theorem vanish (w : Seq p) (per : ∀ i, w (i+p) = w i) : level w p = 0 := by
  unfold level
  rw [fresh]
  funext i
  change (E ^ p : Op p) w i - w i = 0
  rw [shift, per, sub_self]

theorem fixed (w : Seq p) (j : ℕ) (h : level w (j+1) = 0) (t : ℕ) :
    level w j t = level w j 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := step w j t
    rw [h] at e
    exact (sub_eq_zero.mp e.symm).trans ih

theorem affine (w : Seq p) (j : ℕ) (h : level w (j+2) = 0) (t : ℕ) :
    level w j t = level w j 0 + (t : ZMod p)*level w (j+1) 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := step w j t
    rw [fixed w (j+1) h t, ih] at e
    rw [Nat.cast_succ, sub_eq_iff_eq_add.mp e.symm]
    ring

theorem normalize (w : Seq p) (j : ℕ) (h : level w (j+2) = 0)
    (hne : level w (j+1) ≠ 0) :
    ∃! t : ZMod p, level w j t.val = 0 := by
  have hn : level w (j+1) 0 ≠ 0 := by
    intro hz
    exact hne (funext fun i => (fixed w (j+1) h i).trans hz)
  have rule (t : ZMod p) : level w j t.val = 0 ↔
      t = -level w j 0 / level w (j+1) 0 := by
    rw [affine w j h, ZMod.natCast_zmod_val, eq_div_iff hn, add_comm, eq_neg_iff_add_eq_zero]
  exact ⟨_,(rule _).mpr rfl,fun t ht => (rule t).mp ht⟩

theorem topExists (w : Seq p) (per : ∀ i, w (i+p)=w i)
    (nonconst : ∃ t, w t ≠ w 0) :
    ∃ j, j+1 < p ∧ level w (j+2) = 0 ∧ level w (j+1) ≠ 0 ∧
      ∃! t : ZMod p, level w j t.val = 0 := by
  classical
  have h1 : level w 1 ≠ 0 := by
    obtain ⟨t,ht⟩ := nonconst
    exact fun he => ht (fixed w 0 he t)
  let P := fun i => level w i ≠ 0
  let k := Nat.findGreatest P p
  have hn : P k := Nat.findGreatest_spec (Fact.out : p.Prime).pos h1
  have hb : k ≤ p := Nat.findGreatest_le _
  have hk : k < p := lt_of_le_of_ne hb (fun he => hn (he.symm ▸ vanish w per))
  have hl : 1 ≤ k := Nat.le_findGreatest (Fact.out : p.Prime).pos h1
  have hz : level w (k+1) = 0 :=
    not_not.mp (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) hk)
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [hj] at hk hn hz
  exact ⟨j,hk,hz,hn,normalize w j hz hn⟩
end
end Wheel
namespace Wheel
noncomputable section
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem pivot (u s target : ZMod p) (hu : u ≠ 0) :
    ∃! t, s + u*t = target := by
  refine ⟨(target-s)/u, ?_, ?_⟩
  · change s + u*((target-s)/u) = target
    rw [mul_div_cancel₀ _ hu, add_comm, sub_add_cancel]
  · intro t ht
    apply (eq_div_iff hu).mpr
    rw [mul_comm, eq_sub_iff_add_eq, add_comm]
    exact ht

variable {d : ℕ}
def gaps (x : ℕ → ZMod d) (i : ℕ) := x i - x (i+1)
def integrate (z : ℕ → ZMod d) (j : ℕ) := -(∑ i ∈ range j, z i)

theorem readGaps (z : ℕ → ZMod d) : gaps (integrate z) = z := by
  funext i
  simp only [gaps, integrate, sum_range_succ]
  ring

theorem readPhase (x : ℕ → ZMod d) (i : ℕ) :
    integrate (gaps x) i = x i - x 0 := by
  unfold integrate gaps
  rw [sum_range_sub']
  ring

theorem phaseShift (x : ℕ → ZMod d) (a : ZMod d) :
    gaps (fun i => x i + a) = gaps x := by
  funext i
  simp [gaps]

theorem gapComplete (x y : ℕ → ZMod d) :
    gaps x = gaps y ↔ ∃ a : ZMod d, ∀ i, y i = x i + a := by
  constructor
  · intro h
    refine ⟨y 0 - x 0, fun i => ?_⟩
    have e := readPhase x i
    rw [h,readPhase] at e
    rw [← sub_add_cancel (y i) (y 0), e]
    ring
  · rintro ⟨a,h⟩
    rw [funext h,phaseShift]

theorem gapCarry (x : ℕ → ZMod d) (n : ℕ) :
    (∑ i ∈ range n, gaps x i) = 1 ↔ x n = x 0 - 1 := by
  unfold gaps
  rw [sum_range_sub']
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    rw [h]
    ring

theorem constantLift (Q d T u p : ℤ) (hp : p ≠ 0) :
    (∃! a : ℤ, Q = p*a + d*T*u) ↔ p ∣ Q - d*T*u := by
  constructor
  · rintro ⟨a,ha,_⟩
    exact ⟨a,by rw [ha,add_sub_cancel_right]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,sub_eq_iff_eq_add.mp ha,fun b hb => ?_⟩
    apply mul_left_cancel₀ hp
    rw [← ha, hb, add_sub_cancel_right]

end
end Wheel
