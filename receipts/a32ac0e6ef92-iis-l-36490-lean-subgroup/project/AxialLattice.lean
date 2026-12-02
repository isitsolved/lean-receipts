import AxialDefs
import Mathlib.Data.Rat.Floor

namespace Axial
namespace Integral
theorem intCast (z : ℤ) : Integral (z : ℚ) := ⟨z,rfl⟩
theorem natCast (z : ℕ) : Integral (z : ℚ) := ⟨z,by simp⟩
theorem zero : Integral 0 := ⟨0,by simp⟩
theorem one : Integral 1 := ⟨1,by simp⟩
theorem add {a b : ℚ} (ha : Integral a) (hb : Integral b) : Integral (a+b) := by
  obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x+y,by simp⟩
theorem sub {a b : ℚ} (ha : Integral a) (hb : Integral b) : Integral (a-b) := by
  obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x-y,by simp⟩
theorem mul {a b : ℚ} (ha : Integral a) (hb : Integral b) : Integral (a*b) := by
  obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x*y,by simp⟩
theorem pow {a : ℚ} (ha : Integral a) (k : ℕ) : Integral (a^k) := by
  obtain ⟨x,rfl⟩ := ha; exact ⟨x^k,by simp⟩
theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, Integral (f i)) :
    Integral (∑ i ∈ s, f i) := by
  choose z hz using hf
  classical
  use ∑ i ∈ s.attach, z i i.2
  simpa [hz] using s.sum_attach (fun i => f i)
end Integral

theorem IntegralMat.mul {n : ℕ} {A B : Mat n} (hA : IntegralMat A) (hB : IntegralMat B) :
    IntegralMat (A*B) :=
  fun i j => Integral.sum Finset.univ _ fun k _ => (hA i k).mul (hB k j)

theorem IntegralMat.mulVec {n : ℕ} {A : Mat n} {v : Vec n} (hA : IntegralMat A)
    (hv : IntegralVec v) : IntegralVec (A.mulVec v) :=
  fun i => Integral.sum Finset.univ _ fun k _ => (hA i k).mul (hv k)

theorem IntegralVec.smul {n : ℕ} {v : Vec n} {c : ℚ} (hv : IntegralVec v)
    (hc : Integral c) : IntegralVec (c • v) := fun i => hc.mul (hv i)

theorem integral_ratio {n : ℕ} {A : Mat n} {s t : ℚ} (ht : Normalized A t)
    (hs : IntegralMat (s • A)) : Integral (s / t) := by
  let r := s/t
  let k := ⌊r⌋
  use k
  change (k:ℚ) = r
  by_contra hne
  have hfrac : 0 < r-(k:ℚ) := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le r) hne)
  have hsml : r-(k:ℚ) < 1 := by have h : r < (k:ℚ)+1 := Int.lt_floor_add_one r; linarith
  let u := (r-(k:ℚ))*t
  have hu : u ≠ 0 := mul_ne_zero (ne_of_gt hfrac) ht.1
  have hui : IntegralMat (u • A) := by
    intro i j
    have h := (hs i j).sub ((Integral.intCast k).mul (ht.2.1 i j))
    change Integral (s*A i j-(k:ℚ)*(t*A i j)) at h
    change Integral (u*A i j)
    convert h using 1
    dsimp [u,r]
    field_simp [ht.1]
    <;> ring
  have hmin := ht.2.2 u hu hui
  have : |u| < |t| := by
    dsimp [u]; rw [abs_mul,abs_of_pos hfrac]
    simpa using mul_lt_mul_of_pos_right hsml (abs_pos.mpr ht.1)
  linarith

def axialSubgroup {n : ℕ} (A : Mat n) (axis : Vec n) : AddSubgroup ℤ where
  carrier := AxialImage A axis
  zero_mem' := ⟨0,fun _ => Integral.zero,by simp⟩
  add_mem' := by
    rintro x y ⟨v,hv,he⟩ ⟨w,hw,hf⟩
    exact ⟨v+w,fun i => (hv i).add (hw i), by simp [Matrix.mulVec_add,he,hf,add_smul]⟩
  neg_mem' := by
    rintro x ⟨v,hv,he⟩
    refine ⟨-v,fun i => ?_, by simp [Matrix.mulVec_neg,he]⟩
    simpa using Integral.zero.sub (hv i)

end Axial
