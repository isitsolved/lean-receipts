import NatCheck
import FastCoeff
open Finset
namespace H17Proof

def twoPairFactors : List Vec :=
  [![1,-1,0,0,0,0],![0,0,1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0]]

def pass2211 (x y z w : ℕ) : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b =>
    digits.all fun c => digits.all fun d =>
    (a*x + b*y + c*z + d*w)%128 != (2*x+2*y+z+w)%128 ||
    (a == 2 && b == 2 && c == 1 && d == 1)

lemma eval2211 (c : Vec) (x y z w : ℕ) :
    (∑ i, c i * asInt ![x,x,y,y,z,w] i) =
    (c 0+c 1)*(x : ℤ) + (c 2+c 3)*y + c 4*z + c 5*w := by
  simp [asInt,Fin.sum_univ_succ,add_mul,add_assoc]

lemma pass2211_sound (x y z w : ℕ) (h : pass2211 x y z w = true)
    (a b c d : ℤ) (al : -2 ≤ a) (ah : a ≤ 2) (bl : -2 ≤ b) (bh : b ≤ 2)
    (cl : -1 ≤ c) (ch : c ≤ 1) (dl : -1 ≤ d) (dh : d ≤ 1)
    (eq : (a*x+b*y+c*z+d*w)%128 = 0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let i := (a+2).toNat
  let j := (b+2).toNat
  let k := (c+1).toNat
  let l := (d+1).toNat
  have hi : (i : ℤ) = a+2 := by dsimp [i]; omega
  have hj : (j : ℤ) = b+2 := by dsimp [j]; omega
  have hk : (k : ℤ) = c+1 := by dsimp [k]; omega
  have hl : (l : ℤ) = d+1 := by dsimp [l]; omega
  have p : ((i*x+j*y+k*z+l*w : ℕ) : ℤ) =
      a*x+b*y+c*z+d*w+((2*x+2*y+z+w : ℕ) : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,hi,hj,hk,hl,add_mul,one_mul,Nat.cast_ofNat]
    omega
  have e : (i*x+j*y+k*z+l*w)%128 = (2*x+2*y+z+w)%128 := by omega
  unfold pass2211 at h
  simp only [List.all_eq_true] at h
  have mem (v : ℕ) (hv : v ≤ 2) : v ∈ digits := by
    simp [digits]; omega
  specialize h i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
    k (mem _ (by omega)) l (mem _ (by omega))
  simp [e] at h
  omega

set_option maxHeartbeats 4000000 in
/-- The first class has at least three values. The second has at least two.
The coefficient accounts for relations involving both pairs. -/
theorem twoPairRule (x y z w : ℕ) (ok : pass2211 x y z w = true) :
    Sufficient (asInt ![x,x,y,y,z,w]) ![2,1,1,0,0,0] := by
  apply useNat (L := twoPairFactors)
  · have ref : Covers twoPairFactors.toFinset (asInt ![1,1,3,3,9,18]) :=
      natSound (by decide +kernel)
    intro c hc nz e
    rw [eval2211] at e
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    obtain ⟨a,b,d,f⟩ := pass2211_sound _ _ _ _ ok _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (hc 4).1 (hc 4).2 (hc 5).1 (hc 5).2 e
    apply ref c hc nz
    rw [eval2211,a,b,d,f]
    decide
  · decide +kernel
  · decide +kernel
  · rw [← fast_eq]
    decide +kernel

#print axioms twoPairRule
end H17Proof

