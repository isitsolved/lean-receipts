import NatCheck
import FastCoeff
open Finset
namespace H17Proof

def threeFactors : List Vec :=
  [![1,-1,0,0,0,0], ![1,0,-1,0,0,0], ![0,1,-1,0,0,0]]

def pass3111 (x y z w : ℕ) : Bool :=
  (List.range 7).all fun k => digits.all fun a => digits.all fun b => digits.all fun c =>
    (k*x + a*y + b*z + c*w) % 128 != (3*x+y+z+w) % 128 ||
    (k == 3 && a == 1 && b == 1 && c == 1)

lemma eval3111 (c : Vec) (x y z w : ℕ) :
    (∑ i, c i * asInt ![x,x,x,y,z,w] i) =
    (c 0+c 1+c 2)*(x : ℤ) + c 3*y + c 4*z + c 5*w := by
  simp [asInt,Fin.sum_univ_succ,add_mul,add_assoc]

lemma pass3111_sound (x y z w : ℕ) (h : pass3111 x y z w = true)
    (k a b c : ℤ) (kl : -3 ≤ k) (kh : k ≤ 3)
    (al : -1 ≤ a) (ah : a ≤ 1) (bl : -1 ≤ b) (bh : b ≤ 1)
    (cl : -1 ≤ c) (ch : c ≤ 1) (eq : (k*x+a*y+b*z+c*w)%128 = 0) :
    k=0 ∧ a=0 ∧ b=0 ∧ c=0 := by
  let i := (k+3).toNat
  let j := (a+1).toNat
  let l := (b+1).toNat
  let m := (c+1).toNat
  have hi : (i : ℤ) = k+3 := by dsimp [i]; omega
  have hj : (j : ℤ) = a+1 := by dsimp [j]; omega
  have hl : (l : ℤ) = b+1 := by dsimp [l]; omega
  have hm : (m : ℤ) = c+1 := by dsimp [m]; omega
  have p : ((i*x+j*y+l*z+m*w : ℕ) : ℤ) =
      k*x+a*y+b*z+c*w+((3*x+y+z+w : ℕ) : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,hi,hj,hl,hm,add_mul,one_mul,Nat.cast_ofNat]
    omega
  have e : (i*x+j*y+l*z+m*w)%128 = (3*x+y+z+w)%128 := by omega
  unfold pass3111 at h
  simp only [List.all_eq_true] at h
  have mem (v : ℕ) (hv : v ≤ 2) : v ∈ digits := by
    simp [digits]; omega
  specialize h i (List.mem_range.mpr (by omega)) j (mem _ (by omega)) l (mem _ (by omega))
    m (mem _ (by omega))
  simp [e] at h
  omega

set_option maxHeartbeats 4000000 in
theorem tripleRule (x y z w : ℕ) (ok : pass3111 x y z w = true) :
    Sufficient (asInt ![x,x,x,y,z,w]) ![2,1,0,0,0,0] := by
  apply useNat (L := threeFactors)
  · have ref : Covers threeFactors.toFinset (asInt ![1,1,1,4,8,16]) :=
      natSound (by decide +kernel)
    intro c hc nz e
    rw [eval3111] at e
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    obtain ⟨k,a,b,d⟩ := pass3111_sound _ _ _ _ ok _ _ _ _ (by omega) (by omega)
      (hc 3).1 (hc 3).2 (hc 4).1 (hc 4).2 (hc 5).1 (hc 5).2 e
    apply ref c hc nz
    rw [eval3111,k,a,b,d]
    decide
  · decide +kernel
  · decide +kernel
  · rw [← fast_eq]
    decide +kernel

#print axioms tripleRule
end H17Proof
