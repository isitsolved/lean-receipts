import NatCheck
import FastCoeff
open Finset
namespace H17Proof

def pairFactors : List Vec := [![1,-1,0,0,0,0]]

def pass21111 (x y z w v : ℕ) : Bool :=
  (List.range 5).all fun k => digits.all fun a => digits.all fun b =>
    digits.all fun c => digits.all fun d =>
    (k*x + a*y + b*z + c*w + d*v) % 128 != (2*x+y+z+w+v) % 128 ||
    (k == 2 && a == 1 && b == 1 && c == 1 && d == 1)

lemma eval21111 (c : Vec) (x y z w v : ℕ) :
    (∑ i, c i * asInt ![x,x,y,z,w,v] i) =
    (c 0+c 1)*(x : ℤ) + c 2*y + c 3*z + c 4*w + c 5*v := by
  simp [asInt,Fin.sum_univ_succ,add_mul,add_assoc]

lemma pass21111_sound (x y z w v : ℕ) (h : pass21111 x y z w v = true)
    (k a b c d : ℤ) (kl : -2 ≤ k) (kh : k ≤ 2)
    (al : -1 ≤ a) (ah : a ≤ 1) (bl : -1 ≤ b) (bh : b ≤ 1)
    (cl : -1 ≤ c) (ch : c ≤ 1) (dl : -1 ≤ d) (dh : d ≤ 1)
    (eq : (k*x+a*y+b*z+c*w+d*v)%128 = 0) :
    k=0 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let i := (k+2).toNat
  let j := (a+1).toNat
  let l := (b+1).toNat
  let m := (c+1).toNat
  let n := (d+1).toNat
  have hi : (i : ℤ) = k+2 := by dsimp [i]; omega
  have hj : (j : ℤ) = a+1 := by dsimp [j]; omega
  have hl : (l : ℤ) = b+1 := by dsimp [l]; omega
  have hm : (m : ℤ) = c+1 := by dsimp [m]; omega
  have hn : (n : ℤ) = d+1 := by dsimp [n]; omega
  have p : ((i*x+j*y+l*z+m*w+n*v : ℕ) : ℤ) =
      k*x+a*y+b*z+c*w+d*v+((2*x+y+z+w+v : ℕ) : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,hi,hj,hl,hm,hn,add_mul,one_mul,Nat.cast_ofNat]
    omega
  have e : (i*x+j*y+l*z+m*w+n*v)%128 = (2*x+y+z+w+v)%128 := by omega
  unfold pass21111 at h
  simp only [List.all_eq_true] at h
  have mem (a : ℕ) (ha : a ≤ 2) : a ∈ digits := by
    simp [digits]; omega
  specialize h i (List.mem_range.mpr (by omega)) j (mem _ (by omega)) l (mem _ (by omega))
    m (mem _ (by omega)) n (mem _ (by omega))
  simp [e] at h
  omega

set_option maxHeartbeats 4000000 in
theorem pairRule (x y z w v : ℕ) (ok : pass21111 x y z w v = true) :
    Sufficient (asInt ![x,x,y,z,w,v]) ![1,0,0,0,0,0] := by
  apply useNat (L := pairFactors)
  · have ref : Covers pairFactors.toFinset (asInt ![1,1,3,6,12,24]) :=
      natSound (by decide +kernel)
    intro c hc nz e
    rw [eval21111] at e
    have h0 := hc 0
    have h1 := hc 1
    obtain ⟨k,a,b,d,f⟩ := pass21111_sound _ _ _ _ _ ok _ _ _ _ _
      (by omega) (by omega) (hc 2).1 (hc 2).2 (hc 3).1 (hc 3).2
      (hc 4).1 (hc 4).2 (hc 5).1 (hc 5).2 e
    apply ref c hc nz
    rw [eval21111,k,a,b,d,f]
    decide
  · decide +kernel
  · decide +kernel
  · rw [← fast_eq]
    decide +kernel

#print axioms pairRule
end H17Proof
