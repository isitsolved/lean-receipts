import NatCheck
import FastCoeff
namespace H17Proof
open Finset
def fourFactors : List Vec :=
  [![1,-1,0,0,0,0],![1,0,-1,0,0,0],![1,0,0,-1,0,0],
   ![0,1,-1,0,0,0],![0,1,0,-1,0,0],![0,0,1,-1,0,0],
   ![1,1,-1,-1,0,0],![1,-1,1,-1,0,0],![1,-1,-1,1,0,0]]

def FourOK (x y z : ℤ) :=
  ∀ k a b : ℤ, -4 ≤ k → k ≤ 4 → -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
    (k*x + a*y + b*z) % 128 = 0 → k = 0 ∧ a = 0 ∧ b = 0

lemma eval411 (c : Vec) (x y z : ℕ) :
    (∑ i, c i * asInt ![x,x,x,x,y,z] i) =
    (c 0+c 1+c 2+c 3)*(x : ℤ) + c 4*y + c 5*z := by
  simp [asInt,Fin.sum_univ_succ,add_mul,add_assoc]

set_option maxHeartbeats 4000000 in
theorem fourOK_sound (x y z : ℕ) (h : FourOK x y z) :
    Sufficient (asInt ![x,x,x,x,y,z]) ![4,3,2,0,0,0] := by
  apply useNat (L := fourFactors)
  · have ref : Covers fourFactors.toFinset (asInt ![1,1,1,1,7,15]) :=
      natSound (by decide +kernel)
    intro c hc nz e
    rw [eval411] at e
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    obtain ⟨k,a,b⟩ := h _ _ _ (by omega) (by omega) (hc 4).1 (hc 4).2
      (hc 5).1 (hc 5).2 e
    apply ref c hc nz
    rw [eval411,k,a,b]
    decide
  · decide +kernel
  · decide +kernel
  · rw [← fast_eq]
    decide +kernel

#print axioms fourOK_sound
end H17Proof
