import Four
namespace H17Proof

def pass411 (x y z : ℕ) : Bool :=
  (List.range 9).all fun k => digits.all fun a => digits.all fun b =>
    (k*x + a*y + b*z) % 128 != (4*x + y + z) % 128 || (k == 4 && a == 1 && b == 1)

lemma pass411_sound (x y z : ℕ) (h : pass411 x y z = true) : FourOK x y z := by
  intro k a b kl kh al ah bl bh eq
  let i := (k+4).toNat
  let j := (a+1).toNat
  let l := (b+1).toNat
  have hi : (i : ℤ) = k + 4 := by dsimp [i]; omega
  have hj : (j : ℤ) = a + 1 := by dsimp [j]; omega
  have hl : (l : ℤ) = b + 1 := by dsimp [l]; omega
  have p : ((i*x+j*y+l*z : ℕ) : ℤ) =
      k*x+a*y+b*z+((4*x+y+z : ℕ) : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_mul,hi,hj,hl,add_mul,one_mul,Nat.cast_ofNat]
    omega
  have e : (i*x+j*y+l*z)%128 = (4*x+y+z)%128 := by omega
  unfold pass411 at h
  simp only [List.all_eq_true] at h
  have mem (v : ℕ) (hv : v ≤ 2) : v ∈ digits := by
    simp [digits]; omega
  specialize h i (List.mem_range.mpr (by omega)) j (mem _ (by omega)) l (mem _ (by omega))
  simp [e] at h
  omega

def hardPairs : List (ℕ × ℕ) :=
  [(3, 5), (3, 7), (3, 9), (3, 11), (3, 13), (5, 9), (25, 27), (25, 29), (31, 3), (31, 35), (33, 3), (33, 29), (41, 37), (41, 45), (43, 3), (43, 39), (43, 41), (43, 45), (43, 47), (51, 53), (63, 3), (63, 61)]
def classSplit (x y : ℕ) : Bool :=
  x == y || pass411 1 x y || pass411 x 1 y ||
    (pass411 y 1 x && hardPairs.contains (x,y))

set_option maxHeartbeats 20000000 in
theorem splitComplete : ∀ i j : Fin 31, classSplit (2*i.val+3) (2*j.val+3) = true := by
  decide +kernel

#print axioms splitComplete
end H17Proof
