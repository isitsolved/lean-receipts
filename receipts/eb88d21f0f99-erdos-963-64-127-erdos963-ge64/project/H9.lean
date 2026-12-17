import H9Core
open Finset
namespace H17Proof
set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Eight := Fin 8 → ℕ

def Solves8 (req : Eight) : Prop :=
  ∀ (A : Finset ℕ) (u : ℤ), (∀ i : Fin 8, req i ≤ (bucket32 A u (2 * (i.val : ℤ) + 1)).card) → Goal5 A

lemma solves8_of_suff5 {r : Five} {e : Five} (hs : Sufficient5 (asInt5 r) e) (req : Eight)
    (hreq : ∀ i : Fin 5, ∃ j : Fin 8, 2 * j.val + 1 = r i ∧ e i < req j) : Solves8 req := by
  intro A u h
  apply hs A u
  intro i
  obtain ⟨j, hj, hlt⟩ := hreq i
  have hcast : asInt5 r i = 2 * (j.val : ℤ) + 1 := by
    unfold asInt5; exact_mod_cast hj.symm
  rw [hcast]
  exact lt_of_lt_of_le hlt (h j)

def h9Req0 : Eight := ![3,0,1,0,1,0,0,0]
theorem h9Rule0 : Solves8 h9Req0 := by
  apply solves8_of_suff5 (r := ![1,1,1,5,9]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req1 : Eight := ![3,0,0,1,0,1,0,0]
theorem h9Rule1 : Solves8 h9Req1 := by
  apply solves8_of_suff5 (r := ![1,1,1,7,11]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req2 : Eight := ![2,1,0,1,0,0,1,0]
theorem h9Rule2 : Solves8 h9Req2 := by
  apply solves8_of_suff5 (r := ![1,1,3,7,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req3 : Eight := ![3,0,0,0,0,1,0,1]
theorem h9Rule3 : Solves8 h9Req3 := by
  apply solves8_of_suff5 (r := ![1,1,1,11,15]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req4 : Eight := ![3,0,0,1,0,0,0,1]
theorem h9Rule4 : Solves8 h9Req4 := by
  apply solves8_of_suff5 (r := ![1,1,1,7,15]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req5 : Eight := ![2,1,0,0,1,0,0,1]
theorem h9Rule5 : Solves8 h9Req5 := by
  apply solves8_of_suff5 (r := ![1,1,3,9,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req6 : Eight := ![3,0,1,0,0,0,1,0]
theorem h9Rule6 : Solves8 h9Req6 := by
  apply solves8_of_suff5 (r := ![1,1,1,5,13]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req7 : Eight := ![3,0,0,0,1,0,1,0]
theorem h9Rule7 : Solves8 h9Req7 := by
  apply solves8_of_suff5 (r := ![1,1,1,9,13]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req8 : Eight := ![5,0,1,0,0,0,0,0]
theorem h9Rule8 : Solves8 h9Req8 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,5]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req9 : Eight := ![5,0,0,0,1,0,0,0]
theorem h9Rule9 : Solves8 h9Req9 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,9]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req10 : Eight := ![5,0,0,0,0,0,1,0]
theorem h9Rule10 : Solves8 h9Req10 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,13]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req11 : Eight := ![1,1,1,0,0,2,0,0]
theorem h9Rule11 : Solves8 h9Req11 := by
  apply solves8_of_suff5 (r := ![11,11,1,3,5]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req12 : Eight := ![1,0,1,0,2,1,0,0]
theorem h9Rule12 : Solves8 h9Req12 := by
  apply solves8_of_suff5 (r := ![9,9,1,5,11]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req13 : Eight := ![3,2,0,0,0,1,0,0]
theorem h9Rule13 : Solves8 h9Req13 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,11]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req14 : Eight := ![1,0,0,0,0,2,1,1]
theorem h9Rule14 : Solves8 h9Req14 := by
  apply solves8_of_suff5 (r := ![11,11,1,13,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req15 : Eight := ![3,2,0,0,0,0,0,1]
theorem h9Rule15 : Solves8 h9Req15 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,15]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req16 : Eight := ![3,1,0,2,0,0,0,0]
theorem h9Rule16 : Solves8 h9Req16 := by
  apply solves8_of_suff5 (r := ![1,1,7,7,3]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req17 : Eight := ![1,0,0,2,1,1,0,0]
theorem h9Rule17 : Solves8 h9Req17 := by
  apply solves8_of_suff5 (r := ![7,7,1,9,11]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req18 : Eight := ![1,1,2,0,0,0,0,1]
theorem h9Rule18 : Solves8 h9Req18 := by
  apply solves8_of_suff5 (r := ![5,5,1,3,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req19 : Eight := ![1,0,0,1,0,0,1,2]
theorem h9Rule19 : Solves8 h9Req19 := by
  apply solves8_of_suff5 (r := ![15,15,1,7,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req20 : Eight := ![3,1,0,0,2,0,0,0]
theorem h9Rule20 : Solves8 h9Req20 := by
  apply solves8_of_suff5 (r := ![1,1,9,9,3]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req21 : Eight := ![3,1,0,0,0,0,2,0]
theorem h9Rule21 : Solves8 h9Req21 := by
  apply solves8_of_suff5 (r := ![1,1,13,13,3]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req22 : Eight := ![1,0,1,1,2,0,0,0]
theorem h9Rule22 : Solves8 h9Req22 := by
  apply solves8_of_suff5 (r := ![9,9,1,5,7]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req23 : Eight := ![2,1,0,1,0,0,0,1]
theorem h9Rule23 : Solves8 h9Req23 := by
  apply solves8_of_suff5 (r := ![1,1,3,7,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req24 : Eight := ![5,0,0,1,0,0,0,0]
theorem h9Rule24 : Solves8 h9Req24 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,7]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req25 : Eight := ![5,0,0,0,0,1,0,0]
theorem h9Rule25 : Solves8 h9Req25 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,11]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req26 : Eight := ![5,0,0,0,0,0,0,1]
theorem h9Rule26 : Solves8 h9Req26 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,15]) (e := ![4,3,2,0,0])
  · exact useNat5 (L := [![1,1,-1,-1,0],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req27 : Eight := ![3,0,1,0,0,1,0,0]
theorem h9Rule27 : Solves8 h9Req27 := by
  apply solves8_of_suff5 (r := ![1,1,1,5,11]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req28 : Eight := ![3,0,1,0,0,0,0,1]
theorem h9Rule28 : Solves8 h9Req28 := by
  apply solves8_of_suff5 (r := ![1,1,1,5,15]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req29 : Eight := ![0,0,2,0,0,1,1,1]
theorem h9Rule29 : Solves8 h9Req29 := by
  apply solves8_of_suff5 (r := ![5,5,11,13,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req30 : Eight := ![1,0,1,0,0,2,1,0]
theorem h9Rule30 : Solves8 h9Req30 := by
  apply solves8_of_suff5 (r := ![11,11,1,5,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req31 : Eight := ![3,0,0,1,0,0,1,0]
theorem h9Rule31 : Solves8 h9Req31 := by
  apply solves8_of_suff5 (r := ![1,1,1,7,13]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req32 : Eight := ![3,0,0,0,1,0,0,1]
theorem h9Rule32 : Solves8 h9Req32 := by
  apply solves8_of_suff5 (r := ![1,1,1,9,15]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req33 : Eight := ![0,2,1,0,1,0,1,0]
theorem h9Rule33 : Solves8 h9Req33 := by
  apply solves8_of_suff5 (r := ![3,3,5,9,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req34 : Eight := ![1,1,3,0,0,0,0,0]
theorem h9Rule34 : Solves8 h9Req34 := by
  apply solves8_of_suff5 (r := ![5,5,5,1,3]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req35 : Eight := ![0,0,1,1,1,0,2,0]
theorem h9Rule35 : Solves8 h9Req35 := by
  apply solves8_of_suff5 (r := ![13,13,5,7,9]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req36 : Eight := ![1,0,0,0,1,0,1,2]
theorem h9Rule36 : Solves8 h9Req36 := by
  apply solves8_of_suff5 (r := ![15,15,1,9,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req37 : Eight := ![0,0,1,2,0,1,0,1]
theorem h9Rule37 : Solves8 h9Req37 := by
  apply solves8_of_suff5 (r := ![7,7,5,11,15]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req38 : Eight := ![3,1,0,0,0,2,0,0]
theorem h9Rule38 : Solves8 h9Req38 := by
  apply solves8_of_suff5 (r := ![1,1,11,11,3]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req39 : Eight := ![0,2,0,0,1,1,1,0]
theorem h9Rule39 : Solves8 h9Req39 := by
  apply solves8_of_suff5 (r := ![3,3,9,11,13]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req40 : Eight := ![1,0,3,1,0,0,0,0]
theorem h9Rule40 : Solves8 h9Req40 := by
  apply solves8_of_suff5 (r := ![5,5,5,1,7]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req41 : Eight := ![1,0,0,3,1,0,0,0]
theorem h9Rule41 : Solves8 h9Req41 := by
  apply solves8_of_suff5 (r := ![7,7,7,1,9]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req42 : Eight := ![1,0,0,0,3,1,0,0]
theorem h9Rule42 : Solves8 h9Req42 := by
  apply solves8_of_suff5 (r := ![9,9,9,1,11]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req43 : Eight := ![1,0,0,0,0,1,3,0]
theorem h9Rule43 : Solves8 h9Req43 := by
  apply solves8_of_suff5 (r := ![13,13,13,1,11]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req44 : Eight := ![1,0,0,0,0,0,3,1]
theorem h9Rule44 : Solves8 h9Req44 := by
  apply solves8_of_suff5 (r := ![13,13,13,1,15]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req45 : Eight := ![3,2,0,0,1,0,0,0]
theorem h9Rule45 : Solves8 h9Req45 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,9]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req46 : Eight := ![0,2,0,1,1,1,0,0]
theorem h9Rule46 : Solves8 h9Req46 := by
  apply solves8_of_suff5 (r := ![3,3,7,9,11]) (e := ![1,0,0,0,0])
  · exact useNat5 (L := [![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req47 : Eight := ![0,3,1,1,0,0,0,0]
theorem h9Rule47 : Solves8 h9Req47 := by
  apply solves8_of_suff5 (r := ![3,3,3,5,7]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req48 : Eight := ![1,0,1,3,0,0,0,0]
theorem h9Rule48 : Solves8 h9Req48 := by
  apply solves8_of_suff5 (r := ![7,7,7,1,5]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req49 : Eight := ![1,0,0,1,3,0,0,0]
theorem h9Rule49 : Solves8 h9Req49 := by
  apply solves8_of_suff5 (r := ![9,9,9,1,7]) (e := ![2,1,0,0,0])
  · exact useNat5 (L := [![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req50 : Eight := ![3,2,0,0,0,0,1,0]
theorem h9Rule50 : Solves8 h9Req50 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,13]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req51 : Eight := ![1,0,0,0,0,3,2,0]
theorem h9Rule51 : Solves8 h9Req51 := by
  apply solves8_of_suff5 (r := ![11,11,13,13,1]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req52 : Eight := ![1,0,0,0,0,0,2,3]
theorem h9Rule52 : Solves8 h9Req52 := by
  apply solves8_of_suff5 (r := ![15,15,13,13,1]) (e := ![2,1,1,0,0])
  · exact useNat5 (L := [![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req53 : Eight := ![2,0,0,1,2,0,1,0]
theorem h9Rule53 : Solves8 h9Req53 := by
  apply solves8_of_suff5 (r := ![1,1,7,9,13]) (e := ![1,0,0,1,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req54 : Eight := ![2,0,0,0,2,1,0,1]
theorem h9Rule54 : Solves8 h9Req54 := by
  apply solves8_of_suff5 (r := ![1,1,9,11,15]) (e := ![1,0,1,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req55 : Eight := ![2,0,0,2,1,0,1,0]
theorem h9Rule55 : Solves8 h9Req55 := by
  apply solves8_of_suff5 (r := ![1,1,7,9,13]) (e := ![1,0,1,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req56 : Eight := ![2,0,1,0,1,2,0,0]
theorem h9Rule56 : Solves8 h9Req56 := by
  apply solves8_of_suff5 (r := ![1,1,5,9,11]) (e := ![1,0,0,0,1])
  · exact useNat5 (L := [![1,1,0,1,-1],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req57 : Eight := ![2,0,0,0,1,0,2,1]
theorem h9Rule57 : Solves8 h9Req57 := by
  apply solves8_of_suff5 (r := ![1,1,9,13,15]) (e := ![1,0,0,1,0])
  · exact useNat5 (L := [![1,1,0,1,-1],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req58 : Eight := ![2,0,2,1,0,0,0,1]
theorem h9Rule58 : Solves8 h9Req58 := by
  apply solves8_of_suff5 (r := ![1,1,5,7,15]) (e := ![1,0,1,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req59 : Eight := ![2,0,1,0,0,1,2,0]
theorem h9Rule59 : Solves8 h9Req59 := by
  apply solves8_of_suff5 (r := ![1,1,5,11,13]) (e := ![1,0,0,0,1])
  · exact useNat5 (L := [![1,1,0,1,-1],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req60 : Eight := ![0,1,0,0,2,2,1,0]
theorem h9Rule60 : Solves8 h9Req60 := by
  apply solves8_of_suff5 (r := ![3,9,9,11,13]) (e := ![0,1,0,1,0])
  · exact useNat5 (L := [![1,1,1,1,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req61 : Eight := ![2,1,2,0,0,1,0,0]
theorem h9Rule61 : Solves8 h9Req61 := by
  apply solves8_of_suff5 (r := ![1,1,3,5,11]) (e := ![1,0,0,1,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req62 : Eight := ![2,1,2,0,0,0,1,0]
theorem h9Rule62 : Solves8 h9Req62 := by
  apply solves8_of_suff5 (r := ![1,1,3,5,13]) (e := ![1,0,0,1,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req63 : Eight := ![1,0,0,0,0,1,2,2]
theorem h9Rule63 : Solves8 h9Req63 := by
  apply solves8_of_suff5 (r := ![1,11,13,13,15]) (e := ![0,0,1,0,1])
  · exact useNat5 (L := [![0,1,-1,-1,1],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req64 : Eight := ![2,2,1,0,0,0,1,0]
theorem h9Rule64 : Solves8 h9Req64 := by
  apply solves8_of_suff5 (r := ![1,1,3,5,13]) (e := ![1,0,1,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req65 : Eight := ![2,2,1,0,0,1,0,0]
theorem h9Rule65 : Solves8 h9Req65 := by
  apply solves8_of_suff5 (r := ![1,1,3,5,11]) (e := ![1,0,1,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,-1,0,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req66 : Eight := ![2,0,2,1,1,0,0,0]
theorem h9Rule66 : Solves8 h9Req66 := by
  apply solves8_of_suff5 (r := ![1,5,5,7,9]) (e := ![1,1,0,0,0])
  · exact useNat5 (L := [![1,-1,-1,0,1],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req67 : Eight := ![1,0,0,0,0,0,1,4]
theorem h9Rule67 : Solves8 h9Req67 := by
  apply solves8_of_suff5 (r := ![1,13,15,15,15]) (e := ![0,0,3,1,0])
  · exact useNat5 (L := [![0,1,-1,-1,-1],![0,0,1,0,-1],![0,0,1,-1,0],![0,0,0,1,-1]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req68 : Eight := ![2,0,0,0,0,3,1,0]
theorem h9Rule68 : Solves8 h9Req68 := by
  apply solves8_of_suff5 (r := ![1,11,11,11,13]) (e := ![1,2,1,0,0])
  · exact useNat5 (L := [![1,-1,-1,-1,0],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req69 : Eight := ![4,0,0,0,1,2,0,0]
theorem h9Rule69 : Solves8 h9Req69 := by
  apply solves8_of_suff5 (r := ![1,1,1,9,11]) (e := ![2,0,3,0,1])
  · exact useNat5 (L := [![1,1,0,1,-1],![1,0,1,1,-1],![1,0,-1,0,0],![1,-1,0,0,0],![0,1,1,1,-1],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req70 : Eight := ![4,0,0,0,2,1,0,0]
theorem h9Rule70 : Solves8 h9Req70 := by
  apply solves8_of_suff5 (r := ![1,1,1,9,11]) (e := ![2,0,3,1,0])
  · exact useNat5 (L := [![1,1,0,1,-1],![1,0,1,1,-1],![1,0,-1,0,0],![1,-1,0,0,0],![0,1,1,1,-1],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req71 : Eight := ![4,1,0,0,0,0,0,1]
theorem h9Rule71 : Solves8 h9Req71 := by
  apply solves8_of_suff5 (r := ![1,1,1,3,15]) (e := ![3,1,0,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req72 : Eight := ![4,1,0,0,0,0,1,0]
theorem h9Rule72 : Solves8 h9Req72 := by
  apply solves8_of_suff5 (r := ![1,1,1,3,13]) (e := ![3,1,0,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req73 : Eight := ![4,1,0,1,0,0,0,0]
theorem h9Rule73 : Solves8 h9Req73 := by
  apply solves8_of_suff5 (r := ![1,1,1,3,7]) (e := ![3,1,0,0,0])
  · exact useNat5 (L := [![1,1,1,-1,0],![1,0,-1,0,0],![1,-1,0,0,0],![0,1,-1,0,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req74 : Eight := ![4,1,2,0,0,0,0,0]
theorem h9Rule74 : Solves8 h9Req74 := by
  apply solves8_of_suff5 (r := ![1,1,3,5,5]) (e := ![3,2,0,1,0])
  · exact useNat5 (L := [![1,1,1,0,-1],![1,1,1,-1,0],![1,-1,0,1,-1],![1,-1,0,0,0],![1,-1,0,-1,1],![0,0,0,1,-1]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req75 : Eight := ![4,3,1,0,0,0,0,0]
theorem h9Rule75 : Solves8 h9Req75 := by
  apply solves8_of_suff5 (r := ![1,3,3,3,5]) (e := ![3,2,1,0,0])
  · exact useNat5 (L := [![1,0,-1,-1,1],![1,-1,0,-1,1],![1,-1,-1,0,1],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req76 : Eight := ![5,3,0,0,0,0,0,0]
theorem h9Rule76 : Solves8 h9Req76 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,3]) (e := ![4,3,2,1,0])
  · exact useNat5 (L := [![1,-1,1,0,-1],![1,-1,1,-1,0],![1,-1,0,1,-1],![1,-1,0,0,0],![1,-1,0,-1,1],![1,-1,-1,1,0],![1,-1,-1,0,1],![0,0,1,0,-1],![0,0,1,-1,0],![0,0,0,1,-1]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req77 : Eight := ![6,3,0,0,0,0,0,0]
theorem h9Rule77 : Solves8 h9Req77 := by
  apply solves8_of_suff5 (r := ![1,1,3,3,3]) (e := ![5,2,2,1,0])
  · exact useNat5 (L := [![1,-1,1,0,-1],![1,-1,1,-1,0],![1,-1,0,1,-1],![1,-1,0,0,0],![1,-1,0,-1,1],![1,-1,-1,1,0],![1,-1,-1,0,1],![0,0,1,0,-1],![0,0,1,-1,0],![0,0,0,1,-1]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req78 : Eight := ![7,2,0,0,0,0,0,0]
theorem h9Rule78 : Solves8 h9Req78 := by
  apply solves8_of_suff5 (r := ![1,1,1,3,3]) (e := ![6,5,0,1,0])
  · exact useNat5 (L := [![1,1,1,0,-1],![1,1,1,-1,0],![1,0,-1,1,-1],![1,0,-1,0,0],![1,0,-1,-1,1],![1,-1,0,1,-1],![1,-1,0,0,0],![1,-1,0,-1,1],![0,1,-1,1,-1],![0,1,-1,0,0],![0,1,-1,-1,1],![0,0,0,1,-1]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Req79 : Eight := ![8,1,0,0,0,0,0,0]
theorem h9Rule79 : Solves8 h9Req79 := by
  apply solves8_of_suff5 (r := ![1,1,1,1,3]) (e := ![7,5,1,0,0])
  · exact useNat5 (L := [![1,1,1,0,-1],![1,1,0,1,-1],![1,1,-1,-1,0],![1,0,1,1,-1],![1,0,0,-1,0],![1,0,-1,0,0],![1,-1,1,-1,0],![1,-1,0,0,0],![1,-1,-1,1,0],![0,1,1,1,-1],![0,1,0,-1,0],![0,1,-1,0,0],![0,0,1,-1,0]]) (natSound5 (by decide +kernel)) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  · decide +kernel

def h9Reqs : List Eight := [h9Req0,h9Req1,h9Req2,h9Req3,h9Req4,h9Req5,h9Req6,h9Req7,h9Req8,h9Req9,h9Req10,h9Req11,h9Req12,h9Req13,h9Req14,h9Req15,h9Req16,h9Req17,h9Req18,h9Req19,h9Req20,h9Req21,h9Req22,h9Req23,h9Req24,h9Req25,h9Req26,h9Req27,h9Req28,h9Req29,h9Req30,h9Req31,h9Req32,h9Req33,h9Req34,h9Req35,h9Req36,h9Req37,h9Req38,h9Req39,h9Req40,h9Req41,h9Req42,h9Req43,h9Req44,h9Req45,h9Req46,h9Req47,h9Req48,h9Req49,h9Req50,h9Req51,h9Req52,h9Req53,h9Req54,h9Req55,h9Req56,h9Req57,h9Req58,h9Req59,h9Req60,h9Req61,h9Req62,h9Req63,h9Req64,h9Req65,h9Req66,h9Req67,h9Req68,h9Req69,h9Req70,h9Req71,h9Req72,h9Req73,h9Req74,h9Req75,h9Req76,h9Req77,h9Req78,h9Req79]

theorem h9Reqs_sound : ∀ req ∈ h9Reqs, Solves8 req := by
  intro req hreq
  simp only [h9Reqs, List.mem_cons, List.not_mem_nil, or_false] at hreq
  rcases hreq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h9Rule0
  · exact h9Rule1
  · exact h9Rule2
  · exact h9Rule3
  · exact h9Rule4
  · exact h9Rule5
  · exact h9Rule6
  · exact h9Rule7
  · exact h9Rule8
  · exact h9Rule9
  · exact h9Rule10
  · exact h9Rule11
  · exact h9Rule12
  · exact h9Rule13
  · exact h9Rule14
  · exact h9Rule15
  · exact h9Rule16
  · exact h9Rule17
  · exact h9Rule18
  · exact h9Rule19
  · exact h9Rule20
  · exact h9Rule21
  · exact h9Rule22
  · exact h9Rule23
  · exact h9Rule24
  · exact h9Rule25
  · exact h9Rule26
  · exact h9Rule27
  · exact h9Rule28
  · exact h9Rule29
  · exact h9Rule30
  · exact h9Rule31
  · exact h9Rule32
  · exact h9Rule33
  · exact h9Rule34
  · exact h9Rule35
  · exact h9Rule36
  · exact h9Rule37
  · exact h9Rule38
  · exact h9Rule39
  · exact h9Rule40
  · exact h9Rule41
  · exact h9Rule42
  · exact h9Rule43
  · exact h9Rule44
  · exact h9Rule45
  · exact h9Rule46
  · exact h9Rule47
  · exact h9Rule48
  · exact h9Rule49
  · exact h9Rule50
  · exact h9Rule51
  · exact h9Rule52
  · exact h9Rule53
  · exact h9Rule54
  · exact h9Rule55
  · exact h9Rule56
  · exact h9Rule57
  · exact h9Rule58
  · exact h9Rule59
  · exact h9Rule60
  · exact h9Rule61
  · exact h9Rule62
  · exact h9Rule63
  · exact h9Rule64
  · exact h9Rule65
  · exact h9Rule66
  · exact h9Rule67
  · exact h9Rule68
  · exact h9Rule69
  · exact h9Rule70
  · exact h9Rule71
  · exact h9Rule72
  · exact h9Rule73
  · exact h9Rule74
  · exact h9Rule75
  · exact h9Rule76
  · exact h9Rule77
  · exact h9Rule78
  · exact h9Rule79

def checkH9All : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, rem, _, acc =>
    if rem == 0 then
      let m : Eight := fun i => acc.getD i.val 0
      h9Reqs.any fun req => decide (∀ i : Fin 8, req i ≤ m i)
    else true
  | k + 1, rem, m0, acc =>
    let hi := min m0 rem
    (List.range (hi + 1)).all fun v => checkH9All k (rem - v) m0 (acc ++ [v])

theorem checkH9All_ok : (List.range 7).all (fun k => let m0 := k + 2; checkH9All 7 (9 - m0) m0 [m0]) = true := by
  decide +kernel

lemma checkH9All_sound : ∀ (k : ℕ) (rem m0 : ℕ) (acc : List ℕ),
    acc.length + k = 8 →
    checkH9All k rem m0 acc = true →
    ∀ m : Eight, (∀ i : Fin 8, i.val < acc.length → m i = acc.getD i.val 0) →
      (∀ i : Fin 8, acc.length ≤ i.val → m i ≤ m0) →
      (∑ i ∈ univ.filter (fun i : Fin 8 => acc.length ≤ i.val), m i) = rem →
      ∃ req ∈ h9Reqs, ∀ i : Fin 8, req i ≤ m i := by
  intro k
  induction k with
  | zero =>
    intro rem m0 acc hlen hchk m hacc _ hsum
    have hrem : rem = 0 := by
      rw [← hsum]; refine Finset.sum_eq_zero fun i hi => ?_
      have := (mem_filter.mp hi).2; omega
    subst hrem
    simp only [checkH9All, beq_self_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨req, hreq, hle⟩ := hchk
    refine ⟨req, hreq, fun i => ?_⟩
    rw [hacc i (by omega)]
    exact hle i
  | succ k ih =>
    intro rem m0 acc hlen hchk m hacc hle hsum
    simp only [checkH9All, List.all_eq_true] at hchk
    let j : Fin 8 := ⟨acc.length, by omega⟩
    have hj_mem : j ∈ univ.filter (fun i : Fin 8 => acc.length ≤ i.val) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    have hj_le_rem : m j ≤ rem := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem
    have hj_le_m0 : m j ≤ m0 := hle j le_rfl
    have hv_mem : m j ∈ List.range (min m0 rem + 1) := List.mem_range.mpr (by omega)
    apply ih (rem - m j) m0 (acc ++ [m j]) (by simp; omega) (hchk (m j) hv_mem) m
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i.val < acc.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact hacc i hlt
      · have heq : i = j := Fin.ext (by dsimp [j]; omega)
        subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
        simp [j]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      exact hle i (by omega)
    · have hpart : univ.filter (fun i : Fin 8 => acc.length ≤ i.val) =
          insert j (univ.filter (fun i : Fin 8 => (acc ++ [m j]).length ≤ i.val)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, List.length_append, List.length_singleton]
        constructor
        · intro h; by_cases e : i.val = acc.length
          · exact Or.inl (Fin.ext (by dsimp [j]; exact e))
          · exact Or.inr (by omega)
        · rintro (rfl | h)
          · exact le_rfl
          · omega
      have hnot : j ∉ univ.filter (fun i : Fin 8 => (acc ++ [m j]).length ≤ i.val) := by
        simp [j]
      rw [hpart, sum_insert hnot] at hsum
      omega

theorem H9 (A : Finset ℕ) (hc : A.card = 9)
    (hodd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) : Goal5 A := by
  let peers32 (a : ℕ) : Finset ℕ := A.filter (fun x => (x : ℤ) % 32 = (a : ℤ) % 32 ∨ (x : ℤ) % 32 = (-(a : ℤ)) % 32)
  obtain ⟨a, ha, hmax⟩ := exists_max_image A (fun x => (peers32 x).card) (card_pos.mp (by omega))
  obtain ⟨u, hu_odd, hua⟩ := unit32 a (hodd a ha).2
  have hu_ne : u ≠ 0 := by omega
  have hsep : Sep A (liftOdd32 u) := liftSep32 A u hu_ne
  -- Every element maps to an odd residue in 1..15 mod 32
  have hres_range : ∀ x ∈ A, 1 ≤ liftOdd32 u x % 32 ∧ liftOdd32 u x % 32 ≤ 15 ∧ (liftOdd32 u x % 32) % 2 = 1 := by
    intro x hx
    have hx_odd := (hodd x hx).2
    have hux : (u * (x : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, hu_odd]; omega
    unfold liftOdd32; split <;> omega
  let m : Eight := fun i => (bucket32 A u (2 * (i.val : ℤ) + 1)).card
  have hsum_m : (∑ i : Fin 8, m i) = 9 := by
    have him : A.image (liftOdd32 u) = (univ : Finset (Fin 8)).biUnion (fun i => bucket32 A u (2 * (i.val : ℤ) + 1)) := by
      ext z; simp only [mem_biUnion, mem_univ, true_and, bucket32, mem_filter]
      constructor
      · intro hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        obtain ⟨h1, h15, h2⟩ := hres_range x hx
        refine ⟨⟨((liftOdd32 u x % 32 - 1) / 2).toNat, by omega⟩, hz, ?_⟩
        dsimp; omega
      · rintro ⟨_, hz, _⟩; exact hz
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin 8)) (fun i => bucket32 A u (2 * (i.val : ℤ) + 1)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [disjoint_left]; intro z hzi hzj
      have hi := (mem_filter.mp hzi).2; have hj := (mem_filter.mp hzj).2
      have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
      omega
    have hc_img : (A.image (liftOdd32 u)).card = 9 := by
      rw [card_image_of_injOn (fun x hx y hy => hsep x hx y hy), hc]
    rw [← hc_img, him, card_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
  -- Show m i ≤ m 0 for all i
  have hm_le : ∀ i : Fin 8, m i ≤ m 0 := by
    intro i
    by_cases hne : (bucket32 A u (2 * (i.val : ℤ) + 1)).Nonempty
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨hz_img, hz_mod⟩ := mem_filter.mp hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hz_img
      have hcard_b : m i = (peers32 b).card := by
        have hbij : bucket32 A u (2 * (i.val : ℤ) + 1) = (peers32 b).image (liftOdd32 u) := by
          ext w; simp only [bucket32, peers32, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hxm⟩
            refine ⟨x, ⟨hx, ?_⟩, rfl⟩
            have heq_u : (u * (x : ℤ)) % 32 = (u * (b : ℤ)) % 32 ∨ (u * (x : ℤ)) % 32 = (-(u * (b : ℤ))) % 32 := by
              have h1 := liftSigns32 u x; have h2 := liftSigns32 u b
              rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1] at hxm <;> rw [h2] at hz_mod <;> omega
            obtain ⟨v, _, hv⟩ := unit32 (u % 32).toNat (by omega)
            have hvu : (v * u) % 32 = 1 := by
              have hnon : 0 ≤ u % 32 := by omega
              rw [Int.toNat_of_nonneg hnon, Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at hv
              exact hv
            have cancel (p q : ℤ) (hpq : (u * p) % 32 = (u * q) % 32) : p % 32 = q % 32 := by
              have aux (t : ℤ) : (v * (u * t)) % 32 = t % 32 := by
                rw [← mul_assoc, Int.mul_emod, hvu, one_mul, Int.emod_emod]
              rw [← aux p, ← aux q, Int.mul_emod v (u * p), Int.mul_emod v (u * q), hpq]
            rcases heq_u with h1 | h1
            · exact Or.inl (cancel x b h1)
            · exact Or.inr (cancel x (-b) (by rw [mul_neg]; exact h1))
          · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            have huxb : (u * (x : ℤ)) % 32 = (u * (b : ℤ)) % 32 ∨ (u * (x : ℤ)) % 32 = (-(u * (b : ℤ))) % 32 := by
              rw [Int.mul_emod u x, Int.mul_emod u b]
              rcases hxb with h1 | h1
              · left; rw [h1]
              · right; rw [h1, ← Int.mul_emod, mul_neg]
            have hrx := hres_range x hx; have hrb := hres_range b hb
            have h1 := liftSigns32 u x; have h2 := liftSigns32 u b
            rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases huxb with h3|h3 <;> rw [h1] at hrx ⊢ <;> rw [h2] at hrb hz_mod <;> omega
        rw [show m i = (bucket32 A u (2 * (i.val : ℤ) + 1)).card from rfl, hbij,
            card_image_of_injOn (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)]
      have hcard_a : m 0 = (peers32 a).card := by
        have hza : liftOdd32 u a % 32 = 1 := by
          unfold liftOdd32; rw [hua]; simp [hua]
        have hbij : bucket32 A u 1 = (peers32 a).image (liftOdd32 u) := by
          ext w; simp only [bucket32, peers32, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hxm⟩
            refine ⟨x, ⟨hx, ?_⟩, rfl⟩
            have heq_u : (u * (x : ℤ)) % 32 = (u * (a : ℤ)) % 32 ∨ (u * (x : ℤ)) % 32 = (-(u * (a : ℤ))) % 32 := by
              have h1 := liftSigns32 u x
              rcases h1 with h1|h1 <;> rw [h1] at hxm <;> omega
            obtain ⟨v, _, hv⟩ := unit32 (u % 32).toNat (by omega)
            have hvu : (v * u) % 32 = 1 := by
              have hnon : 0 ≤ u % 32 := by omega
              rw [Int.toNat_of_nonneg hnon, Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at hv
              exact hv
            have cancel (p q : ℤ) (hpq : (u * p) % 32 = (u * q) % 32) : p % 32 = q % 32 := by
              have aux (t : ℤ) : (v * (u * t)) % 32 = t % 32 := by
                rw [← mul_assoc, Int.mul_emod, hvu, one_mul, Int.emod_emod]
              rw [← aux p, ← aux q, Int.mul_emod v (u * p), Int.mul_emod v (u * q), hpq]
            rcases heq_u with h1 | h1
            · exact Or.inl (cancel x a h1)
            · exact Or.inr (cancel x (-a) (by rw [mul_neg]; exact h1))
          · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            have huxa : (u * (x : ℤ)) % 32 = 1 ∨ (u * (x : ℤ)) % 32 = 31 := by
              rw [Int.mul_emod u x]
              rcases hxa with h1 | h1
              · left; rw [h1, ← Int.mul_emod, hua]
              · right; rw [h1, ← Int.mul_emod, mul_neg]; omega
            unfold liftOdd32
            rcases huxa with h1 | h1
            · rw [h1]; simp [h1]
            · rw [h1]; simp only [show ¬(31 : ℤ) < 16 by decide, ↓reduceIte]; omega
        rw [show m 0 = (bucket32 A u 1).card from rfl, hbij,
            card_image_of_injOn (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)]
      rw [hcard_b, hcard_a]; exact hmax b hb
    · rw [not_nonempty_iff_eq_empty] at hne
      change (bucket32 A u (2 * (i.val : ℤ) + 1)).card ≤ m 0
      rw [hne, card_empty]; exact Nat.zero_le _
  by_cases hm9 : m 0 = 9
  · -- All 9 elements are in class 1 mod 32, hence ≡ 1 mod 8
    apply oneClass9 A hc u hu_ne
    intro x hx
    have hsub : bucket32 A u 1 ⊆ A.image (liftOdd32 u) := filter_subset _ _
    have heq_set : bucket32 A u 1 = A.image (liftOdd32 u) := by
      apply eq_of_subset_of_card_le hsub
      rw [card_image_of_injOn (fun p hp q hq => hsep p hp q hq), hc]
      exact hm9.ge
    have hmem : liftOdd32 u x ∈ bucket32 A u 1 := heq_set ▸ mem_image_of_mem _ hx
    have hmod : liftOdd32 u x % 32 = 1 := (mem_filter.mp hmem).2
    rcases liftSigns32 u x with h1 | h1 <;> rw [h1] at hmod <;> omega
  · have hm0_le8 : m 0 ≤ 8 := by
      have : m 0 ≤ ∑ i : Fin 8, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
      omega
    have hm0_ge2 : 2 ≤ m 0 := by
      have hle : (∑ i : Fin 8, m i) ≤ ∑ _i : Fin 8, m 0 := sum_le_sum fun i _ => hm_le i
      rw [hsum_m, sum_const, smul_eq_mul] at hle; simp at hle; omega
    have hchk := List.all_eq_true.mp checkH9All_ok (m 0 - 2) (List.mem_range.mpr (by omega))
    have hm0_eq : m 0 - 2 + 2 = m 0 := by omega
    rw [hm0_eq] at hchk
    obtain ⟨req, hreq, hle_req⟩ := checkH9All_sound 7 (9 - m 0) (m 0) [m 0] rfl hchk m
      (by intro i hi; simp at hi; subst hi; rfl)
      (by intro i _; exact hm_le i)
      (by
        have hpart : (∑ i : Fin 8, m i) = m 0 + ∑ i ∈ univ.filter (fun i : Fin 8 => 1 ≤ i.val), m i := by
          rw [Fin.sum_univ_succ,
              show univ.filter (fun i : Fin 8 => 1 ≤ i.val) = univ.image Fin.succ by decide +kernel,
              sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
        simp only [List.length_singleton]; omega)
    exact h9Reqs_sound req hreq A u hle_req

#print axioms H9
end H17Proof
