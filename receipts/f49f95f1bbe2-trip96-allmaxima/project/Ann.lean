import Formula
import Vanish
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Trip.A486
theorem valAt0 (k : Nat) (h : 100 ≤ 28*k+14) :
    (M f (28*k+14) : Int) = term0 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+14) : t = term0 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann0 (k : Nat) :
    sumTerms (fun i => term0 (k+i)) poly2 0 = 0 := by
  simp only [term0,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hshift
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt1 (k : Nat) (h : 100 ≤ 28*k+28) :
    (M f (28*k+28) : Int) = term1 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+28) : t = term1 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann1 (k : Nat) :
    sumTerms (fun i => term1 (k+i)) poly2 0 = 0 := by
  simp only [term1,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt2 (k : Nat) (h : 100 ≤ 14*k+29) :
    (M f (14*k+29) : Int) = term2 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+29) : t = term2 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann2 (k : Nat) :
    sumTerms (fun i => term2 (k+i)) poly1 0 = 0 := by
  simp only [term2,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt3 (k : Nat) (h : 100 ≤ 28*k+58) :
    (M f (28*k+58) : Int) = term3 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+58) : t = term3 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann3 (k : Nat) :
    sumTerms (fun i => term3 (k+i)) poly2 0 = 0 := by
  simp only [term3,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt4 (k : Nat) (h : 100 ≤ 28*k+72) :
    (M f (28*k+72) : Int) = term4 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+72) : t = term4 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann4 (k : Nat) :
    sumTerms (fun i => term4 (k+i)) poly2 0 = 0 := by
  simp only [term4,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt5 (k : Nat) (h : 100 ≤ 14*k+17) :
    (M f (14*k+17) : Int) = term5 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+17) : t = term5 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann5 (k : Nat) :
    sumTerms (fun i => term5 (k+i)) poly1 0 = 0 := by
  simp only [term5,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt6 (k : Nat) (h : 100 ≤ 14*k+4) :
    (M f (14*k+4) : Int) = term6 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+4) : t = term6 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann6 (k : Nat) :
    sumTerms (fun i => term6 (k+i)) poly1 0 = 0 := by
  simp only [term6,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hshift
  exact hconst _
theorem valAt7 (k : Nat) (h : 100 ≤ 28*k+47) :
    (M f (28*k+47) : Int) = term7 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+47) : t = term7 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann7 (k : Nat) :
    sumTerms (fun i => term7 (k+i)) poly2 0 = 0 := by
  simp only [term7,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt8 (k : Nat) (h : 100 ≤ 28*k+61) :
    (M f (28*k+61) : Int) = term8 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+61) : t = term8 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann8 (k : Nat) :
    sumTerms (fun i => term8 (k+i)) poly2 0 = 0 := by
  simp only [term8,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt9 (k : Nat) (h : 100 ≤ 56*k+34) :
    (M f (56*k+34) : Int) = term9 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 56*k+34) : t = term9 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann9 (k : Nat) :
    sumTerms (fun i => term9 (k+i)) poly4 0 = 0 := by
  simp only [term9,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 4) ?_ van4
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt10 (k : Nat) (h : 100 ≤ 56*k+48) :
    (M f (56*k+48) : Int) = term10 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 56*k+48) : t = term10 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann10 (k : Nat) :
    sumTerms (fun i => term10 (k+i)) poly4 0 = 0 := by
  simp only [term10,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 4) ?_ van4
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt11 (k : Nat) (h : 100 ≤ 56*k+62) :
    (M f (56*k+62) : Int) = term11 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 56*k+62) : t = term11 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann11 (k : Nat) :
    sumTerms (fun i => term11 (k+i)) poly4 0 = 0 := by
  simp only [term11,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 4) ?_ van4
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt12 (k : Nat) (h : 100 ≤ 56*k+76) :
    (M f (56*k+76) : Int) = term12 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 56*k+76) : t = term12 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann12 (k : Nat) :
    sumTerms (fun i => term12 (k+i)) poly4 0 = 0 := by
  simp only [term12,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 4) ?_ van4
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt13 (k : Nat) (h : 100 ≤ 14*k+7) :
    (M f (14*k+7) : Int) = term13 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+7) : t = term13 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann13 (k : Nat) :
    sumTerms (fun i => term13 (k+i)) poly1 0 = 0 := by
  simp only [term13,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hshift
  exact hconst _
theorem valAt14 (k : Nat) (h : 100 ≤ 14*k+22) :
    (M f (14*k+22) : Int) = term14 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+22) : t = term14 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann14 (k : Nat) :
    sumTerms (fun i => term14 (k+i)) poly1 0 = 0 := by
  simp only [term14,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt15 (k : Nat) (h : 100 ≤ 42*k+37) :
    (M f (42*k+37) : Int) = term15 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+37) : t = term15 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann15 (k : Nat) :
    sumTerms (fun i => term15 (k+i)) poly3 0 = 0 := by
  simp only [term15,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt16 (k : Nat) (h : 100 ≤ 42*k+51) :
    (M f (42*k+51) : Int) = term16 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+51) : t = term16 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann16 (k : Nat) :
    sumTerms (fun i => term16 (k+i)) poly3 0 = 0 := by
  simp only [term16,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt17 (k : Nat) (h : 100 ≤ 42*k+65) :
    (M f (42*k+65) : Int) = term17 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+65) : t = term17 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann17 (k : Nat) :
    sumTerms (fun i => term17 (k+i)) poly3 0 = 0 := by
  simp only [term17,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt18 (k : Nat) (h : 100 ≤ 42*k+24) :
    (M f (42*k+24) : Int) = term18 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+24) : t = term18 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann18 (k : Nat) :
    sumTerms (fun i => term18 (k+i)) poly3 0 = 0 := by
  simp only [term18,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt19 (k : Nat) (h : 100 ≤ 42*k+38) :
    (M f (42*k+38) : Int) = term19 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+38) : t = term19 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann19 (k : Nat) :
    sumTerms (fun i => term19 (k+i)) poly3 0 = 0 := by
  simp only [term19,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt20 (k : Nat) (h : 100 ≤ 42*k+52) :
    (M f (42*k+52) : Int) = term20 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 42*k+52) : t = term20 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann20 (k : Nat) :
    sumTerms (fun i => term20 (k+i)) poly3 0 = 0 := by
  simp only [term20,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 3) ?_ van3
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  apply hfixed
  apply hshift
  exact hconst _
theorem valAt21 (k : Nat) (h : 100 ≤ 14*k+11) :
    (M f (14*k+11) : Int) = term21 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+11) : t = term21 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann21 (k : Nat) :
    sumTerms (fun i => term21 (k+i)) poly1 0 = 0 := by
  simp only [term21,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hshift
  exact hconst _
theorem valAt22 (k : Nat) (h : 100 ≤ 14*k+40) :
    (M f (14*k+40) : Int) = term22 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 14*k+40) : t = term22 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann22 (k : Nat) :
    sumTerms (fun i => term22 (k+i)) poly1 0 = 0 := by
  simp only [term22,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 1) ?_ van1
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt23 (k : Nat) (h : 100 ≤ 28*k+27) :
    (M f (28*k+27) : Int) = term23 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+27) : t = term23 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann23 (k : Nat) :
    sumTerms (fun i => term23 (k+i)) poly2 0 = 0 := by
  simp only [term23,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
theorem valAt24 (k : Nat) (h : 100 ≤ 28*k+41) :
    (M f (28*k+41) : Int) = term24 k := by
  have aux {n : Nat} {t : Int} (a : Formula n t) (e : n = 28*k+41) : t = term24 k := by
    cases a <;> rename_i j <;> try omega
    rw [show j = k by omega]
  exact aux (formula _ h) rfl
theorem ann24 (k : Nat) :
    sumTerms (fun i => term24 (k+i)) poly2 0 = 0 := by
  simp only [term24,val,play_cat,play_ys,play,mat,pow,evmm]
  refine scalar _ (d := 2) ?_ van2
  apply hfixed
  apply hshift
  apply hfixed
  apply hshift
  apply hfixed
  exact hconst _
end Trip.A486
