import LeanFull.Defs

/-!
# Upper bounds for Theorem 1 (order 6, `δ₆`): Propositions 6 and 7 of the note

* `sym_upper6`: `H6 = ∑_{j=-5}^{5} ([t⁶] L_j) (1, j, j²)^{⊗6} - 7645 (0,0,1)^{⊗6}` (12 terms).
* `cp_upper6`: `H6 = ∑_{j=-5}^{5} (1, j, j²)^{⊗5} ⊗ w_j`, `w_j = ([t⁶]L_j, [t⁵]L_j, [t⁴]L_j)` (11 terms).
The rational data are those of the note's data file (Table 1, left block).
-/

open Finset

namespace Comon

noncomputable def symWeight6 : Fin 12 → ℝ :=
  ![13/172800, -19/17280, 29/3840, -13/480, 323/5760, -341/4800, 323/5760, -13/480, 29/3840, -19/17280, 13/172800, -7645]

/-- `(1, j, j²)` for the node `j = (index) - 5`, and `(0,0,1) = (0^2, 0^1, 0^0)` last. -/
noncomputable def symVec6 (j : Fin 12) (k : Fin 3) : ℝ :=
  if (j : ℕ) < 11 then ((j : ℝ) - 5) ^ (k : ℕ) else 0 ^ (2 - (k : ℕ))

lemma symVec6_last : symVec6 11 = ![0, 0, 1] := by
  funext k; fin_cases k <;> simp [symVec6]

lemma sym_entry6 (i : Fin 6 → Fin 3) (j : Fin 12) :
    ∏ l, symVec6 j (i l) =
      if (j : ℕ) < 11 then ((j : ℝ) - 5) ^ (∑ l, (i l : ℕ)) else 0 ^ (∑ l, (2 - (i l : ℕ))) := by
  unfold symVec6
  split_ifs <;> exact Finset.prod_pow_eq_pow_sum _ _ _

theorem sym_upper6 : HasSymDecomp H6 12 := by
  refine ⟨symWeight6, symVec6, fun i => ?_⟩
  simp only [sym_entry6]
  have h1 : (∑ l, (i l : ℕ)) + ∑ l, (2 - (i l : ℕ)) = 12 := by
    simp only [Fin.sum_univ_six]
    have h0 := (i 0).isLt; have h1 := (i 1).isLt; have h2 := (i 2).isLt
    have h3 := (i 3).isLt; have h4 := (i 4).isLt; have h5 := (i 5).isLt
    omega
  simp only [H6, hankel]
  generalize (∑ l, (i l : ℕ)) = s at h1 ⊢
  generalize (∑ l, (2 - (i l : ℕ))) = t at h1 ⊢
  have hs : s ≤ 12 := by omega
  obtain rfl : t = 12 - s := by omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, symWeight6]
  interval_cases s <;> simp <;> norm_num

noncomputable def cpLast6 : Fin 11 → Fin 3 → ℝ :=
  ![![13/172800, -13/34560, -41/181440],
    ![-19/17280, 19/4320, 1261/362880],
    ![29/3840, -29/1280, -541/20160],
    ![-13/480, 13/240, 4369/30240],
    ![323/5760, -323/5760, -1669/4320],
    ![-341/4800, 0, 1529/2880],
    ![323/5760, 323/5760, -1669/4320],
    ![-13/480, -13/240, 4369/30240],
    ![29/3840, 29/1280, -541/20160],
    ![-19/17280, -19/4320, 1261/362880],
    ![13/172800, 13/34560, -41/181440]]

noncomputable def cpFactor6 (j : Fin 11) (l : Fin 6) (k : Fin 3) : ℝ :=
  if (l : ℕ) < 5 then ((j : ℝ) - 5) ^ (k : ℕ) else cpLast6 j k

lemma cp_entry6 (i : Fin 6 → Fin 3) (j : Fin 11) :
    ∏ l, cpFactor6 j l (i l) =
      ((j : ℝ) - 5) ^ (∑ l : Fin 5, (i (Fin.castSucc l) : ℕ)) * cpLast6 j (i 5) := by
  rw [Fin.prod_univ_castSucc]
  simp only [cpFactor6, Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem cp_upper6 : HasCPDecomp H6 11 := by
  refine ⟨cpFactor6, fun i => ?_⟩
  simp only [cp_entry6]
  have hsplit : ∑ l, (i l : ℕ) = (∑ l : Fin 5, (i (Fin.castSucc l) : ℕ)) + (i 5 : ℕ) := by
    rw [Fin.sum_univ_castSucc]; rfl
  simp only [H6, hankel]
  rw [hsplit]
  have hs : (∑ l : Fin 5, (i (Fin.castSucc l) : ℕ)) ≤ 10 := by
    simp only [Fin.sum_univ_five]
    have h0 := (i 0).isLt; have h1 := (i 1).isLt; have h2 := (i 2).isLt; have h3 := (i 3).isLt
    have h4 := (i 4).isLt
    simp only [Fin.castSucc] at *
    omega
  generalize (∑ l : Fin 5, (i (Fin.castSucc l) : ℕ)) = s at hs ⊢
  generalize i 5 = k
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cpLast6]
  interval_cases s <;> fin_cases k <;> simp <;> norm_num

end Comon
