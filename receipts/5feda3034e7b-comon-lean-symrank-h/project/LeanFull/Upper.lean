import LeanFull.Defs

/-!
# Upper bounds (Propositions 6 and 7 of the note, order 5, `δ₄`)

* `sym_upper`: a symmetric decomposition with 10 terms (Proposition 7, second line):
  `H = ∑_{j=-4}^{4} ([t⁴] L_j) (1, j, j²)^{⊗5} - 820 (0,0,1)^{⊗5}`.
* `cp_upper`: a CP decomposition with 9 terms (Proposition 6):
  `H = ∑_{j=-4}^{4} (1, j, j²)^{⊗4} ⊗ w_j` with `w_j = ([t⁴]L_j, [t³]L_j, [t²]L_j)`.
-/

open Finset

namespace Comon

/-- The weights `[t⁴] L_j` for the nodes `j = -4, …, 4`, then the weight `-820` of `(0,0,1)^{⊗5}`. -/
noncomputable def symWeight : Fin 10 → ℝ :=
  ![7/5760, -1/60, 169/1440, -61/180, 91/192, -61/180, 169/1440, -1/60, 7/5760, -820]

/-- The vectors: `(1, j, j²)` for the node `j = (index) - 4`, and `(0,0,1) = (0^2, 0^1, 0^0)` last. -/
noncomputable def symVec (j : Fin 10) (k : Fin 3) : ℝ :=
  if (j : ℕ) < 9 then ((j : ℝ) - 4) ^ (k : ℕ) else 0 ^ (2 - (k : ℕ))

lemma symVec_last : symVec 9 = ![0, 0, 1] := by
  funext k; fin_cases k <;> simp [symVec]

lemma sym_entry (i : Fin 5 → Fin 3) (j : Fin 10) :
    ∏ l, symVec j (i l) =
      if (j : ℕ) < 9 then ((j : ℝ) - 4) ^ (∑ l, (i l : ℕ)) else 0 ^ (∑ l, (2 - (i l : ℕ))) := by
  unfold symVec
  split_ifs <;> exact Finset.prod_pow_eq_pow_sum _ _ _

theorem sym_upper : HasSymDecomp H 10 := by
  refine ⟨symWeight, symVec, fun i => ?_⟩
  simp only [sym_entry]
  have h1 : (∑ l, (i l : ℕ)) + ∑ l, (2 - (i l : ℕ)) = 10 := by
    simp only [Fin.sum_univ_five]
    have h0 := (i 0).isLt; have h1 := (i 1).isLt; have h2 := (i 2).isLt
    have h3 := (i 3).isLt; have h4 := (i 4).isLt
    omega
  simp only [H, hankel]
  generalize (∑ l, (i l : ℕ)) = s at h1 ⊢
  generalize (∑ l, (2 - (i l : ℕ))) = t at h1 ⊢
  have hs : s ≤ 10 := by omega
  obtain rfl : t = 10 - s := by omega
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, symWeight]
  interval_cases s <;> simp <;> norm_num

/-- The last CP factors `w_j = ([t⁴]L_j, [t³]L_j, [t²]L_j)` for the nodes `j = -4, …, 4`
(Table 1 of the note, right block). -/
noncomputable def cpLast : Fin 9 → Fin 3 → ℝ :=
  ![![7/5760, -7/1440, -1/1120], ![-1/60, 1/20, 4/315], ![169/1440, -169/720, -1/10],
    ![-61/180, 61/180, 4/5], ![91/192, 0, -205/144], ![-61/180, -61/180, 4/5],
    ![169/1440, 169/720, -1/10], ![-1/60, -1/20, 4/315], ![7/5760, 7/1440, -1/1120]]

/-- The CP factors: `(1, j, j²)` in the first four slots, `w_j` in the last. -/
noncomputable def cpFactor (j : Fin 9) (l : Fin 5) (k : Fin 3) : ℝ :=
  if (l : ℕ) < 4 then ((j : ℝ) - 4) ^ (k : ℕ) else cpLast j k

lemma cp_entry (i : Fin 5 → Fin 3) (j : Fin 9) :
    ∏ l, cpFactor j l (i l) =
      ((j : ℝ) - 4) ^ (∑ l : Fin 4, (i (Fin.castSucc l) : ℕ)) * cpLast j (i 4) := by
  rw [Fin.prod_univ_castSucc]
  simp only [cpFactor, Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem cp_upper : HasCPDecomp H 9 := by
  refine ⟨cpFactor, fun i => ?_⟩
  simp only [cp_entry]
  have hsplit : ∑ l, (i l : ℕ) = (∑ l : Fin 4, (i (Fin.castSucc l) : ℕ)) + (i 4 : ℕ) := by
    rw [Fin.sum_univ_castSucc]; rfl
  simp only [H, hankel]
  rw [hsplit]
  have hs : (∑ l : Fin 4, (i (Fin.castSucc l) : ℕ)) ≤ 8 := by
    simp only [Fin.sum_univ_four]
    have h0 := (i 0).isLt; have h1 := (i 1).isLt; have h2 := (i 2).isLt; have h3 := (i 3).isLt
    simp only [Fin.castSucc] at *
    omega
  generalize (∑ l : Fin 4, (i (Fin.castSucc l) : ℕ)) = s at hs ⊢
  generalize i 4 = k
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cpLast]
  interval_cases s <;> fin_cases k <;> simp <;> norm_num

end Comon
