import MenageCycles
import MenageWords

open Polynomial
open scoped Polynomial
namespace Menage

private noncomputable def pathWeight {m : ℕ} (M : Matrix State State ℤ[X])
    (a b : State) (w : Fin m → State) :=
  ∏ i : Fin (m+1), M (Fin.cons (α:=fun _ => State) a w i) (Fin.snoc (α:=fun _ => State) w b i)

private theorem path_cons {m : ℕ} (M : Matrix State State ℤ[X]) (a b c : State)
    (w : Fin m → State) :
    pathWeight M a b (Fin.cons c w) = M a c * pathWeight M c b w := by
  unfold pathWeight
  rw [Fin.prod_univ_succ, ←Fin.cons_snoc_eq_snoc_cons]
  simp

private theorem sum_paths (M : Matrix State State ℤ[X]) (m : ℕ) (a b : State) :
    ∑ w : Fin m → State, pathWeight M a b w = (M^(m+1)) a b := by
  induction m generalizing a b with
  | zero =>
    simp [pathWeight, Fin.snoc]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => State)).sum_comp,
      Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro c _
    change (∑ w, pathWeight M a b (Fin.cons c w)) = _
    simp_rw [path_cons, ←Finset.mul_sum, ih]

theorem cycle_partition_trace (M : Matrix State State ℤ[X]) {m : ℕ} (hm : 0 < m) :
    (∑ w : Fin m → State, ∏ i, M (w i) (w (finRotate m i))) = (M^m).trace := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [←(Fin.consEquiv (fun _ : Fin (m+1) => State)).sum_comp, Fintype.sum_prod_type]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro a _
  change _ = (M^(m+1)) a a
  rw [← sum_paths M m a a]
  apply Finset.sum_congr rfl
  intro w _
  change _ = ∏ i, M (Fin.cons (α:=fun _ => State) a w i) (Fin.snoc (α:=fun _ => State) w a i)
  rw [Fin.snoc_eq_cons_rotate]
  rfl

def stepPerm (d m : ℕ) : Equiv.Perm (Fin m × Fin d) :=
  (finRotate m).prodCongr (Equiv.refl _)

theorem step_ne {d m : ℕ} (hm : 2 ≤ m) (i : Fin m × Fin d) : stepPerm d m i ≠ i := by
  intro h
  have hv : (finRotate m i.1).val=i.1.val := congrArg (fun j : Fin m × Fin d => j.1.val) h
  rw [finRotate_val hm] at hv
  have hlt:=i.1.isLt
  by_cases hh : i.1.val+1 < m
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have he : i.1.val+1=m := by omega
    rw [he, Nat.mod_self] at hv
    omega

/-- The sum over independent cycle words factors, one trace per component. -/
theorem rook_product_trace {d m : ℕ} (hm : 2 ≤ m) :
    rookPoly (board (stepPerm d m)) = (((Matrix.of transition)^m).trace)^d := by
  rw [rook_board_eq_words _ (step_ne hm), ←cycle_partition_trace _ (by omega : 0 < m)]
  let a : (Fin d → Fin m → State) ≃ (Fin m × Fin d → State) :=
    (Equiv.curry (Fin d) (Fin m) State).symm.trans
      ((Equiv.prodComm (Fin d) (Fin m)).arrowCongr (Equiv.refl State))
  rw [←a.sum_comp]
  have hprod : ((∑ w : Fin m → State, ∏ i, transition (w i) (w (finRotate m i)))^d) =
      ∏ _ : Fin d, ∑ w : Fin m → State, ∏ i, transition (w i) (w (finRotate m i)) := by simp
  simp only [Matrix.of_apply] at *
  rw [hprod, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  rfl

end Menage
