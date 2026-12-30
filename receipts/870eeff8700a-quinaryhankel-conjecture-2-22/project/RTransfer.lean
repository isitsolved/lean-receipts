import RCore
import Mathlib.Data.ZMod.Basic

/-!
# Precision gain for odd-entry matrices

Subtract one fixed row from each of the other rows, dividing each resulting
row by two. Congruence modulo eight then gives two more bits of precision
than the common factor of the determinants.
-/
namespace FiveHan

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def reduced (A : Matrix ι ι ℤ) (z : ι) (s : Finset ι) :
    Matrix ι ι ℤ := fun i j => if i ∈ s then (A i j - A z j) / 2 else A i j

private theorem reduce_rows (A : Matrix ι ι ℤ)
    (ho : ∀ i j, A i j ≡ 1 [ZMOD 2]) (z : ι) (s : Finset ι) (hz : z ∉ s) :
    A.det = 2^s.card * (reduced A z s).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h : reduced A z ∅ = A := by ext i j; simp [reduced]
    simp [h]
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, not_or] at hz
    obtain ⟨hne,hs⟩ := hz
    let B := reduced A z s
    let C := reduced A z (insert i s)
    have hc : B i + (-1 : ℤ) • B z = (2 : ℤ) • C i := by
      funext j
      have h := ho i j
      have g := ho z j
      unfold Int.ModEq at h g
      simp [B, C, reduced, hi, hs]
      omega
    have hu : B.updateRow i (C i) = C := by
      ext k j
      by_cases hk : k = i
      · subst k; simp
      · simp [B, C, reduced, hk]
    have hd := Matrix.det_updateRow_add_smul_self B (Ne.symm hne) (-1 : ℤ)
    rw [hc, Matrix.det_updateRow_smul, hu] at hd
    rw [ih hs, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
    exact congrArg (fun x => (2:ℤ)^s.card * x) hd.symm

private theorem det_mod_four (A B : Matrix ι ι ℤ)
    (h : ∀ i j, A i j ≡ B i j [ZMOD 4]) : A.det ≡ B.det [ZMOD 4] := by
  let f := Int.castRingHom (ZMod 4)
  have e : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    exact (ZMod.intCast_eq_intCast_iff (A i j) (B i j) 4).mpr (h i j)
  apply (ZMod.intCast_eq_intCast_iff A.det B.det 4).mp
  change f A.det = f B.det
  rw [RingHom.map_det, RingHom.map_det, e]

theorem odd_det_transfer {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (ho : ∀ i j, A i j ≡ 1 [ZMOD 2])
    (he : ∀ i j, A i j ≡ B i j [ZMOD 8]) :
    A.det ≡ B.det [ZMOD (2:ℤ)^(n+1)] := by
  let z : Fin n := ⟨0, hn⟩
  let s := Finset.univ.erase z
  have hz : z ∉ s := Finset.notMem_erase _ _
  have hs : s.card = n - 1 := by
    rw [show s = Finset.univ.erase z from rfl, Finset.card_erase_of_mem (Finset.mem_univ z)]
    simp
  have hb : ∀ i j, B i j ≡ 1 [ZMOD 2] :=
    fun i j => ((he i j).symm.of_dvd (by decide : (2:ℤ) ∣ 8)).trans (ho i j)
  have hr : (reduced A z s).det ≡ (reduced B z s).det [ZMOD 4] := by
    apply det_mod_four
    intro i j
    have h := he i j
    have g := he z j
    unfold Int.ModEq at *
    simp only [reduced]
    split <;> omega
  rw [reduce_rows A ho z s hz, reduce_rows B hb z s hz, hs]
  have hp : (2:ℤ)^(n+1) = (2:ℤ)^(n-1) * 4 := by
    rw [show n + 1 = n-1+2 by omega, pow_add]
    ring
  rw [hp]
  exact hr.mul_left'

end FiveHan
