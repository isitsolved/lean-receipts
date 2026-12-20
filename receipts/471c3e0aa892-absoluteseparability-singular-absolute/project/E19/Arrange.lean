import E19.Local

/-!
# Simultaneous row support

The determinant pencil supplies a singular summand. A second singular
value decomposition, just on the lower two coordinates, leaves the first
row fixed and removes the two unwanted entries of the other summand.
-/
noncomputable section
namespace E19.Factors
open Matrix Frames Pencil
open scoped ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

def pad (U : Mat Two) : Mat Three := Matrix.of fun i j =>
  Fin.cases (if j = 0 then 1 else 0) (fun k => Fin.cases 0 (U k) j) i

def corner (A : Mat Three) : Mat Two := Matrix.of fun i j => A i.succ j.succ

@[simp] theorem pad_zero_zero (U : Mat Two) : pad U 0 0 = 1 := rfl
@[simp] theorem pad_zero_succ (U : Mat Two) (j : Two) : pad U 0 j.succ = 0 := by simp [pad]
@[simp] theorem pad_succ_zero (U : Mat Two) (i : Two) : pad U i.succ 0 = 0 := rfl
@[simp] theorem pad_succ_succ (U : Mat Two) (i j : Two) : pad U i.succ j.succ = U i j := rfl

theorem pad_unitary {U : Mat Two} (h : U ∈ unitaryGroup Two ℂ) :
    pad U ∈ unitaryGroup Three ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rename_i i
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero i)]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rename_i i j
    have e := congrArg (fun M : Mat Two => M i j) (right h)
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using e

theorem pad_row (U : Mat Two) (A : Mat Three) : (pad U * A) 0 = A 0 := by
  funext j
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem pad_first {A : Mat Three} {a : ℝ} (h : A 0 = a • basisVec 0) (U : Mat Two) :
    (A * pad U) 0 = a • basisVec 0 := by
  funext j
  cases j using Fin.cases <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, h, basisVec]

theorem corner_mul (L R : Mat Two) (A : Mat Three) :
    corner (pad L * A * pad R) = L * corner A * R := by
  ext i j
  simp [corner, Matrix.mul_apply, Fin.sum_univ_succ]

theorem arranged_corner {A B : Mat Three} {a : ℝ}
    (ha : A 0 = 0) (hb : B 0 = a • basisVec 0) :
    ∃ L R : Mat Three, L ∈ unitaryGroup Three ℂ ∧ R ∈ unitaryGroup Three ℂ ∧
      Arranged (L*A*R) (L*B*R) a := by
  obtain ⟨L,R,d,hL,hR,_,he⟩ := svd (corner B)
  refine ⟨pad L, pad R, pad_unitary hL, pad_unitary hR,
    row_zero ((pad_row L A).trans ha) _, pad_first ((pad_row L B).trans hb) _, ?_⟩
  intro i hi j hj hne
  cases i using Fin.cases
  · exact (hi rfl).elim
  cases j using Fin.cases
  · exact (hj rfl).elim
  rename_i i j
  have hij : i ≠ j := fun e => hne (congrArg Fin.succ e.symm)
  change corner (pad L * B * pad R) i j = 0
  rw [corner_mul, he, diagonal_apply_ne _ hij]

theorem arrange (A B : Mat Three) :
    ∃ (U V X Y : Mat Three) (a : ℝ), U ∈ unitaryGroup Three ℂ ∧ V ∈ unitaryGroup Three ℂ ∧
      Arranged X Y a ∧ joint X Y = (U ⊗ₖ Vᵀ) * joint A B * (U ⊗ₖ Vᵀ)ᴴ := by
  obtain ⟨C,D,x,he,hx,hz⟩ := Pencil.left_null A B
  obtain ⟨U,hu,ha⟩ := null_frame C x 0 hx hz
  obtain ⟨V,a,hv,_,hb⟩ := align_row (U*D) 0
  obtain ⟨L,R,hl,hr,h⟩ := arranged_corner (row_zero ha V) hb
  refine ⟨L*U, V*R, _, _, a, mul_mem hl hu, mul_mem hv hr, h, ?_⟩
  rw [← he, ← joint_action]
  simp only [Matrix.mul_assoc]

end E19.Factors
