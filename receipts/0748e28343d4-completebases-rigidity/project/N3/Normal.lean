import N3.Basic

/-!
# A common coordinate system for every complete or partial family

Put the reference basis in standard position, fix one column of a second
basis, then fix the top entry of every other column. These changes are
unitary and preserve the full set of pairwise overlaps.
-/

noncomputable section
namespace N3
open Matrix

def root (d : ℕ) : ℂ := Real.sqrt d

theorem root_sq (d : ℕ) : root d ^ 2 = d := by
  rw [root, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem root_star (d : ℕ) : star (root d) = root d := by simp [root]

theorem root_ne {d : ℕ} (h : 0 < d) : root d ≠ 0 := by
  intro e
  have t := root_sq d
  rw [e, zero_pow (by decide)] at t
  exact h.ne' (by exact_mod_cast t.symm)

theorem normSq_root (d : ℕ) : Complex.normSq (root d) = d := by
  rw [root, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]

variable {D I : Type} [Fintype D] [DecidableEq D] {B : I → Mat D}

structure Normal (B : I → Mat D) (r s : I) (e : D) : Prop where
  different : r ≠ s
  first : B r = 1
  row : ∀ i, r ≠ i → ∀ b, B i e b = (root (Fintype.card D))⁻¹
  column : ∀ a, B s a e = (root (Fintype.card D))⁻¹

theorem diagonal_unitary {f : D → ℂ} (hf : ∀ a, Complex.normSq (f a) = 1) :
    diagonal f ∈ unitaryGroup D ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (diagonal f)ᴴ * diagonal f = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  have he : (fun i => star f i * f i) = fun _ : D => (1 : ℂ) := by
    funext i
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hf, Complex.ofReal_one]
  rw [he, diagonal_one]

theorem IsMUB.change (h : IsMUB B) {U : Mat D} (hu : U ∈ unitaryGroup D ℂ)
    {f : I → D → ℂ} (hf : ∀ i a, Complex.normSq (f i a) = 1) :
    IsMUB (fun i => U * B i * diagonal (f i)) where
  unitary i := mul_mem (mul_mem hu (h.unitary i)) (diagonal_unitary (hf i))
  unbiased i j hij a b := by
    have he : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    have hs : (U * B i)ᴴ * (U * B j) = (B i)ᴴ * B j := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, he, Matrix.one_mul]
    change Complex.normSq (((U * B i * diagonal (f i))ᴴ * (U * B j * diagonal (f j))) a b) = _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U * B i)ᴴ, hs,
      diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply, Complex.star_def,
      map_mul, Complex.normSq_conj, map_mul, hf, hf, one_mul, mul_one, h.unbiased i j hij]

private theorem cancel {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : Complex.normSq z = (d : ℝ)⁻¹) :
    root d * star z * z = (root d)⁻¹ := by
  have ne := root_ne hd
  rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    hz, Complex.ofReal_inv, Complex.ofReal_natCast, ← root_sq]
  field_simp

theorem IsMUB.normalize (h : IsMUB B) (r s : I) (hrs : r ≠ s) (e : D) :
    ∃ C : I → Mat D, IsMUB C ∧ Normal C r s e := by
  classical
  let n := Fintype.card D
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨e⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let V (i : I) := (B r)ᴴ * B i
  let t (a : D) := root n * star (V s a e)
  let U := diagonal t * (B r)ᴴ
  have ht (a : D) : Complex.normSq (t a) = 1 := by
    unfold t V
    rw [map_mul, normSq_root, Complex.star_def, Complex.normSq_conj, h.unbiased r s hrs]
    exact mul_inv_cancel₀ hn'
  have hu : U ∈ unitaryGroup D ℂ := by
    apply mul_mem (diagonal_unitary ht)
    apply mem_unitaryGroup_iff.mpr
    change (B r)ᴴ * ((B r)ᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (h.unitary r)
  have ub (i : I) (a b : D) : (U * B i) a b = t a * V i a b := by
    rw [show U = diagonal t * (B r)ᴴ from rfl, Matrix.mul_assoc, diagonal_mul]
  have us (a : D) : (U * B s) a e = (root n)⁻¹ := by
    rw [ub]
    exact cancel hn (h.unbiased r s hrs a e)
  have hv (i : I) (hi : r ≠ i) (b : D) : Complex.normSq ((U * B i) e b) = (n : ℝ)⁻¹ := by
    rw [ub, map_mul, ht, one_mul]
    exact h.unbiased r i hi e b
  let f (i : I) (b : D) := if r = i then star (t b) else root n * star ((U * B i) e b)
  have hf (i : I) (b : D) : Complex.normSq (f i b) = 1 := by
    unfold f
    split
    · rw [Complex.star_def, Complex.normSq_conj, ht]
    · rename_i hi
      rw [map_mul, Complex.star_def, Complex.normSq_conj, hv i hi, normSq_root, mul_inv_cancel₀ hn']
  refine ⟨_, h.change hu hf, hrs, ?_, ?_, ?_⟩
  · have hr : (B r)ᴴ * B r = 1 := mem_unitaryGroup_iff'.mp (h.unitary r)
    change U * B r * diagonal (f r) = 1
    have fr : f r = star t := by ext b; simp [f]
    rw [fr, show U = diagonal t * (B r)ᴴ from rfl, Matrix.mul_assoc _ _ (B r),
      hr, Matrix.mul_one, ← diagonal_conjTranspose]
    exact mem_unitaryGroup_iff.mp (diagonal_unitary ht)
  · intro i hi b
    rw [mul_diagonal, show f i b = root n * star ((U * B i) e b) from if_neg hi, mul_comm]
    exact cancel hn (hv i hi b)
  · intro a
    have fs : f s e = 1 := by
      unfold f
      rw [if_neg hrs, us, star_inv₀, root_star, mul_inv_cancel₀ (root_ne hn)]
    rw [mul_diagonal, fs, mul_one, us]

end N3
