import E19.Schmidt
import E19.Band

/-!
# Separability when the partial transpose is singular

Sum the separable four-cell blocks over ordered pairs with a factor of
one half. The unused diagonal entries give nonnegative product terms.
In unequal dimensions, a remaining principal submatrix on the unused
second factor may have arbitrary off-diagonal entries. Its spectral
diameter is bounded by applying the PPT test to the flat Schmidt vector.

The theorem for square matrices is due to Yi Yu. The rectangular argument
appears in a Codex research note. See Minimum.md for references.
-/
noncomputable section
namespace E19.Minimum
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-! ## Separable squares and directed sums -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

omit [Fintype m] [Fintype n] in
theorem tensor_atom (i j : m) (k l : n) :
    atom i j ⊗ₖ atom k l = atom (i,k) (j,l) := by
  rw [atom,atom,single_kronecker_single,one_mul,atom]

theorem cell_separable (i : m) (k : n) : Separable (atom (i,k) (i,k)) := by
  rw [← tensor_atom]
  exact separable_product (atom_pos _) (atom_pos _)

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem paired (D : m → m → Joint m n) (h : ∀ i j, Separable (D i j + D j i)) :
    Separable (∑ i, ∑ j, D i j) := by
  have hs := Separable.sum Finset.univ (fun i => ∑ j, (D i j + D j i)) fun i _ =>
    Separable.sum Finset.univ _ fun j _ => h i j
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun i j => D j i)] at hs
  convert hs.scale (show 0 ≤ (1/2 : ℝ) by norm_num) using 1
  module

theorem pivot (i j : m) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a*b = c^2) :
    (a • atom i i + (-c) • atom i j + (-c) • atom j i + b • atom j j).PosSemidef := by
  have hr : Real.sqrt a * Real.sqrt b = c := by
    rw [← Real.sqrt_mul ha,he,Real.sqrt_sq hc]
  let x := Real.sqrt a • basisVec i - Real.sqrt b • basisVec j
  convert outer_pos x using 1
  rw [← outer_basis,← outer_basis,← outer_basis,← outer_basis]
  ext k l
  simp only [x,Matrix.add_apply,Matrix.smul_apply,outer_apply,Pi.sub_apply,Pi.smul_apply,
    Complex.real_smul,map_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_neg]
  have h₁ := congrArg Complex.ofReal (Real.sq_sqrt ha)
  have h₂ := congrArg Complex.ofReal (Real.sq_sqrt hb)
  have h₃ := congrArg Complex.ofReal hr
  rw [Complex.ofReal_pow] at h₁ h₂
  rw [Complex.ofReal_mul] at h₃
  rw [← h₁,← h₂,← h₃]
  ring

def halfEdge (i j : m) (u w : n) (a p c : ℝ) : Joint m n :=
  a • atom (i,u) (i,u) + p • atom (i,w) (i,w) + (-c) • atom (i,w) (j,u)

theorem small_square {a b c p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : c ≤ p) (hq : c ≤ q) (he : a*b = c^2) :
    Separable (block (0 : Two) 1 (Pair.top a p) ((-c) • atom 1 0) (Pair.top q b)) := by
  apply Pair.ppt_pair
  · have ht := ((((pivot ((0,1) : Two × Two) (1,0) hc hc hc (by ring)).add
        ((atom_pos (0,0)).smul ha)).add ((atom_pos (1,1)).smul hb)).add
        ((atom_pos (0,1)).smul (sub_nonneg.mpr hp))).add
        ((atom_pos (1,0)).smul (sub_nonneg.mpr hq))
    convert ht using 1
    simp only [block,Pair.top,conjTranspose_smul,star_trivial,atom_adj,
      kronecker_add,kronecker_smul,tensor_atom]
    module
  · have ht := ((pivot ((0,0) : Two × Two) (1,1) ha hb hc he).add
        ((atom_pos (0,1)).smul (hc.trans hp))).add ((atom_pos (1,0)).smul (hc.trans hq))
    convert ht using 1
    simp only [block,Pair.top,conjTranspose_smul,star_trivial,atom_adj,
      kronecker_add,kronecker_smul,tensor_atom]
    abel

theorem square (i j : m) (u w : n) {a b c p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : c ≤ p) (hq : c ≤ q) (he : a*b = c^2) :
    Separable (halfEdge i j u w a p c + halfEdge j i w u b q c) := by
  have h := block_map i j (incl u w) (small_square ha hb hc hp hq he)
  convert h using 1
  simp only [block,halfEdge,Pair.top,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,map_atom,incl_zero,incl_one,outer_basis,conjTranspose_smul,star_trivial,
    atom_adj,kronecker_add,kronecker_smul,tensor_atom]
  abel

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

def tile (X : Joint m n) (f : m ↪ n) (i j : m) : Joint m n :=
  pop X f i j • atom (i,f j) (i,f j) + (-charge X f i j) • atom (i,f j) (j,f i)

def inside (X : Joint m n) (f : m ↪ n) : Joint m n := ∑ i, ∑ j, tile X f i j

def directed (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i j : m) : Joint m n :=
  alloc X f s i j • atom (i,f i) (i,f i) + tile X f i j -
    (if j=i then pop X f i i • atom (i,f i) (i,f i) else 0)

omit [Fintype m] [Fintype n] in
theorem directed_self (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i : m) :
    directed X f s i i = 0 := by
  simp [directed,alloc,tile,no_loop]

omit [Fintype m] [Fintype n] in
theorem directed_edge (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (hij : i ≠ j) :
    directed X f s i j =
      halfEdge i j (f i) (f j) (alloc X f s i j) (pop X f i j) (charge X f i j) := by
  rw [directed,if_neg hij.symm,sub_zero,tile,halfEdge,add_assoc]

theorem Kernel.edge (h : Kernel X f s) (i j : m) :
    Separable (directed X f s i j + directed X f s j i) := by
  by_cases hij : i=j
  · subst j
    rw [directed_self,add_zero]
    exact Separable.zero
  rw [directed_edge _ _ _ hij,directed_edge _ _ _ (Ne.symm hij),charge_symm h.pos.isHermitian f j i]
  exact square i j (f i) (f j) (h.budget i j).1 (h.budget j i).1 (h.range i j).1
    (h.range i j).2 (by rw [charge_symm h.pos.isHermitian]; exact (h.range j i).2)
    (h.budget i j).2

omit [Fintype n] in
theorem row_total (X : Joint m n) (f : m ↪ n) (s : m → ℝ) (i : m) :
    (∑ j, directed X f s i j) +
      (pop X f i i - ∑ j, alloc X f s i j) • atom (i,f i) (i,f i) = ∑ j, tile X f i j := by
  simp only [directed,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,sub_smul]
  abel

theorem Kernel.inside (h : Kernel X f s) : Separable (Minimum.inside X f) := by
  have hs := paired (directed X f s) h.edge
  have hd := Separable.sum Finset.univ
    (fun i => (pop X f i i - ∑ j, alloc X f s i j) • atom (i,f i) (i,f i))
    fun i _ => (cell_separable i (f i)).scale (sub_nonneg.mpr (h.allocated i))
  simpa only [← Finset.sum_add_distrib,row_total,Minimum.inside] using hs.add hd

end

/-! ## The embedded square and its complement -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

omit [Fintype m] [Fintype n] in
theorem tile_row (X : Joint m n) (f : m ↪ n) (i j : m) (r c : m × n)
    (hr : (i,f j) ≠ r) : tile X f i j r c = 0 := by
  simp [tile,atom,hr]

omit [Fintype n] in
theorem inside_row (X : Joint m n) (f : m ↪ n) (i j : m) (c : m × n) :
    inside X f (i,f j) c = tile X f i j (i,f j) c := by
  simp only [inside,Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · intro u _ hu
      apply tile_row
      simp [f.injective.eq_iff,hu]
    simp
  · intro u _ hu
    exact Finset.sum_eq_zero fun _ _ => tile_row X f _ _ _ _ (by simp [hu])
  simp

omit [Fintype n] in
theorem outside_in (X : Joint m n) (f : m ↪ n) (r : m × n) (b : n)
    (hb : ∀ l, b ≠ f l) (k : m) :
    inside X f (k,b) r = 0 := by
  simp only [inside,Matrix.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    tile_row X f _ _ _ _ (by simp [fun t => Ne.symm (hb t)])

theorem Kernel.row (h : Kernel X f s) (i j k : m) (b : n) :
    Minimum.inside X f (i,f j) (k,b) = X (i,f j) (k,b) := by
  rw [inside_row]
  by_cases e : k=i ∧ b=f j
  · obtain ⟨hk,hb⟩ := e
    subst k
    subst b
    rw [pop_entry h.pos]
    by_cases he : i=j
    · subst j
      simp [tile,no_loop,atom,Complex.real_smul]
    simp [tile,atom,he,Ne.symm he,Complex.real_smul]
  by_cases e' : k=j ∧ b=f i
  · obtain ⟨hk,hb⟩ := e'
    subst k
    subst b
    have hij : i ≠ j := by rintro rfl; exact e ⟨rfl,rfl⟩
    rw [h.cross hij]
    simp [tile,atom,hij,hij.symm,Complex.real_smul]
  have he : X (i,f j) (k,b) = 0 := by
    rw [← h.pos.isHermitian.eq,conjTranspose_apply,entry_sparse h.toHits h.live i j k b e e',
      star_zero]
  rw [he]
  have hr : ¬ (i=k ∧ f j=b) := fun w => e ⟨w.1.symm,w.2.symm⟩
  have hg : ¬ (j=k ∧ f i=b) := fun w => e' ⟨w.1.symm,w.2.symm⟩
  simp [tile,atom,hr,hg]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

abbrev Extra (f : m ↪ n) := {u : n // ∀ i, u ≠ f i}

def inject (f : m ↪ n) : Matrix n (Extra f) ℂ := Matrix.of fun u t => basisVec t.val u

def pad (f : m ↪ n) := (1 : Mat m) ⊗ₖ inject f

def tail (X : Joint m n) (f : m ↪ n) := (pad f)ᴴ * X * pad f

omit [Fintype m] [DecidableEq m] in
theorem inject_iso (f : m ↪ n) : (inject f)ᴴ * inject f = 1 := by
  ext u w
  change star (basisVec u.val) ⬝ᵥ basisVec w.val = _
  rw [basis_dot,Matrix.one_apply]
  simp [Subtype.val_injective.eq_iff]

theorem pad_iso (f : m ↪ n) : (pad f)ᴴ * pad f = 1 := by
  rw [pad,conjTranspose_kronecker,← Matrix.mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,
    inject_iso,one_kronecker_one]

theorem pad_cell (f : m ↪ n) (i : m) (w : Extra f) :
    pad f *ᵥ basisVec (i,w) = basisVec (i,w.val) := by
  rw [basisVec,mulVec_single_one]
  funext ⟨j,u⟩
  simp [pad,inject,basisVec,Matrix.one_apply,Pi.single_apply,ite_and]
  split_ifs <;> rfl

theorem pull_cell (f : m ↪ n) (i : m) (w : Extra f) :
    (pad f)ᴴ *ᵥ basisVec (i,w.val) = basisVec (i,w) := by
  rw [← pad_cell f i w,mulVec_mulVec,pad_iso,one_mulVec]

theorem pull_zero (f : m ↪ n) (i j : m) :
    (pad f)ᴴ *ᵥ basisVec (i,f j) = 0 := by
  rw [basisVec,mulVec_single_one]
  funext ⟨k,w⟩
  simp [pad,inject,basisVec,Pi.single_apply,Ne.symm (w.property j)]

theorem padded_outside (f : m ↪ n) (z : m × Extra f → ℂ) : Outside f (pad f *ᵥ z) := by
  intro i j
  rw [← cell_dot f i j (pad f *ᵥ z),cell]
  have h := pull_zero f i j
  have he : star (basisVec (i,f j)) ᵥ* pad f = 0 := by
    simpa only [star_mulVec,conjTranspose_conjTranspose,star_zero] using congrArg star h
  rw [dotProduct_mulVec,he,zero_dotProduct]

theorem padded_norm (f : m ↪ n) {z : m × Extra f → ℂ} (hz : star z ⬝ᵥ z = 1) :
    star (pad f *ᵥ z) ⬝ᵥ (pad f *ᵥ z) = 1 := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,pad_iso,one_mulVec,hz]

theorem padded_value (X : Joint m n) (f : m ↪ n) (z : m × Extra f → ℂ) :
    energy X (pad f *ᵥ z) = energy (tail X f) z := by
  rw [energy,energy,tail,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    mulVec_mulVec,Matrix.mul_assoc]

theorem tail_entry (X : Joint m n) (f : m ↪ n) (i k : m) (u w : Extra f) :
    tail X f (i,u) (k,w) = X (i,u.val) (k,w.val) := by
  rw [← element (tail X f),tail,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,pad_cell,pad_cell,element]

theorem padded_entry (Y : Joint m (Extra f)) (p q : m × n) :
    (pad f * Y * (pad f)ᴴ) p q =
      star ((pad f)ᴴ *ᵥ basisVec p) ⬝ᵥ (Y *ᵥ ((pad f)ᴴ *ᵥ basisVec q)) := by
  rw [← element (pad f * Y * (pad f)ᴴ),← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

theorem Kernel.split (h : Kernel X f s) :
    X = Minimum.inside X f + pad f * tail X f * (pad f)ᴴ := by
  ext ⟨i,u⟩ ⟨k,w⟩
  rw [Matrix.add_apply,padded_entry]
  by_cases e : ∃ j, u=f j
  · obtain ⟨j,rfl⟩ := e
    rw [h.row,pull_zero,star_zero,zero_dotProduct,add_zero]
  have e : ∀ j, u≠f j := fun j hj => e ⟨j,hj⟩
  rw [outside_in X f _ _ e,zero_add]
  by_cases e' : ∃ l, w=f l
  · obtain ⟨l,rfl⟩ := e'
    rw [pull_zero,mulVec_zero,dotProduct_zero]
    exact entry_sparse h.toHits h.live k l i u (fun he => e l he.2) (fun he => e k he.2)
  have e' : ∀ l, w≠f l := fun l hl => e' ⟨l,hl⟩
  let b : Extra f := ⟨u,e⟩
  let c : Extra f := ⟨w,e'⟩
  rw [pull_cell f i b,pull_cell f k c,element,tail_entry]

theorem Kernel.finish (h : Kernel X f s) (ht : Separable (tail X f)) : Separable X := by
  rw [h.split]
  exact h.inside.add (ht.map (1 : Mat m) (inject f))

end

/-! ## A separable interval in arbitrary dimensions -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
open Band (centered part_sub part_adj)

omit [DecidableEq m] [DecidableEq n] in
theorem parts (Z : Joint m n) (j : m) :
    part (Zᴴ*Z) j j = ∑ i, (part Z i j)ᴴ * part Z i j := by
  ext x y
  simp [part,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem part_bound (Z : Joint m n) (i j : m) (h : Zᴴ * Z ≤ b • 1) :
    (part Z i j)ᴴ * part Z i j ≤ b • 1 := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).submatrix (j, ·)
  change (part (b • 1 - Zᴴ*Z) j j).PosSemidef at hs
  rw [part_sub,part_smul,part_one,if_pos rfl,parts] at hs
  exact (Finset.single_le_sum (f := fun i => (part Z i j)ᴴ * part Z i j)
    (fun _ _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)
    (Finset.mem_univ i)).trans (sub_nonneg.mp hs.nonneg)

def side (X : Joint m n) (r : ℝ) (i j : m) : Joint m n :=
  atom i j ⊗ₖ part X i j + (r - if j=i then r else 0) • (atom i i ⊗ₖ (1 : Mat n))

omit [Fintype n] [DecidableEq n] in
theorem sum_parts (X : Joint m n) : ∑ i, ∑ j, atom i j ⊗ₖ part X i j = X := by
  ext ⟨i,u⟩ ⟨j,w⟩
  simp [part,atom,Matrix.sum_apply,Matrix.single_apply,ite_and,ite_mul]

omit [Fintype n] in
theorem sum_units :
    (∑ i : m, atom i i ⊗ₖ (1 : Mat n)) = (1 : Joint m n) := by
  ext ⟨i,u⟩ ⟨j,w⟩
  simp [atom,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and]
  split_ifs <;> rfl

omit [Fintype n] in
theorem side_total (X : Joint m n) (r : ℝ) :
    (∑ i, ∑ j, side X r i j) = X + (((Fintype.card m:ℝ)-1)*r) • 1 := by
  have hc : ∀ i : m, (∑ j : m, (r - if j=i then r else 0)) =
      ((Fintype.card m:ℝ)-1)*r := by
    intro i
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq',if_pos (Finset.mem_univ _),sub_mul,one_mul]
  simp only [side,Finset.sum_add_distrib,← Finset.sum_smul,hc,sum_parts]
  rw [← Finset.smul_sum,sum_units]

theorem side_pair (hp : X.PosSemidef) {r : ℝ} (hu : X ≤ r • 1) (hr : 0 ≤ r)
    (i j : m) : Separable (side X (r/2) i j + side X (r/2) j i) := by
  by_cases e : i=j
  · subst j
    have hs : Separable (atom i i ⊗ₖ part X i i) :=
      separable_product (atom_pos i) (hp.submatrix (i, ·))
    simpa [side] using hs.add hs
  have h := part_bound _ i j (centered hp hu)
  rw [part_sub,part_smul,part_one,if_neg e,smul_zero,sub_zero,pow_two] at h
  have ht := Boundary.contraction_nonneg i j (div_nonneg hr (show 0 ≤ (2:ℝ) by norm_num)) (div_nonneg hr (show 0 ≤ (2:ℝ) by norm_num)) h
  convert ht using 1
  simp only [side,block,if_neg e,if_neg (Ne.symm e),sub_zero,part_adj,hp.isHermitian.eq,
    kronecker_smul]
  abel

theorem band (hp : X.PosSemidef) {r : ℝ} (hu : X ≤ r • 1) (hr : 0 ≤ r) :
    Separable (X + (((Fintype.card m:ℝ)-1)*(r/2)) • 1) := by
  rw [← side_total]
  exact paired _ (side_pair hp hu hr)

theorem balanced_interval (ha : a • (1 : Joint m n) ≤ X) (hb : X ≤ b • 1)
    (hab : a ≤ b) (h : ((Fintype.card m:ℝ)-1)*((b-a)/2) ≤ a) :
    Separable X := by
  have hl := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha)
  have hu : X-a • 1 ≤ (b-a) • 1 := by rw [sub_smul]; exact sub_le_sub hb le_rfl
  have hs := band hl hu (sub_nonneg.mpr hab)
  have ht := (separable_product (Matrix.PosSemidef.one (n := m) (R := ℂ))
    (Matrix.PosSemidef.one (n := n) (R := ℂ))).scale (sub_nonneg.mpr h)
  rw [one_kronecker_one] at ht
  convert hs.add ht using 1
  rw [sub_smul]
  abel

end

/-! ## The diameter bound for the unused subspace -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

theorem Kernel.above (h : Kernel X f s) {z : m × n → ℂ} (hz : Outside f z)
    (hu : star z ⬝ᵥ z = 1) (hx : Slot f s i j x a) (ha : 0 ≤ a) :
    energy X x ≤ energy X z :=
  (h.ordered (hx.outside hz hu) hx.eig (hz.zero s) ha (hx.inactive h.live)).1

theorem Kernel.below (h : Kernel X f s) {z : m × n → ℂ} (hz : Outside f z)
    (hu : star z ⬝ᵥ z = 1) (hx : Slot f s i j x a) (ha : a ≤ 0) :
    energy X z ≤ energy X x := by
  refine (h.ordered (hx.outside hz hu).symm (hz.zero s) hx.eig ha ?_).1
  rintro rfl
  exact hx.inactive h.live rfl

theorem Kernel.main_bound (h : Kernel X f s) (hy : Outside f y) (hu : star y ⬝ᵥ y = 1)
    (i : m) : pop X f i i ≤ energy X y := by
  rw [← cell_energy]
  exact h.above hy hu (diagonal_slot f s i) (mul_self_nonneg _)

theorem Kernel.difference (h : Kernel X f s) (hx : Outside f x) (hy : Outside f y)
    (hu : star x ⬝ᵥ x = 1) (hv : star y ⬝ᵥ y = 1) (hij : i ≠ j) :
    (energy X y - energy X x)/2 ≤ charge X f i j := by
  have hs := mul_nonneg (h.coeff i) (h.coeff j)
  have he := h.above hx hu (wave_slot f s hij (e := 1) (by norm_num)) (by linarith)
  have hd := h.below hy hv (wave_slot f s hij (e := -1) (by norm_num)) (by linarith)
  rw [(h.costs hij).2]
  exact div_le_div_of_nonneg_right (sub_le_sub hd he) (by norm_num)

theorem Kernel.diameter (h : Kernel X f s) (hx : Outside f x) (hy : Outside f y)
    (hu : star x ⬝ᵥ x = 1) (hv : star y ⬝ᵥ y = 1) :
    ((Fintype.card m:ℝ)-1) * ((energy X y - energy X x)/2) ≤ energy X x := by
  let d := (energy X y - energy X x)/2
  have hrow (i : m) :
      ((Fintype.card m:ℝ)-1)*d ≤ ∑ j, charge X f i j := by
    have he (j : m) : d - (if j=i then d else 0) ≤ charge X f i j := by
      by_cases e : j=i
      · subst j
        simp [no_loop]
      rw [if_neg e,sub_zero]
      exact h.difference hx hy hu hv (Ne.symm e)
    have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at ht
    rwa [sub_mul,one_mul]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    sub_le_sub (h.main_bound hx hu i) (hrow i)
  have hf := h.flat.trans he
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
  obtain ⟨i,_⟩ := h.live
  let _ : Nonempty m := ⟨i⟩
  have hm : 0 < (Fintype.card m:ℝ) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hf hm)

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
variable {f : m ↪ n} {s : m → ℝ} {i j k l : m}
open Johnston

/-- Every zero-mode vector in the unused second factor lies between the
positive and negative swap modes. The uniform Schmidt test bounds the
diameter of this entire compression, even when another coefficient vanishes. -/
theorem Kernel.tail (h : Kernel X f s) : Separable (Minimum.tail X f) := by
  let Y := Minimum.tail X f
  have hp : Y.PosSemidef := h.pos.conjTranspose_mul_mul_same (pad f)
  rcases isEmpty_or_nonempty (m × Extra f) with he|he
  · have hz : Y = 0 := by ext i; exact isEmptyElim i
    rw [show Minimum.tail X f = 0 from hz]
    exact Separable.zero
  obtain ⟨u,hu⟩ := exists_bottom hp.isHermitian
  obtain ⟨w,hw⟩ := exists_bottom hp.isHermitian.neg
  have hn : energy (-Y) w = -energy Y w := by
    rw [energy,energy,neg_mulVec,dotProduct_neg,Complex.neg_re]
  have hb := hw.2
  rw [hn,neg_smul,neg_le_neg_iff] at hb
  have hm := h.diameter (padded_outside f u) (padded_outside f w)
    (padded_norm f hu.1) (padded_norm f hw.1)
  rw [padded_value,padded_value] at hm
  exact balanced_interval hu.2 hb (lower_unit hu.2 hw.1) hm

theorem Kernel.separable (h : Kernel X f s) : Separable X := h.finish h.tail

theorem Hits.le (h : Hits X v) (hv : v ≠ 0) (hm : Fintype.card m ≤ Fintype.card n) :
    Separable X := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hm
  exact h.reduce hv f fun _ _ hs hp hh => Kernel.separable ⟨hh,hs,hp⟩

end

/-! ## The result without dimension or rank constraints -/

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
open Johnston

theorem pt_pos (h : APPT X) : (pt X).PosSemidef := by simpa using h 1

theorem pos (h : APPT X) : X.PosSemidef := by
  have hH : X.IsHermitian := congrArg pt (pt_pos h).isHermitian.eq
  rcases isEmpty_or_nonempty (m × n) with he|he
  · have hz : X = 0 := by ext i; exact isEmptyElim i
    rw [hz]
    exact Matrix.PosSemidef.zero
  obtain ⟨x,hx⟩ := exists_bottom hH
  let p : m × n := Classical.choice he
  obtain ⟨U,hu,hu'⟩ := send (x := basisVec p) (by rw [basis_dot,if_pos rfl]) hx.1
  have h₀ := h ⟨Uᴴ,adj hu⟩
  change (pt (Uᴴ*X*Uᴴᴴ)).PosSemidef at h₀
  rw [conjTranspose_conjTranspose] at h₀
  have h₁ : 0 ≤ (Uᴴ*X*U) p p := h₀.diag_nonneg (i := p)
  rw [← element (Uᴴ*X*U),moved_dot,hu'] at h₁
  have h₂ : 0 ≤ energy X x := (Complex.le_def.mp h₁).1
  exact (show 0 ≤ X from ((Matrix.PosSemidef.one (n := m × n) (R := ℂ)).smul h₂).nonneg.trans hx.2).posSemidef

theorem Hits.reverse (h : Hits X v) :
    Hits (X.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m))
      (star (v ∘ Equiv.prodComm n m)) := by
  let e := Equiv.prodComm n m
  refine ⟨h.pos.submatrix e,swap_appt h.all,?_⟩
  have he : (pt X).submatrix e e *ᵥ (v ∘ e) = 0 := by
    rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,h.zero]
    rfl
  have hm := (pt_pos h.all).submatrix e
  have hc := congrArg star he
  rw [star_mulVec,hm.isHermitian.eq,star_zero] at hc
  change ((pt X).submatrix e e)ᵀ *ᵥ star (v ∘ e) = 0
  rw [mulVec_transpose]
  exact hc

/-- An absolutely PPT matrix is separable at every point of its unitary
orbit where the partial transpose has a nontrivial kernel. -/
theorem singular (h : APPT X) (hv : v ≠ 0) (hz : pt X *ᵥ v = 0) : Separable X := by
  have hit : Hits X v := ⟨pos h,h,hz⟩
  rcases le_total (Fintype.card m) (Fintype.card n) with hm|hm
  · exact hit.le hv hm
  have he : star (v ∘ Equiv.prodComm n m) ≠ 0 := by
    intro e
    apply hv
    funext ⟨i,j⟩
    simpa using congrFun e (j,i)
  exact swap_sep (hit.reverse.le he hm)

end

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Joint m n} {v x y : m × n → ℂ} {a b : ℝ}
open Johnston

/-- A common lower spectral bound for the entire partial-transpose orbit. -/
def Floor (X : Joint m n) (a : ℝ) : Prop :=
  ∀ U ∈ unitaryGroup (m × n) ℂ, a • (1 : Joint m n) ≤ pt (U*X*Uᴴ)

theorem det_zero (h : APPT X) (hz : (pt X).det = 0) : Separable X := by
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact singular h hv hz

omit [Fintype m] [Fintype n] in
theorem shift (X : Joint m n) (a : ℝ) : pt (X - a • 1) = pt X - a • 1 := by
  change pt X - a • pt (1 : Joint m n) = _
  rw [Test.pt_one]

theorem floor_iff : Floor X a ↔ APPT (X - a • 1) := by
  have e (U : Joint m n) (hu : U ∈ unitaryGroup (m × n) ℂ) :
      pt (U*(X - a • 1)*Uᴴ) = pt (U*X*Uᴴ) - a • 1 := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      right hu,shift]
  constructor
  · intro h U
    rw [e U.val U.property]
    exact (sub_nonneg.mpr (h _ U.property)).posSemidef
  · intro h U hu
    have hp : (pt (U*(X-a • 1)*Uᴴ)).PosSemidef := h ⟨U,hu⟩
    rw [e U hu] at hp
    exact sub_nonneg.mp hp.nonneg

theorem Floor.le (h : Floor X a) : a • (1 : Joint m n) ≤ X :=
  sub_nonneg.mp (pos (floor_iff.mp h)).nonneg

theorem Floor.moved (h : Floor X a) {U : Joint m n}
    (hu : U ∈ unitaryGroup (m × n) ℂ) : Floor (U*X*Uᴴ) a := by
  intro V hv
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using
    h (V*U) (Submonoid.mul_mem _ hv hu)

theorem nonnegative (h : APPT X) (hz : (pt X - a • 1).det = 0) : 0 ≤ a := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
  have hi : 0 < weight v := lt_of_le_of_ne (weight_nonneg _) fun e => hv (weight_zero e.symm)
  have ht := (Complex.le_def.mp ((pt_pos h).dotProduct_mulVec_nonneg v)).1
  rw [he,dotProduct_smul,dot_weight,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.ofReal_re,Complex.zero_re] at ht
  exact nonneg_of_mul_nonneg_left ht hi

/-- Every conjugate attaining the least partial-transpose eigenvalue on
an absolutely PPT orbit is separable. -/
theorem minimizer (h : APPT X) (hl : Floor X a) (hz : (pt X - a • 1).det = 0) :
    Separable X := by
  have hs := det_zero (floor_iff.mp hl) (by rw [shift,hz])
  simpa only [sub_add_cancel] using hs.add (separable_one.scale (nonnegative h hz))

theorem on_orbit (h : APPT X) (hl : Floor X a) {U : Joint m n}
    (hu : U ∈ unitaryGroup (m × n) ℂ) (hz : (pt (U*X*Uᴴ) - a • 1).det = 0) :
    Separable (U*X*Uᴴ) :=
  minimizer (h.conjugate hu) (hl.moved hu) hz

end

end E19.Minimum
end
