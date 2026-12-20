import E19.Target
import E19.Boundary
import E19.Path
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Absolute PPT and absolute separability for qubit systems

A proof of Nathaniel Johnston’s qubit theorem (arXiv:1309.2006).
We balance the two overlaps using compactness of the graph of all choices
of extremal eigenvectors. This works for arbitrary eigenvalue multiplicities.
The last step uses the block contraction criterion in E19.Budget.
-/
noncomputable section
namespace E19.Johnston
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ## The minimum eigenspace -/
section

theorem energy_sub (H : Mat n) (x : n → ℂ) (d : ℝ) :
    (star x ⬝ᵥ ((H-d • (1 : Mat n)) *ᵥ x)).re =
      (star x ⬝ᵥ (H *ᵥ x)).re - d*weight x := by
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,dot_weight,
    Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]

def energy (H : Mat n) (x : n → ℂ) : ℝ := (star x ⬝ᵥ (H *ᵥ x)).re

def Bottom (H : Mat n) (x : n → ℂ) : Prop :=
  star x ⬝ᵥ x = 1 ∧ energy H x • (1 : Mat n) ≤ H

variable {H : Mat n} {x y : n → ℂ} {d : ℝ}

omit [DecidableEq n] in
theorem energy_eigen (hx : star x ⬝ᵥ x = 1) (h : H *ᵥ x = (d:ℂ) • x) :
    energy H x = d := by
  rw [energy,h,dotProduct_smul,hx,smul_eq_mul,mul_one,Complex.ofReal_re]

omit [DecidableEq n] in
theorem unit_weight (h : star x ⬝ᵥ x = 1) : weight x = 1 := by
  rwa [dot_weight,Complex.ofReal_eq_one] at h

theorem Bottom.eigen (h : Bottom H x) : H *ᵥ x = (energy H x : ℂ) • x := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h.2)
  have hz : star x ⬝ᵥ ((H-energy H x • (1 : Mat n)) *ᵥ x) = 0 := by
    apply Complex.ext
    · rw [energy_sub,unit_weight h.1,energy]
      simp
    · exact (Complex.le_def.mp (hp.dotProduct_mulVec_nonneg x)).2.symm
  have he := (hp.dotProduct_mulVec_zero_iff x).mp hz
  rwa [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,
    show energy H x • x = (energy H x : ℂ) • x by funext i; simp [Complex.real_smul]] at he

theorem lower_unit (h : d • (1 : Mat n) ≤ H) (hx : star x ⬝ᵥ x = 1) :
    d ≤ energy H x := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have he := (Complex.le_def.mp (hp.dotProduct_mulVec_nonneg x)).1
  rw [energy_sub,unit_weight hx,mul_one,Complex.zero_re] at he
  exact sub_nonneg.mp he

theorem Bottom.same (h : Bottom H x) (h' : Bottom H y) : energy H x = energy H y :=
  le_antisymm (lower_unit h.2 h'.1) (lower_unit h'.2 h.1)

theorem exists_bottom [Nonempty n] (h : H.IsHermitian) : ∃ x, Bottom H x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  have hl := (Spectral.sandwich h (a := h.eigenvalues i) (b := h.eigenvalues j)
    (fun k => hi k (Finset.mem_univ _)) (fun k => hj k (Finset.mem_univ _))).1
  obtain ⟨U,hu,he⟩ := diagonalize h
  have hx : star (U *ᵥ basisVec i) ⬝ᵥ (U *ᵥ basisVec i) = 1 := by
    rw [dot_unitary hu,basis_dot,if_pos rfl]
  have hd : (diagonal fun k => (h.eigenvalues k:ℂ)) *ᵥ basisVec i =
      (h.eigenvalues i:ℂ) • basisVec i := by
    rw [basisVec,diagonal_mulVec_single,mul_one]
    funext j
    by_cases h : j=i <;> simp [h]
  have hv : H *ᵥ (U *ᵥ basisVec i) = (h.eigenvalues i:ℂ) • (U *ᵥ basisVec i) := by
    rw [← he] at hd
    have hk := congrArg (fun v => U *ᵥ v) hd
    simpa only [mulVec_mulVec,← Matrix.mul_assoc,right hu,Matrix.one_mul,mulVec_smul] using hk
  exact ⟨_,hx,by rw [energy_eigen hx hv]; exact hl⟩

variable {α : Type} [TopologicalSpace α]

omit [DecidableEq n] in
theorem energy_cont {A : α → Mat n} {f : α → n → ℂ}
    (ha : Continuous A) (hf : Continuous f) : Continuous fun i => energy (A i) (f i) :=
  Complex.continuous_re.comp (hf.star.dotProduct (ha.matrix_mulVec hf))

omit [DecidableEq n] in
theorem positive_closed {A : α → Mat n} (ha : Continuous A) :
    IsClosed {i | 0 ≤ A i} := by
  have he : {i | 0 ≤ A i} =
      {i | (A i)ᴴ = A i} ∩ ⋂ z : n → ℂ, {i | 0 ≤ star z ⬝ᵥ (A i *ᵥ z)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_iff_dotProduct_mulVec,
      IsHermitian,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine (isClosed_eq ha.matrix_conjTranspose ha).inter (isClosed_iInter fun z => ?_)
  have hc : Continuous fun i => star z ⬝ᵥ (A i *ᵥ z) :=
    continuous_const.dotProduct (ha.matrix_mulVec continuous_const)
  simp only [Complex.le_def]
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hc))

theorem bottom_closed {A : α → Mat n} {f : α → n → ℂ}
    (ha : Continuous A) (hf : Continuous f) : IsClosed {i | Bottom (A i) (f i)} := by
  have hp := positive_closed (ha.sub ((energy_cont ha hf).smul (continuous_const (y := (1 : Mat n)))))
  change IsClosed {i | 0 ≤ A i - energy (A i) (f i) • (1 : Mat n)} at hp
  simp only [sub_nonneg] at hp
  exact (isClosed_eq (hf.star.dotProduct hf) continuous_const).inter hp

end

/-! ## Comparing unit eigenvectors -/
section

variable {H : Mat n} {x y : n → ℂ}

def line (x y : n → ℂ) (t : ℝ) := (1-t) • x + t • y
def normalize (x : n → ℂ) := (Real.sqrt (weight x))⁻¹ • x

omit [DecidableEq n] in
theorem real_weight (x : n → ℂ) (a : ℝ) : weight (a • x) = a^2*weight x := by
  apply Complex.ofReal_injective
  rw [← dot_weight,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,dot_weight,
    smul_smul,Complex.real_smul]
  push_cast
  ring

omit [DecidableEq n] in
theorem normalize_unit (hx : x ≠ 0) : star (normalize x) ⬝ᵥ normalize x = 1 := by
  have hp := (weight_nonneg x).lt_of_ne (fun h => hx (weight_zero h.symm))
  rw [dot_weight,Complex.ofReal_eq_one,normalize,real_weight,inv_pow,
    Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

omit [DecidableEq n] in
theorem normalize_self (hx : star x ⬝ᵥ x = 1) : normalize x = x := by
  simp [normalize,unit_weight hx]

omit [DecidableEq n] in
theorem line_ne (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hne : x ≠ -y) (t : ℝ) : line x y t ≠ 0 := by
  intro hz
  have h : (1-t) • x = t • (-y) := by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hz
  have hw : weight (-y) = 1 := by rw [← neg_one_smul ℝ y,real_weight,unit_weight hy]; norm_num
  have he := congrArg weight h
  rw [real_weight,real_weight,hw,unit_weight hx] at he
  have ht : t = 1/2 := by linarith only [he]
  rw [ht,show (1:ℝ)-1/2=1/2 by norm_num] at h
  exact hne (smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0) h)

omit [DecidableEq n] in
theorem path_continuous (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hne : x ≠ -y) : Continuous fun t => normalize (line x y t) := by
  have hc : Continuous (line x y) := by unfold line; fun_prop
  have hd : Continuous fun t => weight (line x y t) := by
    unfold weight
    exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp
      ((continuous_apply i).comp hc)
  have hh (t : ℝ) : Real.sqrt (weight (line x y t)) ≠ 0 :=
    (Real.sqrt_pos.mpr ((weight_nonneg _).lt_of_ne
      (fun e => line_ne hx hy hne t (weight_zero e.symm)))).ne'
  exact ((Real.continuous_sqrt.comp hd).inv₀ hh).smul hc

theorem Bottom.join (hx : Bottom H x) (hy : Bottom H y) (hne : x ≠ -y)
    (t : ℝ) : Bottom H (normalize (line x y t)) := by
  have he : H *ᵥ normalize (line x y t) = (energy H x : ℂ) • normalize (line x y t) := by
    simp only [normalize,line,mulVec_smul,mulVec_add,hx.eigen,hy.eigen,← hx.same hy]
    module
  have hn := normalize_unit (line_ne hx.1 hy.1 hne t)
  exact ⟨hn,by rw [energy_eigen hn he]; exact hx.2⟩

/-- A continuous even function cannot change sign across the minimizing
eigenspace without a zero. No choice of continuous eigenvectors is needed. -/
theorem Bottom.sign {f : (n → ℂ) → ℝ} (hx : Bottom H x) (hy : Bottom H y)
    (hf : Continuous f) (he : ∀ a, f (-a) = f a)
    (hz : ∀ a, Bottom H a → f a ≠ 0)
    (hl : f x ≤ 0) : f y < 0 := by
  by_contra! hu
  by_cases hn : x = -y
  · have h := hz y hy
    rw [hn,he] at hl
    exact h (le_antisymm hl hu)
  have hc := hf.comp (path_continuous hx.1 hy.1 hn)
  have h₀ : f (normalize (line x y 0)) ≤ 0 := by simpa [line,normalize_self hx.1] using hl
  have h₁ : 0 ≤ f (normalize (line x y 1)) := by simpa [line,normalize_self hy.1] using hu
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h₀,h₁⟩)
  exact hz _ (hx.join hy hn t) ht

end

/-! ## A sign reversal for the largest singular value -/
section

def objective (B : Mat n) := -(Bᴴ*B)

def score (B : Mat n) (a r c : n → ℂ) :=
  Complex.normSq (star a ⬝ᵥ (B *ᵥ r)) -
    weight (B *ᵥ r)*Complex.normSq (star r ⬝ᵥ c)

variable {a r c : n → ℂ} {B : Mat n}

omit [DecidableEq n] in
theorem objective_energy (B : Mat n) (r : n → ℂ) :
    energy (objective B) r = -weight (B *ᵥ r) := by
  have he := dot_weight (B *ᵥ r)
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec] at he
  rw [energy,objective,neg_mulVec,dotProduct_neg,he,Complex.neg_re,Complex.ofReal_re]

theorem peak (h : Bottom (objective B) r) :
    Bᴴ*B ≤ weight (B *ᵥ r) • (1 : Mat n) ∧
    Bᴴ *ᵥ (B *ᵥ r) = (weight (B *ᵥ r):ℂ) • r := by
  have hb := h.2
  have he := h.eigen
  rw [objective_energy,neg_smul,objective,neg_le_neg_iff] at hb
  rw [objective_energy,objective,neg_mulVec,Complex.ofReal_neg,neg_smul,neg_inj] at he
  exact ⟨hb,by rw [mulVec_mulVec]; exact he⟩

theorem reverse_bound {d : ℝ} (hd : 0 < d) (hb : Bᴴ*B ≤ d • (1 : Mat n)) :
    B*Bᴴ ≤ d • (1 : Mat n) := by
  let R := d • (1 : Mat n)-B*Bᴴ
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).mul_mul_conjTranspose_same B
  have h₂ := Matrix.posSemidef_conjTranspose_mul_self R
  have he : B * (d • 1 - Bᴴ*B) * Bᴴ + Rᴴ * R = d • R := by
    unfold R
    simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_smul,star_trivial,
      conjTranspose_conjTranspose,conjTranspose_one,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
    module
  have h := ((h₁.add h₂).smul (inv_nonneg.mpr hd.le)).nonneg
  rw [he,inv_smul_smul₀ hd.ne'] at h
  exact sub_nonneg.mp h

omit [DecidableEq n] in
theorem score_pos (h : score B a r c ≠ 0) : 0 < weight (B *ᵥ r) := by
  apply (weight_nonneg _).lt_of_ne
  intro he
  apply h
  simp [score,weight_zero he.symm,weight]

omit [DecidableEq n] in
theorem overlap_reverse (x y : n → ℂ) :
    Complex.normSq (star x ⬝ᵥ y) = Complex.normSq (star y ⬝ᵥ x) := by
  rw [star_dotProduct y x,Complex.star_def,Complex.normSq_conj]

omit [DecidableEq n] in
theorem overlap_scale (x y : n → ℂ) (d : ℝ) :
    Complex.normSq (star x ⬝ᵥ (d • y)) = d^2*Complex.normSq (star x ⬝ᵥ y) := by
  rw [dotProduct_smul,Complex.real_smul,map_mul,Complex.normSq_ofReal,sq]

theorem flip (hr : Bottom (objective B) r) (hne : score B a r c ≠ 0) :
    ∃ l, Bottom (objective (-Bᴴ)) l ∧ score (-Bᴴ) c l a = -score B a r c := by
  let L := Real.sqrt (weight (B *ᵥ r))
  let l := normalize (B *ᵥ r)
  have hp := score_pos hne
  have hl : 0 < L := Real.sqrt_pos.mpr hp
  have hn : star l ⬝ᵥ l = 1 := normalize_unit (by
    intro h
    rw [h] at hp
    simp [weight] at hp)
  have he : L^2 = weight (B *ᵥ r) := Real.sq_sqrt hp.le
  have h₁ : B *ᵥ r = L • l := (smul_inv_smul₀ hl.ne' (B *ᵥ r)).symm
  have h₂ : (-Bᴴ) *ᵥ l = (-L) • r := by
    change (-Bᴴ) *ᵥ (L⁻¹ • (B *ᵥ r)) = _
    rw [neg_mulVec,mulVec_smul,(peak hr).2,neg_smul,
      show (weight (B *ᵥ r):ℂ) • r = weight (B *ᵥ r) • r by funext i; simp [Complex.real_smul],
      ← he,sq,smul_smul,inv_mul_cancel_left₀ hl.ne']
  have hw : weight ((-Bᴴ) *ᵥ l) = weight (B *ᵥ r) := by
    rw [h₂,real_weight,neg_sq,unit_weight hr.1,mul_one,he]
  refine ⟨l,⟨hn,?_⟩,?_⟩
  · rw [objective_energy,hw,neg_smul,objective,neg_le_neg_iff,conjTranspose_neg,
      conjTranspose_conjTranspose,neg_mul,Matrix.mul_neg,neg_neg]
    exact reverse_bound hp (peak hr).1
  · rw [score,score,hw,h₂,overlap_scale,neg_sq,overlap_reverse c r,overlap_reverse l a,
      h₁,overlap_scale,real_weight,unit_weight hn]
    ring

end

/-! ## An intermediate value argument for compact sets -/
section

/-- A compact correspondence over an interval has a zero of a continuous
score if each fiber stays on one side of zero in its absence and the
endpoint scores reverse. -/
theorem crossing {β : Type} [TopologicalSpace β] {S : Set (ℝ × β)} {f : ℝ × β → ℝ}
    (hs : IsCompact S) (hf : Continuous f)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ b, (t,b) ∈ S)
    (hsign : (∀ w ∈ S, f w ≠ 0) →
      ∀ x ∈ S, ∀ y ∈ S, x.1=y.1 → f x ≤ 0 → f y < 0)
    (hflip : ∀ b, (0,b) ∈ S → f (0,b) ≠ 0 → ∃ c, (1,c) ∈ S ∧ f (1,c) = -f (0,b)) :
    ∃ w ∈ S, f w = 0 := by
  by_contra! hz
  let L := Prod.fst '' (S ∩ {w | f w ≤ 0})
  let R := Prod.fst '' (S ∩ {w | 0 ≤ f w})
  have hl : IsClosed L :=
    ((hs.inter_right (isClosed_le hf continuous_const)).image continuous_fst).isClosed
  have hr : IsClosed R :=
    ((hs.inter_right (isClosed_le continuous_const hf)).image continuous_fst).isClosed
  have cover : Set.Icc (0:ℝ) 1 ⊆ L ∪ R := by
    intro t ht
    obtain ⟨b,hb⟩ := hc t ht
    rcases le_total (f (t,b)) 0 with h|h
    · exact Or.inl ⟨(t,b),⟨hb,h⟩,rfl⟩
    exact Or.inr ⟨(t,b),⟨hb,h⟩,rfl⟩
  have disj (t : ℝ) (ht : t ∈ L) (ht' : t ∈ R) : False := by
    obtain ⟨a,⟨ha,h₁⟩,he⟩ := ht
    obtain ⟨b,⟨hb,h₂⟩,he'⟩ := ht'
    exact (not_lt.mpr h₂) (hsign hz a ha b hb (he.trans he'.symm) h₁)
  have hd : Set.Icc (0:ℝ) 1 ∩ (L ∩ R) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro t ⟨_,ht,ht'⟩
    exact disj t ht ht'
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨b,hb⟩ := hc 0 h₀
  obtain ⟨c,hc',he⟩ := hflip b hb (hz _ hb)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
      L R hl hr cover hd with h|h
  · rcases le_total 0 (f (0,b)) with hm|hm
    · exact disj 0 (h h₀) ⟨(0,b),⟨hb,hm⟩,rfl⟩
    exact disj 1 (h h₁) ⟨(1,c),⟨hc',show 0 ≤ f (1,c) by linarith only [he,hm]⟩,rfl⟩
  rcases le_total (f (0,b)) 0 with hm|hm
  · exact disj 0 ⟨(0,b),⟨hb,hm⟩,rfl⟩ (h h₀)
  exact disj 1 ⟨(1,c),⟨hc',show f (1,c) ≤ 0 by linarith only [he,hm]⟩,rfl⟩ (h h₁)

abbrev Data (n : Type) := (n → ℂ) × (n → ℂ) × (n → ℂ)

def chosen (A B C : Mat n) (w : Data n) : Prop :=
  Bottom A w.1 ∧ Bottom (objective B) w.2.1 ∧ Bottom C w.2.2

def value (B : Mat n) (w : Data n) := score B w.1 w.2.1 w.2.2

variable {A B C : Mat n} {p q : Data n}

omit [DecidableEq n] in
theorem score_cont {α : Type} [TopologicalSpace α] {a r c : α → n → ℂ} {M : α → Mat n}
    (hm : Continuous M) (ha : Continuous a) (hr : Continuous r) (hc : Continuous c) :
    Continuous fun i => score (M i) (a i) (r i) (c i) := by
  have hb := hm.matrix_mulVec hr
  have hw : Continuous fun i => weight (M i *ᵥ r i) :=
    continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp ((continuous_apply j).comp hb)
  exact (Complex.continuous_normSq.comp (ha.star.dotProduct hb)).sub
    (hw.mul (Complex.continuous_normSq.comp (hr.star.dotProduct hc)))

theorem same_sign (hp : chosen A B C p) (hq : chosen A B C q)
    (hz : ∀ w, chosen A B C w → value B w ≠ 0)
    (hl : value B p ≤ 0) : value B q < 0 := by
  have h₁ := hp.1.sign (f := fun a => score B a p.2.1 p.2.2) hq.1
    (score_cont continuous_const continuous_id continuous_const continuous_const)
    (by intro a; simp [score]) (fun a ha => hz (a,p.2.1,p.2.2) ⟨ha,hp.2⟩) hl
  have h₂ := hp.2.1.sign (f := fun r => score B q.1 r p.2.2) hq.2.1
    (score_cont continuous_const continuous_const continuous_id continuous_const)
    (by intro r; simp [score,weight,mulVec_neg]) (fun r hr => hz (q.1,r,p.2.2) ⟨hq.1,hr,hp.2.2⟩) h₁.le
  exact hp.2.2.sign (f := fun c => score B q.1 q.2.1 c) hq.2.2
    (score_cont continuous_const continuous_const continuous_const continuous_id)
    (by intro c; simp [score]) (fun c hc => hz (q.1,q.2.1,c) ⟨hq.1,hq.2.1,hc⟩) h₂.le

end

/-! ## Balancing the blocks -/
section

variable {A B C : ℝ → Mat n}

def extrema (A B C : ℝ → Mat n) : Set (ℝ × Data n) :=
  {p | p.1 ∈ Set.Icc (0:ℝ) 1 ∧ chosen (A p.1) (B p.1) (C p.1) p.2}

theorem extrema_compact (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) :
    IsCompact (extrema A B C) := by
  have hs := Closed.sphere_compact n
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (hs.prod (hs.prod hs))).of_isClosed_subset
  · have ho : Continuous (fun t => objective (B t)) :=
      (hb.matrix_conjTranspose.matrix_mul hb).neg
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((bottom_closed (ha.comp continuous_fst) continuous_snd.fst).inter
        ((bottom_closed (ho.comp continuous_fst) continuous_snd.snd.fst).inter
          (bottom_closed (hc.comp continuous_fst) continuous_snd.snd.snd)))
  · rintro w ⟨ht,h₁,h₂,h₃⟩
    exact ⟨ht,h₁.1,h₂.1,h₃.1⟩

/-- A rotation exchanging the two diagonal blocks has a balanced choice
of minimal vectors and a right singular vector for the largest singular value. -/
theorem balance [Nonempty n] (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (hA : ∀ t, (A t).IsHermitian) (hC : ∀ t, (C t).IsHermitian)
    (hs : A 1=C 0) (hr : C 1=A 0) (he : B 1= -(B 0)ᴴ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ w, chosen (A t) (B t) (C t) w ∧ value (B t) w = 0 := by
  let f (p : ℝ × Data n) := value (B p.1) p.2
  have hf : Continuous f := score_cont (hb.comp continuous_fst) continuous_snd.fst
    continuous_snd.snd.fst continuous_snd.snd.snd
  have hc' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ w, (t,w) ∈ extrema A B C := by
    obtain ⟨a,ha⟩ := exists_bottom (hA t)
    obtain ⟨r,hb⟩ := exists_bottom (show (objective (B t)).IsHermitian from
      (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian.neg)
    obtain ⟨c,hc⟩ := exists_bottom (hC t)
    exact ⟨(a,r,c),ht,ha,hb,hc⟩
  suffices ∃ w ∈ extrema A B C, f w = 0 by
    obtain ⟨⟨t,w⟩,⟨ht,hw⟩,hz⟩ := this
    exact ⟨t,ht,w,hw,hz⟩
  apply crossing (extrema_compact ha hb hc) hf hc'
  · rintro hz ⟨t,p⟩ ⟨ht,hp⟩ ⟨u,q⟩ ⟨hu,hq⟩ htu hneg
    change t=u at htu
    subst u
    exact same_sign hp hq (fun w hw => hz (t,w) ⟨ht,hw⟩) hneg
  · rintro ⟨a,r,c⟩ ⟨_,ha',hb',hc''⟩ hn
    obtain ⟨l,hl,hf'⟩ := flip (a := a) (c := c) (B := B 0) (r := r) hb' hn
    refine ⟨(c,l,a),⟨⟨zero_le_one,le_rfl⟩,?_⟩,?_⟩
    · change chosen (A 1) (B 1) (C 1) (c,l,a)
      rw [hs,hr,he]
      exact ⟨hc'',hl,ha'⟩
    change score (B 1) c l a = -score (B 0) a r c
    rwa [he]

end

/-! ## Matching the two Gram matrices -/
section

variable {a r c : n → ℂ} {B : Mat n}

theorem phase {x y : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : Complex.normSq x = d*Complex.normSq y) :
    ∃ z : ℂ, Complex.normSq z = d ∧ z*y = x := by
  by_cases hy : y=0
  · subst y
    have hx : x = 0 := by simpa using h
    exact ⟨(Real.sqrt d : ℂ),by rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt hd],by simp [hx]⟩
  refine ⟨x/y,?_,div_mul_cancel₀ _ hy⟩
  rw [map_div₀,h,mul_div_cancel_right₀ _ (by simpa using hy : Complex.normSq y ≠ 0)]

omit [DecidableEq n] in
theorem matching_gram {x : n → ℂ}
    (ha : star a ⬝ᵥ a = 1) (hr : star r ⬝ᵥ r = 1) (hc : star c ⬝ᵥ c = 1)
    {z : ℂ} (hn : Complex.normSq z = weight x)
    (he : z*(star r ⬝ᵥ c) = star a ⬝ᵥ x) :
    (cols a x)ᴴ * cols a x = (cols r (z • c))ᴴ * cols r (z • c) := by
  have h₁ : star a ⬝ᵥ x = star r ⬝ᵥ (z • c) := by
    rw [dotProduct_smul,smul_eq_mul,he]
  have h₂ : star x ⬝ᵥ a = star (z • c) ⬝ᵥ r := by
    rw [star_dotProduct x a,h₁,← star_dotProduct]
  have h₃ : star x ⬝ᵥ x = star (z • c) ⬝ᵥ (z • c) := by
    rw [dot_weight,star_smul,smul_dotProduct,dotProduct_smul,hc,smul_eq_mul,smul_eq_mul,
      mul_one,← hn,Complex.normSq_eq_conj_mul_self]
    rfl
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha.trans hr.symm
  · exact h₁
  · exact h₂
  · exact h₃

theorem matching (ha : star a ⬝ᵥ a = 1) (hr : star r ⬝ᵥ r = 1) (hc : star c ⬝ᵥ c = 1)
    (h : score B a r c = 0) :
    ∃ (V : Mat n) (z : ℂ), V ∈ unitaryGroup n ℂ ∧
      V *ᵥ a = r ∧ V *ᵥ (B *ᵥ r) = z • c ∧ Complex.normSq z = weight (B *ᵥ r) := by
  obtain ⟨z,hn,he⟩ := phase (weight_nonneg (B *ᵥ r)) (sub_eq_zero.mp h)
  obtain ⟨V,hv,hv'⟩ := gram_unitary _ _ (matching_gram ha hr hc hn he)
  refine ⟨V,z,hv,?_,?_,hn⟩
  · funext i
    simpa [cols,Matrix.mul_apply,mulVec,dotProduct] using
      congrArg (fun M : Matrix n Two ℂ => M i 0) hv'
  · funext i
    simpa [cols,Matrix.mul_apply,mulVec,dotProduct] using
      congrArg (fun M : Matrix n Two ℂ => M i 1) hv'

end

/-! ## Controlled unitaries -/
section

def gate (F : Two → Mat n) : Joint Two n :=
  Matrix.of fun i j => if i.1=j.1 then F i.1 i.2 j.2 else 0

def control (V : Mat n) (i : Two) := if i=0 then V else 1

omit [DecidableEq n] in
theorem gate_left (F : Two → Mat n) (X : Joint Two n) (i j : Two) :
    part (gate F * X) i j = F i * part X i j := by
  ext a b
  simp [part,gate,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq n] in
theorem gate_right (F : Two → Mat n) (X : Joint Two n) (i j : Two) :
    part (X * (gate F)ᴴ) i j = part X i j * (F j)ᴴ := by
  ext a b
  fin_cases j <;> simp [part,gate,Matrix.mul_apply,Fintype.sum_prod_type]

omit [DecidableEq n] in
theorem gate_block (F : Two → Mat n) (X : Joint Two n) (i j : Two) :
    part (gate F * X * (gate F)ᴴ) i j = F i * part X i j * (F j)ᴴ := by
  rw [gate_right,gate_left]

theorem gate_unitary {V : Mat n} (hv : V ∈ unitaryGroup n ℂ) :
    gate (control V) ∈ unitaryGroup (Two × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  apply part_ext
  intro i j
  have he := gate_block (control V) (1 : Joint Two n) i j
  rw [Matrix.mul_one] at he
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [control,right hv]

omit [DecidableEq n] [Fintype n] in
theorem swap_parts (X : Joint Two n) (i j : Two) :
    part ((pt X)ᵀ) i j = part X j i := rfl

def injection (a c : n → ℂ) : Matrix (Two × n) Two ℂ :=
  Matrix.of fun i j => if i.1=j then (if j=0 then a else c) i.2 else 0

omit [DecidableEq n] in
theorem entry (X : Joint Two n) (a c : n → ℂ) (i j : Two) :
    ((injection a c)ᴴ * X * injection a c) i j =
      star (if i=0 then a else c) ⬝ᵥ (part X i j *ᵥ (if j=0 then a else c)) := by
  rw [Matrix.mul_assoc]
  fin_cases i <;> simp [injection,part,mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,
    mul_ite]

end

/-! ## A two by two minor of the partial transpose -/
section

theorem minor_bound {M : Mat Two} (hp : M.PosSemidef) :
    Complex.normSq (M 1 0) ≤ (M 0 0).re*(M 1 1).re := by
  have h : M 0 1 = star (M 1 0) :=
    (congrArg (fun K => K 0 1) hp.isHermitian.eq).symm
  have hi : (M 0 0).im = 0 := (Complex.le_def.mp (hp.diag_nonneg (i := 0))).2.symm
  have he := (Complex.le_def.mp hp.det_nonneg).1
  rw [det_fin_two,h,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.sub_re,Complex.mul_re,hi,zero_mul,sub_zero,Complex.ofReal_re,Complex.zero_re] at he
  exact sub_nonneg.mp he

variable {X : Joint Two n} {a r c : n → ℂ}

/-- A single controlled unitary turns the score equality into a bound
on the largest singular value of the off-diagonal block. -/
theorem test_bound (hx : APPT X)
    (ha : star a ⬝ᵥ a = 1) (hr : star r ⬝ᵥ r = 1) (hc : star c ⬝ᵥ c = 1)
    (he : score (part X 0 1) a r c = 0) :
    weight (part X 0 1 *ᵥ r) ≤ energy (part X 0 0) a * energy (part X 1 1) c := by
  obtain ⟨V,z,hv,hva,hvb,hz⟩ := matching ha hr hc he
  let T := gate (control V)
  let Y := (pt (T*X*Tᴴ))ᵀ
  have hy : Y.PosSemidef := (hx ⟨T,gate_unitary hv⟩).transpose
  have h := minor_bound (hy.conjTranspose_mul_mul_same (injection r c))
  have h₀ : part Y 0 0 = V * part X 0 0 * Vᴴ := by
    rw [show Y = (pt (T*X*Tᴴ))ᵀ from rfl,swap_parts,gate_block]
    rfl
  have h₁ : part Y 1 1 = part X 1 1 := by
    rw [show Y = (pt (T*X*Tᴴ))ᵀ from rfl,swap_parts,gate_block]
    simp [control]
  have h₂ : part Y 1 0 = V * part X 0 1 := by
    rw [show Y = (pt (T*X*Tᴴ))ᵀ from rfl,swap_parts,gate_block]
    simp [control]
  have hv' : Vᴴ *ᵥ r = a := by rw [← hva,mulVec_mulVec,left hv,one_mulVec]
  have h₃ : star r ⬝ᵥ (V * part X 0 0 * Vᴴ) *ᵥ r = star a ⬝ᵥ part X 0 0 *ᵥ a := by
    rw [← mulVec_mulVec,hv',← mulVec_mulVec,← hva,dot_unitary hv]
  rw [entry,entry,entry,h₀,h₁,h₂] at h
  have h₄ : (V * part X 0 1) *ᵥ r = z • c := by rw [← mulVec_mulVec,hvb]
  simp [h₃,h₄,dotProduct_smul,hc,hz] at h
  exact h

/-- The two-block contraction criterion, with the lowest diagonal
eigenvalues as the two scalar budgets. -/
theorem at_balance (hp : X.PosSemidef) (hx : APPT X)
    (ha : Bottom (part X 0 0) a) (hr : Bottom (objective (part X 0 1)) r)
    (hc : Bottom (part X 1 1) c)
    (he : score (part X 0 1) a r c = 0) : Separable X := by
  let p := energy (part X 0 0) a
  let q := energy (part X 1 1) c
  have h₀ : 0 ≤ p :=
    (Complex.le_def.mp ((hp.submatrix (fun k => (0,k))).dotProduct_mulVec_nonneg a)).1
  have h₁ : 0 ≤ q :=
    (Complex.le_def.mp ((hp.submatrix (fun k => (1,k))).dotProduct_mulVec_nonneg c)).1
  have hm : (part X 0 1)ᴴ * part X 0 1 ≤ (p*q) • (1 : Mat n) :=
    (peak hr).1.trans (smul_le_smul_of_nonneg_right (test_bound hx ha.1 hr.1 hc.1 he)
      Matrix.PosSemidef.one.nonneg)
  have hb := Boundary.contraction_nonneg (0:Two) 1 h₀ h₁ hm
  have h₀' : (part X 0 0 - p • (1 : Mat n)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ha.2)
  have h₁' : (part X 1 1 - q • (1 : Mat n)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hc.2)
  have hs := (hb.add (separable_product (atom_pos (0:Two)) h₀')).add
    (separable_product (atom_pos (1:Two)) h₁')
  have he' : (part X 0 1)ᴴ = part X 1 0 := by rw [Band.part_adj,hp.isHermitian.eq]
  convert hs using 1
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block,he',add_sub_cancel]

end

/-! ## Exchanging the diagonal blocks -/
section

open Real

def turn (t : ℝ) : Mat Two :=
  !![(Real.cos (π*t/2) : ℂ), (Real.sin (π*t/2) : ℂ);
     -(Real.sin (π*t/2) : ℂ), (Real.cos (π*t/2) : ℂ)]

theorem turn_unitary (t : ℝ) : turn t ∈ unitaryGroup Two ℂ := by
  have he := congrArg (fun x : ℝ => (x:ℂ)) (Real.sin_sq_add_cos_sq (π*t/2))
  unfold turn
  generalize Real.cos (π*t/2) = a at *
  generalize Real.sin (π*t/2) = b at *
  push_cast at he
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination he

def jointTurn (n : Type) [DecidableEq n] (t : ℝ) := turn t ⊗ₖ (1 : Mat n)

theorem joint_unitary (t : ℝ) : jointTurn n t ∈ unitaryGroup (Two × n) ℂ := by
  rw [jointTurn,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,left (turn_unitary t),conjTranspose_one,Matrix.one_mul,
    one_kronecker_one]

def rotated (X : Joint Two n) (t : ℝ) := jointTurn n t * X * (jointTurn n t)ᴴ

variable {X : Joint Two n}

theorem part_cont (X : Joint Two n) (i j : Two) :
    Continuous fun t => part (rotated X t) i j := by
  have hu : Continuous turn := by
    apply continuous_matrix
    intro a b
    fin_cases a <;> fin_cases b <;> simp [turn] <;> fun_prop
  have hj : Continuous (jointTurn n) := by
    apply continuous_matrix
    intro a b
    exact (hu.matrix_elem a.1 b.1).mul continuous_const
  have hh : Continuous (rotated X) :=
    (hj.matrix_mul continuous_const).matrix_mul hj.matrix_conjTranspose
  exact continuous_matrix fun a b => hh.matrix_elem (i,a) (j,b)

theorem rotate_zero (X : Joint Two n) : rotated X 0 = X := by
  have h : turn 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn]
  simp [rotated,jointTurn,h]

theorem rotate_one (X : Joint Two n) (i j : Two) (x y : n) :
    part (rotated X 1) i j x y =
      ∑ a, (∑ b, turn 1 i b * X (b,x) (a,y)) * star (turn 1 j a) := by
  simp [part,rotated,jointTurn,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite,ite_mul,apply_ite (starRingEnd ℂ)]

theorem exchange (hp : X.PosSemidef) :
    part (rotated X 1) 0 0 = part (rotated X 0) 1 1 ∧
    part (rotated X 1) 1 1 = part (rotated X 0) 0 0 ∧
    part (rotated X 1) 0 1 = -(part (rotated X 0) 0 1)ᴴ := by
  rw [rotate_zero,Band.part_adj,hp.isHermitian.eq]
  refine ⟨?_,?_,?_⟩ <;> ext x y <;> rw [rotate_one] <;>
    simp [turn,part,Fin.sum_univ_two]

theorem undo (t : ℝ) (h : Separable (rotated X t)) : Separable X := by
  have hs := h.map (turn t)ᴴ (1 : Mat n)ᴴ
  rw [← conjTranspose_kronecker, conjTranspose_conjTranspose] at hs
  change Separable ((jointTurn n t)ᴴ * rotated X t * jointTurn n t) at hs
  rw [rotated,← Matrix.mul_assoc,← Matrix.mul_assoc,left (joint_unitary t),Matrix.one_mul,
    Matrix.mul_assoc,left (joint_unitary t),Matrix.mul_one] at hs
  exact hs

end

/-! ## The qubit theorem -/
section

variable {X : Joint Two n}

/-- The qubit implication applies to the positive cone, with no trace
normalization or nondegeneracy requirement. -/
theorem separable (hp : X.PosSemidef) (hx : APPT X) : Separable X := by
  cases isEmpty_or_nonempty n with
  | inl h =>
    rw [Subsingleton.elim X 0]
    exact Separable.zero
  | inr h =>
    have hdiag (i : Two) (t : ℝ) : (part (rotated X t) i i).IsHermitian :=
      ((hp.mul_mul_conjTranspose_same (jointTurn n t)).submatrix (i, ·)).isHermitian
    obtain ⟨hA,hC,hB⟩ := exchange hp
    obtain ⟨t,_,⟨a,r,c⟩,⟨ha,hr,hc⟩,he⟩ :=
      balance (part_cont X 0 0) (part_cont X 0 1) (part_cont X 1 1)
        (hdiag 0) (hdiag 1) hA hC hB
    apply undo t
    exact at_balance (hp.mul_mul_conjTranspose_same (jointTurn n t))
      (hx.conjugate (joint_unitary t)) ha hr hc he

theorem absolute (hp : X.PosSemidef) : APPT X ↔ ASep X := by
  refine ⟨?_,necessary⟩
  intro hx V
  exact separable (hp.mul_mul_conjTranspose_same V.val) (hx.conjugate V.property)

/-- Johnston's qubit theorem in the E19 formulation. -/
theorem qubit (n : Type) [Fintype n] [DecidableEq n] : Question Two n :=
  fun _ hp _ => absolute hp

end

/-! ## Relabelling and swapping the systems -/
section

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- A global unitary on a relabelled space lifts to a global unitary
on the original one. -/
theorem lift (e : k ≃ m) (X : Mat m) (V : unitaryGroup k ℂ) :
    ∃ U : unitaryGroup m ℂ, V.val * (X.submatrix e e) * V.valᴴ =
      (U.val * X * U.valᴴ).submatrix e e := by
  let M := V.val.submatrix e.symm e.symm
  have hu : M ∈ unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    simp only [M,conjTranspose_submatrix,submatrix_mul_equiv,left V.property,
      submatrix_one_equiv]
  have he : M.submatrix e e = V.val := by
    simp [M,submatrix_submatrix]
  refine ⟨⟨M,hu⟩,?_⟩
  change V.val * X.submatrix e e * V.valᴴ = (M * X * Mᴴ).submatrix e e
  rw [← he,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

variable {X : Joint m n}

theorem rename_appt (e : k ≃ m) (hx : APPT X) :
    APPT (X.submatrix (e.prodCongr (Equiv.refl n)) (e.prodCongr (Equiv.refl n))) := by
  intro V
  let f := e.prodCongr (Equiv.refl n)
  obtain ⟨U,h⟩ := lift f X V
  rw [h]
  exact (hx U).submatrix f

theorem swap_appt (hx : APPT X) :
    APPT (X.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)) := by
  intro V
  obtain ⟨U,h⟩ := lift (Equiv.prodComm n m) X V
  rw [h]
  exact ((hx U).submatrix (Equiv.prodComm n m)).transpose

omit [DecidableEq m] [DecidableEq n] [DecidableEq k] [Fintype n] [Fintype m] [Fintype k] in
theorem rename_sep (e : k ≃ m) (hx : Separable X) :
    Separable (X.submatrix (e.prodCongr (Equiv.refl n)) (e.prodCongr (Equiv.refl n))) := by
  obtain ⟨ι,hι,A,B,hA,hB,rfl⟩ := hx
  refine ⟨ι,hι,fun i => (A i).submatrix e e,B,fun i => (hA i).submatrix e,hB,?_⟩
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [Matrix.sum_apply]

omit [DecidableEq m] [DecidableEq n] [Fintype n] [Fintype m] in
theorem swap_sep (hx : Separable X) :
    Separable (X.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)) := by
  obtain ⟨ι,hι,A,B,hA,hB,rfl⟩ := hx
  refine ⟨ι,hι,B,A,hB,hA,?_⟩
  ext ⟨x,a⟩ ⟨y,b⟩
  simp [Matrix.sum_apply,mul_comm]

end

/-! ## An arbitrary small factor -/
section

variable {m : Type} [Fintype m] [DecidableEq m] {X : Joint m n}

omit [DecidableEq n] [Fintype n] in
theorem one_factor (hm : Fintype.card m ≤ 1) (hp : X.PosSemidef) : Separable X := by
  cases isEmpty_or_nonempty m with
  | inl h =>
    rw [Subsingleton.elim X 0]
    exact Separable.zero
  | inr h =>
    obtain ⟨i⟩ := h
    have he := Fintype.card_le_one_iff.mp hm
    have hh : X = (1 : Mat m) ⊗ₖ part X i i := by
      ext ⟨j,x⟩ ⟨k,y⟩
      simp [he j i,he k i,part]
    rw [hh]
    exact separable_product Matrix.PosSemidef.one (hp.submatrix (i, ·))

theorem small_left (hm : Fintype.card m ≤ 2) (hp : X.PosSemidef)
    (hx : APPT X) : Separable X := by
  rcases hm.eq_or_lt with he | hl
  · let e : Two ≃ m := Fintype.equivOfCardEq (by simp [he,Two])
    have h := separable (hp.submatrix _) (rename_appt e hx)
    have hh := rename_sep e.symm h
    convert hh using 1
    ext ⟨a,x⟩ ⟨b,y⟩
    simp
  exact one_factor (by omega) hp

/-- Absolute PPT coincides with absolute separability for every
positive operator if either index type has at most two elements. -/
theorem small (h : Fintype.card m ≤ 2 ∨ Fintype.card n ≤ 2)
    (hp : X.PosSemidef) : APPT X ↔ ASep X := by
  refine ⟨?_,necessary⟩
  intro hx U
  have hp' := hp.mul_mul_conjTranspose_same U.val
  have hx' := hx.conjugate U.property
  rcases h with hm | hn
  · exact small_left hm hp' hx'
  exact swap_sep (small_left hn (hp'.submatrix _) (swap_appt hx'))

theorem question (h : Fintype.card m ≤ 2 ∨ Fintype.card n ≤ 2) : Question m n :=
  fun _ hp _ => small h hp

end

end E19.Johnston
end
