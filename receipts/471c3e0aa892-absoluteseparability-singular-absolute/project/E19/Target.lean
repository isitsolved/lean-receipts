import E19.Hildebrand
import E19.Normalized
import E19.Redistribute
import Mathlib.Topology.Instances.Matrix
import E19.Decide
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A spectral target equivalent to the entire two-qutrit question

A singular absolutely PPT density matrix in this dimension has the
spectrum of a scaled rank-eight projection. We also remove spectra
already covered by the capped test.
-/
noncomputable section
namespace E19.Hildebrand
open Matrix Frames Ordered
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem zero_tail {a : Fin 9 → ℝ} (hd : Antitone a) (h : feasible a)
    (hz : a 8 = 0) : a 0 = a 7 := by
  by_contra hne
  have hn : 0 < a 0 - a 7 := sub_pos.mpr (lt_of_le_of_ne
    (hd (by decide)) (Ne.symm hne))
  let x := (a 6 + 1) / (a 0 - a 7)
  have hx : x * (a 0 - a 7) = a 6+1 := div_mul_cancel₀ _ hn.ne'
  have hp := h.1.dotProduct_mulVec_nonneg ![x,1,0]
  simp [matrix,hz,dotProduct,mulVec,Fin.sum_univ_succ] at hp
  linarith only [hx,hp]

theorem singular_capped {a : Fin 9 → ℝ} (hd : Antitone a)
    (h : feasible a) (hz : a 8 = 0) : capped a := by
  have he := zero_tail hd h hz
  have h0 : a 2 = a 7 := le_antisymm
    ((hd (by decide : (0 : Fin 9) ≤ 2)).trans_eq he) (hd (by decide))
  have h1 : a 1 = a 7 := le_antisymm
    ((hd (by decide : (0 : Fin 9) ≤ 1)).trans_eq he) (hd (by decide))
  apply capped_of_passes hd
  simp [passes,h0,h1,he,hz,threshold]

theorem singular {ρ : Mat Sites} (h : ρ.IsHermitian) (hz : values h 8 = 0) :
    APPT ρ ↔ ASep ρ := by
  refine ⟨fun hp => capped_test h (singular_capped (descending h) ((appt_iff h).mp hp) hz),
    E19.necessary⟩

theorem diag_trace (a : Fin 9 → ℝ) :
    (Ordered.diag a).trace = ((∑ i, a i : ℝ) : ℂ) := by
  simp only [Ordered.diag,trace_diagonal,Complex.ofReal_sum]
  exact Equiv.sum_comp index (fun i => (a i : ℂ))

theorem values_sum {ρ : Mat Sites} (h : ρ.IsHermitian) (ht : ρ.trace = 1) :
    ∑ i, values h i = 1 := by
  obtain ⟨U,hu,he⟩ := realized h
  rw [he,trace_mul_cycle,left hu,Matrix.one_mul,diag_trace,Complex.ofReal_eq_one] at ht
  exact ht

/-- This is a statement of the remaining problem, with an unrestricted
unitary orbit in the conclusion. -/
def Target : Prop :=
  ∀ a : Fin 9 → ℝ, Antitone a → 0 < a 8 → (∑ i, a i) = 1 → feasible a →
    ¬ capped a → ASep (Ordered.diag a)

theorem reduce : Question Three Three ↔ Target := by
  constructor
  · intro h a hd h0 ht hh _
    have hp : (Ordered.diag a).PosSemidef := Matrix.PosSemidef.diagonal fun i =>
      Complex.zero_le_real.mpr (h0.le.trans (hd (show index i ≤ 8 by omega)))
    apply (h _ hp (by rw [diag_trace,ht,Complex.ofReal_one])).mp
    exact sufficient hd ((matrices_iff _).mpr hh)
  · intro h ρ hp ht
    refine ⟨?_,E19.necessary⟩
    intro ha
    have hf := (appt_iff hp.isHermitian).mp ha
    have hd := descending hp.isHermitian
    by_cases hc : capped (values hp.isHermitian)
    · exact capped_test hp.isHermitian hc
    have hn : 0 ≤ values hp.isHermitian 8 := by
      simpa only [← Ordered.index_values,Equiv.apply_symm_apply] using hp.eigenvalues_nonneg (Ordered.index.symm 8)
    have hpos := lt_of_le_of_ne hn fun e => hc (singular_capped hd hf e.symm)
    have hs := h _ hd hpos (values_sum _ ht) hf hc
    obtain ⟨U,hu,he⟩ := realized hp.isHermitian
    exact he.symm ▸ hs.conjugate hu

end E19.Hildebrand

/-!
## A fixed number of variables for the two-qutrit problem

The matrix entries of a product decomposition are written out here.
The 81 weights may include zeros. All vectors have unit norm, even if
their corresponding weight is zero.
-/
namespace E19.Products
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def Representation (X : Mat Sites) : Prop :=
  ∃ (p : Fin 81 → ℝ) (u v : Fin 81 → Three → ℂ),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
    (∀ r, star (u r) ⬝ᵥ u r = 1) ∧ (∀ r, star (v r) ⬝ᵥ v r = 1) ∧
    ∀ i j k l : Three,
      X (i,k) (j,l) = ∑ r, (p r : ℂ) * ((u r i * conj (u r j)) * (v r k * conj (v r l)))

theorem representation_iff {X : Mat Sites} (ht : X.trace = 1) :
    Representation X ↔ Separable X := by
  rw [← Length.qutrits ht]
  constructor
  · rintro ⟨p,u,v,hp,_,hu,hv,h⟩
    refine ⟨p,u,v,hp,hu,hv,?_⟩
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [h,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,kroneckerMap_apply,
      outer_apply]
  · rintro ⟨p,u,v,hp,hu,hv,he⟩
    refine ⟨p,u,v,hp,Length.weights hu hv he ht,hu,hv,?_⟩
    intro i j k l
    rw [he]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,kroneckerMap_apply,outer_apply]

theorem orbit {X : Mat Sites} (ht : X.trace = 1) : ASep X ↔
    ∀ U ∈ unitaryGroup Sites ℂ, Representation (U*X*Uᴴ) := by
  have e {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) : (U*X*Uᴴ).trace = 1 := by
    rw [trace_mul_cycle,left hu,Matrix.one_mul,ht]
  exact ⟨fun h U hu => (representation_iff (e hu)).mpr (h ⟨U,hu⟩),
    fun h U => (representation_iff (e U.property)).mp (h U U.property)⟩

/-- The normalized sufficient theorem with every output entry specified. -/
theorem projectors {P Q : Joint Three Three} (hp : OneProjection P)
    (hq : OneProjection Q) (h : P * Q = 0) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    (hcert : threshold s t ≤ 2) :
    let ρ := (9+s+t)⁻¹ • ((1 : Joint Three Three) + s • P + t • Q)
    ∀ U ∈ unitaryGroup Sites ℂ, Representation (U*ρ*Uᴴ) := by
  obtain ⟨_,htr,hs,_⟩ := projector_density hp hq h ht hst hcert
  exact (orbit htr).mp hs

/-- Fixed-size polynomial formulation. The quantifiers range over the
reals and complexes, so there are still infinitely many inputs. -/
def FiniteForm : Prop :=
  ∀ a : Fin 9 → ℝ, Antitone a → 0 < a 8 → (∑ i, a i) = 1 →
    Hildebrand.scalar a false → Hildebrand.scalar a true →
    ∀ U ∈ unitaryGroup Sites ℂ, Representation (U * Ordered.diag a * Uᴴ)

theorem equivalent : Question Three Three ↔ FiniteForm := by
  constructor
  · intro h a hd ha ht h₁ h₂
    have hp : (Ordered.diag a).PosSemidef := Matrix.PosSemidef.diagonal fun i =>
      Complex.zero_le_real.mpr (ha.le.trans (hd (show Ordered.index i ≤ 8 by omega)))
    have he : (Ordered.diag a).trace = 1 := by
      rw [Hildebrand.diag_trace,ht,Complex.ofReal_one]
    apply (orbit he).mp
    apply (h _ hp he).mp
    apply Hildebrand.sufficient hd
    apply (Hildebrand.matrices_iff _).mpr
    exact ⟨(Hildebrand.scalar_iff hd ha.le false).mpr h₁,
      (Hildebrand.scalar_iff hd ha.le true).mpr h₂⟩
  · intro h
    apply Hildebrand.reduce.mpr
    intro a hd ha ht hf _
    have he : (Ordered.diag a).trace = 1 := by
      rw [Hildebrand.diag_trace,ht,Complex.ofReal_one]
    exact (orbit he).mpr (h a hd ha ht ((Hildebrand.scalar_iff hd ha.le false).mp hf.1)
      ((Hildebrand.scalar_iff hd ha.le true).mp hf.2))

end E19.Products

/-!
## Three equal largest eigenvalues

For this spectrum the interval bound is necessary. Evaluating the
Hildebrand matrix on (1,1,1) gives the other implication directly.
-/
namespace E19.Hildebrand
open Matrix Ordered
open scoped ComplexOrder MatrixOrder

theorem three_top {ρ : Mat Sites} (h : ρ.IsHermitian)
    (h₁ : values h 0 = values h 2) (h₂ : values h 3 = values h 8) :
    (APPT ρ ↔ ASep ρ) ∧ (ASep ρ ↔ values h 0 ≤ 2*values h 8) := by
  let a := values h
  have hd : Antitone a := descending h
  have htop : a 1 = a 2 :=
    le_antisymm ((hd (by decide : (0 : Fin 9) ≤ 1)).trans_eq h₁) (hd (by decide))
  have hl (i : Fin 9) (hi : 3 ≤ i) : a i = a 8 :=
    le_antisymm ((hd hi).trans_eq h₂) (hd (by omega))
  change a 0 = a 2 at h₁
  change a 3 = a 8 at h₂
  have hn (ha : APPT ρ) : a 0 ≤ 2*a 8 := by
    have hh : (matrix a false).PosSemidef := ((appt_iff h).mp ha).1
    have he := hh.dotProduct_mulVec_nonneg ![1,1,1]
    simp [matrix,dotProduct,mulVec,Fin.sum_univ_succ] at he
    linarith only [he,h₁,h₂,htop,hl 4 (by decide),hl 5 (by decide),
      hl 6 (by decide),hl 7 (by decide)]
  have hs (hb : a 0 ≤ 2*a 8) : ASep ρ := by
    apply spectrum_test h
    change passes a
    rw [passes,h₁,htop,hl 7 (by decide),sub_self,threshold_equal le_rfl]
    linarith only [hb,h₁]
  exact ⟨⟨fun ha => hs (hn ha),E19.necessary⟩,fun ha => hn (E19.necessary ha),hs⟩

end E19.Hildebrand
end

/-!
## Compactness of the normalized separable states

The length bound makes the parameter space a fixed product of a
probability simplex and finitely many unit spheres. As a consequence,
a limit of normalized separable states is separable. This also applies
after any fixed global change of basis.
-/
noncomputable section
namespace E19.Closed
open Matrix Frames Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {m n : Type} [Fintype m] [Fintype n]

def sphere (m : Type) [Fintype m] := {x : m → ℂ | star x ⬝ᵥ x = 1}

theorem sphere_compact (m : Type) [Fintype m] : IsCompact (sphere m) := by
  have hc : IsCompact {x : m → ℂ | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall (0 : ℂ) 1
  apply hc.of_isClosed_subset
  · unfold sphere
    apply isClosed_eq _ continuous_const
    simp only [dot_weight,weight]
    apply Complex.continuous_ofReal.comp
    exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  intro x hx i
  change star x ⬝ᵥ x = 1 at hx
  rw [dot_weight,Complex.ofReal_eq_one,weight] at hx
  have he := Finset.single_le_sum (f := fun j => Complex.normSq (x j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [hx,Complex.normSq_eq_norm_sq] at he
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith only [he]

def simplex (r : ℕ) := {p : Fin r → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem simplex_compact (r : ℕ) : IsCompact (simplex r) := by
  have hc : IsCompact {p : Fin r → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · change IsClosed ({p : Fin r → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∑ i, p i = 1})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  rintro p ⟨hp,ht⟩ i
  exact ⟨hp i,(Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)).trans_eq ht⟩

abbrev Data (r : ℕ) (m n : Type) := (Fin r → ℝ) × (Fin r → m → ℂ) × (Fin r → n → ℂ)

def matrix {r : ℕ} (z : Data r m n) : Joint m n :=
  ∑ i, z.1 i • (outer (z.2.1 i) (z.2.1 i) ⊗ₖ outer (z.2.2 i) (z.2.2 i))

omit [Fintype m] [Fintype n] in
theorem continuous_matrix_map {r : ℕ} : Continuous (matrix : Data r m n → Joint m n) := by
  apply continuous_matrix
  intro i j
  simp only [matrix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,kroneckerMap_apply,
    outer_apply]
  apply continuous_finsetSum
  intro k _
  fun_prop

variable [DecidableEq m] [DecidableEq n]

theorem compact : IsCompact {X : Joint m n | Separable X ∧ X.trace = 1} := by
  let r := Fintype.card (m × n)^2
  have hc : IsCompact {u : Fin r → m → ℂ | ∀ i, u i ∈ sphere m} :=
    isCompact_pi_infinite fun _ => sphere_compact m
  have hd : IsCompact {v : Fin r → n → ℂ | ∀ i, v i ∈ sphere n} :=
    isCompact_pi_infinite fun _ => sphere_compact n
  have hi := ((simplex_compact r).prod (hc.prod hd)).image continuous_matrix_map
  convert hi using 1
  ext X
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨p,u,v,hp,hu,hv,he⟩ := Length.exact_length hs ht
    exact ⟨(p,u,v),⟨⟨hp,Length.weights hu hv he ht⟩,hu,hv⟩,he.symm⟩
  · rintro ⟨⟨p,u,v⟩,⟨⟨hp,ht⟩,hu,hv⟩,rfl⟩
    change ∀ i, star (u i) ⬝ᵥ u i = 1 at hu
    change ∀ i, star (v i) ⬝ᵥ v i = 1 at hv
    change ∑ i, p i = 1 at ht
    refine ⟨(Convex.PureMixture.mixture ⟨r,p,u,v,hp,ht,hu,hv,rfl⟩).cone,?_⟩
    simp only [matrix,trace_sum,trace_smul,trace_kronecker,outer_trace,hu,hv,mul_one,
      Complex.real_smul,← Complex.ofReal_sum,ht,Complex.ofReal_one]

theorem absolute : IsClosed {X : Joint m n | ASep X ∧ X.trace = 1} := by
  let S := {X : Joint m n | Separable X ∧ X.trace = 1}
  let act (U : unitaryGroup (m × n) ℂ) (X : Joint m n) := U.val * X * U.valᴴ
  have he : {X : Joint m n | ASep X ∧ X.trace = 1} = ⋂ U, act U ⁻¹' S := by
    ext X
    simp only [Set.mem_iInter, Set.mem_preimage, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs,ht⟩ U
      refine ⟨hs U,?_⟩
      unfold act
      rw [trace_mul_cycle,left U.property,Matrix.one_mul,ht]
    · intro h
      exact ⟨fun U => (h U).1,by simpa [act] using (h 1).2⟩
  rw [he]
  exact isClosed_iInter fun U => compact.isClosed.preimage (show Continuous (act U) by
    unfold act
    fun_prop)

theorem limit {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → Joint m n} {Y : Joint m n}
    (h : ∀ i, ASep (X i)) (ht : ∀ i, (X i).trace = 1) (hy : Tendsto X l (𝓝 Y)) :
    ASep Y :=
  (absolute.mem_of_tendsto hy (Eventually.of_forall fun i => ⟨h i,ht i⟩)).1

end E19.Closed

/-!
## A reduction to strictly ordered positive integers

If the two-qutrit statement is false, there is a counterexample with
nine distinct eigenvalues proportional to integers. The integers still
pass the absolute PPT test after subtracting 1 from every entry. There
is no upper bound here on the integers, or restriction on the unitary.
-/
namespace E19.Lattice
open Matrix Frames Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem shift {a b : Fin 9 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, r ≤ a i-b i ∧ a i-b i ≤ 2*r) :
    ASep (Ordered.diag a - Ordered.diag b) := by
  let Z := Ordered.diag a - Ordered.diag b - r • (1 : Mat Sites)
  have e : r • (1 : Mat Sites) = diagonal (fun _ => (r : ℂ)) := by
    ext i j
    by_cases eq : i = j <;> simp [eq,Complex.real_smul]
  have h₁ : Z.PosSemidef := by
    unfold Z
    rw [Ordered.diag,Ordered.diag,e,diagonal_sub,diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.zero_le_real,sub_nonneg]
    exact (h _).1
  have h₂ : Z ≤ r • 1 := by
    unfold Z
    rw [← sub_nonneg,e,Ordered.diag,Ordered.diag,diagonal_sub,diagonal_sub,diagonal_sub]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Pi.zero_apply]
    rw [← Complex.ofReal_sub,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.zero_le_real]
    linarith only [(h (Ordered.index i)).2]
  convert Band.absolute h₁ h₂ hr using 1
  unfold Z
  abel

def raised (a : Fin 9 → ℝ) (n : ℕ) (i : Fin 9) : ℕ :=
  ⌊((n:ℝ)+1)*a i⌋₊ + (19-i.val)

def reals (q : Fin 9 → ℕ) (i : Fin 9) : ℝ := q i

def down (q : Fin 9 → ℕ) (i : Fin 9) : ℕ := q i-1

theorem strict {a : Fin 9 → ℝ} (hd : Antitone a) (n : ℕ) :
    StrictAnti (raised a n) := by
  intro i j hij
  have ht := Nat.floor_mono (mul_le_mul_of_nonneg_left (hd hij.le)
    (show 0 ≤ (n:ℝ)+1 by positivity))
  unfold raised
  omega

theorem bounds {a : Fin 9 → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) (i : Fin 9) :
    (10 : ℝ) ≤ reals (raised a n) i - ((n:ℝ)+1)*a i ∧
    reals (raised a n) i - ((n:ℝ)+1)*a i ≤ 19 := by
  have h₁ := Nat.floor_le (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (ha i))
  have h₂ := Nat.lt_floor_add_one (((n:ℝ)+1)*a i)
  have h₃ : (i.val:ℝ) ≤ 8 := by exact_mod_cast (show i.val ≤ 8 by omega)
  have h₄ : (0 : ℝ) ≤ i.val := by positivity
  simp only [reals,raised,Nat.cast_add,Nat.cast_sub (show i.val ≤ 19 by omega),Nat.cast_ofNat]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem test {q : Fin 9 → ℕ} (hd : Antitone q) :
    Decide.appt (fun i => (q i : ℚ)) = true ↔ APPT (Ordered.diag (reals q)) := by
  have h : Antitone (reals q) := fun _ _ hij => Nat.cast_le.mpr (hd hij)
  have h₀ : 0 ≤ reals q 8 := Nat.cast_nonneg _
  have he : Decide.cast (fun i => (q i : ℚ)) = reals q := by
    funext i
    simp [Decide.cast,reals]
  rw [Decide.appt,Bool.and_eq_true,Decide.minor_spec,Decide.minor_spec,he,
    ← Hildebrand.scalar_iff h h₀,← Hildebrand.scalar_iff h h₀]
  exact ⟨fun hh => Hildebrand.sufficient h ((Hildebrand.matrices_iff _).mpr hh),
    fun hh => (Hildebrand.matrices_iff _).mp (Hildebrand.necessary hh)⟩

theorem diagonal_add (a : Fin 9 → ℝ) (m r : ℝ) :
    Ordered.diag (fun i => m*a i+r) = m • Ordered.diag a + r • (1 : Mat Sites) := by
  ext i j
  by_cases h : i = j <;> simp [Ordered.diag,h,Complex.real_smul]

theorem prior {a : Fin 9 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hp : APPT (Ordered.diag a)) (n : ℕ) :
    APPT (Ordered.diag (reals (down (raised a n)))) := by
  let m := (n:ℝ)+1
  have h (i : Fin 9) : 9 ≤ reals (down (raised a n)) i - (m*a i+0) ∧
      reals (down (raised a n)) i - (m*a i+0) ≤ 2*9 := by
    have he : reals (down (raised a n)) i = reals (raised a n) i - 1 := by
      unfold reals down
      rw [Nat.cast_sub (show 1 ≤ raised a n i by unfold raised; omega),Nat.cast_one]
    rw [he]
    unfold m
    constructor <;> linarith only [(bounds ha n i).1,(bounds ha n i).2]
  have hs := shift (b := fun i => m*a i+0) (by norm_num : (0:ℝ) ≤ 9) h
  rw [diagonal_add,zero_smul,add_zero] at hs
  simpa only [sub_add_cancel] using
    (necessary hs).add (hp.scale (show 0 ≤ m by unfold m; positivity))

/-- The test is run one step below the integer spectrum. -/
def Problem : Prop :=
  ∀ q : Fin 9 → ℕ, StrictAnti q → 1 < q 8 →
    Decide.appt (fun i => (down q i : ℚ)) = true → ASep (Ordered.diag (reals q))

theorem from_question (h : Question Three Three) : Problem := by
  intro q hd hq ht
  have he (i : Fin 9) : 1 < q i := hq.trans_le (hd.antitone (by omega))
  have hr : Antitone (down q) := fun _ _ hij => Nat.sub_le_sub_right (hd.antitone hij) _
  have hs := ((test hr).mp ht).add (necessary (absolute_one (m := Three) (n := Three)))
  have eq : Ordered.diag (reals (down q)) + 1 = Ordered.diag (reals q) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Ordered.diag,down,reals,Nat.cast_sub (he (Ordered.index i)).le]
    simp [Ordered.diag,hij]
  rw [eq] at hs
  have hp : (Ordered.diag (reals q)).PosSemidef := Matrix.PosSemidef.diagonal fun i =>
    Complex.zero_le_real.mpr (Nat.cast_nonneg _)
  let c := ∑ i, reals q i
  have hc : 0 < c := Finset.sum_pos (fun i _ => Nat.cast_pos.mpr (by
    have := he i; omega)) Finset.univ_nonempty
  have heq : (c⁻¹ • Ordered.diag (reals q)).trace = 1 := by
    rw [trace_smul,Hildebrand.diag_trace,Complex.real_smul,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (inv_mul_cancel₀ hc.ne') |>.trans Complex.ofReal_one
  have hz := (h _ (hp.smul (inv_nonneg.mpr hc.le)) heq).mp (hs.scale (inv_nonneg.mpr hc.le))
  simpa only [smul_inv_smul₀ hc.ne'] using hz.scale hc.le

theorem add_noise (h : Problem) {a : Fin 9 → ℝ} (hd : Antitone a) (ha : ∀ i, 0 ≤ a i)
    (hp : APPT (Ordered.diag a)) (n : ℕ) :
    ASep (Ordered.diag a + (29*(1/((n:ℝ)+1))) • (1 : Mat Sites)) := by
  have hg := strict hd n
  have hr : Antitone (down (raised a n)) := fun _ _ hij =>
    Nat.sub_le_sub_right (hg.antitone hij) _
  have hs := h _ hg (by unfold raised; omega) ((test hr).mpr (prior ha hp n))
  let m := (n:ℝ)+1
  have h₁ (i : Fin 9) : 10 ≤ m*a i+29 - reals (raised a n) i ∧
      m*a i+29 - reals (raised a n) i ≤ 2*10 := by
    unfold m
    constructor <;> linarith only [(bounds ha n i).1,(bounds ha n i).2]
  have h₂ := shift (a := fun i => m*a i+29) (by norm_num : (0:ℝ) ≤ 10) h₁
  rw [diagonal_add] at h₂
  have h₃ := h₂.add hs
  have hm : 0 < m := by unfold m; positivity
  rw [sub_add_cancel] at h₃
  have h₄ := h₃.scale (inv_nonneg.mpr hm.le)
  rw [smul_add,inv_smul_smul₀ hm.ne',smul_smul,mul_comm,← one_div] at h₄
  exact h₄

end E19.Lattice

namespace E19.Lattice
open Matrix Frames Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem remove_noise {X : Mat Sites} (ht : X.trace = 1)
    (h : ∀ n : ℕ, ASep (X+(29*(1/((n:ℝ)+1))) • (1 : Mat Sites))) : ASep X := by
  let δ (n : ℕ) : ℝ := 29*(1/((n:ℝ)+1))
  let D (t : ℝ) := (1+9*t)⁻¹ • (X + t • (1 : Mat Sites))
  have hD (n : ℕ) : ASep (D (δ n)) :=
    (h n).scale (by unfold δ; positivity)
  have htr (n : ℕ) : (D (δ n)).trace = 1 := by
    have hp : 0 < 1 + 9*δ n := by unfold δ; positivity
    unfold D
    rw [trace_smul,trace_add,ht,trace_smul,trace_one,Ordered.card,Complex.real_smul,
      Complex.real_smul]
    have e : (1 : ℂ) + (δ n : ℂ)*((9:ℕ) : ℂ) = ((1+9*δ n : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e,← Complex.ofReal_mul,inv_mul_cancel₀ hp.ne',Complex.ofReal_one]
  have hc : ContinuousAt D 0 := by
    have h₁ : ContinuousAt (fun t : ℝ => 1+9*t) 0 := by fun_prop
    have h₂ : ContinuousAt (fun t : ℝ => X + t • (1 : Mat Sites)) 0 := by fun_prop
    exact (h₁.inv₀ (by norm_num)).smul h₂
  have he : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero,δ] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 29)
  have hlim : Tendsto (fun n => D (δ n)) atTop (𝓝 X) := by
    have e : D 0 = X := by simp [D]
    simpa only [Function.comp_def,e] using (hc.tendsto.comp he)
  exact Closed.limit hD htr hlim

/-- Distinct integer spectra with one unit of absolute PPT slack suffice.
Both directions of this reduction keep all global unitaries. -/
theorem equivalent : Question Three Three ↔ Problem := by
  refine ⟨from_question,fun h => Hildebrand.reduce.mpr ?_⟩
  intro a hd ha ht hf _
  have hp := Hildebrand.sufficient hd ((Hildebrand.matrices_iff a).mpr hf)
  exact remove_noise (by rw [Hildebrand.diag_trace,ht,Complex.ofReal_one])
    (add_noise h hd (fun i => ha.le.trans (hd (by omega))) hp)

theorem counterexample : ¬ Question Three Three ↔
    ∃ q : Fin 9 → ℕ, StrictAnti q ∧ 1 < q 8 ∧
      Decide.appt (fun i => (down q i : ℚ)) = true ∧ ¬ ASep (Ordered.diag (reals q)) := by
  rw [equivalent,Problem]
  push Not
  rfl

end E19.Lattice
