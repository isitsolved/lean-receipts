import E19.Endpoints
import E19.Projections
import E19.Ordered

/-!
# Exact equal-weight result for every rank-two orthogonal projection

The statement uses ordinary matrix rank and Hermitian idempotence.
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem rank_two_frame {n : Type} [Fintype n] [DecidableEq n]
    {P : Mat n} (h : P.IsHermitian) (hi : P*P=P) (hr : P.rank = 2) :
    ∃ x y : n → ℂ, OrthoPair x y ∧ P = outer x x + outer y y := by
  classical
  have hs : (Finset.univ.filter (fun k => h.eigenvalues k ≠ 0)).card = 2 := by
    rw [h.rank_eq_card_non_zero_eigs] at hr
    simpa only [Fintype.card_subtype] using hr
  obtain ⟨i,j,hij,hset⟩ := Finset.card_eq_two.mp hs
  have active (k : n) : h.eigenvalues k ≠ 0 ↔ k = i ∨ k = j := by
    simpa using (Finset.ext_iff.mp hset k)
  obtain ⟨V,hv,he⟩ := diagonalize h
  let D := diagonal fun k => (h.eigenvalues k : ℂ)
  have he' : Vᴴ*P*V = D := he
  have hd : D*D = D := by
    rw [← he']
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, right hv, Matrix.one_mul,
      ← Matrix.mul_assoc P P, hi]
  have hone (k : n) (hk : h.eigenvalues k ≠ 0) : (h.eigenvalues k : ℂ) = 1 := by
    have e := congrArg (fun M : Mat n => M k k) hd
    simp only [D, diagonal_mul_diagonal, diagonal_apply_eq] at e
    exact mul_left_cancel₀ (show (h.eigenvalues k : ℂ) ≠ 0 by exact_mod_cast hk)
      (e.trans (mul_one _).symm)
  have heq : D = atom i i + atom j j := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases hai : a = i
      · subst a
        simp [D, atom, Ne.symm hij, hone i ((active i).mpr (.inl rfl))]
      by_cases haj : a = j
      · subst a
        simp [D, atom, hij, hone j ((active j).mpr (.inr rfl))]
      have hz : h.eigenvalues a = 0 :=
        Classical.byContradiction fun hn => ((active a).mp hn).elim hai haj
      simp [D, atom, Ne.symm hai, Ne.symm haj, hz]
    · have hn (k : n) : ¬(k = a ∧ k = b) := fun h => hab (h.1.symm.trans h.2)
      simp [D, atom, hab, hn]
  have hp : OrthoPair (basisVec i) (basisVec j) :=
    ⟨by simp [basis_dot], by simp [basis_dot], by simp [basis_dot,hij]⟩
  refine ⟨_,_,hp.map hv,?_⟩
  rw [← map_atom, ← map_atom, ← Matrix.add_mul, ← Matrix.mul_add, ← heq, ← he',
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, right hv, Matrix.one_mul, Matrix.mul_assoc,
    right hv, Matrix.mul_one]

theorem rank_two_endpoint {P : Joint Three Three} (h : P.IsHermitian) (hi : P*P=P)
    (hr : P.rank = 2) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := (9+2*t)⁻¹ • ((1 : Joint Three Three) + t • P)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ (APPT ρ ↔ ASep ρ) ∧ (ASep ρ ↔ t ≤ Real.sqrt 2) := by
  obtain ⟨x,y,hxy,hp⟩ := rank_two_frame h hi hr
  have he : (9+2*t)⁻¹ • ((1 : Joint Three Three) + t • P) = state x y t t := by
    rw [state, spikes, hp, smul_add t, show (9:ℝ)+2*t = 9+t+t by ring]
  dsimp only
  rw [he]
  have hd := state_density hxy ht ht
  exact ⟨hd.1,hd.2,equal_equivalence hxy ht,equal_endpoint hxy ht⟩

end E19

/-!
## From the separable cone to convex combinations of pure product states

The normalized formulation in Formal Conjectures, Open Quantum Problem
15, uses a natural number of terms and two local density matrices for
each probability. We obtain the stronger pure-state representation by
diagonalizing both factors of every product. Zero weights are harmless.
-/
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

namespace Convex
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def Density (X : Mat m) : Prop := X.PosSemidef ∧ X.trace = 1

def Mixture (X : Joint m n) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (A : Fin r → Mat m) (B : Fin r → Mat n),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Density (A i)) ∧ (∀ i, Density (B i)) ∧
      X = ∑ i, p i • (A i ⊗ₖ B i)

def PureMixture (X : Joint m n) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (u : Fin r → m → ℂ) (v : Fin r → n → ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
      (∀ i, star (v i) ⬝ᵥ v i = 1) ∧
      X = ∑ i, p i • (outer (u i) (u i) ⊗ₖ outer (v i) (v i))

def Absolute (X : Joint m n) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (m × n) ℂ, Mixture (U * X * star U)

omit [DecidableEq m] [DecidableEq n] in
theorem PureMixture.mixture {X : Joint m n} (h : PureMixture X) : Mixture X := by
  obtain ⟨r,p,u,v,hp,ht,hu,hv,he⟩ := h
  exact ⟨r,p,fun i => outer (u i) (u i), fun i => outer (v i) (v i),hp,ht,
    fun i => ⟨outer_pos _,(outer_trace _ _).trans (hu i)⟩,
    fun i => ⟨outer_pos _,(outer_trace _ _).trans (hv i)⟩,he⟩

omit [DecidableEq m] [DecidableEq n] in
theorem Mixture.cone {X : Joint m n} (h : Mixture X) : Separable X := by
  obtain ⟨r,p,A,B,hp,_,ha,hb,rfl⟩ := h
  exact Separable.sum _ _ fun i _ =>
    (separable_product (ha i).1 (hb i).1).scale (hp i)

theorem spectral {A : Mat m} (h : A.PosSemidef) :
    ∃ (p : m → ℝ) (u : m → m → ℂ), (∀ i, 0 ≤ p i) ∧
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧ A = ∑ i, p i • outer (u i) (u i) := by
  obtain ⟨V,hv,he⟩ := diagonalize h.isHermitian
  let p := h.isHermitian.eigenvalues
  have hd : diagonal (fun i => (p i : ℂ)) = ∑ i, p i • atom i i := by
    ext i j
    simp [Matrix.sum_apply,atom,Matrix.single_apply,Complex.real_smul,diagonal_apply,
      ite_and,eq_comm]
  refine ⟨p,fun i => V *ᵥ basisVec i,h.eigenvalues_nonneg,fun i => ?_,?_⟩
  · rw [dot_unitary hv,basis_dot,if_pos rfl]
  · have hA : A = V * diagonal (fun i => (p i : ℂ)) * Vᴴ := by
      unfold p
      rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,right hv,Matrix.one_mul,
        Matrix.mul_assoc,right hv,Matrix.mul_one]
    rw [hA, hd, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mul_smul,Matrix.smul_mul,map_atom]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem tensor_sums {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (A : ι → Mat m) (B : κ → Mat n) :
    (∑ i, p i • A i) ⊗ₖ (∑ j, q j • B j) =
      ∑ i, ∑ j, (p i*q j) • (A i ⊗ₖ B j) := by
  ext a b
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pure {X : Joint m n} (hs : Separable X) (ht : X.trace = 1) : PureMixture X := by
  obtain ⟨κ,inst,A,B,ha,hb,hX⟩ := hs
  choose p u hp hu ea using fun i => spectral (ha i)
  choose q v hq hv eb using fun i => spectral (hb i)
  let e := (Fintype.equivFin (κ × m × n)).symm
  let a := fun i => p (e i).1 (e i).2.1 * q (e i).1 (e i).2.2
  let x := fun i => u (e i).1 (e i).2.1
  let y := fun i => v (e i).1 (e i).2.2
  have hx : ∀ i, star (x i) ⬝ᵥ x i = 1 := fun _ => hu _ _
  have hy : ∀ i, star (y i) ⬝ᵥ y i = 1 := fun _ => hv _ _
  have he : X = ∑ i, a i • (outer (x i) (x i) ⊗ₖ outer (y i) (y i)) := by
    let f := fun t : κ × m × n =>
      (p t.1 t.2.1*q t.1 t.2.2) •
        (outer (u t.1 t.2.1) (u t.1 t.2.1) ⊗ₖ outer (v t.1 t.2.2) (v t.1 t.2.2))
    change X = ∑ i, f (e i)
    rw [e.sum_comp, Fintype.sum_prod_type,hX]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ea i, eb i,Fintype.sum_prod_type]
    exact tensor_sums (p i) (q i) (fun j => outer (u i j) (u i j)) (fun j => outer (v i j) (v i j))
  refine ⟨_,a,x,y,fun i => mul_nonneg (hp _ _) (hq _ _),?_,hx,hy,he⟩
  rw [he,trace_sum] at ht
  simpa only [trace_smul,trace_kronecker,outer_trace,hx,hy,mul_one,Complex.real_smul,
    ← Complex.ofReal_sum,Complex.ofReal_eq_one] using ht

theorem mixture_iff {X : Joint m n} (ht : X.trace = 1) : Mixture X ↔ Separable X :=
  ⟨Mixture.cone,fun h => (pure h ht).mixture⟩

theorem absolute_iff {X : Joint m n} (ht : X.trace = 1) : Absolute X ↔ ASep X := by
  constructor
  · exact fun h U => (h U U.property).cone
  · intro h U hu
    apply (mixture_iff _).mpr (h ⟨U,hu⟩)
    change (U*X*Uᴴ).trace = 1
    rw [trace_mul_cycle,left hu, Matrix.one_mul,ht]

theorem absolute_pure {X : Joint m n} (hs : ASep X) (ht : X.trace = 1)
    (U : Mat (m × n)) (hu : U ∈ unitaryGroup (m × n) ℂ) :
    PureMixture (U*X*Uᴴ) := by
  exact pure (hs ⟨U,hu⟩) (by rw [trace_mul_cycle,left hu,Matrix.one_mul,ht])

end Convex
end E19

/-!
## End-to-end statements with trace-one local density matrices

Absolute separability here has the normalized quantifiers of Open
Quantum Problem 15. The equivalence with the cone is proved for every
finite bipartite system, without any dimension restriction.
-/
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

namespace Convex
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def AbsolutePPT (X : Joint m n) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (m × n) ℂ, (pt (U * X * star U)).PosSemidef

theorem ppt_iff {X : Joint m n} : AbsolutePPT X ↔ APPT X :=
  ⟨fun h U => h U U.property,fun h U hu => h ⟨U,hu⟩⟩

theorem formulation :
    Question m n ↔ ∀ X : Joint m n, Density X → AbsolutePPT X → Absolute X := by
  refine ⟨fun h X hd hp => (absolute_iff hd.2).mpr
    ((h X hd.1 hd.2).mp (ppt_iff.mp hp)),?_⟩
  intro h X hx ht
  exact ⟨fun hp => (absolute_iff ht).mp (h X ⟨hx,ht⟩ (ppt_iff.mpr hp)),necessary⟩

theorem weighted {P Q : Joint Three Three} (hp : OneProjection P)
    (hq : OneProjection Q) (h : P*Q = 0) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    (hc : threshold s t ≤ 2) :
    let ρ := (9+s+t)⁻¹ • ((1 : Joint Three Three)+s • P+t • Q)
    Density ρ ∧ Absolute ρ ∧ AbsolutePPT ρ := by
  obtain ⟨hx,he,ha,hb⟩ := projector_density hp hq h ht hst hc
  exact ⟨⟨hx,he⟩,(absolute_iff he).mpr ha,ppt_iff.mpr hb⟩

theorem rank_two {P : Joint Three Three} (h : P.IsHermitian) (hi : P*P=P)
    (hr : P.rank = 2) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := (9+2*t)⁻¹ • ((1 : Joint Three Three)+t • P)
    Density ρ ∧ (AbsolutePPT ρ ↔ Absolute ρ) ∧ (Absolute ρ ↔ t ≤ Real.sqrt 2) := by
  obtain ⟨hx,he,ha,hb⟩ := rank_two_endpoint h hi hr ht
  exact ⟨⟨hx,he⟩,ppt_iff.trans (ha.trans (absolute_iff he).symm),(absolute_iff he).trans hb⟩

theorem equal_spectrum {ρ : Joint Three Three} (h : Density ρ)
    (h₁ : Ordered.values h.1.isHermitian 0 = Ordered.values h.1.isHermitian 1)
    (h₂ : Ordered.values h.1.isHermitian 2 = Ordered.values h.1.isHermitian 8) :
    AbsolutePPT ρ ↔ Absolute ρ := by
  have hn : 0 ≤ Ordered.values h.1.isHermitian 8 := by
    rw [← Ordered.index.apply_symm_apply 8, Ordered.index_values]
    exact h.1.eigenvalues_nonneg _
  rw [ppt_iff,absolute_iff h.2]
  exact Ordered.flat_equal h.1.isHermitian hn h₁ h₂

theorem spectrum_test {ρ : Joint Three Three} (h : Density ρ)
    (hc : Ordered.passes (Ordered.values h.1.isHermitian)) : Absolute ρ :=
  (absolute_iff h.2).mpr (Ordered.spectrum_test h.1.isHermitian hc)

end Convex

namespace Ordered

/-- Four equalities specify the entire descending spectrum because the
third and last entries coincide. -/
def shape (d : Fin 9 → ℝ) (s t : ℝ) : Prop :=
  d 0 = (1+s)/(9+s+t) ∧ d 1 = (1+t)/(9+s+t) ∧ d 2 = 1/(9+s+t) ∧ d 8 = 1/(9+s+t)

theorem state_of_shape {ρ : Mat Sites} (h : ρ.IsHermitian) {s t : ℝ}
    (hs : shape (values h) s t) :
    ∃ x y : Sites → ℂ, OrthoPair x y ∧ ρ = state x y s t := by
  obtain ⟨U,hu,he⟩ := realized h
  obtain ⟨h₀,h₁,h₂,h₈⟩ := hs
  have hd : diag (values h) = state (dir 0) (dir 1) s t := by
    rw [flat_diag (descending h) (h₂.trans h₈.symm),h₀,h₁,h₈]
    simp only [state,spikes,div_eq_mul_inv]
    module
  have hp : OrthoPair (dir 0) (dir 1) := dir_pair (by decide)
  exact ⟨_,_,hp.map hu,he.trans (by rw [hd,state_action _ _ _ _ hu])⟩

theorem weighted_spectrum {ρ : Mat Sites} (h : ρ.IsHermitian) {s t : ℝ}
    (hshape : shape (values h) s t) (ht : 0 ≤ t) (hst : t ≤ s) (hc : threshold s t ≤ 2) :
    Convex.Density ρ ∧ Convex.Absolute ρ ∧ Convex.AbsolutePPT ρ := by
  obtain ⟨x,y,hxy,rfl⟩ := state_of_shape h hshape
  obtain ⟨hp,he,ha,hb⟩ := certified_density hxy ht hst hc
  exact ⟨⟨hp,he⟩,(Convex.absolute_iff he).mpr ha,Convex.ppt_iff.mpr hb⟩

theorem example_589 {ρ : Mat Sites} (h : ρ.IsHermitian)
    (hs : values h 0 = 130/589) (ht : values h 1 = 109/589)
    (ha : values h 2 = 50/589) (hb : values h 8 = 50/589) :
    Convex.Density ρ ∧ Convex.Absolute ρ ∧ Convex.AbsolutePPT ρ := by
  apply weighted_spectrum h (s := 8/5) (t := 59/50) _ (by norm_num) (by norm_num)
    Examples.curve.le
  norm_num [shape,hs,ht,ha,hb]

end Ordered
end E19

/-!
## An explicit bound on the length of a pure product mixture

In joint dimension d the number of terms can be taken to be d².
A complex dependence of Hermitian matrices yields a real one by taking
adjoints. Moving the weights along this relation removes a summand while
leaving the matrix unchanged. Trace one restores the sum of the weights.
-/
namespace E19.Length
open Matrix Module Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {d ι : Type} [Fintype d] [Fintype ι]

theorem relation (P : ι → Mat d) (hp : ∀ i, (P i).IsHermitian)
    (h : Fintype.card d ^ 2 < Fintype.card ι) :
    ∃ c : ι → ℝ, (∃ j, 0 < c j) ∧ ∑ i, c i • P i = 0 := by
  have hn : ¬ LinearIndependent ℂ P := by
    intro hi
    apply (not_le.mpr h)
    simpa [Mat,finrank_matrix,pow_two] using hi.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨f,hf,j,hj⟩ := hn
  let z (i : ι) := conj (f j) * f i
  have hz : ∑ i, z i • P i = 0 := by
    simp only [z,mul_smul,← Finset.smul_sum,hf,smul_zero]
  have hw := congrArg Matrix.conjTranspose hz
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    fun i => (hp i).eq,Matrix.conjTranspose_zero] at hw
  refine ⟨fun i => 2*(z i).re,⟨j,?_⟩,?_⟩
  · change 0 < 2 * (conj (f j) * f j).re
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact mul_pos (by norm_num) (Complex.normSq_pos.mpr hj)
  · have e (i : ι) : (2*(z i).re) • P i = z i • P i + conj (z i) • P i := by
      rw [← add_smul,← Complex.coe_smul]
      congr 1
      apply Complex.ext <;> simp
      ring
    simp only [e,Finset.sum_add_distrib,hz,hw,add_zero]

theorem eliminate (P : ι → Mat d) (hp : ∀ i, (P i).IsHermitian)
    (h : Fintype.card d ^ 2 < Fintype.card ι) (p : ι → ℝ) (h₀ : ∀ i, 0 ≤ p i) :
    ∃ (q : ι → ℝ) (k : ι), (∀ i, 0 ≤ q i) ∧ q k = 0 ∧
      ∑ i, p i • P i = ∑ i, q i • P i := by
  obtain ⟨c,⟨j,hj⟩,hc⟩ := relation P hp h
  let S := Finset.univ.filter fun i => 0 < c i
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S (fun i => p i / c i)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hk' := (Finset.mem_filter.mp hk).2
  let t := p k / c k
  have ht : 0 ≤ t := div_nonneg (h₀ k) hk'.le
  refine ⟨fun i => p i - t*c i,k,?_,sub_eq_zero.mpr (div_mul_cancel₀ _ hk'.ne').symm,?_⟩
  · intro i
    apply sub_nonneg.mpr
    by_cases hi : 0 < c i
    · exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)).trans (h₀ i)
  · simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hc,smul_zero,sub_zero]

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def At (r : ℕ) (X : Joint m n) : Prop :=
  ∃ (p : Fin r → ℝ) (u : Fin r → m → ℂ) (v : Fin r → n → ℂ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, star (u i) ⬝ᵥ u i = 1) ∧
    (∀ i, star (v i) ⬝ᵥ v i = 1) ∧
    X = ∑ i, p i • (outer (u i) (u i) ⊗ₖ outer (v i) (v i))

variable {X : Joint m n} {r : ℕ}

omit [DecidableEq m] [DecidableEq n] in
theorem shorten (h : At (r+1) X) (hr : Fintype.card (m × n) ^ 2 < r+1) : At r X := by
  obtain ⟨p,u,v,hp,hu,hv,he⟩ := h
  let P (i : Fin (r+1)) := outer (u i) (u i) ⊗ₖ outer (v i) (v i)
  have hP (i : Fin (r+1)) : (P i).IsHermitian :=
    ((outer_pos _).kronecker (outer_pos _)).isHermitian
  obtain ⟨q,k,hq,hk,eq⟩ := eliminate P hP (by rwa [Fintype.card_fin]) p hp
  rw [Fin.sum_univ_succAbove (fun i => q i • P i) k,hk,zero_smul,zero_add] at eq
  exact ⟨q ∘ k.succAbove,u ∘ k.succAbove,v ∘ k.succAbove,fun _ => hq _,
    fun _ => hu _,fun _ => hv _,he.trans eq⟩

omit [DecidableEq m] [DecidableEq n] in
theorem pad (h : At r X) (ht : X.trace = 1) : At (r+1) X := by
  obtain ⟨p,u,v,hp,hu,hv,he⟩ := h
  have hr : 0 < r := by
    by_contra! h
    obtain rfl : r = 0 := by omega
    simp [he] at ht
  let j : Fin r := ⟨0,hr⟩
  refine ⟨Fin.cons 0 p, Fin.cons (u j) u, Fin.cons (v j) v,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases <;> simp [hp]
  · intro i
    cases i using Fin.cases <;> simp [hu]
  · intro i
    cases i using Fin.cases <;> simp [hv]
  · rw [Fin.sum_univ_succ]
    simpa using he

theorem exact_length (hs : Separable X) (ht : X.trace = 1) :
    At (Fintype.card (m × n) ^ 2) X := by
  obtain ⟨l,p,u,v,hp,_,hu,hv,he⟩ := Convex.pure hs ht
  have h : ∃ r, At r X := ⟨l,p,u,v,hp,hu,hv,he⟩
  classical
  have hm : Nat.find h ≤ Fintype.card (m × n) ^ 2 := by
    by_contra! hn
    have hz := Nat.find_spec h
    cases e : Nat.find h with
    | zero => omega
    | succ k =>
      rw [e] at hz hn
      have hh := Nat.find_min' h (shorten hz hn)
      omega
  have grow (k : ℕ) (hk : Nat.find h ≤ k) : At k X := by
    induction hk with
    | refl => exact Nat.find_spec h
    | step _ ih => exact pad ih ht
  exact grow _ hm

omit [DecidableEq m] [DecidableEq n] in
theorem weights {p : Fin r → ℝ} {u : Fin r → m → ℂ} {v : Fin r → n → ℂ}
    (hu : ∀ i, star (u i) ⬝ᵥ u i = 1) (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (he : X = ∑ i, p i • (outer (u i) (u i) ⊗ₖ outer (v i) (v i)))
    (ht : X.trace = 1) : ∑ i, p i = 1 := by
  rw [he,trace_sum] at ht
  simpa only [trace_smul,trace_kronecker,outer_trace,hu,hv,mul_one,Complex.real_smul,
    ← Complex.ofReal_sum,Complex.ofReal_eq_one] using ht

theorem iff_separable (ht : X.trace = 1) :
    At (Fintype.card (m × n) ^ 2) X ↔ Separable X := by
  refine ⟨?_,fun h => exact_length h ht⟩
  rintro ⟨p,u,v,hp,hu,hv,he⟩
  exact (Convex.PureMixture.mixture
    ⟨_,p,u,v,hp,weights hu hv he ht,hu,hv,he⟩).cone

theorem qutrits {ρ : Joint Three Three} (ht : ρ.trace = 1) : At 81 ρ ↔ Separable ρ := by
  simpa [Three] using iff_separable ht

end E19.Length
