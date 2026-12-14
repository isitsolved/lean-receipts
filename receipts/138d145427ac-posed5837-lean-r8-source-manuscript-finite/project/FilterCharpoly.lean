import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Characteristic polynomials along a nilpotent filtration

For commuting endomorphisms X and T with T^e = 0, the condition
ker T ≤ range (T^(e-1)) ensures that every successive surjection
T : range (T^i) → range (T^(i+1)) has the same kernel.
-/
noncomputable section
open Module LinearMap
namespace Trinomial.Filtration
variable {K V U W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

open Module.Basis in
/-- The characteristic polynomial splits along an invariant subspace.
The block basis argument follows Mathlib's LinearMap.det_eq_det_mul_det. -/
theorem charpoly_quotient (X : Module.End K V) (L : Submodule K V)
    (h : L ≤ L.comap X) :
    X.charpoly = (X.restrict h).charpoly * (L.mapQ L X h).charpoly := by
  let b := Module.Free.chooseBasis K L
  let c := Module.Free.chooseBasis K (V ⧸ L)
  let a := sumQuot b c
  let D := L.mapQ L X h
  let R := X.restrict h
  let J : Matrix (Module.Free.ChooseBasisIndex K L) (Module.Free.ChooseBasisIndex K (V ⧸ L)) K :=
    Matrix.of fun i j => (a.repr (X (a (Sum.inr j)))) (Sum.inl i)
  have hb : LinearMap.toMatrix a a X =
      Matrix.fromBlocks (LinearMap.toMatrix b b R) J 0 (LinearMap.toMatrix c c D) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp only [a, sumQuot_inl, Matrix.fromBlocks_apply₁₁, R, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    · simp [a, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, J]
    · have hz : L.mkQ (X (b j)) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact h (Submodule.coe_mem (b j))
      simp [LinearMap.toMatrix_apply,a,hz]
    · simp only [LinearMap.toMatrix_apply,a,sumQuot_repr_inr,Matrix.fromBlocks_apply₂₂,D]
      rw [← sumQuot_inr b c j,L.mapQ_apply]
      simp
  rw [← LinearMap.charpoly_toMatrix X a,hb,Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

lemma charpoly_intertwine (X : Module.End K V) (Y : Module.End K W) (E : V ≃ₗ[K] W)
    (h : ∀ x, E (X x) = Y (E x)) : X.charpoly = Y.charpoly := by
  have he : E.conj X = Y := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply_apply,h,E.apply_symm_apply]
  rw [← he,LinearEquiv.charpoly_conj]

theorem charpoly_exact (Y : Module.End K U) (X : Module.End K V) (Z : Module.End K W)
    (i : U →ₗ[K] V) (f : V →ₗ[K] W)
    (hi : Function.Injective i) (hf : Function.Surjective f)
    (hex : LinearMap.range i = LinearMap.ker f)
    (hY : ∀ u, i (Y u) = X (i u)) (hZ : ∀ v, f (X v) = Z (f v)) :
    X.charpoly = Y.charpoly * Z.charpoly := by
  have hx : ker f ≤ (ker f).comap X := by
    intro v hv
    change X v ∈ ker f
    rw [mem_ker,hZ,mem_ker.mp hv,map_zero]
  let g : U →ₗ[K] ker f := i.codRestrict (ker f) (by
    intro u
    rw [← hex]
    exact ⟨u,rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · intro u v huv
      exact hi (congrArg Subtype.val huv)
    · intro y
      have hy : (y:V) ∈ range i := hex.symm ▸ y.property
      obtain ⟨u,hu⟩ := hy
      exact ⟨u,Subtype.ext hu⟩
  rw [charpoly_quotient X (ker f) hx]
  congr 1
  · symm
    refine charpoly_intertwine Y (X.restrict hx) (LinearEquiv.ofBijective g hg) ?_
    intro u
    exact Subtype.ext (hY u)
  · refine charpoly_intertwine _ Z (f.quotKerEquivOfSurjective hf) ?_
    intro y
    refine Submodule.Quotient.induction_on (ker f) y ?_
    intro v
    rw [Submodule.mapQ_apply]
    exact hZ v


section Filtration
variable {X T : Module.End K V}

omit [FiniteDimensional K V] in
lemma stable_ker (hc : Commute X T) : ker T ≤ (ker T).comap X := by
  intro v hv
  change X v ∈ ker T
  rw [mem_ker,← Module.End.mul_apply,← hc.eq,Module.End.mul_apply,mem_ker.mp hv,map_zero]

omit [FiniteDimensional K V] in
lemma stable_range_pow (hc : Commute X T) (i : ℕ) :
    range (T^i) ≤ (range (T^i)).comap X := by
  intro v hv
  change X v ∈ range (T^i)
  obtain ⟨w,rfl⟩ := hv
  refine ⟨X w, ?_⟩
  rw [← Module.End.mul_apply,← (hc.pow_right i).eq,Module.End.mul_apply]

omit [FiniteDimensional K V] in
lemma antitone_range (T : Module.End K V) {i j : ℕ} (hij : i ≤ j) :
    range (T^j) ≤ range (T^i) := by
  intro v hv
  obtain ⟨w,rfl⟩ := hv
  refine ⟨(T^(j-i)) w,?_⟩
  rw [← Module.End.mul_apply,← pow_add,Nat.add_sub_of_le hij]

lemma charpoly_step (hc : Commute X T) {i : ℕ} (hi : ker T ≤ range (T^i)) :
    (X.restrict (stable_range_pow hc i)).charpoly =
      (X.restrict (stable_ker hc)).charpoly *
      (X.restrict (stable_range_pow hc (i+1))).charpoly := by
  have ht : range (T^i) ≤ (range (T^(i+1))).comap T := by
    intro v hv
    change T v ∈ range (T^(i+1))
    obtain ⟨w,rfl⟩ := hv
    exact ⟨w,by rw [pow_succ',Module.End.mul_apply]⟩
  let f : range (T^i) →ₗ[K] range (T^(i+1)) := T.restrict ht
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := y.property
    have hy : T ((T^i) v) = (y:V) := by
      calc
        _ = (T^(i+1)) v := by rw [pow_succ',Module.End.mul_apply]
        _ = _ := hv
    exact ⟨⟨(T^i) v, v, rfl⟩,Subtype.ext hy⟩
  have hex : range (Submodule.inclusion hi) = ker f := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact mem_ker.mpr (Subtype.ext (mem_ker.mp w.property))
    · intro h
      have hw : (x:V) ∈ ker T := mem_ker.mpr
        (congrArg Subtype.val (mem_ker.mp h))
      exact ⟨⟨x,hw⟩,rfl⟩
  apply charpoly_exact _ _ _ _ _ (Submodule.inclusion_injective hi) hf hex
  · intro u
    rfl
  · intro v
    apply Subtype.ext
    change T (X v) = X (T v)
    rw [← Module.End.mul_apply,← hc.eq,Module.End.mul_apply]

lemma charpoly_start (hc : Commute X T) :
    (X.restrict (stable_range_pow hc 0)).charpoly = X.charpoly := by
  have h : Function.Bijective (range (T^0)).subtype := by
    refine ⟨fun _ _ h => Subtype.ext h, ?_⟩
    intro v
    exact ⟨⟨v,v,by rw [pow_zero,Module.End.one_apply]⟩,rfl⟩
  exact charpoly_intertwine _ _ (LinearEquiv.ofBijective _ h) (fun _ => rfl)

lemma charpoly_stop (hc : Commute X T) {e : ℕ} (hn : T^e = 0) :
    (X.restrict (stable_range_pow hc e)).charpoly = 1 := by
  let : Subsingleton (range (T^e)) := by rw [hn,range_zero]; infer_instance
  have hz : X.restrict (p:=range (T^e)) (q:=range (T^e)) (stable_range_pow hc e) = 0 := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  rw [hz,LinearMap.charpoly_zero,Module.finrank_zero_of_subsingleton,pow_zero]

/-- The exact e-th root is the characteristic polynomial on ker T. -/
theorem charpoly_pow_ker {e : ℕ} (hc : Commute X T) (hn : T^e = 0)
    (hk : ker T ≤ range (T^(e-1))) :
    X.charpoly = (X.restrict (stable_ker hc)).charpoly ^ e := by
  have h (i : ℕ) (hi : i ≤ e) :
      X.charpoly = (X.restrict (stable_ker hc)).charpoly ^ i *
        (X.restrict (stable_range_pow hc i)).charpoly := by
    induction i with
    | zero => rw [pow_zero,one_mul,charpoly_start hc]
    | succ i ih =>
      have ht := hk.trans (antitone_range T (i:=i) (by omega))
      rw [ih (by omega),charpoly_step hc ht,pow_succ (X.restrict (stable_ker hc)).charpoly,mul_assoc]
  simpa only [charpoly_stop hc hn,mul_one] using h e le_rfl

end Filtration

theorem charpoly_pow (X T : Module.End K V) {e : ℕ} (he : 0 < e)
    (hc : Commute X T) (hn : T^e = 0) (hk : ker T ≤ range (T^(e-1))) :
    ∃ P : Polynomial K, P.Monic ∧ X.charpoly = P^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact ⟨_, LinearMap.charpoly_monic _, charpoly_pow_ker hc hn hk⟩

#print axioms charpoly_exact
#print axioms charpoly_pow_ker
#print axioms charpoly_pow
end Trinomial.Filtration
