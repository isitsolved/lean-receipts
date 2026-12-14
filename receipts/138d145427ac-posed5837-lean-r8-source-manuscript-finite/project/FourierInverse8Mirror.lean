import SupportGroup8Endpoint
/-! §7. Reverse the signed product in the residue field and reduce
a quotient with unit denominator through a common lift. -/
noncomputable section
open Polynomial Trinomial.LabelSupport Trinomial.RowDerivative
namespace Trinomial.FiniteApplication
variable {p H E L N k u b Q : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}
  {K F : Type*} [Field K] [Field F] [DecidableEq F] {ρ : F → K}

lemma reverse_signed {V W : K[X]} (hs : s=1 ∨ s= -1) (_hl : 0<L)
    (hf : V*W = X*(1+C (s:K)*X^L)^E) :
    V.reverse * W.reverse = C ((s:K)^E) * (1+C (s:K)*X^L)^E := by
  have hs0 : (s:K) ≠ 0 := by rcases hs with h|h <;> rw [h] <;> simp
  let P : K[X] := 1+C (s:K)*X^L
  have hb : P.reverse = C (s:K)*P := by
    unfold P
    rw [←map_one C,reverse_C_add,natDegree_C_mul hs0,natDegree_X_pow,reverse_mul_X_pow,
      reverse_C,map_one]
    rcases hs with h|h <;> rw [h] <;> simp;ring
  have he (j : ℕ) : (P^j).reverse = P.reverse^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,←map_one C,reverse_C]
    | succ j ih => rw [pow_succ,reverse_mul_of_domain,ih,pow_succ]
  rw [← reverse_mul_of_domain,hf,reverse_X_mul,he,hb,mul_pow,map_pow]

def QuotientReduction (L : ℕ) (s : ℤ) (ρ : F → K) : Prop :=
  ∀ t, t^L = -(s:F) → ∀ P D : ℤ[X], D.eval₂ (Int.castRingHom K) (ρ t) ≠ 0 →
    ρ (P.eval₂ (Int.castRingHom F) t / D.eval₂ (Int.castRingHom F) t) =
      P.eval₂ (Int.castRingHom K) (ρ t) / D.eval₂ (Int.castRingHom K) (ρ t)

omit [DecidableEq F] in
theorem quotient_reduction_of_lifts {R : Type*} [CommRing R]
    (ι : R →+* F) (π : R →+* K) (hρ : ∀ a, ρ (ι a) = π a)
    (hu : ∀ a, π a ≠ 0 → IsUnit a)
    (hl : ∀ t, t^L = -(s:F) → ∃ a, ι a = t ∧ π a = ρ t) :
    QuotientReduction L s ρ := by
  intro t ht P D hd
  obtain ⟨a,hιa,hπa⟩ := hl t ht
  let val := fun P : ℤ[X] => P.eval₂ (Int.castRingHom R) a
  have evalι (p : ℤ[X]) : ι (val p) = p.eval₂ (Int.castRingHom F) t := by
    unfold val
    rw [hom_eval₂,RingHom.ext_int (ι.comp _) (Int.castRingHom F),hιa]
  have evalπ (p : ℤ[X]) : π (val p) = p.eval₂ (Int.castRingHom K) (ρ t) := by
    unfold val
    rw [hom_eval₂,RingHom.ext_int (π.comp _) (Int.castRingHom K),hπa]
  obtain ⟨w,hw⟩ := hu (val D) (by rwa [evalπ])
  rw [←evalι,←evalι,←evalπ,←evalπ,←hw]
  have hi : (ι w)⁻¹ = ι (↑w⁻¹) := by
    symm;apply eq_inv_of_mul_eq_one_left;rw [←map_mul,Units.inv_mul,map_one]
  have hp : (π w)⁻¹ = π (↑w⁻¹) := by
    symm;apply eq_inv_of_mul_eq_one_left;rw [←map_mul,Units.inv_mul,map_one]
  rw [div_eq_mul_inv,div_eq_mul_inv,hi,hp,←map_mul,←map_mul,hρ]

#print axioms reverse_signed
#print axioms quotient_reduction_of_lifts
end Trinomial.FiniteApplication
