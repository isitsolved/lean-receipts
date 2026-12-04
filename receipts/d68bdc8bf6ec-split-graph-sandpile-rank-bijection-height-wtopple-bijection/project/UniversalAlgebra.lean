import LeanAlgebra

/-! Specialization of the edge identity to arbitrary commutative semirings,
including polynomial coefficient rings, zero characteristic and positive
characteristic alike. -/
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
namespace SandpileAlgebra.Universal

variable {R : Type*} {S : Type*} [CommSemiring R] [CommSemiring S]

/-- The Gaussian binomial obtained from its denominator-free Pascal recursion. -/
def gaussian (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => gaussian q n (k+1) + q^(n-k)*gaussian q n k

lemma gaussian_real {q : ℝ} (hq : 1 < q) (n k : ℕ) : gaussian q n k = gauss q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussian,gzero hq]
    | succ k => simp [gaussian,gover (Nat.zero_lt_succ k)]
  | succ n ih =>
    cases k with
    | zero => simp [gaussian,gzero hq]
    | succ k => simp [gaussian,ih,gpascal hq]

lemma map_gaussian (f : R →+* S) (q : R) (n k : ℕ) :
    f (gaussian q n k) = gaussian (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussian]
  | succ n ih => cases k <;> simp [gaussian,ih]

def product (q x : R) (n : ℕ) := ∏ i ∈ range n, (1+q^i*x)

def leftSum (q x : R) (u v : ℕ) :=
  ∑ p ∈ range v, x^(p+1)*q^(tri (p+1))*gaussian q (v-1) p*gaussian q (u+p) (p+1)

def rightSum (q x : R) (u v : ℕ) :=
  ∑ p ∈ range u, x^(p+1)*q^(tri (p+1))*gaussian q u (p+1)*gaussian q (p+v) v

private def side (left : Bool) (q x : R) (u v : ℕ) :=
  if left then product q x u * leftSum q x u v else product q x v * rightSum q x u v

private lemma map_side (f : R →+* S) (b : Bool) (q x : R) (u v : ℕ) :
    f (side b q x u v) = side b (f q) (f x) u v := by
  cases b <;> simp [side,product,leftSum,rightSum,map_gaussian]

private def universal (b : Bool) (u v : ℕ) : (ℕ[X])[X] := side b (C (X:ℕ[X])) X u v

private def plug (q : R) := Polynomial.eval₂RingHom (Nat.castRingHom R) q

private lemma evaluate (b : Bool) (q x : R) (u v : ℕ) :
    (Polynomial.eval₂RingHom (plug q) x) (universal b u v) = side b q x u v := by
  let F : (ℕ[X])[X] →+* R := Polynomial.eval₂RingHom (plug q) x
  change F (side b (C (X : ℕ[X])) (X : (ℕ[X])[X]) u v) = _
  have H := map_side F b (C (X : ℕ[X])) (X : (ℕ[X])[X]) u v
  have hq : F (C (X:ℕ[X])) = q := by simp [F,plug]
  have hx : F X = x := by simp [F]
  simpa only [hq,hx] using H

private lemma universal_eq (u v : ℕ) (hv : 0 < v) :
    universal true u v = universal false u v := by
  apply Polynomial.ext
  intro i
  apply (Polynomial.map_injective (Nat.castRingHom ℝ) (by
    intro a b hab
    change (a:ℝ) = (b:ℝ) at hab
    exact_mod_cast hab))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℝ)).mono
  intro q hq
  have E : (universal true u v).map (plug q) = (universal false u v).map (plug q) := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_map]
    change (Polynomial.eval₂RingHom (plug q) x) (universal true u v) =
      (Polynomial.eval₂RingHom (plug q) x) (universal false u v)
    rw [evaluate,evaluate]
    simpa [side,product,leftSum,rightSum,gaussian_real hq,A,B,P] using
      SandpileAlgebra.edge_identity hq x u v hv
  have E' := congrArg (fun p : ℝ[X] ↦ p.coeff i) E
  simpa [plug,Polynomial.eval_map] using E'

/-- The identity is an equality of polynomials with natural coefficients and
holds after arbitrary semiring specialization. -/
theorem edge_identity (q x : R) (u v : ℕ) (hv : 0 < v) :
    product q x u * leftSum q x u v = product q x v * rightSum q x u v := by
  have E := congrArg (fun p => (Polynomial.eval₂RingHom (plug q) x) p) (universal_eq u v hv)
  simpa only [evaluate,side,if_true,if_false,Bool.false_eq_true] using E

end SandpileAlgebra.Universal
