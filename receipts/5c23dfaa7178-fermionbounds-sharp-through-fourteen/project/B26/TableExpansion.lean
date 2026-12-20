import B26.ColorGram
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Monomial coordinates of a three-color polynomial

The scaling identity in the definition of bidegree fixes both margins of
every exponent table. The expansion and coefficient comparisons below
hold for all complex polynomials with that scaling identity.
-/

namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate
noncomputable section

def Tab.power (t : Tab) (A : Mat ℂ) : ℂ :=
  A 0 0 ^ t.u.a * A 0 1 ^ t.u.b * A 0 2 ^ t.u.c *
  (A 1 0 ^ t.v.a * A 1 1 ^ t.v.b * A 1 2 ^ t.v.c) *
  (A 2 0 ^ t.w.a * A 2 1 ^ t.w.b * A 2 2 ^ t.w.c)

lemma evaluate_mono (t : Tab) (z : ℂ) (A : Mat ℂ) :
    evaluate A (monomial t.key z) = z * t.power A := by
  rw [evaluate, atMat, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Tab.power, Fintype.prod_prod_type, Fin.prod_univ_succ, Tab.entry, Row.get, mul_assoc]

def fromTables (l : Finset Tab) (f : Tab → ℂ) : Poly Three :=
  ∑ t ∈ l, monomial t.key (f t)

lemma coeff_fromTables (l : Finset Tab) (f : Tab → ℂ) (t : Tab) :
    coeff t.key (fromTables l f) = if t ∈ l then f t else 0 := by
  simp [fromTables, coeff_sum, coeff_monomial, Tab.key_injective.eq_iff]

lemma table_unique (l : Finset Tab) (f g : Tab → ℂ) (h : ∀ A : Mat ℂ,
    ∑ t ∈ l, f t * t.power A = ∑ t ∈ l, g t * t.power A) :
    ∀ t ∈ l, f t = g t := by
  have e : fromTables l f = fromTables l g := by
    apply MvPolynomial.funext
    intro a
    change evaluate (Function.curry a) _ = evaluate (Function.curry a) _
    simpa only [fromTables, map_sum, evaluate_mono] using h (Function.curry a)
  intro t ht
  simpa only [coeff_fromTables, if_pos ht] using congrArg (coeff t.key) e

def exponentSet (P : Poly Three) : Finset Tab := P.support.image Tab.unpack
def tabCoeff (P : Poly Three) (t : Tab) : ℂ := coeff t.key P

@[simp] lemma mem_exponentSet (P : Poly Three) (t : Tab) :
    t ∈ exponentSet P ↔ tabCoeff P t ≠ 0 := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    rwa [tabCoeff, Tab.key_unpack, ← mem_support_iff]
  · intro h
    exact mem_image.mpr ⟨t.key, mem_support_iff.mpr h, Tab.unpack_key _⟩

lemma expand_tables {P : Poly Three} {l : Finset Tab} (h : exponentSet P ⊆ l)
    (A : Mat ℂ) : evaluate A P = ∑ t ∈ l, tabCoeff P t * t.power A := by
  have e : P = fromTables l (tabCoeff P) := by
    apply MvPolynomial.ext
    intro m
    obtain ⟨t,rfl⟩ : ∃ t : Tab, t.key = m := ⟨Tab.unpack m,Tab.key_unpack _⟩
    rw [coeff_fromTables]
    by_cases ht : t ∈ l
    · exact (if_pos ht).symm
    · rw [if_neg ht]
      exact of_not_not fun he => ht (h ((mem_exponentSet ..).mpr he))
  exact (congrArg (evaluate A) e).trans (by simp only [fromTables, map_sum, evaluate_mono])

def Row.power (r : Row) (u : Three → ℂ) : ℂ := u 0^r.a * u 1^r.b * u 2^r.c

lemma diagonal_power (A : Mat ℂ) (u v : Three → ℂ) (t : Tab) :
    t.power (mm (adj (diagonal u)) (mm A (diagonal v))) =
    conj (t.rows.power u) * (t.cols.power v * t.power A) := by
  have cc : t.cols = Row.mk (t.u.a+t.v.a+t.w.a) (t.u.b+t.v.b+t.w.b)
      (t.u.c+t.v.c+t.w.c) := rfl
  rw [cc]
  simp [Tab.power, Tab.rows, Row.power, Row.size, adj, mm, diagonal, pow_add, mul_pow]
  ring

lemma Row.power_inj {r s : Row} (h : ∀ u, r.power u = s.power u) : r = s := by
  have pick (i : Three) : (2 : ℂ)^r.get i = (2 : ℂ)^s.get i := by
    have g := h fun j => if j = i then 2 else 1
    fin_cases i <;> simpa [Row.get, Row.power] using g
  apply Row.get_injective
  funext i
  apply (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective
  exact_mod_cast pick i

lemma bidegree.support {p q r : ℕ} {P : Poly Three} (h : bidegree p q r P) :
    exponentSet P ⊆ (tables ⟨p,q,r⟩ ⟨p,q,r⟩).toFinset := by
  intro t ht
  let R : Row := ⟨p,q,r⟩
  have e (u v : Three → ℂ) :
      conj (t.rows.power u) * t.cols.power v = conj (R.power u) * R.power v := by
    apply mul_left_cancel₀ ((mem_exponentSet ..).mp ht)
    refine table_unique (exponentSet P)
      (fun s => tabCoeff P s * (conj (s.rows.power u) * s.cols.power v))
      (fun s => tabCoeff P s * (conj (R.power u) * R.power v)) ?_ t ht
    intro A
    have g := h u v A
    rw [expand_tables (Subset.refl _), expand_tables (Subset.refl _)] at g
    simp only [diagonal_power, mul_sum] at g
    simp only [R, mono, Row.power] at g ⊢
    simpa only [mul_assoc, mul_left_comm, mul_comm] using g
  rw [List.mem_toFinset, mem_tables]
  refine ⟨Row.power_inj fun u => ?_, Row.power_inj fun v => ?_⟩
  · simpa [Row.power,R] using congrArg (starRingEnd ℂ) (e u (fun _ => 1))
  · simpa [Row.power,R] using e (fun _ => 1) v

lemma bidegree.expansion {p q r : ℕ} {P : Poly Three} (h : bidegree p q r P)
    (A : Mat ℂ) : evaluate A P =
      ∑ t ∈ (tables ⟨p,q,r⟩ ⟨p,q,r⟩).toFinset, tabCoeff P t * t.power A :=
  expand_tables h.support A

end
end B26.Color
