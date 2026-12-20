import B26.ColorMinor
import B26.ColorSign
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
The three-color polynomial of three arbitrary complex exterior forms.
A nonzero matrix element must preserve the number of fermions at every
site. The universal sum-of-squares lemma applies without restrictions on
the number of orbitals or on the degrees of the forms.
-/
namespace B26.Color
open Finset B26.Fock MvPolynomial
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

abbrev Config (ι : Type) := Finset ι × Finset ι × Finset ι

def site (i : ι) (s : Config ι) : Occup :=
  occupancy (decide (i ∈ s.1)) (decide (i ∈ s.2.1)) (decide (i ∈ s.2.2))

def amp (x y z : State ι) (s : Config ι) : ℂ :=
  shuffle s.1 s.2.1 s.2.2 * x s.1 * y s.2.1 * z s.2.2

variable {R : Type} [CommRing R]

def block (A : Mat R) (s t : Config ι) : R :=
  ∏ i, minor A (site i s) (site i t)

def orbit (x y z : State ι) : Poly Three :=
  applyForm (block Variables) (amp x y z)

lemma block_pos : Represented (block (ι := ι) Variables) := by
  let K (i : ι) : Form Three (Config ι) :=
    fun s t => minor Variables (site i s) (site i t)
  convert represented_prod univ K (fun i _ => minor_pos.pull (site i)) using 1
  funext s t
  simp [block, K, Finset.prod_apply]

theorem orbit_nonneg {δ : Type} [Fintype δ] {K : Form Three δ}
    (h : Represented K) (x y z : State ι) (v : δ → ℂ) :
    0 ≤ (fischer (orbit x y z) (applyForm K v)).re :=
  block_pos.nonneg h (amp x y z) v

def atMat (D : ℂ →+* R) (A : Mat R) : Poly Three →+* R :=
  eval₂Hom D (fun ij => A ij.1 ij.2)

lemma at_minor (D : ℂ →+* R) (A : Mat R) (i j : Occup) :
    atMat D A (minor Variables i j) = minor A i j := by
  cases i <;> cases j <;> simp [minor, pair, top, Variables, atMat, eval₂Hom_X']

lemma at_block (D : ℂ →+* R) (A : Mat R) (s t : Config ι) :
    atMat D A (block Variables s t) = block A s t := by
  simp only [block, map_prod, at_minor]

lemma at_C (D : ℂ →+* R) (A : Mat R) (c : ℂ) :
    atMat D A (C c) = D c := by simp [atMat]

def entry (D : ℂ →+* R) (A : Mat R) (x y z : State ι) (s t : Config ι) :=
  D (conj (amp x y z s) * amp x y z t) * block A s t

lemma at_orbit (D : ℂ →+* R) (A : Mat R) (x y z : State ι) :
    atMat D A (orbit x y z) = ∑ s, ∑ t, entry D A x y z s t := by
  simp only [orbit, applyForm, ← C_mul', map_sum, map_mul, at_C, at_block, entry]

lemma at_orbit_prod (D : ℂ →+* R) (A : Mat R) (x y z : State ι) :
    atMat D A (orbit x y z) =
      ∑ u : Config ι × Config ι, entry D A x y z u.1 u.2 := by
  rw [at_orbit]
  exact (Fintype.sum_prod_type (fun u : Config ι × Config ι =>
    entry D A x y z u.1 u.2)).symm

omit [Fintype ι] in
lemma site_rank (i : ι) (a b c : Finset ι) :
    rank (site i (a,b,c)) = bit i a + bit i b + bit i c := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;>
    simp [site, occupancy, bit, rank, ha, hb, hc]

lemma minor_rank (A : Mat R) (i j : Occup) (h : minor A i j ≠ 0) :
    rank i = rank j := by
  cases i <;> cases j <;> simp_all [minor, rank]

lemma block_balance (A : Mat R) (a b c d e f : Finset ι)
    (h : block A (a,b,c) (d,e,f) ≠ 0) (i : ι) :
    bit i a + bit i b + bit i c = bit i d + bit i e + bit i f := by
  rw [← site_rank, ← site_rank]
  apply minor_rank A
  intro hi
  exact h (prod_eq_zero (mem_univ i) hi)

end
end B26.Color
