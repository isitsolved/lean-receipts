import B26.ColorAverage
import B26.NoThree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Degree along the all-ones direction

The substitution M ↦ M + t J, with every entry of J equal to one,
makes each orbital minor affine in t.  Thus powers above the number
of orbitals provide additional zero coefficients for the arithmetic
checker. The coefficient ring retains all nine matrix variables.
-/
namespace B26.Color
open Finset B26.Fock Polynomial
noncomputable section

abbrev ShiftRing := Polynomial (Poly Three)
def shifted : Mat ShiftRing := fun i j => C (Variables i j) + X

def OrbitalDegree (d : ℕ) (P : Poly Three) : Prop :=
  (atMat (C.comp MvPolynomial.C) shifted P).natDegree ≤ d

lemma affine_degree (a b : Poly Three) : (C a + C b * X).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le (by simp)
  exact natDegree_mul_le.trans (by simp)

lemma shifted_pair (i j : Three) : (pair shifted i j).natDegree ≤ 1 := by
  have e : pair shifted i j = C (pair Variables i j) +
      C (Variables (first i) (first j) + Variables (second i) (second j) -
        Variables (first i) (second j) - Variables (second i) (first j)) * X := by
    simp only [pair,shifted,map_sub,map_add,map_mul]
    ring
  rw [e]
  exact affine_degree _ _

lemma shifted_top : (top shifted).natDegree ≤ 1 := by
  let b := top (fun i j => Variables i j + 1) - top Variables
  have e : top shifted = C (top Variables) + C b * X := by
    simp only [b,top,pair,first,second,shifted,map_sub,map_add,map_mul,map_one]
    ring
  rw [e]
  exact affine_degree _ _

lemma shifted_minor (i j : Occup) : (minor shifted i j).natDegree ≤ 1 := by
  cases i <;> cases j <;> simp [minor,shifted_pair,shifted_top]
  simp [shifted]

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ}

theorem orbit_degree (x y z : State ι) :
    OrbitalDegree (Fintype.card ι) (orbit x y z) := by
  unfold OrbitalDegree
  rw [at_orbit_prod]
  apply natDegree_sum_le_of_forall_le
  intro a _
  unfold entry
  apply natDegree_mul_le.trans
  rw [RingHom.comp_apply,natDegree_C,zero_add,block]
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum (s:=univ) fun i _ => shifted_minor (site i a.1) (site i a.2)

/-- A finite certificate is allowed to use coefficients that vanish
by degree in the orbital product. -/
def OrbitalAverage (p q r : ℕ) : Prop :=
  ∀ P Q S c d, Shape p q r P Q S → OrbitalDegree (p+q+r) P →
    Moments p P c → MergedMoments p P d →
    average p d ≤ yang (p/2) (q/2) (r/2) * average p c

theorem AverageBound.orbital (h : AverageBound p q r) : OrbitalAverage p q r :=
  fun P Q S c d hs _ => h P Q S c d hs

theorem OrbitalAverage.triple (h : OrbitalAverage p q r)
    (hd : Fintype.card ι = p+q+r) : Triple ι p q r := by
  apply reduce_max (yang_pos ..).le
  intro x y hx hy nx ny _ hm
  have hf := (show Maximizes p q x y from ⟨hx,hy,nx,ny,hm⟩).feasible hd
  obtain ⟨c,hc⟩ := hf.moments
  have deg := orbit_degree x x y
  rw [hd] at deg
  have ht := h _ _ _ c _ hf.toShape deg hc (hf.merged hc)
  rw [average_mul] at ht
  exact le_of_mul_le_mul_right ht hc.average_pos

end
end B26.Color

namespace B26.Color
open B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K p q r : ℕ}

/-- If an averaged certificate is available at the indicated degree,
the largest violating ratio cannot occur there. -/
theorem OrbitalAverage.exclude (h : OrbitalAverage p q r)
    {x y : State ι} {D : ℝ} (w : Worst p q r x y D) : False := by
  have g := h.triple w.dim x y w.dx w.dy
  rw [w.nx,w.ny,mul_one,mul_one,w.sharp] at g
  exact (not_lt_of_ge g) (lt_mul_of_one_lt_left (factor_pos ..) w.large)

/-- The finite list of polynomial inequalities required through
eighteen orbitals. The rational files are checked separately. -/
structure SevenAverages : Prop where
  a554 : OrbitalAverage 5 5 4
  a556 : OrbitalAverage 5 5 6
  a754 : OrbitalAverage 7 5 4
  a558 : OrbitalAverage 5 5 8
  a756 : OrbitalAverage 7 5 6
  a774 : OrbitalAverage 7 7 4
  a954 : OrbitalAverage 9 5 4

theorem through_eighteen_of_averages (A : SevenAverages)
    (hd : Fintype.card ι = 2*m) (hm : m ≤ 9) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five hd hn hk
  intro a b c ha hab hc x y D w
  have hw := w.dim
  have cases : (a=2 ∧ b=2 ∧ c=2) ∨ (a=2 ∧ b=2 ∧ c=3) ∨ (a=2 ∧ b=3 ∧ c=2) ∨
      (a=2 ∧ b=2 ∧ c=4) ∨ (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2) ∨
      (a=2 ∧ b=4 ∧ c=2) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact A.a554.exclude w
  · exact A.a556.exclude w
  · exact A.a754.exclude w
  · exact A.a558.exclude w
  · exact A.a756.exclude w
  · exact A.a774.exclude w
  · exact A.a954.exclude w

end
end B26.Color
