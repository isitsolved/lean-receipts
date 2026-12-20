import B26.ColorMoment
import B26.Dimensions

/-!
A sufficient three-polynomial test for all dimensions. Its inputs are
polynomials in nine commuting variables. Only their weights depend on the
sizes of the exterior powers. The test is a relaxation, so a failure of
this test alone would not produce a counterexample to the original bound.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def Positive (P : Poly Three) : Prop :=
  ∀ {δ : Type} [Fintype δ] {K : Form Three δ}, Represented K →
    ∀ v : δ → ℂ, 0 ≤ (fischer P (applyForm K v)).re

def Hermitian (P : Poly Three) : Prop :=
  ∀ A, evaluate (adj A) P = conj (evaluate A P)

def exchange (p : ℕ) (P : Poly Three) : Prop :=
  ∀ A, evaluate (mm A s12) P = (-1 : ℂ) ^ (p*p) * evaluate A P

/-- Constraints on three polynomials, with the two independent
particle–hole changes of variables and positive mixing coefficients. -/
structure Shape (p q r : ℕ) (P Q S : Poly Three) : Prop where
  pos : Positive P
  posQ : Positive Q
  posS : Positive S
  weight : bidegree p p q P
  weightQ : bidegree p p (p+r) Q
  weightS : bidegree p q (q+r) S
  realP : Hermitian P
  realQ : Hermitian Q
  realS : Hermitian S
  swap : exchange p P
  swapQ : exchange p Q
  crossQ : ∀ A : Mat ℂ, A 2 2 = 1 → evaluate (pivot A) P = evaluate A Q
  crossS : ∀ A : Mat ℂ, A 2 2 = 1 → evaluate (rotate (pivot A)) P = evaluate A S
  unit : evaluate eye P = 1
  moments : ∃ c, Moments p P c

/-- The additional evaluation identities at a maximum. -/
structure Feasible (p q r : ℕ) (P Q S : Poly Three) (F : ℝ) : Prop
    extends Shape p q r P Q S where
  value : evaluate link P = (F : ℂ)
  mix : ∀ A, evaluate (mm (adj (two A)) link) P = (F : ℂ) * evaluate (adj (two A)) P
  mixOther : ∀ A, evaluate (rotate (mm (adj (two A)) link)) P =
    (F : ℂ) * evaluate (rotate (adj (two A))) P
  square : evaluate both P = (F : ℂ)^2

/-- A certificate only needs to rule out strictly larger values. -/
def Sharp (p q r : ℕ) : Prop :=
  ∀ P Q S F, Feasible p q r P Q S F → F ≤ yang (p/2) (q/2) (r/2)

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma positive_orbit (x y z : State ι) : Positive (orbit x y z) :=
  fun h v => orbit_nonneg h x y z v

theorem Maximizes.feasible {p q r : ℕ} {x y : State ι}
    (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r) :
    Feasible p q r (orbit x x y) (orbit x x (holes y)) (orbit x y (holes x))
      (Fock.sq (wedge x y)) where
  pos := positive_orbit _ _ _
  posQ := positive_orbit _ _ _
  posS := positive_orbit _ _ _
  weight := orbit_bidegree h.dx h.dx h.dy
  weightQ := orbit_bidegree h.dx h.dx (holes_degree (by omega) h.dy)
  weightS := orbit_bidegree h.dx h.dy (holes_degree (by omega) h.dx)
  realP A := evaluate_flip A _ _ _
  realQ A := evaluate_flip A _ _ _
  realS A := evaluate_flip A _ _ _
  swap := evaluate_swap h.dx y
  swapQ := evaluate_swap h.dx (holes y)
  crossQ A hA := cross_orbit _ A hA x x h.dy
  crossS := evaluate_complement h.dx h.dy
  unit := by simp [evaluate_eye, h.nx, h.ny]
  moments := orbit_moments h.dx h.dx h.dy h.nx h.nx h.ny
  value := by simp [evaluate_link, h.nx]
  mix := h.mix
  mixOther := h.mix_other
  square := h.evaluate_both

theorem Sharp.triple {p q r : ℕ} (h : Sharp p q r) (hd : Fintype.card ι = p+q+r) :
    Triple ι p q r := by
  apply reduce_max (yang_pos ..).le
  intro x y hx hy nx ny _ hm
  exact h _ _ _ _ ((show Maximizes p q x y from ⟨hx,hy,nx,ny,hm⟩).feasible hd)

/-- This single unbounded family suffices for every particle count and
every cut, after using duality, the three-versus-three result and parity. -/
def OddFamily : Prop :=
  ∀ a b c : ℕ, 1 ≤ a → a ≤ b → 2 ≤ b → 2 ≤ c → Sharp (2*b+1) (2*a+1) (2*c)

theorem all_of_odd_family (H : OddFamily) {m n K : ℕ}
    (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  have odd (k : ℕ) (hle : k ≤ 2*n) (ho : k % 2 = 1) :
      DensityBound ι (2*n) k (catalogue m n k) := by
    apply (triple_iff hd hn hle).mpr
    let l := 2*n-k
    let r := Fintype.card ι - 2*n
    change Triple ι k l r
    have h0 : Fintype.card ι = k+l+r := by unfold l r; omega
    by_cases base : k ≤ 2 ∨ l ≤ 2 ∨ r ≤ 2 ∨ k+l ≤ 6 ∨ l+r ≤ 6 ∨ r+k ≤ 6
    · exact triple_known h0 hd base
    have hr : 2*(r/2) = r := by unfold r; omega
    have hl : 2*(l/2)+1 = l := by unfold l; omega
    have hk' : 2*(k/2)+1 = k := by omega
    by_cases hkl : l ≤ k
    · have h := H (l/2) (k/2) (r/2) (by omega) (by omega) (by omega) (by omega)
      rw [hl,hk',hr] at h
      exact h.triple h0
    · have h := H (k/2) (l/2) (r/2) (by omega) (by omega) (by omega) (by omega)
      rw [hl,hk',hr] at h
      exact (h.triple (ι := ι) (by omega)).swap
  by_cases hz : K = 0
  · exact (triple_iff hd hn hk).mpr (triple_known (by omega) hd (by omega))
  by_cases ho : K % 2 = 1
  · exact odd K hk ho
  have h := density_step hd hn (k := K/2) (by omega) (by omega)
    (odd (2*(K/2)-1) (by omega) (by omega))
  rwa [show 2*(K/2) = K by omega] at h

end
end B26.Color
