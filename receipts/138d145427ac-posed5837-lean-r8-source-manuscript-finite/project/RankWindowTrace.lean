import RankWindowFourier
import TraceConvolution

/-! §§8–9 on actual trace sequences. Obtain (17) by solving (16), and
use the same bilateral convolution as in (24). -/
noncomputable section
open Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.RankWindow
variable {J p k N : ℕ} {s : ℤ} {P : ℤ[X]} {Q L δ u : ℤ} {c ℓ t B ε κ g₀ C : ℝ}

lemma traceData_eq (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (R : ℝ) {n : ℕ} (h1 : 1 ≤ n) (hn : k*n < N) :
    traceData P R n = (tint P n:ℝ)/R := by
  have h := congrArg Complex.reAddGroupHom (tint_eq hr ha hn)
  rw [inverseTrace,map_multiset_sum,Multiset.map_map] at h
  have hz : (n:ℤ) ≠ 0 := by omega
  rw [traceData,reciprocalTrace,if_neg hz,Int.natAbs_natCast]
  congr 1

def sample (P : ℤ[X]) (R : ℝ) (n : ℕ) := traceData P R n
def fourier (P : ℤ[X]) (R : ℝ) := convolution (traceData P R)
def tolerance17 (L ℓ B C ε : ℝ) := (B + 2/ℓ*C + ε)/(2*L)

theorem equation17 (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (hw : k*J < N) (hL : 0 < (L:ℝ)) (hl : 0 < ℓ)
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ J → |fourier P L n| ≤ C)
    (h16 : Approx16 J (dint P) (yint P) (fourier P L) (2*L*c) t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(dint P n:ℝ)-t| ≤ B) :
    ∀ n : ℕ, 1 ≤ n → n ≤ J →
      |sample P L n - c*(dint P n-t)/n| ≤ tolerance17 L ℓ B C ε := by
  intro n h1 h2
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hy : (yint P n:ℝ) = (n:ℝ)*(dint P n + 2*(tint P n:ℝ)) := by
    unfold yint dint
    push_cast
    ring
  let e := (yint P n:ℝ) - (2*L*c*(dint P n-t)+n*t-2*n/ℓ*fourier P L n)
  have he : |e/(n:ℝ)| ≤ ε := by
    rw [abs_div,abs_of_pos hn0]
    exact (div_le_self (abs_nonneg _) hn).trans (h16 n h1 h2)
  have hg' : |2/ℓ*fourier P L n| ≤ 2/ℓ*C := by
    rw [abs_mul,abs_of_pos (show 0 < 2/ℓ by positivity)]
    exact mul_le_mul_of_nonneg_left (hg n h1 h2) (by positivity)
  have hid : sample P L n - c*(dint P n-t)/n =
      (e/n - ((dint P n:ℝ)-t) - 2/ℓ*fourier P L n)/(2*L) := by
    rw [sample,traceData_eq hr ha _ h1 ((Nat.mul_le_mul_left k h2).trans_lt hw)]
    unfold e
    rw [hy]
    field_simp
    ring
  rw [hid,abs_div,abs_of_pos (show 0 < 2*(L:ℝ) by positivity),tolerance17]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  have he' := abs_le.mp he
  have hh := abs_le.mp hg'
  have hd := abs_le.mp (h18 n h1 h2)
  constructor <;> linarith

/-- Complete (16) to (20) implication, including the modular rank test,
(17) and the two-sample bound on the normalized affine constants. -/
theorem trace_to_normalized (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (hn : ¬ Affine J (fun n => (dint P n:ℝ))) (hw : k*J < N)
    (hc : IsCoprime Q L) (hc' : c ≠ 0) (hl : 0 < ℓ) (hL : 0 < (L:ℝ))
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ sint P n - δ)
    (hd : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ L*dint P n - u)
    (h9 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |2*n/ℓ*(fourier P L n-g₀)| ≤ κ)
    (h15 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |fourier P L n|+|sample P L n| ≤ C)
    (h16 : Approx16 J (dint P) (yint P) (fourier P L) (2*L*c) t ℓ ε)
    (h18 : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(dint P n:ℝ)-t| ≤ B)
    (h : 32*B*(ε+κ) < (Q:ℝ)^2) :
    let E := max (ℓ/2*ε) (tolerance17 L ℓ B C ε)
    ∃ μ A F : ℝ, |A| + |F| ≤ 7*(C+E) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ J →
        |normalized (fourier P L) (sample P L) μ n - (A+F/n)| ≤ E := by
  obtain ⟨m,hm,hm',_⟩ := witness hn
  have hj : 2 ≤ J := by omega
  have hg (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ J) : |fourier P L n| ≤ C :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (h15 n h1 h2)
  have h17 := equation17 hr ha hw hL hl hg h16 h18
  obtain ⟨μ,A,F,h19⟩ := equation19 hn hc hc' hl hs hd (fun _ _ _ => rfl) h9 h16 h18 h
  have h20 := equation20 h19 h17
  exact ⟨μ,_,_,constants20 hj (fun n h1 h2 => h15 n h1 (h2.trans hj)) h20,h20⟩

#print axioms equation17
#print axioms trace_to_normalized
end Trinomial.RankWindow
