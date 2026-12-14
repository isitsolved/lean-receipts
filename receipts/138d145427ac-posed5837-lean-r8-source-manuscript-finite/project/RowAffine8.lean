import RationalTail8Lemma3
import RationalTail8Outer
import AffineTailApplication
import RankWindowTrace

/-! §13. The two samples at 1 and 2 control c times the slope and
intercept. The comparison with the infinite model then follows from
Lemma 3, including the tail and the two boundary terms. -/
noncomputable section
open Polynomial Trinomial.Residues Trinomial.RationalTail Trinomial.RankWindow
namespace Trinomial.AffineTail
variable {J r T n : ℕ} {D : ℕ → ℤ} {a : ℤ → ℝ} {c t E U : ℝ} {μ ν : ℤ}

lemma affine_integers (hJ : 2 ≤ J) (h : Affine J (fun n => (D n:ℝ))) :
    ∃ μ ν : ℤ, ∀ n, 1 ≤ n → n ≤ J → D n = μ*n+ν := by
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨D 2-D 1,2*D 1-D 2,?_⟩
  intro n hn hl
  apply Int.cast_injective (α:=ℝ)
  push_cast
  dsimp only at hxy
  rw [hxy n hn hl,hxy 2 (by decide) hJ,hxy 1 le_rfl (by omega)]
  push_cast
  ring

def abCost (U E : ℝ) := 26*U + 4*E

lemma two_samples (hT : 2 ≤ T) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (hf : ∀ k : ℕ, 0 < k → k ≤ T → |a k-c*((μ:ℝ)*k+ν-t)/k| ≤ E) :
    |c*(μ:ℝ)| ≤ abCost U E ∧ |c*((ν:ℝ)-t)| ≤ abCost U E := by
  have h1 := abs_le.mp (hf 1 (by decide) (by omega))
  have h2 := abs_le.mp (hf 2 (by decide) hT)
  have h3 := abs_le.mp (ha 1)
  have h4 := abs_le.mp (ha 2)
  norm_num at h1 h2 h3 h4
  unfold abCost
  constructor <;> rw [abs_le] <;> constructor <;> linarith

def affPoly (μ ν : ℤ) : ℝ[X] := C (μ:ℝ)*X + C (ν:ℝ)
lemma line_eval (μ ν : ℤ) (x : ℝ) : (affPoly μ ν).eval x = (μ:ℝ)*x+ν := by simp [affPoly]

lemma line_model (μ ν : ℤ) (c t : ℝ) :
    oddMoment c (patch 0 (fun n => μ*n+ν) (fun _ => affPoly μ ν) t) =
    model (c*μ) (c*((ν:ℝ)-t)) := by
  funext k
  by_cases hz : k = 0
  · subst k;simp [model,oddMoment,patch]
  by_cases hp : 0 < k
  · simp only [model,oddMoment,patch,hz,if_false,if_pos hp,if_pos hp.le,
      show k.toNat ≠ 0 by omega,cont,line_eval,Nat.mul_zero,Nat.not_lt_zero]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
    ring
  · have hk : k < 0 := by omega
    simp only [model,oddMoment,patch,hz,hp,if_false,if_neg hk.not_ge,
      show (-k).toNat ≠ 0 by omega,cont,line_eval,Nat.mul_zero,Nat.not_lt_zero]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr hk.le),Int.cast_neg]
    ring

def outside (T : ℕ) (U E : ℝ) := 4*U*(T:ℝ)^3 + abCost U E*(T+1)

lemma line_outer (hT : 2 ≤ T) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (hf : ∀ k : ℕ, 0 < k → k ≤ T → |a k-c*((μ:ℝ)*k+ν-t)/k| ≤ E)
    (k : ℕ) (hk : T < k) :
    |(k:ℝ)*a k-c*cont (fun _ => affPoly μ ν) t k| ≤ outside T U E*((k:ℝ)/T)^3 := by
  obtain ⟨h1,h2⟩ := two_samples hT hU hE ha hf
  have hpos : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hkt : 1 ≤ (k:ℝ)/T := (one_le_div hpos).mpr (by exact_mod_cast hk.le)
  have hp : 0 ≤ abCost U E := (abs_nonneg _).trans h1
  rw [outside,add_mul]
  refine (abs_sub _ _).trans (add_le_add (outer_a (by decide) (by omega) hk hU (ha k)) ?_)
  rw [cont,line_eval,show c*((μ:ℝ)*k+ν-t) = c*μ*k+c*((ν:ℝ)-t) by ring]
  calc
    _ ≤ |c*(μ:ℝ)| * k + |c*((ν:ℝ)-t)| := by
      simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))] using
        abs_add_le (c*(μ:ℝ)*k) (c*((ν:ℝ)-t))
    _ ≤ abCost U E*k + abCost U E := by gcongr
    _ ≤ abCost U E*(T+1)*((k:ℝ)/T) := by
      rw [mul_add,mul_one,add_mul,mul_assoc,mul_div_cancel₀ _ hpos.ne']
      exact add_le_add le_rfl (le_mul_of_one_le_right hp hkt)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hkt (by decide)) (by positivity)

theorem line_comparison (hT : 2 ≤ T) (hr : 3 ≤ r) (hn : 2*(n+(r+1)*12) ≤ T)
    (hb : Summable (moment a)) (he : ∀ n : ℕ, a (-(n:ℤ)) = a n)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (ha : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (hf : ∀ k : ℕ, 0 < k → k ≤ T → |a k-c*((μ:ℝ)*k+ν-t)/k| ≤ E) :
    |convolution (zDiff 12 (r+1) (moment a)) n -
      convolution (zDiff 12 (r+1) (model (c*μ) (c*((ν:ℝ)-t)))) n| ≤
      lemma3Error (r+1) T E (outside T U E) := by
  rw [← line_model]
  apply lemma3 hb he _ _ _ _ hr (by omega) hn _ hE _ (line_outer hT hU hE ha hf)
  · intro i _
    unfold affPoly
    refine natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simp;omega)
    · simp
  · intro i _ _;rw [line_eval];push_cast;rfl
  · unfold outside abCost;positivity
  · intro k hk hk';simpa using hf k hk hk'

#print axioms line_comparison
end Trinomial.AffineTail
