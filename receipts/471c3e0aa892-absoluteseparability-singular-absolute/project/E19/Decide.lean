import E19.Hildebrand
import E19.Redistribute

/-!
# Exact checks for rational spectra

The functions use rational arithmetic only. Their correctness theorems
refer to Hermitian matrices on two qutrits and their actual spectra.
Failure of the sufficient separability test has no converse here.
-/
namespace E19.Decide
open scoped ComplexOrder MatrixOrder

def disc (x y z r s t : ℚ) : ℚ :=
  4*x*y*z-x*t^2-y*s^2-z*r^2-r*s*t

def minor (a : Fin 9 → ℚ) (f : Bool) : Bool :=
  let y := if f then a 5 else a 6
  let s := a 1-(if f then a 6 else a 5)
  decide ((a 0-a 7)^2 ≤ 4*a 8*y ∧
    0 ≤ disc (a 8) y (a 3) (a 0-a 7) s (a 2-a 4))

def appt (a : Fin 9 → ℚ) := minor a false && minor a true

noncomputable def cast (a : Fin 9 → ℚ) (i : Fin 9) : ℝ := a i

theorem minor_spec (a : Fin 9 → ℚ) (f : Bool) :
    minor a f = true ↔ Hildebrand.scalar (cast a) f := by
  cases f <;> simp only [minor,Hildebrand.scalar,cast,disc,Hildebrand.disc,
    decide_eq_true_eq,Bool.false_eq_true,if_true,if_false]
  all_goals norm_cast

theorem appt_spec {ρ : Mat Sites} (h : ρ.PosSemidef)
    {a : Fin 9 → ℚ} (ha : Ordered.values h.isHermitian = cast a) :
    appt a = true ↔ APPT ρ := by
  rw [Hildebrand.polynomial h,ha,appt,Bool.and_eq_true,minor_spec,minor_spec]

/-- B is the available coefficient of the identity. -/
def enough (s t B : ℚ) : Bool :=
  if 9*t^2 ≤ 2*s^2 then
    decide (s+t ≤ 2*B ∨ 2*(s+t-2*B)^2 ≤ t^2)
  else
    let M := 7*(4*B^2-s^2-t^2)+(s-t)^2
    decide (0 ≤ B ∧ 0 ≤ M ∧ 8*(s-t)^4 ≤ M^2)

section
open Certificate
variable {s t B : ℝ}

theorem branch (hs : 0 ≤ s) (ht : 0 ≤ t) :
    3*t ≤ Real.sqrt 2*s ↔ 9*t^2 ≤ 2*s^2 := by
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 3*t) (by positivity : 0 ≤ Real.sqrt 2*s),
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem line (ht : 0 ≤ t) :
    s+Certificate.slope*t ≤ 2*B ↔ s+t ≤ 2*B ∨ 2*(s+t-2*B)^2 ≤ t^2 := by
  have he : s+Certificate.slope*t ≤ 2*B ↔ 2*(s+t-2*B) ≤ Real.sqrt 2*t := by
    unfold Certificate.slope
    constructor <;> intro h <;> linarith
  rw [he]
  by_cases h : s+t ≤ 2*B
  · simp only [h,true_or,iff_true]
    exact le_trans (by linarith : 2*(s+t-2*B) ≤ 0) (by positivity)
  · rw [or_iff_right h,← sq_le_sq₀ (show 0 ≤ 2*(s+t-2*B) by linarith) (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    constructor <;> intro g <;> linarith

theorem curved :
    Real.sqrt (s^2+t^2+K*(s-t)^2) ≤ 2*B ↔
      let M := 7*(4*B^2-s^2-t^2)+(s-t)^2
      0 ≤ B ∧ 0 ≤ M ∧ 8*(s-t)^4 ≤ M^2 := by
  let M := 7*(4*B^2-s^2-t^2)+(s-t)^2
  let D := 2 * Real.sqrt 2 * (s-t)^2
  have h₁ : 0 ≤ D := by unfold D; positivity
  have h₂ : D^2 = 8*(s-t)^4 := by
    unfold D
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hm : D ≤ M ↔ 0 ≤ M ∧ 8*(s-t)^4 ≤ M^2 := by
    rw [← h₂]
    exact ⟨fun h => ⟨h₁.trans h,pow_le_pow_left₀ h₁ h 2⟩,
      fun h => le_of_sq_le_sq h.2 h.1⟩
  change _ ↔ 0 ≤ B ∧ 0 ≤ M ∧ 8*(s-t)^4 ≤ M^2
  rw [← hm, Real.sqrt_le_iff]
  unfold D M K
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g]

theorem enough_spec {s t B : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    enough s t B = true ↔ threshold (s : ℝ) (t : ℝ) / 2 ≤ (B : ℝ) := by
  have hs' : (0:ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm (B:ℝ),threshold]
  have e : 9*(t:ℝ)^2 ≤ 2*(s:ℝ)^2 ↔ 9*t^2 ≤ 2*s^2 := by norm_cast
  unfold enough
  by_cases h : 9*t^2 ≤ 2*s^2
  · rw [if_pos h, if_pos ((branch hs' ht').mpr (e.mpr h)),decide_eq_true_eq,line ht']
    norm_cast
  · rw [if_neg h, if_neg (mt ((branch hs' ht').trans e).mp h),curved]
    simp only [decide_eq_true_eq]
    norm_cast
end

def upper (a : Fin 9 → ℚ) (b : ℚ) (i : Fin 9) := max (a i - b) 0

/-- Check the capped certificate at the specified clipping level. -/
def capped (a : Fin 9 → ℚ) (b : ℚ) : Bool :=
  let M := ∑ i, upper a b i
  let s := max (a 0-b) (M/2)
  let t := M-s
  decide (a 7 ≤ b ∧ b ≤ a 2 ∧ 0 ≤ t ∧ t ≤ s) &&
    enough s t (a 8 - (b-a 7))

theorem check_iff (a : Fin 9 → ℚ) (b : ℚ) :
    capped a b = true ↔ Ordered.check (cast a) b := by
  let M := ∑ i, upper a b i
  let s := max (a 0-b) (M/2)
  let t := M-s
  have hx (i : Fin 9) : Ordered.excess (cast a) b i = (upper a b i : ℝ) := by
    unfold Ordered.excess cast upper
    norm_cast
  have hm : ∑ i, Ordered.excess (cast a) b i = (M : ℝ) := by
    simp only [hx,M,Rat.cast_sum]
  have hs : max (cast a 0-(b:ℝ)) ((M:ℝ)/2) = (s:ℝ) := by
    unfold cast s
    norm_cast
  have ht : (M:ℝ)-(s:ℝ)=(t:ℝ) := by unfold t; norm_cast
  simp only [Ordered.check,hm,hs,ht]
  change (decide (a 7 ≤ b ∧ b ≤ a 2 ∧ 0 ≤ t ∧ t ≤ s) &&
    enough s t (a 8 - (b-a 7))) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  unfold cast
  constructor
  · rintro ⟨⟨hl,hu,h₀,h₁⟩,he⟩
    refine ⟨by exact_mod_cast hl,by exact_mod_cast hu,by exact_mod_cast h₀,
      by exact_mod_cast h₁,?_⟩
    have hf := (enough_spec (h₀.trans h₁) h₀).mp he
    push_cast at hf
    linarith only [hf]
  · rintro ⟨hl,hu,h₀,h₁,hf⟩
    have ht' : 0 ≤ t := by exact_mod_cast h₀
    have hst : t ≤ s := by exact_mod_cast h₁
    refine ⟨⟨by exact_mod_cast hl,by exact_mod_cast hu,ht',hst⟩,
      (enough_spec (ht'.trans hst) ht').mpr ?_⟩
    push_cast
    linarith only [hf]

theorem capped_spec (a : Fin 9 → ℚ) (b : ℚ) (h : capped a b = true) :
    Ordered.capped (cast a) :=
  (Ordered.canonical _).mpr ⟨b,(check_iff _ _).mp h⟩

theorem certify {ρ : Mat Sites} (h : ρ.IsHermitian) {a : Fin 9 → ℚ}
    (ha : Ordered.values h = cast a) {b : ℚ} (hc : capped a b = true) : ASep ρ :=
  Ordered.capped_test h (ha.symm ▸ capped_spec a b hc)

end E19.Decide

namespace E19.Decide
open scoped ComplexOrder MatrixOrder

/-- Three normalized spectra for exercising the two tests. -/
def inner : Fin 9 → ℚ :=
  ![130/589,109/589,50/589,50/589,50/589,50/589,50/589,50/589,50/589]

def edge : Fin 9 → ℚ :=
  ![13/59,11/59,5/59,5/59,5/59,5/59,5/59,5/59,5/59]

def outside : Fin 9 → ℚ :=
  ![14/60,11/60,5/60,5/60,5/60,5/60,5/60,5/60,5/60]

set_option maxHeartbeats 2000000 in
theorem examples : (appt inner = true ∧ capped inner (50/589) = true) ∧
    (appt edge = true ∧ capped edge (5/59) = false) ∧ appt outside = false := by
  decide +kernel

theorem inside {ρ : Mat Sites} (h : ρ.IsHermitian)
    (ha : Ordered.values h = cast inner) : ASep ρ :=
  certify h ha examples.1.2

theorem boundary {ρ : Mat Sites} (h : ρ.PosSemidef)
    (ha : Ordered.values h.isHermitian = cast edge) :
    APPT ρ ∧ ¬ Ordered.capped (Ordered.values h.isHermitian) := by
  refine ⟨(appt_spec h ha).mp examples.2.1.1,?_⟩
  apply Ordered.boundary_gap (Ordered.descending h.isHermitian)
  all_goals rw [ha]
  · rfl
  · change ((5/59 : ℚ) : ℝ) < ((11/59 : ℚ) : ℝ)
    norm_num
  · change ((11/59 : ℚ) : ℝ) < ((13/59 : ℚ) : ℝ)
    norm_num
  · change (((13/59 : ℚ) : ℝ)-((5/59 : ℚ) : ℝ))^2+
        (((11/59 : ℚ) : ℝ)-((5/59 : ℚ) : ℝ))^2 = 4*((5/59 : ℚ) : ℝ)^2
    norm_num

theorem beyond {ρ : Mat Sites} (h : ρ.PosSemidef)
    (ha : Ordered.values h.isHermitian = cast outside) :
    ¬ APPT ρ ∧ ¬ ASep ρ := by
  have hn : ¬ APPT ρ := by rw [← appt_spec h ha,examples.2.2]; decide
  exact ⟨hn,fun hs => hn (E19.necessary hs)⟩

end E19.Decide
