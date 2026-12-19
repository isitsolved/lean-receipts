import N18.Restriction.Hemisphere

/-!
# Three settings on a meridian near the north pole

Their signs obey a nesting constraint, except possibly at a single
equatorial normal perpendicular to the meridian (up to negation).
-/
namespace N18.Restriction
open MeasureTheory Real
noncomputable section

def az (k : ℕ) := normalized 1 k 0 (by positivity)

theorem az_xy (k : ℕ) : (az k).x^2+(az k).y^2 = 1 := by
  have h : (az k).z = 0 := by simp [az,normalized]
  simpa only [h, zero_pow (by decide : 2 ≠ 0), add_zero] using (az k).unit

def height (r : ℝ) := √(1-r^2)

theorem height_sq {r : ℝ} (h : r^2 ≤ 1) : height r ^ 2 = 1 - r^2 :=
  Real.sq_sqrt (sub_nonneg.mpr h)

theorem height_le {r : ℝ} (h : r^2 ≤ 1) : height r ≤ 1 := by
  nlinarith [height_sq h, sq_nonneg r]

theorem height_low {r : ℝ} (h : r^2 ≤ 1) : 1-r^2 ≤ height r := by
  have hn : 0 ≤ height r := Real.sqrt_nonneg _
  nlinarith only [height_le h,hn,height_sq h]

def ray (k : ℕ) (r : ℝ) (h : r^2 ≤ 1) : Direction where
  x := r * (az k).x
  y := r * (az k).y
  z := height r
  unit := by
    simp only [mul_pow,height_sq h]
    linear_combination r^2 * az_xy k

structure Pair (t R : ℝ) : Prop where
  pos : 0 < t
  gap : 2*t ≤ R
  cap : R^2 ≤ 1

variable {t R : ℝ}

theorem Pair.near (h : Pair t R) : t^2 ≤ 1 := by nlinarith [h.pos,h.gap,h.cap]
theorem Pair.other (h : Pair t R) : (-t)^2 ≤ 1 := by rw [neg_sq]; exact h.near

def innerSetting (h : Pair t R) (k : ℕ) := ray k t h.near
def outerSetting (h : Pair t R) (k : ℕ) := ray k R h.cap
def opposite (h : Pair t R) (k : ℕ) := ray k (-t) h.other

def anomaly {Ω : Type} (f : Strategy Ω) (h : Pair t R) (k : ℕ) : Set Ω :=
  {ω | f.alice ω (innerSetting h k) = false ∧
    (f.alice ω (outerSetting h k) = true ∨ f.alice ω (opposite h k) = false)}

theorem restrict_sign {X : Direction} {a : Direction → Bool} (ha : IsSign X a)
    (u : Direction) : (a u = false → dot X u ≤ 0) ∧ (a u = true → 0 ≤ dot X u) := by
  constructor
  · intro h
    exact le_of_not_gt (fun ht => Bool.false_ne_true (h.symm.trans ((ha u).2 ht)))
  · intro h
    exact le_of_not_gt (fun ht => (Ne.symm Bool.false_ne_true) (h.symm.trans ((ha u).1 ht)))

def along (X : Direction) (k : ℕ) := X.x*(az k).x + X.y*(az k).y

theorem projection (X : Direction) (k : ℕ) (r : ℝ) (h : r^2 ≤ 1) :
    dot X (ray k r h) = r*along X k + X.z*height r := by
  unfold dot ray along
  simp only
  ring

theorem anomaly_zero {Ω : Type} {f : Strategy Ω} {ω : Ω} {h : Pair t R}
    {k : ℕ} {X : Direction} (ha : IsSign X (f.alice ω)) (hz : 0 ≤ X.z)
    (he : ω ∈ anomaly f h k) : X.z = 0 ∧ X.x + k*X.y = 0 := by
  have hi := (restrict_sign ha _).1 he.1
  unfold innerSetting at hi
  rw [projection] at hi
  have ht : 1/2 < height t := by
    nlinarith only [height_low h.near,h.pos,h.gap,h.cap]
  have hz' : X.z = 0 ∧ t*along X k = 0 := by
    rcases he.2 with ho | ho
    · have hh := (restrict_sign ha _).2 ho
      unfold outerSetting at hh
      rw [projection] at hh
      have hneg : height R < 2*height t := by linarith [height_le h.cap]
      have hneg' : along X k ≤ 0 := by
        by_contra! hpos
        linarith only [hi,mul_pos h.pos hpos, mul_nonneg hz (show 0 ≤ height t by linarith)]
      have hr := mul_le_mul_of_nonpos_right h.gap hneg'
      have heq : X.z = 0 := by
        by_contra hne
        have := mul_lt_mul_of_pos_left hneg (lt_of_le_of_ne hz (Ne.symm hne))
        linarith only [hi,hh,hr,this]
      rw [heq] at hh hi
      exact ⟨heq, by linarith only [hi,hh,hr]⟩
    · have hh := (restrict_sign ha _).1 ho
      unfold opposite at hh
      rw [projection, show height (-t) = height t by simp [height]] at hh
      have heq : X.z = 0 := by nlinarith only [hi,hh,hz,ht]
      rw [heq] at hh hi
      exact ⟨heq, by linarith only [hi,hh]⟩
  have heq := (mul_eq_zero.mp hz'.2).resolve_left h.pos.ne'
  have hn : 0 < √((1:ℝ)^2 + (k:ℝ)^2 + 0^2) := by positivity
  simp only [along, az, normalized] at heq
  field_simp at heq
  exact ⟨hz'.1,by linarith only [heq]⟩

theorem anomaly_unique {Ω : Type} {f : Strategy Ω} {ω : Ω} {h : Pair t R}
    {j k : ℕ} {X : Direction} (ha : IsSign X (f.alice ω)) (hz : 0 ≤ X.z)
    (hj : ω ∈ anomaly f h j) (hk : ω ∈ anomaly f h k) : j = k := by
  obtain ⟨hz',hj'⟩ := anomaly_zero ha hz hj
  obtain ⟨_,hk'⟩ := anomaly_zero ha hz hk
  have hy : X.y ≠ 0 := by
    intro hy
    rw [hy,mul_zero,add_zero] at hj'
    have hunit := X.unit
    norm_num [hj',hy,hz'] at hunit
  have he : (j:ℝ)*X.y = (k:ℝ)*X.y := by linarith only [hj',hk']
  exact Nat.cast_injective (mul_right_cancel₀ hy he)

end
end N18.Restriction


