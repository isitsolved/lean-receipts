import RLargeRec

namespace BinaryHan.Three
open BinaryHan.Scalar
noncomputable section

def rate (y m : ℝ) := y/(m*(y^2+2))
def tilt (w t : ℝ) := w-w*(2-w)*t

private lemma rate_mono {a b m : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (h : a ≤ b) (hm : 0 < m) : rate a m ≤ rate b m := by
  have hh : 0 ≤ 2-a*b := by
    nlinarith only [ha,hb,h,sq_nonneg (a-b)]
  unfold rate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_nonneg hm.le (mul_nonneg (sub_nonneg.mpr h) hh)]

private lemma tilt_mono {a b t : ℝ} (ha : 1 ≤ a) (hb : b ≤ 5/2)
    (h : a ≤ b) (ht : -(1/4) ≤ t) : tilt a t ≤ tilt b t := by
  have hpos : 0 ≤ 1+(b+a-2)*t := by
    have hn : 0 ≤ b+a-2 := by linarith
    linarith only [mul_nonneg hn (sub_nonneg.mpr ht),hb,h]
  unfold tilt
  linarith only [mul_nonneg (sub_nonneg.mpr h) hpos]

set_option maxHeartbeats 700000 in
theorem limits {w m y wl wh ml mh yl yh : ℝ}
    (hw : wl ≤ w ∧ w ≤ wh) (hm : ml ≤ m ∧ m ≤ mh) (hy : yl ≤ y ∧ y ≤ yh)
    (r l h a b : ℝ)
    (hw1 : 1 ≤ wl) (hw2 : wh ≤ 5/2) (hm1 : 0 < ml)
    (hy1 : -1 ≤ yl) (hy2 : yh ≤ 1) (hy3 : yl ≤ 0) (hy4 : 0 ≤ yh)
    (hr1 : yl^2 ≤ r) (hr2 : yh^2 ≤ r)
    (hl1 : (l-2)*(2*ml) ≤ wh*(2-wh))
    (hl2 : (l-2)*(mh*(r+2)) ≤ wh*(2-wh))
    (hh1 : wl*(2-wl) ≤ (h-2)*(2*ml))
    (hh2 : wl*(2-wl) ≤ (h-2)*(mh*(r+2)))
    (hr0 : -(1/4) ≤ rate yl ml)
    (ha1 : a ≤ tilt wl (rate yl ml)) (ha2 : a ≤ tilt wl (rate yh ml))
    (hb1 : tilt wh (rate yl ml) ≤ b) (hb2 : tilt wh (rate yh ml) ≤ b) :
    let k := jump 1 2 w m y
    (l ≤ 2+k ∧ 2+k ≤ h) ∧ (a ≤ w-k*y ∧ w-k*y ≤ b) := by
  obtain ⟨hw,hw'⟩ := hw
  obtain ⟨hm,hm'⟩ := hm
  obtain ⟨hy,hy'⟩ := hy
  have mp := lt_of_lt_of_le hm1 hm
  have dpos : 0 < m*(y^2+2) := by positivity
  have L : 2*ml ≤ m*(y^2+2) := by nlinarith only [hm,mul_nonneg mp.le (sq_nonneg y)]
  have yr : y^2 ≤ r := by
    rcases le_total 0 y with hp|hp
    · nlinarith only [hy',hr2,hp]
    · nlinarith only [hy,hr1,hp]
  have H : m*(y^2+2) ≤ mh*(r+2) :=
    mul_le_mul hm' (by linarith) (by positivity) (le_trans mp.le hm')
  have low : wh*(2-wh) ≤ w*(2-w) := by nlinarith only [hw,hw',hw1]
  have high : w*(2-w) ≤ wl*(2-wl) := by nlinarith only [hw,hw1]
  have A : rate yl ml ≤ rate y m := by
    apply le_trans (b:=rate yl m) _ (rate_mono hy1 (by linarith) hy mp)
    unfold rate
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith only [mul_nonpos_of_nonpos_of_nonneg hy3
      (mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ yl^2+2 by positivity))]
  have B : rate y m ≤ rate yh ml := by
    apply le_trans (rate_mono (by linarith) hy2 hy' mp)
    unfold rate
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith only [mul_nonneg hy4
      (mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ yh^2+2 by positivity))]
  have tm := le_trans hr0 A
  have eq : w-jump 1 2 w m y*y = tilt w (rate y m) := by
    dsimp [jump,tilt,rate]
    ring
  rw [show (let k := jump 1 2 w m y; (l ≤ 2+k ∧ 2+k ≤ h) ∧ (a ≤ w-k*y ∧ w-k*y ≤ b)) =
      ((l ≤ 2+jump 1 2 w m y ∧ 2+jump 1 2 w m y ≤ h) ∧
       (a ≤ tilt w (rate y m) ∧ tilt w (rate y m) ≤ b)) by dsimp only; rw [eq]]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [← sub_le_iff_le_add',jump,le_div_iff₀ dpos]
    rcases le_total 0 (l-2) with hp|hp
    · linarith only [mul_le_mul_of_nonneg_left H hp,hl2,low]
    · linarith only [mul_le_mul_of_nonpos_left L hp,hl1,low]
  · rw [← le_sub_iff_add_le',jump,div_le_iff₀ dpos]
    rcases le_total 0 (h-2) with hp|hp
    · linarith only [mul_le_mul_of_nonneg_left L hp,hh1,high]
    · linarith only [mul_le_mul_of_nonpos_left H hp,hh2,high]
  · apply le_trans _ (tilt_mono hw1 (le_trans hw' hw2) hw tm)
    unfold tilt at *
    rcases le_total 0 (wl*(2-wl)) with hp|hp
    · linarith only [mul_le_mul_of_nonneg_left B hp,ha2]
    · linarith only [mul_le_mul_of_nonpos_left A hp,ha1]
  · apply le_trans (tilt_mono (le_trans hw1 hw) hw2 hw' tm)
    unfold tilt at *
    rcases le_total 0 (wh*(2-wh)) with hp|hp
    · linarith only [mul_le_mul_of_nonneg_left A hp,hb1]
    · linarith only [mul_le_mul_of_nonpos_left B hp,hb2]

end
end BinaryHan.Three
