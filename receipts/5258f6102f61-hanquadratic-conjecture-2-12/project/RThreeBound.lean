import RThreeGate
import RThreeJump

namespace BinaryHan.Three
open BinaryHan.Scalar
noncomputable section

def Band (l h : ℤ) (x : ℝ) : Prop := milli l ≤ x ∧ x ≤ milli h
def Tile (wl wh xl xh : ℤ) (u : Point) : Prop := Band wl wh u.w ∧ Band xl xh u.x

private lemma grad (l : ℤ) : grid (2*(10*l)) = milli l := by
  unfold grid milli
  push_cast
  ring

theorem evenOut {xl xh ml mh ll lh wl wh bl bh : ℤ} {x M L : ℝ}
    (hx : Band xl xh x) (hm : Interval ml mh M) (hl : Interval ll lh L)
    (h₁ : milli wl ≤ grid (2*ml)) (h₂ : grid (2*mh) ≤ milli wh)
    (h₃ : 0 < milli wl) (h₄ : 0 ≤ milli bl) (h₅ : 0 ≤ milli bh)
    (h₆ : milli bl * grid (2*mh) ≤ milli xl+grid (2*ll))
    (h₇ : milli xh+grid (2*lh) ≤ milli bh * grid (2*ml)) :
    Tile wl wh bl bh ⟨M,(x+L)/M⟩ := by
  have mp := lt_of_lt_of_le h₃ (le_trans h₁ hm.1)
  refine ⟨⟨le_trans h₁ hm.1,le_trans hm.2 h₂⟩,?_,?_⟩
  · apply (le_div_iff₀ mp).2
    exact le_trans (mul_le_mul_of_nonneg_left hm.2 h₄) (le_trans h₆ (add_le_add hx.1 hl.1))
  · apply (div_le_iff₀ mp).2
    exact le_trans (add_le_add hx.2 hl.2) (le_trans h₇ (mul_le_mul_of_nonneg_left hm.1 h₅))

set_option maxHeartbeats 900000 in
theorem oddOut {xl xh ml mh ll lh pl ph wl wh bl bh : ℤ} {x M L p : ℝ}
    (hx : Band xl xh x) (hp : Band pl ph p) (hm : Interval ml mh M) (hl : Interval ll lh L)
    (test : Tests xl xh ml mh ll lh pl ph wl wh bl bh)
    (posm : 0 < grid (2*ml)) (posw : 0 < milli wl) :
    Tile wl wh bl bh (oddPoint 1 2 2 x p M (x+L)) := by
  have hxi : Interval (10*xl) (10*xh) x := by
    unfold Interval
    rw [grad,grad]
    exact hx
  have low := gate hxi hm hl test.low (by decide)
  have high : 0 ≤ criterion (milli (wh-2000)) 0 (milli 1000) 0 x M L := by
    rcases le_total x (grid (2*(5*(xl+xh)))) with lo|hi
    · have hxi' : Interval (10*xl) (5*(xl+xh)) x := ⟨hxi.1,lo⟩
      simpa only [Int.cast_zero] using gate hxi' hm hl test.highL (by decide)
    · have hxi' : Interval (5*(xl+xh)) (10*xh) x := ⟨hi,hxi.2⟩
      simpa only [Int.cast_zero] using gate hxi' hm hl test.highR (by decide)
  have left := gate hxi hm hl test.left (by decide)
  have right := gate hxi hm hl test.right (by decide)
  let T := (x+L)^2+2*M^2
  let N := x^2+2
  have mp := lt_of_lt_of_le posm hm.1
  have tpos : 0 < T := by dsimp [T]; positivity
  have lb : milli wl * T ≤ 2*T-M*N := by
    dsimp only [T,N]
    norm_num [criterion,milli] at low
    unfold milli
    linarith only [low]
  have ub : 2*T-M*N ≤ milli wh * T := by
    dsimp only [T,N]
    norm_num [criterion,milli] at high
    unfold milli
    linarith only [high]
  have dp := lt_of_lt_of_le (mul_pos posw tpos) lb
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change milli wl ≤ 2-M*N/T
    rw [le_sub_comm,div_le_iff₀ tpos]
    linarith only [lb]
  · change 2-M*N/T ≤ milli wh
    rw [sub_le_comm,le_div_iff₀ tpos]
    linarith only [ub]
  · apply (le_div_iff₀ dp).2
    have h := mul_le_mul_of_nonneg_right hp.2 tpos.le
    norm_num [criterion,milli] at left
    dsimp only [T,N,milli,mass] at h ⊢
    linarith only [left,h]
  · apply (div_le_iff₀ dp).2
    have h := mul_le_mul_of_nonneg_right hp.1 tpos.le
    norm_num [criterion,milli] at right
    dsimp only [T,N,milli,mass] at h ⊢
    linarith only [right,h]

end
end BinaryHan.Three
