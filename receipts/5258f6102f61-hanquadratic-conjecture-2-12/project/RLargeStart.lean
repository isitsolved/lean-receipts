import RLargeBound
import RLargeLaws
namespace BinaryHan.Scalar
noncomputable section

private def J (t : ℝ) := t^2+12*t+52
private def C (t : ℝ) := 5*t^3+62*t^2+268*t+136
private def S (t : ℝ) := 3*(t+3)^4+9*(t+3)^3+18*(t+3)^2+157*(t+3)+197
private def G (t : ℝ) := 25*(t+3)^4+84*(t+3)^3+238*(t+3)^2+1604*(t+3)+2401
private def H (t : ℝ) :=
  5*t^7+149*t^6+1991*t^5+15274*t^4+72952*t^3+219648*t^2+374384*t+234528

def largeI (t : ℝ) : Point :=
  ⟨2*(J t+8)/J t,C t/(8*(t+3)*(J t+8))⟩
def largeJ (t : ℝ) : Point :=
  ⟨16*S t/G t,H t/(4*(t+3)*J t*S t)⟩

set_option maxHeartbeats 1500000 in
theorem largeStart {t : ℝ} (ht : 0 ≤ t) :
    Start (t+4) (1/(t+3)) (largeI t) (largeJ t) := by
  have hj : 0 < J t := by unfold J; positivity
  have hm : 0 < J t+8 := by positivity
  have hs : 0 < S t := by unfold S; positivity
  have hg : 0 < G t := by unfold G; positivity
  have hd : 0 < t+3 := by positivity
  constructor
  all_goals
    dsimp only [largeI,largeJ]
    field_simp
    dsimp only [J,C,S,G,H]
    ring

private theorem fromFour {d : ℝ} {p : Point} (hd : 0 < d)
    (h1 : 6/5 ≤ p.w) (h2 : p.w ≤ 7/3) (h3 : 0 ≤ p.x) (h4 : p.x ≤ 2/3) :
    Wide d p := ⟨h1,h2,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 700000 in
theorem largeFirst {t : ℝ} (ht : 0 ≤ t) : Wide (1/(t+3)) (largeI t) := by
  have hj : 0 < J t := by unfold J; positivity
  have hm : 0 < J t+8 := by positivity
  have hc : 0 < C t := by unfold C; positivity
  have hd : 0 < t+3 := by positivity
  apply fromFour (by positivity)
  all_goals
    dsimp only [largeI]
    field_simp
    apply sub_nonneg.mp
    dsimp only [J,C]
    ring_nf
    positivity

set_option maxHeartbeats 1000000 in
theorem largeSecond {t : ℝ} (ht : 0 ≤ t) : Wide (1/(t+3)) (largeJ t) := by
  have hj : 0 < J t := by unfold J; positivity
  have hs : 0 < S t := by unfold S; positivity
  have hg : 0 < G t := by unfold G; positivity
  have hh : 0 < H t := by unfold H; positivity
  have hd : 0 < t+3 := by positivity
  apply fromFour (by positivity)
  all_goals
    dsimp only [largeJ]
    field_simp
    apply sub_nonneg.mp
    dsimp only [J,S,G,H]
    ring_nf
    positivity

end
end BinaryHan.Scalar
