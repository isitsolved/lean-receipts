import RLargeRec

/-! The odd branch is controlled by three polynomial inequalities.
For the first two, concavity reduces the verification to endpoints. -/

namespace BinaryHan.Scalar
noncomputable section

private theorem ends {u v a k h g : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < u+v) (hk : 0 ≤ k) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (he : (u+v)*a = v*h+u*g+(u+v)*u*v*k) : 0 ≤ a := by
  apply nonneg_of_mul_nonneg_right _ hs
  rw [he]
  positivity

set_option maxHeartbeats 700000 in
theorem main_mass {d M B R : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/3) (hm : 16/9 ≤ M) (hm' : M ≤ 41/18)
    (hb : -(1/3) ≤ B) (hb' : B ≤ 7/6) (hr : 1+B-11*d/10 ≤ R) :
    0 ≤ 4/5*(R^2+d*M^2)-M*(B^2+d) := by
  let f : ℝ → ℝ := fun b => 4/5*((1+b-11*d/10)^2+d*M^2)-M*(b^2+d)
  have lo : 0 ≤ f (-(1/3)) := by
    dsimp [f]
    have h : 0 ≤ d * ((4/5*M-1)*M-(4/5*(16/9)-1)*(16/9)) :=
      mul_nonneg hd (by nlinarith only [hm])
    linarith only [h, hm', hd, sq_nonneg (d-2/9)]
  have hi : 0 ≤ f (7/6) := by
    dsimp [f]
    have h : 0 ≤ (41/18-M)*(49/36+d-4/5*d*(M+41/18)) :=
      mul_nonneg (by linarith) (by nlinarith only [hd,hd',hm'])
    linarith only [h, hd', sq_nonneg (1/3-d)]
  have h : 0 ≤ f B := by
    apply ends (u:=B+1/3) (v:=7/6-B) (k:=M-4/5)
      (by linarith) (by linarith) (by linarith) (by linarith) lo hi
    dsimp [f]
    ring
  dsimp [f] at h
  have h' : 0 ≤ (R-(1+B-11*d/10))*(R+(1+B-11*d/10)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith only [h,h']

set_option maxHeartbeats 800000 in
theorem main_lower {d M B R : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/3) (hm : 16/9 ≤ M) (hm' : M ≤ 41/18)
    (hb : -(1/3) ≤ B) (hb' : B ≤ 7/6)
    (hr : B+19/30 ≤ R) (hr' : R ≤ B+6/5) :
    0 ≤ (1-B-d/3)*(R^2+d*M^2)+(B^2+d)*(R-d*M) := by
  let H := R-B
  have hh : 19/30 ≤ H := by dsimp [H]; linarith
  have hh' : H ≤ 6/5 := by dsimp [H]; linarith
  let f : ℝ → ℝ → ℝ := fun b t =>
    (1-b-t/3)*((b+H)^2+t*M^2)+(b^2+t)*(b+H-t*M)
  have at0 : 0 ≤ f B 0 := by
    have h : 0 ≤ (1-H)*B+H := by
      by_cases hx : H ≤ 1
      · nlinarith only [hh,hx,hb]
      · nlinarith only [hh',hx,hb']
    have hbH : 0 ≤ B+H := by linarith
    dsimp [f]
    linarith only [mul_nonneg hbH h]
  have lo : 0 ≤ f (-(1/3)) (1/3) := by
    dsimp [f]
    linarith only [sq_nonneg (H-1/3),sq_nonneg (M-16/9),hh,hm]
  have hi : 0 ≤ f (7/6) (1/3) := by
    dsimp [f]
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hh'),
      mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm'),hh,hm']
  have at1 : 0 ≤ f B (1/3) := by
    apply ends (u:=B+1/3) (v:=7/6-B) (k:=H+M/3-8/9)
      (by linarith) (by linarith) (by linarith) (by linarith) lo hi
    dsimp [f]
    ring
  have h : 0 ≤ f B d := by
    apply ends (u:=d) (v:=1/3-d) (k:=M+M^2/3)
      hd (by linarith) (by linarith) (by nlinarith) at0 at1
    dsimp [f]
    ring
  dsimp [f,H] at h
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem main_upper {d M B R : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/3) (hm : 16/9 ≤ M) (hm' : M ≤ 41/18)
    (hb : -d ≤ B) (hb' : B ≤ 7/6)
    (hr : B+19/30 ≤ R) (hr' : R ≤ B+6/5) :
    0 ≤ (4/3+B+6*d/5)*(R^2+d*M^2)-(R+7*M/6)*(B^2+d) := by
  have hM : 0 ≤ M := by linarith
  have hR : 0 ≤ R := by linarith
  have lin : 0 ≤ d*((4/3+B)*M^2-7*M/6+6*R^2/5-R) := by
    apply mul_nonneg hd
    have h := mul_nonneg (show 0 ≤ 1/3+B by linarith) (sq_nonneg M)
    linarith only [h, sq_nonneg (M-16/9),hm,sq_nonneg (R-5/12)]
  by_cases hx : 0 ≤ B
  · have c1 : 0 ≤ (R-(B+1/2))*((4/3+B)*(R+(B+1/2))-B^2) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hr,hx,hR]
    have c2 := mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hm')
    have c3 := mul_nonneg hx (sub_nonneg.mpr hb')
    linarith only [lin,c1,c2,c3,hx,sq_nonneg (d*M)]
  · have h1 : 0 ≤ (4/3+B)*R^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 := mul_nonneg (show 0 ≤ R+7*M/6 by linarith)
      (show 0 ≤ d^2-B^2 by nlinarith only [hx,hb,hd])
    have h3 := mul_nonneg (sq_nonneg d) (show 0 ≤ 6*M^2/5-R-7*M/6 by
      linarith only [sq_nonneg (M-16/9),hm,hr',hx])
    linarith only [lin,h1,h2,h3]

end
end BinaryHan.Scalar
