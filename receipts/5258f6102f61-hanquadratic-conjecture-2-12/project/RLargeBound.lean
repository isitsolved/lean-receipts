import RLargeOdd

namespace BinaryHan.Scalar
noncomputable section

structure Wide (d : ℝ) (u : Point) : Prop where
  wl : 6/5 ≤ u.w
  wu : u.w ≤ 7/3
  xl : -d ≤ u.x
  xu : u.x ≤ 7/6
  slope : u.x + 3*(u.w-2)/4 ≤ 7/6

private theorem ramp {d w x m T : ℝ} (hd : 0 < d) (hd' : d ≤ 1/3)
    (hw : 6/5 ≤ w) (hw' : w ≤ 7/3) (hm : 6/5 ≤ m)
    (hx : x ≤ 7/6) (hx' : x+3*(w-2)/4 ≤ 7/6)
    (hl : -(101/120) ≤ T) (hh : T ≤ 5/4) :
    x-7/6-d*(2-w)*(1+w/m*T) ≤ 1/6 := by
  have mp : 0 < m := by linarith
  have wp : 0 ≤ w/m := div_nonneg (by linarith) mp.le
  by_cases h : w ≤ 2
  · have we : w/m ≤ 5/3 := (div_le_iff₀ mp).2 (by linarith)
    have t : -(29/72) ≤ 1+w/m*T := by
      linarith only [we,mul_nonneg wp (sub_nonneg.mpr hl)]
    have v : d*(2-w) ≤ 4/15 := by nlinarith only [hw,hd,hd']
    have v' : 0 ≤ d*(2-w) := mul_nonneg hd.le (sub_nonneg.mpr h)
    linarith only [hx,v,mul_nonneg v' (sub_nonneg.mpr t)]
  · have we : w/m ≤ 35/18 := (div_le_iff₀ mp).2 (by linarith)
    have t : 1+w/m*T ≤ 247/72 := by
      linarith only [we,mul_nonneg wp (sub_nonneg.mpr hh)]
    have v : 0 ≤ d*(w-2) := mul_nonneg hd.le (by linarith)
    linarith only [hx',hw',mul_nonneg v (sub_nonneg.mpr t),
      mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ w-2 by linarith)]

private theorem scalarA {d X : ℝ} (hd : 0 < d) (hd' : d ≤ 1/3) :
    let A := d/(X^2+d)
    0 ≤ A ∧ A ≤ 1 ∧ -(3/10) ≤ A*X ∧ A*X ≤ 3/10 ∧ A*(X+7/6) ≤ 5/4 := by
  have hD : 0 < X^2+d := by positivity
  dsimp only
  refine ⟨by positivity, (div_le_iff₀ hD).2 (by nlinarith), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hD]
    nlinarith only [sq_nonneg (3*X+5*d),hd,hd']
  · rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    nlinarith only [sq_nonneg (3*X-5*d),hd,hd']
  · rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    nlinarith only [sq_nonneg (5*X-2*d),hd,hd']

private theorem small_k {d w m A X : ℝ} (hd : 0 < d)
    (hw : 6/5 ≤ w) (hw' : w ≤ 7/3) (hm : 6/5 ≤ m)
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hl : -(3/10) ≤ A*X) (hh : A*X ≤ 3/10) :
    let k := d*(w*(2-w)/m)*A
    (-2*d/3 ≤ k ∧ k ≤ 5*d/6 ∧ -(d/4) ≤ k*X ∧ k*X ≤ d/4) := by
  let v := w*(2-w)/m
  have mp : 0 < m := by linarith
  have hv : -(2/3) ≤ v := (le_div_iff₀ mp).2 (by nlinarith only [hw,hw',hm])
  have hv' : v ≤ 5/6 := (div_le_iff₀ mp).2 (by nlinarith only [sq_nonneg (w-1),hm])
  have h1 : -(2/3) ≤ v*A := by nlinarith only [hv,ha,ha']
  have h2 : v*A ≤ 5/6 := by nlinarith only [hv',ha,ha']
  have h3 : -(1/4) ≤ v*(A*X) := by
    rcases le_total 0 v with hn|hn
    · nlinarith only [hl,hn,hv']
    · nlinarith only [hh,hn,hv]
  have h4 : v*(A*X) ≤ 1/4 := by
    rcases le_total 0 v with hn|hn
    · nlinarith only [hh,hn,hv']
    · nlinarith only [hl,hn,hv]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h1 hd.le],
    by linarith only [mul_le_mul_of_nonneg_left h2 hd.le],
    by linarith only [mul_le_mul_of_nonneg_left h3 hd.le],
    by linarith only [mul_le_mul_of_nonneg_left h4 hd.le]⟩

theorem wideEven {d : ℝ} {u r : Point} (hd : 0 < d) (hd' : d ≤ 1/3)
    (hu : Wide d u) (hr : Wide d r) :
    let k := jump d d u.w r.w r.x
    let M := 2+k
    let R := 1+u.x-d*(2-u.w)-k*r.x
    (Wide d ⟨M,R/M⟩) ∧ 16/9 ≤ M ∧ M ≤ 41/18 ∧
      1+u.x-11*d/10 ≤ R ∧ R ≤ 1+u.x+3*d/5 := by
  let A := d/(r.x^2+d)
  let k := jump d d u.w r.w r.x
  let M := 2+k
  let R := 1+u.x-d*(2-u.w)-k*r.x
  have mpos : 0 < r.w := by linarith [hr.wl]
  have ek : k = d*(u.w*(2-u.w)/r.w)*A := by
    dsimp [k,jump,A]
    have hh : 0 < r.x^2+d := by positivity
    field_simp
  obtain ⟨ha,ha',hl,hh,hupp⟩ := scalarA (X:=r.x) hd hd'
  change 0 ≤ A at ha
  change A ≤ 1 at ha'
  change -(3/10) ≤ A*r.x at hl
  change A*r.x ≤ 3/10 at hh
  change A*(r.x+7/6) ≤ 5/4 at hupp
  obtain ⟨hk,hk',hkx,hkx'⟩ := small_k hd hu.wl hu.wu hr.wl ha ha' hl hh
  rw [← ek] at hk hk' hkx hkx'
  have ek' : k = d*(2-u.w)*(u.w/r.w)*A := by rw [ek]; ring
  have hM : 16/9 ≤ M := by dsimp [M]; linarith
  have hM' : M ≤ 41/18 := by dsimp [M]; linarith
  have hR : 1+u.x-11*d/10 ≤ R := by dsimp [R]; nlinarith only [hd,hu.wl,hkx']
  have hR' : R ≤ 1+u.x+3*d/5 := by dsimp [R]; nlinarith only [hd,hu.wu,hkx]
  have Mp : 0 < M := by linarith
  have Rp : 0 < R := by linarith [hu.xl]
  have hh1 : -(101/120) ≤ A*(r.x+7/6) := by linarith
  have hh2 : -(101/120) ≤ A*(r.x+7/6-3*M/4) := by
    nlinarith only [hl,ha,ha',hM']
  have hh3 : A*(r.x+7/6-3*M/4) ≤ 5/4 := by
    nlinarith only [hupp,ha,Mp]

  refine ⟨⟨?_,?_,?_,?_,?_⟩,hM,hM',hR,hR'⟩
  · change 6/5 ≤ M
    linarith
  · change M ≤ 7/3
    linarith
  · change -d ≤ R/M
    exact le_trans (by linarith : -d ≤ 0) (div_pos Rp Mp).le
  · change R/M ≤ 7/6
    apply (div_le_iff₀ Mp).2
    have h := ramp hd hd' hu.wl hu.wu hr.wl hu.xu hu.slope hh1 hupp
    dsimp [R,M]
    rw [ek']
    linarith only [h]
  · change R/M+3*(M-2)/4 ≤ 7/6
    rw [← le_sub_iff_add_le,div_le_iff₀ Mp]
    have h := ramp hd hd' hu.wl hu.wu hr.wl hu.xu hu.slope hh2 hh3
    have ht : (M-2)*M=k*M := by dsimp [M];ring
    dsimp only [R]
    have hhx : M = 2+k := rfl
    have h' : u.x-7/6-d*(2-u.w)-k*(r.x+7/6-3*M/4) ≤ 1/6 := by
      rw [ek']
      linarith only [h]
    linarith only [h',ht,hhx]

end
end BinaryHan.Scalar
