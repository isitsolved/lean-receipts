import RLargeStart

namespace BinaryHan.Scalar
noncomputable section

theorem wideOdd {d x p M R : ℝ} (hd : 0 < d) (hd' : d ≤ 1/3)
    (hx : -d ≤ x) (hx' : x ≤ 7/6) (hp : 6/5 ≤ p) (hp' : p ≤ 7/3)
    (hm : 16/9 ≤ M) (hm' : M ≤ 41/18)
    (hr : 1+x-11*d/10 ≤ R) (hr' : R ≤ 1+x+3*d/5) :
    Wide d (oddPoint d 1 d x p M R) := by
  let T := R^2+d*M^2
  let N := x^2+d
  let D := 2*T-M*N
  have hM : 0 < M := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have bx : -(1/3) ≤ x := by linarith
  have r1 : x+19/30 ≤ R := by linarith
  have r2 : R ≤ x+6/5 := by linarith
  have C : 0 ≤ 4/5*T-M*N := main_mass hd.le hd' hm hm' bx hx' hr
  have L : 0 ≤ (1-x-d/3)*T+N*(R-d*M) := main_lower hd.le hd' hm hm' bx hx' r1 r2
  have H : 0 ≤ (4/3+x+6*d/5)*T-(R+7*M/6)*N := main_upper hd.le hd' hm hm' hx hx' r1 r2
  have Dp : 0 < D := by dsimp [D]; linarith only [C,hT]
  have w1 : 6/5 ≤ 2-M*N/T := by
    rw [le_sub_comm,div_le_iff₀ hT]
    linarith only [C]
  have w2 : 2-M*N/T ≤ 2 :=
    sub_le_self _ (div_nonneg (by dsimp [N]; positivity) hT.le)
  have x1 : -d ≤ ((1-x-d*p)*T+N*R)/D := by
    apply (le_div_iff₀ Dp).2
    dsimp only [D]
    linarith only [L,mul_nonneg (sub_nonneg.mpr hp') (mul_pos hd hT).le]
  have x2 : ((1-x-d*p)*T+N*R)/D ≤ 7/6 := by
    apply (div_le_iff₀ Dp).2
    dsimp only [D]
    linarith only [H,mul_nonneg (sub_nonneg.mpr hp) (mul_pos hd hT).le]
  refine ⟨w1, le_trans w2 (by norm_num), x1,x2,?_⟩
  change ((1-x-d*p)*T+N*R)/D+3*(2-M*N/T-2)/4 ≤ 7/6
  linarith only [w2,x2]

theorem wideStep {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/3)
    (u v r : Point) (hu : Wide d u) (hv : Wide d v) (hr : Wide d r) :
    Wide d (advance d 1 d u v r).1 ∧ Wide d (advance d 1 d u v r).2 := by
  obtain ⟨he,h1,h2,h3,h4⟩ := wideEven hd hd' hu hr
  exact ⟨he,wideOdd hd hd' hu.xl hu.xu hv.wl hv.wu h1 h2 h3 h4⟩

theorem wideLaws {t : ℝ} (ht : 0 ≤ t) : ∃ w b, Laws (t+4) w b := by
  let d := 1/(t+3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1/3 := by
    dsimp [d]
    rw [div_le_iff₀ (show 0 < t+3 by positivity)]
    linarith
  apply toLaws (a:=1) hd _ hd _ (largeStart ht)
  · intro n hn
    have h : Wide d (orbit d 1 d (largeI t) (largeJ t) n) := by
      apply cover (k:=2) (by omega) (fun _ => Wide d) _ _ n hn
      · intro j hj hj'
        rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl
        · rw [atTwo]
          exact largeFirst ht
        · rw [atThree]
          exact largeSecond ht
      · intro j _
        exact wideStep hd hd'
    linarith only [h.wl]
  · dsimp [d]
    field_simp
    ring
  · ring

end
end BinaryHan.Scalar

namespace BinaryHan

theorem laws_large {c : ℝ} (hc : 4 ≤ c) : ∃ w b, Laws c w b := by
  simpa only [sub_add_cancel] using Scalar.wideLaws (t:=c-4) (by linarith)

end BinaryHan
