import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Letac.LimitSystem

def remPair (h T G P Z J : ℤ) : ℤ × ℤ :=
  let D := P-3*G-4*T
  let E := 3*Z-T*P+4*T*T
  let m := 2*Z+D*(-P+2*T+4*G)
  let w := -4*Z*J
  let r := w*(G-T)+T*(2*h*Z*(G+2*T-2)-m)-4*Z*(P-4*G)+12*T*Z+3*T*G*D
  let s := w+T*(2*h*Z-D)+4*Z
  let a := E*(2*(m+w)-2*h*Z*(G+2)*(G+2*T-2))+2*(4*T+4*G-P)*r
  let b := E*(2*D-2*h*Z*(2*G+2*T))+2*(r+(4*T+4*G-P)*s)
  let c := -2*h*Z*E+2*s
  if E=0 then (r,s) else (a+c*(-2*Z-4*G*G+G*P), b+c*(P-2*T-5*G))

def cert (h T G P Z : ℤ) : Bool :=
  if Z=0 ∨ 3*Z-T*P+4*T*T>h*T then true
  else if 3*Z-T*P+4*T*T=0 then
    (remPair h T G P Z (4+h) != (0,0)) && (remPair h T G P Z (4+2*h) != (0,0))
  else
    let x := remPair h T G P Z 0
    let y := remPair h T G P Z 1
    decide (x.1*y.2≠x.2*y.1 ∨ (y.1-x.1)*x.1>0 ∨ (y.2-x.2)*x.2>0)

def sweep (h T : ℤ) : Bool :=
  (List.range 12).all fun j =>
    let G : ℤ := j+1
    (List.range (4*h*T+1).toNat).all fun k =>
      let P := 3*G+2*T-k
      if T*P > 6*h*(2-T)+6*(4-T)-2*T*T then true else
      (List.range 8).all fun i =>
        let Z := (4*(2*T-7)+T*P-4*T*T+2)/3+i
        cert h T G P Z

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finiteSweep :
    sweep 1 1 && sweep 2 1 && sweep 1 2 && sweep 2 2 := by decide +kernel

theorem scaleCollapse (h t l v : ℝ) (hh : 0<h)
    (hl : 4*l= -h*(3+t)) (hv : v= -l*t) (hm : 5*l+4*h+v=0) :
    t=1 ∧ l= -h ∧ v=h := by
  have he : h*(t-1)^2=0 := by
    linear_combination (t-5)*hl - 4*hv + 4*hm
  have hu := (mul_eq_zero.mp he).resolve_left (ne_of_gt hh)
  have ht : t=1 := by nlinarith
  subst t
  exact ⟨rfl, by linarith, by linarith⟩

theorem normOffset (L q h η d N x P G Z T : ℤ)
    (hn : 2*h*N=L*η+h*q*d) (hx : x=η-h*q)
    (hp : P=4*(L+h*q)+x) (hg : G=L+d-x) (hz : Z=4*h*N-T*x) :
    x^2+(2*T-P)*x+2*Z=4*h*q*G := by
  subst P G Z x
  linear_combination 4*hn

theorem shiftRemainder (h H d N m' κ X : ℝ)
    (hx : h*d*X=2*(h^2*N*m'+H*(H+h*κ))) :
    d*(2*h*X-4*(2*H-d))=4*((d-H)^2+h*H*κ+h^2*N*m') := by
  linear_combination 2*hx

theorem nextOrder (x P G Z T q h d H R Y : ℝ)
    (hn : x^2+(2*T-P)*x+2*Z=4*h*q*G)
    (hd : 4*d=4*h*q+5*x+4*G-P)
    (hh : H=h*q+x)
    (he : (d-H)^2-G*d/4+T*(d-H)+R+Y=0) :
    (3*G-P+2*T)*x + (4*G-P)^2-2*Z-G*(4*G-P)+4*T*(4*G-P)+16*R+16*Y=0 := by
  subst H
  have hx : d=h*q+(5*x+4*G-P)/4 := by linarith
  rw [hx] at he
  linear_combination 16*he - hn

theorem congruence (h T x q G P Z D X J b m M : ℤ)
    (hn : x^2+(2*T-P)*x+2*Z=4*h*q*G)
    (hd : D=P-3*G-4*T)
    (hx : 2*h*X=4*h*q+3*x+D)
    (hj' : 8*h*J=2*q*(P-D)+(P-x)*X-2*(P-x)*q)
    (hm : X=q*m+(h*q+x)*b)
    (hb : (Z+T*x)*b=4*h*(q*M+J)) :
    4*h*Z*b=6*Z+D*(P-2*T-x)+4*h*q*(4*h*M+T*(m+h*b)+2*T) := by
  subst D
  linear_combination 4*h*hb + 2*h*hj' + 4*h*T*hm + (P-x-2*T)*hx - 3*hn

theorem recoverM (x P G Z T q h D C b m M : ℝ)
    (hq : q≠0) (hh : h≠0)
    (hn : x^2+(2*T-P)*x+2*Z=4*h*q*G)
    (hd : D=P-3*G-4*T) (hc : 4*h*Z*C=D)
    (hb : b=2*h*C*(P-2*T-x)+3)
    (hm : 2*h*h*q*m+(h*q+x)*b=4*h*q+3*x+D)
    (hM : 16*h*h*q*M+4*h*q*(P-D)+(P-x)*(3*x+D)=2*(Z+T*x)*b) :
    2*h*m=1+2*h*C*(x-P+2*T+4*G) ∧ h*M= -T-h*T*G*C := by
  subst b
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hh hq)
    linear_combination hm + 2*h*C*hn - hc
  · apply mul_left_cancel₀ (show 16*h*q≠0 by exact mul_ne_zero (mul_ne_zero (by norm_num) hh) hq)
    linear_combination hM + (3-4*h*C*T)*hn + 4*h*q*hd + (P-x)*hc

theorem scalarOffset (L H d T A W W₀ h m m₀ M M₀ c R P Z x N η : ℝ)
    (hn : 4*h*N=Z+T*x) (he : h*η=H) (hp : 4*(L+H)=P+3*x)
    (hw : h*W=T*R+h*W₀)
    (hm : m= -η*R+m₀) (hM : M=N*R+M₀)
    (hs : 3*M=(L-T)*W+T*(c-m)-4*η-A*d) :
    (3*Z-T*P+4*T^2)*R=4*h*((L-T)*W₀+T*(c-m₀)-4*η-A*d-3*M₀) := by
  subst m M
  linear_combination 4*h*hs + 4*(L-T)*hw + 4*T*R*he - 3*R*hn + T*R*hp

theorem bounds (h T A g K G P Z Q V F p : ℝ)
    (hh : 0<h) (ht : 0<T) (hg : g≤0) (hq : 0≤Q) (hQ : h*Q≤1)
    (hv : 0≤V) (hv' : V≤1) (hf : 0≤F) (hf' : 4*F≤1)
    (hr : 0≤p) (hr' : p≤1) (ha : A≤2) (ht' : T≤2) (hk : K=2*A-T)
    (hx : P=3*G+2*T-4*h^2*T*Q*V)
    (hs : 3*Z=T*P+4*h*T*F+4*h*g*Q-4*T^2)
    (hy : Z+T*P= -4*h*T*F+8*h*(A-T)*p+8*K+4*h*g*Q-4*T^2) :
    3*G+2*T-4*h*T≤P ∧ P≤3*G+2*T ∧
    4*g≤3*Z-T*P+4*T^2 ∧ 3*Z-T*P+4*T^2≤h*T ∧
    T*P≤6*h*(2-T)+6*(4-T)-2*T^2 := by
  have h₁ := mul_le_mul hQ hv' hv (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤4*h*T by positivity)
  have h₃ := mul_le_mul_of_nonpos_left hQ hg
  have h₄ := mul_nonpos_of_nonpos_of_nonneg hg (show 0≤h*Q by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hf' (show 0≤h*T by positivity)
  have h₆ := mul_le_mul (show A-T≤2-T by linarith) hr' hr (sub_nonneg.mpr ht')
  have h₇ := mul_le_mul_of_nonneg_left h₆ hh.le
  have h₈ : 0≤h*T*F := by positivity
  have : 0≤h^2*T*Q*V := by positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem affineObstruction (a b c d J : ℝ) (hj : 0≤J)
    (h₁ : a+(c-a)*J=0) (h₂ : b+(d-b)*J=0)
    (ht : a*d≠b*c ∨ (c-a)*a>0 ∨ (d-b)*b>0) : False := by
  rcases ht with h|h|h
  · apply h
    linear_combination (d-b)*h₁ - (c-a)*h₂
  · have hx : (c-a)*a= -(c-a)^2*J := by linear_combination (c-a)*h₁
    nlinarith [mul_nonneg (sq_nonneg (c-a)) hj]
  · have hx : (d-b)*b= -(d-b)^2*J := by linear_combination (d-b)*h₂
    nlinarith [mul_nonneg (sq_nonneg (d-b)) hj]

theorem rowSign (L q q₁ η h k d N : ℝ)
    (ht : q₁=k*q+h*η) (hn : 2*N=L*η+q*d) :
    q*(k*(L+1)-h*d)=L*q₁+k*q-2*h*N := by
  linear_combination -L*ht+h*hn

set_option maxHeartbeats 1500000 in
theorem finiteRange (h T G P Z : ℤ)
    (hh : h=1 ∨ h=2) (ht : T=1 ∨ T=2)
    (hg : 1≤G) (hl : 3*G+2*T-4*h*T≤P) (hu : P≤3*G+2*T)
    (hp : T*P≤6*h*(2-T)+6*(4-T)-2*T*T)
    (he : 4*(2*T-7)≤3*Z-T*P+4*T*T) (hf : 3*Z-T*P+4*T*T≤h*T) :
    cert h T G P Z=true := by
  have hc : sweep h T=true := by
    have H := finiteSweep
    simp only [Bool.and_eq_true] at H
    rcases hh with rfl|rfl <;> rcases ht with rfl|rfl
    · exact H.1.1.1
    · exact H.1.2
    · exact H.1.1.2
    · exact H.2
  let j := (G-1).toNat
  let k := (3*G+2*T-P).toNat
  let z := (4*(2*T-7)+T*P-4*T*T+2)/3
  let i := (Z-z).toNat
  have hj : j∈List.range 12 := by
    rw [List.mem_range]
    unfold j
    rcases hh with rfl|rfl <;> rcases ht with rfl|rfl <;> omega
  have hk : k∈List.range (4*h*T+1).toNat := by rw [List.mem_range]; unfold k; omega
  have hi : i∈List.range 8 := by
    rw [List.mem_range]
    unfold i z
    rcases hh with rfl|rfl <;> rcases ht with rfl|rfl <;> omega
  have ej : (↑j:ℤ)+1=G := by unfold j; omega
  have ek : 3*G+2*T-↑k=P := by unfold k; omega
  have ei : z+↑i=Z := by unfold i z; omega
  unfold sweep at hc
  have h₁ := List.all_eq_true.mp hc j hj
  rw [ej] at h₁
  have h₂ := List.all_eq_true.mp h₁ k hk
  rw [ek, if_neg (not_lt.mpr hp)] at h₂
  have h₃ := List.all_eq_true.mp h₂ i hi
  change cert h T G P (z+↑i)=true at h₃
  rwa [ei] at h₃

theorem reducedScalar (x h G T A E R W₀ m₀ M₀ L c η d P : ℝ)
    (hs : E*R=4*h*((L-T)*W₀+T*(c-m₀)-4*η-A*d-3*M₀))
    (hl : L=x+G-d)
    (he : 4*h*η=P-x-4*G+4*d) :
    E*R=4*h*((x+G-T)*W₀+T*(c-m₀)-3*M₀)-4*(P-x-4*G)-
      4*d*(h*W₀+h*A+4) := by
  linear_combination hs + 4*h*W₀*hl - 4*he

theorem quotientIdentity (a b c x M N : ℝ) :
    a+b*x+c*x^2=(a+c*N)+(b+c*M)*x+c*(x^2-M*x-N) := by ring

theorem projectionLimit (h Q R p S p₁ S₁ k : ℝ)
    (hh : 0<h) (hk : k+h=3)
    (hr : h*(R-p)=2) (hs : S=R-2*Q)
    (hs₁ : S₁=k*S+p₁-k*p-2*h*Q+1)
    (hp : p₁≤1) (hz : 0≤S₁) : h*Q≤1 := by
  have he : h*S₁=h*p₁+h+2*k-6*h*Q := by
    subst S S₁
    linear_combination k*hr - 2*h*Q*hk
  linarith [mul_nonneg hh.le hz,mul_le_mul_of_nonneg_left hp hh.le]

theorem coefficientLimit (h T g Q F Z P J A B e : ℝ)
    (hh : 0<h) (hq : 0<Q) (he : h=2-e)
    (hg : g=2*T+B-2*A-4)
    (hj : Q*J=(2*T+B-e*A)*Q+T*F)
    (hs : 3*Z=T*P+4*h*T*F+4*h*g*Q-4*T^2)
    (hz : 3*Z-T*P+4*T*T=0) :
    J=4+h*A := by
  apply mul_left_cancel₀ (show 4*h*Q≠0 by positivity)
  linear_combination hz - hs + 4*h*hj - 4*h*Q*hg - 4*h*Q*A*he

end Letac.LimitSystem

namespace Letac.LimitSystem
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

-- The two polynomials in the last section of the paper.
noncomputable def obstructionPoly (h T G P Z J x : ℝ) : ℝ :=
  let D := P-3*G-4*T
  let E := 3*Z-T*P+4*T*T
  let m := 2*Z+D*(x-P+2*T+4*G)
  let w := -4*Z*J
  let M := -4*T*Z-T*G*D
  let R := (x+G-T)*w+T*(2*h*Z*(x+G+2*T-2)-m)-4*Z*(P-x-4*G)-3*M
  if E=0 then R else
    E*(2*(m+w)-2*h*Z*(x+G+2)*(x+G+2*T-2))+2*(4*T+4*G-P+x)*R

def divisor (G T P Z x : ℝ) : ℝ :=
  x^2+(2*T-P+5*G)*x+2*Z+4*G^2-G*P

noncomputable def remR (h T G P Z J : ℝ) : ℝ × ℝ :=
  let D := P-3*G-4*T
  let E := 3*Z-T*P+4*T*T
  let m := 2*Z+D*(-P+2*T+4*G)
  let w := -4*Z*J
  let r := w*(G-T)+T*(2*h*Z*(G+2*T-2)-m)-4*Z*(P-4*G)+12*T*Z+3*T*G*D
  let s := w+T*(2*h*Z-D)+4*Z
  let a := E*(2*(m+w)-2*h*Z*(G+2)*(G+2*T-2))+2*(4*T+4*G-P)*r
  let b := E*(2*D-2*h*Z*(2*G+2*T))+2*(r+(4*T+4*G-P)*s)
  let c := -2*h*Z*E+2*s
  if E=0 then (r,s) else (a+c*(-2*Z-4*G*G+G*P), b+c*(P-2*T-5*G))

theorem exactDivision (h T G P Z J : ℝ) :
    ∃ c : ℝ, ∀ x : ℝ, obstructionPoly h T G P Z J x =
    (remR h T G P Z J).1+(remR h T G P Z J).2*x+c*divisor G T P Z x := by
  by_cases he : 3*Z-T*P+4*T*T=0
  · refine ⟨0,fun x => ?_⟩
    simp only [obstructionPoly,remR,if_pos he]
    ring
  · refine ⟨-2*h*Z*(3*Z-T*P+4*T*T)+2*(-4*Z*J+T*(2*h*Z-(P-3*G-4*T))+4*Z),fun x => ?_⟩
    simp only [obstructionPoly,remR,if_neg he,divisor]
    ring

theorem remCasts (h T G P Z J : ℤ) :
    remR h T G P Z J = (((remPair h T G P Z J).1:ℝ),((remPair h T G P Z J).2:ℝ)) := by
  by_cases he : 3*Z-T*P+4*T*T=0
  · have hf : 3*(Z:ℝ)-T*P+4*T*T=0 := by exact_mod_cast he
    simp only [remR,remPair,if_pos he,if_pos hf]
    push_cast
    rfl
  · have hf : 3*(Z:ℝ)-T*P+4*T*T≠0 := by exact_mod_cast he
    simp only [remR,remPair,if_neg he,if_neg hf]
    push_cast
    rfl

theorem remAffine (h T G P Z J : ℝ) :
    remR h T G P Z J =
      ((remR h T G P Z 0).1+((remR h T G P Z 1).1-(remR h T G P Z 0).1)*J,
       (remR h T G P Z 0).2+((remR h T G P Z 1).2-(remR h T G P Z 0).2)*J) := by
  by_cases he : 3*Z-T*P+4*T*T=0
  · simp only [remR,if_pos he]
    apply Prod.ext <;> dsimp only <;> ring
  · simp only [remR,if_neg he]
    apply Prod.ext <;> dsimp only <;> ring

theorem zeroCoeffs (u v c G T P Z : ℝ)
    (he : ∀ x : ℝ, u+v*x+c*divisor G T P Z x=0) :
    u=0 ∧ v=0 := by
  have ha := he 0
  have hb := he 1
  have hc := he (-1)
  unfold divisor at ha hb hc
  have hd : c=0 := by linarith
  rw [hd] at ha hb
  constructor <;> linarith

theorem zeroRemainder (h T G P Z J b : ℝ)
    (he : ∀ x : ℝ, obstructionPoly h T G P Z J x = b*divisor G T P Z x) :
    remR h T G P Z J=(0,0) := by
  obtain ⟨c,hc⟩ := exactDivision h T G P Z J
  apply Prod.ext
  all_goals
    have H := zeroCoeffs (remR h T G P Z J).1 (remR h T G P Z J).2 (c-b) G T P Z
      (fun x => by linear_combination he x - hc x)
  · exact H.1
  · exact H.2

theorem atInteger (h T G P Z J : ℤ)
    (he : remR h T G P Z J=(0,0)) : remPair h T G P Z J=(0,0) := by
  rw [remCasts] at he
  apply Prod.ext
  · have H : ((remPair h T G P Z J).1:ℝ)=0 := congrArg Prod.fst he
    exact_mod_cast H
  · have H : ((remPair h T G P Z J).2:ℝ)=0 := congrArg Prod.snd he
    exact_mod_cast H

theorem limitImpossible (h T G P Z : ℤ) (J : ℝ)
    (hh : h=1 ∨ h=2) (ht : T=1 ∨ T=2)
    (hg : 1≤G) (hl : 3*G+2*T-4*h*T≤P) (hu : P≤3*G+2*T)
    (hp : T*P≤6*h*(2-T)+6*(4-T)-2*T*T)
    (he : 4*(2*T-7)≤3*Z-T*P+4*T*T) (hf : 3*Z-T*P+4*T*T≤h*T)
    (hz : Z≠0) (hj : 0≤J)
    (hflat : 3*Z-T*P+4*T*T=0 → J=4+h ∨ J=4+2*h) :
    ¬ ∃ b : ℝ, ∀ x : ℝ, obstructionPoly h T G P Z J x=b*divisor G T P Z x := by
  rintro ⟨b,hb⟩
  have hr := zeroRemainder h T G P Z J b hb
  have H := finiteRange h T G P Z hh ht hg hl hu hp he hf
  unfold cert at H
  rw [if_neg (not_or.mpr ⟨hz,not_lt.mpr hf⟩)] at H
  by_cases hc : 3*Z-T*P+4*T*T=0
  · rw [if_pos hc, Bool.and_eq_true] at H
    rcases hflat hc with hJ|hJ
    · have hJ' : J=((4+h:ℤ):ℝ) := by push_cast; exact hJ
      rw [hJ'] at hr
      have ha := H.1
      rw [atInteger _ _ _ _ _ _ hr] at ha
      simp at ha
    · have hJ' : J=((4+2*h:ℤ):ℝ) := by push_cast; exact hJ
      rw [hJ'] at hr
      have ha := H.2
      rw [atInteger _ _ _ _ _ _ hr] at ha
      simp at ha
  · rw [if_neg hc] at H
    have H' := of_decide_eq_true H
    have h0 := remCasts h T G P Z 0
    have h1 := remCasts h T G P Z 1
    rw [Int.cast_zero] at h0
    rw [Int.cast_one] at h1
    rw [remAffine, h0, h1] at hr
    let x := remPair h T G P Z 0
    let y := remPair h T G P Z 1
    apply affineObstruction (x.1:ℝ) x.2 y.1 y.2 J hj
    · exact congrArg Prod.fst hr
    · exact congrArg Prod.snd hr
    · exact_mod_cast H'


-- An explicit form of eventual quadratic dominance.
theorem dominates (G T P Z u v : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, B < |x| → 2*|u+v*x| < divisor G T P Z x := by
  let m := 2*T-P+5*G
  let n := 2*Z+4*G^2-G*P
  refine ⟨1+2*|u|+2*|v|+|m|+|n|,fun x hx => ?_⟩
  have hx1 : 1 < |x| := by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg m,abs_nonneg n]
  have h0 := mul_lt_mul_of_pos_right hx (show 0 < |x| by linarith)
  rw [← sq, sq_abs, sq] at h0
  have h1 := mul_le_mul_of_nonneg_left hx1.le (abs_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left hx1.le (abs_nonneg n)
  have h3 := neg_le_abs (m*x)
  have h4 := neg_le_abs n
  have h5 := abs_add_le u (v*x)
  rw [abs_mul] at h3 h5
  have hd : divisor G T P Z x=x*x+m*x+n := by unfold divisor m n; ring
  rw [hd]
  linarith

theorem discreteApprox (G T P Z u v c : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, B < |x| → ∀ z : ℤ,
      u+v*x=(z-c)*divisor G T P Z x → |(z:ℝ)-c|<1/2 := by
  obtain ⟨B,hB⟩ := dominates G T P Z u v
  refine ⟨B,fun x hx z hz => ?_⟩
  have h := hB x hx
  have hd : 0<divisor G T P Z x := by linarith [abs_nonneg (u+v*x)]
  rw [hz,abs_mul,abs_of_pos hd] at h
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith

theorem uniqueApprox (z w : ℤ) (c : ℝ)
    (hz : |(z:ℝ)-c|<1/2) (hw : |(w:ℝ)-c|<1/2) : z=w := by
  obtain ⟨hz1,hz2⟩ := abs_lt.mp hz
  obtain ⟨hw1,hw2⟩ := abs_lt.mp hw
  have ha : z<w+1 := by exact_mod_cast (show (z:ℝ)<(w:ℝ)+1 by linarith)
  have hb : w<z+1 := by exact_mod_cast (show (w:ℝ)<(z:ℝ)+1 by linarith)
  omega

theorem discreteRemainder (G T P Z u v c : ℝ)
    (hill : ∀ B : ℝ, ∃ x : ℝ, B < |x| ∧ ∃ z : ℤ, u+v*x=(z-c)*divisor G T P Z x) :
    u=0 ∧ v=0 := by
  obtain ⟨B,hB⟩ := discreteApprox G T P Z u v c
  obtain ⟨x,hx,z,hz⟩ := hill B
  have he : (z:ℝ)-c=0 := by
    by_contra hn
    obtain ⟨A,hA⟩ := dominates G T P Z (u/(z-c)) (v/(z-c))
    obtain ⟨y,hy,w,hw⟩ := hill (max A B)
    obtain ⟨hy1,hy2⟩ := max_lt_iff.mp hy
    have H := uniqueApprox z w c (hB x hx z hz) (hB y hy2 w hw)
    subst w
    have HD : u/(z-c)+v/(z-c)*y=divisor G T P Z y := by
      field_simp
      linarith
    have h := hA y hy1
    rw [HD] at h
    linarith [le_abs_self (divisor G T P Z y),abs_nonneg (divisor G T P Z y)]
  obtain ⟨y,hy,w,hw⟩ := hill |x|
  have H := uniqueApprox z w c (hB x hx z hz) (hB y (lt_trans hx hy) w hw)
  subst w
  rw [he,zero_mul] at hz hw
  have hne : x-y≠0 := sub_ne_zero.mpr (fun h => (ne_of_lt hy) (congrArg abs h))
  have hv : v=0 := by
    apply mul_right_cancel₀ hne
    linear_combination hz-hw
  rw [hv] at hz
  exact ⟨by linarith,hv⟩

theorem unboundedDivisibilityImpossible (h T G P Z : ℤ) (J : ℝ)
    (hh : h=1 ∨ h=2) (ht : T=1 ∨ T=2)
    (hg : 1≤G) (hl : 3*G+2*T-4*h*T≤P) (hu : P≤3*G+2*T)
    (hp : T*P≤6*h*(2-T)+6*(4-T)-2*T*T)
    (he : 4*(2*T-7)≤3*Z-T*P+4*T*T) (hf : 3*Z-T*P+4*T*T≤h*T)
    (hz : Z≠0) (hj : 0≤J)
    (hflat : 3*Z-T*P+4*T*T=0 → J=4+h ∨ J=4+2*h)
    (K : ℝ) (hK : K≠0) :
    ¬ ∀ B : ℝ, ∃ x : ℝ, B < |x| ∧ ∃ z : ℤ,
      K*obstructionPoly h T G P Z J x=z*divisor G T P Z x := by
  intro hi
  obtain ⟨c,hc⟩ := exactDivision h T G P Z J
  let r := remR h T G P Z J
  have hr := discreteRemainder G T P Z (K*r.1) (K*r.2) (K*c) (by
    intro B
    obtain ⟨x,hx,z,hz'⟩ := hi B
    refine ⟨x,hx,z,?_⟩
    rw [hc x] at hz'
    unfold r
    linear_combination hz')
  have h1 := (mul_eq_zero.mp hr.1).resolve_left hK
  have h2 := (mul_eq_zero.mp hr.2).resolve_left hK
  apply limitImpossible h T G P Z J hh ht hg hl hu hp he hf hz hj hflat
  refine ⟨c,fun x => ?_⟩
  unfold r at h1 h2
  rw [hc x,h1,h2]
  ring

end Letac.LimitSystem
#print axioms Letac.LimitSystem.finiteSweep
#print axioms Letac.LimitSystem.scaleCollapse
#print axioms Letac.LimitSystem.normOffset
#print axioms Letac.LimitSystem.shiftRemainder
#print axioms Letac.LimitSystem.nextOrder
#print axioms Letac.LimitSystem.congruence
#print axioms Letac.LimitSystem.recoverM
#print axioms Letac.LimitSystem.scalarOffset
#print axioms Letac.LimitSystem.bounds
#print axioms Letac.LimitSystem.affineObstruction
#print axioms Letac.LimitSystem.rowSign
#print axioms Letac.LimitSystem.finiteRange
#print axioms Letac.LimitSystem.reducedScalar
#print axioms Letac.LimitSystem.quotientIdentity
#print axioms Letac.LimitSystem.projectionLimit
#print axioms Letac.LimitSystem.coefficientLimit
#print axioms Letac.LimitSystem.exactDivision
#print axioms Letac.LimitSystem.remCasts
#print axioms Letac.LimitSystem.remAffine
#print axioms Letac.LimitSystem.zeroCoeffs
#print axioms Letac.LimitSystem.zeroRemainder
#print axioms Letac.LimitSystem.atInteger
#print axioms Letac.LimitSystem.limitImpossible
#print axioms Letac.LimitSystem.dominates
#print axioms Letac.LimitSystem.discreteApprox
#print axioms Letac.LimitSystem.uniqueApprox
#print axioms Letac.LimitSystem.discreteRemainder
#print axioms Letac.LimitSystem.unboundedDivisibilityImpossible
