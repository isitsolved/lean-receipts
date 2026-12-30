import RLargeRec
import Mathlib.Tactic.LinearCombination

namespace BinaryHan.Scalar
noncomputable section

private theorem odd_eq {s a d x p M R : ℝ} {o : Point}
    (hd : 0 < d) (hm : 0 < M) (ho : 0 < o.w)
    (e : o = oddPoint s a d x p M R) :
    o.w*o.x = a-x-s*p+(2-o.w)*(R/M) ∧
    (2-o.w)*M*((R/M)^2+d) = x^2+d := by
  have hT : 0 < R^2+d*M^2 := by positivity
  have eq : o.w * (R^2+d*M^2) = 2*(R^2+d*M^2)-M*(x^2+d) := by
    rw [e]
    dsimp [oddPoint, mass]
    field_simp
  have hp : 0 < 2*(R^2+d*M^2)-M*(x^2+d) := eq ▸ mul_pos ho hT
  have hv : (2-o.w) * (R^2+d*M^2) = M*(x^2+d) := by linarith
  constructor
  · have h : o.x * (2*(R^2+d*M^2)-M*(x^2+d)) =
        (a-x-s*p)*(R^2+d*M^2)+(x^2+d)*R := by
      rw [e]
      dsimp [oddPoint, mass]
      exact div_mul_cancel₀ _ hp.ne'
    rw [← eq] at h
    field_simp
    apply mul_right_cancel₀ hT.ne'
    linear_combination M*h - R*hv
  · apply mul_left_cancel₀ hm.ne'
    field_simp
    linear_combination hv

private theorem local_eq {s a d : ℝ} {u v r e o : Point}
    (hd : 0 < d) (hr : 0 < r.w) (he : 0 < e.w) (ho : 0 < o.w)
    (h : (e,o) = advance s a d u v r) :
    e.w*e.x = a+u.x-s*(2-u.w)+(2-e.w)*r.x ∧
    (2-e.w)*r.w*(r.x^2+d) = -(s^2*u.w*(2-u.w)) ∧
    o.w*o.x = a-u.x-s*v.w+(2-o.w)*e.x ∧
    (2-o.w)*e.w*(e.x^2+d) = u.x^2+d := by
  let k := jump s d u.w r.w r.x
  let R := a+u.x-s*(2-u.w)-k*r.x
  have ew : e.w = 2+k := congrArg (fun z : Point × Point => z.1.w) h
  have ex : e.x = R/(2+k) := congrArg (fun z : Point × Point => z.1.x) h
  have oh : o = oddPoint s a d u.x v.w (2+k) R := congrArg Prod.snd h
  have hm : 0 < 2+k := ew ▸ he
  refine ⟨?_, ?_, ?_⟩
  · rw [ex, ew, mul_div_cancel₀ _ hm.ne']
    dsimp [R]
    ring
  · have hD : 0 < r.w*(r.x^2+d) := by positivity
    have ek : k * (r.w*(r.x^2+d)) = s^2*u.w*(2-u.w) := div_mul_cancel₀ _ hD.ne'
    rw [ew]
    linear_combination -ek
  · rw [ex, ew]
    exact odd_eq hd hm ho oh

structure Start (c s : ℝ) (i j : Point) : Prop where
  firstV : (2-i.w)*(((6-c)/4)^2+(c-1)) = -1
  firstU : i.w*(1-(-i.x/s)) = c+(-1-(6-c)/4)-(2-i.w)*(1+(6-c)/4)
  thirdU : j.w*(1-(-j.x/s)) = c+(1+(6-c)/4-i.w)-(2-j.w)*(1+(-i.x/s))
  thirdV : (2-j.w)*i.w*((-i.x/s)^2+(c-1)) = ((6-c)/4)^2+(c-1)

theorem toLaws {s a d c : ℝ} {i j : Point}
    (hs : 0 < s) (ha : a = s*(c-1)) (hd : 0 < d) (hd' : d = s*a)
    (hi : Start c s i j) (hp : ∀ n, 2 ≤ n → 0 < (orbit s a d i j n).w) :
    ∃ w b, Laws c w b := by
  let z := orbit s a d i j
  let w := fun n => (z n).w
  let b := fun n => if n = 1 then (6-c)/4 else -(z n).x/s
  have hb (n : ℕ) (hn : 2 ≤ n) : b n = -(z n).x/s := if_neg (show n ≠ 1 by omega)
  have e2 : z 2 = i := atTwo _ _ _ _ _
  have e3 : z 3 = j := atThree _ _ _ _ _
  have first : b 1 = (6-c)/4 := if_pos rfl
  have step (n : ℕ) (hn : 2 ≤ n) := local_eq (s:=s) (a:=a) (u:=z n)
    (v:=z (n+1)) (r:=z (2*n-1)) (e:=z (2*n)) (o:=z (2*n+1))
    hd (hp _ (by omega)) (hp _ (by omega)) (hp _ (by omega)) (pair s a d i j n hn)
  refine ⟨w,b,first,hp,?_,?_,?_,?_,?_,?_⟩
  · rw [first]
    dsimp only [w]
    rw [e2]
    exact hi.firstV
  · rw [first,hb 2 (by omega)]
    dsimp only [w]
    rw [e2]
    exact hi.firstU
  · intro n hn
    rw [hb _ (by omega),hb _ hn,hb _ (by omega)]
    dsimp only [w]
    have h := (step n hn).1
    rw [ha] at h
    field_simp
    linear_combination h
  · intro n hn
    rw [hb _ (by omega)]
    dsimp only [w]
    have h := (step n hn).2.1
    rw [hd',ha] at h
    field_simp
    linear_combination h
  · intro n hn
    by_cases h1 : n = 1
    · subst n
      norm_num
      rw [first,hb 3 (by omega),hb 2 (by omega)]
      dsimp only [w]
      rw [e2,e3]
      exact hi.thirdU
    have h2 : 2 ≤ n := by omega
    rw [hb _ (by omega),hb _ h2,hb _ (by omega)]
    dsimp only [w]
    have h := (step n h2).2.2.1
    rw [ha] at h
    field_simp
    linear_combination h
  · intro n hn
    by_cases h1 : n = 1
    · subst n
      norm_num
      rw [first,hb 2 (by omega)]
      dsimp only [w]
      rw [e2,e3]
      exact hi.thirdV
    have h2 : 2 ≤ n := by omega
    rw [hb _ (by omega),hb _ h2]
    dsimp only [w]
    have h := (step n h2).2.2.2
    rw [hd',ha] at h
    field_simp
    linear_combination h

end
end BinaryHan.Scalar
