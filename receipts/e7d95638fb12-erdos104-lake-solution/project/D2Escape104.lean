import D2Switch104
import C4Cusp104

/-! D2 first-order tilt. No choice of a common analytic branch. -/

namespace Erdos104C4.FourEdge
open Erdos104.OrderDet Cusp
noncomputable section
variable {K : Type} [Field K] {v : LocalOrder K} {θ : ℝ}
    {p q r c : Jet K}

def pos (v : LocalOrder K) (θ : ℝ) (t : Jet K) :=
  high v (-θ) t.x ∧ high v (-θ) t.y

def light (v : LocalOrder K) (θ : ℝ) (t : Jet K) :=
  high v (-θ) t.dx ∧ high v (-θ) t.dy

def dv (q r : Jet K) :=
  (q.dx-r.dx)*(q.y-r.y)+(q.x-r.x)*(q.dy-r.dy)

def piece (q c : Jet K) := q.dx + (q.x-c.x)^2*q.dy

theorem lock (s : Spoke q c) :
    piece q c = c.dx + (q.x-c.x)^2*c.dy := by
  unfold piece
  linear_combination (q.x-c.x)*s.first - (q.dx-c.dx)*s.base

theorem strand (s : Spoke q c) (t : Spoke r c) :
    piece q c - piece r c = ((q.x-c.x)^2-(r.x-c.x)^2)*c.dy := by
  rw [lock s,lock t]; ring

theorem flux (s : Spoke q c) (t : Spoke r c) :
    (q.y-r.y)*(q.x-c.x)*(r.x-c.x) = -(q.x-r.x) := by
  linear_combination (r.x-c.x)*s.base - (q.x-c.x)*t.base

theorem twin (s : Spoke q c) (t : Spoke r c) :
    ((q.x-c.x)+(r.x-c.x))^2 =
    -(((q.x-r.x)*(q.y-r.y)-4)*(q.x-c.x)*(r.x-c.x)) := by
  linear_combination (q.x-r.x)*(flux s t)

theorem motion (s : Spoke q c) (t : Spoke r c) :
    dv q r = -((q.y-r.y)*((q.x-c.x)+(r.x-c.x))*
      ((q.x-c.x)*q.dy-(r.x-c.x)*r.dy-(q.x-r.x)*c.dy)) := by
  unfold dv
  have z := strand s t
  unfold piece at z
  linear_combination (q.y-r.y)*z + (q.dy-r.dy)*(flux s t)

theorem force {x y : K} {a b : ℝ}
    (h : high v a (x*y)) (n : ¬ high v b x) :
    high v (a-b) y := by
  apply Erdos104C3.ofOrder_iff.mp
  exact (Erdos104C3.ofOrder_iff.mpr h).project
    (fun t => n (Erdos104C3.ofOrder_iff.mp t))

theorem forceRight {x y : K} {a b : ℝ}
    (h : high v a (x*y)) (n : ¬ high v b y) :
    high v (a-b) x := force (by rwa [mul_comm]) n

theorem half {x : K} {a : ℝ} (h : high v (a+a) (x^2)) : high v a x := by
  rw [pow_two] at h
  exact Erdos104C3.ofOrder_iff.mp (Erdos104C3.ofOrder_iff.mpr h).square

theorem apart {x y : K} (ht : 0 < θ)
    (cons : Erdos104C3.constants v) (l : high v (2000*θ) (x*y-4))
    (a : high v (-θ) x) : ¬ high v (2*θ) y := by
  intro u
  have e := diff (v.filter.down (show θ ≤ -θ+2*θ by linarith) (v.filter.mul a u))
    (v.filter.down (show θ ≤ 2000*θ by linarith) l)
  rw [sub_sub_cancel] at e
  have w : (4:K) ≠ 0 ∧ v.ord 4=0 := by simpa using cons 4 0 (by decide)
  have g : θ ≤ (v.ord 4 : ℝ) := Or.resolve_left e w.1
  rw [w.2,Int.cast_zero] at g
  exact not_lt_of_ge g ht

theorem center {x y z u w a : K}
    (b : high v (-θ) x) (d : high v (-θ) y)
    (s : (x-z)*(u-a)=1) (t : (y-z)*(w-a)=1)
    (split : ¬high v (2*θ) (u-w)) (ht : 0 < θ) :
    high v (-(2*θ)) z := by
  have l : high v 0 (1:K) := Or.inr (by rw [v.one,Int.cast_zero])
  have loc {x u : K} (b : high v (-θ) x) (s : (x-z)*(u-a)=1)
      (r : ¬high v (2*θ) (u-a)) : high v (-(2*θ)) z := by
    have e := forceRight (show high v 0 ((x-z)*(u-a)) by rw [s]; exact l) r
    simpa using diff (v.filter.down (show -(2*θ) ≤ -θ by linarith) b)
      (v.filter.down (show -(2*θ) ≤ 0-2*θ by linarith) e)
  by_cases h : high v (2*θ) (u-a)
  · exact loc d t (fun k => split (by simpa using diff h k))
  exact loc b s h

theorem jumping (ht : 0 < θ) (cons : Erdos104C3.constants v)
    (s : Spoke q c) (t : Spoke r c)
    (aq : pos v θ q) (ar : pos v θ r)
    (l : high v (2000*θ) ((q.x-r.x)*(q.y-r.y)-4)) :
    pos v (2*θ) c ∧ high v (998*θ) ((q.x-c.x)+(r.x-c.x)) := by
  have x := diff aq.1 ar.1
  have y := diff aq.2 ar.2
  have cx := center aq.1 ar.1 s.base t.base (apart ht cons l x) ht
  have cy : high v (-(2*θ)) c.y := by
    refine center (u:=q.x) (w:=r.x) (a:=c.x) aq.2 ar.2 ?_ ?_ ?_ ht
    · rw [mul_comm]; exact s.base
    · rw [mul_comm]; exact t.base
    · exact apart ht cons (by rw [mul_comm (q.y-r.y)]; exact l) y
  refine ⟨⟨cx,cy⟩,half ?_⟩
  rw [twin s t]
  have b : - (2*θ) ≤ -θ := by linarith
  exact v.filter.down (by linarith) (v.filter.neg (v.filter.mul
    (v.filter.mul l (diff (v.filter.down b aq.1) cx))
    (diff (v.filter.down b ar.1) cx)))

theorem fast (ht : 0 < θ) (s : Spoke q c) (t : Spoke r c)
    (aq : pos v θ q) (ar : pos v θ r) (ac : pos v (2*θ) c)
    (bq : light v θ q) (br : light v θ r)
    (near : high v (998*θ) ((q.x-c.x)+(r.x-c.x)))
    (live : ¬ high v (2*θ) (dv q r)) :
    ¬high v (-(990*θ)) c.dy := by
  intro d
  apply live
  rw [motion s t]
  have b : -(2*θ) ≤ -θ := by linarith
  have x := diff (v.filter.down b aq.1) ac.1
  have y := diff (v.filter.down b ar.1) ac.1
  have z := diff (v.filter.mul x bq.2) (v.filter.mul y br.2)
  have c₁ := v.filter.mul (diff aq.1 ar.1) d
  have e := diff (v.filter.down (show -θ+ -(990*θ) ≤ -(2*θ)+ -θ by linarith) z) c₁
  exact v.filter.down (by linarith) (v.filter.neg
    (v.filter.mul (v.filter.mul (diff aq.2 ar.2) near) e))

theorem pay {t z : ℝ} (ap : high v (-t) (p.x-c.x)) (bt : light v z p)
    (h : 0 ≤ t) : high v (-t+ -t+ -z) (piece p c) := by
  unfold piece
  rw [pow_two]
  exact v.filter.add (v.filter.down (by linarith) bt.1)
    (v.filter.mul (v.filter.mul ap ap) bt.2)

theorem adjacent (ht : 0 < θ) (s : Spoke p c) (t : Spoke q c)
    (ap : pos v θ p) (aq : pos v θ q) (ac : pos v (2*θ) c)
    (i : high v (400*θ) ((p.x-c.x)-(q.x-c.x))) :
    both v 0 θ p q := by
  rw [sub_sub_sub_cancel_right] at i
  have b : -(2*θ) ≤ -θ := by linarith
  refine ⟨v.filter.down (by linarith) i,?_⟩
  rw [s.change t]
  exact v.filter.down (by linarith) (v.filter.neg (v.filter.mul
    (v.filter.mul i (diff (v.filter.down b ap.2) ac.2))
    (diff (v.filter.down b aq.2) ac.2)))

theorem escape (ht : 0 < θ) (cons : Erdos104C3.constants v)
    (s : Spoke p c) (t : Spoke q c) (u : Spoke r c)
    (aq : pos v θ q) (ar : pos v θ r) (bq : light v θ q) (br : light v θ r)
    (l : high v (2000*θ) ((q.x-r.x)*(q.y-r.y)-4))
    (live : ¬ high v (2*θ) (dv q r))
    (ap : pos v θ p) (bp : light v (100*θ) p) :
    both v 0 θ p q ∨ both v 0 θ p r := by
  obtain ⟨ac,J⟩ := jumping ht cons t u aq ar l
  have n := fast ht t u aq ar ac bq br J live
  have b : -(2*θ) ≤ -θ := by linarith
  have y := pay (diff (v.filter.down b ap.1) ac.1) bp (by linarith)
  have z := pay (diff (v.filter.down b aq.1) ac.1) bq (by linarith)
  have d := diff y (v.filter.down
    (show -(2*θ)+ -(2*θ)+ -(100*θ) ≤ -(2*θ)+ -(2*θ)+ -θ by linarith) z)
  rw [strand s t,sq_sub_sq] at d
  have g := forceRight d n
  by_cases h : high v (400*θ) ((p.x-c.x) - (q.x-c.x))
  · exact .inl (adjacent ht s t ap aq ac h)
  have o : high v (400*θ) ((p.x-c.x)+(q.x-c.x)) := v.filter.down (by linarith) (forceRight g h)
  exact .inr (adjacent ht s u ap ar ac (by
    have w := diff o (v.filter.down (show 400*θ ≤ 998*θ by linarith) J)
    rw [show p.x-c.x-(r.x-c.x) = (p.x-c.x+(q.x-c.x))-((q.x-c.x)+(r.x-c.x)) by ring]
    exact w))

end
end Erdos104C4.FourEdge
