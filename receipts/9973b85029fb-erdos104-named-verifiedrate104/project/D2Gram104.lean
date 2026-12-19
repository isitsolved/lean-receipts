import C4Pencil104
import D1Scalar104

/-! D2 partner detection by a 3-by-3 Gram polynomial.
The center need not have bounded valuation. -/
namespace Erdos104C4.FourEdge
open UnitCircleNetwork Erdos104.OrderDet Finset UnitCircleNetwork.Chords UnitCircleNetwork.T4
noncomputable section
open scoped Classical

variable {K F : Type} [Field K] [Field F] {v : Filtration K} {q t : ℝ}

def det (a b c d e f : K) :=
  a*b*c+d*e*f+d*e*f-a*d*d-b*e*e-c*f*f

def entry (x y : Pt K) := 8-Triad.disc x y
def gram (x y z : Pt K) :=
  det (entry x x) (entry y y) (entry z z) (entry y z) (entry z x) (entry x y)

def split (x y : Pt K) := x.1*y.2+x.2*y.1

theorem van (x y z : Pt K) :
    det (split x x) (split y y) (split z z) (split y z) (split z x) (split x y) = 0 := by
  unfold det split
  ring

theorem witness [CharZero K] {x y : Pt K} (d : Triad.disc x y ≠ 0) :
    ∃ z, gram x y z ≠ 0 := by
  refine ⟨(2*x.1-y.1,2*x.2-y.2),?_⟩
  let z : Pt K := (2*x.1-y.1,2*x.2-y.2)
  have same (t : Pt K) : entry t t = 8 := by simp [entry,Triad.disc]
  have fy : entry y z = 8-4*Triad.disc x y := by simp only [entry,Triad.disc,z];ring
  have fx : entry z x = 8-Triad.disc x y := by simp only [entry,Triad.disc,z];ring
  change gram x y z ≠ 0
  rw [show gram x y z = -8*(Triad.disc x y)^3 by
    rw [gram,same,same,same,fy,fx,entry,det]; ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ d)

theorem gram_map (ev : K →+* F) (x y z : Pt K) :
    ev (gram x y z) = gram (ev x.1,ev x.2) (ev y.1,ev y.2) (ev z.1,ev z.2) := by
  simp only [gram,det,entry,Triad.disc,map_add,map_sub,map_mul,map_ofNat]

theorem planeSub {d : ℕ} {f g : Pt F → F} (h : Plane d f) (j : Plane d g) :
    Plane d (fun x => f x-g x) := by
  have a := h.add (show Plane d (fun x => (-1:F)*g x) by
    simpa only [Nat.zero_add] using (Plane.const (-1:F)).mul j)
  simpa only [neg_one_mul,sub_eq_add_neg] using a

theorem planeEntry {x y : Pt F → Pt F}
    (xa : Plane 1 (fun a => (x a).1)) (xb : Plane 1 (fun a => (x a).2))
    (ya : Plane 1 (fun a => (y a).1)) (yb : Plane 1 (fun a => (y a).2)) :
    Plane 2 (fun a => entry (x a) (y a)) :=
  planeSub (Plane.const _).step.step ((planeSub xa ya).mul (planeSub xb yb))

theorem gramPlane (x y : Pt F) : Plane 6 (fun z => gram x y z) := by
  have c (t : Pt F) : Plane 1 (fun _ : Pt F => t.1) := (Plane.const _).step
  have d (t : Pt F) : Plane 1 (fun _ : Pt F => t.2) := (Plane.const _).step
  have a := planeEntry (x:=fun _ => x) (y:=fun _ => x) (c x) (d x) (c x) (d x)
  have b := planeEntry (x:=fun _ => y) (y:=fun _ => y) (c y) (d y) (c y) (d y)
  have e := planeEntry (F:=F) (x:=id) (y:=id) Plane.x Plane.y Plane.x Plane.y
  have f := planeEntry (x:=fun _ => y) (y:=id) (c y) (d y) Plane.x Plane.y
  have g := planeEntry (x:=id) (y:=fun _ => x) Plane.x Plane.y (c x) (d x)
  have h := planeEntry (x:=fun _ => x) (y:=fun _ => y) (c x) (d x) (c y) (d y)
  have w := (f.mul g).mul h
  exact planeSub (planeSub (planeSub ((((a.mul b).mul e).add w).add w)
    ((a.mul f).mul f)) ((b.mul g).mul g)) ((e.mul h).mul h)

private theorem plus {x y a b : K} (m : approx v q t x y) (n : approx v q t a b) :
    approx v q t (x+a) (y+b) :=
  ⟨v.add m.1 n.1,v.add m.2.1 n.2.1,by rw [add_sub_add_comm];exact v.add m.2.2 n.2.2⟩

private theorem minus {x y a b : K} (m : approx v q t x y) (n : approx v q t a b) :
    approx v q t (x-a) (y-b) :=
  ⟨sub_high m.1 n.1,sub_high m.2.1 n.2.1,by
    rw [show x-a-(y-b)=x-y-(a-b) by ring];exact sub_high m.2.2 n.2.2⟩

theorem detNear {a b c d e f a' b' c' d' e' f' : K}
    (A : approx v q t a a') (B : approx v q t b b')
    (C : approx v q t c c') (D : approx v q t d d')
    (E : approx v q t e e') (F₀ : approx v q t f f') :
    approx v q (t+t+t) (det a b c d e f) (det a' b' c' d' e' f') := by
  have w := (D.mul E).mul F₀
  exact minus (minus (minus (plus (plus ((A.mul B).mul C) w) w)
    ((A.mul D).mul D)) ((B.mul E).mul E)) ((C.mul F₀).mul F₀)

theorem entryNear {x y c : Pt K} (ht : 0 < t)
    (hx : fine v (-t) x) (hy : fine v (-t) y)
    (ax : v.high (2*(1000*t)) (Triad.disc x c - 4))
    (ay : v.high (2*(1000*t)) (Triad.disc y c - 4)) :
    approx v (2*(1000*t)) (-(2*t)) (entry x y) (split (x-c) (y-c)) := by
  have low : v.high (-(2*t)) (entry x y) := by
    have h : v.high 0 8 := by simpa using nat_high v 8
    exact sub_high (v.down (by linarith) h) (v.down (by linarith)
      (v.mul (sub_high hx.1 hy.1) (sub_high hx.2 hy.2)))
  have close : v.high (2*(1000*t)+ -(2*t)) (entry x y - split (x-c) (y-c)) := by
    rw [show entry x y - split (x-c) (y-c) =
        -((Triad.disc x c-4)+(Triad.disc y c-4)) by
      simp only [entry,split,Triad.disc,Prod.fst_sub,Prod.snd_sub];ring]
    exact v.down (by linarith) (v.neg (v.add ax ay))
  exact ⟨low, by
    simpa using sub_high low
      (v.down (show -(2*t) ≤ 2*(1000*t)+ -(2*t) by linarith) close), close⟩

theorem gramHigh {x y z c : Pt K} (ht : 0 < t)
    (hx : fine v (-t) x) (hy : fine v (-t) y) (hz : fine v (-t) z)
    (ax : v.high (2*(1000*t)) (Triad.disc x c - 4))
    (ay : v.high (2*(1000*t)) (Triad.disc y c - 4))
    (az : v.high (2*(1000*t)) (Triad.disc z c - 4)) :
    v.high (1000*t) (gram x y z) := by
  have h := (detNear (entryNear ht hx hx ax ax) (entryNear ht hy hy ay ay)
    (entryNear ht hz hz az az) (entryNear ht hy hz ay az)
    (entryNear ht hz hx az ax) (entryNear ht hx hy ax ay)).2.2
  rw [van,sub_zero] at h
  exact v.down (by linarith) h

variable {P : Type*} {S : Finset P} {V : P → LocalOrder K} {B : ℝ}
theorem entryCost {x y : Pt K} (h : cap S V B x) (k : cap S V B y) :
    Toll S V (4*B) (entry x y) := by
  have h8 (p) : (V p).filter.high 0 8 := by simpa using nat_high (V p).filter 8
  rw [show 4*B=0+(B+B+(B+B)) by ring]
  exact (Toll.constant V 8 h8).sub ((h.left.sub k.left).mul (h.right.sub k.right))

theorem gramCost {x y z : Pt K} (h : cap S V B x) (k : cap S V B y)
    (l : cap S V B z) : Toll S V (72*B) (gram x y z) := by
  have a := entryCost h h
  have b := entryCost k k
  have c := entryCost l l
  have d := entryCost k l
  have e := entryCost l h
  have f := entryCost h k
  have w := (d.mul e).mul f
  have t := ((((((a.mul b).mul c).add w).add w).sub
    ((a.mul d).mul d)).sub ((b.mul e).mul e)).sub ((c.mul f).mul f)
  convert t using 1
  · ring
  · rfl

end
end Erdos104C4.FourEdge
