import OrderDet104
import Mathlib.Tactic.LinearCombination

/-! C2 by a normalized reciprocal Vandermonde determinant.
No differentiation of an implicit rational formula is needed.
The shift a is an arbitrary order offset; no uniformizer is required. -/

namespace Erdos104C4.Cusp
open Erdos104.OrderDet
noncomputable section
variable {K : Type} [Field K] {v : LocalOrder K} {a H θ : ℝ}
    {u w r : K}

abbrev val (v : LocalOrder K) (x : K) := ((v.ord x):ℝ)
abbrev high (v : LocalOrder K) := v.filter.high

theorem lower (v : LocalOrder K) (x : K) : high v (val v x) x := .inr le_rfl

theorem mul_val {x y : K} (v : LocalOrder K) (hx : x ≠ 0) (hy : y ≠ 0) :
    val v (x*y) = val v x + val v y := by simp only [val,v.mul hx hy,Int.cast_add]

theorem sub_val (v : LocalOrder K) (x y : K) :
    val v (x-y) = val v (y-x) := by
  rw [←neg_sub y x]; exact congrArg Int.cast (v.neg _)

theorem diff {x y : K} {l : ℝ} (a : high v l x) (b : high v l y) :
    high v l (x-y) := by
  rw [sub_eq_add_neg]
  exact v.filter.add a (v.filter.neg b)

theorem project {x y : K} {l : ℝ} (e : x ≠ 0) (b : high v l (x*y)) :
    high v (l-val v x) y := by
  by_cases h : y=0
  · exact Or.inl h
  refine Or.inr ?_
  have k : l ≤ val v (x*y) := Or.resolve_left b (mul_ne_zero e h)
  rw [mul_val v e h] at k
  exact sub_le_iff_le_add'.mpr k

structure Link (v : LocalOrder K) (a H θ : ℝ) (u w : K) : Prop where
  ne : u-w ≠ 0
  low : 2*H-a-θ ≤ val v (u-w)
  top : val v (u-w) < 2*H-a+θ

theorem Link.cut (p : Link v a H θ u w) : high v (2*H-a-θ) (u-w) := Or.inr p.low

theorem Link.rev (p : Link v a H θ u w) : Link v a H θ w u :=
  ⟨sub_ne_zero.mpr (sub_ne_zero.mp p.ne).symm,by rw [sub_val]; exact p.low,
    by rw [sub_val]; exact p.top⟩

structure Jump (v : LocalOrder K) (a H : ℝ) (u : K) : Prop where
  ne : u ≠ 0
  order : val v u = H-a

theorem Jump.cut (j : Jump v a H u) : high v (H-a) u := Or.inr j.order.ge

theorem Link.square (p : Link v a H θ u w) (i : Jump v a H u) (j : Jump v a H w) :
    high v (3*H-2*a-θ) (u^2-w^2) := by
  rw [sq_sub_sq,show 3*H-2*a-θ = (H-a)+(2*H-a-θ) by ring]
  exact v.filter.mul (v.filter.add i.cut j.cut) p.cut

theorem three (c : (3:K) ≠ 0) (c₀ : val v 3=0) (large : 10*θ < H)
    (j : Jump v a H u) (l : Jump v a H w)
    (p : Link v a H θ u w) (q : Link v a H θ u r)
    (ht : 0 < θ) : ¬ high v (3*H-2*a-9*θ) (u*w+u*r+w*r) := by
  intro t
  have u₁ := v.filter.mul j.cut p.cut
  have u₂ := v.filter.mul j.cut q.cut
  have u₃ := v.filter.mul l.cut q.cut
  have eq : 3*u*u = u*(u-w)+u*(u-r)+u*(u-w)+w*(u-r)+(u*w+u*r+w*r) := by ring
  have cost : high v (3*H-2*a-9*θ) (3*u*u) := by
    rw [eq]
    exact v.filter.add (v.filter.down (by linarith only [ht])
      (v.filter.add (v.filter.add (v.filter.add u₁ u₂) u₁) u₃)) t
  have price : 3*H-2*a-9*θ ≤ val v (3*u*u) :=
    Or.resolve_left cost (mul_ne_zero (mul_ne_zero c j.ne) j.ne)
  rw [mul_val v (mul_ne_zero c j.ne) j.ne,mul_val v c j.ne,c₀,j.order] at price
  linarith only [price,large,ht]

private def norm (α β u : K) := α+β*u^2+u^3

theorem determinant (c : (3:K) ≠ 0) (c₀ : val v 3=0) (large : 10*θ < H)
    (i : Jump v a H u) (j : Jump v a H w) (k : Jump v a H r)
    (p : Link v a H θ u w) (q : Link v a H θ u r) (s : Link v a H θ w r)
    (ht : 0 < θ) {α β : K}
    (hi : high v (6*H-3*a-5*θ) (norm α β u))
    (hj : high v (6*H-3*a-5*θ) (norm α β w))
    (hk : high v (6*H-3*a-5*θ) (norm α β r)) : False := by
  have eq :
      (norm α β u-norm α β w)*(u^2-r^2)-(norm α β u-norm α β r)*(u^2-w^2) =
        ((u-w)*(u-r)*(w-r))*(u*w+u*r+w*r) := by unfold norm; ring
  have t := diff (v.filter.mul (diff hi hj) (q.square i k))
    (v.filter.mul (diff hi hk) (p.square i j))
  rw [eq] at t
  have z := project (mul_ne_zero (mul_ne_zero p.ne q.ne) s.ne) t
  apply three c c₀ large i j p q ht
  refine v.filter.down ?_ z
  rw [mul_val v (mul_ne_zero p.ne q.ne) s.ne,mul_val v p.ne q.ne]
  linarith only [p.top,q.top,s.top]

structure Jet (K : Type) where
  x : K
  y : K
  dx : K
  dy : K
  ex : K
  ey : K

structure Spoke (b c : Jet K) : Prop where
  base : (b.x-c.x)*(b.y-c.y) = 1
  first : (b.dx-c.dx)*(b.y-c.y)+(b.x-c.x)*(b.dy-c.dy) = 0
  next : (b.ex-c.ex)*(b.y-c.y)+(b.dx-c.dx)*(b.dy-c.dy)+(b.x-c.x)*(b.ey-c.ey) = 0

structure Ordinary (v : LocalOrder K) (a θ : ℝ) (b : Jet K) : Prop where
  dx : high v (a-θ) b.dx
  ex : high v (a-θ) b.ex
  ey : high v (-a-θ) b.ey

variable {b c d e : Jet K}

theorem Spoke.linear (s : Spoke b c) :
    b.dy - c.dy = (b.y-c.y)^2 * (c.dx-b.dx) := by
  linear_combination (b.y-c.y)*s.first - (b.dy-c.dy)*s.base

theorem Spoke.quad (s : Spoke b c) :
    b.ey - c.ey + (b.y-c.y)^2*(b.ex-c.ex) = (b.y-c.y)^3*(b.dx-c.dx)^2 := by
  linear_combination (b.y-c.y)*s.next - (b.ey-c.ey)*s.base -
    (b.dx-c.dx)*(b.y-c.y)*s.linear

private theorem scaled (s : Spoke b c) {t : K} (ht : t*c.dx=1) :
    norm (t^2*c.ey) (t^2*c.ex) (b.y-c.y)
      = t^2 * (b.ey + (b.y-c.y)^2 * b.ex) -
        (b.y-c.y)^3 * ((t*b.dx)^2 - (t*b.dx+t*b.dx)) := by
  unfold norm
  linear_combination -(t^2)*s.quad +
    (b.y-c.y)^3 * (2*t*b.dx - (t*c.dx + 1)) * ht

private theorem near (s : Spoke b c) {t : K} (inv : t*c.dx=1)
    (large : 10*θ < H) (ht : 0 < θ)
    (ok : Ordinary v a θ b) (j : Jump v a H (b.y-c.y))
    (fast : high v (3*H-a-2*θ) t) :
    high v (6*H-3*a-5*θ) (norm (t^2*c.ey) (t^2*c.ex) (b.y-c.y)) := by
  rw [scaled s inv]
  have sq (x : K) (r : ℝ) (m : high v r x) : high v (r+r) (x^2) := by
    rw [pow_two]; exact v.filter.mul m m
  apply diff
  · have hi : high v (-a-θ) ((b.y-c.y)^2 * b.ex) :=
      v.filter.down (by linarith only [large,ht]) (v.filter.mul (sq _ _ j.cut) ok.ex)
    exact v.filter.down (by linarith) (v.filter.mul (sq _ _ fast) (v.filter.add ok.ey hi))
  · have h := v.filter.mul fast ok.dx
    have g := v.filter.down (show _ ≤ _ from le_add_of_nonneg_right
      (show (0:ℝ) ≤ 3*H-a-2*θ+(a-θ) by linarith only [large,ht])) (sq _ _ h)
    rw [pow_succ (b.y-c.y) 2]
    exact v.filter.down (by linarith only [ht])
      (v.filter.mul (v.filter.mul (sq _ _ j.cut) j.cut) (diff g (v.filter.add h h)))

theorem cusp (three_ne : (3:K) ≠ 0) (three_val : val v 3=0)
    (large : 10*θ < H) (ht : 0 < θ)
    (sp : Spoke b c) (tp : Spoke d c) (up : Spoke e c)
    (bo : Ordinary v a θ b) (do' : Ordinary v a θ d) (eo : Ordinary v a θ e)
    (i : Jump v a H (b.y-c.y)) (j : Jump v a H (d.y-c.y)) (k : Jump v a H (e.y-c.y))
    (p : Link v a H θ (b.y-c.y) (d.y-c.y)) (q : Link v a H θ (b.y-c.y) (e.y-c.y))
    (r : Link v a H θ (d.y-c.y) (e.y-c.y)) :
    high v (-a+θ) (b.dy-d.dy) := by
  have slope : high v (a-3*H+2*θ) c.dx := by
    by_contra bad
    have nz : c.dx ≠ 0 := fun z => bad (.inl z)
    have loose : val v c.dx < a-3*H+2*θ := lt_of_not_ge (fun z => bad (.inr z))
    have fast : high v (3*H-a-2*θ) c.dx⁻¹ := by
      refine .inr ?_
      rw [v.inv nz,Int.cast_neg]
      change _ ≤ -val v c.dx
      linarith only [loose]
    exact determinant three_ne three_val large i j k p q r ht
      (near sp (inv_mul_cancel₀ nz) large ht bo i fast)
      (near tp (inv_mul_cancel₀ nz) large ht do' j fast)
      (near up (inv_mul_cancel₀ nz) large ht eo k fast)
  rw [show b.dy-d.dy = ((b.y-c.y)^2-(d.y-c.y)^2)*c.dx -
      ((b.y-c.y)^2*b.dx - (d.y-c.y)^2*d.dx) by linear_combination sp.linear - tp.linear]
  have h {u z : K} (j : Jump v a H u) (x : high v (a-θ) z) : high v (-a+θ) (u^2*z) := by
    rw [pow_two]
    exact v.filter.down (by linarith only [large,ht]) (v.filter.mul (v.filter.mul j.cut j.cut) x)
  exact diff (v.filter.down (by linarith) (v.filter.mul (p.square i j) slope))
    (diff (h i bo.dx) (h j do'.dx))

def same (v : LocalOrder K) (a h : ℝ) (b d : Jet K) :=
  high v (a-h) (b.x-d.x) ∧ high v (-a+h) (b.y-d.y)

def both (v : LocalOrder K) (a θ : ℝ) (b d : Jet K) :=
  high v (a+θ) (b.x-d.x) ∧ high v (-a+θ) (b.y-d.y)

theorem Spoke.xnz (s : Spoke b c) : b.x-c.x ≠ 0 :=
  left_ne_zero_of_mul (s.base.trans_ne one_ne_zero)
theorem Spoke.ynz (s : Spoke b c) : b.y-c.y ≠ 0 :=
  right_ne_zero_of_mul (s.base.trans_ne one_ne_zero)
theorem Spoke.balance (s : Spoke b c) (v : LocalOrder K) :
    val v (b.x-c.x) + val v (b.y-c.y) = 0 := by
  rw [←mul_val v s.xnz s.ynz,s.base,val,v.one,Int.cast_zero]

theorem Spoke.change (s : Spoke b c) (t : Spoke d c) :
    b.y-d.y = - ((b.x-d.x) * (b.y-c.y) * (d.y-c.y)) := by
  linear_combination (d.y-c.y)*s.base - (b.y-c.y)*t.base

theorem Spoke.exact (s : Spoke b c) (t : Spoke d c) (v : LocalOrder K)
    (h : b.x-d.x ≠ 0) : val v (b.y-d.y) =
      val v (b.x-d.x) + val v (b.y-c.y) + val v (d.y-c.y) := by
  rw [s.change t]
  change ((v.ord _):ℝ) = _
  rw [v.neg]
  exact (mul_val v (mul_ne_zero h s.ynz) t.ynz).trans (by rw [mul_val v h s.ynz])

theorem Spoke.jump (s : Spoke b c) (t : Spoke d c)
    (hb : high v (a-θ) b.x) (hd : high v (a-θ) d.x)
    {h : ℝ} (ht : θ < h) (eq : val v (b.y-c.y) = h-a) :
    Jump v a h (d.y-c.y) := by
  have r : val v (b.x-c.x) = a-h := by linarith only [s.balance v,eq]
  have dx := diff hd hb
  have m : a-h ≤ val v (d.x-c.x) := by
    have z := v.filter.add (v.filter.down (show a-h ≤ a-θ by linarith only [ht]) dx)
      (show high v (a-h) (b.x-c.x) from .inr r.ge)
    rw [sub_add_sub_cancel] at z
    exact Or.resolve_left z t.xnz
  have n : val v (d.x-c.x) ≤ a-h := by
    by_contra! n
    let x := min (a-θ) (val v (d.x-c.x))
    have g : a-h < x := lt_min (by linarith only [ht]) n
    have z := v.filter.add (v.filter.down (min_le_left _ _) (diff hb hd))
      (v.filter.down (min_le_right _ _) (lower v (d.x-c.x)))
    rw [sub_add_sub_cancel] at z
    have p : x ≤ val v (b.x-c.x) := Or.resolve_left z s.xnz
    linarith only [r,p,g]
  exact ⟨t.ynz,by linarith only [m,n,t.balance v]⟩

theorem origin {h : ℝ} (lh : h = 1000*θ) (ht : 0 < θ)
    (s : Spoke b c) (t : Spoke d c) (hb : high v (a-θ) b.x) (hd : high v (a-θ) d.x)
    (p : same v a h b d) (no : ¬both v a θ b d) :
    ∃ H, h-θ ≤ 2*H ∧ Jump v a H (b.y-c.y) ∧ Jump v a H (d.y-c.y) := by
  have n : ¬ high v (a+θ) (b.x-d.x) := fun k =>
    no ⟨k,v.filter.down (by linarith only [ht,lh]) p.2⟩
  have nz : b.x-d.x ≠ 0 := fun e => n (.inl e)
  have x : val v (b.x-d.x) < a+θ := lt_of_not_ge (fun h => n (.inr h))
  have yn : b.y-d.y ≠ 0 := by
    rw [s.change t]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero nz s.ynz) t.ynz)
  have y : -a+h ≤ val v (b.y-d.y) := Or.resolve_left p.2 yn
  rw [s.exact t v nz] at y
  rcases le_total (val v (d.y-c.y)) (val v (b.y-c.y)) with i | i
  · let H := val v (b.y-c.y)+a
    have l : h-θ ≤ 2*H := by dsimp [H]; linarith
    have g : val v (b.y-c.y)=H-a := by dsimp [H];ring
    exact ⟨H,l,⟨s.ynz,g⟩,s.jump t hb hd (by linarith only [l,lh,ht]) g⟩
  · let H := val v (d.y-c.y)+a
    have l : h-θ ≤ 2*H := by dsimp [H]; linarith
    have g : val v (d.y-c.y)=H-a := by dsimp [H];ring
    exact ⟨H,l,t.jump s hd hb (by linarith only [l,lh,ht]) g,⟨t.ynz,g⟩⟩

theorem from_jumps {h : ℝ} (lh : h = 1000*θ) (ht : 0 < θ)
    (s : Spoke b c) (t : Spoke d c) (hb : high v (a-θ) b.x) (hd : high v (a-θ) d.x)
    (l : h - θ ≤ 2*H) (i : Jump v a H (b.y-c.y)) (j : Jump v a H (d.y-c.y)) :
    same v a (h/2) b d ∧ (both v a θ b d ∨ Link v a H θ (b.y-c.y) (d.y-c.y)) := by
  have x := diff hb hd
  have y : high v (2*H-a-θ) (b.y-d.y) := by
    rw [s.change t]
    exact v.filter.neg (v.filter.down (by linarith)
      (v.filter.mul (v.filter.mul x i.cut) j.cut))
  refine ⟨⟨v.filter.down (by linarith only [lh,ht]) x,
    v.filter.down (by linarith only [l,lh,ht]) y⟩,?_⟩
  by_cases z : high v (a+θ) (b.x-d.x)
  · exact .inl ⟨z,v.filter.down (by linarith only [lh,ht,l]) y⟩
  have nz : b.x-d.x ≠ 0 := fun q => z (.inl q)
  have yn : b.y-d.y ≠ 0 := by
    rw [s.change t]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero nz s.ynz) t.ynz)
  have p : val v (b.x-d.x) < a+θ := lt_of_not_ge (fun k => z (.inr k))
  right
  constructor
  · rwa [sub_sub_sub_cancel_right]
  · rw [sub_sub_sub_cancel_right]
    exact Or.resolve_left y yn
  · rw [sub_sub_sub_cancel_right,s.exact t v nz,i.order,j.order]
    linarith only [p]

/-- Single Taylor column: the order-one direction need not be integrable
along with any of the other columns. Acceleration means coefficient of s².
If the third first-coordinate pole is short, all three vertices lie in one
half-depth class even when the third velocity is unbounded. -/
theorem classify (three_ne : (3:K) ≠ 0) (three_val : val v 3=0)
    {h : ℝ} (lh : h = 1000*θ) (ht : 0 < θ)
    (sp : Spoke b c) (tp : Spoke d c) (up : Spoke e c)
    (hb : high v (a-θ) b.x) (hd : high v (a-θ) d.x) (he : high v (a-θ) e.x)
    (bo : Ordinary v a θ b) (do' : Ordinary v a θ d)
    (same₀ : same v a h b d) :
    both v a θ b d ∨
      (same v a (h/2) b d ∧ same v a (h/2) b e ∧ same v a (h/2) d e ∧
        (both v a θ b e ∨ both v a θ d e ∨ ¬ Ordinary v a θ e ∨
         high v (-a+θ) (b.dy-d.dy))) := by
  by_cases no : both v a θ b d
  · exact .inl no
  obtain ⟨H,l,i,j⟩ := origin lh ht sp tp hb hd same₀ no
  have large : 10*θ < H := by linarith only [lh,l,ht]
  have k := sp.jump up hb he (by linarith only [large,ht]) i.order
  obtain ⟨f,p⟩ := from_jumps lh ht sp tp hb hd l i j
  obtain ⟨g,q⟩ := from_jumps lh ht sp up hb he l i k
  obtain ⟨z,r⟩ := from_jumps lh ht tp up hd he l j k
  refine .inr ⟨f,g,z,?_⟩
  rcases q with hq|q
  · exact .inl hq
  rcases r with hr|r
  · exact .inr (.inl hr)
  by_cases eo : Ordinary v a θ e
  · exact .inr (.inr (.inr
      (cusp three_ne three_val large ht sp tp up bo do' eo i j k (p.resolve_left no) q r)))
  exact .inr (.inr (.inl eo))

end
end Erdos104C4.Cusp
