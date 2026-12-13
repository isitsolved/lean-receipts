import G3Width104

/-! Finite K1 diameter obstruction.  The first-coordinate differences
may vary over a narrow valuation interval about an arbitrary center. -/

namespace Erdos104.K1
open Erdos104.Sampling Erdos104.OrderDet
noncomputable section
variable {K : Type} [Field K] {v : LocalOrder K}

theorem away_mul {x y : K} {a b : ℝ}
    (hx : ¬ v.inside a x) (hy : ¬ v.inside b y) : ¬ v.inside (a+b) (x*y) := by
  have ex : x ≠ 0 := fun h => hx (Or.inl h)
  have ey : y ≠ 0 := fun h => hy (Or.inl h)
  have ux : (v.ord x:ℝ) ≤ a := le_of_not_gt fun h => hx (Or.inr h)
  have uy : (v.ord y:ℝ) ≤ b := le_of_not_gt fun h => hy (Or.inr h)
  intro h
  have g := h.resolve_left (mul_ne_zero ex ey)
  rw [v.mul ex ey,Int.cast_add] at g
  exact g.not_ge (add_le_add ux uy)

theorem scale {x y : K} {a b : ℝ}
    (hx : v.inside a x) (hy : v.filter.high b y) : v.inside (a+b) (x*y) := by
  rcases eq_or_ne x 0 with e|e
  · exact Or.inl (by rw [e,zero_mul])
  rcases eq_or_ne y 0 with f|f
  · exact Or.inl (by rw [f,mul_zero])
  right
  rw [v.mul e f,Int.cast_add]
  exact add_lt_add_of_lt_of_le (hx.resolve_left e) (hy.resolve_left f)

private theorem alt (x u y w a b c d : K) :
    (((x-a)*(u-b)-4)*((x-c)*(y-a)*(y-c)) -
     ((x-c)*(u-d)-4)*((x-a)*(y-a)*(y-c))) -
    (((y-a)*(w-b)-4)*((x-a)*(x-c)*(y-c)) -
     ((y-c)*(w-d)-4)*((x-a)*(x-c)*(y-a))) =
      (2*2*(x-y)*(a-c)) * (x+y-a-c) := by
  ring

/-- First-coordinate difference bounded below by l, and a true
near-diameter at depth H. -/
def near (v : LocalOrder K) (l H : ℝ) (p q : K × K) :=
  v.filter.high l (p.1-q.1) ∧ v.inside H ((p.1-q.1)*(p.2-q.2)-4)

theorem block {l H t s : ℝ} {p q r u : K × K}
    (two : ¬v.inside 0 2) (budget : 2*t+s ≤ H+3*l)
    (a : near v l H p r) (b : near v l H p u)
    (c : near v l H q r) (d : near v l H q u)
    (x : ¬v.inside t (p.1-q.1)) (y : ¬v.inside t (r.1-u.1)) :
    v.inside s (p.1+q.1-r.1-u.1) := by
  have e := inside_sub
    (inside_sub (scale a.2 (v.filter.mul (v.filter.mul b.1 c.1) d.1))
      (scale b.2 (v.filter.mul (v.filter.mul a.1 c.1) d.1)))
    (inside_sub (scale c.2 (v.filter.mul (v.filter.mul a.1 b.1) d.1))
      (scale d.2 (v.filter.mul (v.filter.mul a.1 b.1) c.1)))
  rw [alt] at e
  by_contra z
  exact away_mul (away_mul (away_mul (away_mul two two) x) y) z
    (inside_mono (by linarith only [budget]) e)

def Grid {X Y : Type} (E : X → Y → Prop) (i j k : X) (a b c : Y) :=
  (E i a ∧ E i b ∧ E i c) ∧ (E j a ∧ E j b ∧ E j c) ∧ (E k a ∧ E k b ∧ E k c)

def Repeat {X : Type} (R : X → X → Prop) (i j k : X) := R i j ∨ R i k ∨ R j k

def Forbidden {X Y : Type} (E : X → Y → Prop) (R : X → X → Prop) (S : Y → Y → Prop) :=
  ∀ i j k a b c, Grid E i j k a b c → Repeat R i j k ∨ Repeat S a b c

theorem no_grid {X Y : Type} (p : X → K × K) (q : Y → K × K)
    {E : X → Y → Prop} {l H t s : ℝ}
    (two : ¬v.inside 0 2) (budget : 2*t+s ≤ H+3*l)
    (data : ∀ i a, E i a → near v l H (p i) (q a) ∧ ¬v.inside s ((p i).1-(q a).1)) :
    Forbidden E (fun i j => v.inside t ((p i).1-(p j).1))
      (fun a b => v.inside t ((q a).1-(q b).1)) := by
  rintro i j k a b c ⟨⟨ia,ib,ic⟩,⟨ja,jb,jc⟩,⟨ka,kb,kc⟩⟩
  by_contra h
  unfold Repeat at h
  push Not at h
  obtain ⟨⟨ij,ik,jk⟩,⟨ab,ac,bc⟩⟩ := h
  have m := block two budget (data i a ia).1 (data i b ib).1
    (data j a ja).1 (data j b jb).1 ij ab
  have n := block two budget (data i a ia).1 (data i c ic).1
    (data k a ka).1 (data k c kc).1 ik ac
  have r := block two budget (data j b jb).1 (data j c jc).1
    (data k b kb).1 (data k c kc).1 jk bc
  have g := inside_sub (inside_add m n) r
  have t' := away_mul two (data i a ia).2
  rw [zero_add] at t'
  apply t'
  convert g using 1
  ring

/-- Unscaled coordinate chart for a window of value b. Shrinking the
resolution permits a small tolerance r in the cross values. -/
theorem band {X Y : Type} (p : X → K × K) (q : Y → K × K)
    {E : X → Y → Prop} {b r t h : ℝ}
    (two : ¬v.inside 0 2) (budget : t + 2*r ≤ h)
    (data : ∀ i a, E i a →
      v.filter.high (b-r) ((p i).1-(q a).1) ∧ ¬v.inside (b+r) ((p i).1-(q a).1) ∧
      v.inside (2*h) (((p i).1-(q a).1)*((p i).2-(q a).2)-4)) :
    Forbidden E (fun i j => v.inside (b+t) ((p i).1-(p j).1))
      (fun a a' => v.inside (b+t) ((q a).1-(q a').1)) := by
  apply no_grid p q (l:=b-r) (H:=2*h) (s:=b+r) two (by linarith only [budget])
  intro i a e
  obtain ⟨x,y,z⟩ := data i a e
  exact ⟨⟨x,z⟩,y⟩

end
end Erdos104.K1
