import C3Transfer104

/-! Controlled elimination of one square root at a time. -/
namespace Erdos104C3
noncomputable section
open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]

namespace Gauge

variable {g : Gauge S} {u v w h : ℝ} {a b c d : S}

/-- Approximation up to h digits beyond budget u. -/
structure Near (g : Gauge S) (h u : ℝ) (a b : S) : Prop where
  left : g.high u a
  right : g.high u b
  close : g.high (h+u) (a-b)

omit [Nontrivial S] in
theorem Near.refl (h : ℝ) (e : g.high u a) : Near g h u a a :=
  ⟨e,e,by rw [sub_self];exact g.zero _⟩

omit [Nontrivial S] in
theorem Near.down (x : Near g h u a b) (le : v ≤ u) : Near g h v a b :=
  ⟨x.left.down le,x.right.down le,x.close.down (by linarith)⟩

omit [Nontrivial S] in
theorem Near.trans (x : Near g h u a b) (y : Near g h u b c) : Near g h u a c :=
  ⟨x.left,y.right,by simpa using x.close.add y.close⟩

omit [Nontrivial S] in
theorem Near.symm (x : Near g h u a b) : Near g h u b a :=
  ⟨x.right,x.left,by rw [←neg_sub];exact x.close.neg⟩

omit [Nontrivial S] in
theorem Near.add (x : Near g h u a b) (y : Near g h u c d) : Near g h u (a+c) (b+d) :=
  ⟨x.left.add y.left,x.right.add y.right,by rw [add_sub_add_comm]; exact x.close.add y.close⟩

omit [Nontrivial S] in
theorem Near.sub (x : Near g h u a b) (y : Near g h u c d) : Near g h u (a-c) (b-d) :=
  ⟨x.left.sub y.left,x.right.sub y.right,by rw [sub_sub_sub_comm]; exact x.close.sub y.close⟩

omit [Nontrivial S] in
theorem Near.mul (x : Near g h u a b) (y : Near g h v c d) : Near g h (u+v) (a*c) (b*d) := by
  refine ⟨x.left.mul y.left,x.right.mul y.right,?_⟩
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  exact ((x.close.mul y.left).down (by linarith)).add ((x.right.mul y.close).down (by linarith))

omit [Nontrivial S] in
theorem Near.value (x : Near g h u a b) (hb : Real.exp (-(h+u)) < g.v b) :
    g.v a = g.v b := by
  have i : g.v a ≤ max (g.v (a-b)) (g.v b) := by simpa using g.ultra (a-b) b
  have j : g.v b ≤ max (g.v a) (g.v (a-b)) := by simpa using g.sub a (a-b)
  have k : g.v (a-b) < g.v b := lt_of_le_of_lt x.close hb
  exact le_antisymm (i.trans (max_le k.le le_rfl)) ((le_max_iff.mp j).resolve_right k.not_ge)

end Gauge

inductive Expr (R : Type*) where
  | atom : R → Expr R
  | fst | snd | trd
  | add : Expr R → Expr R → Expr R
  | sub : Expr R → Expr R → Expr R
  | mul : Expr R → Expr R → Expr R

namespace Expr

def run (φ : R →+* S) (x y z : S) : Expr R → S
  | .atom r => φ r
  | .fst => x
  | .snd => y
  | .trd => z
  | .add a b => run φ x y z a + run φ x y z b
  | .sub a b => run φ x y z a - run φ x y z b
  | .mul a b => run φ x y z a * run φ x y z b

def pair (d : R) : Expr R → Expr R × Expr R
  | .atom r => (.atom r,.atom 0)
  | .fst => (.atom 0,.atom 1)
  | .snd => (.fst,.atom 0)
  | .trd => (.snd,.atom 0)
  | .add a b => let u := pair d a; let v := pair d b
                (.add u.1 v.1,.add u.2 v.2)
  | .sub a b => let u := pair d a; let v := pair d b
                (.sub u.1 v.1,.sub u.2 v.2)
  | .mul a b => let u := pair d a; let v := pair d b
                (.add (.mul u.1 v.1) (.mul (.atom d) (.mul u.2 v.2)),
                 .add (.mul u.1 v.2) (.mul u.2 v.1))

def cut (d : R) (e : Expr R) :=
  let p := pair d e
  sub (mul p.1 p.1) (mul (.atom d) (mul p.2 p.2))

inductive Bound (g : Gauge S) (φ : R →+* S) (u : ℝ) : ℝ → Expr R → Prop where
  | atom {t : ℝ} {r : R} : g.high t (φ r) → Bound g φ u t (.atom r)
  | fst : Bound g φ u u .fst
  | snd : Bound g φ u u .snd
  | trd : Bound g φ u u .trd
  | add {t x y} : Bound g φ u t x → Bound g φ u t y → Bound g φ u t (.add x y)
  | sub {t x y} : Bound g φ u t x → Bound g φ u t y → Bound g φ u t (.sub x y)
  | mul {t w x y} : Bound g φ u t x → Bound g φ u w y → Bound g φ u (t+w) (.mul x y)
  | down {t w x} : Bound g φ u t x → w ≤ t → Bound g φ u w x

variable {g : Gauge S} {φ : R →+* S} {u t h : ℝ} {x y z : S} {d : R} {e : Expr R}

omit [Nontrivial S] in
theorem bound_zero (g : Gauge S) (φ : R →+* S) (u t : ℝ) :
    Bound g φ u t (.atom 0) := .atom (by rw [map_zero]; exact g.zero _)

theorem Bound.split (w : Bound g φ u t e) (hd : g.high (u+u) (φ d)) :
    Bound g φ u t (pair d e).1 ∧ Bound g φ u (t-u) (pair d e).2 := by
  induction w with
  | atom h => exact ⟨.atom h,bound_zero ..⟩
  | fst => exact ⟨bound_zero ..,.atom (by rw [sub_self,map_one];exact g.one)⟩
  | snd => exact ⟨.fst,bound_zero ..⟩
  | trd => exact ⟨.snd,bound_zero ..⟩
  | add _ _ p q => exact ⟨.add p.1 q.1,.add p.2 q.2⟩
  | sub _ _ p q => exact ⟨.sub p.1 q.1,.sub p.2 q.2⟩
  | mul _ _ p q =>
    exact ⟨.add (.mul p.1 q.1) (((Bound.atom hd).mul (p.2.mul q.2)).down (by linarith)),
      .add ((p.1.mul q.2).down (by linarith)) ((p.2.mul q.1).down (by linarith))⟩
  | down _ h p => exact ⟨p.1.down h,p.2.down (by linarith)⟩

theorem Bound.cut (w : Bound g φ u t e) (hd : g.high (u+u) (φ d)) :
    Bound g φ u (t+t) (cut d e) := by
  obtain ⟨p,q⟩ := w.split hd
  exact (p.mul p).sub (((Bound.atom hd).mul (q.mul q)).down (by linarith))

omit [Nontrivial S] in
theorem Bound.eval (w : Bound g φ u t e)
    (a : g.high u x) (b : g.high u y) (c : g.high u z) :
    g.high t (run φ x y z e) := by
  induction w with
  | atom h => exact h
  | fst => exact a
  | snd => exact b
  | trd => exact c
  | add _ _ p q => exact p.add q
  | sub _ _ p q => exact p.sub q
  | mul _ _ p q => exact p.mul q
  | down _ h p => exact p.down h

structure Root (g : Gauge S) (φ : R →+* S) (u h : ℝ) (x : S) (d : R) : Prop where
  bound : g.high u x
  approx : g.Near h (u+u) (x*x) (φ d)

omit [Nontrivial S] in
theorem Root.neg (r : Root g φ u h x d) : Root g φ u h (-x) d :=
  ⟨r.bound.neg,by rw [neg_mul_neg];exact r.approx⟩

theorem Bound.step (w : Bound g φ u t e) (r : Root g φ u h x d)
    (b : g.high u y) (c : g.high u z) {s} (m : g.high u s) :
    g.Near h t (run φ x y z e)
      (run φ y z s (pair d e).1 + x * run φ y z s (pair d e).2) := by
  have a := r.bound
  induction w with
  | atom t => simp only [run,pair,map_zero,mul_zero,add_zero];exact .refl h t
  | fst => simp only [run,pair,map_zero,map_one,mul_one,zero_add];exact .refl h a
  | snd => simp only [run,pair,map_zero,mul_zero,add_zero];exact .refl h b
  | trd => simp only [run,pair,map_zero,mul_zero,add_zero];exact .refl h c
  | add _ _ p q =>
    simp only [run,pair,mul_add]
    rw [add_add_add_comm]
    exact p.add q
  | sub _ _ p q =>
    simp only [run,pair,mul_sub]
    rw [sub_add_sub_comm]
    exact p.sub q
  | @mul t v e f l n p q =>
    obtain ⟨al,bl⟩ := l.split r.approx.right
    obtain ⟨ar,br⟩ := n.split r.approx.right
    let A := run φ y z s (pair d e).1
    let B := run φ y z s (pair d e).2
    let C := run φ y z s (pair d f).1
    let D := run φ y z s (pair d f).2
    refine (p.mul q).trans ?_
    change g.Near h _ ((A+x*B)*(C+x*D))
      (A*C+φ d*(B*D)+x*(A*D+B*C))
    rw [show (A+x*B)*(C+x*D) = A*C+(x*x)*(B*D)+x*(A*D+B*C) by ring]
    have i := al.eval b c m
    have j := ar.eval b c m
    have k := bl.eval b c m
    have l := br.eval b c m
    refine ((Gauge.Near.refl h (i.mul j)).add
      ((r.approx.mul (.refl h (k.mul l))).down (by linarith))).add (.refl h ?_)
    exact (a.mul (((i.mul l).down (show t+v-u ≤ _ by linarith)).add
      ((k.mul j).down (by linarith)))).down (by linarith)
  | down _ le p => exact p.down le

theorem Bound.prod (w : Bound g φ u t e) (r : Root g φ u h x d)
    (b : g.high u y) (c : g.high u z) {s} (m : g.high u s) :
    g.Near h (t+t) (run φ x y z e * run φ (-x) y z e) (run φ y z s (Expr.cut d e)) := by
  obtain ⟨p,q⟩ := w.split r.approx.right
  have i := p.eval b c m
  have j := q.eval b c m
  let A := run φ y z s (pair d e).1
  let B := run φ y z s (pair d e).2
  refine ((w.step r b c m).mul (w.step r.neg b c m)).trans ?_
  change g.Near h _ ((A+x*B)*(A+ -x*B)) (A*A-φ d*(B*B))
  rw [show (A+x*B)*(A+ -x*B)=A*A-x*x*(B*B) by ring]
  exact (Gauge.Near.refl h (i.mul i)).sub
    ((r.approx.mul (.refl h (j.mul j))).down (by linarith))

def norm (a b c : R) (e : Expr R) :=
  run (RingHom.id R) 0 0 0 (cut c (Expr.cut b (Expr.cut a e)))

def sg (x : S) (i : Bool) := if i then x else -x

omit [Nontrivial S] in
theorem run_norm (φ : R →+* S) (a b c : R) (e : Expr R) :
    φ (norm a b c e) = run φ 0 0 0 (cut c (Expr.cut b (Expr.cut a e))) := by
  unfold norm
  generalize cut c (Expr.cut b (Expr.cut a e)) = f
  induction f <;> simp_all [run]

omit [Nontrivial S] in
theorem Root.sg (r : Root g φ u h x d) (i : Bool) :
    Root g φ u h (Expr.sg x i) d := by
  cases i
  · exact r.neg
  · exact r

def runSigns (φ : R →+* S) (x y z : S) (e : Expr R) (i : Sign) :=
  run φ (sg x i.2.2) (sg y i.2.1) (sg z i.1) e

theorem Bound.total {a b c : R} (w : Bound g φ u t e) (r : Root g φ u h x a)
    (s : Root g φ u h y b) (m : Root g φ u h z c) :
    g.Near h (8*t) (∏ i, runSigns φ x y z e i) (φ (norm a b c e)) := by
  have a0 := g.zero u
  have k := w.cut r.approx.right
  have m0 := k.cut s.approx.right
  have q (j : Bool) : g.Near h ((t+t)+(t+t))
      ((run φ x y (sg z j) e * run φ (-x) y (sg z j) e) *
        (run φ x (-y) (sg z j) e * run φ (-x) (-y) (sg z j) e))
      (run φ (sg z j) 0 0 (Expr.cut b (Expr.cut a e))) := by
    have u := (m.sg j).bound
    exact ((w.prod r s.bound u a0).mul (w.prod r s.neg.bound u a0)).trans (k.prod s u a0 a0)
  have h₀ := (q true).mul (q false)
  have h₁ := m0.prod m a0 a0 a0
  rw [show 8*t=((t+t)+(t+t))+((t+t)+(t+t)) by ring,run_norm]
  simp only [Sign,Fintype.prod_prod_type,Fintype.prod_bool,runSigns]
  exact h₀.trans h₁

end Expr
end
end Erdos104C3
