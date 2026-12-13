import C3Symbol104
import C3Radius104

/-! The cleared expression admits a universal degree loss, even in an
arbitrary real gauge. A deep constant root immediately pays its own fee. -/
namespace Erdos104C3

variable {R : Type*} [CommRing R] {g : Gauge R}
    {a θ t u A B D : ℝ} {p : Point R} {x y z : Data R}

structure Light (g : Gauge R) (a θ : ℝ) (x : Data R) : Prop where
  q₁ : g.high (a-θ) x.1.1
  q₂ : g.high (-a-θ) x.1.2
  r₁ : g.high (a-θ) x.2.1.1
  r₂ : g.high (-a-θ) x.2.1.2

theorem Light.norm (l : Light g a θ x) : g.high (-2*θ) (chord x) :=
  ((l.q₁.sub l.r₁).mul (l.q₂.sub l.r₂)).down (by linarith)

namespace Expr

abbrev Budget (g : Gauge R) (u : ℝ) := Bound g (RingHom.id R) u

def Cheap (g : Gauge R) (u a t : ℝ) (p : Mark R) :=
  Budget g u (t+a) p.1 ∧ Budget g u (t-a) p.2

theorem cheapLine {e : Expr R}
    (l : Light g a θ x) (n : g.high (A-2*θ) (chord x))
    (r : Budget g u (A-2*θ) e) {d : R} (k : g.high t d) :
    Cheap g u a (t+A-3*θ) (line x d e) := by
  have h := l.q₁.add l.r₁
  have j := l.q₂.add l.r₂
  constructor
  · have b : Budget g u ((A-2*θ)+(a-θ))
        (.mul (.atom (x.1.1-x.2.1.1)) e) :=
      (Bound.mul (.atom (l.q₁.sub l.r₁)) r).down (by linarith)
    exact (Bound.mul (.atom k) (.add (.atom (n.mul h)) b)).down (by linarith)
  · have b : Budget g u ((A-2*θ)+(-a-θ))
        (.mul (.atom (x.1.2-x.2.1.2)) e) :=
      (Bound.mul (.atom (l.q₂.sub l.r₂)) r).down (by linarith)
    exact (Bound.mul (.atom k) (.sub (.atom (n.mul j)) b)).down (by linarith)

theorem Cheap.weaken {e : Mark R} (h : Cheap g u a t e) (k : A ≤ t) :
    Cheap g u a A e :=
  ⟨h.1.down (by linarith),h.2.down (by linarith)⟩

theorem Cheap.gapBound {e f : Mark R} (h : Cheap g u a t e) (k : Cheap g u a t f) :
    Budget g u (2*t) (gap e f) :=
  (Bound.mul (.sub h.1 k.1) (.sub h.2 k.2)).down (by linarith)

theorem cheapValue {e f l : Mark R} {s : R}
    (p : Cheap g u a t e) (q : Cheap g u a t f) (r : Cheap g u a t l) (w : g.high t s) :
    Budget g u (6*t) (value s e f l) := by
  have area : Budget g u (2*t) (delta e f l) :=
    (Bound.sub (.mul (.sub p.2 q.2) (.sub p.1 r.1)) (.mul (.sub p.2 r.2) (.sub p.1 q.1))).down
      (by linarith)
  exact .add ((Bound.mul (.mul (p.gapBound q) (p.gapBound r)) (q.gapBound r)).down (by linarith))
    ((Bound.mul (.atom (w.mul w)) (.mul area area)).down (by linarith))

def token (x y z : Data R) (e f l : Expr R) :=
  value (2*(chord x*chord y*chord z))
    (line x (chord y*chord z) e)
    (line y (chord x*chord z) f)
    (line z (chord x*chord y) l)

theorem cheapToken [Nontrivial R] {e f l : Expr R}
    (hx : Light g a θ x) (hy : Light g a θ y) (hz : Light g a θ z)
    (nx : g.high (A-2*θ) (chord x)) (ny : g.high (B-2*θ) (chord y))
    (nz : g.high (D-2*θ) (chord z))
    (p : Budget g u (A-2*θ) e) (q : Budget g u (B-2*θ) f) (r : Budget g u (D-2*θ) l)
    (pos : 0 ≤ θ) :
    Budget g u (6*(A+B+D-7*θ)) (token x y z e f l) := by
  have two : g.high 0 2 := by simpa only [one_add_one_eq_two] using g.one.add g.one
  apply cheapValue (a:=a)
  · exact (cheapLine hx nx p (ny.mul nz)).weaken (by linarith)
  · exact (cheapLine hy ny q (nx.mul nz)).weaken (by linarith)
  · exact (cheapLine hz nz r (nx.mul ny)).weaken (by linarith)
  · exact (two.mul ((nx.mul ny).mul nz)).down (by linarith)

theorem cheapSymbol [Nontrivial R]
    (hx : Light g a θ x) (hy : Light g a θ y) (hz : Light g a θ z)
    (pos : 0 ≤ θ) :
    Budget g (-2*θ) (-(42*θ)) (symbol x y z) := by
  have m : (0:ℝ) - 2*θ = -2*θ := by ring
  have p {l : Data R} (k : Light g a θ l) : g.high (0-2*θ) (chord l) := by rw [m];exact k.norm
  have w := cheapToken (u:=-2*θ) hx hy hz (p hx) (p hy) (p hz)
    (e:=.fst) (f:=.snd) (l:=.trd) (by rw [m];exact .fst) (by rw [m];exact .snd)
    (by rw [m];exact .trd) pos
  exact w.down (by linarith)

theorem run_token (x y z : Data R) (p q r : R) :
    run (RingHom.id R) 0 0 0 (token x y z (.atom p) (.atom q) (.atom r)) =
      run (RingHom.id R) p q r (symbol x y z) := rfl

end Expr
variable {K : Type*} [Field K] {v : Gauge K} {i j l : Data K} {w : Point K}

structure Weight (v : Gauge K) (a θ A : ℝ) (w : Point K) (i : Data K) : Prop where
  light : Light v a θ i
  radial : radial w i
  low : v.high (A-2*θ) (chord i)
  fee : v.high (A-2*θ) (root i)

theorem weightOf (q : radial w i) (h : Light v a θ i) (pos : 0 ≤ θ) :
    Weight v a θ 0 w i := by
  have c := h.norm
  have two : v.high 0 2 := by simpa only [one_add_one_eq_two] using v.one.add v.one
  have four : v.high 0 4 := by
    simpa only [show (2:K)+2=4 by norm_num] using two.add two
  refine ⟨h,q,c.down (by linarith),Gauge.high.square ?_⟩
  rw [q.conic]
  exact (c.mul (c.sub (four.down (by linarith)))).down (by linarith)

theorem weightHigh (q : radial w i) (h : Light v a θ i) (pos : 0 < θ)
    (clean : v.clean) (deep : v.high (900*θ) (chord i))
    (fee : v.high A (root i)) (ha : 0 ≤ A) :
    Weight v a θ A w i := by
  have l : ¬v.high θ (chord i - 4) := by
    rw [sub_eq_add_neg]
    apply deep.off _ (by linarith)
    rw [Gauge.high,AbsoluteValue.map_neg,show (4:K) = 2*2 by norm_num,map_mul,clean.two,one_mul,
      ←Real.exp_zero,Real.exp_le_exp]
    linarith
  refine ⟨h,q,?_,fee.down (by linarith)⟩
  have r := fee.mul fee
  rw [q.conic,rad,mul_comm] at r
  exact (r.project l).down (by linarith)

theorem weightPrice (p : Weight v a θ A w i) (q : Weight v a θ B w j)
    (r : Weight v a θ D w l) (pos : 0 ≤ θ) (clean : v.clean) :
    v.high (6*(A+B+D-7*θ)) (raw i j l) := by
  have c := Expr.cheapToken (u:=0) p.light q.light r.light p.low q.low r.low
    (e:=.atom (-root i)) (f:=.atom (-root j)) (l:=.atom (-root l))
    (.atom p.fee.neg) (.atom q.fee.neg) (.atom r.fee.neg) pos
  have h := c.eval (v.zero _) (v.zero _) (v.zero _)
  have e : Expr.run (RingHom.id K) (-root i) (-root j) (-root l) (Expr.symbol i j l) =
      2^6 * raw i j l :=
    Expr.flipped (f:=RingHom.id K) (a:=i) (b:=j) (c:=l) p.radial q.radial r.radial
  rw [Expr.run_token,e,Gauge.high,map_mul,map_pow,clean.two,one_pow,one_mul] at h
  exact h

end Erdos104C3
