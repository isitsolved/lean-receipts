import C3Packet104
import C3Fraction104

/-! Odd, arbitrarily precise outer approximants over a rational function field. -/
namespace Erdos104C3
open Polynomial
noncomputable section
namespace Gauge

variable {F : Type*} [Field F] {v : Gauge F} {σ : F →+* F} {D x : F} {l δ : ℝ}

theorem high.divExact {y : F} {a b : ℝ} (h : v.high a y) (q : v.v x = Real.exp (-b)) :
    v.high (a-b) (y/x) := by
  rw [high,map_div₀,q,neg_sub,←neg_sub_neg,Real.exp_sub]
  exact div_le_div_of_nonneg_right h (Real.exp_pos _).le

structure Start (v : Gauge F) (σ : F →+* F) (D x : F) (l δ : ℝ) : Prop where
  size : v.v x = Real.exp (-l)
  odd : σ x = -x
  appr : v.high (l+l+δ) (x*x-D)

theorem Start.step (h : Start v σ D x l δ) (unit : v.v 2 = 1) (even : σ D = D)
    (p : 0 < δ) : Start v σ D ((x+D/x)/2) l (δ+δ) := by
  have hx : x ≠ 0 := v.v.pos_iff.mp (h.size.symm ▸ Real.exp_pos _)
  have ht : (2 : F) ≠ 0 := v.v.pos_iff.mp (unit.symm ▸ zero_lt_one)
  have t : v.v (2*x) = Real.exp (-l) := by rw [map_mul,unit,h.size,one_mul]
  have q : v.high (δ+l) ((x+D/x)/2-x) := by
    rw [show (x+D/x)/2-x=-(x*x-D)/(2*x) by field_simp;ring]
    exact (h.appr.neg.divExact t).down (by linarith)
  refine ⟨?_,?_,?_⟩
  · have e : v.high l x := h.size.le
    have a : v.Near δ l ((x+D/x)/2) x :=
      ⟨e.of_sub (by rw [←neg_sub]; exact q.neg.down (by linarith)),e,q⟩
    exact (a.value (by rw [h.size,Real.exp_lt_exp];linarith)).trans h.size
  · rw [map_div₀,map_add,map_div₀,h.odd,even,map_ofNat,div_neg,←neg_add,neg_div]
  · rw [show (x+D/x)/2*((x+D/x)/2)-D=(x*x-D)/(2*x)*((x*x-D)/(2*x)) by field_simp;ring]
    exact ((h.appr.divExact t).mul (h.appr.divExact t)).down (by linarith)

theorem Start.refineTo (h : Start v σ D x l δ) (unit : v.v 2 = 1) (even : σ D = D)
    (p : 0 < δ) (H : ℝ) : ∃ y, Start v σ D y l H := by
  have aux (n : ℕ) : ∃ y, Start v σ D y l ((n+1:ℝ)*δ) := by
    induction n with
    | zero => exact ⟨x,by simpa⟩
    | succ n ih =>
      obtain ⟨y,q⟩ := ih
      have r := q.step unit even (by positivity)
      refine ⟨_,r.size,r.odd,r.appr.down ?_⟩
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
  obtain ⟨y,q⟩ := aux n
  exact ⟨y,q.size,q.odd,q.appr.down (by linarith [(div_lt_iff₀ p).mp hn])⟩

end Gauge

namespace Expr

variable {R S : Type*} [CommRing R] [CommRing S] {g : Gauge R} {v : Gauge S}
    {φ : R →+* S} {u t : ℝ} {e : Expr R}

theorem Bound.change (b : Bound g (RingHom.id R) u t e)
    (h : ∀ p, v.v (φ p) ≤ g.v p) : Bound v φ u t e := by
  induction b with
  | atom a => exact .atom ((h _).trans a)
  | fst => exact .fst
  | snd => exact .snd
  | trd => exact .trd
  | add _ _ p q => exact .add p q
  | sub _ _ p q => exact .sub p q
  | mul _ _ p q => exact .mul p q
  | down _ k p => exact .down p k

inductive Mirror (R : Type*) [CommRing R] : Expr R[X] → Prop where
  | atom {p : R[X]} : p.comp (-X) = p → Mirror R (.atom p)
  | fst : Mirror R .fst
  | snd : Mirror R .snd
  | trd : Mirror R .trd
  | add {a b} : Mirror R a → Mirror R b → Mirror R (.add a b)
  | sub {a b} : Mirror R a → Mirror R b → Mirror R (.sub a b)
  | mul {a b} : Mirror R a → Mirror R b → Mirror R (.mul a b)

theorem Mirror.equal {e : Expr R[X]} (hr : Mirror R e) {φ : R[X] →+* S}
    {σ : S →+* S} (iso : ∀ r, v.v (σ r) = v.v r)
    (on : ∀ p, σ (φ p) = φ (p.comp (-X))) {x y z : S}
    (hx : σ x = -x) (hy : σ y = -y) (hz : σ z = -z) (i : Sign) :
    v.v (runSigns φ x y z e (flip i)) = v.v (runSigns φ x y z e i) := by
  have u (a : S) (m : σ a = -a) (d : Bool) : σ (sg a d) = sg a (!d) := by
    cases d <;> simp [sg,m]
  conv => rhs; rw [←iso]
  apply congrArg v.v
  induction hr with
  | atom h => simp [runSigns,run,on,h]
  | fst => exact (u x hx _).symm
  | snd => exact (u y hy _).symm
  | trd => exact (u z hz _).symm
  | add _ _ a b => simp only [runSigns,run,map_add] at *;rw [a,b]
  | sub _ _ a b => simp only [runSigns,run,map_sub] at *;rw [a,b]
  | mul _ _ a b => simp only [runSigns,run,map_mul] at *;rw [a,b]

variable {K F : Type*} [Field K] [Field F] {v' : Gauge F} {g' : Gauge K}
    {A h : ℝ} {D : K[X]}

def OddStart (g : Gauge K) (A u : ℝ) (D : K[X]) : Prop :=
  D.comp (-X) = D ∧ ∃ (x : K) (l δ : ℝ), u ≤ l ∧ 0 < δ ∧
    g.v x*Real.exp (-A) = Real.exp (-l) ∧
    (g.poly A).high (l+l+δ) ((C x*X)*(C x*X)-D)

theorem OddStart.oddRoot (start : OddStart g' A u D) (unit : g'.v 2 = 1)
    {φ : K[X] →+* F} {σ : F →+* F}
    (eq : ∀ p, v'.v (φ p) = (g'.poly A).v p) (on : ∀ p, σ (φ p) = φ (p.comp (-X)))
    (h : ℝ) : ∃ x, Root v' φ u h x D ∧ σ x = -x := by
  obtain ⟨even,x,l,δ,le,p,sq,approx⟩ := start
  have init : v'.Start σ (φ D) (φ (C x*X)) l δ := by
    refine ⟨?_,?_,?_⟩
    · rw [eq,map_mul,g'.const,g'.xval,sq]
    · rw [on,mul_comp,C_comp,X_comp,mul_neg,map_neg]
    · rw [Gauge.high,←map_mul,←map_sub,eq];exact approx
  have unit' : v'.v 2 = 1 := by
    rw [←map_ofNat φ 2,eq,←map_ofNat (C : K →+* K[X]) 2,g'.const,unit]
  obtain ⟨y,q⟩ := init.refineTo unit' (by rw [on,even]) p (max h 0)
  have b : v'.high l y := q.size.le
  have b' := b.mul b
  exact ⟨y,⟨b.down le,(Gauge.Near.down (u:=l+l)
    ⟨b',b'.of_sub (q.appr.down (by linarith [le_max_right h 0])),
       q.appr.down (by linarith [le_max_left h 0])⟩ (by linarith))⟩,q.odd⟩

variable {a b c x y z : K[X]} {f : Expr K[X]} {d B H : ℝ}

theorem Bound.shrink (w : Bound (g'.poly 0) (RingHom.id K[X]) u t f)
    (pos : 0 ≤ A) : Bound (g'.poly A) (RingHom.id K[X]) u t f := by
  apply w.change
  intro p
  obtain ⟨i,hp⟩ := g'.term A p
  rw [RingHom.id_apply,hp]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg pos)) i)
    (g'.v.nonneg _)) (g'.coeff_le 0 _ _)

theorem Bound.outer (w : Bound (g'.poly 0) (RingHom.id K[X]) u (-B) f)
    (pair : Mirror K f) (unit : g'.v 2 = 1) (pos : 0 ≤ A)
    (r : OddStart g' A u a) (s : OddStart g' A u b) (q : OddStart g' A u c)
    (t : ℝ) (ht : 0 < t) (m : ℕ) :
    ((g'.poly A).poly (t-B)).v (test a b c f m) ≤
    ((g'.poly A).poly (t-B)).v (test a b c f 0) := by
  obtain ⟨v,σ,eq,iso,on⟩ := g'.parity (FractionRing K[X]) A
  obtain ⟨j,pj,hj⟩ := r.oddRoot unit eq on (8*t+1)
  obtain ⟨k,pk,hk⟩ := s.oddRoot unit eq on (8*t+1)
  obtain ⟨l,pl,hl⟩ := q.oddRoot unit eq on (8*t+1)
  exact ((w.shrink pos).change (fun p => (eq p).le)).isometry pj pk pl eq ht.le
    (by linarith) (pair.equal iso on hj hk hl) m

theorem Bound.annulus (w : Bound (g'.poly 0) (RingHom.id K[X]) u (-B) f)
    (pair : Mirror K f) (unit : g'.v 2 = 1) (pos : 0 ≤ A) (hd : 1 ≤ d)
    (r : OddStart g' A u a) (s : OddStart g' A u b) (q : OddStart g' A u c)
    (ra : (g'.poly 0).high (u+u) a) (rb : (g'.poly 0).high (u+u) b)
    (rc : (g'.poly 0).high (u+u) c)
    (na : Root (g'.poly (d*A)) (RingHom.id K[X]) u h x a)
    (nb : Root (g'.poly (d*A)) (RingHom.id K[X]) u h y b)
    (nc : Root (g'.poly (d*A)) (RingHom.id K[X]) u h z c)
    (height : 8*H < h) :
    g'.Annulus d A B H (test a b c f) (runSigns (RingHom.id K[X]) x y z f) := by
  refine ⟨w.base ra rb rc,fun t ht _ m => w.outer pair unit pos r s q t ht m,?_⟩
  intro t ht hle m
  exact (w.shrink (mul_nonneg (by linarith : 0 ≤ d) pos)).array na nb nc (g:=g'.poly (d*A))
    (fun p => rfl) ht.le (by linarith) m

end Expr
end
end Erdos104C3
#print axioms Erdos104C3.Expr.Bound.annulus
