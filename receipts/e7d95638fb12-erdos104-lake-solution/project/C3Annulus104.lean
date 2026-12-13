import C3Newton104
import C3Radius104

/-! Finite annular estimate, with the primary and opposite sign values
defined directly over a common polynomial variable. -/
namespace Erdos104C3
open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {k : ℕ} {g : Gauge K}
    {a b θ α : ℝ} {f q : K[X]}

theorem evenX (p : K[X]) :
    (Polynomial.expand K 2 p).comp (-X) = Polynomial.expand K 2 p := by
  rw [expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,neg_sq]

structure Disk (g : Gauge K) (θ : ℝ) (f : K[X]) : Prop where
  cap : (g.poly 0).high (-4*θ) f
  small : g.high (900*θ) (f.coeff 0)
  slope : ¬ g.high (3*θ) (f.coeff 1)

theorem Disk.outer (h : Disk g θ f) (pos : 0 < θ)
    (sq : ∀ x : K, ∃ y, y*y=x) :
    Expr.OddStart g (100*θ) (-2*θ) (Polynomial.expand K 2 f) := by
  obtain ⟨x,hx⟩ := sq (f.coeff 1)
  have nz : 0 < g.v x := by
    apply g.v.pos_iff.mpr
    intro e
    exact h.slope (by rw [←hx,e,mul_zero]; exact g.zero _)
  let r := -Real.log (g.v x)
  have er : g.v x = Real.exp (-r) := by rw [show -r = Real.log (g.v x) by simp [r],Real.exp_log nz]
  have u : g.v (f.coeff 1) = Real.exp (-(r+r)) := by
    rw [←hx,map_mul,er,neg_add,Real.exp_add]
  have le : -4*θ ≤ r+r := by
    have p : g.high (-4*θ) (f.coeff 1) := by simpa using Gauge.scale_top.mp h.cap 1
    rwa [Gauge.high,u,Real.exp_le_exp,neg_le_neg_iff] at p
  have lt : r+r < 3*θ := by
    have p := h.slope
    rwa [Gauge.high,u,Real.exp_le_exp,neg_le_neg_iff,not_le] at p
  refine ⟨evenX _,x,r+100*θ,θ,by linarith,pos,by rw [er,neg_add,Real.exp_add],?_⟩
  rw [show (C x*X)*(C x*X)=Polynomial.expand K 2 (C (f.coeff 1)*X) by
    rw [map_mul,expand_C,expand_X,←hx,map_mul];ring,←map_sub]
  apply Gauge.high.expand
  apply Gauge.scale_top.mpr
  intro i
  rcases i with _ | _ | i
  · simp only [coeff_sub,coeff_mul_X_zero,zero_sub,Nat.cast_zero,zero_mul,sub_zero]
    exact h.small.neg.down (by linarith)
  · rw [coeff_sub,coeff_mul_X,coeff_C_zero,sub_self]
    exact g.zero _
  · rw [coeff_sub,coeff_mul_X,coeff_C,if_neg (by omega),zero_sub]
    have p : g.high (-4*θ) (f.coeff i.succ.succ) := by
      simpa using Gauge.scale_top.mp h.cap i.succ.succ
    apply p.neg.down
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) pos.le]

namespace Expr
variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} {e : Expr R}

def send (φ : R →+* S) : Expr R → Expr S
  | .atom r => .atom (φ r)
  | .fst => .fst
  | .snd => .snd
  | .trd => .trd
  | .add p q => .add (send φ p) (send φ q)
  | .sub p q => .sub (send φ p) (send φ q)
  | .mul p q => .mul (send φ p) (send φ q)

theorem run_send (φ : R →+* S) (x y z : R) (e : Expr R) :
    run (RingHom.id S) (φ x) (φ y) (φ z) (send φ e) = φ (run (RingHom.id R) x y z e) := by
  induction e <;> simp_all only [send,run,RingHom.id_apply,map_add,map_sub,map_mul]

theorem run_of_sign (φ : R →+* S) (x y z : R) (e : Expr R) :
    run (RingHom.id S) (-(φ x)) (-(φ y)) (-(φ z)) (send φ e) =
      φ (run (RingHom.id R) (-x) (-y) (-z) e) := by
  rw [←map_neg,←map_neg,←map_neg,run_send]

theorem run_map (φ : R →+* S) (x y z : R) (e : Expr R) :
    φ (run (RingHom.id R) x y z e) = run φ (φ x) (φ y) (φ z) e := by
  induction e <;> simp_all only [run,RingHom.id_apply,map_add,map_sub,map_mul]

abbrev stretch (K : Type*) [Field K] : K[X] →+* K[X] :=
  (Polynomial.expand K 2).toRingHom

theorem mirror_stretch (p : Expr K[X]) : Mirror K (send (stretch K) p) := by
  induction p with
  | atom a => exact .atom (evenX a)
  | fst => exact .fst
  | snd => exact .snd
  | trd => exact .trd
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b

variable {u t : ℝ} {p : Expr K[X]}

theorem Bound.stretch (w : Bound (g.poly 0) (RingHom.id K[X]) u t p) :
    Bound (g.poly 0) (RingHom.id K[X]) u t (send (Expr.stretch K) p) := by
  induction w with
  | atom h => exact .atom (Gauge.high.expand (by rw [mul_zero];exact h))
  | fst => exact .fst
  | snd => exact .snd
  | trd => exact .trd
  | add _ _ a b => exact .add a b
  | sub _ _ a b => exact .sub a b
  | mul _ _ a b => exact .mul a b
  | down _ k a => exact .down a k

end Expr

def clip (k : ℕ) (f : K[X]) := trunc k f.coeff

structure Pinned (g : Gauge K) (θ α : ℝ) (k : ℕ) (f q : K[X]) : Prop where
  disk : Disk g θ f
  solution : cut K k (q*q) = cut K k f
  active : ¬g.high α (q.coeff 0)

variable {a₁ a₂ a₃ b₁ b₂ b₃ : K[X]} {p : Expr K[X]} {d B H : ℝ}

theorem Pinned.minor (r : Pinned g θ α k f q) (clean : g.clean) (hp : 0 < θ)
    (hb : 4*θ ≤ α) (ha : 4*α ≤ a) :
    (g.poly a).high (-2*θ) (clip k q) :=
  (Gauge.pinned r.solution r.disk.cap clean hp hb r.active).mono ha

theorem straight (r : Pinned g θ α k a₁ b₁) (s : Pinned g θ α k a₂ b₂)
    (l : Pinned g θ α k a₃ b₃) (clean : g.clean) (hp : 0 < θ)
    (hb : 4*θ ≤ α) (ha : 4*α ≤ a)
    (w : Expr.Bound (g.poly 0) (RingHom.id K[X]) (-2*θ) (-B) p)
    (van : cut K k (Expr.run (RingHom.id K[X]) b₁ b₂ b₃ p) = 0) :
    (g.poly a).high (-B+k*a)
      (Expr.run (RingHom.id K[X]) (Expr.stretch K (clip k b₁)) (Expr.stretch K (clip k b₂))
        (Expr.stretch K (clip k b₃)) (Expr.send (Expr.stretch K) p)) := by
  rw [Expr.run_send]
  have nn : 0 ≤ a := by linarith
  have b := (w.shrink nn).eval (r.minor clean hp hb ha) (s.minor clean hp hb ha)
    (l.minor clean hp hb ha)
  have e : cut K k (Expr.run (RingHom.id K[X]) (clip k b₁) (clip k b₂) (clip k b₃) p) = 0 := by
    rw [Expr.run_map,clip,clip,clip,cut_trunc,cut_trunc,cut_trunc,←Expr.run_map,van]
  have h := b.tail e a nn
  rw [←two_mul] at h
  exact h.expand

theorem simultaneous (r : Pinned g θ α k a₁ b₁) (s : Pinned g θ α k a₂ b₂)
    (l : Pinned g θ α k a₃ b₃) (clean : g.clean) (sq : ∀ x : K, ∃ y, y*y=x)
    (hp : 0 < θ) (hb : 4*θ ≤ α) (ha : 4*α ≤ d*(100*θ)) (hd : 1 ≤ d)
    (hk : 0 < k) (hb' : 0 < b) (hs : d * threshold d b 8 ≤ H)
    (hc : 0 < H) (he : 8*H < k*(d*(100*θ)))
    (w : Expr.Bound (g.poly 0) (RingHom.id K[X]) (-2*θ) (-B) p)
    (van : cut K k (Expr.run (RingHom.id K[X]) b₁ b₂ b₃ p) = 0) :
    g.high (b-B) ((Expr.run (RingHom.id K[X]) (-b₁) (-b₂) (-b₃) p).coeff 0) := by
  have root {a b : K[X]} (j : Pinned g θ α k a b) :=
    Gauge.radInside j.solution j.disk.cap clean hp hb j.active ha le_rfl (k:=k)
  have coat {a b : K[X]} (j : Pinned g θ α k a b) :
      (g.poly 0).high (-2*θ+-2*θ) (Polynomial.expand K 2 a) :=
    Gauge.high.expand (by rw [mul_zero];exact j.disk.cap.down (by linarith))
  have c := w.stretch.annulus (Expr.mirror_stretch _) clean.two (by linarith) hd
    (r.disk.outer hp sq) (s.disk.outer hp sq) (l.disk.outer hp sq)
    (coat r) (coat s) (coat l) (root r) (root s) (root l) he
  have t := straight r s l clean hp hb ha w van
  have y := (Gauge.Annulus.reversal clean c (by linarith) hd hb' hs
    (a:=(true,true,true)) (t.down (by linarith))).constTerm
  simp only [Expr.runSigns,flip,Expr.sg,Bool.not_true,Bool.false_eq_true,↓reduceIte] at y
  change g.high (b-B) ((Expr.run (RingHom.id K[X]) (-(Expr.stretch K (clip k b₁)))
    (-(Expr.stretch K (clip k b₂))) (-(Expr.stretch K (clip k b₃)))
    (Expr.send (Expr.stretch K) p)).coeff 0) at y
  rw [Expr.run_of_sign] at y
  have h0 {x : K[X]} : (Expr.stretch K x).coeff 0 = x.coeff 0 := by
    change (Polynomial.expand K 2 x).coeff 0 = _
    rw [coeff_expand (by decide : 0 < 2),if_pos (dvd_zero _),Nat.zero_div]
  have c0 {x : K[X]} : constantCoeff (clip k x) = constantCoeff x := by
    simp [constantCoeff_apply,clip,trunc_spec,hk]
  rw [h0,←constantCoeff_apply, Expr.run_map,map_neg,map_neg,map_neg,c0,c0,c0] at y
  rw [←constantCoeff_apply,Expr.run_map,map_neg,map_neg,map_neg]
  exact y

end
end Erdos104C3
