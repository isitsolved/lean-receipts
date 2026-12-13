import C3Kernel104

/-! D2 near-four switch. The upper cut on the four-discriminant excludes a
    tall constant root, so only the three-pinned branch is applied. -/
namespace Erdos104C3
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {g : Gauge K} {θ : ℝ}
    {p : Point K[X]} {i j l : Data K[X]} {m k : ℕ}

structure Moving (g : Gauge K) (m : ℕ) (θ : ℝ) (i : Data K[X]) : Prop where
  light : Light (g.poly 0) 0 θ i
  high : g.high (2000*θ) ((chord i).coeff 0 - 4)
  upper : ¬g.high (m*(1000*θ)) ((chord i).coeff 0 - 4)
  live : ¬g.high (2*θ) ((chord i).coeff 1)

theorem Moving.unit (h : Moving g m θ i) (hp : 0 < θ) (c : g.clean) :
    g.v ((chord i).coeff 0) = 1 := by
  have f : g.high 0 4 := by rw [Gauge.high,c.four,neg_zero,Real.exp_zero]
  have e : Gauge.Near g (2000*θ) 0 ((chord i).coeff 0) 4 :=
    ⟨by simpa using (h.high.down (by linarith : 0 ≤ 2000*θ)).add f,f,by simpa using h.high⟩
  exact (e.value (by rw [c.four,←Real.exp_zero,Real.exp_lt_exp];linarith)).trans c.four

theorem Moving.disk (h : Moving g m θ i) (hp : 0 < θ) (c : g.clean) :
    Disk g θ (rad i) := by
  have hc := h.light.norm
  have u := h.unit hp c
  have fc : (g.poly 0).high 0 4 := by
    rw [Gauge.high,show (g.poly 0).v 4=1 by simpa using (c.poly 0) 4 0 (by decide),neg_zero,Real.exp_zero]
  refine ⟨(hc.mul (hc.sub (fc.down (by linarith)))).down (by linarith),?_,?_⟩
  · have e : (rad i).coeff 0 = (chord i).coeff 0*((chord i).coeff 0 - 4) := by
      simp [rad]
    rw [e,Gauge.high,map_mul,u,one_mul]
    exact h.high.down (by linarith)
  · have p : g.high (-2*θ) ((chord i).coeff 1) := by simpa using Gauge.scale_top.mp hc 1
    have r := Gauge.lowUnit h.live u
    rw [rad,coeff_one,coeff_sub,coeff_sub]
    rw [←map_ofNat (C : K →+* K[X]) 4,coeff_C_zero,coeff_C,if_neg (by decide),sub_zero]
    rw [mul_comm ((chord i).coeff 0) ((chord i).coeff 1)]
    exact fun w => (p.mul h.high).off r (by linarith) (w.down (by linarith))

theorem Moving.pin (h : Moving g m θ i) (hp : 0 < θ) (c : g.clean) (hk : 0 < k)
    (r : radial (pairMap (cut K k) p) (dataMap (cut K k) i)) :
    Pinned g θ ((1000*m+100)*θ) k (rad i) (root i) := by
  have e : cut K k (root i * root i) = cut K k (rad i) := by
    rw [map_mul,root_map,rad_map,r.conic]
  refine ⟨h.disk hp c,e,?_⟩
  intro v
  have u : (root i).coeff 0 * (root i).coeff 0 =
      (chord i).coeff 0 * ((chord i).coeff 0 - 4) := by
    simpa [rad] using cut_eq.mp e 0 hk
  have z : g.high (m*(1000*θ)) ((root i).coeff 0 * (root i).coeff 0) :=
    (v.mul v).down (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le])
  rw [u,Gauge.high,map_mul,h.unit hp c,one_mul] at z
  exact h.upper z

theorem movingPayment (n : Large m k) (hp : 0 < θ)
    (cl : g.clean) (sq : ∀ x : K, ∃ y, y*y=x)
    (h : Moving g m θ i) (h' : Moving g m θ j) (h'' : Moving g m θ l)
    (u : radial (pairMap (cut K k) p) (dataMap (cut K k) i))
    (u' : radial (pairMap (cut K k) p) (dataMap (cut K k) j))
    (u'' : radial (pairMap (cut K k) p) (dataMap (cut K k) l)) :
    g.high (m*(1000*θ)) (raw (dataMap constantCoeff i)
      (dataMap constantCoeff j) (dataMap constantCoeff l)) := by
  let α := (1000*m+100)*θ
  let b := (1000*m+42)*θ
  have ha : 4*θ ≤ α := by
    unfold α
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  have hb : 0 < b := by unfold b; positivity
  have t := h.pin hp cl n.1 u
  have t' := h'.pin hp cl n.1 u'
  have t'' := h''.pin hp cl n.1 u''
  have hd : 1 ≤ inner m := by unfold inner; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have scale : 4*α ≤ inner m * (100*θ) := by
    unfold α inner
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  have van : cut K k (Expr.run (RingHom.id K[X]) (root i) (root j) (root l)
      (Expr.symbol i j l)) = 0 := by
    rw [Expr.run_map]; exact Expr.vanished u u' u''
  have p1 : inner m * threshold (inner m) b 8 ≤ expense m * θ := by
    unfold b expense threshold; exact le_of_eq (by ring)
  have p2 : 0 < expense m * θ := by unfold expense threshold inner; positivity
  have p3 : 8*(expense m*θ) < k*(inner m*(100*θ)) := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right n.2 hp
  have d := simultaneous t t' t'' cl sq hp ha scale hd n.1 hb p1 p2 p3
    (Expr.cheapSymbol h.light h'.light h''.light hp.le) van
  rw [←constantCoeff_apply,Expr.run_map,map_neg,map_neg,map_neg,
    Expr.flipped (u.zero n.1) (u'.zero n.1) (u''.zero n.1),
    Gauge.high,map_mul,map_pow,cl.two,one_pow,one_mul,
    show b-42*θ=m*(1000*θ) by unfold b;ring] at d
  exact d

end

open Erdos104.OrderDet
noncomputable section
variable {K F : Type*} [Field K] [Field F] {u : LocalOrder K} {g : Gauge F}
    {f : K →+* F} {p q r c : ℕ → Point K} {k m : ℕ} {θ : ℝ}

def response (q r : ℕ → Point K) :=
  ((q 1).1 - (r 1).1)*((q 0).2 - (r 0).2) + ((q 0).1 - (r 0).1)*((q 1).2 - (r 1).2)

structure Rushing (u : LocalOrder K) (m k : ℕ) (θ : ℝ)
    (p q r c : ℕ → Point K) : Prop where
  left : Inside u k 0 θ q
  right : Inside u k 0 θ r
  high : u.filter.high (2000*θ) (norm2 (q 0) (r 0) - 4)
  upper : ¬u.filter.high (m*(1000*θ)) (norm2 (q 0) (r 0) - 4)
  live : ¬u.filter.high (2*θ) (response q r)
  l : Convolution k q c
  r : Convolution k r c
  p : Convolution k p c

theorem Rushing.moving (h : Rushing u m k θ p q r c)
    (inj : ∀ a x, g.high a (f x) ↔ u.filter.high a x) (hk : 1 < k) :
    Moving g m θ (source f k q r c) := by
  have h0 : 0 < k := by omega
  have v : (chord (source f k q r c)).coeff 0 - 4 = f (norm2 (q 0) (r 0) - 4) := by
    rw [←constantCoeff_apply,chord_map,source_zero f h0]
    simp only [chord,norm2,dataMap,pairMap,map_mul,map_sub,map_ofNat]
  have t : (chord (source f k q r c)).coeff 1 = f (response q r) := by
    rw [chord,norm2,coeff_one]
    simp only [response,source,project,coeff_sub,trunc_spec,if_pos h0,if_pos hk,
      map_mul,map_add,map_sub]
  exact ⟨⟨projected inj h.left.low,projected inj h.left.upper,
    projected inj h.right.low,projected inj h.right.upper⟩,by rw [v,inj]; exact h.high,
    by rw [v,inj]; exact h.upper,by rw [t,inj]; exact h.live⟩

theorem Rushing.radial (h : Rushing u m k θ p q r c) (f : K →+* F) :
    radial (atOrder f k p) (dataMap (cut F k) (source f k q r c)) :=
  ⟨h.l.ident f,h.r.ident f,h.p.ident f⟩

variable {q' r' c' q'' r'' c'' : ℕ → Point K}

theorem moving_estimate (cons : constants u) (depth : Large m k) (hk : 1 < k) (pos : 0 < θ)
    (i : Rushing u m k θ p q r c) (j : Rushing u m k θ p q' r' c')
    (l : Rushing u m k θ p q'' r'' c'') :
    u.filter.high (m*(1000*θ)) (raw (q 0,r 0,c 0) (q' 0,r' 0,c' 0) (q'' 0,r'' 0,c'' 0)) := by
  obtain ⟨L,inst,v,φ,cl,sq,inj⟩ := cons.coefficients
  have e := movingPayment depth pos cl sq (i.moving inj hk) (j.moving inj hk)
    (l.moving inj hk) (i.radial φ) (j.radial φ) (l.radial φ)
  rw [source_zero φ depth.1,source_zero φ depth.1,source_zero φ depth.1,←raw_map,inj] at e
  exact e

end
end Erdos104C3
