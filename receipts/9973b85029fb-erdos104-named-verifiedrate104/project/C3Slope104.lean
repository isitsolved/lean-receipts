import C3Weight104
import C3Annulus104

/-! The order-one discriminant test from the actual chord data. -/
namespace Erdos104C3
open Polynomial

noncomputable section
variable {K : Type*} [Field K] {g : Gauge K} {a b θ : ℝ} {x y : K}
    {p : Point K[X]} {i j l : Data K[X]} {k : ℕ}

theorem Gauge.lowmul (p : ¬g.high a x) (q : ¬g.high b y) : ¬g.high (a+b) (x*y) := by
  rw [high,map_mul,neg_add,Real.exp_add]
  exact not_le_of_gt ((mul_lt_mul_of_pos_right (lt_of_not_ge p) (Real.exp_pos _)).trans
    (mul_lt_mul_of_pos_left (lt_of_not_ge q) ((Real.exp_pos _).trans (lt_of_not_ge p))))

theorem Gauge.clean.four (c : g.clean) : g.v 4 = 1 := by simpa using c 4 0 (by decide)

theorem Gauge.lowUnit (p : ¬g.high a x) (q : g.v y=1) : ¬g.high a (x*y) := by
  rw [high,map_mul,q,mul_one];exact p

theorem Gauge.fourShift (c : g.clean) (hp : 0 < θ) (low : g.high θ x) :
    g.v (x-4) = 1 := by
  have f : g.high 0 (-(4:K)) := by rw [high,AbsoluteValue.map_neg,c.four,neg_zero,Real.exp_zero]
  have e : Gauge.Near g θ 0 (x-4) (-4) :=
    ⟨(low.down hp.le).sub (by rw [high,c.four,neg_zero,Real.exp_zero]),f,
      by simpa using low⟩
  exact (e.value (by rw [AbsoluteValue.map_neg,c.four,←Real.exp_zero,Real.exp_lt_exp]
                     linarith)).trans ((AbsoluteValue.map_neg _ _).trans c.four)

theorem coeff_one (f q : K[X]) :
    (f*q).coeff 1=f.coeff 1*q.coeff 0+f.coeff 0*q.coeff 1 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l r => f.coeff l*q.coeff r)]
  simp [Finset.sum_range_succ,add_comm]

structure Eligible (g : Gauge K) (a θ : ℝ) (i : Data K[X]) : Prop where
  light : Light (g.poly 0) a θ i
  contact : g.high (-a+1000*θ) ((i.1.2-i.2.1.2).coeff 0)
  split : ¬g.high (a+θ) ((i.1.1-i.2.1.1).coeff 0)
  moves : ¬g.high (-a+θ) ((i.1.2-i.2.1.2).coeff 1)

theorem Eligible.contactChord (h : Eligible g a θ i) (hp : 0 < θ) :
    g.high (900*θ) ((chord i).coeff 0) := by
  have p := (h.light.q₁.sub h.light.r₁).constTerm
  have e : (chord i).coeff 0 =
      (i.1.1-i.2.1.1).coeff 0*(i.1.2-i.2.1.2).coeff 0 := by simp [chord,norm2]
  rw [e]
  exact (p.mul h.contact).down (by linarith)

theorem Eligible.motion (h : Eligible g a θ i) (hp : 0 < θ) :
    ¬g.high (2*θ) ((chord i).coeff 1) := by
  have p : g.high (a-θ) ((i.1.1-i.2.1.1).coeff 1) := by
    simpa using Gauge.scale_top.mp (h.light.q₁.sub h.light.r₁) 1
  have l := Gauge.lowmul h.split h.moves
  rw [show a+θ+(-a+θ)=2*θ by ring] at l
  rw [chord,norm2,coeff_one]
  exact (p.mul h.contact).off l (by linarith)

theorem Eligible.disk (h : Eligible g a θ i) (hp : 0 < θ) (c : g.clean) :
    Disk g θ (rad i) := by
  have hc := h.light.norm
  have u := h.contactChord hp
  have fc : (g.poly 0).high 0 4 := by
    rw [Gauge.high,show (g.poly 0).v 4=1 by simpa using (c.poly 0) 4 0 (by decide),neg_zero,Real.exp_zero]
  have fs : g.v ((chord i).coeff 0 - 4) = 1 :=
    Gauge.fourShift c (by linarith) u
  refine ⟨(hc.mul (hc.sub (fc.down (by linarith)))).down (by linarith),?_,?_⟩
  · have e : (rad i).coeff 0 = (chord i).coeff 0*((chord i).coeff 0 - 4) := by
      simp [rad]
    rw [e,Gauge.high,map_mul,fs,mul_one];exact u
  · have p : g.high (-2*θ) ((chord i).coeff 1) := by simpa using Gauge.scale_top.mp hc 1
    have r := Gauge.lowUnit (h.motion hp) fs
    rw [rad,coeff_one,coeff_sub,coeff_sub]
    rw [←map_ofNat (C : K →+* K[X]) 4,coeff_C_zero,coeff_C,if_neg (by decide),sub_zero]
    rw [add_comm]
    exact fun w => (u.mul p).off r (by linarith) (w.down (by linarith))

theorem radial.zero {a : Data K[X]} (r : radial (pairMap (cut K k) p) (dataMap (cut K k) a))
    (hp : 0 < k) : radial (pairMap constantCoeff p) (dataMap constantCoeff a) := by
  have h {u v : Point K[X]} (e : norm2 (pairMap (cut K k) u) (pairMap (cut K k) v) = 1) :
      norm2 (pairMap constantCoeff u) (pairMap constantCoeff v) = 1 := by
    have t : cut K k (norm2 u v) = cut K k 1 := by
      rw [norm2,map_mul,map_sub,map_sub,map_one];exact e
    have y := cut_eq.mp t 0 hp
    simp only [←constantCoeff_apply,norm2,map_mul,map_sub,map_one] at y
    exact y
  exact ⟨h r.1,h r.2.1,h r.2.2⟩

theorem Eligible.zero (h : Eligible g a θ i) :
    Light g a θ (dataMap constantCoeff i) :=
  ⟨h.light.q₁.constTerm,h.light.q₂.constTerm,h.light.r₁.constTerm,h.light.r₂.constTerm⟩

abbrev inner (m : ℕ) : ℝ := 100*((m:ℝ)+1)
abbrev expense (m : ℕ) : ℝ := inner m * threshold (inner m) (1000*m + 42) 8

def Large (m k : ℕ) := 0 < k ∧ 8*expense m < k*(inner m * 100)

theorem room (m : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ Large m k := by
  have pos : 0 < inner m * 100 := by unfold inner; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (8*expense m/(inner m*100))
  exact ⟨k+2,by omega,by omega,((div_lt_iff₀ pos).mp hk).trans
    (mul_lt_mul_of_pos_right (by push_cast;linarith) pos)⟩

theorem payment {m : ℕ} (n : Large m k) (hp : 0 < θ)
    (cl : g.clean) (sq : ∀ x : K, ∃ y, y*y=x)
    (h : Eligible g a θ i) (h' : Eligible g a θ j) (h'' : Eligible g a θ l)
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
  have ht : 0 ≤ α := by linarith
  have w {q : Data K[X]} (e : Eligible g a θ q)
      (r : radial (pairMap (cut K k) p) (dataMap (cut K k) q)) :=
    weightOf (r.zero n.1) e.zero hp.le
  have alt {q : Data K[X]} (e : Eligible g a θ q)
      (r : radial (pairMap (cut K k) p) (dataMap (cut K k) q)) :
      Weight g a θ α (pairMap constantCoeff p) (dataMap constantCoeff q) ∨
      Pinned g θ α k (rad q) (root q) := by
    by_cases tall : g.high α ((root q).coeff 0)
    · apply Or.inl
      refine weightHigh (r.zero n.1) e.zero hp cl ?_ ?_ ht
      · rw [←chord_map]; exact e.contactChord hp
      rw [←root_map]; exact tall
    right
    refine ⟨e.disk hp cl,?_,tall⟩
    rw [map_mul,root_map,rad_map,r.conic]
  have paid : (m:ℝ)*(1000*θ) ≤ 6*(α-7*θ) := by
    unfold α
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  rcases alt h u with t|t
  · exact (weightPrice t (w h' u') (w h'' u'') hp.le cl).down (by linarith)
  rcases alt h' u' with t'|t'
  · exact (weightPrice (w h u) t' (w h'' u'') hp.le cl).down (by linarith)
  rcases alt h'' u'' with t''|t''
  · exact (weightPrice (w h u) (w h' u') t'' hp.le cl).down (by linarith)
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
end Erdos104C3
