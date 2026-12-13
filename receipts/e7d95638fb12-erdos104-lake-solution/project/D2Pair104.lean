import D2Escape104
import C4Toll104

/-! D2 cost of a hot first-role velocity from two intact original edges.
The estimate charges only positions and centers, never jet heights. -/

namespace Erdos104C4.FourEdge
open Erdos104.OrderDet Cusp Finset
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {v : LocalOrder K} {θ : ℝ}
    {p q r c q' r' c' : Jet K}

def jump (t a : Jet K) := t.x-a.x
def denom (t a b d : Jet K) := (jump t a)^2-(jump b d)^2

def safe (v : LocalOrder K) (θ : ℝ) (p q r c : Jet K) :=
  high v (-θ) (jump p c) ∧ high v (-θ) (jump q c) ∧
  high v (-θ) (jump r c) ∧ ¬high v θ (denom q c r c)

theorem pull (ht : 0 < θ) (s : Spoke p c) (t : Spoke q c) (u : Spoke r c)
    (bq : light v θ q) (br : light v θ r)
    (e : safe v θ p q r c) : high v (-(6*θ)) (piece p c) := by
  have x : high v (-(3*θ)) (piece q c) :=
    v.filter.down (by linarith) (pay e.2.1 bq ht.le)
  have y : high v (-(3*θ)) (piece r c) :=
    v.filter.down (by linarith) (pay e.2.2.1 br ht.le)
  have z := diff x y
  rw [strand t u] at z
  have w : high v (-(4*θ)) c.dy :=
    v.filter.down (by linarith) (force z e.2.2.2)
  have a : high v (-(2*θ)) ((p.x-c.x)^2-(q.x-c.x)^2) := by
    rw [pow_two,pow_two]
    exact v.filter.down (by linarith) (diff (v.filter.mul e.1 e.1) (v.filter.mul e.2.1 e.2.1))
  have d : high v (-(6*θ)) (piece p c-piece q c) := by
    rw [strand s t]
    exact v.filter.down (by linarith) (v.filter.mul a w)
  simpa using v.filter.add d (v.filter.down (show -(6*θ) ≤ -(3*θ) by linarith) x)

theorem stable (ht : 0 < θ)
    (s : Spoke p c) (t : Spoke q c) (u : Spoke r c)
    (s' : Spoke p c') (t' : Spoke q' c') (u' : Spoke r' c')
    (bq : light v θ q) (br : light v θ r) (bq' : light v θ q') (br' : light v θ r')
    (e : safe v θ p q r c) (e' : safe v θ p q' r' c')
    (cross : ¬high v θ (denom p c p c')) :
    light v (100*θ) p := by
  have x := pull ht s t u bq br e
  have y := pull ht s' t' u' bq' br' e'
  have z := diff x y
  rw [show piece p c-piece p c' = denom p c p c'*p.dy by unfold piece denom jump;ring] at z
  have w : high v (-(7*θ)) p.dy := v.filter.down (by linarith) (force z cross)
  have d : high v (-(9*θ)) ((p.x-c.x)^2*p.dy) := by
    rw [pow_two]
    exact v.filter.down (by linarith) (v.filter.mul (v.filter.mul e.1 e.1) w)
  refine ⟨?_,v.filter.down (by linarith) w⟩
  unfold piece at x
  have g := diff (v.filter.down (show -(9*θ) ≤ -(6*θ) by linarith) x) d
  rw [add_sub_cancel_right] at g
  exact v.filter.down (by linarith) g

variable {I P : Type*} {L : Finset I} {w : I → ℝ} {S : Finset P} {V : P → LocalOrder K}
    {s : Steps L w S 0} {D E : ℝ} {x : K}

abbrev stage (s : Steps L w S 0) (V : P → LocalOrder K) (i : I) := V (s.place i)
abbrev th (s : Steps L w S 0) (i : I) := s.h i/1000

theorem feeAnd {A B : I → Prop} (pos : ∀ i ∈ L, 0 ≤ w i)
    (a : mass L w (fun i => ¬A i) ≤ D)
    (b : mass L w (fun i => ¬B i) ≤ E) :
    mass L w (fun i => ¬(A i ∧ B i)) ≤ D+E := by
  have h := mass_or (L:=L) (w:=w) (fun i => ¬ A i) (fun i => ¬ B i)
  have y := (mass_mono pos (P:=fun i => ¬B i ∧ ¬¬A i) (Q:=fun i => ¬B i)
    fun _ _ u => u.1).trans b
  exact (mass_mono pos (fun i _ (z : ¬(A i ∧ B i)) =>
    show ¬A i ∨ ¬B i from or_iff_not_imp_left.mpr fun h' h'' => z ⟨not_not.mp h',h''⟩)).trans
    (le_trans (le_of_eq h) (add_le_add a y))

theorem feeLow (s : Steps L w S 0) (a : Toll S V D x) :
    mass L w (fun i => ¬high (stage s V i) (-(th s i)) x) ≤ 1000*D := by
  refine (a.over s s.loss _ ?_).trans_eq (by ring)
  intro i hi n h
  exact n ((stage s V i).filter.down (by
    unfold th; linarith only [s.shiftPos _ (s.here i hi)]) h)

theorem feeHigh (s : Steps L w S 0) (pr : productBound S V)
    (a : Toll S V D x) (b : x ≠ 0) :
    mass L w (fun i => ¬¬high (stage s V i) (th s i) x) ≤ 1000*D := by
  have h := Toll.price pr s (fun i => ¬¬high (stage s V i) (th s i) x) a b
    (show 0 ≤ (1:ℝ)/1000 by norm_num) (by
      intro i _ e
      rw [one_div,mul_comm,←div_eq_mul_inv]
      exact not_not.mp e)
  linarith only [h]

abbrev valued (S : Finset P) (V : P → LocalOrder K) (D : ℝ) (t : Jet K) :=
  Toll S V D t.x
theorem jumpFee (a : valued S V D p) (b : valued S V D q) :
    Toll S V (2*D) (jump p q) := by rw [two_mul]; exact a.sub b
theorem denomFee (a : valued S V D p) (b : valued S V D q)
    (c₀ : valued S V D r) (d : valued S V D c) :
    Toll S V (8*D) (denom p q r c) := by
  have e := ((jumpFee a b).pow 2).sub ((jumpFee c₀ d).pow 2)
  rw [show 8*D = (↑(2:ℕ):ℝ)*(2*D)+(↑(2:ℕ):ℝ)*(2*D) by push_cast;ring]
  exact e

theorem safeFee (s : Steps L w S 0) (pr : productBound S V)
    (a : valued S V D p) (b : valued S V D q)
    (j : valued S V D r) (d : valued S V D c)
    (nz : denom q c r c ≠ 0) :
    mass L w (fun i => ¬safe (stage s V i) (th s i) p q r c) ≤ 14000*D := by
  exact (feeAnd s.pos (feeLow s (jumpFee a d))
    (feeAnd s.pos (feeLow s (jumpFee b d))
    (feeAnd s.pos (feeLow s (jumpFee j d))
    (feeHigh s pr (denomFee b d j d) nz)))).trans_eq (by ring)

theorem hotPair (s : Steps L w S 0) (pr : productBound S V)
    (hp : ∀ i∈L, 0 < s.h i)
    (a : valued S V D p) (b : valued S V D q)
    (j : valued S V D r) (d : valued S V D c)
    (b' : valued S V D q') (j' : valued S V D r') (d' : valued S V D c')
    (z : denom q c r c ≠ 0) (z' : denom q' c' r' c' ≠ 0)
    (nz : denom p c p c' ≠ 0)
    (sp : Spoke p c) (t : Spoke q c) (u : Spoke r c)
    (sp' : Spoke p c') (t' : Spoke q' c') (u' : Spoke r' c') :
    mass L w (fun i => let y := stage s V i; let e := th s i
      light y e q ∧ light y e r ∧ light y e q' ∧ light y e r' ∧ ¬light y (100*e) p)
    ≤ 36000*D := by
  have fee := feeAnd s.pos (safeFee s pr a b j d z)
    (feeAnd s.pos (safeFee s pr a b' j' d' z') (feeHigh s pr (denomFee a d a d') nz))
  refine (mass_mono s.pos ?_).trans (fee.trans_eq (by ring))
  rintro i hi ⟨A,B,C,D',N⟩ ⟨g,g',n⟩
  exact N (stable (div_pos (hp _ hi) (by norm_num)) sp t u sp' t' u' A B C D' g g' n)

end
end Erdos104C4.FourEdge
