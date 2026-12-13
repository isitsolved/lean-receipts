import D1Peel104
import D1Scalar104
import D1Slots104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset
noncomputable section
open scoped Classical
variable {K F X Y : Type} [Field K] [Field F] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T : ℝ} {L : Finset I} {w : I → ℝ}
    {b d : ℕ} {a : Y → Jet K} {c : Label b b → K}
    {R : I → X → Y → Prop} {u : X → Jet K}
    {U : Finset X} {V : Finset Y} {n r : ℕ} {s : Steps L w S T}

theorem Paid.position {x : Jet K} (p : Paid S v B x) : cap S v B x.1 := by
  obtain ⟨f,h,g⟩ := p
  refine ⟨?_,fun j => -f j,by rw [sum_neg_distrib];exact neg_le_neg h.cost,?_⟩
  · intro j j0
    have t := g j
    rw [h.free j j0] at t
    simpa only [neg_zero] using
      (show fine (v j).filter (-0) x.1 from ⟨t.1,t.2.1⟩)
  intro j _
  exact ⟨neg_nonpos.mpr (h.pos j),(g j).1,(g j).2.1⟩

theorem fee_near (pr : productBound S v) (hb : 0≤B)
    {z l : Jet K} (pz : Paid S v B z) (pl : Paid S v B l)
    (G : I → Prop)
    (nearby : ∀ i∈L, G i → dist4 z l ≠ 0 ∧
      near (v (s.place i)) (s.h i/100) z l) : mass L w G ≤ 400*B := by
  by_cases u : ∃ i∈L, G i
  · obtain ⟨i,hi,g⟩ := u
    have four (p) : (v p).filter.high 0 4 := by simpa using nat_high (v p).filter 4
    have ct : Toll S v 0 4 := ⟨fun p _ => four p,fun _ => 0,by simp,
      fun p _ => ⟨le_rfl,four p⟩⟩
    have f : Toll S v (B+B+(B+B)+0) (dist4 z l) :=
      (((pz.position.left.sub pl.position.left).mul
        (pz.position.right.sub pl.position.right)).sub ct)
    have q := Toll.price pr s G f (nearby _ hi g).1 (by norm_num : (0:ℝ)≤1/100)
      (fun j hj h => (v (s.place j)).filter.down (le_of_eq (by ring)) (nearby j hj h).2.1)
    linarith only [q]
  have none : mass L w G = 0 := sum_eq_zero fun i hi =>
    if_neg (fun j => u ⟨i,hi,j⟩)
  rw [none]; positivity

structure Test (s : Steps L w S T) (v : P → LocalOrder K) (U : Finset X) (V : Finset Y)
    (u : X → Jet K) (a : Y → Jet K) (R : I → X → Y → Prop) (B : ℝ) (r n : ℕ) : Prop where
  prod : productBound S v
  unit : ∀ p∈S, (v p).ord 4=0
  pay : ∀ x, Paid S v B (u x)
  cover : ∀ y, Paid S v B (a y)
  cost : 0 < B
  active : ∀ i∈L, ∀ x y, R i x y → dist4 (u x) (a y) ≠ 0 ∧
    near (v (s.place i)) (s.h i/100) (u x) (a y)
  hn : 0<n
  left : U.card ≤ n
  right : V.card ≤ n
  few : FewNeighbors L U V R r n

variable {p t : ℕ} {ev : K →+* F}

theorem Test.pair (m : Test s v U V u a R B p n) (x : X) (y : Y) :
    fee L w R x y ≤ 400*B :=
  fee_near (s:=s) m.prod m.cost.le (m.pay x) (m.cover y) _ (fun i hi h => m.active i hi x y h)

theorem Test.down (m : Test s v U V u a R B p n) (h : r ≤ p) :
    Test s v U V u a R B r n :=
  {m with few := m.few.weak h (fun _ _ _ _ f => f)}

theorem Test.first [CharZero K] (m : Test s v U V u a R B p n) (hr : 0<r) (rh : r ≤ p)
    (eq : b=20*r) :
    ∃ c : Label b b → K, c≠0 ∧ Priced S v (spanPrice b * B) c ∧
    r*missed L w U V R (fun x => law c (u x)=0) ≤ 5*(n:ℝ)^2*(300000*B) := by
  have z : 0 < b := by omega
  have c0 := m.cost
  obtain ⟨c,g,h,l⟩ := peel (u:=u) (a:=a) (e:=b) (d:=b) (N:=0) (J:=box (8*b)) (H:=300000*B) (c:=fun _ : Label 0 0 => (0:K))
    m.prod s m.unit le_rfl z (mul_nonneg (scale_pos 0 b 0).le c0.le)
    le_rfl hr m.hn (by positivity) (high_first hr eq c0.le) m.left m.right (m.down rh).few
    (fun x _ y _ => (m.pair x y).trans (by linarith)) (fun _ => True) (by simp)
    (fun y _ => blank m.prod le_rfl (m.cover y) le_rfl) (slots4 hr eq) m.pay
    (fun i hi x y e => ⟨(m.active _ hi x y e).2,by simp [law]⟩)
  exact ⟨c,g,by rw [spanPrice,mul_assoc];exact h,l⟩

theorem Test.next [CharZero K] [Infinite K] (m : Test s v U V u a R B p n) (hr : 0<r) (rh : r ≤ p)
    (eq : d=factor b*r) (k : c≠0) (price : Priced S v (spanPrice b*B) c)
    (clear : Clear V (points ev a) (2*b) r n) :
    ∃ z : Label d 1 → K, z≠0 ∧
    r*missed L w U V (fun i x y => R i x y ∧ law c (u x)=0)
      (fun x => law z (u x)=0) ≤ 5*(n:ℝ)^2*(allowance b*B) := by
  have de : 1 ≤ d := by rw [eq]; unfold factor; exact Nat.mul_pos (by omega) hr
  have pc := m.cost
  have al := allowance_good b
  have ap : 0 < allowance b := by linarith
  let f := scale b d (depth (8*b) (8*d))
  have sf := scale_pos b d (depth (8*b) (8*d))
  have t := chunk_one b
  have cf : f*B ≤ f*(chunk b*B) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left pc.le t) sf.le
  obtain ⟨z,wz,_,le⟩ := peel (a:=a) (u:=u) (c:=c) (d:=d) (e:=1) (N:=depth (8*b) (8*d))
    (J:=strip (8*b) (depth (8*b) (8*d))) (R:=fun i x y => R i x y ∧ law c (u x)=0)
    m.prod s m.unit de (by decide) ((mul_pos sf pc).le.trans cf) cf hr m.hn
    (mul_pos ap pc) (high_next hr eq pc.le) m.left m.right
    (m.few.weak rh (fun _ _ _ _ h => h.1))
    (fun x _ y _ => (mass_mono s.pos (fun _ _ h => h.1)).trans
      ((m.pair x y).trans (mul_le_mul_of_nonneg_right al pc.le)))
    (fun y => Live c (a y)) (clearLive k clear)
    (fun y hy => second m.prod de (m.cover y) price hy (by dsimp only [f,chunk]; exact le_of_eq (by ring)))
    (slots3 hr eq) m.pay
    (fun i hi x y h => ⟨(m.active i hi x y h.1).2,h.2⟩)
  exact ⟨z,wz,le⟩

end
end Erdos104D1
#print axioms Erdos104D1.Test.first
#print axioms Erdos104D1.Test.next
