import C4Four104
import C4Toll104

/-! The exact C3 premise on labelled stars; parameters cannot grow with k. -/

namespace Erdos104C4
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets

noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}


def batch (J : Realization F H) (x : X) (e : Y × Z) : Triad F :=
  (J.q e.1, J.r e.2, J.c x e.1 e.2)

theorem batch_ne (T : Table J sl n) (x : X) (e : Y × Z) (h : H x e.1 e.2) :
    (batch J x e).pole ≠ 0 := by
  apply mul_ne_zero
  · exact sub_ne_zero.mpr (coord_sep T true _ _ _ h)
  · exact sub_ne_zero.mpr (coord_sep T false _ _ _ h)

theorem batch_pay (T : Table J sl n) (x : X) (a b c : Y × Z)
    (ha : H x a.1 a.2) (hb : H x b.1 b.2) (hc : H x c.1 c.2)
    (edge : ¬D2.ordered J (x,a,b,c)) :
    Triad.cleared (batch J x a) (batch J x b) (batch J x c) ≠ 0 := by
  refine mul_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero (mul_ne_zero
    (batch_ne T x a ha) (batch_ne T x b hb)) (batch_ne T x c hc)))
  exact fun h => edge ⟨⟨ha,hb,hc⟩,h⟩

structure Sources (J : Realization F H) (S : Finset P) (v : P → LocalOrder K)
    (ev : A →+* F) (D : ℝ) where
  f : X → Y × Z → Triad A
  specialize : ∀ x a, H x a.1 a.2 → Triad.send ev (f x a) = batch J x a
  pay : ∀ x a, H x a.1 a.2 → Triad.Budget S v D (Triad.send A.subtype (f x a))

variable {D : ℝ} (f : Sources J S v ev D)

def Sources.raw (x : X) (a b c : Y × Z) :=
  Triad.cleared (Triad.send A.subtype (f.f x a)) (Triad.send A.subtype (f.f x b))
    (Triad.send A.subtype (f.f x c))

theorem Sources.raw_ne (T : Table J sl n) (x : X) (a b c : Y × Z)
    (ha : H x a.1 a.2) (hb : H x b.1 b.2) (hc : H x c.1 c.2)
    (edge : ¬D2.ordered J (x,a,b,c)) : f.raw x a b c ≠ 0 := by
  apply Triad.lift_ne ev
  rw [f.specialize x a ha,f.specialize x b hb,f.specialize x c hc]
  exact batch_pay T x a b c ha hb hc edge

/-- The local analytic implication still to be supplied by simultaneous
sign change. This version needs it only for actual active triples with
nonzero cleared value (so no repeated record), not for any enlarged traces. -/
def Sources.green (s : Steps L w S B) (k : ℕ) (m : Menu I X Y Z) :=
  ∀ j i, i ∈ L → ∀ x a b c, f.raw x a b c ≠ 0 →
    m.star j i x a.1 a.2 → m.star j i x b.1 b.2 → m.star j i x c.1 c.2 →
    (v (s.place i)).filter.high (k * s.h i) (f.raw x a b c)

theorem Sources.price {m : Menu I X Y Z} {k : ℕ}
    (T : Table J sl n) (pr : productBound S v) (pos : 0 ≤ D)
    (fee : f.green s k m) (ok : ∀ j i, i ∈ L → ∀ x y z, m.star j i x y z → H x y z)
    (j : Fin 4) (x : X) (a b c : Y × Z) (edge : ¬D2.ordered J (x,a,b,c)) :
    (k:ℝ) * mass L w (fun i => m.star j i x a.1 a.2 ∧ m.star j i x b.1 b.2 ∧
      m.star j i x c.1 c.2) ≤ 156*D := by
  by_cases live : D2.live H (x,a,b,c)
  · obtain ⟨ha,hb,hc⟩ := live
    have nz := f.raw_ne T x a b c ha hb hc edge
    have u := (f.pay x a ha).fee (f.pay x b hb) (f.pay x c hc)
    exact Toll.price pr s _ u nz (Nat.cast_nonneg _) fun i hi t =>
      fee j i hi x a b c nz t.1 t.2.1 t.2.2
  have zero : mass L w (fun i => m.star j i x a.1 a.2 ∧ m.star j i x b.1 b.2 ∧
      m.star j i x c.1 c.2) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun h => live ⟨ok _ _ hi _ _ _ h.1,
      ok _ _ hi _ _ _ h.2.1,ok _ _ hi _ _ _ h.2.2⟩)
  rw [zero,mul_zero]
  positivity

namespace Local

variable (p : X → Four K) (q : Y → Four K) (r : Z → Four K)
    (M : I → X → Prop) (N : I → Y → Prop) (O : I → Z → Prop)

abbrev profile (s : Steps L w S B) (v : P → LocalOrder K) (a : P → ℝ) : Gauge I P K :=
  ⟨v,s.place,a,s.h⟩

theorem paid (T : Table J sl n) (pr : productBound S v) (pos : 0 ≤ D)
    (shift : ∑ j ∈ S, s.shift j ≤ D) (a : P → ℝ) (le : ∀ j ∈ S, a j ≤ s.shift j)
    (poles : ∀ x, Toll S v D (p x).u.1)
    {k : ℕ} (fee : f.green s k (menu (profile s v a) p q r M N O H)) :
    StarPrice (menu (profile s v a) p q r M N O H) L w J k (2000*D) := by
  refine ⟨fun _ _ _ _ _ _ h => h.1,?_,?_⟩
  · intro j x
    refine ((poles x).over s shift _ ?_).trans_eq (by ring)
    rintro i hi ⟨y,z,t⟩ u
    exact t.2.2.2.1 ((v (s.place i)).filter.down
      (sub_le_sub (le _ (s.here _ hi)) le_rfl) u)
  intro j x a₁ b c h
  exact (f.price T pr pos fee (fun _ _ _ _ _ _ t => t.1) j x a₁ b c h).trans
    (by linarith only [pos])

end Local
end
end Erdos104C4
