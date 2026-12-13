import C4Tower104

namespace Erdos104C4.Local
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B D : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}
    {axis : Bool} {k m : ℕ}

theorem enough (m : ℕ) : ∃ k, 2 < k ∧ Erdos104C3.Large m k := by
  obtain ⟨k,hk,_,hle⟩ := Erdos104C3.room m
  refine ⟨k+1,by omega,by omega,hle.trans ?_⟩
  exact mul_lt_mul_of_pos_right (by push_cast;linarith)
    (by unfold Erdos104C3.inner; positivity)

theorem penalty {T : Type*} [Fintype T] (r : I → T → Prop) (pos : ∀ i ∈ L, 0 ≤ w i)
    (h : ∀ t, mass L w (fun i => ¬r i t) ≤ D) :
    mass L w (fun i => ¬∀ t, r i t) ≤ Fintype.card T * D := by
  calc
    _ ≤ ∑ t : T, mass L w (fun i => ¬r i t) := by
      unfold mass
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      have p : ∀ t ∈ (univ : Finset T), 0 ≤ @ite ℝ (¬r i t) (Classical.propDecidable _) (w i) 0 := by
        intro t _
        split_ifs <;> first | exact pos _ hi | exact le_refl _
      split
      next a =>
        obtain ⟨t,ht⟩ := not_forall.mp a
        simpa only [if_pos ht] using single_le_sum p (mem_univ t)
      next => exact sum_nonneg p
    _ ≤ _ := by
      rw [←nsmul_eq_mul,←card_univ,←sum_const]
      exact sum_le_sum (fun i _ => h i)

theorem cap_orient {p : Pt K} (h : cap S v B p) (axis : Bool) :
    cap S v B (mirror axis p) := by
  cases axis
  · exact h
  obtain ⟨t,l,r⟩ := h.localize
  exact ⟨fun z hz => ⟨(h.outside z hz).2,(h.outside z hz).1⟩,
    t,l,fun z hz => ⟨(r z hz).1,(r z hz).2.2,(r z hz).2.1⟩⟩

abbrev CostCap (k : ℕ) (S : Finset P) (v : P → LocalOrder K) (D : ℝ) (t : Tower K) :=
  ∀ j, ∀ i < k, cap S v D (t.t j i)

theorem damage_bound {C : ℝ}
    (a : P → ℝ) (ok : ∀ p ∈ S, |a p| ≤ s.shift p)
    (shift : ∑ p ∈ S, s.shift p ≤ D) (t : Tower K)
    (cost : CostCap k S v C t) (axis : Bool) :
    mass L w (fun i => ¬tight (profile s v a) k axis i t) ≤ 8*k*1000*(D+C) := by
  let T := Fin 4 × Fin k × Bool
  let b (i : I) (z : T) :=
    let p := s.place i
    let x := t.series axis z.1 z.2.1
    let u := if z.2.2 then a p else -a p
    let y := if z.2.2 then x.1 else x.2
    (v p).filter.high (u - s.h i/1000) y
  have h (z : T) : mass L w (fun i => ¬b i z) ≤ 1000*(D+C) := by
    obtain ⟨j,l,e⟩ := z
    have g : cap S v C (t.series axis j l) := cap_orient (cost _ _ l.isLt) _
    cases e
    · apply g.right.over s shift
      intro i hi n a'
      apply n
      have p : -a (s.place i) ≤ s.shift (s.place i) := by
        linarith [(abs_le.mp (ok _ (s.here _ hi))).1]
      exact (v _).filter.down (sub_le_sub p le_rfl) a'
    · apply g.left.over s shift
      intro i hi n a'
      exact n ((v _).filter.down
        (sub_le_sub (abs_le.mp (ok _ (s.here _ hi))).2 le_rfl) a')
  have e := penalty b s.pos h
  refine (mass_mono s.pos ?_).trans (e.trans_eq ?_)
  · intro i _ hi every
    apply hi
    intro j
    exact ⟨fun l hl => every (j,⟨l,hl⟩,true),fun l hl => every (j,⟨l,hl⟩,false)⟩
  simp [T]
  ring

end
end Erdos104C4.Local
