import ChordLoss104
import Mathlib.Tactic.Ring

/-! The actual S-stage discard for a bounded-degree chord polynomial. -/

namespace UnitCircleNetwork.T4.QE.ChordLink

open Finset Chords
variable {F E X Y Z : Type} [Lean.Grind.Field F] [DecidableEq F]
  [DecidableEq E] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

omit [DecidableEq F] [Lean.Grind.Field F] in
private theorem singletonBound (b : F) : AtMost (fun x => x=b) 1 :=
  AtMost.byCode (fun _ => 0) (fun _ _ hx hy _ => hx.trans hy.symm)

omit [DecidableEq F] [DecidableEq Y] in
private theorem by_bad_values (P : Finset X) (Q : Finset Y)
    (p : X → Pt F) (q : Y → Pt F) (pj : Function.Injective p) (qj : Function.Injective q)
    (e : Finset E) (pr : E → X×Y) (prj : (e : Set E).InjOn pr)
    (onto : ∀ t ∈ e, pr t ∈ P ×ˢ Q)
    (nonzero : ∀ t ∈ e, dist2 (p (pr t).1) (q (pr t).2) ≠ 0)
    (B : F → Prop) [DecidablePred B] (d n : ℕ) (few : AtMost B d)
    (hP : P.card ≤ n) (hQ : Q.card ≤ n) :
    (e.filter (fun t => B (dist2 (p (pr t).1) (q (pr t).2)))).card^2 ≤ 3*d^2*n^3 := by
  classical
  let : DecidableEq F := Classical.decEq F
  let val := fun t : E => dist2 (p (pr t).1) (q (pr t).2)
  let bs := (e.image val).filter B
  have hbs : bs.card ≤ d := by
    have hh := few.list bs.toList bs.nodup_toList (fun b hb => (mem_filter.mp (mem_toList.mp hb)).2)
    simpa only [length_toList] using hh
  have heq : e.filter (fun t => B (val t)) = e.filter (fun t => val t ∈ bs) := by
    ext t
    simp only [mem_filter, bs, mem_image]
    exact ⟨fun h => ⟨h.1,⟨t,h.1,rfl⟩,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  change (e.filter (fun t => B (val t))).card^2 ≤ _
  rw [heq]
  refine union_loss e val bs n d hbs ?_
  intro b hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  simpa only [val] using projected_loss P Q p q pj qj e pr prj onto (val t) (nonzero t ht) n hP hQ

omit [DecidableEq Z] in
/-- On genuine partial-Latin records, failure of the S link (subject to the
nonzero chord equation) removes at most `sqrt(27)·(d+1)·n^(3/2)` in integer
squared form. The resulting record IDs and their original data are unchanged. -/
theorem actual_discard {d : ℕ} (G : PolyD F d)
    (P : Finset X) (Q : Finset Y) (R : Finset Z)
    (p : X → Pt F) (q : Y → Pt F) (r : Z → Pt F)
    (pj : Function.Injective p) (qj : Function.Injective q) (rj : Function.Injective r)
    (e : Finset E) (x : E → X) (y : E → Y) (z : E → Z)
    (xy : (e : Set E).InjOn (fun t => (x t,y t)))
    (xz : (e : Set E).InjOn (fun t => (x t,z t)))
    (yz : (e : Set E).InjOn (fun t => (y t,z t)))
    (actual : ∀ t ∈ e, x t ∈ P ∧ y t ∈ Q ∧ z t ∈ R ∧
      ∃ c, Triple (p (x t)) (q (y t)) (r (z t)) c)
    (eqG : ∀ t ∈ e, G.f (dist2 (p (x t)) (q (y t)),dist2 (p (x t)) (r (z t)))=0)
    (n : ℕ) (hP : P.card ≤ n) (hQ : Q.card ≤ n) (hR : R.card ≤ n) :
    ∃ kept : Finset E, kept ⊆ e ∧ (∀ t ∈ kept, rel G (p (x t)) (q (y t)) (r (z t))) ∧
      (e \ kept).card^2 ≤ 27*(d+1)^2*n^3 := by
  classical
  let a (t : E) := dist2 (p (x t)) (q (y t))
  let b (t : E) := dist2 (p (x t)) (r (z t))
  let c (t : E) := dist2 (q (y t)) (r (z t))
  let A := e.filter (fun t => ¬goodX G (a t) ∨ a t=4)
  let B := e.filter (fun t => ¬goodY G (b t) ∨ b t=4)
  let C := e.filter (fun t => c t=4)
  have nz (t : E) (ht : t ∈ e) : a t ≠ 0 ∧ b t ≠ 0 ∧ c t ≠ 0 := by
    obtain ⟨w,hw⟩ := (actual t ht).2.2.2
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := triple_coords hw
    unfold a b c dist2
    grind
  have hA : A.card^2 ≤ 3*(d+1)^2*n^3 :=
    by_bad_values P Q p q pj qj e (fun t => (x t,y t)) xy
      (fun t ht => mem_product.mpr ⟨(actual t ht).1,(actual t ht).2.1⟩)
      (fun t ht => (nz t ht).1) (fun u => ¬goodX G u ∨ u=4)
      (d+1) n ((finiteBadX G).union (singletonBound 4)) hP hQ
  have hB : B.card^2 ≤ 3*(d+1)^2*n^3 :=
    by_bad_values P R p r pj rj e (fun t => (x t,z t)) xz
      (fun t ht => mem_product.mpr ⟨(actual t ht).1,(actual t ht).2.2.1⟩)
      (fun t ht => (nz t ht).2.1) (fun u => ¬goodY G u ∨ u=4)
      (d+1) n ((finiteBadY G).union (singletonBound 4)) hP hR
  have hC : C.card^2 ≤ 3*(d+1)^2*n^3 :=
    by_bad_values Q R q r qj rj e (fun t => (y t,z t)) yz
      (fun t ht => mem_product.mpr ⟨(actual t ht).2.1,(actual t ht).2.2.1⟩)
      (fun t ht => (nz t ht).2.2) (fun u => u=4)
      (d+1) n ((singletonBound 4).increase (by omega)) hQ hR
  let dropped := A ∪ B ∪ C
  let kept := e \ dropped
  refine ⟨kept,sdiff_subset, ?_, ?_⟩
  · intro t ht
    have ht' := mem_sdiff.mp ht
    have nA : t ∉ A := fun s => ht'.2 (mem_union_left _ (mem_union_left _ s))
    have nB : t ∉ B := fun s => ht'.2 (mem_union_left _ (mem_union_right _ s))
    have nC : t ∉ C := fun s => ht'.2 (mem_union_right _ s)
    have ga : goodX G (a t) := Classical.byContradiction fun ne => nA (mem_filter.mpr ⟨ht'.1,Or.inl ne⟩)
    have gb : goodY G (b t) := Classical.byContradiction fun ne => nB (mem_filter.mpr ⟨ht'.1,Or.inl ne⟩)
    have a4 : a t ≠ 4 := fun h => nA (mem_filter.mpr ⟨ht'.1,Or.inr h⟩)
    have b4 : b t ≠ 4 := fun h => nB (mem_filter.mpr ⟨ht'.1,Or.inr h⟩)
    have c4 : c t ≠ 4 := fun h => nC (mem_filter.mpr ⟨ht'.1,h⟩)
    have rev : dist2 (r (z t)) (p (x t)) = b t := by unfold b dist2; grind
    exact ⟨(actual t ht'.1).2.2.2,
      ⟨by change dist2 (r (z t)) (p (x t)) ≠ 4; rw [rev]; exact b4, c4,a4⟩,
      ga,gb,eqG t ht'.1⟩
  · have hsub : e \ kept ⊆ dropped := by
      intro t h
      have he := mem_sdiff.mp h
      by_contra hn
      exact he.2 (mem_sdiff.mpr ⟨he.1,hn⟩)
    let m := max A.card (max B.card C.card)
    have hmax : m^2 ≤ 3*(d+1)^2*n^3 := by
      unfold m
      rcases le_total A.card (max B.card C.card) with hh|hh
      · rw [max_eq_right hh]
        rcases le_total B.card C.card with h|h
        · rw [max_eq_right h]; exact hC
        · rw [max_eq_left h]; exact hB
      · rw [max_eq_left hh]; exact hA
    have ha : A.card ≤ m := le_max_left _ _
    have hb : B.card ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hc : C.card ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hcount : (e \ kept).card ≤ 3*m := by
      calc
        _ ≤ dropped.card := card_le_card hsub
        _ ≤ A.card + B.card + C.card := by
          have h := card_union_le (A ∪ B) C
          have hh := card_union_le A B
          exact h.trans (Nat.add_le_add_right hh _)
        _ ≤ _ := by omega
    calc
      _ ≤ (3*m)^2 := Nat.pow_le_pow_left hcount _
      _ = 9*m^2 := by ring
      _ ≤ 9*(3*(d+1)^2*n^3) := Nat.mul_le_mul_left _ hmax
      _ = _ := by ring

end UnitCircleNetwork.T4.QE.ChordLink
#print axioms UnitCircleNetwork.T4.QE.ChordLink.actual_discard
