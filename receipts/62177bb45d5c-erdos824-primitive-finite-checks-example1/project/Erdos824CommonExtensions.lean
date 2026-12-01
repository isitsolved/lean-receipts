import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A finite form of dependent random choice. The three vertices may coincide,
so the conclusion supplies common extensions of sets of size one, two or three. -/
namespace Erdos824CommonExtensions
open Finset
open scoped BigOperators

private def tuples {β : Type*} (t : ℕ) (s : Finset β) : Finset (Fin t → β) :=
  Fintype.piFinset fun _ => s

private theorem card_tuples {β : Type*} (t : ℕ) (s : Finset β) :
    (tuples t s).card = s.card ^ t := by simp [tuples]

private theorem incidence {α β : Type*} (U : Finset α) (V : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ y ∈ V, (U.filter fun x => R x y).card) =
      ∑ x ∈ U, (V.filter fun y => R x y).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- An exact integer criterion for a set of more than w vertices such that
every triple has at least b common neighbors in V. -/
theorem dependent_choice {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (N : α → Finset β) (t b w : ℕ)
    (hN : ∀ x∈U, N x ⊆ V)
    (hmass : V.card^t * w + U.card^3 * b^t < ∑ x ∈ U, (N x).card ^ t) :
    ∃ W ⊆ U, w < W.card ∧
      ∀ x∈W, ∀ y∈W, ∀ z∈W, b ≤ ((N x ∩ N y) ∩ N z).card := by
  classical
  let T := tuples t V
  let A (g : Fin t → β) := U.filter fun x => g ∈ tuples t (N x)
  let triples := U ×ˢ (U ×ˢ U)
  let common (q : α × (α × α)) := (N q.1 ∩ N q.2.1) ∩ N q.2.2
  let bad := triples.filter fun q => (common q).card < b
  let hits (g : Fin t → β) := bad.filter fun q => g ∈ tuples t (common q)
  have hsub {s : Finset β} (hs : s ⊆ V) : tuples t s ⊆ T := by
    intro g hg
    exact Fintype.mem_piFinset.mpr fun i => hs (Fintype.mem_piFinset.mp hg i)
  have hfilter (s : Finset β) (hs : s ⊆ V) :
      (T.filter fun g => g ∈ tuples t s) = tuples t s := by
    ext g
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hg => hsub hs hg
  have ha : (∑ g ∈ T, (A g).card) = ∑ x ∈ U, (N x).card ^ t := by
    rw [show (∑ g ∈ T, (A g).card) = _ from incidence U T (fun x g => g ∈ tuples t (N x))]
    exact Finset.sum_congr rfl fun x hx => by rw [hfilter _ (hN x hx), card_tuples]
  have hb : (∑ g ∈ T, (hits g).card) ≤ U.card^3 * b^t := by
    rw [show (∑ g ∈ T, (hits g).card) = _ from incidence bad T (fun q g => g ∈ tuples t (common q))]
    calc
      _ ≤ ∑ _q ∈ bad, b^t := by
        apply Finset.sum_le_sum
        intro q hq
        have hbad := (Finset.mem_filter.mp hq).2
        have htup : (T.filter fun g => g ∈ tuples t (common q)).card ≤ (tuples t (common q)).card :=
          Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
        exact htup.trans ((card_tuples _ _).le.trans (Nat.pow_le_pow_left (Nat.le_of_lt hbad) t))
      _ = bad.card * b^t := by simp
      _ ≤ U.card^3 * b^t := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [triples]; ring)
  obtain ⟨g,hg,hlarge⟩ : ∃ g∈T, w+(hits g).card < (A g).card := by
    by_contra! h
    have hh := Finset.sum_le_sum h
    rw [ha, Finset.sum_add_distrib] at hh
    have ht : (∑ _g ∈ T, w) = V.card^t * w := by simp [T, card_tuples]
    omega
  let drops := (hits g).image Prod.fst
  let W := A g \ drops
  have hW {x} (hx : x∈W) : x∈A g := (mem_sdiff.mp hx).1
  refine ⟨W,(fun x hx => (mem_filter.mp (hW hx)).1), ?_, ?_⟩
  · have hs := Finset.card_sdiff_add_card_inter (A g) drops
    have hcap : ((A g) ∩ drops).card ≤ (hits g).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    change w < ((A g) \ drops).card
    omega
  · intro x hx y hy z hz
    by_contra! hlt
    have hxb := mem_filter.mp (hW hx)
    have hyb := mem_filter.mp (hW hy)
    have hzb := mem_filter.mp (hW hz)
    have hq : (x,y,z) ∈ bad := mem_filter.mpr
      ⟨mem_product.mpr ⟨hxb.1,mem_product.mpr ⟨hyb.1,hzb.1⟩⟩, hlt⟩
    have hhit : (x,y,z) ∈ hits g := by
      apply mem_filter.mpr
      refine ⟨hq,Fintype.mem_piFinset.mpr fun i => ?_⟩
      exact mem_inter.mpr ⟨mem_inter.mpr
        ⟨Fintype.mem_piFinset.mp hxb.2 i,Fintype.mem_piFinset.mp hyb.2 i⟩,
          Fintype.mem_piFinset.mp hzb.2 i⟩
    exact (mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hhit)

#print axioms dependent_choice
end Erdos824CommonExtensions
