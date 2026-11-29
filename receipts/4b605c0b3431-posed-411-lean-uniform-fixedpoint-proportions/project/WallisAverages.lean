import WallisTransfer
import WallisEncoding
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Archimedean

open scoped BigOperators

namespace WallisEncoding

open Finset WallisGap Filter
open scoped Topology
noncomputable section
open Classical

abbrev MarkedCode (n m : ℕ) := Code n m × Fin n

def triple {n m} (e : MarkedCode n m) : Triple n m := (e.1.1,e.1.2.1,e.2)

def relabel (n m : ℕ) : MarkedCode n m ≃ Triple n m × Equiv.Perm (Fin m) where
  toFun e := (triple e, e.1.2.2)
  invFun z := ((z.1.1, z.1.2.1, z.2), z.1.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def markedDecode {n m} (e : MarkedCode n m) : Equiv.Perm (Fin n) × Fin n := (decode e.1,e.2)

def fixed {n} (z : Equiv.Perm (Fin n) × Fin n) := z.1 z.2 = z.2

def target (n m : ℕ) : Finset (Equiv.Perm (Fin n) × Fin n) :=
  univ.filter fun z => AtDefect m z.1

/-- Mean proportion of fixed points in uniform permutations of prescribed LIS length.
The denominator counts all marked permutations satisfying the length condition. -/
def expected (n m : ℕ) : ℝ :=
  (((target n m).filter fixed).card : ℝ) / (target n m).card

lemma mark_count_lift {n m} (h : Triple n m → Prop) [DecidablePred h] :
    (univ.filter (fun e : MarkedCode n m => h (triple e))).card
     = (univ.filter h).card * Fintype.card (Equiv.Perm (Fin m)) := by
  let a := univ.filter (fun e : MarkedCode n m => h (triple e))
  let b := (univ.filter h) ×ˢ (univ : Finset (Equiv.Perm (Fin m)))
  have hmap : a.map (relabel n m).toEmbedding = b := by
    ext x
    obtain ⟨e,rfl⟩ := (relabel n m).surjective x
    simp [a,b,relabel,triple]
  rw [← Finset.card_univ, ← Finset.card_product]
  exact (Finset.card_map (relabel n m).toEmbedding).symm.trans (congrArg Finset.card hmap)

lemma mark_count_lift_left {n m} (h : Code n m → Prop) [DecidablePred h] :
    (univ.filter fun e : MarkedCode n m => h e.1).card
      = (univ.filter h).card * n := by
  rw [show (univ : Finset (MarkedCode n m)) = univ ×ˢ univ from rfl,
    filter_product_left, card_product, card_univ, Fintype.card_fin]

lemma count_marked {n m} :
    Fintype.card (MarkedCode n m) = Fintype.card (Triple n m) * Fintype.card (Equiv.Perm (Fin m)) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (relabel n m)

lemma fixed_on_good {n m} (e : MarkedCode n m) (h : DisjointTriple (triple e)) :
    fixed (markedDecode e) ↔ MatchingRank (triple e) :=
  fixed_iff_matchingRank e.1 e.2 h.2.1 h.2.2

def frequency {α} (s : Finset α) (h : α → Prop) : ℝ :=
  ((s.filter h).card : ℝ) / s.card

lemma sum_indicator {α} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1:ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [card_filter]
  push_cast
  rfl

/-- Discarding an exceptional subset gives a quantitative estimate for any event
whose numerator is determined on the complement. -/
theorem ratio_from_restriction {α} (s : Finset α) (a b c : α → Prop)
    (hat : ∀ x ∈ s, a x → (b x ↔ c x)) (W : ℝ) (hw₀ : 0 ≤ W) (hw₁ : W ≤ 1)
    (ratio : (((s.filter fun x => a x ∧ c x).card : ℝ)) = ((s.filter a).card : ℝ) * W)
    (hs : s.Nonempty) :
    |frequency s b - W| ≤ ((s.filter fun x => ¬a x).card : ℝ)/s.card := by
  let good := s.filter fun x => a x ∧ c x
  let bad := s.filter fun x => ¬a x
  have lo : good ⊆ s.filter b := by
    intro x hx
    obtain ⟨hsx,hax,hcx⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hsx,(hat x hsx hax).2 hcx⟩
  have up : s.filter b ⊆ good ∪ bad := by
    intro x hx
    obtain ⟨hsx,hbx⟩ := mem_filter.1 hx
    by_cases hax : a x
    · exact mem_union_left _ (mem_filter.2 ⟨hsx,hax,(hat x hsx hax).1 hbx⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hsx,hax⟩)
  have hLo : (good.card : ℝ) ≤ (s.filter b).card := by exact_mod_cast card_le_card lo
  have hUp : ((s.filter b).card : ℝ) ≤ good.card + bad.card := by
    exact_mod_cast (card_le_card up).trans (card_union_le good bad)
  have eqNat : (s.filter a).card + bad.card = s.card := by
    exact Finset.filter_card_add_filter_neg_card_eq_card _
  have eqReal : ((s.filter a).card : ℝ) + bad.card = s.card := by exact_mod_cast eqNat
  have pos : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  have non : (0:ℝ) ≤ bad.card := Nat.cast_nonneg _
  change (good.card : ℝ) = _ at ratio
  change |((s.filter b).card:ℝ) / s.card - W| ≤ (bad.card:ℝ) / s.card
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos, abs_le]
  constructor <;> nlinarith [mul_nonneg non hw₀, mul_nonneg non (sub_nonneg.mpr hw₁)]


lemma transfer_marked {n m : ℕ} (hm : m ≤ n) (hp : (target n m).Nonempty) :
    |expected n m - frequency (univ : Finset (MarkedCode n m)) (fun e => fixed (markedDecode e))|
      ≤ ((univ.filter (fun c : Code n m => ¬Separated c.1 c.2.1)).card : ℝ) /
          Fintype.card (Code n m) := by
  let e : Finset (MarkedCode n m) := univ
  let good : MarkedCode n m → Prop := fun z => Separated z.1.1 z.1.2.1
  let g := e.filter good
  have into : g.image markedDecode ⊆ target n m := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨mem_univ _,defect_of_separated _ (mem_filter.1 hv).2⟩
  have inj : Set.InjOn markedDecode (↑g : Set (MarkedCode n m)) := by
    intro x hx y hy heq
    exact Prod.ext (decode_unique x.1 y.1 (mem_filter.1 hx).2 (congrArg Prod.fst heq)) (congrArg (fun z : Equiv.Perm (Fin n) × Fin n => z.2) heq)
  have onto : target n m ⊆ e.image markedDecode := by
    intro z hz
    obtain ⟨c,hc⟩ := exists_code hm z.1 (mem_filter.1 hz).2
    exact mem_image.2 ⟨(c,z.2),mem_univ _,Prod.ext hc rfl⟩
  have h := WallisTransfer.mean_transfer e g (target n m) markedDecode
    (fun x => if fixed x then 1 else 0) (filter_subset _ _) hp into inj onto
    (fun x => by dsimp only; split <;> norm_num) (fun x => by dsimp only; split <;> norm_num)
  rw [sum_indicator, sum_indicator] at h
  have d : g.card + (e.filter (fun z => ¬good z)).card = e.card :=
    filter_card_add_filter_neg_card_eq_card _
  have d' : (e.card : ℝ) - g.card = (e.filter (fun z => ¬good z)).card := by
    have de : (g.card : ℝ) + (e.filter (fun z => ¬good z)).card = e.card := by exact_mod_cast d
    linarith
  rw [d', show (e.filter fun z => ¬good z).card = _ from
    mark_count_lift_left (fun c : Code n m => ¬Separated c.1 c.2.1)] at h
  change |_ - _| ≤ _ at h
  have cardE : e.card = Fintype.card (Code n m)*n := by simp [e,MarkedCode]
  rw [cardE, Nat.cast_mul, Nat.cast_mul] at h
  have hn : n ≠ 0 := by
    obtain ⟨z,hz⟩ := hp
    exact Nat.ne_of_gt z.2.pos
  unfold expected frequency
  change |_ - _ / (e.card : ℝ)| ≤ _
  rw [cardE,Nat.cast_mul]
  simpa only [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)] using h

lemma exists_marked {n m : ℕ} (hm : m ≤ n) (hn : 0 < n) : (univ : Finset (MarkedCode n m)).Nonempty := by
  obtain ⟨a,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m) (by simpa using hm)
  let A : SubsetOfSize n m := ⟨a,ha⟩
  exact ⟨((A,A,Equiv.refl _),⟨0,hn⟩),mem_univ _⟩

end
end WallisEncoding
