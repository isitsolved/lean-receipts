import PlanarTreewidth.Statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Path

/-!
# Incidence and sweep orders
-/

set_option linter.unusedSectionVars false

-- Planar.RotationEuler
section
/-!
# Euler's inequality for two permutations

Adapted from Tom C. van der Zanden, PlanarTw2/PartI/Disc.lean
and PlanarTw2/PartI/Euler.lean. Only the permutation facts are needed.
The maps below allow fixed points of the edge involution.
-/

namespace Planar.Rotation

open Equiv

section Permutation

variable {D : Type}

lemma perm_inv_apply_self (f : Perm D) (x : D) : f⁻¹ (f x) = x := by
  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

lemma perm_apply_inv_self (f : Perm D) (x : D) : f (f⁻¹ x) = x := by
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

lemma orbitRel_zpowers_iff (g : Perm D) (x y : D) :
    MulAction.orbitRel (Subgroup.zpowers g) D x y ↔ ∃ k : ℤ, (g ^ k) y = x := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩, rfl⟩

/-- Conjugate permutations have the same number of orbits. -/
lemma numOrbits_conj (g e : Perm D) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (e * g * e⁻¹)) D) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers g) D) := by
  symm
  refine Nat.card_congr (Quotient.congr e fun x y => ?_)
  rw [orbitRel_zpowers_iff, orbitRel_zpowers_iff]
  refine exists_congr fun k => ?_
  rw [_root_.conj_zpow, Perm.mul_apply, Perm.mul_apply, perm_inv_apply_self]
  exact ⟨fun h => h ▸ rfl, fun h => e.injective h⟩

end Permutation

section Join

variable {D : Type}

/-- `r` with the classes of `x` and `y` merged. -/
def joinRel (r : Setoid D) (x y : D) : Setoid D where
  r a b := r a b ∨ ((r a x ∨ r a y) ∧ (r b x ∨ r b y))
  iseqv := by
    refine ⟨fun a => Or.inl (r.refl a), fun h => ?_, fun {a b c} hab hbc => ?_⟩
    · rcases h with h | h
      · exact Or.inl (r.symm h)
      · exact Or.inr ⟨h.2, h.1⟩
    · have tr : ∀ {u v}, r u v → (r v x ∨ r v y) → (r u x ∨ r u y) := fun huv h =>
        h.imp (r.trans huv) (r.trans huv)
      rcases hab with hab | hab <;> rcases hbc with hbc | hbc
      · exact Or.inl (r.trans hab hbc)
      · exact Or.inr ⟨tr hab hbc.1, hbc.2⟩
      · exact Or.inr ⟨hab.1, tr (r.symm hbc) hab.2⟩
      · exact Or.inr ⟨hab.1, hbc.2⟩

lemma joinRel_link (r : Setoid D) (x y : D) : joinRel r x y x y :=
  Or.inr ⟨Or.inl (r.refl x), Or.inr (r.refl y)⟩

lemma le_joinRel (r : Setoid D) (x y : D) {a b : D} (h : r a b) : joinRel r x y a b := Or.inl h

lemma joinRel_le {r t : Setoid D} {x y : D} (hle : ∀ a b, r a b → t a b) (hxy : t x y) :
    ∀ a b, joinRel r x y a b → t a b := by
  rintro a b (h | ⟨ha, hb⟩)
  · exact hle a b h
  · have ha' : t a x := ha.elim (hle a x) fun h => t.trans (hle a y h) (t.symm hxy)
    have hb' : t b x := hb.elim (hle b x) fun h => t.trans (hle b y h) (t.symm hxy)
    exact t.trans ha' (t.symm hb')

variable [Finite D]

/-- A coarser setoid has at most as many classes. -/
lemma card_quot_le_of_le {r s : Setoid D} (h : ∀ a b, r a b → s a b) :
    Nat.card (Quotient s) ≤ Nat.card (Quotient r) := by
  refine Nat.card_le_card_of_surjective
    (Quotient.lift (fun a => (Quotient.mk s a)) fun a b hab => Quotient.sound (h a b hab)) ?_
  intro q
  induction q using Quotient.ind with
  | _ a => exact ⟨Quotient.mk r a, rfl⟩

/-- Merging two classes removes at most one class. -/
lemma card_le_joinRel_add_one (r : Setoid D) (x y : D) :
    Nat.card (Quotient r) ≤ Nat.card (Quotient (joinRel r x y)) + 1 := by
  classical
  let g : Quotient r → Quotient (joinRel r x y) :=
    Quotient.lift (fun a => Quotient.mk (joinRel r x y) a) fun a b hab =>
      Quotient.sound (le_joinRel r x y hab)
  let f : Quotient r → Option (Quotient (joinRel r x y)) := fun q =>
    if q = Quotient.mk r x then none else some (g q)
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    induction q₁ using Quotient.ind with
    | _ a =>
    induction q₂ using Quotient.ind with
    | _ b =>
    by_cases ha : Quotient.mk r a = Quotient.mk r x <;>
      by_cases hb : Quotient.mk r b = Quotient.mk r x <;> simp only [f, ha, hb] at h
    · rw [ha, hb]
    · cases h
    · cases h
    · have hab : joinRel r x y a b := Quotient.exact (Option.some_injective _ h)
      rcases hab with hab | ⟨hax | hay, hbx | hby⟩
      · exact Quotient.sound hab
      · exact absurd (Quotient.sound hax) ha
      · exact absurd (Quotient.sound hax) ha
      · exact absurd (Quotient.sound hbx) hb
      · exact Quotient.sound (r.trans hay (r.symm hby))
  have hle := Nat.card_le_card_of_injective f hf
  let _ := Fintype.ofFinite (Quotient (joinRel r x y))
  rwa [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option,
    ← Nat.card_eq_fintype_card] at hle

/-- Merging two different classes removes a class. -/
lemma card_joinRel_lt {r : Setoid D} {x y : D} (h : ¬ r x y) :
    Nat.card (Quotient (joinRel r x y)) < Nat.card (Quotient r) := by
  classical
  have := Fintype.ofFinite D
  let g : Quotient r → Quotient (joinRel r x y) :=
    Quotient.lift (fun a => Quotient.mk (joinRel r x y) a) fun a b hab =>
      Quotient.sound (le_joinRel r x y hab)
  have hs : Function.Surjective g := by
    intro q
    induction q using Quotient.ind with
    | _ a => exact ⟨Quotient.mk r a, rfl⟩
  have hni : ¬ Function.Injective g := fun hi =>
    h (Quotient.exact (hi (Quotient.sound (joinRel_link r x y) : g (Quotient.mk r x) =
      g (Quotient.mk r y))))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective g hs hni

end Join

section Orbits

variable {D : Type}

/-- The orbits of a permutation `g`. -/
abbrev orb (g : Perm D) : Setoid D := MulAction.orbitRel (Subgroup.zpowers g) D

lemma orb_apply (g : Perm D) (z : D) : orb g (g z) z :=
  (orbitRel_zpowers_iff g _ _).2 ⟨1, by simp⟩

/-- The orbits of `g` lie in every equivalence closed under `g`. -/
lemma orb_le {g : Perm D} {t : Setoid D} (h : ∀ z, t (g z) z) : ∀ a b, orb g a b → t a b := by
  intro a b hab
  obtain ⟨k, rfl⟩ := (orbitRel_zpowers_iff g a b).1 hab
  clear hab
  induction k using Int.induction_on with
  | zero => exact t.refl _
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact t.trans (h _) ih
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
    have h1 := h (g⁻¹ ((g ^ (-(k : ℤ))) b))
    rw [perm_apply_inv_self] at h1
    exact t.trans (t.symm h1) ih

/-- The orbits of the group generated by `S` lie in every equivalence closed under `S`. -/
lemma closure_orbit_le {S : Set (Perm D)} {t : Setoid D} (h : ∀ g ∈ S, ∀ z, t (g z) z) :
    ∀ a b, MulAction.orbitRel (Subgroup.closure S) D a b → t a b := by
  intro a b hab
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
  obtain ⟨⟨g, hg⟩, rfl⟩ := hab
  show t (g b) b
  induction hg using Subgroup.closure_induction generalizing b with
  | mem g hg => exact h g hg b
  | one => exact t.refl _
  | mul g₁ g₂ _ _ h₁ h₂ => exact t.trans (h₁ _) (h₂ b)
  | inv g _ hg =>
    have := hg (g⁻¹ b)
    rw [perm_apply_inv_self] at this
    exact t.symm this

lemma closure_orbit_apply {S : Set (Perm D)} {g : Perm D} (hg : g ∈ Subgroup.closure S) (z : D) :
    MulAction.orbitRel (Subgroup.closure S) D (g z) z := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨⟨g, hg⟩, rfl⟩

variable [DecidableEq D]

/-- `π` and `π · (x y)` have the same orbits once `x` and `y` are merged (one inclusion). -/
lemma join_orb_mul_swap_le (π : Perm D) (x y : D) :
    ∀ a b, joinRel (orb (π * swap x y)) x y a b → joinRel (orb π) x y a b := by
  refine joinRel_le (orb_le fun z => ?_) (joinRel_link _ x y)
  rw [Perm.mul_apply]
  by_cases hx : z = x
  · subst hx
    rw [swap_apply_left]
    exact (joinRel _ z y).trans (le_joinRel _ _ _ (orb_apply π y)) ((joinRel _ z y).symm
      (joinRel_link _ z y))
  by_cases hy : z = y
  · subst hy
    rw [swap_apply_right]
    exact (joinRel _ x z).trans (le_joinRel _ _ _ (orb_apply π x)) (joinRel_link _ x z)
  · rw [swap_apply_of_ne_of_ne hx hy]
    exact le_joinRel _ _ _ (orb_apply π z)

lemma join_orb_le_mul_swap (π : Perm D) (x y : D) :
    ∀ a b, joinRel (orb π) x y a b → joinRel (orb (π * swap x y)) x y a b := by
  have := join_orb_mul_swap_le (π * swap x y) x y
  rwa [mul_assoc, swap_mul_self, mul_one] at this

lemma card_join_orb_mul_swap (π : Perm D) (x y : D) [Finite D] :
    Nat.card (Quotient (joinRel (orb (π * swap x y)) x y)) =
      Nat.card (Quotient (joinRel (orb π) x y)) :=
  le_antisymm (card_quot_le_of_le (join_orb_le_mul_swap π x y))
    (card_quot_le_of_le (join_orb_mul_swap_le π x y))

/-- If `x` and `y` lie in different orbits of `π`, they lie in the same orbit of `π · (x y)`. -/
lemma orb_mul_swap_of_not [Finite D] (π : Perm D) {x y : D} (h : ¬ orb π x y) :
    orb (π * swap x y) x y := by
  set π' := π * swap x y
  have hfin : y ∈ Function.periodicPts π := by
    have hpos : 0 < orderOf π := orderOf_pos π
    refine ⟨orderOf π, hpos, ?_⟩
    show (⇑π)^[orderOf π] y = y
    rw [Perm.iterate_eq_pow, pow_orderOf_eq_one, Perm.one_apply]
  set p := Function.minimalPeriod π y
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hfin
  have key : ∀ j, j < p → (π' ^ (j + 1)) x = (π ^ (j + 1)) y := by
    intro j
    induction j with
    | zero => intro _; simp [π', swap_apply_left]
    | succ j ih =>
      intro hj
      have hx : (π ^ (j + 1)) y ≠ x := fun he =>
        h ((orbitRel_zpowers_iff π x y).2 ⟨(j + 1 : ℕ), by rw [zpow_natCast, he]⟩)
      have hy : (π ^ (j + 1)) y ≠ y := by
        have := Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := π) (x := y)
          (n := j + 1) (by omega) (by omega)
        rwa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow] at this
      rw [pow_succ' π' (j + 1), Perm.mul_apply, ih (by omega)]
      rw [show π' ((π ^ (j + 1)) y) = π (swap x y ((π ^ (j + 1)) y)) from rfl,
        swap_apply_of_ne_of_ne hx hy, ← Perm.mul_apply, ← pow_succ']
  have hend := key (p - 1) (by omega)
  rw [Nat.sub_add_cancel hp] at hend
  have hper : (π ^ p) y = y := by
    have := Function.isPeriodicPt_minimalPeriod π y
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow] at this
  rw [hper] at hend
  exact (orb π').symm ((orbitRel_zpowers_iff π' y x).2 ⟨(p : ℕ), by rw [zpow_natCast, hend]⟩)

end Orbits

section Euler

variable {D : Type}

/-- The number of orbits of a permutation. -/
noncomputable abbrev cyc (g : Perm D) : ℕ := Nat.card (Quotient (orb g))

/-- The number of orbits of the group generated by `σ` and `α` (connected components). -/
noncomputable abbrev comps (σ α : Perm D) : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (Subgroup.closure {σ, α}) D))

lemma mem_closure_left (σ α : Perm D) : σ ∈ Subgroup.closure ({σ, α} : Set (Perm D)) :=
  Subgroup.subset_closure (by simp)

lemma mem_closure_right (σ α : Perm D) : α ∈ Subgroup.closure ({σ, α} : Set (Perm D)) :=
  Subgroup.subset_closure (by simp)

section Surgery

variable [Finite D] [DecidableEq D]

theorem cyc_swap_le (π : Perm D) (x y : D) : cyc (π * swap x y) ≤ cyc π + 1 := by
  have e1 := card_le_joinRel_add_one (orb (π * swap x y)) x y
  have e2 := card_join_orb_mul_swap π x y
  have e3 : Nat.card (Quotient (joinRel (orb π) x y)) ≤ cyc π :=
    card_quot_le_of_le (fun _ _ h => le_joinRel _ x y h)
  unfold cyc at *
  omega

theorem le_cyc_swap (π : Perm D) (x y : D) : cyc π ≤ cyc (π * swap x y) + 1 := by
  simpa only [mul_assoc, swap_mul_self, mul_one] using cyc_swap_le (π * swap x y) x y

theorem cyc_merge (π : Perm D) {x y : D} (h : ¬ orb π x y) :
    cyc (π * swap x y) + 1 = cyc π := by
  have hxy := orb_mul_swap_of_not π h
  have e1 : cyc (π * swap x y) ≤ Nat.card (Quotient (joinRel (orb (π * swap x y)) x y)) :=
    card_quot_le_of_le (joinRel_le (fun a b h' => h') hxy)
  have e2 := card_join_orb_mul_swap π x y
  have e3 := card_joinRel_lt h
  have e4 := le_cyc_swap π x y
  unfold cyc at *
  omega

theorem merge_contains (π : Perm D) {x y : D} (h : ¬ orb π x y) :
    ∀ a b, orb π a b → orb (π * swap x y) a b := by
  intro a b hab
  exact joinRel_le (fun _ _ h' => h') (orb_mul_swap_of_not π h) _ _
    (join_orb_le_mul_swap π x y a b (le_joinRel _ _ _ hab))

/-- The Euler deficit cannot decrease when joining two distinct
edge permutation orbits. This is the induction step of the older proof,
factored out to allow its use for edge deletions. -/
theorem join_deficit (σ β : Perm D) {x y : D} (h : ¬ orb β x y) :
    cyc (β * swap x y) + cyc (σ * (β * swap x y)) + 2 * comps σ β ≤
      cyc β + cyc (σ * β) + 2 * comps σ (β * swap x y) := by
  have hA := cyc_merge β h
  have hF := cyc_swap_le (σ * β) x y
  rw [← mul_assoc σ]
  let R := MulAction.orbitRel (Subgroup.closure ({σ, β} : Set (Perm D))) D
  have hr : ∀ a b, MulAction.orbitRel
      (Subgroup.closure ({σ, β * swap x y} : Set (Perm D))) D a b →
      joinRel R x y a b := by
    refine closure_orbit_le ?_
    rintro g (rfl | rfl) z
    · exact le_joinRel _ x y (closure_orbit_apply (mem_closure_left g β) z)
    · have hβ : ∀ a b, orb β a b → R a b :=
        orb_le fun w => closure_orbit_apply (mem_closure_right σ β) w
      exact joinRel_le (fun a b h' => le_joinRel _ x y (hβ a b h')) (joinRel_link _ x y) _ _
        (join_orb_mul_swap_le β x y _ z (le_joinRel _ x y (orb_apply _ z)))
  have hC : Nat.card (Quotient (joinRel R x y)) ≤ comps σ (β * swap x y) :=
    card_quot_le_of_le hr
  by_cases hR : R x y
  · have : comps σ β ≤ comps σ (β * swap x y) :=
      le_trans (card_quot_le_of_le (joinRel_le (fun a b h' => h') hR)) hC
    omega
  · have hnot : ¬ orb (σ * β) x y := fun h' => hR (orb_le (fun z =>
        closure_orbit_apply (Subgroup.mul_mem _ (mem_closure_left σ β)
          (mem_closure_right σ β)) z) x y h')
    have hF' := cyc_merge (σ * β) hnot
    have : comps σ β ≤ comps σ (β * swap x y) + 1 :=
      le_trans (card_le_joinRel_add_one R x y) (Nat.add_le_add_right hC 1)
    omega

end Surgery

theorem not_orb_fixed {π : Perm D} {x y : D} (h : π x = x) (hxy : y ≠ x) :
    ¬ orb π x y := by
  intro h'
  obtain ⟨k, hk⟩ := (orbitRel_zpowers_iff π y x).1 ((orb π).symm h')
  exact hxy (hk.symm.trans (Perm.zpow_apply_eq_self_of_apply_eq_self h k))

/-- **Euler inequality** (genus ≥ 0) for hypermaps. -/
theorem euler_ineq [Fintype D] [DecidableEq D] (σ α : Perm D) :
    cyc σ + cyc α + cyc (σ * α) ≤ Fintype.card D + 2 * comps σ α := by
  -- strong induction on the number of points moved by `α`
  induction hn : (Finset.univ.filter fun z => α z ≠ z).card using Nat.strong_induction_on
    generalizing α with
  | _ n ih =>
  by_cases hfix : ∀ z, α z = z
  · have hα : α = 1 := Equiv.ext hfix
    subst hα
    rw [mul_one]
    have h1 : cyc (1 : Perm D) ≤ Fintype.card D := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    have h2 : cyc σ ≤ comps σ 1 := card_quot_le_of_le (closure_orbit_le (t := orb σ) (by
      rintro g (rfl | rfl) z
      · exact orb_apply g z
      · exact (orb σ).refl _))
    omega
  push Not at hfix
  obtain ⟨x, hx⟩ := hfix
  set y := α⁻¹ x with hy_def
  have hyx : y ≠ x := by
    intro h
    apply hx
    have : α y = x := perm_apply_inv_self α x
    rw [h] at this
    exact this
  set α' := α * swap x y with hα'
  have hα'x : α' x = x := by
    rw [hα', Perm.mul_apply, swap_apply_left, hy_def, perm_apply_inv_self]
  have hαeq : α = α' * swap x y := by rw [hα', mul_assoc, swap_mul_self, mul_one]
  -- `α'` moves fewer points
  have hlt : (Finset.univ.filter fun z => α' z ≠ z).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro hz'
      apply hz
      by_cases h1 : z = x
      · subst h1; exact hα'x
      by_cases h2 : z = y
      · exfalso; subst h2; exact hyx (by
          have := perm_apply_inv_self α x
          rw [← hy_def] at this
          rw [this] at hz'; exact hz'.symm)
      · rw [hα', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, hz']
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hα'x
  have IH := ih _ hlt α' rfl
  have hdef := join_deficit σ α' (not_orb_fixed hα'x hyx)
  rw [← hαeq] at hdef
  omega

end Euler

end Planar.Rotation
end

-- Planar.RotationSurgery
section
/-!
# Edge deletion and contraction without changing the dart type

Each fixed point of the involution represents an unused position in a
vertex rotation. Removing an edge turns both its darts into such positions.
Contracting an edge with distinct ends also splices the two rotations.
The Euler equality is preserved in either case.
-/

namespace Planar.Rotation
open Equiv

variable {D : Type}

/-- Joint orbits are the components of the map. -/
abbrev conn (σ α : Perm D) : Setoid D :=
  MulAction.orbitRel (Subgroup.closure ({σ,α} : Set (Perm D))) D

def Flat [Fintype D] (σ α : Perm D) : Prop :=
  cyc σ + cyc α + cyc (σ * α) = Fintype.card D + 2 * comps σ α

theorem orb_in_conn (σ α : Perm D) : ∀ a b, orb σ a b → conn σ α a b :=
  orb_le fun z => closure_orbit_apply (mem_closure_left σ α) z

theorem vert_in_conn (σ α : Perm D) (z : D) : conn σ α (σ z) z :=
  closure_orbit_apply (mem_closure_left σ α) z

theorem edge_in_conn (σ α : Perm D) (z : D) : conn σ α (α z) z :=
  closure_orbit_apply (mem_closure_right σ α) z

theorem orb_const {A : Type*} {σ : Perm D} {f : D → A}
    (h : ∀ a, f (σ a) = f a) : ∀ a b, orb σ a b → f a = f b :=
  orb_le (t := Setoid.ker f) h

variable [DecidableEq D] {σ α : Perm D} {x y : D}

theorem swap_related {r : Setoid D} (h : r x y) (a : D) : r (swap x y a) a := by
  by_cases hx : a = x
  · rw [hx, swap_apply_left]
    exact r.symm h
  by_cases hy : a = y
  · rw [hy, swap_apply_right]
    exact h
  rw [swap_apply_of_ne_of_ne hx hy]

theorem swap_commute (α : Perm D) (h : α x = y) (h' : α y = x) :
    swap x y * α = α * swap x y := by
  ext a
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases h₁ : a = x
  · simp [h₁,h,h']
  by_cases h₂ : a = y
  · simp [h₂,h,h']
  have hx : α a ≠ x := fun ha => h₂ (α.injective (ha.trans h'.symm))
  have hy : α a ≠ y := fun ha => h₁ (α.injective (ha.trans h.symm))
  rw [swap_apply_of_ne_of_ne hx hy,swap_apply_of_ne_of_ne h₁ h₂]

theorem inactive_left (h : α y = x) : (α * swap x y) x = x := by
  rw [Perm.mul_apply, swap_apply_left, h]

theorem inactive_right (h : α x = y) : (α * swap x y) y = y := by
  rw [Perm.mul_apply, swap_apply_right, h]

theorem erase_inv (hα : Function.Involutive α) (h : α x = y) :
    Function.Involutive (α * swap x y : Perm D) := by
  have h' : α y = x := h ▸ hα x
  intro z
  rw [← Perm.mul_apply, mul_assoc, ← mul_assoc (swap x y),
    swap_commute α h h', mul_assoc, swap_mul_self, mul_one, Perm.mul_apply, hα]

theorem contracted_faces (σ : Perm D) (h : α x = y) (h' : α y = x) :
    σ * swap x y * (α * swap x y) = σ * α := by
  rw [mul_assoc, ← mul_assoc (swap x y), swap_commute α h h', mul_assoc α,
      swap_mul_self,mul_one]

variable [Fintype D]

theorem cyc_erase (hne : y ≠ x) (h : α y = x) :
    cyc (α * swap x y) = cyc α + 1 := by
  have h' := cyc_merge (α * swap x y) (not_orb_fixed (inactive_left h) hne)
  simpa only [mul_assoc,swap_mul_self,mul_one] using h'.symm

theorem Flat.delete (hf : Flat σ α) (hne : y ≠ x) (h : α y = x) :
    Flat σ (α * swap x y) := by
  have hd := join_deficit σ (α * swap x y) (not_orb_fixed (inactive_left h) hne)
  rw [mul_assoc, swap_mul_self,mul_one] at hd
  have he := euler_ineq σ (α * swap x y)
  unfold Flat at *
  omega

theorem contract_components (α : Perm D) (hxy : ¬ orb σ x y) :
    comps (σ * swap x y) (α * swap x y) ≤ comps σ α := by
  let r := conn (σ * swap x y) (α * swap x y)
  have he : r x y := orb_in_conn _ _ _ _ (orb_mul_swap_of_not σ hxy)
  have hs : ∀ a, r (σ a) a :=
    fun a => orb_in_conn _ _ _ _ (merge_contains σ hxy _ _ (orb_apply σ a))
  have ha (a : D) : r (α a) a := by
    have hh := edge_in_conn (σ * swap x y) (α * swap x y) (swap x y a)
    rw [Perm.mul_apply,swap_apply_self] at hh
    exact r.trans hh (swap_related he a)
  refine card_quot_le_of_le (closure_orbit_le ?_)
  rintro g (rfl | rfl) z
  · exact hs z
  · exact ha z

theorem Flat.contract (hf : Flat σ α) (hxy : ¬ orb σ x y) (h : α x = y) (h' : α y = x) :
    Flat (σ * swap x y) (α * swap x y) := by
  have hn : y ≠ x := fun hy => hxy (hy ▸ (orb σ).refl y)
  have hc := contract_components α hxy
  have hv := cyc_merge σ hxy
  have he := cyc_erase hn h'
  have hu := euler_ineq (σ * swap x y) (α * swap x y)
  unfold Flat at *
  rw [contracted_faces σ h h'] at hu ⊢
  omega

end Planar.Rotation
end

-- Planar.RotationTrim
section
/-!
# Restricting an Euler equality to a system of darts

Keeping a subset of the edges is done in two steps. Deletion fixes
the discarded slots in the edge permutation. Then we detach each
discarded slot from its vertex cycle, preserving the relative order
of the other darts. The isolated slots can be ignored in all counts.
-/

namespace Planar.Rotation
open Equiv Set

variable {D : Type} [Fintype D] {σ α : Perm D}

theorem Flat.symm (h : Flat σ α) : Flat α σ := by
  have hc : comps σ α = comps α σ := by
    unfold comps
    rw [Set.pair_comm]
  have hf : cyc (α * σ) = cyc (σ * α) := by
    have := numOrbits_conj (σ * α) α
    rw [← mul_assoc, mul_assoc (α * σ), mul_inv_cancel, mul_one] at this
    exact this
  unfold Flat at *
  rw [hf, ← hc, add_comm (cyc α)]
  exact h

theorem maximal_cycles (p : Perm D → Prop) (h : ∃ ρ, p ρ) :
    ∃ ρ, p ρ ∧ ∀ π, p π → cyc π ≤ cyc ρ := by
  classical
  have hc (π : Perm D) : cyc π ≤ Nat.card D :=
    Nat.card_le_card_of_surjective (Quotient.mk (orb π)) Quotient.mk_surjective
  let q (k : ℕ) := ∃ π, p π ∧ Nat.card D - cyc π = k
  obtain ⟨ρ,hρ⟩ := h
  have hs : ∃ k, q k := ⟨_,ρ,hρ,rfl⟩
  obtain ⟨τ,hτ,ht⟩ := Nat.find_spec hs
  refine ⟨τ,hτ,?_⟩
  intro π hπ
  have hm := Nat.find_min' hs (show q (Nat.card D - cyc π) from ⟨π,hπ,rfl⟩)
  have := hc π
  have := hc τ
  omega

theorem Flat.delete_outside (h : Flat σ α) (hi : Function.Involutive α)
    (s : Set D) (hs : ∀ a ∈ s, α a ∈ s) :
    ∃ β : Perm D, Flat σ β ∧ Function.Involutive β ∧
      (∀ a ∈ s, β a = α a) ∧ ∀ a ∉ s, β a = a := by
  classical
  obtain ⟨β,⟨hf,hb,hk⟩,hm⟩ := maximal_cycles
    (fun β => Flat σ β ∧ Function.Involutive β ∧ ∀ a ∈ s, β a = α a)
    ⟨α,h,hi,fun _ _ => rfl⟩
  refine ⟨β,hf,hb,hk,?_⟩
  intro x hx
  by_contra hn
  have hp := hm (β * swap x (β x)) ⟨hf.delete hn (hb x),erase_inv hb rfl,by
    intro a ha
    have h₁ : a ≠ x := fun e => hx (e ▸ ha)
    have h₂ : a ≠ β x := by
      intro he
      have hh := hs a ha
      rw [← hk a ha,he,hb] at hh
      exact hx hh
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne h₁ h₂,hk a ha]⟩
  rw [cyc_erase hn (hb x)] at hp
  omega

variable [DecidableEq D]

omit [Fintype D] in
theorem orb_detach {x y : D} (h : σ y = x) {a b : D} (ha : a ≠ x) (hb : b ≠ x) :
    orb (σ * swap x y) a b ↔ orb σ a b := by
  let r := orb (σ * swap x y)
  constructor
  · have hy : orb σ x y := h ▸ orb_apply σ y
    exact orb_le (g := σ * swap x y) (t := orb σ)
      (fun z => (orb σ).trans (orb_apply σ _) (swap_related hy z)) _ _
  · intro h'
    have hk := join_orb_le_mul_swap σ x y a b (le_joinRel (orb σ) x y h')
    rcases hk with h' | ⟨h₁,h₂⟩
    · exact h'
    have h₃ : ¬r a x := fun h'' => not_orb_fixed (inactive_left h) ha (r.symm h'')
    have h₄ : ¬r b x := fun h'' => not_orb_fixed (inactive_left h) hb (r.symm h'')
    exact r.trans (h₁.resolve_left h₃) (r.symm (h₂.resolve_left h₄))

theorem Flat.detach_outside (h : Flat σ α) (s : Set D) :
    ∃ ρ : Perm D, Flat ρ α ∧ (∀ a ∈ s, ∀ b ∈ s, orb ρ a b ↔ orb σ a b) ∧
      ∀ a ∉ s, ρ a = a := by
  classical
  obtain ⟨ρ,⟨hf,hk⟩,hm⟩ := maximal_cycles
    (fun ρ => Flat ρ α ∧ ∀ a ∈ s, ∀ b ∈ s, orb ρ a b ↔ orb σ a b)
    ⟨σ,h,fun _ _ _ _ => Iff.rfl⟩
  refine ⟨ρ,hf,hk,?_⟩
  intro x hx
  by_contra hn
  have he : ρ (ρ⁻¹ x) = x := perm_apply_inv_self ρ x
  have hy : ρ⁻¹ x ≠ x := fun h' => hn ((congrArg ρ h'.symm).trans he)
  have hp := hm (ρ * swap x (ρ⁻¹ x)) ⟨(hf.symm.delete hy he).symm,fun a ha b hb =>
    (orb_detach he (fun e => hx (e ▸ ha)) (fun e => hx (e ▸ hb))).trans (hk _ ha _ hb)⟩
  rw [cyc_erase hy he] at hp
  omega

end Planar.Rotation
end

-- Planar.SweepInterfaceEdge
section
/-!
# Counting retained edge pairs

An edge involution may include fixed slots. Each nontrivial orbit has
two darts. In the orbit count a fixed slot has weight two and a moved
slot has weight one. Thus the number of moved slots is twice the
deficit of the orbit count from the dart count.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} {τ : Perm D}

theorem orb_involution (h : Function.Involutive τ) (a b : D) :
    orb τ a b ↔ a = b ∨ a = τ b := by
  constructor
  · have hh : ∀ x, τ x = b ∨ τ x = τ b ↔ x = b ∨ x = τ b := by
      intro x
      rw [τ.injective.eq_iff]
      have ht : τ x = b ↔ x = τ b :=
        ⟨fun he => (h x).symm.trans (congrArg τ he),fun he => (congrArg τ he).trans (h b)⟩
      rw [ht,or_comm]
    intro he
    have hc := orb_const (σ := τ) (f := fun x => x = b ∨ x = τ b)
      (fun x => propext (hh x)) _ _ he
    exact hc.mpr (.inl rfl)
  · rintro (rfl|rfl)
    · exact (orb _).refl _
    · exact orb_apply _ _

variable [Fintype D]

noncomputable def moved (τ : Perm D) : Finset D := by
  classical
  exact univ.filter (fun d => τ d ≠ d)

@[simp] theorem mem_moved {d : D} : d ∈ moved τ ↔ τ d ≠ d := by
  classical
  simp [moved]

theorem involution_count (hi : Function.Involutive τ) :
    2 * cyc τ + (moved τ).card = 2 * Fintype.card D := by
  classical
  let f := fun d => Quotient.mk (orb τ) d
  let w (d : D) : ℕ := (if τ d = d then 1 else 0) + 1
  let S := fun q => univ.filter (fun d => f d = q)
  have he : ∀ q, ∑ d ∈ S q, w d = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      have hh : S (f a) = {a,τ a} := by
        ext d
        unfold S
        rw [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun h => (orb_involution hi d a).mp (Quotient.exact h.2),
          fun h => ⟨mem_univ _,Quotient.sound ((orb_involution hi d a).mpr h)⟩⟩
      change ∑ d ∈ S (f a), w d = 2
      rw [hh]
      by_cases h : τ a = a
      · simp [w,h]
      · rw [sum_insert (by simpa using Ne.symm h),sum_singleton]
        simp [w,hi a,h,Ne.symm h]
  have hw := sum_fiberwise univ f w
  change (∑ q, ∑ d ∈ S q, w d) = _ at hw
  rw [sum_const_nat (fun q _ => he q),card_univ,← Nat.card_eq_fintype_card] at hw
  have hc := card_filter_add_card_filter_not (s := univ) (fun d => τ d = d)
  rw [card_univ] at hc
  change (univ.filter (fun d => τ d = d)).card + (moved τ).card = _ at hc
  change cyc τ * 2 = _ at hw
  unfold w at hw
  rw [sum_add_distrib,← sum_filter,← card_eq_sum_ones,← card_eq_sum_ones,card_univ] at hw
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceRestriction
section
/-!
# Complementary restrictions of a rotation system

Keep a family of edge orbits, fixing every unused dart. The omitted
orbits can instead be kept in the dual map. The two resulting maps
have identical face permutations.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} {σ τ : Perm D} {s : Set D}

def Stable (τ : Perm D) (s : Set D) := ∀ d, τ d ∈ s ↔ d ∈ s

theorem Stable.compl (hs : Stable τ s) : Stable τ sᶜ := fun d => not_congr (hs d)

noncomputable def keep (hi : Function.Involutive τ) (hs : Stable τ s) : Perm D := by
  classical
  let f (d : D) := if d ∈ s then τ d else d
  have hf : Function.Involutive f := by
    intro d
    by_cases h : d ∈ s
    · simp [f,h,(hs d).mpr h,hi d]
    · simp [f,h]
  exact ⟨f,f,hf,hf⟩

theorem keep_eq (hi : Function.Involutive τ) (hs : Stable τ s) {d : D} (h : d ∈ s) :
    keep hi hs d = τ d := by
  classical
  simp [keep,h]

theorem keep_ne (hi : Function.Involutive τ) (hs : Stable τ s) {d : D} (h : d ∉ s) :
    keep hi hs d = d := by
  classical
  simp [keep,h]

theorem keep_inv (hi : Function.Involutive τ) (hs : Stable τ s) :
    Function.Involutive (keep hi hs) := (keep hi hs).left_inv

theorem keep_prod (hi : Function.Involutive τ) (hs : Stable τ s) :
    τ * keep hi hs.compl = keep hi hs := by
  apply Perm.ext
  intro d
  rw [Perm.mul_apply]
  by_cases h : d ∈ s
  · rw [keep_eq hi hs h,keep_ne hi hs.compl (show d ∉ sᶜ from not_not.mpr h)]
  · rw [keep_ne hi hs h,keep_eq hi hs.compl h,hi d]

theorem dual_conn (σ : Perm D) (hi : Function.Involutive τ) :
    conn (σ * τ) τ = conn σ τ := by
  apply Setoid.ext
  intro a b
  constructor
  · refine closure_orbit_le ?_ _ _
    rintro g (hg|rfl) d
    · rw [hg,Perm.mul_apply]
      exact (conn σ τ).trans (vert_in_conn _ _ _) (edge_in_conn _ _ _)
    · exact edge_in_conn _ _ _
  · refine closure_orbit_le ?_ _ _
    rintro g (rfl|rfl) d
    · have h := vert_in_conn (g * τ) τ (τ d)
      rw [Perm.mul_apply,hi] at h
      exact (conn _ _).trans h (edge_in_conn _ _ _)
    · exact edge_in_conn _ _ _

variable [Fintype D]

theorem dual_flat (hf : Flat σ τ) (hi : Function.Involutive τ) : Flat (σ * τ) τ := by
  have hc : comps (σ * τ) τ = comps σ τ :=
    congrArg (fun r : Setoid D => Nat.card (Quotient r)) (dual_conn σ hi)
  have he : σ * τ * τ = σ := by
    apply Perm.ext
    intro d
    rw [Perm.mul_apply,Perm.mul_apply,hi]
  unfold Flat at *
  rw [he,hc]
  omega

theorem keep_flat (hf : Flat σ τ) (hi : Function.Involutive τ) (hs : Stable τ s) :
    Flat σ (keep hi hs) := by
  obtain ⟨β,hf',_,he,hn⟩ := hf.delete_outside hi s (fun d => (hs d).mpr)
  have h : β = keep hi hs := by
    apply Perm.ext
    intro d
    by_cases hd : d ∈ s
    · rw [he d hd,keep_eq hi hs hd]
    · rw [hn d hd,keep_ne hi hs hd]
  exact h ▸ hf'

theorem moved_keep (hi : Function.Involutive τ) (hs : Stable τ s) (d : D) :
    d ∈ moved (keep hi hs) ↔ d ∈ moved τ ∧ d ∈ s := by
  by_cases h : d ∈ s
  · simp [keep_eq hi hs h,h]
  · simp [keep_ne hi hs h,h]

theorem moved_complement (hi : Function.Involutive τ) (hs : Stable τ s) :
    (moved (keep hi hs)).card + (moved (keep hi hs.compl)).card = (moved τ).card := by
  classical
  have he : moved (keep hi hs) = (moved τ).filter (· ∈ s) := by
    ext d
    rw [moved_keep,mem_filter]
  have hc : moved (keep hi hs.compl) = (moved τ).filter (fun d => d ∉ s) := by
    ext d
    rw [moved_keep,mem_filter]
    rfl
  rw [he,hc]
  exact card_filter_add_card_filter_not (s := moved τ) (· ∈ s)

theorem raw_rank (hf : Flat σ τ) (hi : Function.Involutive τ) (hs : Stable τ s) :
    (moved (keep hi hs)).card + 2 * comps (σ * τ) (keep hi hs) + 2 * comps σ τ =
      2 * comps σ (keep hi hs.compl) + 2 * cyc (σ * τ) := by
  have hp := keep_flat hf hi hs.compl
  have hd := keep_flat (dual_flat hf hi) hi hs
  have he : τ * keep hi hs = keep hi hs.compl := by
    rw [← keep_prod hi hs]
    apply Perm.ext
    intro d
    rw [Perm.mul_apply,Perm.mul_apply,hi]
  unfold Flat at *
  rw [mul_assoc,he] at hd
  have he₁ := involution_count hi
  have he₂ := involution_count (keep_inv hi hs)
  have he₃ := involution_count (keep_inv hi hs.compl)
  have hc := moved_complement hi hs
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceRank
section
/-!
# Cycle rank of the dual interface

Fixed slots are ignored. Each vertex of the dual with no surviving
edge is also an isolated component, so discarding those vertices leaves
the rank unchanged. The exact equality permits disconnected maps.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D : Type} {σ τ : Perm D}

def project (σ τ : Perm D) : Quotient (orb σ) → Quotient (conn σ τ) :=
  Quotient.lift (Quotient.mk _) (fun x y h => Quotient.sound (orb_in_conn σ τ x y h))

variable [Fintype D]

noncomputable def active (σ τ : Perm D) : Finset (Quotient (orb σ)) := by
  classical
  exact (moved τ).image (Quotient.mk _)

noncomputable def networks (σ τ : Perm D) : Finset (Quotient (conn σ τ)) := by
  classical
  exact (moved τ).image (Quotient.mk _)

theorem mem_active {q : Quotient (orb σ)} :
    q ∈ active σ τ ↔ ∃ d ∈ moved τ, Quotient.mk _ d = q := by
  classical
  exact mem_image

theorem mem_networks {q : Quotient (conn σ τ)} :
    q ∈ networks σ τ ↔ ∃ d ∈ moved τ, Quotient.mk _ d = q := by
  classical
  exact mem_image

theorem project_active {q : Quotient (orb σ)} (h : q ∈ active σ τ) :
    project σ τ q ∈ networks σ τ := by
  obtain ⟨d,hd,rfl⟩ := mem_active.mp h
  exact mem_networks.mpr ⟨d,hd,rfl⟩

theorem isolated {q : Quotient (orb σ)} (h : q ∉ active σ τ)
    {r : Quotient (orb σ)} (he : project σ τ r = project σ τ q) : r = q := by
  let p := fun d => Quotient.mk (orb σ) d = q
  have hn (d : D) (hd : p d) : τ d = d := by
    by_contra ht
    exact h (mem_active.mpr ⟨d,mem_moved.mpr ht,hd⟩)
  have hc : ∀ a b, conn σ τ a b → p a = p b := by
    refine closure_orbit_le (t := Setoid.ker p) ?_
    rintro g (rfl|rfl) d
    · exact congrArg (· = q) (Quotient.sound (orb_apply g d))
    · apply propext
      exact ⟨fun h => g.injective (hn _ h) ▸ h,fun h => (hn _ h).symm ▸ h⟩
  have he' : conn σ τ r.out q.out := by
    apply Quotient.exact
    exact (congrArg (project σ τ) (Quotient.out_eq r)).trans
      (he.trans (congrArg (project σ τ) (Quotient.out_eq q).symm))
  exact (Quotient.out_eq r).symm.trans ((hc _ _ he').mpr (Quotient.out_eq q))

theorem isolated_count (σ τ : Perm D) :
    (active σ τ).card + comps σ τ = (networks σ τ).card + cyc σ := by
  classical
  let A := active σ τ
  let B := networks σ τ
  have hi : Set.InjOn (project σ τ) (↑Aᶜ : Set (Quotient (orb σ))) := by
    intro x _ y hy he
    exact isolated (mem_compl.mp hy) he
  have he : Aᶜ.image (project σ τ) = Bᶜ := by
    ext q
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      apply mem_compl.mpr
      intro hh
      obtain ⟨d,hd,he⟩ := mem_networks.mp hh
      have hh' : Quotient.mk (orb σ) d = p := isolated (mem_compl.mp hp) he
      exact mem_compl.mp hp (mem_active.mpr ⟨d,hd,hh'⟩)
    · intro h
      induction q using Quotient.inductionOn with
      | _ d =>
        exact mem_image.mpr ⟨Quotient.mk _ d,
          mem_compl.mpr (fun hm => mem_compl.mp h (project_active hm)),rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injOn hi] at hc
  have ha := card_add_card_compl A
  have hb := card_add_card_compl B
  rw [← Nat.card_eq_fintype_card] at ha hb
  change A.card + comps σ τ = B.card + cyc σ
  change _ = cyc σ at ha
  change _ = comps σ τ at hb
  omega

theorem rank {s : Set D} (hf : Flat σ τ) (hi : Function.Involutive τ) (hs : Stable τ s) :
    let β := keep hi hs
    (moved β).card + 2 * (networks (σ * τ) β).card + 2 * comps σ τ =
      2 * comps σ (keep hi hs.compl) + 2 * (active (σ * τ) β).card := by
  have he := raw_rank hf hi hs
  have hc := isolated_count (σ * τ) (keep hi hs)
  dsimp only
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceDegree
section
/-!
# Degree along a rim

For a binary labeling of a cycle, equally many changes enter and
leave the selected label. For arbitrary labels, a change leaving one
specific label therefore forces another change on the same cycle.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D C : Type} [Fintype D] {σ τ : Perm D}

noncomputable def corners (σ τ : Perm D) (q : Quotient (orb σ)) : Finset D := by
  classical
  exact (moved τ).filter (fun d => Quotient.mk _ d = q)

noncomputable def degree (σ τ : Perm D) (q : Quotient (orb σ)) : ℕ :=
  (corners σ τ q).card

theorem mem_corners {q : Quotient (orb σ)} {d : D} :
    d ∈ corners σ τ q ↔ d ∈ moved τ ∧ Quotient.mk _ d = q := by
  classical
  exact mem_filter

theorem degree_sum (σ τ : Perm D) :
    ∑ q ∈ active σ τ, degree σ τ q = (moved τ).card := by
  classical
  exact (card_eq_sum_card_fiberwise (s := moved τ) (t := active σ τ)
    (f := Quotient.mk (orb σ)) (fun d h => mem_active.mpr ⟨d,h,rfl⟩)).symm

noncomputable def changes (σ : Perm D) (q : Quotient (orb σ)) (p : D → Prop) : Finset D := by
  classical
  exact univ.filter (fun d => Quotient.mk _ d = q ∧ ¬(p d ↔ p (σ d)))

theorem mem_changes {q : Quotient (orb σ)} {p : D → Prop} {d : D} :
    d ∈ changes σ q p ↔ Quotient.mk _ d = q ∧ ¬(p d ↔ p (σ d)) := by
  classical
  simp [changes]

theorem even_changes (σ : Perm D) (q : Quotient (orb σ)) (p : D → Prop) :
    ∃ n, (changes σ q p).card = 2 * n := by
  classical
  let X := univ.filter (fun d => Quotient.mk (orb σ) d = q ∧ p d)
  let Y := univ.filter (fun d => σ d ∈ X)
  have he : Y.image σ = X := by
    ext x
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hd).2
    · intro h
      obtain ⟨d,rfl⟩ := σ.surjective x
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hh : changes σ q p = (X \ Y) ∪ (Y \ X) := by
    ext d
    have ho : Quotient.mk (orb σ) (σ d) = Quotient.mk _ d := Quotient.sound (orb_apply σ d)
    simp only [mem_changes,mem_union,mem_sdiff,Y,X,mem_filter,mem_univ,true_and,ho]
    by_cases h : Quotient.mk (orb σ) d = q <;>
      by_cases h₁ : p d <;> by_cases h₂ : p (σ d) <;> simp [h,h₁,h₂]
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ σ.injective] at hc
  have hd : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  refine ⟨(X \ Y).card,?_⟩
  rw [hh,card_union_of_disjoint hd,two_mul]
  have h₁ := card_sdiff_add_card_inter X Y
  have h₂ := card_sdiff_add_card_inter Y X
  rw [inter_comm] at h₂
  omega

theorem degree_lower (c : D → C) (h : ∀ d, d ∈ moved τ ↔ c d ≠ c (σ d))
    {q : Quotient (orb σ)} (hq : q ∈ active σ τ) : 2 ≤ degree σ τ q := by
  obtain ⟨x,hx,rfl⟩ := mem_active.mp hq
  let p := fun d => c d = c x
  let q := Quotient.mk (orb σ) x
  have hh : (changes σ q p).Nonempty :=
    ⟨x,mem_changes.mpr ⟨rfl,fun he => (h x).mp hx (he.mp rfl).symm⟩⟩
  have hs : changes σ q p ⊆ corners σ τ q := by
    intro d hd
    obtain ⟨ho,hn⟩ := mem_changes.mp hd
    exact mem_corners.mpr ⟨(h d).mpr (fun he => hn (by unfold p; rw [he])),ho⟩
  obtain ⟨n,hn⟩ := even_changes σ q p
  have := card_pos.mpr hh
  exact le_trans (by omega : 2 ≤ (changes σ q p).card) (card_le_card hs)

theorem degree_even (p : D → Prop) (h : ∀ d, d ∈ moved τ ↔ ¬ (p d ↔ p (σ d)))
    (q : Quotient (orb σ)) : ∃ n, degree σ τ q = 2 * n := by
  have he : corners σ τ q = changes σ q p := by
    ext d
    rw [mem_corners,mem_changes,h,and_comm]
  rw [degree,he]
  exact even_changes σ q p

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceBranch
section
/-!
# Branch degrees and component counts

On every active rim the degree is at least two. The total degree
on rims of degree at least three is bounded by three times the
total excess over two. When all degrees are even the multiplier
improves to two.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D C : Type} [Fintype D] {σ τ : Perm D}

noncomputable def branches (σ τ : Perm D) :=
  (active σ τ).filter (fun q => 3 ≤ degree σ τ q)

noncomputable def branchDegree (σ τ : Perm D) :=
  ∑ q ∈ branches σ τ, degree σ τ q

theorem sum_excess (σ τ : Perm D) (k : ℕ)
    (h : ∀ q ∈ active σ τ, 2 * k +
      (if 3 ≤ degree σ τ q then degree σ τ q else 0) ≤ k * degree σ τ q) :
    (active σ τ).card * (2 * k) + branchDegree σ τ ≤ k * (moved τ).card := by
  have hh := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const_nat (fun _ _ => rfl),
    ← mul_sum,degree_sum] at hh
  exact hh

theorem branch_bound {s : Set D} (hf : Flat σ τ)
    (hi : Function.Involutive τ) (hs : Stable τ s)
    (h : ∀ q ∈ active (σ * τ) (keep hi hs), 2 ≤ degree (σ * τ) (keep hi hs) q) :
    let β := keep hi hs
    let r := comps σ (keep hi hs.compl) - comps σ τ
    (networks (σ * τ) β).card ≤ r ∧ branchDegree (σ * τ) β ≤ 6 * r := by
  have hh := sum_excess (σ * τ) (keep hi hs) 3 (by
    intro q hq
    have := h q hq
    split <;> omega)
  have he := rank hf hi hs
  dsimp only at he ⊢
  omega

theorem branch_binary {s : Set D} (hf : Flat σ τ)
    (hi : Function.Involutive τ) (hs : Stable τ s)
    (h : ∀ q ∈ active (σ * τ) (keep hi hs), 2 ≤ degree (σ * τ) (keep hi hs) q)
    (he : ∀ q, ∃ n, degree (σ * τ) (keep hi hs) q = 2 * n) :
    branchDegree (σ * τ) (keep hi hs) ≤ 4 * (comps σ (keep hi hs.compl) - comps σ τ) := by
  have hh := sum_excess (σ * τ) (keep hi hs) 2 (by
    intro q hq
    have := h q hq
    obtain ⟨n,hn⟩ := he q
    split <;> omega)
  have hr := rank hf hi hs
  dsimp only at hr
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepInterfaceCut
section
/-!
# The dual of a site partition

The cell label is constant at each vertex. Keep the edges across
different labels in the dual and all remaining edges in the primal.
Their orbit counts give the complete rank and branch estimates used
for bounded interfaces.
-/

namespace Planar.Sweep.Interface

open Finset Rotation Equiv

variable {D C : Type} {σ τ : Perm D}

def crossing (τ : Perm D) (c : D → C) : Set D := {d | c d ≠ c (τ d)}

theorem crossing_stable (hi : Function.Involutive τ) (c : D → C) :
    Stable τ (crossing τ c) := by
  intro d
  change c (τ d) ≠ c (τ (τ d)) ↔ c d ≠ c (τ d)
  rw [hi]
  exact ne_comm

noncomputable abbrev dual (hi : Function.Involutive τ) (c : D → C) :=
  keep hi (crossing_stable hi c)

noncomputable abbrev primal (hi : Function.Involutive τ) (c : D → C) :=
  keep hi (crossing_stable hi c).compl

variable [Fintype D]

theorem moved_dual (hi : Function.Involutive τ) (c : D → C) (d : D) :
    d ∈ moved (dual hi c) ↔ c d ≠ c (τ d) := by
  rw [dual,moved_keep,mem_moved]
  exact ⟨fun h => h.2,fun h => ⟨fun he => h (congrArg c he.symm),h⟩⟩

theorem dual_degree (hi : Function.Involutive τ) (c : D → C)
    (hv : ∀ d, c (σ d) = c d) :
    ∀ q ∈ active (σ * τ) (dual hi c), 2 ≤ degree (σ * τ) (dual hi c) q := by
  intro q hq
  apply degree_lower c _ hq
  intro d
  rw [moved_dual,Perm.mul_apply,hv]

theorem partition (hf : Flat σ τ) (hi : Function.Involutive τ) (c : D → C)
    (hv : ∀ d, c (σ d) = c d) :
    let β := dual hi c
    let r := comps σ (primal hi c)
    (moved β).card + 2 * (networks (σ * τ) β).card + 2 * comps σ τ =
      2 * r + 2 * (active (σ * τ) β).card ∧
    (networks (σ * τ) β).card ≤ r - comps σ τ ∧
    branchDegree (σ * τ) β ≤ 6 * (r - comps σ τ) :=
  ⟨rank hf hi (crossing_stable hi c),
    branch_bound hf hi (crossing_stable hi c) (dual_degree hi c hv)⟩

theorem binary (hf : Flat σ τ) (hi : Function.Involutive τ) (p : D → Prop)
    (hv : ∀ d, p (σ d) ↔ p d) :
    (∀ q, ∃ n, degree (σ * τ) (dual hi p) q = 2 * n) ∧
    branchDegree (σ * τ) (dual hi p) ≤ 4 * (comps σ (primal hi p) - comps σ τ) := by
  have he : ∀ q, ∃ n, degree (σ * τ) (dual hi p) q = 2 * n := by
    apply degree_even p
    intro d
    rw [moved_dual,Perm.mul_apply,hv,ne_eq,eq_iff_iff]
  exact ⟨he,branch_binary hf hi (crossing_stable hi p)
    (dual_degree hi p (fun d => propext (hv d))) he⟩

end Planar.Sweep.Interface
end

-- Planar.SweepPaths
section
/-!
# Directed words in a partially marked interface

Mark any symmetric subset of a binary interface. A face away from the
breaks has exactly one outgoing and one incoming mark if it is active.
After opening the cycles, consecutive letters are the two marks at
one of these regular faces, with the incoming dart reversed.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type}

abbrev Face (φ : Perm D) := Quotient (orb φ)
abbrev face (φ : Perm D) (d : D) : Face φ := Quotient.mk _ d

def Letter (L : D → Prop) (M : Set D) (d : D) := d ∈ M ∧ ¬ L d

structure Setup [Fintype D] (φ τ : Perm D) (L : D → Prop)
    (M : Set D) (E : Finset (Face φ)) (k : ℕ) : Prop where
  inv : Function.Involutive τ
  stable : Stable τ M
  turn : ∀ d, L (φ d) ↔ L (τ d)
  cross : M ⊆ crossing τ L
  bound : ∑ q ∈ E, degree φ (keep inv stable) q ≤ k
  small : (networks φ (keep inv stable)).card ≤ k
  regular : ∀ q ∈ active φ (keep inv stable), q ∉ E →
    corners φ (keep inv stable) q = Interface.changes φ q L ∧ degree φ (keep inv stable) q = 2

def Hits (φ : Perm D) {τ : Perm D} {M : Set D} (hi : Function.Involutive τ)
    (hs : Stable τ M) (B : Finset (Face φ)) :=
  ∀ d ∈ M, ∃ a, conn φ (keep hi hs) d a ∧ face φ a ∈ B

variable {φ τ : Perm D} {L : D → Prop} {M : Set D} {E : Finset (Face φ)} {k : ℕ}

structure Opened [Fintype D] (s : Setup φ τ L M E k) (B : Finset (Face φ)) : Prop where
  old : E ⊆ B
  count : (B \ E).card ≤ k
  added : B \ E ⊆ active φ (keep s.inv s.stable)
  hits : Hits φ s.inv s.stable B

structure Walk (φ τ : Perm D) (L : D → Prop) (M : Set D)
    (B : Finset (Face φ)) (w : List D) : Prop where
  letters : ∀ ⦃d⦄, d ∈ w → Letter L M d
  first : ∀ ⦃x⦄, [x] <+: w → face φ x ∈ B
  next : ∀ ⦃p a x⦄, (p ++ [a]) ++ [x] <+: w → orb φ x (τ a) ∧ face φ x ∉ B

structure Word (φ τ : Perm D) (L : D → Prop) (M : Set D)
    (B : Finset (Face φ)) (w : List D) : Prop extends Walk φ τ L M B w where
  nonempty : w ≠ []
  last : ∀ ⦃p a⦄, w = p ++ [a] → face φ (τ a) ∈ B
  simple : w.Nodup

structure Family (φ τ : Perm D) (L : D → Prop) (M : Set D)
    (B : Finset (Face φ)) (k : ℕ) (ws : List (List D)) : Prop where
  words : ∀ w ∈ ws, Word φ τ L M B w
  covers : ∀ d, d ∈ ws.flatten ↔ Letter L M d
  distinct : ws.flatten.Nodup
  count : ws.length ≤ 3 * k

end Planar.Sweep.Paths
end

-- Planar.Sweep
section
/-!
# Increasing sweeps

The abstract part of §6 of `planar-polynomial.tex`. A stationary step gives
the price of a state. Both ordinary and signed prices can be used here.
All states are finite, so an interval can be enumerated without assuming
that the ambient type is finite.
-/

namespace Planar.Sweep

variable {α K : Type*}

/-- The permission test sees only the moving group. -/
structure Model (α K : Type*) where
  permit : Finset α → Prop
  step : Finset α → Finset α → K

abbrev Step (α : Type*) := Finset α × Finset α

namespace Model

variable (M : Model α K)

def price (X : Finset α) : K := M.step X X

def key (e : Step α) : K := M.step e.1 e.2

variable [DecidableEq α]

/-- Stationary repetitions are omitted. -/
inductive Passage : Finset α → Finset α → List (Step α) → Prop
  | nil (S : Finset α) : Passage S S []
  | cons {S X T : Finset α} {p : List (Step α)} :
      S ⊂ X → M.permit (X \ S) → Passage X T p → Passage S T ((S, X) :: p)

def Under (cap : K → Prop) (p : List (Step α)) : Prop :=
  ∀ e ∈ p, cap (M.key e)

def Reaches (cap : K → Prop) (S T : Finset α) : Prop :=
  ∃ p, M.Passage S T p ∧ M.Under cap p

variable [LinearOrder K]

/-- Separation is required only inside the working interval. -/
def Separates (L N : Finset α) : Prop :=
  ∀ ⦃X Y⦄, L ⊆ X → X ⊂ Y → Y ⊆ N → M.price X ≠ M.price Y

structure MinOn (S T W : Finset α) : Prop where
  lower : S ⊆ W
  upper : W ⊆ T
  le : ∀ ⦃X⦄, S ⊆ X → X ⊆ T → M.price W ≤ M.price X

def Supported (cap : K → Prop) (S T : Finset α) : Prop :=
  M.Reaches cap S T ∧ M.MinOn S T T

def Gain (cap : K → Prop) (S N : Finset α) : Prop :=
  ∃ T, T ⊆ N ∧ M.Reaches cap S T ∧ M.price T < M.price S

def Fixed (cap : K → Prop) (S N : Finset α) : Prop :=
  ¬ M.Gain cap S N

variable [AddCommGroup K]

/-- The two inequalities from the projections lemma, with all subtracted
terms moved to the left. The state submodularity inequality follows by
taking a stationary step. -/
structure Laws : Prop where
  hered : ∀ ⦃B C⦄, B ⊆ C → M.permit C → M.permit B
  meet : ∀ ⦃X Y⦄, X ⊆ Y → ∀ Z,
    M.step (X ∩ Z) (Y ∩ Z) + M.price (Y ∪ Z) ≤ M.step X Y + M.price Z
  join : ∀ ⦃X Y⦄, X ⊆ Y → ∀ Z,
    M.step (X ∪ Z) (Y ∪ Z) + M.price (X ∩ Z) ≤ M.step X Y + M.price Z

end Model

end Planar.Sweep
end

-- Planar.Demand
section
/-!
# Projection inequalities for concrete demands

A demand pays once if either endpoint cut separates two of its sites.
The proof of the inequalities in §6 works one demand at a time. This
also handles repeated demands, singletons and empty demands.
-/

namespace Planar.Demand
open Sweep

variable {α : Type*} [DecidableEq α]

def Split (D X : Finset α) : Prop :=
  (∃ i ∈ D, i ∈ X) ∧ (∃ j ∈ D, j ∉ X)

instance (D X : Finset α) : Decidable (Split D X) := by
  unfold Split
  infer_instance

def Pays (D X Y : Finset α) : Prop := Split D X ∨ Split D Y

instance (D X Y : Finset α) : Decidable (Pays D X Y) := by
  unfold Pays
  infer_instance

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def fee (D X Y : Finset α) : ℤ := bit (Pays D X Y)

theorem bit_bounds (p : Prop) [Decidable p] : 0 ≤ bit p ∧ bit p ≤ 1 := by
  unfold bit
  split <;> simp

theorem bit_mono {p q : Prop} [Decidable p] [Decidable q] (hpq : p → q) :
    bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, hpq hp]
  · simpa [bit, hp] using (bit_bounds q).1

theorem bit_eq {p q : Prop} [Decidable p] [Decidable q] : bit p = bit q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]

theorem bit_pair {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (ha : a → c ∨ d) (hb : b → c ∨ d) (hab : a → b → c ∧ d) :
    bit a + bit b ≤ bit c + bit d := by
  by_cases h : a
  · by_cases j : b
    · simp [bit, h, j, (hab h j).1, (hab h j).2]
    · rcases ha h with hc | hd
      · simpa [bit, h, j, hc] using (bit_bounds d).1
      · simpa [bit, h, j, hd] using (bit_bounds c).1
  · by_cases j : b
    · rcases hb j with hc | hd
      · simpa [bit, h, j, hc] using (bit_bounds d).1
      · simpa [bit, h, j, hd] using (bit_bounds c).1
    · simpa [bit, h, j] using add_nonneg (bit_bounds c).1 (bit_bounds d).1

variable {D X Y Z : Finset α}

theorem Split.inter (h : Split D (X ∩ Z)) : Split D X ∨ Split D Z := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := h
  obtain ⟨hx,hz⟩ := Finset.mem_inter.mp ha'
  by_cases hbX : b ∈ X
  · exact Or.inr ⟨⟨a,ha,hz⟩, b,hb,fun h => hb' (Finset.mem_inter.mpr ⟨hbX,h⟩)⟩
  · exact Or.inl ⟨⟨a,ha,hx⟩, b,hb,hbX⟩

theorem Split.union (h : Split D (Y ∪ Z)) : Split D Y ∨ Split D Z := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := h
  rcases Finset.mem_union.mp ha' with hy | hz
  · exact Or.inl ⟨⟨a,ha,hy⟩, b,hb,fun h => hb' (Finset.mem_union.mpr (.inl h))⟩
  · exact Or.inr ⟨⟨a,ha,hz⟩, b,hb,fun h => hb' (Finset.mem_union.mpr (.inr h))⟩

@[simp] theorem fee_state (D X : Finset α) : fee D X X = bit (Split D X) := by
  apply bit_eq.mpr
  exact or_self_iff

theorem fee_meet (D : Finset α) (hxy : X ⊆ Y) (Z : Finset α) :
    fee D (X ∩ Z) (Y ∩ Z) + fee D (Y ∪ Z) (Y ∪ Z) ≤ fee D X Y + fee D Z Z := by
  rw [fee_state, fee_state]
  apply bit_pair
  · rintro (h | h)
    · exact h.inter.imp_left Or.inl
    · exact h.inter.imp_left Or.inr
  · exact fun h => h.union.imp_left Or.inr
  · intro h hU
    obtain ⟨b,hb,hb'⟩ := hU.2
    have hex : ∃ a ∈ D, a ∈ Y ∩ Z := by
      rcases h with hx | hy
      · obtain ⟨a,ha,ha'⟩ := hx.1
        obtain ⟨ax,az⟩ := Finset.mem_inter.mp ha'
        exact ⟨a,ha,Finset.mem_inter.mpr ⟨hxy ax,az⟩⟩
      · exact hy.1
    obtain ⟨a,ha,ha'⟩ := hex
    obtain ⟨ay,az⟩ := Finset.mem_inter.mp ha'
    exact ⟨Or.inr ⟨⟨a,ha,ay⟩, b,hb,fun h => hb' (Finset.mem_union.mpr (.inl h))⟩,
      ⟨a,ha,az⟩, b,hb,fun h => hb' (Finset.mem_union.mpr (.inr h))⟩

section Reverse

variable [Fintype α]

@[simp] theorem split_compl (D X : Finset α) : Split D Xᶜ ↔ Split D X := by
  simp [Split, and_comm]

theorem fee_reverse (D X Y : Finset α) : fee D Yᶜ Xᶜ = fee D X Y := by
  apply bit_eq.mpr
  simp [Pays, or_comm]

theorem fee_join (D : Finset α) (hxy : X ⊆ Y) (Z : Finset α) :
    fee D (X ∪ Z) (Y ∪ Z) + fee D (X ∩ Z) (X ∩ Z) ≤ fee D X Y + fee D Z Z := by
  have hc : Yᶜ ⊆ Xᶜ := fun a ha =>
    Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp ha (hxy h))
  have h := fee_meet D hc Zᶜ
  rw [← Finset.compl_union, ← Finset.compl_union, ← Finset.compl_inter] at h
  simpa only [fee_reverse] using h

end Reverse

theorem fee_left (D X Y : Finset α) : fee D X X ≤ fee D X Y := by
  rw [fee_state]
  exact bit_mono Or.inl

theorem fee_right (D X Y : Finset α) : fee D Y Y ≤ fee D X Y := by
  rw [fee_state]
  exact bit_mono Or.inr

end Planar.Demand
end

-- Planar.SweepBasic
section
/-!
# Passages, projections, and supported minima

Projection sends both ends of each step through the same map, suppressing
stationary pairs. It is defined on lists so the order of the surviving
steps remains available for price comparisons.
-/

namespace Planar.Sweep

open Finset

variable {α K : Type*} [DecidableEq α]

def project (f : Finset α → Finset α) (p : List (Step α)) : List (Step α) :=
  p.filterMap fun e => if f e.1 = f e.2 then none else some (f e.1, f e.2)

variable {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e : Step α}
  {f : Finset α → Finset α}

@[simp] theorem project_nil : project f [] = [] := rfl

theorem project_cons (e : Step α) (p : List (Step α)) :
    project f (e :: p) =
      if f e.1 = f e.2 then project f p else (f e.1, f e.2) :: project f p := by
  by_cases h : f e.1 = f e.2 <;> simp [project, h]

@[simp] theorem project_append :
    project f (p ++ q) = project f p ++ project f q :=
  List.filterMap_append

theorem mem_project :
    e ∈ project f p ↔ ∃ a ∈ p, f a.1 ≠ f a.2 ∧ (f a.1, f a.2) = e := by
  simp only [project, List.mem_filterMap]
  apply exists_congr
  intro a
  by_cases h : f a.1 = f a.2 <;> simp [h]

theorem meet_move_subset (X Y Z : Finset α) :
    (Y ∩ Z) \ (X ∩ Z) ⊆ Y \ X := by
  intro a ha
  obtain ⟨hay, hax⟩ := mem_sdiff.mp ha
  obtain ⟨hay, haz⟩ := mem_inter.mp hay
  exact mem_sdiff.mpr ⟨hay, fun hx => hax (mem_inter.mpr ⟨hx, haz⟩)⟩

theorem join_move_subset (X Y Z : Finset α) :
    (Y ∪ Z) \ (X ∪ Z) ⊆ Y \ X := by
  intro a ha
  obtain ⟨hay, hax⟩ := mem_sdiff.mp ha
  obtain ⟨hax, haz⟩ := notMem_union.mp hax
  exact mem_sdiff.mpr ⟨(mem_union.mp hay).resolve_right haz, hax⟩

theorem diff_move_subset (X Y Z : Finset α) :
    (Y \ Z) \ (X \ Z) ⊆ Y \ X := by
  intro a ha
  obtain ⟨hay, hax⟩ := mem_sdiff.mp ha
  obtain ⟨hay, haz⟩ := mem_sdiff.mp hay
  exact mem_sdiff.mpr ⟨hay, fun hx => hax (mem_sdiff.mpr ⟨hx, haz⟩)⟩

/-- A downward closed test may be either a strict or a weak cap. -/
def Downward [Preorder K] (cap : K → Prop) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → cap y → cap x

theorem downward_lt [Preorder K] (b : K) : Downward (· < b) :=
  fun _ _ h h' => lt_of_le_of_lt h h'

theorem downward_le [Preorder K] (b : K) : Downward (· ≤ b) :=
  fun _ _ h h' => h.trans h'

namespace Model

variable {M : Model α K} {cap cap' : K → Prop}

theorem Passage.subset (hp : M.Passage S T p) : S ⊆ T := by
  induction hp with
  | nil => exact Subset.rfl
  | cons h _ _ ih => exact h.1.trans ih

theorem Passage.append (hp : M.Passage S T p) (hq : M.Passage T U q) :
    M.Passage S U (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons h h' _ ih => exact .cons h h' (ih hq)

theorem Passage.single (h : S ⊂ T) (h' : M.permit (T \ S)) :
    M.Passage S T [(S,T)] :=
  .cons h h' (.nil _)

theorem Passage.mem (hp : M.Passage S T p) (he : e ∈ p) :
    S ⊆ e.1 ∧ e.1 ⊂ e.2 ∧ e.2 ⊆ T ∧ M.permit (e.2 \ e.1) := by
  induction hp with
  | nil => simp at he
  | cons h h' ht ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Subset.rfl, h, ht.subset, h'⟩
    · exact ⟨h.1.trans (ih he).1, (ih he).2⟩

theorem Passage.split (hp : M.Passage S T (p ++ q)) :
    ∃ U, M.Passage S U p ∧ M.Passage U T q := by
  induction p generalizing S with
  | nil => exact ⟨_, .nil _, hp⟩
  | cons e p ih =>
    cases hp with
    | cons h h' ht =>
      obtain ⟨U, h₁, h₂⟩ := ih ht
      exact ⟨U, .cons h h' h₁, h₂⟩

theorem Passage.endpoint (hp : M.Passage S T p) (hq : M.Passage S U p) :
    T = U := by
  induction hp with
  | nil => cases hq; rfl
  | cons _ _ _ ih => cases hq with | cons _ _ ht => exact ih ht

theorem Passage.disjoint (hp : M.Passage S T p) (hq : M.Passage T U q) :
    List.Disjoint p q := by
  intro a ha hb
  have ha' := hp.mem ha
  exact ha'.2.1.2 (ha'.2.2.1.trans (hq.mem hb).1)

theorem Passage.nodup (hp : M.Passage S T p) : p.Nodup := by
  induction hp with
  | nil => exact .nil
  | cons h _ ht ih =>
    exact List.nodup_cons.mpr ⟨fun hmem => h.2 (ht.mem hmem).1, ih⟩

theorem Passage.length_le (hp : M.Passage S T p) :
    S.card + p.length ≤ T.card := by
  induction hp with
  | nil => simp
  | cons h _ _ ih =>
    have := card_lt_card h
    simp only [List.length_cons]
    omega

section
omit [DecidableEq α]

@[simp] theorem under_nil : M.Under cap [] := by simp [Under]

@[simp] theorem under_cons : M.Under cap (e :: p) ↔ cap (M.key e) ∧ M.Under cap p := by
  simp [Under]

@[simp] theorem under_append :
    M.Under cap (p ++ q) ↔ M.Under cap p ∧ M.Under cap q := by
  constructor
  · exact fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · intro h e he
    exact (List.mem_append.mp he).elim (h.1 e) (h.2 e)

theorem Under.mono (hp : M.Under cap p) (h : ∀ k, cap k → cap' k) :
    M.Under cap' p :=
  fun e he => h _ (hp e he)

end

theorem Reaches.subset (h : M.Reaches cap S T) : S ⊆ T := by
  obtain ⟨_, hp, _⟩ := h
  exact hp.subset

theorem Reaches.refl (S : Finset α) : M.Reaches cap S S :=
  ⟨[], .nil _, under_nil⟩

theorem Reaches.trans (h : M.Reaches cap S T) (h' : M.Reaches cap T U) :
    M.Reaches cap S U := by
  obtain ⟨p, hp, hb⟩ := h
  obtain ⟨q, hq, hc⟩ := h'
  exact ⟨p ++ q, hp.append hq, under_append.mpr ⟨hb, hc⟩⟩

theorem Reaches.weaken (h : M.Reaches cap S T) (hc : ∀ k, cap k → cap' k) :
    M.Reaches cap' S T := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, hb.mono hc⟩

/-- Add one step, with no price or permission test needed when stationary. -/
theorem Reaches.one (h : S ⊆ T)
    (ht : S ≠ T → M.permit (T \ S) ∧ cap (M.step S T)) : M.Reaches cap S T := by
  by_cases he : S = T
  · subst T; exact .refl _
  have := ht he
  exact ⟨_, .single ⟨h, fun hr => he (h.antisymm hr)⟩ this.1,
    under_cons.mpr ⟨this.2, under_nil⟩⟩

omit [DecidableEq α] in
theorem Separates.restrict (h : M.Separates L N) (hs : L ⊆ S) (ht : T ⊆ N) :
    M.Separates S T :=
  fun _ _ hx hxy hy => h (hs.trans hx) hxy (hy.trans ht)

variable [LinearOrder K]

theorem exists_minOn (M : Model α K) (h : S ⊆ T) : ∃ U, M.MinOn S T U := by
  obtain ⟨u, hu, hm⟩ := exists_min_image (Icc S T) M.price
    ⟨S, mem_Icc.mpr ⟨le_rfl, h⟩⟩
  exact ⟨u, (mem_Icc.mp hu).1, (mem_Icc.mp hu).2,
    fun _ hx hy => hm _ (mem_Icc.mpr ⟨hx, hy⟩)⟩

section
omit [DecidableEq α]

theorem MinOn.restrict (hm : M.MinOn L N U) (hs : L ⊆ S) (hsu : S ⊆ U)
    (hut : U ⊆ T) (ht : T ⊆ N) : M.MinOn S T U :=
  ⟨hsu, hut, fun _ hx hy => hm.le (hs.trans hx) (hy.trans ht)⟩

theorem MinOn.to_self (hm : M.MinOn S T U) : M.MinOn S U U :=
  hm.restrict Subset.rfl hm.lower Subset.rfl hm.upper

theorem MinOn.from_self (hm : M.MinOn S T U) : M.MinOn U T U :=
  hm.restrict hm.lower Subset.rfl hm.upper Subset.rfl

theorem MinOn.le_left (hm : M.MinOn S T U) : M.price U ≤ M.price S :=
  hm.le Subset.rfl (hm.lower.trans hm.upper)

theorem MinOn.le_right (hm : M.MinOn S T U) : M.price U ≤ M.price T :=
  hm.le (hm.lower.trans hm.upper) Subset.rfl

theorem MinOn.lt_of_ssubset (hm : M.MinOn S T U) (hs : M.Separates S T)
    (hx : S ⊆ X) (hxu : X ⊂ U) : M.price U < M.price X :=
  lt_of_le_of_ne (hm.le hx (hxu.1.trans hm.upper)) (hs hx hxu hm.upper).symm

theorem MinOn.lt_of_ssuperset (hm : M.MinOn S T U) (hs : M.Separates S T)
    (hux : U ⊂ X) (hx : X ⊆ T) : M.price U < M.price X :=
  lt_of_le_of_ne (hm.le (hm.lower.trans hux.1) hx) (hs hm.lower hux hx)

end

theorem MinOn.fixed (hm : M.MinOn S T S) : M.Fixed cap S T := by
  rintro ⟨_, ht, hr, hlt⟩
  exact hlt.not_ge (hm.le hr.subset ht)

variable [AddCommGroup K]

theorem Passage.projected (hp : M.Passage S T p) (hl : M.Laws)
    (hf : ∀ ⦃X Y⦄, X ⊆ Y → f X ⊆ f Y)
    (hg : ∀ X Y, f Y \ f X ⊆ Y \ X) :
    M.Passage (f S) (f T) (project f p) := by
  induction hp with
  | nil => exact .nil _
  | @cons s x t l h h' _ ih =>
    rw [project_cons]
    by_cases he : f s = f x
    · simpa only [he, ↓reduceIte] using ih
    · simp only [he, ↓reduceIte]
      exact .cons ⟨hf h.1, fun hrev => he ((hf h.1).antisymm hrev)⟩
        (hl.hered (hg s x) h') ih

theorem Passage.meet (hp : M.Passage S T p) (hl : M.Laws) (Z : Finset α) :
    M.Passage (S ∩ Z) (T ∩ Z) (project (· ∩ Z) p) :=
  hp.projected hl (fun _ _ h => inter_subset_inter_right h) (fun x y => meet_move_subset x y Z)

theorem Passage.join (hp : M.Passage S T p) (hl : M.Laws) (Z : Finset α) :
    M.Passage (S ∪ Z) (T ∪ Z) (project (· ∪ Z) p) :=
  hp.projected hl (fun _ _ h => union_subset_union_left h) (fun x y => join_move_subset x y Z)

theorem Passage.diff (hp : M.Passage S T p) (hl : M.Laws) (Z : Finset α) :
    M.Passage (S \ Z) (T \ Z) (project (· \ Z) p) :=
  hp.projected hl (fun _ _ h _ hx => mem_sdiff.mpr
    ⟨h (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩) (fun x y => diff_move_subset x y Z)

theorem Laws.submod (hl : M.Laws) (X Y : Finset α) :
    M.price (X ∩ Y) + M.price (X ∪ Y) ≤ M.price X + M.price Y :=
  hl.meet Subset.rfl Y

variable [IsOrderedAddMonoid K]

section
omit [DecidableEq α]

/-- Useful cancellation forms of the projection inequalities. -/
theorem cancel_le {a b c d : K} (h : a + b ≤ c + d) (hb : d ≤ b) : a ≤ c :=
  (add_le_add_iff_right d).mp ((add_le_add le_rfl hb).trans h)

theorem cancel_lt {a b c d : K} (h : a + b ≤ c + d) (hb : d < b) : a < c :=
  (add_lt_add_iff_right d).mp ((add_lt_add_right hb a).trans_le h)

end

theorem Laws.meet_le (hl : M.Laws) (h : X ⊆ Y)
    (hz : M.price Z ≤ M.price (Y ∪ Z)) :
    M.step (X ∩ Z) (Y ∩ Z) ≤ M.step X Y :=
  cancel_le (hl.meet h _) hz

theorem Laws.join_le (hl : M.Laws) (h : X ⊆ Y)
    (hz : M.price Z ≤ M.price (X ∩ Z)) :
    M.step (X ∪ Z) (Y ∪ Z) ≤ M.step X Y :=
  cancel_le (hl.join h _) hz

theorem Laws.meet_lt (hl : M.Laws) (h : X ⊆ Y)
    (hz : M.price Z < M.price (Y ∪ Z)) :
    M.step (X ∩ Z) (Y ∩ Z) < M.step X Y :=
  cancel_lt (hl.meet h _) hz

theorem Laws.join_lt (hl : M.Laws) (h : X ⊆ Y)
    (hz : M.price Z < M.price (X ∩ Z)) :
    M.step (X ∪ Z) (Y ∪ Z) < M.step X Y :=
  cancel_lt (hl.join h _) hz

theorem MinOn.retains (hm : M.MinOn S T U) (hl : M.Laws) (hs : M.Separates S T)
    (hi : M.MinOn S V V) (hv : V ⊆ T) : V ⊆ U := by
  by_contra hn
  have hlt : M.price U < M.price (U ∪ V) :=
    hm.lt_of_ssuperset hs ⟨subset_union_left, fun h => hn (union_subset_right h)⟩
      (union_subset hm.upper hv)
  exact hlt.not_ge (hl.join_le (X := U) (Y := U) Subset.rfl
    (hi.le (subset_inter hm.lower hi.lower) inter_subset_right))

theorem MinOn.unique (hm : M.MinOn S T U) (hl : M.Laws) (hs : M.Separates S T)
    (hm' : M.MinOn S T V) : U = V :=
  (hm'.retains hl hs hm.to_self hm.upper).antisymm (hm.retains hl hs hm'.to_self hm'.upper)

theorem MinOn.compose (hi : M.MinOn S U U) (hl : M.Laws) (hu : M.MinOn U T T) :
    M.MinOn S T T := by
  refine ⟨hi.lower.trans hu.lower, Subset.rfl, ?_⟩
  intro X hx hx'
  exact (hu.le subset_union_right (union_subset hx' hu.lower)).trans
    (hl.join_le (X := X) (Y := X) Subset.rfl
      (hi.le (subset_inter hx hi.lower) inter_subset_right))

theorem MinOn.compose_left (hi : M.MinOn S U S) (hl : M.Laws) (hu : M.MinOn U T U) :
    M.MinOn S T S := by
  refine ⟨Subset.rfl, hi.upper.trans hu.upper, ?_⟩
  intro X hx hx'
  exact (hi.le (subset_inter hx hi.upper) inter_subset_right).trans
    (hl.meet_le (X := X) (Y := X) Subset.rfl
      (hu.le subset_union_right (union_subset hx' hu.upper)))

/-- The subtracted unions are all competitors for the projecting minimum. -/
theorem Reaches.meet (hr : M.Reaches cap S T) (hl : M.Laws) (hc : Downward cap)
    (hm : M.MinOn Z T Z) (hs : S ⊆ Z) :
    M.Reaches cap S Z := by
  obtain ⟨p, hp, hb⟩ := hr
  have h := hp.meet hl Z
  rw [inter_eq_left.mpr hs, inter_eq_right.mpr hm.upper] at h
  refine ⟨_, h, ?_⟩
  intro e he
  obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
  obtain ⟨_, hxy, hyt, _⟩ := hp.mem ha
  exact hc (hl.meet_le hxy.1 (hm.le subset_union_right (union_subset hyt hm.upper))) (hb a ha)

/-- Apply the join projection to every step of the second passage. -/
theorem Reaches.join (hr : M.Reaches cap S T) (hl : M.Laws) (hc : Downward cap)
    (hm : M.MinOn S Z Z) : M.Reaches cap Z (T ∪ Z) := by
  obtain ⟨p, hp, hb⟩ := hr
  have h := hp.join hl Z
  rw [union_eq_right.mpr hm.lower] at h
  refine ⟨_, h, ?_⟩
  intro e he
  obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
  obtain ⟨hsx, hxy, _, _⟩ := hp.mem ha
  exact hc (hl.join_le hxy.1 (hm.le (subset_inter hsx hm.lower) inter_subset_right)) (hb a ha)

theorem Reaches.support (hr : M.Reaches cap S T) (hl : M.Laws) (hc : Downward cap)
    (hm : M.MinOn S T U) : M.Supported cap S U :=
  ⟨hr.meet hl hc hm.from_self hm.lower, hm.to_self⟩

theorem Supported.compose (hu : M.Supported cap S U) (hl : M.Laws)
    (hv : M.Supported cap U V) : M.Supported cap S V :=
  ⟨hu.1.trans hv.1, hu.2.compose hl hv.2⟩

theorem Supported.union (hu : M.Supported cap S U) (hl : M.Laws) (hc : Downward cap)
    (hv : M.Supported cap S V) (hs : M.Separates S (U ∪ V)) : M.Supported cap S (U ∪ V) := by
  have hr := hu.1.trans (hv.1.join hl hc hu.2)
  rw [union_comm] at hr
  obtain ⟨W, hw⟩ := M.exists_minOn hr.subset
  have hle : U ∪ V ⊆ W :=
    union_subset (hw.retains hl hs hu.2 subset_union_left)
      (hw.retains hl hs hv.2 subset_union_right)
  exact ⟨hr, (hw.upper.antisymm hle) ▸ hw⟩

/-- A saving can always be made at a supported endpoint under the same cap. -/
theorem Gain.supported (hg : M.Gain cap S N) (hl : M.Laws) (hc : Downward cap) :
    ∃ U, U ⊆ N ∧ M.Supported cap S U ∧ M.price U < M.price S := by
  obtain ⟨T, ht, hr, hlt⟩ := hg
  obtain ⟨U, hm⟩ := M.exists_minOn hr.subset
  exact ⟨U, hm.upper.trans ht, hr.support hl hc hm, hm.le_right.trans_lt hlt⟩

end Model

end Planar.Sweep
end

-- Planar.SweepHeld
section
/-!
# The cost of held demands

For a fixed-old argument the charge is the indicator that some remaining
argument is missing from the lower endpoint. When a demand meets both
shores and misses the centre, the held charge is the sum of two such
indicators. We work first with a single demand of unit weight.
-/

namespace Planar.Sweep.Held

open Finset Demand

variable {α : Type*} [DecidableEq α] {X Y S O D A B C W U V : Finset α}

/-- Unit fixed-old charge. -/
def miss (D X : Finset α) : ℤ := bit (¬ D ⊆ X)

def heldFee (S O D X Y : Finset α) : ℤ :=
  if Disjoint D S ∨ Disjoint D O then fee D X Y
  else if D ⊆ S ∪ O then miss (D ∩ S) X + miss (D ∩ O) X
  else miss D X

theorem miss_zero (h : D ⊆ X) : miss D X = 0 := by simp [miss, bit, h]
theorem miss_one (h : ¬ D ⊆ X) : miss D X = 1 := by simp [miss, bit, h]

theorem miss_anti (D : Finset α) (h : X ⊆ Y) : miss D Y ≤ miss D X :=
  bit_mono (fun hn hd => hn (hd.trans h))

theorem miss_submod (D X Y : Finset α) :
    miss D (X ∩ Y) + miss D (X ∪ Y) ≤ miss D X + miss D Y := by
  apply bit_pair
  · intro hn
    by_cases h : D ⊆ X
    · exact .inr (fun hy => hn (subset_inter h hy))
    · exact .inl h
  · exact fun hn => .inl (fun h => hn (h.trans subset_union_left))
  · exact fun _ hn => ⟨fun h => hn (h.trans subset_union_left),
      fun h => hn (h.trans subset_union_right)⟩

theorem miss_meet (D : Finset α) (h : X ⊆ Y) (Z : Finset α) :
    miss D (X ∩ Z) + miss D (Y ∪ Z) ≤ miss D X + miss D Z :=
  (add_le_add le_rfl (miss_anti D (union_subset_union_left h))).trans (miss_submod ..)

theorem miss_join (D X Z : Finset α) :
    miss D (X ∪ Z) + miss D (X ∩ Z) ≤ miss D X + miss D Z := by
  rw [add_comm]; exact miss_submod ..

theorem held_meet (S O D : Finset α) (h : X ⊆ Y) (Z : Finset α) :
    heldFee S O D (X ∩ Z) (Y ∩ Z) + heldFee S O D (Y ∪ Z) (Y ∪ Z) ≤
      heldFee S O D X Y + heldFee S O D Z Z := by
  unfold heldFee
  split
  · exact fee_meet D h Z
  · split
    · have h₁ := miss_meet (D ∩ S) h Z
      have h₂ := miss_meet (D ∩ O) h Z
      omega
    · exact miss_meet D h Z

theorem held_join [Fintype α] (S O D : Finset α) (h : X ⊆ Y) (Z : Finset α) :
    heldFee S O D (X ∪ Z) (Y ∪ Z) + heldFee S O D (X ∩ Z) (X ∩ Z) ≤
      heldFee S O D X Y + heldFee S O D Z Z := by
  unfold heldFee
  split
  · exact fee_join D h Z
  · split
    · have h₁ := miss_join (D ∩ S) X Z
      have h₂ := miss_join (D ∩ O) X Z
      omega
    · exact miss_join D X Z

theorem fee_le_miss (D : Finset α) (h : X ⊆ Y) : fee D X Y ≤ miss D X := by
  apply bit_mono
  rintro (hs | hs) hsub
  · obtain ⟨a, ha, hn⟩ := hs.2
    exact hn (hsub ha)
  · obtain ⟨a, ha, hn⟩ := hs.2
    exact hn (h (hsub ha))

theorem fee_eq_miss (h : X ⊆ Y) (hd : ¬ Disjoint D X) : fee D X Y = miss D X := by
  apply le_antisymm (fee_le_miss D h)
  apply bit_mono
  intro hn
  obtain ⟨a, ha, hx⟩ := not_disjoint_iff.mp hd
  exact Or.inl ⟨⟨a,ha,hx⟩, not_subset.mp hn⟩

theorem cover_subset (hd : D ⊆ S ∪ O) (X : Finset α) :
    D ⊆ X ↔ D ∩ S ⊆ X ∧ D ∩ O ⊆ X := by
  constructor
  · exact fun h => ⟨inter_subset_left.trans h, inter_subset_left.trans h⟩
  · rintro ⟨h₁,h₂⟩ a ha
    exact (mem_union.mp (hd ha)).elim
      (fun hs => h₁ (mem_inter.mpr ⟨ha,hs⟩)) (fun ho => h₂ (mem_inter.mpr ⟨ha,ho⟩))

theorem miss_le_parts (hd : D ⊆ S ∪ O) (X : Finset α) :
    miss D X ≤ miss (D ∩ S) X + miss (D ∩ O) X := by
  have h₂ := (bit_bounds (¬ D ∩ O ⊆ X)).1
  by_cases h : D ∩ S ⊆ X
  · rw [miss_zero h, zero_add]
    exact bit_mono (fun hn ho => hn ((cover_subset hd X).mpr ⟨h,ho⟩))
  · rw [miss_one h]
    exact (bit_bounds _).2.trans (le_add_of_nonneg_right h₂)

theorem held_dominates (S O D : Finset α) (h : X ⊆ Y) :
    fee D X Y ≤ heldFee S O D X Y := by
  unfold heldFee
  split
  · exact le_rfl
  · split
    · next hd => exact (fee_le_miss D h).trans (miss_le_parts hd X)
    · exact fee_le_miss D h

theorem held_right (O D : Finset α) (hs : S ⊆ X) (hxy : X ⊆ Y) :
    heldFee S O D X Y = fee D X Y := by
  unfold heldFee
  split
  · rfl
  · next h =>
    have hdx : ¬ Disjoint D X := fun hd => h (Or.inl (hd.mono_right hs))
    rw [fee_eq_miss hxy hdx]
    split
    · next hd =>
      rw [miss_zero (inter_subset_right.trans hs : D ∩ S ⊆ X), zero_add]
      apply bit_eq.mpr
      exact not_congr ⟨fun ho => (cover_subset hd X).mpr ⟨inter_subset_right.trans hs,ho⟩,
        fun h => inter_subset_left.trans h⟩
    · rfl

theorem split_add_disjoint (hd : Disjoint D O) (X : Finset α) :
    Split D (X ∪ O) ↔ Split D X := by
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact ⟨⟨a, ha, (mem_union.mp ha').resolve_right (disjoint_left.mp hd ha)⟩,
      b, hb, (notMem_union.mp hb').1⟩
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact ⟨⟨a, ha, mem_union_left _ ha'⟩,
      b, hb, notMem_union.mpr ⟨hb', disjoint_left.mp hd hb⟩⟩

theorem fee_add_disjoint (h : Disjoint D A) (h' : Disjoint D B) (X Y : Finset α) :
    fee D (X ∪ A) (Y ∪ B) = fee D X Y := by
  apply bit_eq.mpr
  rw [Pays, Pays, split_add_disjoint h, split_add_disjoint h']

theorem fee_disjoint (h : Disjoint D X) (h' : Disjoint D Y) : fee D X Y = 0 := by
  have hn : ¬ Pays D X Y := by
    rintro (hs | hs)
    · obtain ⟨a,ha,ha'⟩ := hs.1
      exact disjoint_left.mp h ha ha'
    · obtain ⟨a,ha,ha'⟩ := hs.1
      exact disjoint_left.mp h' ha ha'
  simp [fee, bit, hn]

theorem miss_add_disjoint (hd : Disjoint D O) (X : Finset α) :
    miss D (X ∪ O) = miss D X := by
  apply bit_eq.mpr
  exact not_congr ⟨fun h _ ha => (mem_union.mp (h ha)).resolve_right
      (disjoint_left.mp hd ha), fun h => h.trans subset_union_left⟩

/-- Restoring the ordinary price after changing the opposite shore. -/
theorem held_left (D : Finset α) (hd : Disjoint S O) (hxy : X ⊆ Y) (hy : Y ⊆ S) :
    heldFee S O D X Y + fee D (S ∪ O) (S ∪ O) = fee D S S + fee D (X ∪ O) (Y ∪ O) := by
  by_cases ho : Disjoint D O
  · simp only [heldFee, ho, or_true, ↓reduceIte, fee_add_disjoint ho ho, add_comm]
  by_cases hs : Disjoint D S
  · have hx := hs.mono_right (hxy.trans hy)
    have hy' := hs.mono_right hy
    simp only [heldFee, hs, true_or, ↓reduceIte, fee_disjoint hx hy', fee_disjoint hs hs,
      union_comm X O, union_comm Y O, union_comm S O, fee_add_disjoint hs hs,
      fee_add_disjoint hx hy']
  have hso : ¬ Disjoint D (S ∪ O) := fun h => ho (h.mono_right subset_union_right)
  have hxo : ¬ Disjoint D (X ∪ O) := fun h => ho (h.mono_right subset_union_right)
  have hn : ¬ D ∩ O ⊆ S := by
    obtain ⟨a, ha, ho'⟩ := not_disjoint_iff.mp ho
    exact fun h => disjoint_left.mp hd (h (mem_inter.mpr ⟨ha,ho'⟩)) ho'
  have hn' : ¬ D ⊆ S := fun h => hn (inter_subset_left.trans h)
  rw [fee_eq_miss Subset.rfl hso, fee_eq_miss Subset.rfl hs, miss_one hn',
    fee_eq_miss (union_subset_union_left hxy) hxo]
  by_cases hc : D ⊆ S ∪ O
  · have hm : miss D (X ∪ O) = miss (D ∩ S) X := by
      rw [← miss_add_disjoint (hd.mono_left (inter_subset_right (s₁ := D))) X]
      apply bit_eq.mpr
      exact not_congr ⟨fun h => inter_subset_left.trans h,
        fun h => (cover_subset hc _).mpr ⟨h, inter_subset_right.trans subset_union_right⟩⟩
    have h₀ : ¬ D ∩ O ⊆ X := fun h => hn (h.trans (hxy.trans hy))
    simp only [heldFee, hs, ho, or_false, hc, ↓reduceIte, miss_one h₀, miss_zero hc, hm,
      add_zero]
    exact add_comm ..
  · have h₀ : ¬ D ⊆ X ∪ O := fun h => hc (h.trans (union_subset_union_left (hxy.trans hy)))
    have h₁ : ¬ D ⊆ X := fun h => h₀ (h.trans subset_union_left)
    simp only [heldFee, hs, ho, or_false, hc, ↓reduceIte, miss_one h₀, miss_one h₁, miss_one hc]

/-- Additions in the opposite shore have the same relative increment
after inserting them at any smaller base. -/
theorem held_insert (D : Finset α) (hd : Disjoint S O) (hw : W ⊆ S)
    (hab : A ⊆ B) (hb : B ⊆ O) :
    heldFee S O D (A ∪ W) (B ∪ W) + fee D S S =
      fee D (A ∪ S) (B ∪ S) + heldFee S O D W W := by
  have ha := hab.trans hb
  by_cases hs : Disjoint D S
  · have hw' := hs.mono_right hw
    simp only [heldFee, hs, true_or, ↓reduceIte, fee_disjoint hw' hw', fee_disjoint hs hs,
      fee_add_disjoint hs hs, fee_add_disjoint hw' hw']
  by_cases ho : Disjoint D O
  · simp only [heldFee, ho, or_true, ↓reduceIte, union_comm A W, union_comm B W,
      union_comm A S, union_comm B S, fee_add_disjoint (ho.mono_right ha) (ho.mono_right hb),
      add_comm]
  rw [← held_right O D (Subset.rfl (s := S)) Subset.rfl,
    ← held_right O D subset_union_right (union_subset_union_left hab)]
  by_cases hc : D ⊆ S ∪ O
  · have h₁ : Disjoint (D ∩ S) A := (hd.mono_left inter_subset_right).mono_right ha
    have h₂ : Disjoint (D ∩ O) S := hd.symm.mono_left inter_subset_right
    have h₃ : Disjoint (D ∩ O) W := h₂.mono_right hw
    have hW : miss (D ∩ O) W = miss (D ∩ O) S := by
      have h := miss_add_disjoint h₃ ∅
      have h' := miss_add_disjoint h₂ ∅
      simp only [empty_union] at h h'
      exact h.trans h'.symm
    simp only [heldFee, hs, ho, or_false, hc, ↓reduceIte, miss_add_disjoint h₂,
      miss_add_disjoint h₃, hW]
    rw [union_comm A W, union_comm A S, miss_add_disjoint h₁, miss_add_disjoint h₁]
    omega
  · have h₀ : ¬ D ⊆ A ∪ W := fun h =>
      hc (h.trans (union_subset (ha.trans subset_union_right) (hw.trans subset_union_left)))
    have h₁ : ¬ D ⊆ A ∪ S := fun h =>
      hc (h.trans (union_subset (ha.trans subset_union_right) subset_union_left))
    have h₂ : ¬ D ⊆ S := fun h => hc (h.trans subset_union_left)
    have h₃ : ¬ D ⊆ W := fun h => h₂ (h.trans hw)
    simp only [heldFee, hs, ho, or_false, hc, ↓reduceIte, miss_one h₀, miss_one h₁,
      miss_one h₂, miss_one h₃]

end Planar.Sweep.Held
end

-- Planar.SweepSort
section
/-!
# Comparing passages by their largest differing key

A passage has no repeated steps. With injective keys, the decreasing
lexicographic comparison is therefore decided by the largest step in the
symmetric difference. This formulation makes common steps cancel, including
the case when one sorted list is a proper initialSegment of the other.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} {M : Model α K}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e : Step α}
  {goal : Finset α → Prop}

/-- Only keys of proper steps in the interval need be injective. -/
def SeparateKeys (M : Model α K) (L N : Finset α) : Prop :=
  ∀ ⦃a b : Step α⦄, L ⊆ a.1 → a.1 ⊂ a.2 → a.2 ⊆ N →
    L ⊆ b.1 → b.1 ⊂ b.2 → b.2 ⊆ N → M.key a = M.key b → a = b

theorem SeparateKeys.restrict (hk : M.SeparateKeys L N) (hs : L ⊆ S) (ht : T ⊆ N) :
    M.SeparateKeys S T :=
  fun _ _ ha ha' ha'' hb hb' hb'' =>
    hk (hs.trans ha) ha' (ha''.trans ht) (hs.trans hb) hb' (hb''.trans ht)

section
variable [LinearOrder K]

/-- The higher-priority list `p` omits a step of `q` above every step new to `p`. -/
def Better (M : Model α K) (p q : List (Step α)) : Prop :=
  ∃ e ∈ q, e ∉ p ∧ ∀ a ∈ p, a ∉ q → M.key a < M.key e

theorem Better.irrefl : ¬ M.Better p p := by
  rintro ⟨_, he, hn, _⟩
  exact hn he

theorem Better.trans (hpq : M.Better p q) (hqr : M.Better q r) : M.Better p r := by
  obtain ⟨a, ha, hna, hka⟩ := hpq
  obtain ⟨b, hb, hnb, hkb⟩ := hqr
  rcases le_or_gt (M.key a) (M.key b) with hab | hba
  · have hbn : b ∉ p := fun h => (hka b h hnb).not_ge hab
    refine ⟨b, hb, hbn, ?_⟩
    intro x hx hnx
    by_cases h : x ∈ q
    · exact hkb x h hnx
    · exact (hka x hx h).trans_le hab
  · have har : a ∈ r := by
      by_contra hn
      exact hba.not_ge (hkb a ha hn).le
    refine ⟨a, har, hna, ?_⟩
    intro x hx hnx
    by_cases h : x ∈ q
    · exact (hkb x h hnx).trans hba
    · exact hka x hx h

theorem Better.append_right (hpq : M.Better p q) (hd : List.Disjoint q r) :
    M.Better (p ++ r) (q ++ r) := by
  obtain ⟨e, he, hn, hk⟩ := hpq
  refine ⟨e, List.mem_append_left _ he,
    fun h => (List.mem_append.mp h).elim hn (hd he), ?_⟩
  intro a ha hna
  exact hk a ((List.mem_append.mp ha).resolve_right (fun h => hna (List.mem_append_right _ h)))
    (fun h => hna (List.mem_append_left _ h))

theorem Better.append_left (hpq : M.Better p q) (hd : List.Disjoint r q) :
    M.Better (r ++ p) (r ++ q) := by
  obtain ⟨e, he, hn, hk⟩ := hpq
  refine ⟨e, List.mem_append_right _ he,
    fun h => (List.mem_append.mp h).elim (fun h' => hd h' he) hn, ?_⟩
  intro a ha hna
  exact hk a ((List.mem_append.mp ha).resolve_left (fun h => hna (List.mem_append_left _ h)))
    (fun h => hna (List.mem_append_right _ h))

theorem Better.under {cap : K → Prop} (hpq : M.Better p q) (hc : Downward cap)
    (hq : M.Under cap q) : M.Under cap p := by
  obtain ⟨e, he, _, hk⟩ := hpq
  intro a ha
  by_cases h : a ∈ q
  · exact hq a h
  · exact hc (hk a ha h).le (hq e he)

theorem exists_max_key (M : Model α K) {P : Step α → Prop} (h : ∃ a ∈ p, P a) :
    ∃ a ∈ p, P a ∧ ∀ e ∈ p, P e → M.key e ≤ M.key a := by
  classical
  obtain ⟨a, ha, hpa⟩ := h
  obtain ⟨x, hx, hmax⟩ := exists_max_image (p.toFinset.filter P) M.key
    ⟨a, mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hpa⟩⟩
  obtain ⟨hx, hpx⟩ := mem_filter.mp hx
  exact ⟨x, List.mem_toFinset.mp hx, hpx,
    fun e he hpe => hmax e (mem_filter.mpr ⟨List.mem_toFinset.mpr he, hpe⟩)⟩

/-- An operation may delete steps, or replace a changed step by any number
of strictly smaller ones. All unchanged steps may be kept. -/
theorem Better.of_drop {P : Step α → Prop} (h : ∃ a ∈ p, P a)
    (hnew : ∀ e ∈ q, (e ∈ p ∧ ¬ P e) ∨ ∃ a ∈ p, P a ∧ M.key e < M.key a) :
    M.Better q p := by
  obtain ⟨a, ha, hpa, hm⟩ := M.exists_max_key h
  refine ⟨a, ha, ?_, ?_⟩
  · intro hae
    rcases hnew a hae with h | ⟨x, hx, hpx, hlt⟩
    · exact h.2 hpa
    · exact hlt.not_ge (hm x hx hpx)
  · intro e he hne
    rcases hnew e he with h | ⟨x, hx, hpx, hlt⟩
    · exact (hne h.1).elim
    · exact hlt.trans_le (hm x hx hpx)

/-- Minimize from the highest key down. This is a finite existence argument
on the possible differences, and imposes no finiteness assumption on `K`. -/
private theorem exists_best (M : Model α K) (s : Finset (Step α))
    (P : List (Step α) → Prop) (hn : ∃ p, P p)
    (hs : ∀ p, P p → ∀ q, P q → ∀ a ∈ p, a ∉ q → a ∈ s) :
    ∃ p, P p ∧ ∀ q, P q → ¬ M.Better q p := by
  classical
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨e, he, hm⟩ := exists_max_image s M.key h
      by_cases h' : ∃ p, P p ∧ e ∉ p
      · obtain ⟨p, ⟨hp, hne⟩, hopt⟩ := ih (s.erase e) (erase_ssubset he)
          (fun p => P p ∧ e ∉ p) h' (by
            intro p hp q hq a ha han
            exact mem_erase.mpr ⟨fun heq => hp.2 (heq ▸ ha), hs p hp.1 q hq.1 a ha han⟩)
        refine ⟨p, hp, ?_⟩
        intro q hq hb
        by_cases heq : e ∈ q
        · obtain ⟨a, ha, han, hk⟩ := hb
          exact (hk e heq hne).not_ge (hm a (hs p hp q hq a ha han))
        · exact hopt q ⟨hq, heq⟩ hb
      · apply ih (s.erase e) (erase_ssubset he) P hn
        intro p hp q hq a ha han
        exact mem_erase.mpr ⟨fun heq => h' ⟨q, hq, heq ▸ han⟩, hs p hp q hq a ha han⟩
    · obtain ⟨p, hp⟩ := hn
      refine ⟨p, hp, ?_⟩
      rintro q hq ⟨a, ha, han, _⟩
      exact h ⟨a, hs p hp q hq a ha han⟩

end

variable [DecidableEq α]

/-- An increasing list is determined by its starting point and its steps. -/
theorem Passage.eq_of_same_mem (hp : M.Passage S T p) (hq : M.Passage S U q)
    (hm : ∀ e, e ∈ p ↔ e ∈ q) : p = q := by
  induction hp generalizing q with
  | nil =>
    cases hq with
    | nil => rfl
    | cons h _ _ =>
      exact False.elim (List.not_mem_nil ((hm _).mpr (List.mem_cons_self ..)))
  | @cons s x t l hx _ ht ih =>
    cases hq with
    | nil => exact False.elim (List.not_mem_nil ((hm _).mp (List.mem_cons_self ..)))
    | @cons _ y _ l' hy _ hu =>
      have he := (hm (s,x)).mp (List.mem_cons_self ..)
      have hxy : (s,x) = (s,y) :=
        (List.mem_cons.mp he).resolve_right (fun ha => hy.2 (hu.mem ha).1)
      have hxy' : x = y := congrArg Prod.snd hxy
      subst y
      apply congrArg (List.cons (s,x))
      apply ih hu
      intro e
      by_cases h : e = (s,x)
      · subst e
        have h₁ : (s,x) ∉ l := fun he => hx.2 (ht.mem he).1
        have h₂ : (s,x) ∉ l' := fun he => hx.2 (hu.mem he).1
        simp [h₁, h₂]
      · simpa only [List.mem_cons, h, false_or] using hm e

variable [LinearOrder K]

/-- Sorted optimum in an interval, with an arbitrary goal predicate. -/
structure Sorted (M : Model α K) (S N : Finset α) (goal : Finset α → Prop)
    (T : Finset α) (p : List (Step α)) : Prop where
  passage : M.Passage S T p
  upper : T ⊆ N
  target : goal T
  best : ∀ ⦃U q⦄, U ⊆ N → goal U → M.Passage S U q → ¬ M.Better q p

abbrev FixedOpt (M : Model α K) (S T : Finset α) (p : List (Step α)) :=
  M.Sorted S T (· = T) T p

theorem exists_sorted (M : Model α K)
    (hf : ∃ T p, T ⊆ N ∧ goal T ∧ M.Passage S T p) :
    ∃ T p, M.Sorted S N goal T p := by
  let P := fun p => ∃ T, T ⊆ N ∧ goal T ∧ M.Passage S T p
  have hn : ∃ p, P p := by
    obtain ⟨T, p, ht, hg, hp⟩ := hf
    exact ⟨p, T, ht, hg, hp⟩
  obtain ⟨p, ⟨T, ht, hg, hp⟩, ho⟩ := M.exists_best (N.powerset ×ˢ N.powerset) P hn (by
    rintro p ⟨T, ht, _, hp⟩ _ _ a ha _
    obtain ⟨_, hxy, hy, _⟩ := hp.mem ha
    exact mem_product.mpr ⟨mem_powerset.mpr (hxy.1.trans (hy.trans ht)),
      mem_powerset.mpr (hy.trans ht)⟩)
  exact ⟨T, p, hp, ht, hg, fun u q hu hu' hq => ho q ⟨u, hu, hu', hq⟩⟩

theorem Passage.exists_fixedOpt (hp : M.Passage S T p) : ∃ q, M.FixedOpt S T q := by
  obtain ⟨U, q, ho⟩ := M.exists_sorted (S := S) (N := T) (goal := (· = T))
    ⟨T, p, Subset.rfl, rfl, hp⟩
  have := ho.target
  subst U
  exact ⟨q, ho⟩

/-- Two different passages from the same base are distinguished by a
largest differing key. -/
theorem Passage.compare (hp : M.Passage S T p) (hq : M.Passage S U q)
    (hk : M.SeparateKeys S N) (ht : T ⊆ N) (hu : U ⊆ N) :
    p = q ∨ M.Better p q ∨ M.Better q p := by
  classical
  let P := fun e => ¬ (e ∈ p ↔ e ∈ q)
  by_cases h : ∃ a ∈ p ++ q, P a
  · obtain ⟨a, ha, hpa, hm⟩ := M.exists_max_key h
    rcases List.mem_append.mp ha with ha | ha
    · have hna : a ∉ q := fun h' => hpa (iff_of_true ha h')
      refine Or.inr (Or.inr ⟨a, ha, hna, ?_⟩)
      intro b hb hnb
      refine lt_of_le_of_ne (hm b (List.mem_append_right _ hb)
        (fun h' => hnb (h'.mpr hb))) ?_
      obtain ⟨hsb, hb', hbu, _⟩ := hq.mem hb
      obtain ⟨hsa, ha', hat, _⟩ := hp.mem ha
      intro heq
      have := hk hsb hb' (hbu.trans hu) hsa ha' (hat.trans ht) heq
      exact hna (this ▸ hb)
    · have hna : a ∉ p := fun h' => hpa (iff_of_true h' ha)
      refine Or.inr (Or.inl ⟨a, ha, hna, ?_⟩)
      intro b hb hnb
      refine lt_of_le_of_ne (hm b (List.mem_append_left _ hb)
        (fun h' => hnb (h'.mp hb))) ?_
      obtain ⟨hsb, hb', hbt, _⟩ := hp.mem hb
      obtain ⟨hsa, ha', hau, _⟩ := hq.mem ha
      intro heq
      have := hk hsb hb' (hbt.trans ht) hsa ha' (hau.trans hu) heq
      exact hna (this ▸ hb)
  · left
    apply hp.eq_of_same_mem hq
    intro a
    constructor
    · intro ha
      by_contra hn
      exact h ⟨a, List.mem_append_left _ ha, fun he => hn (he.mp ha)⟩
    · intro ha
      by_contra hn
      exact h ⟨a, List.mem_append_right _ ha, fun he => hn (he.mpr ha)⟩

theorem Sorted.unique (hp : M.Sorted S N goal T p) (hq : M.Sorted S N goal U q)
    (hk : M.SeparateKeys S N) : T = U ∧ p = q := by
  rcases hp.passage.compare hq.passage hk hp.upper hq.upper with h | h | h
  · subst q; exact ⟨hp.passage.endpoint hq.passage, rfl⟩
  · exact (hq.best hp.upper hp.target hp.passage h).elim
  · exact (hp.best hq.upper hq.target hq.passage h).elim

theorem Sorted.under {cap : K → Prop} (hp : M.Sorted S N goal T p)
    (hk : M.SeparateKeys S N) (hc : Downward cap)
    (hu : U ⊆ N) (hg : goal U) (hr : M.Reaches cap S U) : M.Under cap p := by
  obtain ⟨q, hq, hb⟩ := hr
  rcases hp.passage.compare hq hk hp.upper hu with h | h | h
  · exact h.symm ▸ hb
  · exact h.under hc hb
  · exact (hp.best hu hg hq h).elim

theorem Sorted.suffix (ho : M.Sorted S N goal T (p ++ q))
    (hp : M.Passage S U p) (hq : M.Passage U T q) : M.Sorted U N goal T q := by
  refine ⟨hq, ho.upper, ho.target, ?_⟩
  intro V r hv hg hr hb
  exact ho.best hv hg (hp.append hr) (hb.append_left (hp.disjoint hq))

theorem Sorted.initialSegment (ho : M.Sorted S N goal T (p ++ q))
    (hp : M.Passage S U p) (hq : M.Passage U T q) : M.FixedOpt S U p := by
  refine ⟨hp, Subset.rfl, rfl, ?_⟩
  intro V r _ hv hr hb
  change V = U at hv
  subst V
  exact ho.best ho.upper ho.target (hr.append hq) (hb.append_right (hp.disjoint hq))

theorem Sorted.fixedEnds (ho : M.Sorted S N goal T p) : M.FixedOpt S T p := by
  refine ⟨ho.passage, Subset.rfl, rfl, ?_⟩
  intro U r _ hu hr hb
  change U = T at hu
  subst U
  exact ho.best ho.upper ho.target hr hb

/-- A sorted optimum stops on first meeting its target. -/
theorem Sorted.first (ho : M.Sorted S N goal T p) (he : e ∈ p) : ¬ goal e.1 := by
  obtain ⟨q, r, rfl⟩ := List.append_of_mem he
  obtain ⟨U, hq, hu⟩ := ho.passage.split
  cases hu with
  | cons h h' hr =>
    intro hg
    apply ho.best (h.1.trans (hr.subset.trans ho.upper)) hg hq
    refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), ?_, ?_⟩
    · intro ha
      exact h.2 (hq.mem ha).2.2.1
    · exact fun _ ha han => (han (List.mem_append_left _ ha)).elim

end Planar.Sweep.Model
end

-- Planar.SweepGap
section
/-!
# Gaps and first savings

The meet and join projections of a sorted optimum through an interval
minimum can only differ from the original passage if there is an improved
passage. This forces the minimum to be a gap.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] {M : Model α K}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e : Step α}
  {goal : Finset α → Prop}

def Gap (M : Model α K) (S T : Finset α) (p : List (Step α)) (U : Finset α) : Prop :=
  ∃ q r, p = q ++ r ∧ M.Passage S U q ∧ M.Passage U T r

theorem Gap.subsets (hg : M.Gap S T p U) : S ⊆ U ∧ U ⊆ T := by
  obtain ⟨_, _, _, hq, hr⟩ := hg
  exact ⟨hq.subset, hr.subset⟩

theorem Passage.start (hp : M.Passage S T p) : M.Gap S T p S :=
  ⟨[], p, rfl, .nil _, hp⟩

theorem Passage.finish (hp : M.Passage S T p) : M.Gap S T p T :=
  ⟨p, [], (List.append_nil _).symm, hp, .nil _⟩

theorem Gap.next (hg : M.Gap S T p U) : U = T ∨ ∃ e ∈ p, e.1 = U := by
  obtain ⟨q, r, rfl, _, hr⟩ := hg
  cases hr with
  | nil => exact .inl rfl
  | cons _ _ _ => exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩

theorem Gap.prepend (hg : M.Gap S T p U) (hq : M.Passage V S q) :
    M.Gap V T (q ++ p) U := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hg
  exact ⟨q ++ a, b, (List.append_assoc ..).symm, hq.append ha, hb⟩

theorem Gap.append (hg : M.Gap S T p U) (hq : M.Passage T V q) :
    M.Gap S V (p ++ q) U := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hg
  exact ⟨a, b ++ q, List.append_assoc .., ha, hb.append hq⟩

theorem Passage.split_step (hp : M.Passage S T p) (he : e ∈ p) :
    ∃ q r, p = q ++ e :: r ∧ M.Passage S e.1 q ∧ M.Passage e.2 T r := by
  obtain ⟨q, r, rfl⟩ := List.append_of_mem he
  obtain ⟨v, hq, hv⟩ := hp.split
  cases hv with
  | cons _ _ hr => exact ⟨q, r, rfl, hq, hr⟩

theorem Passage.lower_gap (hp : M.Passage S T p) (he : e ∈ p) :
    M.Gap S T p e.1 := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hp.split_step he
  obtain ⟨_, h, _, h'⟩ := hp.mem he
  exact ⟨q, e :: r, rfl, hq, .cons h h' hr⟩

theorem Passage.upper_gap (hp : M.Passage S T p) (he : e ∈ p) :
    M.Gap S T p e.2 := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hp.split_step he
  obtain ⟨_, h, _, h'⟩ := hp.mem he
  exact ⟨q ++ [e], r, by simp, hq.append (.single h h'), hr⟩

/-- A missing state in the interval is straddled by some step. -/
theorem Passage.straddles (hp : M.Passage S T p) (hs : S ⊆ U) (ht : U ⊆ T)
    (hn : ¬ M.Gap S T p U) : ∃ a ∈ p, ¬ a.2 ⊆ U ∧ ¬ U ⊆ a.1 := by
  induction hp with
  | nil =>
    have := hs.antisymm ht
    subst U
    exact (hn (Passage.nil _).start).elim
  | @cons s x t l h h' ht' ih =>
    by_cases h₁ : U ⊆ s
    · have := hs.antisymm h₁
      subst U
      exact (hn (Passage.cons h h' ht').start).elim
    by_cases h₂ : x ⊆ U
    · obtain ⟨a, ha, h₁, h₂⟩ := ih h₂ ht (fun hg =>
        hn (hg.prepend (Passage.single h h')))
      exact ⟨a, List.mem_cons_of_mem _ ha, h₁, h₂⟩
    · exact ⟨_, List.mem_cons_self .., h₂, h₁⟩

variable [LinearOrder K]

/-- First strictly cheaper gap, including the passage leading to it. -/
structure Departure (M : Model α K) (S T : Finset α) (p : List (Step α)) : Prop where
  passage : M.Passage S T p
  saving : M.price T < M.price S
  first : ∀ a ∈ p, M.price S ≤ M.price a.1

abbrev LeastGain (M : Model α K) (S N T : Finset α) (p : List (Step α)) :=
  M.Sorted S N (fun X => M.price X < M.price S) T p

theorem LeastGain.departure (hg : M.LeastGain S N T p) : M.Departure S T p :=
  ⟨hg.passage, hg.target, fun _ he => le_of_not_gt (hg.first he)⟩

theorem Departure.proper (hd : M.Departure S T p) : S ⊂ T :=
  ⟨hd.passage.subset, fun h => hd.saving.ne (congrArg M.price (h.antisymm hd.passage.subset))⟩

theorem Passage.first_below (hp : M.Passage S T p) {θ : K} (hs : θ ≤ M.price S)
    (ht : M.price T < θ) :
    ∃ U q r, p = q ++ r ∧ M.Passage S U q ∧ M.Passage U T r ∧
      M.price U < θ ∧ ∀ a ∈ q, θ ≤ M.price a.1 := by
  induction hp with
  | nil => exact (ht.not_ge hs).elim
  | @cons s x t l h h' ht' ih =>
    by_cases hx : M.price x < θ
    · refine ⟨x, [(s,x)], l, rfl, .single h h', ht', hx, ?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact hs
    obtain ⟨U, q, r, hqr, hq, hr, hu, hb⟩ := ih (le_of_not_gt hx) ht
    refine ⟨U, (s,x) :: q, r, by rw [hqr, List.cons_append], .cons h h' hq, hr, hu, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hs
    · exact hb _ ha

theorem Gap.first_departure (hg : M.Gap S T p U) (hu : M.price U < M.price S) :
    ∃ W q r, p = q ++ r ∧ M.Departure S W q ∧ M.Passage W T r := by
  obtain ⟨l, r, rfl, hl, hr⟩ := hg
  obtain ⟨W, a, b, rfl, ha, hb, hw, hf⟩ := hl.first_below le_rfl hu
  exact ⟨W, a, b ++ r, List.append_assoc .., ⟨ha, hw, hf⟩, hb.append hr⟩

theorem Gain.exists_least {cap : K → Prop} (hg : M.Gain cap S N) :
    ∃ T p, M.LeastGain S N T p := by
  obtain ⟨T, ht, ⟨p, hp, _⟩, hs⟩ := hg
  exact M.exists_sorted ⟨T, p, ht, hs, hp⟩

variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem MinOn.meet_lt (hm : M.MinOn S T U) (hl : M.Laws) (hs : M.Separates S T)
    (hxy : X ⊆ Y) (hy : Y ⊆ T) (hn : ¬ Y ⊆ U) :
    M.step (X ∩ U) (Y ∩ U) < M.step X Y :=
  hl.meet_lt hxy (hm.lt_of_ssuperset hs
    ⟨subset_union_right, fun h => hn (union_subset_left h)⟩ (union_subset hy hm.upper))

theorem MinOn.join_lt (hm : M.MinOn S T U) (hl : M.Laws) (hs : M.Separates S T)
    (hx : S ⊆ X) (hxy : X ⊆ Y) (hn : ¬ U ⊆ X) :
    M.step (X ∪ U) (Y ∪ U) < M.step X Y :=
  hl.join_lt hxy (hm.lt_of_ssubset hs (subset_inter hx hm.lower)
    ⟨inter_subset_right, fun h => hn (h.trans inter_subset_left)⟩)

/-- The two projected passages together improve the sorted list if the
minimum itself was missing from the original passage. -/
theorem Passage.improve_at_min (hp : M.Passage S T p) (hl : M.Laws)
    (hs : M.Separates S T) (hm : M.MinOn S T U) (hn : ¬ M.Gap S T p U) :
    M.Better (project (· ∩ U) p ++ project (· ∪ U) p) p := by
  apply Better.of_drop (P := fun a => ¬ a.2 ⊆ U ∧ ¬ U ⊆ a.1)
    (hp.straddles hm.lower hm.upper hn)
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨a, ha, hne, rfl⟩ := mem_project.mp he
    obtain ⟨_, hxy, hy, _⟩ := hp.mem ha
    by_cases h : a.2 ⊆ U
    · left
      rw [inter_eq_left.mpr h, inter_eq_left.mpr (hxy.1.trans h)]
      exact ⟨ha, fun hh => hh.1 h⟩
    · right
      refine ⟨a, ha, ⟨h, ?_⟩, hm.meet_lt hl hs hxy.1 hy h⟩
      intro hu
      exact hne ((inter_eq_right.mpr hu).trans (inter_eq_right.mpr (hu.trans hxy.1)).symm)
  · obtain ⟨a, ha, hne, rfl⟩ := mem_project.mp he
    obtain ⟨hx, hxy, _, _⟩ := hp.mem ha
    by_cases h : U ⊆ a.1
    · left
      rw [union_eq_left.mpr h, union_eq_left.mpr (h.trans hxy.1)]
      exact ⟨ha, fun hh => hh.2 h⟩
    · right
      refine ⟨a, ha, ⟨?_, h⟩, hm.join_lt hl hs hx hxy.1 h⟩
      intro hu
      exact hne ((union_eq_right.mpr (hxy.1.trans hu)).trans (union_eq_right.mpr hu).symm)

/-- The interval minimum is visited. The goal can have variable endpoints. -/
theorem Sorted.visits (ho : M.Sorted S N goal T p) (hl : M.Laws)
    (hs : M.Separates S T) (hm : M.MinOn S T U) : M.Gap S T p U := by
  by_contra hn
  have h₁ := ho.passage.meet hl U
  have h₂ := ho.passage.join hl U
  rw [inter_eq_left.mpr hm.lower, inter_eq_right.mpr hm.upper] at h₁
  rw [union_eq_right.mpr hm.lower, union_eq_left.mpr hm.upper] at h₂
  exact ho.best ho.upper ho.target (h₁.append h₂) (ho.passage.improve_at_min hl hs hm hn)

theorem Departure.min_end (hd : M.Departure S T p) (ho : M.FixedOpt S T p)
    (hl : M.Laws) (hs : M.Separates S T) : M.MinOn S T T := by
  obtain ⟨U, hm⟩ := M.exists_minOn hd.passage.subset
  rcases (ho.visits hl hs hm).next with rfl | ⟨e, he, hu⟩
  · exact hm
  · have h := hd.first e he
    rw [hu] at h
    exact (hd.saving.not_ge (h.trans hm.le_right)).elim

/-- Each gap up to and including the predecessor has the initial state as
a minimum over its entire interval. -/
theorem Departure.min_before (hd : M.Departure S T p) (ho : M.FixedOpt S T p)
    (hl : M.Laws) (hs : M.Separates S T) (he : e ∈ p) : M.MinOn S e.1 S := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hd.passage.lower_gap he
  obtain ⟨U, hm⟩ := M.exists_minOn hq.subset
  have hg := (ho.initialSegment hq hr).visits hl (hs.restrict Subset.rfl hr.subset) hm
  have hle : M.price S ≤ M.price U := by
    rcases hg.next with hu | ⟨a, ha, hu⟩
    · rw [hu]; exact hd.first _ he
    · rw [← hu]; exact hd.first _ (List.mem_append_left _ ha)
  exact ⟨Subset.rfl, hq.subset, fun _ hx hx' => hle.trans (hm.le hx hx')⟩

theorem LeastGain.min_end (hg : M.LeastGain S N T p) (hl : M.Laws)
    (hs : M.Separates S N) : M.MinOn S T T :=
  hg.departure.min_end hg.fixedEnds hl (hs.restrict Subset.rfl hg.upper)

/-- If a gain is possible, the fixed-end optimum has a first cheaper gap. -/
theorem FixedOpt.has_departure (ho : M.FixedOpt S T p) (hl : M.Laws)
    (hs : M.Separates S T) {cap : K → Prop} (hg : M.Gain cap S T) :
    ∃ U q r, p = q ++ r ∧ M.Departure S U q ∧ M.Passage U T r := by
  obtain ⟨X, hx, hr, hlt⟩ := hg
  obtain ⟨U, hm⟩ := M.exists_minOn ho.passage.subset
  exact (ho.visits hl hs hm).first_departure ((hm.le hr.subset hx).trans_lt hlt)

end Planar.Sweep.Model
end

-- Planar.SweepCanonical
section
/-!
# Canonical gains

A least gain can be inserted before a suffix and the suffix replayed by
union. The common steps of the inserted gain and the old departure are
stationary on replay, so the largest differing step gives a strict
improvement whenever the inserted gain was better.

The goal closure condition covers both prescribed ends and thresholds on
any monotone projection of the signed key, such as the refined price.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [LinearOrder K] {M : Model α K}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)}
  {goal : Finset α → Prop} {cap : K → Prop}

/-- Extending within the interval without a price increase preserves the goal. -/
def ClosedGoal (M : Model α K) (S N : Finset α) (goal : Finset α → Prop) : Prop :=
  ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ N → M.price Y ≤ M.price X → goal X → goal Y

theorem ClosedGoal.restrict (hc : M.ClosedGoal S N goal) (hx : S ⊆ X) :
    M.ClosedGoal X N goal :=
  fun _ _ h₁ => hc (hx.trans h₁)

theorem closedGoal_end : M.ClosedGoal S N (· = N) := by
  intro X Y _ hxy hy _ hx
  subst X
  exact hy.antisymm hxy

theorem closedGoal_threshold {R : Type*} [Preorder R] {π : K → R}
    (hπ : Monotone π) (θ : R) :
    M.ClosedGoal S N (fun X => π (M.price X) < θ) :=
  fun _ _ _ _ _ hle hlt => (hπ hle).trans_lt hlt

variable [DecidableEq α]

theorem LeastGain.affordable (ho : M.LeastGain S N T p) (hk : M.SeparateKeys S N)
    (hc : Downward cap) : M.Gain cap S N ↔ M.Under cap p := by
  constructor
  · rintro ⟨U, hu, hr, hlt⟩
    exact ho.under hk hc hu hlt hr
  · exact fun hb => ⟨T, ho.upper, ⟨p, ho.passage, hb⟩, ho.target⟩

theorem Departure.gain (hd : M.Departure S T p) (ht : T ⊆ N) :
    M.Gain (fun _ => True) S N :=
  ⟨T, ht, ⟨p, hd.passage, fun _ _ => trivial⟩, hd.saving⟩

theorem Sorted.start_not_goal (ho : M.Sorted S N goal T p) (hne : S ≠ T) :
    ¬ goal S := by
  have hp := ho.passage
  cases hp with
  | nil => exact (hne rfl).elim
  | cons _ _ _ => exact ho.first (List.mem_cons_self ..)

/-- Before a threshold has been met, the eventual threshold crossing
supplies a strictly cheaper gap. -/
theorem Sorted.threshold_departure {R : Type*} [Preorder R] {π : K → R} {θ : R}
    (ho : M.Sorted S N (fun X => π (M.price X) < θ) T p)
    (hπ : Monotone π) (hne : S ≠ T) :
    ∃ U q r, p = q ++ r ∧ M.Departure S U q ∧ M.Passage U T r := by
  apply ho.passage.finish.first_departure
  by_contra! h
  exact ho.start_not_goal hne ((hπ h).trans_lt ho.target)

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- Every step of the old departure has a lower end missing some site of
the cheaper new endpoint. -/
theorem Departure.misses (hd : M.Departure S W p) (ho : M.FixedOpt S W p)
    (hl : M.Laws) (hs : M.Separates S W) (hu : S ⊆ U) (hlt : M.price U < M.price S)
    {a : Step α} (ha : a ∈ p) : ¬ U ⊆ a.1 :=
  fun h => hlt.not_ge ((hd.min_before ho hl hs ha).le hu h)

/-- The path obtained by inserting the new gain and replaying the old
suffix is strictly better if the new gain improves the old departure. -/
theorem Departure.replay_better (hd : M.Departure S W p) (ho : M.FixedOpt S W p)
    (hq : M.Passage W T q) (hl : M.Laws) (hs : M.Separates S N)
    (hg : M.LeastGain S N U r) (ht : T ⊆ N) (hb : M.Better r p) :
    M.Better (r ++ project (· ∪ U) (p ++ q)) (p ++ q) := by
  obtain ⟨a, ha, han, hkey⟩ := hb
  have hm := hg.min_end hl hs
  have h₁ := hd.misses ho hl (hs.restrict Subset.rfl (hq.subset.trans ht))
    hg.passage.subset hg.target ha
  have ha' : a ∈ p ++ q := List.mem_append_left _ ha
  apply Better.of_drop (P := fun e => ¬ U ⊆ e.1 ∧ e ∉ r) ⟨a, ha', h₁, han⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · by_cases he' : e ∈ p
    · exact .inl ⟨List.mem_append_left _ he', fun h => h.2 he⟩
    · exact .inr ⟨a, ha', ⟨h₁, han⟩, hkey e he he'⟩
  · obtain ⟨b, hb, hne, rfl⟩ := mem_project.mp he
    obtain ⟨hsb, hxy, _, _⟩ := (hd.passage.append hq).mem hb
    by_cases h : U ⊆ b.1
    · left
      rw [union_eq_left.mpr h, union_eq_left.mpr (h.trans hxy.1)]
      exact ⟨hb, fun hh => hh.1 h⟩
    · right
      refine ⟨b, hb, ⟨h, ?_⟩, hm.join_lt hl (hs.restrict Subset.rfl hg.upper) hsb hxy.1 h⟩
      intro hbr
      have hy := (hg.passage.mem hbr).2.2.1
      exact hne ((union_eq_right.mpr (hxy.1.trans hy)).trans (union_eq_right.mpr hy).symm)

/-- In an optimal suffix every departure agrees with the unique least gain
in the entire remaining domain, including sites outside the old endpoint. -/
theorem Sorted.least_departure (ho : M.Sorted S N goal T (p ++ q))
    (hd : M.Departure S W p) (hq : M.Passage W T q) (hl : M.Laws)
    (hs : M.Separates S N) (hk : M.SeparateKeys S N) (hc : M.ClosedGoal S N goal) :
    M.LeastGain S N W p := by
  have hw := hq.subset.trans ho.upper
  obtain ⟨U, r, hg⟩ := (hd.gain hw).exists_least
  rcases hd.passage.compare hg.passage hk hw hg.upper with he | hb | hb
  · subst r
    have := hd.passage.endpoint hg.passage
    subst U
    exact hg
  · exact (hg.best hw hd.saving hd.passage hb).elim
  · have hm := hg.min_end hl hs
    have htu : T ∪ U ⊆ N := union_subset ho.upper hg.upper
    have hle : M.price (T ∪ U) ≤ M.price T :=
      hl.join_le (X := T) (Y := T) Subset.rfl
        (hm.le (subset_inter ho.passage.subset hm.lower) inter_subset_right)
    have hgoal := hc ho.passage.subset subset_union_left htu hle ho.target
    have hr := ho.passage.join hl U
    rw [union_eq_right.mpr hm.lower] at hr
    exact (ho.best htu hgoal (hg.passage.append hr)
      (hd.replay_better (ho.initialSegment hd.passage hq) hq hl hs hg ho.upper hb)).elim

/-- Fixed upper endpoint, with a downward closed cap used only to ask
whether the first departure belongs to the capped initialSegment. -/
theorem FixedOpt.gain_iff (ho : M.FixedOpt S N p) (hl : M.Laws)
    (hs : M.Separates S N) (hk : M.SeparateKeys S N) (hc : Downward cap) :
    M.Gain cap S N ↔ ∃ U q r, p = q ++ r ∧ M.LeastGain S N U q ∧
      M.Under cap q ∧ M.Passage U N r := by
  constructor
  · intro hg
    obtain ⟨U, q, r, rfl, hd, hr⟩ := ho.has_departure hl hs hg
    have hg' := ho.least_departure hd hr hl hs hk closedGoal_end
    exact ⟨U, q, r, rfl, hg', (hg'.affordable hk hc).mp hg, hr⟩
  · rintro ⟨U, q, r, _, hg, hb, _⟩
    exact (hg.affordable hk hc).mpr hb

/-- Prescribed threshold, including any threshold measured only on the
refined part of the price. -/
theorem Sorted.threshold_least {R : Type*} [Preorder R] {π : K → R} {θ : R}
    (ho : M.Sorted S N (fun X => π (M.price X) < θ) T p)
    (hπ : Monotone π) (hne : S ≠ T) (hl : M.Laws)
    (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    ∃ U q r, p = q ++ r ∧ M.LeastGain S N U q ∧
      M.Sorted U N (fun X => π (M.price X) < θ) T r := by
  obtain ⟨U, q, r, rfl, hd, hr⟩ := ho.threshold_departure hπ hne
  exact ⟨U, q, r, rfl, ho.least_departure hd hr hl hs hk (closedGoal_threshold hπ θ),
    ho.suffix hd.passage hr⟩

end Planar.Sweep.Model
end

-- Planar.SweepChain
section
/-!
# Successive least gains and capped prefixes

For a fixed domain these gains follow the sorted reference exactly until
no gain passes the cap. The final state is the largest supported position
and minimizes price over all positions reachable at that cap.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
  {M : Model α K} {cap : K → Prop}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)}

inductive GainChain (M : Model α K) (N : Finset α) (cap : K → Prop) :
    Finset α → Finset α → List (Step α) → Prop
  | nil (S : Finset α) : GainChain M N cap S S []
  | cons {S U T : Finset α} {p q : List (Step α)} :
      M.LeastGain S N U p → M.Under cap p → GainChain M N cap U T q →
      GainChain M N cap S T (p ++ q)

theorem GainChain.passage (h : M.GainChain N cap S T p) : M.Passage S T p := by
  induction h with
  | nil => exact .nil _
  | cons hg _ _ ih => exact hg.passage.append ih

theorem GainChain.under (h : M.GainChain N cap S T p) : M.Under cap p := by
  induction h with
  | nil => exact under_nil
  | cons _ hb _ ih => exact under_append.mpr ⟨hb, ih⟩

theorem GainChain.upper (h : M.GainChain N cap S T p) (hs : S ⊆ N) : T ⊆ N := by
  induction h with
  | nil => exact hs
  | cons hg _ _ ih => exact ih hg.upper

theorem GainChain.append (hp : M.GainChain N cap S T p) (hq : M.GainChain N cap T U q) :
    M.GainChain N cap S U (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons hg hb _ ih =>
    rw [List.append_assoc]
    exact .cons hg hb (ih hq)

theorem GainChain.snoc (hp : M.GainChain N cap S T p) (hg : M.LeastGain T N U q)
    (hb : M.Under cap q) : M.GainChain N cap S U (p ++ q) := by
  simpa only [List.append_nil] using hp.append (.cons hg hb (.nil U))

/-- Keep advancing while the gain test is positive. Each successful test
consumes at least one free site. -/
theorem exists_capped_chain (M : Model α K) {S : Finset α}
    (hk : M.SeparateKeys S N) (hc : Downward cap) :
    ∃ T p, M.GainChain N cap S T p ∧ M.Fixed cap T N := by
  by_cases hg : M.Gain cap S N
  · obtain ⟨U, q, ho⟩ := hg.exists_least
    have hu := ho.departure.proper
    obtain ⟨T, r, hr, hf⟩ :=
      M.exists_capped_chain (hk.restrict hu.1 Subset.rfl) hc
    exact ⟨T, q ++ r, .cons ho ((ho.affordable hk hc).mp hg) hr, hf⟩
  · exact ⟨S, [], .nil _, hg⟩
termination_by N.card - S.card
decreasing_by
  have hlt := card_lt_card hu
  have hle := card_le_card ho.upper
  omega

variable [AddCommGroup K] [IsOrderedAddMonoid K]

theorem GainChain.supported (h : M.GainChain N cap S T p)
    (hl : M.Laws) (hs : M.Separates S N) : M.Supported cap S T := by
  induction h with
  | nil x =>
    exact ⟨.refl _, Subset.rfl, Subset.rfl,
      fun _ hx hy => (congrArg M.price (hx.antisymm hy)).le⟩
  | cons hg hb _ ih =>
    have hu : M.Supported cap _ _ := ⟨⟨_, hg.passage, hb⟩, hg.min_end hl hs⟩
    exact hu.compose hl (ih (hs.restrict hg.passage.subset Subset.rfl))

theorem Supported.largest (hu : M.Supported cap S U) (hf : M.Fixed cap U N)
    (hl : M.Laws) (hc : Downward cap) (hs : M.Separates S N)
    (hun : U ⊆ N) (hv : M.Supported cap S V) (hvn : V ⊆ N) : V ⊆ U := by
  by_contra hn
  have hr := hv.1.join hl hc hu.2
  have hlt : M.price V < M.price (U ∩ V) :=
    hv.2.lt_of_ssubset (hs.restrict Subset.rfl hvn)
      (subset_inter hu.2.lower hv.2.lower)
      ⟨inter_subset_right, fun h => hn (h.trans inter_subset_left)⟩
  have hsave : M.price (U ∪ V) < M.price U :=
    hl.join_lt (X := U) (Y := U) Subset.rfl hlt
  rw [union_comm] at hr
  exact hf ⟨_, union_subset hun hvn, hr, hsave⟩

theorem Supported.best_reachable (hu : M.Supported cap S U) (hf : M.Fixed cap U N)
    (hl : M.Laws) (hc : Downward cap) (hs : M.Separates S N)
    (hun : U ⊆ N) (hr : M.Reaches cap S V) (hvn : V ⊆ N) :
    M.price U ≤ M.price V := by
  obtain ⟨W, hw⟩ := M.exists_minOn hr.subset
  have hwu := hu.largest hf hl hc hs hun (hr.support hl hc hw) (hw.upper.trans hvn)
  exact (hu.2.le hw.lower hwu).trans hw.le_right

/-- Every sequence of successive least gains is a initialSegment of the fixed-end
reference whenever that reference is feasible. -/
theorem GainChain.initialSegment (hp : M.GainChain N cap S T p) (ho : M.FixedOpt S N q)
    (hl : M.Laws) (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    ∃ r, q = p ++ r ∧ M.FixedOpt T N r := by
  induction hp generalizing q with
  | nil => exact ⟨_, rfl, ho⟩
  | @cons s u t a b hg _ _ ih =>
    obtain ⟨U, q₀, q₁, rfl, hd, hr⟩ :=
      ho.has_departure hl hs (hg.departure.gain hg.upper)
    have hg' := ho.least_departure hd hr hl hs hk closedGoal_end
    obtain ⟨hu, he⟩ := hg.unique hg' hk
    subst U
    subst q₀
    obtain ⟨r, hr', hr''⟩ := ih (ho.suffix hg.passage hr)
      (hs.restrict hg.passage.subset Subset.rfl) (hk.restrict hg.passage.subset Subset.rfl)
    exact ⟨r, by rw [hr', List.append_assoc], hr''⟩

theorem GainChain.full (hp : M.GainChain N cap S N p)
    (hl : M.Laws) (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    M.FixedOpt S N p := by
  obtain ⟨q, ho⟩ := hp.passage.exists_fixedOpt
  obtain ⟨r, rfl, hr⟩ := hp.initialSegment ho hl hs hk
  have hnil := hr.passage.length_le
  have h : r = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [h, List.append_nil] using ho

/-- A threshold goal in a monotone projection of the signed price. -/
theorem GainChain.threshold {R : Type*} [Preorder R] {π : K → R} {θ : R}
    (hp : M.GainChain N cap S T p) (hπ : Monotone π) (hn : S ⊆ N)
    (hgoal : π (M.price T) < θ) (hf : ∀ a ∈ p, ¬ π (M.price a.1) < θ)
    (hl : M.Laws) (hs : M.Separates S N) (hk : M.SeparateKeys S N) :
    M.Sorted S N (fun X => π (M.price X) < θ) T p := by
  induction hp with
  | nil =>
    refine ⟨.nil _, hn, hgoal, ?_⟩
    rintro U q _ _ _ ⟨e, he, _⟩
    exact List.not_mem_nil he
  | @cons s u t a b hg hb hrest ih =>
    have hsu := hg.passage.subset
    have hs' := hs.restrict hsu (Subset.rfl (s := N))
    have hk' := hk.restrict hsu (Subset.rfl (s := N))
    have htail := ih hg.upper hgoal (fun e he => hf e (List.mem_append_right _ he)) hs' hk'
    have hns : ¬ π (M.price s) < θ := by
      rcases hg.passage.start.next with he | ⟨e, he, he'⟩
      · exact (hg.departure.proper.2 (subset_of_eq he.symm)).elim
      · rw [← he']; exact hf e (List.mem_append_left _ he)
    obtain ⟨T, p, ho⟩ := M.exists_sorted (S := s) (N := N)
      (goal := fun X => π (M.price X) < θ)
      ⟨t, _, htail.upper, hgoal, hg.passage.append hrest.passage⟩
    have hne : s ≠ T := by
      intro he
      subst T
      exact hns ho.target
    obtain ⟨U, p₀, p₁, rfl, hg', ht'⟩ := ho.threshold_least hπ hne hl hs hk
    obtain ⟨hu, he⟩ := hg.unique hg' hk
    subst U
    subst p₀
    obtain ⟨ht, he⟩ := htail.unique ht' hk'
    subst T
    subst p₁
    exact ho

/-- The capped initialSegment exists, ends at a supported position, and stops
at a position fixed under the cap, even against all alternative gains. -/
theorem FixedOpt.capped_prefix (ho : M.FixedOpt S N p) (hl : M.Laws)
    (hs : M.Separates S N) (hk : M.SeparateKeys S N) (hc : Downward cap) :
    ∃ T q r, p = q ++ r ∧ M.GainChain N cap S T q ∧ M.FixedOpt T N r ∧
      M.Supported cap S T ∧ M.Fixed cap T N := by
  obtain ⟨T, q, hq, hf⟩ := M.exists_capped_chain hk hc
  obtain ⟨r, he, hr⟩ := hq.initialSegment ho hl hs hk
  exact ⟨T, q, r, he, hq, hr, hq.supported hl hs, hf⟩

end Planar.Sweep.Model
end

-- Planar.SweepReverse
section
/-!
# Time reversal and complementation

Reversing time exchanges old and future states. Permission sees the same
moving groups. A simultaneous reversal of the price model preserves all
step keys, including their tie-breaking coordinates.
-/

namespace Planar.Sweep

open Finset

variable {α K : Type*} [DecidableEq α] [Fintype α]
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e : Step α}

def revStep (e : Step α) : Step α := (e.2ᶜ, e.1ᶜ)

def revPass (p : List (Step α)) : List (Step α) := p.reverse.map revStep

@[simp] theorem revStep_revStep (e : Step α) : revStep (revStep e) = e := by
  simp [revStep]

@[simp] theorem revPass_nil : revPass ([] : List (Step α)) = [] := rfl

@[simp] theorem revPass_cons (e : Step α) (p : List (Step α)) :
    revPass (e :: p) = revPass p ++ [revStep e] := by simp [revPass]

@[simp] theorem revPass_append (p q : List (Step α)) :
    revPass (p ++ q) = revPass q ++ revPass p := by simp [revPass]

@[simp] theorem revPass_revPass (p : List (Step α)) : revPass (revPass p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem mem_revPass : e ∈ revPass p ↔ revStep e ∈ p := by
  simp only [revPass, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨_, h, revStep_revStep _⟩

@[simp] theorem revStep_mem_revPass : revStep e ∈ revPass p ↔ e ∈ p := by
  rw [mem_revPass, revStep_revStep]

theorem rev_movement (X Y : Finset α) : Xᶜ \ Yᶜ = Y \ X := by
  rw [sdiff_eq_inter_compl, compl_compl, inter_comm, ← sdiff_eq_inter_compl]

theorem sub_of_sub_compl (h : Xᶜ ⊆ Y) : Yᶜ ⊆ X := by
  simpa only [compl_compl] using compl_subset_compl.mpr h

namespace Model

variable {M : Model α K} {cap : K → Prop}

def reverse (M : Model α K) : Model α K where
  permit := M.permit
  step X Y := M.step Yᶜ Xᶜ

@[simp] theorem reverse_reverse (M : Model α K) : M.reverse.reverse = M := by
  cases M
  simp [reverse]

@[simp] theorem reverse_key (M : Model α K) (e : Step α) :
    M.reverse.key (revStep e) = M.key e := by
  simp [key, reverse, revStep]

@[simp] theorem reverse_price (M : Model α K) (X : Finset α) :
    M.reverse.price Xᶜ = M.price X := by
  simp [price, reverse]

theorem Passage.reverse (hp : M.Passage S T p) :
    M.reverse.Passage Tᶜ Sᶜ (revPass p) := by
  induction hp with
  | nil => exact .nil _
  | @cons s x t l h h' _ ih =>
    rw [revPass_cons]
    apply ih.append
    exact .single (compl_ssubset_compl.mpr h) (by rwa [rev_movement])

theorem Under.reverse (hp : M.Under cap p) : M.reverse.Under cap (revPass p) := by
  intro e he
  exact hp _ (mem_revPass.mp he)

theorem Reaches.reverse (hr : M.Reaches cap S T) : M.reverse.Reaches cap Tᶜ Sᶜ := by
  obtain ⟨p, hp, hb⟩ := hr
  exact ⟨_, hp.reverse, hb.reverse⟩

theorem Gap.reverse (hg : M.Gap S T p U) : M.reverse.Gap Tᶜ Sᶜ (revPass p) Uᶜ := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hg
  exact ⟨_, _, revPass_append .., hr.reverse, hq.reverse⟩

theorem Separates.reverse (hs : M.Separates S T) : M.reverse.Separates Tᶜ Sᶜ :=
  fun _ _ h₁ h₂ h₃ => (hs (subset_compl_comm.mp h₃) (compl_ssubset_compl.mpr h₂)
    (sub_of_sub_compl h₁)).symm

theorem SeparateKeys.reverse (hk : M.SeparateKeys S T) : M.reverse.SeparateKeys Tᶜ Sᶜ := by
  intro a b ha ha' ha'' hb hb' hb'' he
  have h : revStep a = revStep b :=
    hk (subset_compl_comm.mp ha'') (compl_ssubset_compl.mpr ha') (sub_of_sub_compl ha)
      (subset_compl_comm.mp hb'') (compl_ssubset_compl.mpr hb') (sub_of_sub_compl hb) he
  simpa only [revStep_revStep] using congrArg revStep h

variable [LinearOrder K]

theorem MinOn.reverse (hm : M.MinOn S T U) : M.reverse.MinOn Tᶜ Sᶜ Uᶜ := by
  refine ⟨compl_subset_compl.mpr hm.upper, compl_subset_compl.mpr hm.lower, ?_⟩
  intro X hx hx'
  rw [reverse_price]
  exact hm.le (subset_compl_comm.mp hx') (sub_of_sub_compl hx)

theorem Better.reverse (hb : M.Better p q) : M.reverse.Better (revPass p) (revPass q) := by
  obtain ⟨e, he, hn, hk⟩ := hb
  refine ⟨revStep e, revStep_mem_revPass.mpr he,
    fun h => hn (revStep_mem_revPass.mp h), ?_⟩
  intro a ha han
  rw [reverse_key]
  exact hk _ (mem_revPass.mp ha) (fun h => han (mem_revPass.mpr h))

theorem FixedOpt.reverse (ho : M.FixedOpt S T p) :
    M.reverse.FixedOpt Tᶜ Sᶜ (revPass p) := by
  refine ⟨ho.passage.reverse, Subset.rfl, rfl, ?_⟩
  intro U q _ hu hq hb
  change U = Sᶜ at hu
  subst U
  have hp := hq.reverse
  have hi := hb.reverse
  rw [reverse_reverse, compl_compl, compl_compl] at hp
  rw [reverse_reverse, revPass_revPass] at hi
  exact ho.best Subset.rfl rfl hp hi

/-- A fixed-end reference supports all the canonical departure statements
in the reverse direction, regardless of state-price symmetry. -/
theorem Laws.reverse [AddCommGroup K] (hl : M.Laws) : M.reverse.Laws := by
  refine ⟨hl.hered, ?_, ?_⟩
  · intro X Y h Z
    simp only [price, Model.reverse, compl_inter, compl_union]
    exact hl.join (compl_subset_compl.mpr h) Zᶜ
  · intro X Y h Z
    simp only [price, Model.reverse, compl_inter, compl_union]
    exact hl.meet (compl_subset_compl.mpr h) Zᶜ

/-- The state-price version of symmetry does not need the step price to
be symmetric. In particular it applies when only the direction changes. -/
def Symmetric (M : Model α K) : Prop :=
  ∀ X, M.price Xᶜ = M.price X

def StepSymmetric (M : Model α K) : Prop :=
  ∀ ⦃X Y⦄, X ⊆ Y → M.step Yᶜ Xᶜ = M.step X Y

omit [LinearOrder K] in
theorem StepSymmetric.states (hs : M.StepSymmetric) : M.Symmetric :=
  fun _ => hs Subset.rfl

omit [LinearOrder K] in
theorem StepSymmetric.reaches (hs : M.StepSymmetric) (hr : M.Reaches cap S T) :
    M.Reaches cap Tᶜ Sᶜ := by
  obtain ⟨p, hp, hb⟩ := hr
  have hrev : M.Passage Tᶜ Sᶜ (revPass p) := by
    induction hp with
    | nil => exact .nil _
    | @cons s x t l h h' _ ih =>
      rw [revPass_cons]
      exact (ih (under_cons.mp hb).2).append (.single (compl_ssubset_compl.mpr h)
        (by rwa [rev_movement]))
  refine ⟨_, hrev, ?_⟩
  intro e he
  have hx := (hrev.mem he).2.1.1
  unfold key
  rw [← hs hx]
  exact hb _ (mem_revPass.mp he)

theorem Symmetric.minOn (hs : M.Symmetric) (hm : M.MinOn S T U) :
    M.MinOn Tᶜ Sᶜ Uᶜ := by
  refine ⟨compl_subset_compl.mpr hm.upper, compl_subset_compl.mpr hm.lower, ?_⟩
  intro X hx hx'
  rw [hs, ← hs X]
  exact hm.le (subset_compl_comm.mp hx') (sub_of_sub_compl hx)

variable [AddCommGroup K]

/-- Posimodularity, deduced from submodularity and symmetry. -/
theorem Symmetric.posimod (hs : M.Symmetric) (hl : M.Laws) (X Y : Finset α) :
    M.price (X \ Y) + M.price (Y \ X) ≤ M.price X + M.price Y := by
  have h := hl.submod X Yᶜ
  rw [← sdiff_eq_inter_compl, ← hs (X ∪ Yᶜ), compl_union, compl_compl, inter_comm,
    ← sdiff_eq_inter_compl, hs Y] at h
  exact h

/-- At a supported advance we can clip the old cover to the remaining
free sites without increasing its cost (the shrink lemma of §7). -/
theorem Symmetric.shrink [IsOrderedAddMonoid K] (hs : M.Symmetric) (hl : M.Laws)
    (hm : M.MinOn S T T) (hd : Disjoint X S) : M.price (X \ T) ≤ M.price X := by
  have hsub : S ⊆ T \ X := by
    intro a ha
    exact mem_sdiff.mpr ⟨hm.lower ha, fun hx => disjoint_left.mp hd hx ha⟩
  exact cancel_le (hs.posimod hl X T) (hm.le hsub sdiff_subset)

end Model

end Planar.Sweep
end

-- Planar.SweepRefine
section
/-!
# Signed and refined prices

A monotone map forgetting the final tie-breaking coordinates transports
caps and savings. Strict state comparisons are reflected for comparable
states because the coarser price separates comparable states.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K R : Type*} {M : Model α K} {F : Model α R} {π : K → R}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)}
  {cap : R → Prop}

section
variable [DecidableEq α]

theorem Passage.transfer (hp : M.Passage S T p) (h : ∀ B, M.permit B → F.permit B) :
    F.Passage S T p := by
  induction hp with
  | nil => exact .nil _
  | cons hxy hb _ ih => exact .cons hxy (h _ hb) ih

theorem Reaches.transfer {cap' : K → Prop} (hp : M.Reaches cap' S T)
    (h : ∀ B, M.permit B → F.permit B)
    (hk : ∀ ⦃X Y⦄, S ⊆ X → X ⊂ Y → Y ⊆ T → cap' (M.step X Y) → cap (F.step X Y)) :
    F.Reaches cap S T := by
  obtain ⟨p, hp, hb⟩ := hp
  refine ⟨_, hp.transfer h, ?_⟩
  intro e he
  obtain ⟨hx, hxy, hy, _⟩ := hp.mem he
  exact hk hx hxy hy (hb _ he)

end

variable [LinearOrder K] [LinearOrder R]

structure Refines (M : Model α K) (F : Model α R) (π : K → R) : Prop where
  permit : ∀ B, M.permit B ↔ F.permit B
  mono : Monotone π
  step : ∀ ⦃X Y⦄, X ⊆ Y → π (M.step X Y) = F.step X Y

theorem Refines.price (h : M.Refines F π) (X : Finset α) :
    π (M.price X) = F.price X :=
  h.step Subset.rfl

theorem Refines.downward (h : M.Refines F π) (hc : Downward cap) :
    Downward (cap ∘ π) :=
  fun _ _ hle => hc (h.mono hle)

theorem Refines.le (h : M.Refines F π) (hle : M.price X ≤ M.price Y) :
    F.price X ≤ F.price Y := by
  rw [← h.price X, ← h.price Y]
  exact h.mono hle

theorem Refines.lt (h : M.Refines F π) (hlt : F.price X < F.price Y) :
    M.price X < M.price Y :=
  lt_of_not_ge (fun hge => hlt.not_ge (h.le hge))

theorem Refines.separates (h : M.Refines F π) (hs : F.Separates S N) : M.Separates S N := by
  intro X Y hx hxy hy he
  apply hs hx hxy hy
  rw [← h.price, ← h.price, he]

theorem Refines.save (h : M.Refines F π) (hs : F.Separates L N)
    (hx : L ⊆ X) (hxy : X ⊆ Y) (hy : Y ⊆ N) :
    M.price Y < M.price X ↔ F.price Y < F.price X := by
  refine ⟨fun hlt => lt_of_le_of_ne (h.le hlt.le) ?_, h.lt⟩
  have hn : ¬ Y ⊆ X := fun h' => hlt.ne (congrArg M.price (h'.antisymm hxy))
  exact (hs hx ⟨hxy, hn⟩ hy).symm

theorem Refines.minOn (h : M.Refines F π) (hm : M.MinOn S T U) :
    F.MinOn S T U :=
  ⟨hm.lower, hm.upper, fun _ hx hx' => h.le (hm.le hx hx')⟩

theorem Refines.key_lt (h : M.Refines F π) {a b : Step α}
    (ha : a.1 ⊆ a.2) (hb : b.1 ⊆ b.2) (hlt : F.key a < F.key b) :
    M.key a < M.key b := by
  apply lt_of_not_ge
  intro hge
  apply hlt.not_ge
  unfold key
  rw [← h.step hb, ← h.step ha]
  exact h.mono hge

variable [DecidableEq α]

theorem Refines.passage (h : M.Refines F π) : M.Passage S T p ↔ F.Passage S T p :=
  ⟨fun hp => hp.transfer (fun _ => (h.permit _).mp),
    fun hp => hp.transfer (fun _ => (h.permit _).mpr)⟩

theorem Refines.under (h : M.Refines F π) (hp : M.Passage S T p) :
    M.Under (cap ∘ π) p ↔ F.Under cap p := by
  have he : ∀ e ∈ p, π (M.key e) = F.key e := fun _ hmem => h.step (hp.mem hmem).2.1.1
  constructor
  · intro hb e hmem
    rw [← he e hmem]
    exact hb e hmem
  · intro hb e hmem
    rw [Function.comp_apply, he e hmem]
    exact hb e hmem

theorem Refines.reaches (h : M.Refines F π) :
    M.Reaches (cap ∘ π) S T ↔ F.Reaches cap S T := by
  constructor
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, h.passage.mp hp, (h.under hp).mp hb⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, h.passage.mpr hp, (h.under (h.passage.mpr hp)).mpr hb⟩

theorem Refines.gain (h : M.Refines F π) (hs : F.Separates S N) :
    M.Gain (cap ∘ π) S N ↔ F.Gain cap S N := by
  constructor
  · rintro ⟨T, ht, hr, hlt⟩
    exact ⟨T, ht, h.reaches.mp hr, (h.save hs Subset.rfl hr.subset ht).mp hlt⟩
  · rintro ⟨T, ht, hr, hlt⟩
    exact ⟨T, ht, h.reaches.mpr hr, h.lt hlt⟩

theorem Refines.supported (h : M.Refines F π) (hm : M.Supported (cap ∘ π) S T) :
    F.Supported cap S T := ⟨h.reaches.mp hm.1, h.minOn hm.2⟩

theorem Refines.departure (h : M.Refines F π) (hs : F.Separates S N)
    (ht : T ⊆ N) (hd : M.Departure S T p) : F.Departure S T p :=
  ⟨h.passage.mp hd.passage, (h.save hs Subset.rfl hd.passage.subset ht).mp hd.saving,
    fun _ he => h.le (hd.first _ he)⟩

theorem Refines.reverse [Fintype α] (h : M.Refines F π) :
    M.reverse.Refines F.reverse π :=
  ⟨h.permit, h.mono, fun _ _ hxy => h.step (compl_subset_compl.mpr hxy)⟩

theorem Refines.minOn_iff [AddCommGroup R] [IsOrderedAddMonoid R]
    (h : M.Refines F π) (hl : F.Laws) (hs : F.Separates S T) :
    M.MinOn S T U ↔ F.MinOn S T U := by
  refine ⟨h.minOn, ?_⟩
  intro hm
  obtain ⟨W, hw⟩ := M.exists_minOn (hm.lower.trans hm.upper)
  exact ((h.minOn hw).unique hl hs hm) ▸ hw

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- An affordable refined gain exists exactly when the signed optimum starts
with an affordable least gain. The returned initialSegment is a first departure also
when read in the refined price. -/
theorem FixedOpt.refined_gain_iff (ho : M.FixedOpt S N p)
    (h : M.Refines F π) (hl : M.Laws) (hs : F.Separates S N)
    (hk : M.SeparateKeys S N) (hc : Downward cap) :
    F.Gain cap S N ↔ ∃ U q r, p = q ++ r ∧ M.LeastGain S N U q ∧
      F.Departure S U q ∧ F.Under cap q ∧ M.Passage U N r := by
  rw [← h.gain hs, ho.gain_iff hl (h.separates hs) hk (h.downward hc)]
  constructor
  · rintro ⟨U, q, r, he, hg, hb, hr⟩
    exact ⟨U, q, r, he, hg, h.departure hs hg.upper hg.departure,
      (h.under hg.passage).mp hb, hr⟩
  · rintro ⟨U, q, r, he, hg, _, hb, hr⟩
    exact ⟨U, q, r, he, hg, (h.under hg.passage).mpr hb, hr⟩

theorem FixedOpt.refined_capped_prefix (ho : M.FixedOpt S N p)
    (h : M.Refines F π) (hl : M.Laws) (hs : F.Separates S N)
    (hk : M.SeparateKeys S N) (hc : Downward cap) :
    ∃ T q r, p = q ++ r ∧ M.GainChain N (cap ∘ π) S T q ∧ M.FixedOpt T N r ∧
      F.Supported cap S T ∧ F.Fixed cap T N := by
  obtain ⟨T, q, r, he, hq, hr, hm, hf⟩ :=
    ho.capped_prefix hl (h.separates hs) hk (h.downward hc)
  exact ⟨T, q, r, he, hq, hr, h.supported hm,
    fun hg => hf ((h.gain (hs.restrict hm.1.subset Subset.rfl)).mpr hg)⟩

end Planar.Sweep.Model
end

-- Planar.SweepGroup
section
/-!
# Enlarging the moving group

This is the interval minimum argument of §7. The only extra inequality
beyond the two projections is for the changed group step itself. Keeping
track of which old keys disappear also lets the same argument work after
substitutions below a prescribed high key.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [LinearOrder K]
  {M : Model α K} {S T U V W X Y Z L N A B C D : Finset α}
  {p q r t : List (Step α)} {e : Step α} {k : K} {P : Step α → Prop}

/-- Recorded steps above a given level survive a low-price substitution. -/
def AgreeAbove (M : Model α K) (k : K) (p q : List (Step α)) : Prop :=
  ∀ ⦃a⦄, k ≤ M.key a → (a ∈ p ↔ a ∈ q)

/-- Changed steps are deleted or replaced by strictly cheaper steps. -/
def Drops (M : Model α K) (P : Step α → Prop) (p q : List (Step α)) : Prop :=
  ∀ e ∈ q, (e ∈ p ∧ ¬ P e) ∨ ∃ a ∈ p, P a ∧ M.key e < M.key a

section
omit [DecidableEq α]

theorem AgreeAbove.refl (M : Model α K) (k : K) (p : List (Step α)) : M.AgreeAbove k p p :=
  fun _ _ => Iff.rfl

theorem AgreeAbove.trans (h : M.AgreeAbove k p q) (h' : M.AgreeAbove k q r) :
    M.AgreeAbove k p r :=
  fun _ hk => (h hk).trans (h' hk)

theorem AgreeAbove.raise {k' : K} (h : M.AgreeAbove k p q) (hk : k ≤ k') :
    M.AgreeAbove k' p q :=
  fun _ ha => h (hk.trans ha)

theorem AgreeAbove.append (h : M.AgreeAbove k p q) (h' : M.AgreeAbove k r t) :
    M.AgreeAbove k (p ++ r) (q ++ t) := by
  intro a ha
  rw [List.mem_append, List.mem_append, h ha, h' ha]

theorem AgreeAbove.low (hp : M.Under (· < k) p) (hq : M.Under (· < k) q) :
    M.AgreeAbove k p q :=
  fun _ ha => iff_of_false (fun h => (hp _ h).not_ge ha) (fun h => (hq _ h).not_ge ha)

theorem Drops.better (hd : M.Drops P p q) (he : ∃ a ∈ p, P a) : M.Better q p :=
  Better.of_drop he hd

theorem Drops.better_above (hd : M.Drops P q r) (ha : M.AgreeAbove k p q)
    (he : e ∈ q) (hp : P e) (hk : k ≤ M.key e) : M.Better r p := by
  apply Better.of_drop (P := fun a => P a ∧ k ≤ M.key a) ⟨e, (ha hk).mpr he, hp, hk⟩
  intro a hmem
  rcases le_or_gt k (M.key a) with h | h
  · rcases hd a hmem with ⟨hma, hn⟩ | ⟨b, hb, hpb, hlt⟩
    · exact .inl ⟨(ha h).mpr hma, fun hh => hn hh.1⟩
    · have hkb := h.trans hlt.le
      exact .inr ⟨b, (ha hkb).mpr hb, ⟨hpb, hkb⟩, hlt⟩
  · exact .inr ⟨e, (ha hk).mpr he, ⟨hp, hk⟩, h.trans_le hk⟩

end

theorem FixedOpt.no_split (ho : M.FixedOpt L N p) (he : (X,Y) ∈ p)
    (hz : X ⊂ Z) (hz' : Z ⊂ Y)
    (hp : M.permit (Z \ X)) (hq : M.permit (Y \ Z))
    (hk : M.step X Z < M.step X Y) (hk' : M.step Z Y < M.step X Y) : False := by
  obtain ⟨q, r, rfl, hq', hr⟩ := ho.passage.split_step he
  have hp' : M.Passage X Y [(X,Z), (Z,Y)] := .cons hz hp (.single hz' hq)
  have hxy := (ho.passage.mem he).2.1
  have hstep : M.Passage X Y [(X,Y)] := .single hxy (ho.passage.mem he).2.2.2
  have hb : M.Better [(X,Z), (Z,Y)] [(X,Y)] := by
    apply Better.of_drop (P := fun _ => True) ⟨(X,Y), List.mem_cons_self .., trivial⟩
    intro a ha
    right
    refine ⟨_, List.mem_cons_self .., trivial, ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hk
    · rw [List.mem_singleton.mp ha]
      exact hk'
  have hb' := hb.append_right (hstep.disjoint hr)
  exact ho.best Subset.rfl rfl (hq'.append (hp'.append hr))
    (hb'.append_left (hq'.disjoint (hstep.append hr)))

variable [AddCommGroup K]

theorem FixedOpt.no_split_of_hered (ho : M.FixedOpt L N p) (hl : M.Laws) (he : (X,Y) ∈ p)
    (hz : X ⊂ Z) (hz' : Z ⊂ Y)
    (hk : M.step X Z < M.step X Y) (hk' : M.step Z Y < M.step X Y) : False := by
  have hp := (ho.passage.mem he).2.2.2
  exact ho.no_split he hz hz' (hl.hered (sdiff_subset_sdiff hz'.1 Subset.rfl) hp)
    (hl.hered (sdiff_subset_sdiff Subset.rfl hz.1) hp) hk hk'

/-- The extra transition inequality for moving a larger group in place of
the original one. -/
def MovementLaw (M : Model α K) : Prop :=
  ∀ ⦃X Y U⦄, X ⊆ Y → Y \ X ⊆ U →
    M.step (X \ U) (Y ∪ U) + M.price (Y \ X) ≤ M.step X Y + M.price U

/-- A step changes precisely when it meets the enlarged group but has
not already passed all of it. -/
def Affected (U : Finset α) (a : Step α) := ¬ Disjoint a.2 U ∧ ¬ U ⊆ a.1

def enlargeGroup (p : List (Step α)) (e : Step α) (q : List (Step α)) (U : Finset α) :=
  project (· \ U) p ++ (e.1 \ U, e.2 ∪ U) :: project (· ∪ U) q

section
omit [LinearOrder K] [AddCommGroup K]

theorem affected_self (hxy : X ⊂ Y) (hb : Y \ X ⊆ U) : Affected U (X,Y) := by
  obtain ⟨a, hay, hax⟩ := exists_of_ssubset hxy
  have hau := hb (mem_sdiff.mpr ⟨hay, hax⟩)
  exact ⟨fun h => disjoint_left.mp h hay hau, fun h => hax (h hau)⟩

theorem enlarge_movement (hb : Y \ X ⊆ U) : (Y ∪ U) \ (X \ U) = U := by
  ext a
  constructor
  · intro h
    obtain ⟨ha, hn⟩ := mem_sdiff.mp h
    rcases mem_union.mp ha with ha | ha
    · by_contra hu
      exact hu (hb (mem_sdiff.mpr ⟨ha, fun hx => hn (mem_sdiff.mpr ⟨hx, hu⟩)⟩))
    · exact ha
  · intro ha
    exact mem_sdiff.mpr ⟨mem_union_right _ ha, fun h => (mem_sdiff.mp h).2 ha⟩

theorem enlarge_proper (hxy : X ⊂ Y) : X \ U ⊂ Y ∪ U :=
  Finset.ssubset_of_subset_of_ssubset sdiff_subset
    (Finset.ssubset_of_ssubset_of_subset hxy subset_union_left)

end

theorem Passage.enlarge (hp : M.Passage L N (p ++ e :: q)) (hl : M.Laws)
    (hb : e.2 \ e.1 ⊆ U) (hu : U ⊆ N \ L) (hpU : M.permit U) :
    M.Passage L N (enlargeGroup p e q U) := by
  obtain ⟨X, hprefix, htail⟩ := hp.split
  cases htail with
  | cons hxy _ hq =>
    obtain ⟨hun, hud⟩ := subset_sdiff.mp hu
    have h₁ := hprefix.diff hl U
    have h₂ := hq.join hl U
    rw [sdiff_eq_self_of_disjoint hud.symm] at h₁
    rw [union_eq_left.mpr hun] at h₂
    simp only at hb
    exact h₁.append (.cons (enlarge_proper hxy) (by rwa [enlarge_movement hb]) h₂)

variable [Fintype α] [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
  {F : Model α R} {π : K → R}

omit [AddCommGroup K] in
theorem MinOn.before_group (hm : F.MinOn B U U) (hf : F.Laws) (hs : F.Symmetric)
    (hsep : F.Separates B U) (h : X ⊆ Y) (hd : Disjoint B Y) (hn : ¬ Disjoint Y U) :
    F.step (X \ U) (Y \ U) < F.step X Y := by
  have hsub : B ⊆ U \ Y := subset_sdiff.mpr ⟨hm.lower, hd⟩
  have hstr : U \ Y ⊂ U := by
    refine ⟨sdiff_subset, fun hr => hn ?_⟩
    exact disjoint_left.mpr fun _ hy hu => (mem_sdiff.mp (hr hu)).2 hy
  have hlt := hm.lt_of_ssubset hsep hsub hstr
  rw [sdiff_eq_inter_compl, sdiff_eq_inter_compl]
  apply hf.meet_lt h
  rw [hs U, ← hs (Y ∪ Uᶜ), compl_union, compl_compl, inter_comm, ← sdiff_eq_inter_compl]
  exact hlt

omit [AddCommGroup K] [Fintype α] [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
  [LinearOrder K] in
theorem Passage.split_known (hp : M.Passage L N (p ++ e :: q)) :
    M.Passage L e.1 p ∧ M.Passage e.2 N q := by
  obtain ⟨X, hprefix, htail⟩ := hp.split
  cases htail with
  | cons _ _ hq => exact ⟨hprefix, hq⟩

omit [AddCommGroup K] in
theorem Passage.enlarge_drops (hp : M.Passage L N (p ++ e :: q)) (href : M.Refines F π)
    (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw)
    (hsep : F.Separates (e.2 \ e.1) U) (hb : e.2 \ e.1 ⊂ U)
    (hm : F.MinOn (e.2 \ e.1) U U) :
    M.Drops (Affected U) (p ++ e :: q) (enlargeGroup p e q U) := by
  obtain ⟨hl, hr⟩ := hp.split_known
  have he : e ∈ p ++ e :: q := List.mem_append_right _ (List.mem_cons_self ..)
  have hxy := (hp.mem he).2.1
  have hc : Affected U e := affected_self hxy hb.1
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, hb', _, rfl⟩ := mem_project.mp ha
    obtain ⟨_, h₁, h₂, _⟩ := hl.mem hb'
    have hmem : b ∈ p ++ e :: q := List.mem_append_left _ hb'
    by_cases h : Disjoint b.2 U
    · left
      rw [sdiff_eq_self_of_disjoint h, sdiff_eq_self_of_disjoint (h.mono_left h₁.1)]
      exact ⟨hmem, fun h' => h'.1 h⟩
    · have hdis : Disjoint (e.2 \ e.1) b.2 :=
        disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (h₂ hy)
      have hlt := hm.before_group hf hs hsep h₁.1 hdis h
      exact .inr ⟨b, hmem, ⟨h, fun hu => hc.2 (hu.trans (h₁.1.trans h₂))⟩,
        href.key_lt (sdiff_subset_sdiff h₁.1 Subset.rfl) h₁.1 hlt⟩
  · rcases List.mem_cons.mp ha with rfl | ha
    · have hlt := cancel_lt (hmove hxy.1 hb.1) (hm.lt_of_ssubset hsep Subset.rfl hb)
      exact .inr ⟨e, he, hc, href.key_lt (enlarge_proper hxy).1 hxy.1 hlt⟩
    · obtain ⟨b, hb', _, rfl⟩ := mem_project.mp ha
      obtain ⟨h₁, h₂, _, _⟩ := hr.mem hb'
      have hmem : b ∈ p ++ e :: q :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hb')
      by_cases h : U ⊆ b.1
      · left
        rw [union_eq_left.mpr h, union_eq_left.mpr (h.trans h₂.1)]
        exact ⟨hmem, fun h' => h'.2 h⟩
      · have hn : ¬ Disjoint b.2 U := fun hd => hc.1 (hd.mono_left (h₁.trans h₂.1))
        have hlt := hm.join_lt hf hsep (sdiff_subset.trans h₁) h₂.1 h
        exact .inr ⟨b, hmem, ⟨hn, h⟩, href.key_lt (union_subset_union_left h₂.1) h₂.1 hlt⟩

/-- After arbitrary low substitutions, no step at or above the protected
level can be affected by an improving group enlargement. -/
theorem FixedOpt.no_high_change (ho : M.FixedOpt L N t) (ha : M.AgreeAbove k t (p ++ e :: q))
    (hp : M.Passage L N (p ++ e :: q)) (hl : M.Laws) (href : M.Refines F π)
    (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw)
    (hsep : F.Separates (e.2 \ e.1) U) (hb : e.2 \ e.1 ⊂ U)
    (hm : F.MinOn (e.2 \ e.1) U U) (hu : U ⊆ N \ L) (hpU : M.permit U)
    {a : Step α} (ha' : a ∈ p ++ e :: q) (hk : k ≤ M.key a) : ¬ Affected U a := by
  intro h
  have hd := hp.enlarge_drops href hf hs hmove hsep hb hm
  exact ho.best Subset.rfl rfl (hp.enlarge hl hb.1 hu hpU) (hd.better_above ha ha' h hk)

/-- Strict minimum among allowed supersets inside the interval's free
domain. Permission is tested by the original, unchanged predicate. -/
theorem FixedOpt.group_min (ho : M.FixedOpt L N t) (he : e ∈ t) (hl : M.Laws)
    (href : M.Refines F π) (hf : F.Laws) (hs : F.Symmetric) (hmove : F.MovementLaw)
    (hsep : F.Separates (e.2 \ e.1) C) (hb : e.2 \ e.1 ⊂ C)
    (hc : C ⊆ N \ L) (hpC : M.permit C) : F.price (e.2 \ e.1) < F.price C := by
  by_contra! hle
  have hlt := lt_of_le_of_ne hle (Ne.symm (hsep Subset.rfl hb Subset.rfl))
  obtain ⟨U, hm⟩ := F.exists_minOn hb.1
  have hbu : e.2 \ e.1 ⊂ U :=
    ⟨hm.lower, fun h => (hm.le_right.trans_lt hlt).ne (congrArg F.price (h.antisymm hm.lower))⟩
  obtain ⟨p, q, rfl⟩ := List.append_of_mem he
  have hd := ho.passage.enlarge_drops href hf hs hmove
    (hsep.restrict Subset.rfl hm.upper) hbu hm.to_self
  exact ho.best Subset.rfl rfl
    (ho.passage.enlarge hl hbu.1 (hm.upper.trans hc) (hl.hered hm.upper hpC))
    (hd.better ⟨e, he, affected_self (ho.passage.mem he).2.1 hbu.1⟩)

end Planar.Sweep.Model
end

-- Planar.DemandCode
section
/-!
# Positional integer codes

The list is in order of increasing significance. The radix is arbitrary
in the comparison lemmas. We use 16 for the ordinary edge perturbations
and 3 for the final coordinate of a signed step.
-/

namespace Planar.Demand
variable {α : Type*} {r : ℤ} {l : List α} {f g : α → ℤ}

def place (r : ℤ) (l : List α) (f : α → ℤ) : ℤ :=
  l.foldr (fun a z => f a + r*z) 0

@[simp] theorem place_nil (r : ℤ) (f : α → ℤ) : place r [] f = 0 := rfl
@[simp] theorem place_cons (a : α) (r : ℤ) (l : List α) (f : α → ℤ) :
    place r (a :: l) f = f a + r * place r l f := rfl

theorem place_zero (r : ℤ) (l : List α) : place r l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem place_add (r : ℤ) (l : List α) (f g : α → ℤ) :
    place r l (fun a => f a + g a) = place r l f + place r l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [place_cons, ih, mul_add]
    omega

theorem place_congr (r : ℤ) (h : ∀ a ∈ l, f a = g a) : place r l f = place r l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [place_cons, place_cons, h a (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem place_le (hr : 0 ≤ r) (h : ∀ a ∈ l, f a ≤ g a) : place r l f ≤ place r l g := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [place_cons, place_cons]
    exact add_le_add (h a (.head _))
      (mul_le_mul_of_nonneg_left (ih (fun x hx => h x (.tail _ hx))) hr)

theorem place_pair (hr : 0 ≤ r) {p q : α → ℤ}
    (h : ∀ a ∈ l, f a + g a ≤ p a + q a) :
    place r l f + place r l g ≤ place r l p + place r l q := by
  rw [← place_add, ← place_add]
  exact place_le hr h

theorem place_nonneg (hr : 0 ≤ r) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ place r l f := by
  rw [← place_zero r l]
  exact place_le hr h

theorem place_lt (hr : 0 < r) (h : ∀ a ∈ l, f a ≤ g a)
    (hs : ∃ a ∈ l, f a < g a) : place r l f < place r l g := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    rw [place_cons, place_cons]
    have ht (x : α) (hx : x ∈ l) := h x (.tail _ hx)
    obtain ⟨x, hx, hg⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact add_lt_add_of_lt_of_le hg (mul_le_mul_of_nonneg_left (place_le hr.le ht) hr.le)
    · exact add_lt_add_of_le_of_lt (h a (.head _))
        (mul_lt_mul_of_pos_left (ih ht ⟨x,hx,hg⟩) hr)

theorem place_bound (hr : 0 < r) (h : ∀ a ∈ l, f a < r) :
    place r l f < r ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₀ := h a (.head _)
    have h₁ : place r l f + 1 ≤ r ^ l.length :=
      ih (fun x hx => h x (.tail _ hx))
    have ht := mul_le_mul_of_nonneg_left h₁ hr.le
    rw [mul_add,mul_one] at ht
    rw [place_cons,List.length_cons,pow_succ']
    omega

theorem digit_unique {a b u v : ℤ} (hr : 0 < r) (ha : 0 ≤ a ∧ a < r)
    (hb : 0 ≤ b ∧ b < r) (h : a + r*u = b + r*v) : a = b ∧ u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · have hm := mul_le_mul_of_nonneg_left (show u + 1 ≤ v from hlt) hr.le
    rw [mul_add,mul_one] at hm
    omega
  · subst v
    exact ⟨by omega, rfl⟩
  · have hm := mul_le_mul_of_nonneg_left (show v + 1 ≤ u from hgt) hr.le
    rw [mul_add,mul_one] at hm
    omega

theorem place_inj (hr : 0 < r)
    (hf : ∀ a ∈ l, 0 ≤ f a ∧ f a < r) (hg : ∀ a ∈ l, 0 ≤ g a ∧ g a < r)
    (h : place r l f = place r l g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [place_cons,place_cons] at h
    obtain ⟨h₁,h₂⟩ := digit_unique hr (hf a (.head _)) (hg a (.head _)) h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h₁
    · exact ih (fun y hy => hf y (.tail _ hy)) (fun y hy => hg y (.tail _ hy)) h₂ x hx

end Planar.Demand
end

-- Planar.DemandSigned
section
/-!
# Signed step codes and the final tie break

A true sign gives digit one to old sites. A false sign gives it to future
sites. Both give digit two to the moving sites. All theorems use an
explicit enumeration of sites in order of increasing significance.
-/

namespace Planar.Demand
open Sweep

variable {α : Type*} [DecidableEq α] {X Y X' Y' : Finset α}

def digit (s : Bool) (X Y : Finset α) (a : α) : ℤ :=
  if a ∈ X then (if s then 1 else 0)
  else if a ∈ Y then 2 else (if s then 0 else 1)

theorem digit_bound (s : Bool) (X Y : Finset α) (a : α) :
    0 ≤ digit s X Y a ∧ digit s X Y a < 3 := by
  unfold digit
  split_ifs <;> decide

theorem digit_inj (s : Bool) (h : X ⊆ Y) (h' : X' ⊆ Y') (a : α)
    (he : digit s X Y a = digit s X' Y' a) :
    (a ∈ X ↔ a ∈ X') ∧ (a ∈ Y ↔ a ∈ Y') := by
  have hx : a ∈ X → a ∈ Y := fun ha => h ha
  have hx' : a ∈ X' → a ∈ Y' := fun ha => h' ha
  cases s <;> by_cases x : a ∈ X <;> by_cases y : a ∈ Y <;>
    by_cases x' : a ∈ X' <;> by_cases y' : a ∈ Y' <;> simp_all [digit]

theorem digit_ends (s : Bool) (h : X ⊆ Y) (a : α) :
    digit s X X a ≤ digit s X Y a ∧ digit s Y Y a ≤ digit s X Y a := by
  have hx : a ∈ X → a ∈ Y := fun ha => h ha
  cases s <;> by_cases x : a ∈ X <;> by_cases y : a ∈ Y <;> simp_all [digit]

theorem digit_moved (s : Bool) (a : α) (ha : a ∈ Y \ X) :
    digit s X X a < digit s X Y a ∧ digit s Y Y a < digit s X Y a := by
  obtain ⟨hy,hx⟩ := Finset.mem_sdiff.mp ha
  cases s <;> simp [digit, hx, hy]

theorem digit_projections (s : Bool) (h : X ⊆ Y) (Z : Finset α) (a : α) :
    digit s (X ∩ Z) (Y ∩ Z) a + digit s (Y ∪ Z) (Y ∪ Z) a ≤
      digit s X Y a + digit s Z Z a ∧
    digit s (X ∪ Z) (Y ∪ Z) a + digit s (X ∩ Z) (X ∩ Z) a ≤
      digit s X Y a + digit s Z Z a := by
  have hx : a ∈ X → a ∈ Y := fun ha => h ha
  cases s <;> by_cases x : a ∈ X <;> by_cases y : a ∈ Y <;>
    by_cases z : a ∈ Z <;> simp_all [digit]

theorem digit_reverse [Fintype α] (s : Bool) (h : X ⊆ Y) (a : α) :
    digit (!s) Yᶜ Xᶜ a = digit s X Y a := by
  have hx : a ∈ X → a ∈ Y := fun ha => h ha
  cases s <;> by_cases x : a ∈ X <;> by_cases y : a ∈ Y <;> simp_all [digit]

def siteCode (l : List α) (s : Bool) (X Y : Finset α) : ℤ := place 3 l (digit s X Y)

theorem siteCode_bound (l : List α) (s : Bool) (X Y : Finset α) :
    0 ≤ siteCode l s X Y ∧ siteCode l s X Y < 3 ^ l.length :=
  ⟨place_nonneg (by decide) (fun a _ => (digit_bound s X Y a).1),
   place_bound (by decide) (fun a _ => (digit_bound s X Y a).2)⟩

theorem siteCode_inj {l : List α} (hl : ∀ a, a ∈ l) (s : Bool)
    (h : X ⊆ Y) (h' : X' ⊆ Y') (he : siteCode l s X Y = siteCode l s X' Y') :
    X = X' ∧ Y = Y' := by
  have hd := place_inj (r := 3) (by decide) (l := l)
    (fun a _ => digit_bound s X Y a) (fun a _ => digit_bound s X' Y' a) he
  exact ⟨Finset.ext fun a => (digit_inj s h h' a (hd a (hl a))).1,
         Finset.ext fun a => (digit_inj s h h' a (hd a (hl a))).2⟩

theorem siteCode_reverse [Fintype α] (l : List α) (s : Bool) (h : X ⊆ Y) :
    siteCode l (!s) Yᶜ Xᶜ = siteCode l s X Y :=
  place_congr 3 (fun a _ => digit_reverse s h a)

theorem siteCode_ends {l : List α} (hl : ∀ a, a ∈ l) (s : Bool) (h : X ⊂ Y) :
    siteCode l s X X < siteCode l s X Y ∧ siteCode l s Y Y < siteCode l s X Y := by
  obtain ⟨a,hy,hx⟩ := Finset.exists_of_ssubset h
  have ha := digit_moved s a (Finset.mem_sdiff.mpr ⟨hy,hx⟩)
  exact ⟨place_lt (by decide) (fun i _ => (digit_ends s h.1 i).1) ⟨a,hl a,ha.1⟩,
         place_lt (by decide) (fun i _ => (digit_ends s h.1 i).2) ⟨a,hl a,ha.2⟩⟩

def increment (s : Bool) (C : Finset α) (a : α) : ℤ :=
  if a ∈ C then (if s then 1 else -1) else 0

theorem siteCode_shift (l : List α) (s : Bool) (h : X ⊆ Y)
    {C : Finset α} (hc : Disjoint Y C) :
    siteCode l s (X ∪ C) (Y ∪ C) = siteCode l s X Y + place 3 l (increment s C) := by
  unfold siteCode
  rw [← place_add]
  apply place_congr
  intro a _
  by_cases ha : a ∈ C
  · have hy : a ∉ Y := fun t => Finset.disjoint_left.mp hc t ha
    have hx : a ∉ X := fun t => hy (h t)
    cases s <;> simp [digit, increment, ha, hx, hy]
  · simp [digit, increment, ha]

variable {K : Type*}

theorem lex_le [LinearOrder K] {a b : K} {u v : ℤ} (h : a ≤ b) (h' : u ≤ v) :
    toLex (a,u) ≤ toLex (b,v) :=
  Prod.Lex.toLex_le_toLex'.mpr ⟨h, fun _ => h'⟩

theorem lex_lt [LinearOrder K] {a b : K} {u v : ℤ} (h : a ≤ b) (h' : u < v) :
    toLex (a,u) < toLex (b,v) :=
  Prod.Lex.toLex_lt_toLex'.mpr ⟨h, fun _ => h'⟩

/-- Append the last coordinate to the model, leaving the budget
predicate to the caller. -/
def signed (M : Model α K) (l : List α) (s : Bool) : Model α (K ×ₗ ℤ) where
  permit := M.permit
  step := fun X Y => toLex (M.step X Y, siteCode l s X Y)

def CoversEnds [LinearOrder K] (M : Model α K) : Prop :=
  ∀ ⦃X Y⦄, X ⊆ Y → M.price X ≤ M.step X Y ∧ M.price Y ≤ M.step X Y

variable {M : Model α K} {l : List α}

theorem signed_inj (hl : ∀ a, a ∈ l) (s : Bool) (h : X ⊆ Y) (h' : X' ⊆ Y')
    (he : (signed M l s).step X Y = (signed M l s).step X' Y') :
    X = X' ∧ Y = Y' :=
  siteCode_inj hl s h h' (congrArg (fun z => (ofLex z).2) he)

theorem signed_separates [LinearOrder K] (M : Model α K) (hl : ∀ a, a ∈ l) (s : Bool) (L N : Finset α) :
    (signed M l s).Separates L N := by
  intro X Y _ h _ he
  have hh := signed_inj (M := M) hl s (X := X) (Y := X)
    (X' := Y) (Y' := Y) (Finset.Subset.refl X) (Finset.Subset.refl Y) he
  exact h.2 (Finset.subset_of_eq hh.1.symm)

theorem signed_dominates [LinearOrder K] (hM : CoversEnds M) (hl : ∀ a, a ∈ l) (s : Bool) (h : X ⊂ Y) :
    (signed M l s).price X < (signed M l s).step X Y ∧
    (signed M l s).price Y < (signed M l s).step X Y := by
  have he := siteCode_ends hl s h
  exact ⟨lex_lt (hM h.1).1 he.1, lex_lt (hM h.1).2 he.2⟩

theorem signed_reverse [Fintype α] (M : Model α K) (l : List α) (s : Bool)
    (h : X ⊆ Y) (hr : M.step Yᶜ Xᶜ = M.step X Y) :
    (signed M l (!s)).step Yᶜ Xᶜ = (signed M l s).step X Y := by
  simp only [signed, hr, siteCode_reverse l s h]

theorem signed_laws [LinearOrder K] [AddCommGroup K] (hM : M.Laws) (l : List α) (s : Bool) :
    (signed M l s).Laws where
  hered := hM.hered
  meet := by
    intro X Y h Z
    exact lex_le (hM.meet h Z) (place_pair (l := l) (r := 3) (by decide)
      (fun a _ => (digit_projections s h Z a).1))
  join := by
    intro X Y h Z
    exact lex_le (hM.join h Z) (place_pair (l := l) (r := 3) (by decide)
      (fun a _ => (digit_projections s h Z a).2))

end Planar.Demand
end

-- Planar.DemandRefined
section
/-!
# Weighted demands with an ordered list of ordinary edges

The integer cost permits several demands with the same support. One
extra bit per ordinary edge is sufficient to determine a cut once one
site's side is known. In the numerical edge code the last listed edge
is the most significant. Four bits per digit leave room for differences
of the held prices used in the sweep.
-/

namespace Planar.Demand
open Sweep

variable {α : Type*} [DecidableEq α]

abbrev Charges (α : Type*) := List (Finset α × ℕ)
abbrev Edges (α : Type*) := List (α × α)
abbrev Refined := ℤ ×ₗ ℤ
abbrev Signed := Refined ×ₗ ℤ

def cost (ds : Charges α) (X Y : Finset α) : ℤ :=
  (ds.map fun d => (d.2 : ℤ) * fee d.1 X Y).sum

theorem cost_nil (X Y : Finset α) : cost [] X Y = 0 := rfl
theorem cost_cons (D : Finset α) (w : ℕ) (ds : Charges α) (X Y : Finset α) :
    cost ((D,w) :: ds) X Y = w * fee D X Y + cost ds X Y := by
  simp [cost]

theorem cost_le (ds : Charges α) {X Y X' Y' : Finset α}
    (h : ∀ D, fee D X Y ≤ fee D X' Y') :
    cost ds X Y ≤ cost ds X' Y' := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rcases d with ⟨D,w⟩
    rw [cost_cons,cost_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h D) (Int.natCast_nonneg w)) ih

theorem cost_pair (ds : Charges α) {X Y A B U W : Finset α}
    (h : ∀ D, fee D X Y + fee D A A ≤ fee D U W + fee D B B) :
    cost ds X Y + cost ds A A ≤ cost ds U W + cost ds B B := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rcases d with ⟨D,w⟩
    have hh := mul_le_mul_of_nonneg_left (h D) (Int.natCast_nonneg w)
    rw [mul_add,mul_add] at hh
    simp only [cost_cons]
    omega

theorem cost_reverse [Fintype α] (ds : Charges α) (X Y : Finset α) :
    cost ds Yᶜ Xᶜ = cost ds X Y := by
  simp only [cost, fee_reverse]

theorem cost_bounds (ds : Charges α) (X Y : Finset α) :
    0 ≤ cost ds X Y ∧ cost ds X Y ≤ (ds.map fun d => (d.2 : ℤ)).sum := by
  induction ds with
  | nil => simp [cost]
  | cons d ds ih =>
    rcases d with ⟨D,w⟩
    have hw := Int.natCast_nonneg w
    have hc : 0 ≤ fee D X Y ∧ fee D X Y ≤ 1 := bit_bounds _
    rw [cost_cons, List.map_cons, List.sum_cons]
    exact ⟨add_nonneg (mul_nonneg hw hc.1) ih.1,
      add_le_add (by simpa using mul_le_mul_of_nonneg_left hc.2 hw) ih.2⟩

def edgeFee (X Y : Finset α) (e : α × α) : ℤ := fee {e.1,e.2} X Y

def edgeCode (es : Edges α) (X Y : Finset α) : ℤ := place 16 es (edgeFee X Y)

theorem edgeFee_digit (X Y : Finset α) (e : α × α) :
    0 ≤ edgeFee X Y e ∧ edgeFee X Y e < 2 := by
  have h : 0 ≤ edgeFee X Y e ∧ edgeFee X Y e ≤ 1 := bit_bounds _
  omega

theorem edgeFee_radix (X Y : Finset α) (e : α × α) :
    0 ≤ edgeFee X Y e ∧ edgeFee X Y e < 16 := by
  have := edgeFee_digit X Y e
  omega

theorem edgeCode_bounds (es : Edges α) (X Y : Finset α) :
    0 ≤ edgeCode es X Y ∧ edgeCode es X Y < 16 ^ es.length :=
  ⟨place_nonneg (by decide) (fun a _ => (edgeFee_digit X Y a).1),
   place_bound (by decide) (fun a _ => (edgeFee_radix X Y a).2)⟩

theorem edgeCode_reverse [Fintype α] (es : Edges α) (X Y : Finset α) :
    edgeCode es Yᶜ Xᶜ = edgeCode es X Y :=
  place_congr 16 (fun _ _ => fee_reverse _ _ _)

def refined (ds : Charges α) (es : Edges α) (p : Finset α → Prop) : Model α Refined where
  permit := p
  step := fun X Y => toLex (cost ds X Y, edgeCode es X Y)

theorem refined_ends (ds : Charges α) (es : Edges α) (p : Finset α → Prop) :
    CoversEnds (refined ds es p) := by
  intro X Y _
  constructor
  · exact lex_le (cost_le ds (fun D => fee_left D X Y))
      (place_le (l := es) (r := 16) (by decide) (fun e _ => fee_left {e.1,e.2} X Y))
  · exact lex_le (cost_le ds (fun D => fee_right D X Y))
      (place_le (l := es) (r := 16) (by decide) (fun e _ => fee_right {e.1,e.2} X Y))

theorem refined_reverse [Fintype α] (ds : Charges α) (es : Edges α)
    (p : Finset α → Prop) (X Y : Finset α) :
    (refined ds es p).step Yᶜ Xᶜ = (refined ds es p).step X Y := by
  simp only [refined,cost_reverse,edgeCode_reverse]

theorem refined_laws [Fintype α] (ds : Charges α) (es : Edges α)
    {p : Finset α → Prop} (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) :
    (refined ds es p).Laws where
  hered := hp
  meet := by
    intro X Y h Z
    exact lex_le (cost_pair ds (fun D => fee_meet D h Z))
      (place_pair (l := es) (r := 16) (by decide)
        (fun e _ => fee_meet {e.1,e.2} h Z))
  join := by
    intro X Y h Z
    exact lex_le (cost_pair ds (fun D => fee_join D h Z))
      (place_pair (l := es) (r := 16) (by decide)
        (fun e _ => fee_join {e.1,e.2} h Z))

def make (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) : Model α Signed :=
  signed (refined ds es p) l s

theorem make_laws [Fintype α] (ds : Charges α) (es : Edges α)
    {p : Finset α → Prop} (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B)
    (l : List α) (s : Bool) : (make ds es p l s).Laws :=
  signed_laws (refined_laws ds es hp) l s

theorem make_reverse [Fintype α] (ds : Charges α) (es : Edges α)
    (p : Finset α → Prop) (l : List α) (s : Bool) {X Y : Finset α} (h : X ⊆ Y) :
    (make ds es p l (!s)).step Yᶜ Xᶜ = (make ds es p l s).step X Y :=
  signed_reverse _ _ _ h (refined_reverse ds es p X Y)

/-- The propagation property of an undirected connected graph. It suffices
to test Boolean predicates, with either orientation of each edge. -/
def Connects (es : Edges α) : Prop :=
  ∀ f : α → Prop, (∀ e ∈ es, f e.1 ↔ f e.2) → ∀ a b, f a ↔ f b

theorem split_pair (a b : α) (X : Finset α) :
    Split {a,b} X ↔ ¬ (a ∈ X ↔ b ∈ X) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [Split, ha, hb]

theorem same_edge {a b : α} {X Y : Finset α}
    (h : edgeFee X X (a,b) = edgeFee Y Y (a,b)) :
    (a ∈ X ↔ a ∈ Y) ↔ (b ∈ X ↔ b ∈ Y) := by
  simp only [edgeFee, fee_state, bit_eq, split_pair] at h
  by_cases ax : a ∈ X <;> by_cases ay : a ∈ Y <;>
    by_cases bx : b ∈ X <;> by_cases by' : b ∈ Y <;> simp_all

theorem edgeCode_propagates {es : Edges α} (hc : Connects es) {X Y : Finset α}
    (he : edgeCode es X X = edgeCode es Y Y) (a b : α) :
    (a ∈ X ↔ a ∈ Y) ↔ (b ∈ X ↔ b ∈ Y) := by
  have hf := place_inj (r := 16) (l := es) (by decide)
    (fun e _ => edgeFee_radix X X e) (fun e _ => edgeFee_radix Y Y e) he
  apply hc (fun i => (i ∈ X ↔ i ∈ Y)) _ a b
  rintro ⟨i,j⟩ hij
  exact same_edge (hf (i,j) hij)

theorem refined_eq_of_agree {ds : Charges α} {es : Edges α} {p : Finset α → Prop}
    (hc : Connects es) {X Y : Finset α} (h : (refined ds es p).price X =
    (refined ds es p).price Y) (a : α) (ha : a ∈ X ↔ a ∈ Y) : X = Y := by
  have he : edgeCode es X X = edgeCode es Y Y := congrArg (fun z => (ofLex z).2) h
  exact Finset.ext fun b => (edgeCode_propagates hc he a b).mp ha

theorem refined_separates (ds : Charges α) {es : Edges α}
    (p : Finset α → Prop) (hc : Connects es) {L N : Finset α}
    (hpin : ∃ a : α, a ∈ L ∨ a ∉ N) : (refined ds es p).Separates L N := by
  intro X Y hl h hn he
  obtain ⟨a,ha⟩ := hpin
  have hag : a ∈ X ↔ a ∈ Y := by
    refine ⟨fun hx => h.1 hx, ?_⟩
    intro hy
    exact ha.elim (fun t => hl t) (fun t => False.elim (t (hn hy)))
  exact h.2 (Finset.subset_of_eq (refined_eq_of_agree hc he a hag).symm)

theorem refined_alternatives [Fintype α] {ds : Charges α} {es : Edges α}
    {p : Finset α → Prop} (hc : Connects es) {X Y : Finset α}
    (h : (refined ds es p).price X = (refined ds es p).price Y) :
    X = Y ∨ X = Yᶜ := by
  by_cases he : X = Y
  · exact Or.inl he
  · right
    ext a
    have d : ¬ (a ∈ X ↔ a ∈ Y) := fun ha => he (refined_eq_of_agree hc h a ha)
    by_cases ha : a ∈ X <;> by_cases hb : a ∈ Y <;> simp_all

def cap (c : ℤ) : Refined := toLex (c, 0)
def signedCap (c : ℤ) : Signed := toLex (cap c, 0)

theorem refined_step_lt (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (X Y : Finset α) (c : ℤ) :
    (refined ds es p).step X Y < cap c ↔ cost ds X Y < c := by
  have h := (edgeCode_bounds es X Y).1
  simp only [refined, cap, Prod.Lex.toLex_lt_toLex]
  simp [not_lt.mpr h]

theorem signed_step_lt (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (l : List α) (s : Bool) (X Y : Finset α) (c : ℤ) :
    (make ds es p l s).step X Y < signedCap c ↔ cost ds X Y < c := by
  have h := (siteCode_bound l s X Y).1
  simp only [make, signed, signedCap, Prod.Lex.toLex_lt_toLex]
  simp [not_lt.mpr h, refined_step_lt]

end Planar.Demand
end

-- Planar.SweepDemandGroup
section
/-!
# Group structure for concrete weighted demands

Replacing a group by a superset is charged once per demand. In a split
with no crossing ordinary edge, a connected demand lying entirely in the
original movement stays on one side. Both smaller movement codes strictly
decrease, in either sign.
-/

namespace Planar.Sweep

open Finset Demand

variable {α : Type*} [DecidableEq α] {X Y Z U B D C S L N : Finset α}
  {ds : Charges α} {es : Edges α} {p : Finset α → Prop}
  {l : List α} {s : Bool} {q : List (Step α)} {e : Step α}

theorem signed_refines {K : Type*} [LinearOrder K] (M : Model α K)
    (l : List α) (s : Bool) :
    (signed M l s).Refines M (fun x => (ofLex x).1) := by
  refine ⟨fun _ => Iff.rfl, ?_, fun _ _ _ => rfl⟩
  intro a b hab
  exact (Prod.Lex.toLex_le_toLex'.mp hab).1

section
variable [Fintype α]

theorem refined_symmetric (ds : Charges α) (es : Edges α) (p : Finset α → Prop) :
    (refined ds es p).StepSymmetric :=
  fun _ _ _ => refined_reverse ds es p _ _

theorem fee_move (D : Finset α) (hb : Y \ X ⊆ U) :
    fee D (X \ U) (Y ∪ U) + fee D (Y \ X) (Y \ X) ≤
      fee D X Y + fee D U U := by
  have h₁ : Split D (Y \ X) → Pays D X Y := by
    rw [sdiff_eq_inter_compl]
    intro h
    rcases h.inter with hy | hx
    · exact .inr hy
    · exact .inl ((split_compl ..).mp hx)
  rw [fee_state, fee_state]
  apply bit_pair
  · intro h
    rcases h with hx | hy
    · rw [sdiff_eq_inter_compl] at hx
      rcases hx.inter with hx | hu
      · exact .inl (.inl hx)
      · exact .inr ((split_compl ..).mp hu)
    · exact hy.union.imp_left Or.inr
  · exact fun h => .inl (h₁ h)
  · intro h h'
    obtain ⟨a, ha, ha'⟩ := h'.1
    refine ⟨h₁ h', ⟨a, ha, hb ha'⟩, ?_⟩
    rcases h with hx | hy
    · obtain ⟨b, hb, hb'⟩ := hx.1
      exact ⟨b, hb, (mem_sdiff.mp hb').2⟩
    · obtain ⟨b, hb, hb'⟩ := hy.2
      exact ⟨b, hb, (notMem_union.mp hb').2⟩

theorem refined_movementLaw (ds : Charges α) (es : Edges α) (p : Finset α → Prop) :
    (refined ds es p).MovementLaw := by
  intro X Y U _ hb
  exact lex_le (cost_pair ds (fun D => fee_move D hb))
    (place_pair (l := es) (r := 16) (by decide)
      (fun a _ => fee_move {a.1,a.2} hb))

/-- The actual weighted and signed specialization of the group minimum. -/
theorem signed_group_min (ho : (make ds es p l s).FixedOpt L N q) (he : e ∈ q)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (hc : Connects es)
    (hpin : ∃ a : α, a ∉ C)
    (hb : e.2 \ e.1 ⊂ C) (hfree : C ⊆ N \ L) (hpC : p C) :
    (refined ds es p).price (e.2 \ e.1) < (refined ds es p).price C := by
  obtain ⟨a, ha⟩ := hpin
  exact ho.group_min he (make_laws ds es hp l s) (signed_refines (refined ds es p) l s)
    (refined_laws ds es hp) (refined_symmetric ds es p).states (refined_movementLaw ..)
    (refined_separates ds p hc ⟨a, .inr ha⟩) hb hfree hpC

end

/-- Connectivity in cut form. Every proper split of B separates endpoints
of an ordinary edge within B. -/
def Spans (es : Edges α) (B : Finset α) : Prop :=
  ∀ C, C ⊂ B → C.Nonempty →
    ∃ a ∈ es, {a.1, a.2} ⊆ B ∧ Split {a.1, a.2} C

theorem Spans.no_split (hd : Spans es D) (hb : D ⊆ B)
    (hn : ¬ ∃ a ∈ es, {a.1, a.2} ⊆ B ∧ Split {a.1, a.2} C) :
    ¬ Split D C := by
  rintro ⟨⟨a, ha, ha'⟩, ⟨b, h₁, h₂⟩⟩
  have hstr : D ∩ C ⊂ D :=
    ⟨inter_subset_left, fun h => h₂ (mem_inter.mp (h h₁)).2⟩
  obtain ⟨e, he, hed, ⟨x, hx, hx'⟩, y, hy, hy'⟩ :=
    hd (D ∩ C) hstr ⟨a, mem_inter.mpr ⟨ha, ha'⟩⟩
  exact hn ⟨e, he, hed.trans hb, ⟨x, hx, (mem_inter.mp hx').2⟩,
    y, hy, fun h => hy' (mem_inter.mpr ⟨hed hy, h⟩)⟩

theorem fee_no_split (hz : C ⊆ Y \ X)
    (hn : D ⊆ Y \ X → ¬ Split D C) :
    fee D X (X ∪ C) ≤ fee D X Y ∧ fee D (X ∪ C) Y ≤ fee D X Y := by
  have hc : Split D (X ∪ C) → Pays D X Y := by
    intro h
    by_contra hp
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
    obtain ⟨hbx, hbc⟩ := notMem_union.mp hb'
    have hax : a ∉ X := fun h => hp (.inl ⟨⟨a,ha,h⟩, b,hb,hbx⟩)
    have hac := (mem_union.mp ha').resolve_left hax
    have hay := (mem_sdiff.mp (hz hac)).1
    refine hn ?_ ⟨⟨a,ha,hac⟩, b,hb,hbc⟩
    intro x hx
    exact mem_sdiff.mpr ⟨by
      by_contra hy
      exact hp (.inr ⟨⟨a,ha,hay⟩, x,hx,hy⟩),
      fun h => hp (.inl ⟨⟨x,hx,h⟩, b,hb,hbx⟩)⟩
  exact ⟨bit_mono (fun h => h.elim Or.inl hc), bit_mono (fun h => h.elim hc Or.inr)⟩

theorem cost_le_of_mem {X' Y' : Finset α}
    (h : ∀ d ∈ ds, fee d.1 X Y ≤ fee d.1 X' Y') :
    cost ds X Y ≤ cost ds X' Y' := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    obtain ⟨D,w⟩ := d
    rw [cost_cons,cost_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..))
      (Int.natCast_nonneg w)) (ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)))

theorem refined_no_split (p : Finset α → Prop) (hz : C ⊆ Y \ X)
    (hd : ∀ d ∈ ds, Spans es d.1)
    (hn : ¬ ∃ a ∈ es, {a.1, a.2} ⊆ Y \ X ∧ Split {a.1, a.2} C) :
    (refined ds es p).step X (X ∪ C) ≤ (refined ds es p).step X Y ∧
    (refined ds es p).step (X ∪ C) Y ≤ (refined ds es p).step X Y := by
  have h₁ (d) (hd' : d ∈ ds) :=
    fee_no_split hz (fun hb => (hd d hd').no_split hb hn)
  have h₂ (a) (ha : a ∈ es) :=
    fee_no_split (D := {a.1,a.2}) hz (fun hb h => hn ⟨_, ha, hb, h⟩)
  exact ⟨lex_le (cost_le_of_mem (fun d hd' => (h₁ d hd').1))
    (place_le (l := es) (r := 16) (by decide) (fun a ha => (h₂ a ha).1)),
    lex_le (cost_le_of_mem (fun d hd' => (h₁ d hd').2))
    (place_le (l := es) (r := 16) (by decide) (fun a ha => (h₂ a ha).2))⟩

theorem digit_split (s : Bool) (hx : X ⊆ Z) (hz : Z ⊆ Y) (a : α) :
    digit s X Z a ≤ digit s X Y a ∧ digit s Z Y a ≤ digit s X Y a := by
  have h₁ : a ∈ X → a ∈ Z := fun h => hx h
  have h₂ : a ∈ Z → a ∈ Y := fun h => hz h
  cases s <;> by_cases x : a ∈ X <;> by_cases y : a ∈ Y <;>
    by_cases z : a ∈ Z <;> simp_all [digit]

theorem siteCode_split (hl : ∀ a, a ∈ l) (s : Bool) (hx : X ⊂ Z) (hz : Z ⊂ Y) :
    siteCode l s X Z < siteCode l s X Y ∧ siteCode l s Z Y < siteCode l s X Y := by
  obtain ⟨a, hay, haz⟩ := exists_of_ssubset hz
  obtain ⟨b, hbz, hbx⟩ := exists_of_ssubset hx
  have hax : a ∉ X := fun h => haz (hx.1 h)
  have hby := hz.1 hbz
  constructor
  · apply place_lt (by decide) (fun i _ => (digit_split s hx.1 hz.1 i).1)
    exact ⟨a, hl a, by cases s <;> simp [digit, hay, haz, hax]⟩
  · apply place_lt (by decide) (fun i _ => (digit_split s hx.1 hz.1 i).2)
    exact ⟨b, hl b, by cases s <;> simp [digit, hbz, hbx, hby]⟩

/-- Each movement of the signed optimum is connected in the ordinary
edge graph. This proof works in either time direction. -/
theorem signed_group_spans [Fintype α] (ho : (make ds es p l s).FixedOpt L N q) (he : e ∈ q)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (hl : ∀ a, a ∈ l)
    (hd : ∀ d ∈ ds, Spans es d.1) : Spans es (e.2 \ e.1) := by
  obtain ⟨X,Y⟩ := e
  intro C hc hc'
  change C ⊂ Y \ X at hc
  by_contra hn
  have hxy : X ⊆ Y := (ho.passage.mem he).2.1.1
  have hx : X ⊂ X ∪ C := by
    obtain ⟨a,ha⟩ := hc'
    exact ⟨subset_union_left, fun h => (mem_sdiff.mp (hc.1 ha)).2 (h (mem_union_right _ ha))⟩
  have hy : X ∪ C ⊂ Y := by
    refine ⟨union_subset hxy (hc.1.trans sdiff_subset), ?_⟩
    intro h
    apply hc.2
    intro a ha
    obtain ⟨hay,hax⟩ := mem_sdiff.mp ha
    exact (mem_union.mp (h hay)).resolve_left hax
  obtain ⟨h₁,h₂⟩ := refined_no_split p hc.1 hd hn
  obtain ⟨h₃,h₄⟩ := siteCode_split hl s hx hy
  exact ho.no_split_of_hered (make_laws ds es hp l s) he hx hy
    (lex_lt h₁ h₃) (lex_lt h₂ h₄)

end Planar.Sweep
end

-- Planar.SweepCrossing
section
/-!
# Crossings and peaks

An oriented crossing is a departure in the chosen coordinates. Taking
the minimum over the interior gaps gives two smaller departures, exactly
one of them in the reversed coordinates. For a fixed-end reference, a
step separating the current shore from every cheaper gap blocks *all*
gains under its strict cap.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K]
  {M : Model α K} {cap : K → Prop}
  {S T U V W X Y Z L N : Finset α} {p q r : List (Step α)} {e : Step α}

/-- A step of strictly greatest key. -/
structure Peak (M : Model α K) (p : List (Step α)) (e : Step α) : Prop where
  mem : e ∈ p
  greatest : ∀ a ∈ p, a ≠ e → M.key a < M.key e

omit [DecidableEq α] in
theorem Peak.unique {a : Step α} (hp : M.Peak p e) (hp' : M.Peak p a) : e = a := by
  by_contra hn
  exact (hp'.greatest _ hp.mem hn).not_ge (hp.greatest _ hp'.mem (Ne.symm hn)).le

theorem Passage.peak (hp : M.Passage S T p) (hne : S ≠ T)
    (hk : M.SeparateKeys S T) : ∃ e, M.Peak p e := by
  have hn : ∃ a ∈ p, True := by
    cases hp with
    | nil => exact (hne rfl).elim
    | cons => exact ⟨_, List.mem_cons_self .., trivial⟩
  obtain ⟨a, ha, _, hm⟩ := M.exists_max_key hn
  refine ⟨a, ha, ?_⟩
  intro b hb hne'
  obtain ⟨hsa, ha', hat, _⟩ := hp.mem ha
  obtain ⟨hsb, hb', hbt, _⟩ := hp.mem hb
  exact lt_of_le_of_ne (hm _ hb trivial) (fun heq =>
    hne' (hk hsb hb' hbt hsa ha' hat heq))

theorem Peak.split (he : M.Peak p e) (hp : M.Passage S T p) :
    ∃ q r, p = q ++ e :: r ∧ M.Passage S e.1 q ∧ M.Passage e.2 T r ∧
      M.Under (· < M.key e) q ∧ M.Under (· < M.key e) r := by
  obtain ⟨q, r, rfl, hq, hr⟩ := hp.split_step he.mem
  obtain ⟨_, hxy, _, hperm⟩ := hp.mem he.mem
  refine ⟨q, r, rfl, hq, hr, ?_, ?_⟩
  · intro a ha
    apply he.greatest _ (List.mem_append_left _ ha)
    rintro rfl
    exact hxy.2 (hq.mem ha).2.2.1
  · intro a ha
    apply he.greatest _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    rintro rfl
    exact hxy.2 (hr.mem ha).1

omit [LinearOrder K] in
theorem Passage.interior (hp : M.Passage S T p) (hlen : 2 ≤ p.length) :
    ∃ U, M.Gap S T p U ∧ S ⊂ U ∧ U ⊂ T := by
  cases hp with
  | nil => simp at hlen
  | @cons s x t l h h' ht =>
    refine ⟨x, ⟨_, _, rfl, .single h h', ht⟩, h, ?_⟩
    cases ht with
    | nil => simp at hlen
    | cons hxy _ hy => exact Finset.ssubset_of_ssubset_of_subset hxy hy.subset

theorem Passage.min_interior (hp : M.Passage S T p) (hlen : 2 ≤ p.length) :
    ∃ U, M.Gap S T p U ∧ S ⊂ U ∧ U ⊂ T ∧
      ∀ ⦃W⦄, M.Gap S T p W → S ⊂ W → W ⊂ T → M.price U ≤ M.price W := by
  classical
  obtain ⟨V, hv, hs, ht⟩ := hp.interior hlen
  obtain ⟨U, hu, hm⟩ := exists_min_image ((Ioo S T).filter (M.Gap S T p)) M.price
    ⟨V, mem_filter.mpr ⟨mem_Ioo.mpr ⟨hs, ht⟩, hv⟩⟩
  obtain ⟨hu, hg⟩ := mem_filter.mp hu
  exact ⟨U, hg, (mem_Ioo.mp hu).1, (mem_Ioo.mp hu).2,
    fun _ hw hs ht => hm _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hs, ht⟩, hw⟩)⟩

theorem Departure.interior_lt (hd : M.Departure S T p) (hs : M.Separates S T)
    (hg : M.Gap S T p U) (hu : S ⊂ U) (ht : U ⊂ T) : M.price S < M.price U := by
  apply lt_of_le_of_ne _ (hs Subset.rfl hu ht.1)
  rcases hg.next with he | ⟨a, ha, rfl⟩
  · exact (ht.2 (subset_of_eq he.symm)).elim
  · exact hd.first _ ha

omit [LinearOrder K] in
/-- The subintervals partition the varying sites. -/
theorem split_moves (hs : S ⊆ U) (ht : U ⊆ T) :
    Disjoint (U \ S) (T \ U) ∧ (U \ S) ∪ (T \ U) = T \ S := by
  constructor
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
  · rw [union_comm, sdiff_union_sdiff_cancel ht hs]

section
variable [Fintype α]

theorem Peak.reverse (he : M.Peak p e) : M.reverse.Peak (revPass p) (revStep e) := by
  refine ⟨revStep_mem_revPass.mpr he.mem, ?_⟩
  intro a ha hn
  rw [reverse_key]
  apply he.greatest (revStep a) (mem_revPass.mp ha)
  intro h
  exact hn (by rw [← h, revStep_revStep])

theorem Passage.single_crossing (hp : M.Passage S T [(S,T)]) (hs : M.Separates S T) :
    M.Departure S T [(S,T)] ∨ M.reverse.Departure Tᶜ Sᶜ (revPass [(S,T)]) := by
  have hst := (hp.mem (List.mem_cons_self ..)).2.1
  rcases lt_or_gt_of_ne (hs Subset.rfl hst Subset.rfl) with h | h
  · exact .inr ⟨hp.reverse, by simpa only [reverse_price] using h, by simp [revStep]⟩
  · exact .inl ⟨hp, h, by simp⟩

/-- Binary split at the cheapest strictly interior gap. -/
theorem Departure.split (hd : M.Departure S T p) (hs : M.Separates S T)
    (hlen : 2 ≤ p.length) :
    ∃ U q r, p = q ++ r ∧ M.Passage S U q ∧ S ⊂ U ∧ U ⊂ T ∧
      M.reverse.Departure Uᶜ Sᶜ (revPass q) ∧ M.Departure U T r ∧
      Disjoint (U \ S) (T \ U) ∧ (U \ S) ∪ (T \ U) = T \ S := by
  obtain ⟨U, hg, hsu, hut, hm⟩ := hd.passage.min_interior hlen
  have hlt := hd.interior_lt hs hg hsu hut
  obtain ⟨q, r, rfl, hq, hr⟩ := hg
  refine ⟨U, q, r, rfl, hq, hsu, hut, ⟨hq.reverse, by rwa [reverse_price, reverse_price], ?_⟩,
    ⟨hr, hd.saving.trans hlt, ?_⟩, split_moves hsu.1 hut.1⟩
  · intro a ha
    have ha' := mem_revPass.mp ha
    obtain ⟨hx, hxy, hy, _⟩ := hq.mem ha'
    rw [reverse_price]
    exact hm ((hq.upper_gap ha').append hr)
      (Finset.ssubset_of_subset_of_ssubset hx hxy) (Finset.ssubset_of_subset_of_ssubset hy hut)
  · intro a ha
    obtain ⟨hx, hxy, hy, _⟩ := hr.mem ha
    exact hm ((hr.lower_gap ha).prepend hq)
      (Finset.ssubset_of_ssubset_of_subset hsu hx) (Finset.ssubset_of_ssubset_of_subset hxy hy)

end

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- Every passage to a cheaper state must reach at least the key of any
reference step preceded by an interval on which the start minimizes. -/
theorem FixedOpt.fixed_below_step (ho : M.FixedOpt S N p) (hl : M.Laws)
    (hs : M.Separates S N) (hk : M.SeparateKeys S N) (he : e ∈ p)
    (hm : M.MinOn S e.1 S) : M.Fixed (· < M.key e) S N := by
  intro hg
  obtain ⟨U, q, r, rfl, hg, hb, hr⟩ := (ho.gain_iff hl hs hk (downward_lt _)).mp hg
  rcases List.mem_append.mp he with he | he
  · exact lt_irrefl _ (hb _ he)
  · exact hg.departure.saving.not_ge (hm.le hg.passage.subset (hr.mem he).1)

/-- The initial shore of a crossing is fixed inwards below the peak in
the full remaining reference, even if the crossing ends before it does. -/
theorem Departure.fixed_inwards (hd : M.Departure S T p) (ho : M.FixedOpt S N (p ++ q))
    (hq : M.Passage T N q) (hl : M.Laws) (hs : M.Separates S N)
    (hk : M.SeparateKeys S N) (he : M.Peak p e) : M.Fixed (· < M.key e) S N :=
  ho.fixed_below_step hl hs hk (List.mem_append_left _ he.mem)
    (hd.min_before (ho.initialSegment hd.passage hq) hl (hs.restrict Subset.rfl hq.subset) he.mem)

/-- The opposite shore is fixed inwards in the reversed reference. -/
theorem Departure.fixed_reverse [Fintype α] (hd : M.Departure S T p)
    (ho : M.FixedOpt L T (q ++ p)) (hq : M.Passage L S q)
    (hl : M.Laws) (hs : M.Separates L T) (hk : M.SeparateKeys L T)
    (he : M.Peak p e) : M.reverse.Fixed (· < M.key e) Tᶜ Lᶜ := by
  have hm := hd.min_end (ho.suffix hq hd.passage) hl (hs.restrict hq.subset Subset.rfl)
  have he' : revStep e ∈ revPass (q ++ p) :=
    revStep_mem_revPass.mpr (List.mem_append_right _ he.mem)
  obtain ⟨hx, hxy, hy, _⟩ := hd.passage.mem he.mem
  have hmin := (hm.restrict (hx.trans hxy.1) hy Subset.rfl Subset.rfl).reverse
  rw [← reverse_key M e]
  exact ho.reverse.fixed_below_step hl.reverse hs.reverse hk.reverse he' hmin

end Planar.Sweep.Model
end

-- Planar.SweepAnchor
section
/-!
# Outer anchors

The anchor lies in the maximal run below the peak key. The state minimum
over this run is visited, lies on the outer side of the chosen shore, and
is fixed against all outward gains below that key.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] {M : Model α K}
  {S T U V W X Y Z L N A : Finset α} {p q r : List (Step α)} {e : Step α}
  {cap : K → Prop} {k : K}

theorem Gap.split_append (hg : M.Gap S T (p ++ q) U) (hp : M.Passage S W p)
    (hq : M.Passage W T q) : M.Gap S W p U ∨ M.Gap W T q U := by
  obtain ⟨l, r, he, hl, hr⟩ := hg
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · obtain ⟨V, hp', ha⟩ := hl.split
    have := hp.endpoint hp'
    subst V
    exact .inr ⟨a, r, rfl, ha, hr⟩
  · obtain ⟨V, hl', hb⟩ := hp.split
    have := hl.endpoint hl'
    subst V
    exact .inl ⟨l, b, rfl, hl, hb⟩

theorem Gap.comparable (hu : M.Gap S T p U) (hw : M.Gap S T p W) : U ⊆ W ∨ W ⊆ U := by
  obtain ⟨l, r, rfl, hl, hr⟩ := hw
  exact (hu.split_append hl hr).imp (fun h => h.subsets.2) (fun h => h.subsets.1)

theorem Gap.before (hg : M.Gap S T (p ++ q) U) (hp : M.Passage S W p)
    (hq : M.Passage W T q) (hu : U ⊆ W) : M.Gap S W p U := by
  rcases hg.split_append hp hq with h | h
  · exact h
  · exact (hu.antisymm h.subsets.1).symm ▸ hp.finish

theorem Gap.after (hg : M.Gap S T (p ++ q) U) (hp : M.Passage S W p)
    (hq : M.Passage W T q) (hu : W ⊆ U) : M.Gap W T q U := by
  rcases hg.split_append hp hq with h | h
  · exact (hu.antisymm h.subsets.2) ▸ hq.start
  · exact h

theorem Gap.subpassage (hu : M.Gap S T p U) (hw : M.Gap S T p W) (huw : U ⊆ W) :
    ∃ a b c, p = a ++ b ++ c ∧ M.Passage S U a ∧ M.Passage U W b ∧ M.Passage W T c := by
  obtain ⟨a, d, rfl, ha, hd⟩ := hu
  obtain ⟨b, c, rfl, hb, hc⟩ := hw.after ha hd huw
  exact ⟨a, b, c, (List.append_assoc ..).symm, ha, hb, hc⟩

/-- Longest suffix passing an arbitrary cap. -/
theorem Passage.low_suffix (hp : M.Passage S T p) (cap : K → Prop) :
    ∃ Z q r, p = q ++ r ∧ M.Passage S Z q ∧ M.Passage Z T r ∧ M.Under cap r ∧
      ((S = Z ∧ q = []) ∨ ∃ e ∈ q, e.2 = Z ∧ ¬ cap (M.key e)) := by
  induction hp with
  | nil s => exact ⟨s, [], [], rfl, .nil _, .nil _, under_nil, .inl ⟨rfl, rfl⟩⟩
  | @cons s x t l h h' ht ih =>
    obtain ⟨Z, q, r, rfl, hq, hr, hb, hstop⟩ := ih
    rcases hstop with ⟨rfl, rfl⟩ | ⟨e, he, he', hk⟩
    · by_cases hf : cap (M.step s x)
      · exact ⟨s, [], _, rfl, .nil _, .cons h h' hr, under_cons.mpr ⟨hf, hb⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨x, [(s,x)], r, rfl, .single h h', hr, hb,
          .inr ⟨_, List.mem_cons_self .., rfl, hf⟩⟩
    · exact ⟨Z, (s,x) :: q, r, rfl, .cons h h' hq, hr, hb,
        .inr ⟨e, List.mem_cons_of_mem _ he, he', hk⟩⟩

variable [LinearOrder K]

theorem FixedOpt.between (ho : M.FixedOpt S T (p ++ q ++ r)) (hp : M.Passage S U p)
    (hq : M.Passage U W q) (hr : M.Passage W T r) : M.FixedOpt U W q :=
  (ho.initialSegment (hp.append hq) hr).suffix hp hq

variable [Fintype α]

/-- At the anchor the remaining outward domain is measured against the
same lower bound as the reference. The list argument is its initialSegment up
to the shore. -/
structure Anchor (M : Model α K) (L S A Z X : Finset α) (k : K)
    (p : List (Step α)) : Prop where
  run : ∃ a b, p = a ++ b ∧ M.Passage L Z a ∧ M.Passage Z S b ∧
    M.Under (· < k) b ∧ ((L = Z ∧ a = []) ∨ ∃ e ∈ a, e.2 = Z ∧ ¬ M.key e < k)
  split : ∃ a b, p = a ++ b ∧ M.Passage L X a ∧ M.Passage X S b ∧ M.Under (· < k) b
  min : M.MinOn Z A X
  shore : M.MinOn S A S
  near : M.Reaches (· < k) S A
  fixed : M.reverse.Fixed (· < k) Xᶜ Lᶜ

theorem Anchor.subsets (ha : M.Anchor L S A Z X k p) : L ⊆ X ∧ X ⊆ S ∧ S ⊆ A := by
  obtain ⟨_, _, _, hl, hr, _⟩ := ha.split
  exact ⟨hl.subset, hr.subset, ha.shore.upper⟩

theorem Anchor.reaches (ha : M.Anchor L S A Z X k p) : M.Reaches (· < k) X S := by
  obtain ⟨_, _, _, _, hr, hb⟩ := ha.split
  exact ⟨_, hr, hb⟩

theorem Anchor.not_before_fixed (ha : M.Anchor L S A Z X k p) (hg : M.Gap L S p U)
    (hf : M.reverse.Fixed (· < k) Uᶜ Lᶜ) (hs : M.Separates L A) : U ⊆ X := by
  obtain ⟨a, b, rfl, hl, hr, hb⟩ := ha.split
  rcases hg.split_append hl hr with h | h
  · exact h.subsets.2
  obtain ⟨c, d, rfl, hc, hd⟩ := h
  by_contra hn
  have hlt : M.price X < M.price U :=
    ha.min.from_self.lt_of_ssuperset (hs.restrict hl.subset Subset.rfl)
      ⟨hc.subset, hn⟩ (hd.subset.trans ha.shore.upper)
  have hc' : M.Reaches (· < k) X U := ⟨_, hc, (under_append.mp hb).1⟩
  exact hf ⟨_, compl_subset_compl.mpr hl.subset, hc'.reverse, by rwa [reverse_price, reverse_price]⟩

variable [AddCommGroup K] [IsOrderedAddMonoid K]

omit [Fintype α] in
/-- Dual retention for a minimum on a terminal subinterval. -/
theorem MinOn.retains_left (hm : M.MinOn Z A X) (hl : M.Laws) (hs : M.Separates Z A)
    (hu : M.MinOn S A S) (hz : Z ⊆ S) : X ⊆ S := by
  by_contra hn
  have hlt' : M.price X < M.price (X ∩ S) :=
    hm.lt_of_ssubset hs (subset_inter hm.lower hz)
      ⟨inter_subset_left, fun h => hn (h.trans inter_subset_right)⟩
  exact hlt'.not_ge (hl.meet_le (X := X) (Y := X) Subset.rfl
    (hu.le subset_union_right (union_subset hm.upper hu.upper)))

theorem FixedOpt.anchor (ho : M.FixedOpt L A (p ++ q)) (hp : M.Passage L S p)
    (hq : M.Passage S A q) (hb : M.Under (· < k) q) (hu : M.MinOn S A S)
    (hl : M.Laws) (hs : M.Separates L A) (hk : M.SeparateKeys L A) :
    ∃ Z X, M.Anchor L S A Z X k p := by
  obtain ⟨Z, a, b, rfl, ha, hbs, hlow, hstop⟩ := hp.low_suffix (· < k)
  obtain ⟨X, hm⟩ := M.exists_minOn (hbs.subset.trans hq.subset)
  have hxs := hm.retains_left hl (hs.restrict ha.subset Subset.rfl) hu hbs.subset
  have hm' := hm.restrict Subset.rfl hm.lower hxs hq.subset
  have optB := (ho.initialSegment hp hq).suffix ha hbs
  have hg := optB.visits hl (hs.restrict ha.subset hq.subset) hm'
  obtain ⟨c, d, rfl, hc, hd⟩ := hg
  have hu' := hxs.trans hq.subset
  have hax := ha.append hc
  refine ⟨Z, X, ⟨a, c ++ d, rfl, ha, hbs, hlow, hstop⟩,
    ⟨a ++ c, d, (List.append_assoc ..).symm, hax, hd, (under_append.mp hlow).2⟩, hm, hu, ⟨_, hq, hb⟩, ?_⟩
  rcases hstop with ⟨rfl, _⟩ | ⟨e, he, he', hhigh⟩
  · exact hm.to_self.reverse.fixed
  · have opt := ho.initialSegment hp hq
    rw [← List.append_assoc] at opt
    have opt' := (opt.initialSegment hax hd).reverse
    have hep : revStep e ∈ revPass (a ++ c) :=
      revStep_mem_revPass.mpr (List.mem_append_left _ he)
    have hmin : M.reverse.MinOn Xᶜ (revStep e).1 Xᶜ := by
      change M.reverse.MinOn Xᶜ e.2ᶜ Xᶜ
      rw [he']
      exact hm.to_self.reverse
    have hf := opt'.fixed_below_step hl.reverse (hs.restrict Subset.rfl hu').reverse
      (hk.restrict Subset.rfl hu').reverse hep hmin
    rw [reverse_key] at hf
    rintro ⟨U, hU, hr, hlt⟩
    exact hf ⟨U, hU, hr.weaken (fun _ hx => lt_of_lt_of_le hx (le_of_not_gt hhigh)), hlt⟩

end Planar.Sweep.Model
end

-- Planar.SweepExclude
section
/-!
# Exclusion at a peak

If a cheaper superset could be reached below the prescribed peak, first
project onto a minimum and then replay the continuation by union. Even
the steps of the replacement that were absent from the reference stay
strictly below the peak. The original high steps can only improve.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [DecidableEq α] [LinearOrder K] {M : Model α K}
  {S T U V W X Y Z L N A : Finset α} {p q r : List (Step α)} {e : Step α}
  {k : K}

/-- No passage from the anchor can reach a cheaper superset of the
specified position in the parent domain. -/
def Excludes (M : Model α K) (X W N : Finset α) (k : K) : Prop :=
  ∀ ⦃U⦄, W ⊆ U → U ⊆ N → M.Reaches (· < k) X U → M.price W ≤ M.price U

theorem Excludes.fixed (hx : M.Excludes X W N k) (hr : M.Reaches (· < k) X W) :
    M.Fixed (· < k) W N := by
  rintro ⟨U, hu, hr', hlt⟩
  exact hlt.not_ge (hx hr'.subset hu (hr.trans hr'))

variable [AddCommGroup K] [IsOrderedAddMonoid K]

/-- Every weakly decreasing projection of the high suffix which strictly
decreases the peak contradicts optimality. -/
theorem FixedOpt.no_replay (ho : M.FixedOpt X N (p ++ e :: q))
    (ht : M.Passage e.1 N (e :: q)) (hl : M.Laws) (hs : M.Separates X N)
    (hx : X ⊆ W) (hw : W ⊆ e.1) (hu : U ⊆ N) (hm : M.MinOn W U U)
    (hn : ¬ U ⊆ e.1) (hr : M.Reaches (· < M.key e) X (e.1 ∪ U)) : False := by
  have hp := ht.join hl U
  rw [union_eq_left.mpr hu] at hp
  obtain ⟨r, hr, hb⟩ := hr
  apply ho.best Subset.rfl rfl (hr.append hp)
  have he : e ∈ p ++ e :: q := List.mem_append_right _ (List.mem_cons_self ..)
  apply Better.of_drop (P := fun a => ¬ U ⊆ a.1) ⟨e, he, hn⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact .inr ⟨e, he, hn, hb _ ha⟩
  · obtain ⟨b, hb', _, rfl⟩ := mem_project.mp ha
    obtain ⟨h₁, h₂, _, _⟩ := ht.mem hb'
    have hmem : b ∈ p ++ e :: q := List.mem_append_right _ hb'
    by_cases h : U ⊆ b.1
    · left
      rw [union_eq_left.mpr h, union_eq_left.mpr (h.trans h₂.1)]
      exact ⟨hmem, fun h' => h' h⟩
    · exact .inr ⟨b, hmem, h,
        hm.join_lt hl (hs.restrict hx hu) (hw.trans h₁) h₂.1 h⟩

/-- Exclusion holds for any intermediate minimum with an affordable route
to the near gap. It need not be a gap of the unmodified reference. -/
theorem FixedOpt.exclusion (ho : M.FixedOpt X N (p ++ e :: q))
    (ht : M.Passage e.1 N (e :: q)) (hl : M.Laws) (hs : M.Separates X N)
    (hx : X ⊆ W) (hw : M.MinOn W e.1 W) (hr : M.Reaches (· < M.key e) W e.1) :
    M.Excludes X W N (M.key e) := by
  intro Z hwz hzn hz
  by_contra! hlt
  obtain ⟨U, hm⟩ := M.exists_minOn hwz
  have hn : ¬ U ⊆ e.1 := fun h =>
    (hm.le_right.trans_lt hlt).not_ge (hw.le hm.lower h)
  have h₁ := hz.meet hl (downward_lt _) hm.from_self (hx.trans hm.lower)
  have h₂ := hr.join hl (downward_lt _) hm.to_self
  exact ho.no_replay ht hl hs hx hw.upper (hm.upper.trans hzn) hm.to_self hn (h₁.trans h₂)

theorem Anchor.exclusion [Fintype α] (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hp : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hs : M.Separates L N)
    (hx : X ⊆ W) (hw : M.MinOn W e.1 W) (hr : M.Reaches (· < M.key e) W e.1) :
    M.Excludes X W N (M.key e) := by
  obtain ⟨a, b, rfl, ha, hb, _⟩ := ha.split
  rw [List.append_assoc a, List.append_assoc a] at ho
  have ho' : M.FixedOpt X N (b ++ q ++ e :: r) := ho.suffix ha ((hb.append hp).append ht)
  exact ho'.exclusion ht hl (hs.restrict ha.subset Subset.rfl) hx hw hr

end Planar.Sweep.Model
end

-- Planar.SweepShore
section
/-!
# Changing a fixed shore

Changing the label of the opposite shore defines the price ψ. Its
comparison bounds follow directly from the meet projection. A supported
child advance, in deletion coordinates, gives a ψ-minimum with a passage
back to the old shore under the child cap.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] {M : Model α K} {F : Model α R}
  {S T U V W X Y Z L N A O : Finset α} {p q r : List (Step α)} {e : Step α}
  {cap : K → Prop} {k : K}

def changeShore (M : Model α K) (O : Finset α) : Model α K where
  permit := M.permit
  step X Y := M.step (X ∪ O) (Y ∪ O)

theorem shore_inter (h : X ⊆ S) (hd : Disjoint S O) : (X ∪ O) ∩ S = X := by
  ext a
  constructor
  · intro ha
    obtain ⟨hu, hs⟩ := mem_inter.mp ha
    exact (mem_union.mp hu).resolve_right (fun ho => disjoint_left.mp hd hs ho)
  · exact fun ha => mem_inter.mpr ⟨mem_union_left _ ha, h ha⟩

theorem shore_union (h : X ⊆ S) : (X ∪ O) ∪ S = S ∪ O := by
  rw [union_right_comm, union_eq_right.mpr h]

theorem shore_on_interval (ho : O ⊆ X) (hx : X ⊆ S ∪ O) : X ∩ S ∪ O = X := by
  rw [inter_union_distrib_right, union_eq_left.mpr ho, inter_eq_left.mpr hx]

theorem Reaches.changeShore (hr : M.Reaches cap (W ∪ O) (S ∪ O))
    [LinearOrder K] [AddCommGroup K] (hl : M.Laws) (hw : W ⊆ S) (hd : Disjoint S O) :
    (M.changeShore O).Reaches cap W S := by
  obtain ⟨p, hp, hb⟩ := hr
  have hp' := hp.meet hl S
  rw [shore_inter hw hd, shore_inter Subset.rfl hd] at hp'
  refine ⟨_, hp'.transfer (fun _ h => h), ?_⟩
  intro e he
  obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
  obtain ⟨hx, hxy, hy, _⟩ := hp.mem ha
  have hx' := subset_union_right.trans hx
  unfold key Model.changeShore
  simp only [shore_on_interval hx' (hxy.1.trans hy), shore_on_interval (hx'.trans hxy.1) hy]
  exact hb _ ha

section
variable [Fintype α]

/-- The deletion coordinates, using the complement of the changed state. -/
def child (O W : Finset α) := (W ∪ O)ᶜ

theorem child_eq (hw : W ⊆ S) (hd : Disjoint S O) :
    child O W = child O S ∪ (S \ W) := by
  ext a
  by_cases ha : a ∈ S
  · have ho : a ∉ O := disjoint_left.mp hd ha
    simp [child, ha, ho]
  · have hn : a ∉ W := fun h => ha (hw h)
    simp [child, ha, hn]

theorem child_diff (hw : W ⊆ S) (hd : Disjoint S O) :
    child O W \ child O S = S \ W := by
  rw [child, child, rev_movement]
  ext a
  by_cases ha : a ∈ S
  · have ho : a ∉ O := disjoint_left.mp hd ha
    simp [ha, ho]
  · have hn : a ∉ W := fun h => ha (hw h)
    simp [ha, hn]

theorem child_inverse (hxs : X ⊆ S)
    (hu : child O S ⊆ U) (hu' : U ⊆ child O X) :
    ∃ W, X ⊆ W ∧ W ⊆ S ∧ U = child O W := by
  have h₁ : Uᶜ ⊆ S ∪ O := sub_of_sub_compl hu
  have h₂ : X ∪ O ⊆ Uᶜ := subset_compl_comm.mp hu'
  refine ⟨Uᶜ ∩ S, subset_inter (subset_union_left.trans h₂) hxs, inter_subset_right, ?_⟩
  rw [child, shore_on_interval (subset_union_right.trans h₂) h₁, compl_compl]

theorem child_unique (hw : W ⊆ S) (hx : X ⊆ S) (hd : Disjoint S O)
    (he : child O W = child O X) : W = X := by
  have h := congrArg (fun U : Finset α => Uᶜ ∩ S) he
  simpa only [child, compl_compl, shore_inter hw hd, shore_inter hx hd] using h

end

variable [LinearOrder K]

theorem MinOn.changeShore (hm : M.MinOn (W ∪ O) (S ∪ O) (W ∪ O)) (hw : W ⊆ S) :
    (M.changeShore O).MinOn W S W :=
  ⟨Subset.rfl, hw, fun _ hx hy => hm.le (union_subset_union_left hx) (union_subset_union_left hy)⟩

variable [AddCommGroup K]

def delta (M : Model α K) (O S : Finset α) : K :=
  M.price S - (M.changeShore O).price S

def reset (M : Model α K) (O S : Finset α) (k : K) : K := k - M.delta O S

/-- The two projection laws survive a change of fixed shore. -/
theorem Laws.changeShore (hl : M.Laws) (O : Finset α) : (M.changeShore O).Laws := by
  have hu (X Y : Finset α) : (X ∪ O) ∪ (Y ∪ O) = (X ∪ Y) ∪ O := by
    rw [← union_assoc, union_right_comm X O Y, union_assoc, union_idempotent]
  refine ⟨hl.hered, ?_, ?_⟩
  · intro X Y h Z
    have := hl.meet (union_subset_union_left (t := O) h) (Z ∪ O)
    simpa only [Model.changeShore, price, ← inter_union_distrib_right, hu] using this
  · intro X Y h Z
    have := hl.join (union_subset_union_left (t := O) h) (Z ∪ O)
    simpa only [Model.changeShore, price, ← inter_union_distrib_right, hu] using this

theorem Supported.child [Fintype α] (hu : M.Supported cap (child O S) U)
    (hs : M.StepSymmetric) (hl : M.Laws) (hxs : X ⊆ S) (hd : Disjoint S O)
    (hu' : U ⊆ child O X) :
    ∃ W, X ⊆ W ∧ W ⊆ S ∧ U = child O W ∧
      (M.changeShore O).MinOn W S W ∧ (M.changeShore O).Reaches cap W S := by
  obtain ⟨W, hx, hw, rfl⟩ := child_inverse hxs hu.1.subset hu'
  have hm := hs.states.minOn hu.2
  have hr := hs.reaches hu.1
  simp only [Model.child, compl_compl] at hm hr
  exact ⟨W, hx, hw, rfl, hm.changeShore hw, hr.changeShore hl hw hd⟩

theorem Laws.delta_add (hl : M.Laws) (hd : Disjoint S O) (h : X ⊆ Y) (hy : Y ⊆ S) :
    M.step X Y + (M.changeShore O).price S ≤ (M.changeShore O).step X Y + M.price S := by
  have hp := hl.meet (union_subset_union_left (t := O) h) S
  rw [shore_inter (h.trans hy) hd, shore_inter hy hd, shore_union hy] at hp
  exact hp

variable [IsOrderedAddMonoid K]

theorem Laws.step_delta (hl : M.Laws) (hd : Disjoint S O) (h : X ⊆ Y) (hy : Y ⊆ S) :
    M.step X Y - (M.changeShore O).step X Y ≤ M.delta O S := by
  rw [delta, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le, add_comm (M.price S)]
  exact hl.delta_add hd h hy

theorem Laws.delta_mono (hl : M.Laws) (hd : Disjoint S O) (h : X ⊆ Y) (hy : Y ⊆ S) :
    M.delta O X ≤ M.delta O Y :=
  hl.step_delta (hd.mono_left hy) Subset.rfl h

theorem Laws.allowance (hl : M.Laws) (hd : Disjoint S O) (hw : W ⊆ S) (k : K) :
    M.reset O S k - (M.changeShore O).price W ≤ k - M.price W := by
  rw [reset, sub_sub]
  exact sub_le_sub le_rfl (sub_le_iff_le_add.mp (hl.delta_mono hd hw Subset.rfl))

theorem Laws.restore_min (hl : M.Laws) (hd : Disjoint S O)
    (hm : (M.changeShore O).MinOn W S W) : M.MinOn W S W := by
  refine ⟨Subset.rfl, hm.upper, ?_⟩
  intro X hx hx'
  have hle := hl.delta_add (hd.mono_left hx') Subset.rfl hx
  rw [add_comm (_ : K) (M.price X)] at hle
  exact cancel_le hle (hm.le hx hx')

theorem Laws.restore_reaches (hl : M.Laws) (hd : Disjoint S O)
    (hr : (M.changeShore O).Reaches (· < M.reset O S k) W S) : M.Reaches (· < k) W S := by
  apply hr.transfer (F := M) (fun _ h => h)
  intro X Y _ hxy hy hb
  have hle := sub_le_iff_le_add.mp (hl.step_delta hd hxy.1 hy)
  rw [add_comm] at hle
  exact hle.trans_lt (lt_sub_iff_add_lt.mp hb)

omit [LinearOrder K] [IsOrderedAddMonoid K] in
theorem Symmetric.reset_eq [Fintype α] (hs : M.Symmetric) (O S : Finset α) (k : K) :
    M.reset O S k = k - M.price S + M.price (child O S) := by
  rw [reset, delta, child, hs, sub_sub_eq_add_sub]
  exact add_sub_right_comm _ _ _

end Planar.Sweep.Model
end

-- Planar.SweepClip
section
/-!
# Projection onto a prescribed set

Section 9 allows a comparison on the extra selections using a hypothetical
base. The initial passage need not reach this base. We keep the original
initialSegment, the first saving after projection, and a bound at every surviving
step, including a strict bound under the extra positivity condition.
-/

namespace Planar.Sweep.Model

open Finset

variable {α K : Type*} [LinearOrder K] [AddCommGroup K]
  {M A : Model α K} {S T X Y W F N : Finset α} {h : K}
  {p q : List (Step α)}

def relative (M : Model α K) (S : Finset α) (h k : K) : Prop :=
  k - M.price S < h

variable [DecidableEq α]

/-- The comparison is required just for transitions in the original domain.
Its own permission test may differ, provided the extra movements pass it. -/
structure Comparison (M A : Model α K) (S N F : Finset α) (h : K) : Prop where
  start : S ⊆ F
  zero : A.price ∅ = 0
  perm : ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ N → M.permit (Y \ X) →
    A.permit ((Y \ F) \ (X \ F))
  bound : ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ N →
    A.step (X \ F) (Y \ F) + M.price F ≤ M.step (X ∪ F) (Y ∪ F)
  fixed : A.Fixed (· < h) ∅ (N \ F)

/-- Keeping the initialSegment explicitly records where to stop and which original
steps were deleted or improved. -/
structure ClipPrefix (M A : Model α K) (S T F : Finset α) (h : K)
    (p : List (Step α)) : Prop where
  passage : M.Passage S T p
  saving : M.price (T ∩ F) < M.price S
  first : ∀ e ∈ p, M.price S ≤ M.price (e.1 ∩ F)
  extra : ∀ e ∈ p, A.Reaches (· < h) ∅ (e.2 \ F)
  cost : ∀ e ∈ p, M.step (e.1 ∩ F) (e.2 ∩ F) ≤ M.key e
  strict : ∀ e ∈ p, 0 < A.price (e.2 \ F) → M.step (e.1 ∩ F) (e.2 ∩ F) < M.key e

variable [IsOrderedAddMonoid K]

omit [DecidableEq α] in
theorem relative_downward : Downward (M.relative S h) :=
  fun _ _ hle ht => (sub_le_sub hle (le_refl (M.price S))).trans_lt ht

theorem Comparison.join (hc : Comparison M A S N F h) (hl : M.Laws)
    (hs : S ⊆ X) (hxy : X ⊆ Y) (hn : Y ⊆ N) :
    A.step (X \ F) (Y \ F) + M.price (X ∩ F) ≤ M.step X Y := by
  apply (add_le_add_iff_right (M.price F)).mp
  rw [add_right_comm]
  exact (add_le_add (hc.bound hs hxy hn) le_rfl).trans (hl.join hxy F)

theorem Comparison.meet (hc : Comparison M A S N F h) (hl : M.Laws)
    (hs : S ⊆ X) (hxy : X ⊆ Y) (hn : Y ⊆ N) :
    M.step (X ∩ F) (Y ∩ F) + A.price (Y \ F) ≤ M.step X Y := by
  apply (add_le_add_iff_right (M.price F)).mp
  rw [add_assoc]
  exact (add_le_add le_rfl (hc.bound (hs.trans hxy) Subset.rfl hn)).trans (hl.meet hxy F)

omit [IsOrderedAddMonoid K] in
theorem Comparison.nonneg (hc : Comparison M A S N F h)
    (hn : X ⊆ N) (hr : A.Reaches (· < h) ∅ (X \ F)) : 0 ≤ A.price (X \ F) := by
  by_contra! hlt
  apply hc.fixed
  refine ⟨_, ?_, hr, hc.zero.symm ▸ hlt⟩
  exact fun _ hx => mem_sdiff.mpr ⟨hn (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

theorem Comparison.advance (hc : Comparison M A S N F h) (hl : M.Laws)
    (hs : S ⊆ X) (hxy : X ⊆ Y) (hn : Y ⊆ N) (hp : M.permit (Y \ X))
    (hr : A.Reaches (· < h) ∅ (X \ F)) (hx : M.price S ≤ M.price (X ∩ F))
    (hb : M.relative S h (M.step X Y)) : A.Reaches (· < h) ∅ (Y \ F) := by
  apply hr.trans
  have hsub : X \ F ⊆ Y \ F :=
    fun _ ha => mem_sdiff.mpr ⟨hxy (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
  apply Reaches.one hsub
  intro _
  refine ⟨hc.perm hs hxy hn hp, ?_⟩
  have hle := (add_le_add le_rfl hx).trans (hc.join hl hs hxy hn)
  exact (le_sub_iff_add_le.mpr hle).trans_lt hb

/-- Stop just when the projected price first falls below the initial price.
The statement for an arbitrary suffix makes the comparison reachability
invariant explicit. -/
private theorem Comparison.clipFrom (hc : Comparison M A S N F h) (hl : M.Laws)
    (hp : M.Passage X T p) (hb : M.Under (M.relative S h) p)
    (hs : S ⊆ X) (hn : T ⊆ N) (ht : M.price T < M.price S)
    (hr : A.Reaches (· < h) ∅ (X \ F)) :
    ∃ W q r, p = q ++ r ∧ M.Passage X W q ∧ M.price (W ∩ F) < M.price S ∧
      (∀ e ∈ q, M.price S ≤ M.price (e.1 ∩ F)) ∧
      (∀ e ∈ q, A.Reaches (· < h) ∅ (e.2 \ F)) ∧
      (∀ e ∈ q, M.step (e.1 ∩ F) (e.2 ∩ F) + A.price (e.2 \ F) ≤ M.key e) := by
  induction hp with
  | nil x =>
    have hle := hc.meet hl hs Subset.rfl hn
    have hle' : M.price (x ∩ F) + 0 ≤ M.price x :=
      (add_le_add le_rfl (hc.nonneg hn hr)).trans hle
    rw [add_zero] at hle'
    exact ⟨x, [], [], rfl, .nil _, hle'.trans_lt ht, by simp⟩
  | @cons x y t l hxy hp hp' ih =>
    by_cases hx : M.price (x ∩ F) < M.price S
    · exact ⟨x, [], _, rfl, .nil _, hx, by simp⟩
    have hy := hp'.subset.trans hn
    obtain ⟨hb₀, hb'⟩ := under_cons.mp hb
    have hr' := hc.advance hl hs hxy.1 hy hp hr (le_of_not_gt hx) hb₀
    obtain ⟨w, q, r, hqr, hq, hw, hf, he, hk⟩ :=
      ih hb' (hs.trans hxy.1) hn ht hr'
    refine ⟨w, (x, y) :: q, r, by rw [hqr, List.cons_append],
      .cons hxy hp hq, hw, ?_, ?_, ?_⟩
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact le_of_not_gt hx
      · exact hf e he'
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hr'
      · exact he e he'
    · intro e he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hc.meet hl hs hxy.1 hy
      · exact hk e he'

theorem Comparison.clip (hc : Comparison M A S N F h) (hl : M.Laws)
    (hp : M.Passage S T p) (hb : M.Under (M.relative S h) p)
    (hn : T ⊆ N) (ht : M.price T < M.price S) :
    ∃ W q r, p = q ++ r ∧ ClipPrefix M A S W F h q := by
  have hr : A.Reaches (· < h) ∅ (S \ F) := by
    rw [sdiff_eq_empty_iff_subset.mpr hc.start]
    exact .refl _
  obtain ⟨w, q, r, hqr, hq, hw, hf, he, hk⟩ :=
    hc.clipFrom hl hp hb Subset.rfl hn ht hr
  have hw' : w ⊆ N := by
    rw [hqr] at hp
    obtain ⟨u, hu, hr⟩ := hp.split
    exact (hq.endpoint hu).symm ▸ hr.subset.trans hn
  refine ⟨w, q, r, hqr, hq, hw, hf, he, ?_, ?_⟩
  · intro e hmem
    have hnn := hc.nonneg ((hq.mem hmem).2.2.1.trans hw') (he e hmem)
    have hle := (add_le_add le_rfl hnn).trans (hk e hmem)
    rwa [add_zero] at hle
  · intro e hmem hpos
    have hlt := (add_lt_add_right hpos _).trans_le (hk e hmem)
    rwa [add_zero] at hlt

omit [IsOrderedAddMonoid K] in
theorem ClipPrefix.strict_of_changed (hp : ClipPrefix M A S W F h p)
    (ha : ∀ X, A.Reaches (· < h) ∅ X → X ≠ ∅ → 0 < A.price X)
    {e : Step α} (he : e ∈ p) (hc : ¬ e.2 ⊆ F) :
    M.step (e.1 ∩ F) (e.2 ∩ F) < M.key e :=
  hp.strict e he (ha _ (hp.extra e he) (fun hz => hc (sdiff_eq_empty_iff_subset.mp hz)))

theorem ClipPrefix.projected (hp : ClipPrefix M A S W F h p) (hl : M.Laws)
    (hs : S ⊆ F) (hb : M.Under (M.relative S h) p) :
    M.Passage S (W ∩ F) (project (· ∩ F) p) ∧
    M.Under (M.relative S h) (project (· ∩ F) p) := by
  have hq := hp.passage.meet hl F
  rw [inter_eq_left.mpr hs] at hq
  refine ⟨hq, ?_⟩
  intro e he
  obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
  exact relative_downward (hp.cost a ha) (hb a ha)

/-- Projection onto a prescribed set preserves a saving under the same cap. -/
theorem Gain.clip (hg : M.Gain (M.relative S h) S N) (hl : M.Laws)
    (hc : Comparison M A S N F h) : M.Gain (M.relative S h) S (N ∩ F) := by
  obtain ⟨T, ht, ⟨p, hp, hb⟩, hlt⟩ := hg
  obtain ⟨W, q, r, rfl, hw⟩ := hc.clip hl hp hb ht hlt
  obtain ⟨U, hq, hr⟩ := hp.split
  have hn := hr.subset.trans ht
  rw [← hw.passage.endpoint hq] at hn
  exact ⟨W ∩ F, inter_subset_inter_right hn,
    ⟨_, hw.projected hl hc.start (under_append.mp hb).1⟩, hw.saving⟩

section ActualBase

/-- At the hypothetical base the extra movements use the same test, and
all prices are measured relative to that base. -/
def extraModel (M : Model α K) (F : Finset α) : Model α K where
  permit := M.permit
  step X Y := M.step (X ∪ F) (Y ∪ F) - M.price F

omit [IsOrderedAddMonoid K] [LinearOrder K] in
@[simp] theorem extraModel_price_empty : (M.extraModel F).price ∅ = 0 := by
  simp [price, extraModel]

omit [IsOrderedAddMonoid K] in
theorem Reaches.liftExtras (hr : (M.extraModel F).Reaches (· < h) X Y)
    (hl : M.Laws) : M.Reaches (M.relative F h) (X ∪ F) (Y ∪ F) := by
  obtain ⟨p, hp, hb⟩ := hr
  induction hp with
  | nil => exact .refl _
  | @cons x y t l hxy hp hp' ih =>
    obtain ⟨hb₀, hb'⟩ := under_cons.mp hb
    exact (Reaches.one (union_subset_union_left hxy.1)
      (fun _ => ⟨hl.hered (join_move_subset x y F) hp, hb₀⟩)).trans (ih hb')

theorem Fixed.comparison (hf : M.Fixed (M.relative F h) F (N ∪ F))
    (hl : M.Laws) (hs : S ⊆ F) : Comparison M (M.extraModel F) S N F h := by
  refine ⟨hs, extraModel_price_empty, ?_, ?_, ?_⟩
  · intro X Y _ _ _ hp
    exact hl.hered (diff_move_subset X Y F) hp
  · intro X Y _ _ _
    simp only [extraModel, sdiff_union_self_eq_union, sub_add_cancel, le_refl]
  · rintro ⟨X, hx, hr, hlt⟩
    have hr' := hr.liftExtras hl
    rw [empty_union] at hr'
    rw [extraModel_price_empty] at hlt
    exact hf ⟨_, union_subset_union_left (hx.trans sdiff_subset), hr', sub_neg.mp hlt⟩

theorem Gain.clip_fixed (hg : M.Gain (M.relative S h) S N) (hl : M.Laws)
    (hs : S ⊆ F) (hf : M.Fixed (M.relative F h) F (N ∪ F)) :
    M.Gain (M.relative S h) S (N ∩ F) :=
  hg.clip hl (hf.comparison hl hs)

omit [IsOrderedAddMonoid K] [AddCommGroup K] in
theorem Fixed.restrict {cap : K → Prop} (hf : M.Fixed cap S N) (ht : T ⊆ N) :
    M.Fixed cap S T := by
  rintro ⟨X, hx, hr, hs⟩
  exact hf ⟨X, hx.trans ht, hr, hs⟩

omit [IsOrderedAddMonoid K] in
theorem Fixed.lower {h' : K} (hf : M.Fixed (M.relative S h) S N) (hh : h' ≤ h) :
    M.Fixed (M.relative S h') S N := by
  rintro ⟨X, hx, hr, hs⟩
  exact hf ⟨X, hx, hr.weaken (fun _ hk => lt_of_lt_of_le hk hh), hs⟩

/-- Enlargement of the exterior in addition coordinates. Pressure on
`V \ D` means fixedness of `D` against additions in `V`. The hypotheses
at `W` and `V \ X` are the two directions of local fixedness. -/
theorem Fixed.enlarge {V D : Finset α} (hd : M.Fixed (M.relative D h) D V)
    (hl : M.Laws) (hdv : D ⊆ V) (hwv : W ⊆ V) (hdw : W \ X ⊆ D)
    (hw : M.Fixed (M.relative W h) W (D ∪ W))
    (hx : M.Fixed (M.relative (V \ X) h) (V \ X) ((D ∩ W) ∪ (V \ X))) :
    M.Fixed (M.relative (W \ X) h) (W \ X) V := by
  intro hg
  have hd' := hg.clip_fixed hl hdw (F := D) (by rwa [union_eq_left.mpr hdv])
  rw [inter_eq_right.mpr hdv] at hd'
  have hw' := hd'.clip_fixed hl sdiff_subset hw
  have hsub : W \ X ⊆ V \ X :=
    fun _ ha => mem_sdiff.mpr ⟨hwv (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩
  obtain ⟨T, ht, hr, hlt⟩ := hw'.clip_fixed hl hsub hx
  have htw : T ⊆ W \ X := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_inter.mp (ht ha)
    exact mem_sdiff.mpr ⟨(mem_inter.mp h₁).2, (mem_sdiff.mp h₂).2⟩
  exact hlt.ne (congrArg M.price (htw.antisymm hr.subset))

end ActualBase

end Planar.Sweep.Model
end

-- Planar.SweepEarlier
section
/-!
# Passages to an auxiliary minimum

A child advance can be inserted into a parent reference, with both its
endpoints fixed in the required directions. The proofs use the signed
model for strict key comparisons and the refined model for the additive
allowances.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [LinearOrder K] [LinearOrder R]
  {M G : Model α K} {F : Model α R} {π : K → R}
  {S T U V W X Y Z L N A O : Finset α} {p q r : List (Step α)} {e : Step α}
  {k : K}

theorem Refines.strict_cap (h : M.Refines F π) (hr : F.Reaches (· < π k) S T) :
    M.Reaches (· < k) S T := by
  refine hr.transfer (fun _ => (h.permit _).mpr) ?_
  intro X Y _ hxy _ hb
  by_contra! hge
  exact hb.not_ge ((h.step hxy.1) ▸ h.mono hge)

theorem Refines.fixed_cap (h : M.Refines F π) (hf : M.Fixed (· < k) S N) :
    F.Fixed (· < π k) S N := by
  rintro ⟨U, hu, hr, hlt⟩
  exact hf ⟨_, hu, h.strict_cap hr, h.lt hlt⟩

/-- The progress in the parent and the two exclusions obtained at a child
minimum. The old shore need not be the same as the anchor. -/
structure Earlier (M : Model α K) (X W S A N : Finset α) (k : K) : Prop where
  before : M.Reaches (· < k) X W
  middle : M.Reaches (· < k) W S
  after : M.Reaches (· < k) S A
  min : M.MinOn W A W
  at_min : M.Excludes X W N k
  at_shore : M.Excludes X S N k

theorem Earlier.fixed (hw : M.Earlier X W S A N k) : M.Fixed (· < k) W N :=
  hw.at_min.fixed hw.before

variable [AddCommGroup K] [IsOrderedAddMonoid K]
  [AddCommGroup R] [IsOrderedAddMonoid R]

section
variable [Fintype α]

theorem Anchor.earlier (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (h : M.Refines F π)
    (hd : Disjoint S O) (hx : X ⊆ W)
    (hm : (F.changeShore O).MinOn W S W)
    (hr : (F.changeShore O).Reaches (· < F.reset O S (π (M.key e))) W S) :
    M.Earlier X W S e.1 N (M.key e) ∧
      F.reset O S (π (M.key e)) - (F.changeShore O).price W ≤ π (M.key e) - F.price W ∧
      π (M.key e) - F.price W ≤ π (M.key e) - F.price X := by
  have hw := hf.restore_min hd hm
  have hs' := hs.restrict (ha.subsets.1.trans hx) (hq.subset.trans ht.subset)
  have hw' := (h.minOn_iff hf hs').mpr hw
  have hwA := hw'.compose_left hl ha.shore
  have hr' := h.strict_cap (hf.restore_reaches hd hr)
  have hXW := ha.reaches.meet hl (downward_lt _) hw' hx
  have hl' := h.separates hs
  have h₁ := ha.exclusion ho hq ht hl hl' hx hwA (hr'.trans ha.near)
  have h₂ := ha.exclusion ho hq ht hl hl' ha.subsets.2.1 ha.shore ha.near
  have hle := h.le (ha.min.from_self.le hx hwA.upper)
  exact ⟨⟨hXW, hr', ha.near, hwA, h₁, h₂⟩, hf.allowance hd hm.upper _, sub_le_sub le_rfl hle⟩

theorem Anchor.child_earlier (ha : M.Anchor L S e.1 Z X (M.key e) p)
    (ho : M.FixedOpt L N (p ++ q ++ e :: r))
    (hq : M.Passage S e.1 q) (ht : M.Passage e.1 N (e :: r))
    (hl : M.Laws) (hf : F.Laws) (hs : F.Separates L N) (h : M.Refines F π)
    (hsym : F.StepSymmetric) (hd : Disjoint S O)
    (hu : F.Supported (· < F.reset O S (π (M.key e))) (child O S) U)
    (hu' : U ⊆ child O X) :
    ∃ W, X ⊆ W ∧ W ⊆ S ∧ U = child O W ∧ M.Earlier X W S e.1 N (M.key e) ∧
      F.reset O S (π (M.key e)) - F.price U ≤ π (M.key e) - F.price W ∧
      π (M.key e) - F.price W ≤ π (M.key e) - F.price X := by
  obtain ⟨W, hx, hw, rfl, hm, hr⟩ := hu.child hsym hf ha.subsets.2.1 hd hu'
  refine ⟨W, hx, hw, rfl, ?_⟩
  rw [child, hsym.states]
  exact ha.earlier ho hq ht hl hf hs h hd hx hm hr

end

/-- Peak bound for an auxiliary price such as the held price. The
domination and equality assumptions are used only inside the parent. -/
theorem Earlier.peak_bound (hw : M.Earlier X W S A N k) (hs : S ⊆ N)
    (hl : G.Laws) (hp : ∀ B, G.permit B → M.permit B)
    (hdom : ∀ ⦃U V⦄, W ⊆ U → U ⊆ V → V ⊆ N → M.step U V ≤ G.step U V)
    (heq : ∀ ⦃T⦄, S ⊆ T → T ⊆ N → G.price T = M.price T)
    (hm : G.MinOn W S W) (hr : G.Reaches (· < k) W S) :
    G.Fixed (· < k) W N := by
  rintro ⟨U, hu, hg, hlt⟩
  have hreplay : G.Reaches (· < k) U (S ∪ U) := by
    obtain ⟨p, hp', hb⟩ := hr
    have hq := hp'.join hl U
    rw [union_eq_right.mpr hg.subset] at hq
    refine ⟨_, hq, ?_⟩
    intro e he
    obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
    obtain ⟨hx, hxy, hy, _⟩ := hp'.mem ha
    have hle := hm.le (subset_inter hx hg.subset) (inter_subset_left.trans (hxy.1.trans hy))
    exact (hl.join_lt hxy.1 (hlt.trans_le hle)).trans (hb a ha)
  have hsu := union_subset hs hu
  have hreach : M.Reaches (· < k) W (S ∪ U) :=
    (hg.trans hreplay).transfer hp
      (fun _ _ h₁ h₂ h₃ h₄ => (hdom h₁ h₂.1 (h₃.trans hsu)).trans_lt h₄)
  have hle := hw.at_shore subset_union_left hsu (hw.before.trans hreach)
  rw [← heq Subset.rfl hs, ← heq subset_union_left hsu] at hle
  have hlt' := hlt.trans_le (hm.le (subset_inter hm.upper hg.subset) inter_subset_left)
  exact (hl.join_lt (X := S) (Y := S) Subset.rfl hlt').not_ge hle

end Planar.Sweep.Model
end

-- Planar.SweepInsert
section
/-!
# Insertion of exterior additions

If an auxiliary price charges the additions at a smaller base by no more
than their original relative prices, fixedness there rules out such a
gain at the original base.
-/

namespace Planar.Sweep.Model

open Finset

variable {α R K : Type*} [DecidableEq α] [LinearOrder K]
  [AddCommGroup K] [IsOrderedAddMonoid K]
  {M G : Model α K} {S T U V W X Y Z L N A O D E : Finset α} {k : K}

omit [LinearOrder K] [AddCommGroup K] [IsOrderedAddMonoid K] in
theorem changes_monotone (W S : Finset α) (h : X ⊆ Y) :
    X \ S ∪ W ⊆ Y \ S ∪ W :=
  union_subset_union_left (fun _ hx => mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)

theorem Fixed.insert (hf : G.Fixed (· < k) W N) (hl : M.Laws)
    (hp : ∀ B, M.permit B → G.permit B) (hw : W ⊆ S) (hs : S ⊆ N)
    (hd : D ⊆ N)
    (hcost : ∀ ⦃X Y⦄, S ⊆ X → X ⊆ Y → Y ⊆ D ∪ S →
      G.step (X \ S ∪ W) (Y \ S ∪ W) - G.price W ≤ M.step X Y - M.price S) :
    M.Fixed (M.relative S (k - G.price W)) S (D ∪ S) := by
  rintro ⟨T, ht, ⟨p, hpass, hb⟩, hlt⟩
  have hq := hpass.projected hl (f := fun X => X \ S ∪ W)
    (fun _ _ h => changes_monotone W S h)
    (fun X Y => (join_move_subset _ _ _).trans (diff_move_subset X Y S))
  rw [sdiff_eq_empty_iff_subset.mpr (Subset.rfl (s := S)), empty_union] at hq
  have htn := ht.trans (union_subset hd hs)
  have hu : T \ S ∪ W ⊆ N := union_subset (sdiff_subset.trans htn) (hw.trans hs)
  apply hf
  refine ⟨_, hu, ⟨_, hq.transfer hp, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨a, ha, _, rfl⟩ := mem_project.mp he
    obtain ⟨hx, hxy, hy, _⟩ := hpass.mem ha
    have hlt' := (hcost hx hxy.1 (hy.trans ht)).trans_lt (hb a ha)
    exact (sub_lt_sub_iff_right (G.price W)).mp hlt'
  · exact sub_neg.mp ((hcost hpass.subset Subset.rfl ht).trans_lt (sub_neg.mpr hlt))

/-- The increment identity only has to be proved for the added sites. -/
theorem Fixed.insert_identity (hf : G.Fixed (· < k) W N) (hl : M.Laws)
    (hp : ∀ B, M.permit B → G.permit B) (hw : W ⊆ S) (hs : S ⊆ N) (hd : D ⊆ N)
    (hcost : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ D →
      G.step (X ∪ W) (Y ∪ W) - G.price W = M.step (X ∪ S) (Y ∪ S) - M.price S) :
    M.Fixed (M.relative S (k - G.price W)) S (D ∪ S) := by
  apply hf.insert hl hp hw hs hd
  intro X Y hx hxy hy
  have hsub : X \ S ⊆ Y \ S :=
    fun _ h => mem_sdiff.mpr ⟨hxy (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hd' : Y \ S ⊆ D := by
    intro a ha
    obtain ⟨hay, han⟩ := mem_sdiff.mp ha
    exact (mem_union.mp (hy hay)).resolve_right han
  rw [hcost hsub hd', sdiff_union_of_subset hx, sdiff_union_of_subset (hx.trans hxy)]

/-- Corollary of the peak bound in the original refined price. -/
theorem Earlier.insert_identity [LinearOrder R] [AddCommGroup R] [IsOrderedAddMonoid R]
    {F H : Model α R} {π : K → R}
    (he : M.Earlier X W S A N k) (hs : S ⊆ N) (hd : D ⊆ N)
    (hl : G.Laws) (hp : ∀ B, G.permit B → M.permit B)
    (hdom : ∀ ⦃U V⦄, W ⊆ U → U ⊆ V → V ⊆ N → M.step U V ≤ G.step U V)
    (heq : ∀ ⦃T⦄, S ⊆ T → T ⊆ N → G.price T = M.price T)
    (hm : G.MinOn W S W) (hr : G.Reaches (· < k) W S)
    (hf : F.Laws) (hπ : G.Refines H π) (hp' : ∀ B, F.permit B → H.permit B)
    (hcost : ∀ ⦃Y Z⦄, Y ⊆ Z → Z ⊆ D →
      H.step (Y ∪ W) (Z ∪ W) - H.price W = F.step (Y ∪ S) (Z ∪ S) - F.price S) :
    F.Fixed (F.relative S (π k - H.price W)) S (D ∪ S) := by
  have hg := he.peak_bound hs hl hp hdom heq hm hr
  exact (hπ.fixed_cap hg).insert_identity hf hp' he.middle.subset hs hd hcost

end Planar.Sweep.Model
end

-- Planar.SweepHeldPrice
section
/-!
# Weighted held prices

The same linear evaluation is used for the integer objective and the
edge-code digits. It transports the per-demand projection inequalities
and the three change-of-shore identities, including stationary pairs.
-/

namespace Planar.Sweep.Held

open Finset Demand

variable {α : Type*} [DecidableEq α] {X Y S O D A B C W U V : Finset α}
  {ds : Charges α} {es : Edges α} {p : Finset α → Prop}
  {f g f' g' : Finset α → ℤ}

def weight (ds : Charges α) (f : Finset α → ℤ) : ℤ :=
  (ds.map fun d => (d.2 : ℤ) * f d.1).sum

def ordinary (es : Edges α) (f : Finset α → ℤ) : ℤ :=
  place 16 es (fun e => f {e.1,e.2})

def eval (ds : Charges α) (es : Edges α) (f : Finset α → ℤ) : Refined :=
  toLex (weight ds f, ordinary es f)

omit [DecidableEq α] in
theorem weight_add (ds : Charges α) (f g : Finset α → ℤ) :
    weight ds (fun d => f d + g d) = weight ds f + weight ds g := by
  induction ds with
  | nil => simp [weight]
  | cons d ds ih =>
    simp only [weight, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    omega

omit [DecidableEq α] in
theorem weight_le (ds : Charges α) (h : ∀ D, f D ≤ g D) : weight ds f ≤ weight ds g := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (Int.natCast_nonneg d.2)) ih

theorem eval_add (ds : Charges α) (es : Edges α) (f g : Finset α → ℤ) :
    eval ds es (fun d => f d + g d) = eval ds es f + eval ds es g := by
  have he : ordinary es (fun d => f d + g d) = ordinary es f + ordinary es g :=
    place_add _ _ _ _
  rw [eval, weight_add, he]
  rfl

theorem eval_le (ds : Charges α) (es : Edges α) (h : ∀ D, f D ≤ g D) :
    eval ds es f ≤ eval ds es g :=
  lex_le (weight_le ds h) (place_le (l := es) (r := 16) (by decide)
    (fun e _ => h {e.1,e.2}))

theorem eval_pair (ds : Charges α) (es : Edges α) (h : ∀ D, f D + g D ≤ f' D + g' D) :
    eval ds es f + eval ds es g ≤ eval ds es f' + eval ds es g' := by
  rw [← eval_add, ← eval_add]
  exact eval_le _ _ h

theorem eval_pair_eq (ds : Charges α) (es : Edges α)
    (h : ∀ D, f D + g D = f' D + g' D) :
    eval ds es f + eval ds es g = eval ds es f' + eval ds es g' :=
  le_antisymm (eval_pair ds es (fun D => (h D).le)) (eval_pair ds es (fun D => (h D).ge))

def model (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (S O : Finset α) : Model α Refined where
  permit := p
  step X Y := eval ds es (fun D => heldFee S O D X Y)

theorem refined_eval (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (X Y : Finset α) :
    (refined ds es p).step X Y = eval ds es (fun D => fee D X Y) :=
  rfl

theorem model_laws [Fintype α] (ds : Charges α) (es : Edges α)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (S O : Finset α) : (model ds es p S O).Laws := by
  refine ⟨hp, ?_, ?_⟩
  · intro X Y h Z
    exact eval_pair ds es (f := fun D => heldFee S O D (X ∩ Z) (Y ∩ Z))
      (g := fun D => heldFee S O D (Y ∪ Z) (Y ∪ Z))
      (f' := fun D => heldFee S O D X Y) (g' := fun D => heldFee S O D Z Z)
      (fun D => held_meet S O D h Z)
  · intro X Y h Z
    exact eval_pair ds es (f := fun D => heldFee S O D (X ∪ Z) (Y ∪ Z))
      (g := fun D => heldFee S O D (X ∩ Z) (X ∩ Z))
      (f' := fun D => heldFee S O D X Y) (g' := fun D => heldFee S O D Z Z)
      (fun D => held_join S O D h Z)

theorem model_dom (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (S O : Finset α) (h : X ⊆ Y) :
    (refined ds es p).step X Y ≤ (model ds es p S O).step X Y :=
  eval_le ds es (f := fun D => fee D X Y) (g := fun D => heldFee S O D X Y)
    (fun D => held_dominates S O D h)

theorem model_left (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hd : Disjoint S O) (hxy : X ⊆ Y) (hy : Y ⊆ S) :
    (model ds es p S O).step X Y + ((refined ds es p).changeShore O).price S =
      (refined ds es p).price S + ((refined ds es p).changeShore O).step X Y :=
  eval_pair_eq ds es (f := fun D => heldFee S O D X Y)
    (g := fun D => fee D (S ∪ O) (S ∪ O)) (f' := fun D => fee D S S)
    (g' := fun D => fee D (X ∪ O) (Y ∪ O)) (fun D => held_left D hd hxy hy)

theorem model_right (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (O : Finset α) (hs : S ⊆ X) (hxy : X ⊆ Y) :
    (model ds es p S O).step X Y = (refined ds es p).step X Y :=
  congrArg (eval ds es) (funext (fun D => held_right O D hs hxy))

theorem model_insert (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hd : Disjoint S O) (hw : W ⊆ S) (hab : A ⊆ B) (hb : B ⊆ O) :
    (model ds es p S O).step (A ∪ W) (B ∪ W) - (model ds es p S O).price W =
      (refined ds es p).step (A ∪ S) (B ∪ S) - (refined ds es p).price S := by
  rw [sub_eq_sub_iff_add_eq_add]
  exact eval_pair_eq ds es (f := fun D => heldFee S O D (A ∪ W) (B ∪ W))
    (g := fun D => fee D S S) (f' := fun D => fee D (A ∪ S) (B ∪ S))
    (g' := fun D => heldFee S O D W W) (fun D => held_insert D hd hw hab hb)

end Planar.Sweep.Held
end

-- Planar.TreeLocalFull
section
/-!
# Full comparison charges

The full comparison price agrees with the held price while the far
shore is entirely future. Unlike the held price it also treats the
opposite shore symmetrically after reversal.
-/

namespace Planar.Sweep.Full
open Finset Demand Held

variable {α : Type*} [DecidableEq α] {X Y U T D : Finset α}

def hit (D X : Finset α) : ℤ := bit (¬ Disjoint D X)

lemma hit_zero (h : Disjoint D X) : hit D X = 0 := by simp [hit,bit,h]

lemma hit_one (h : ¬ Disjoint D X) : hit D X = 1 := by simp [hit,bit,h]

lemma hit_mono (D : Finset α) (h : X ⊆ Y) : hit D X ≤ hit D Y :=
  bit_mono (fun hn hd => hn (hd.mono_right h))

lemma hit_submod (D X Y : Finset α) :
    hit D (X ∩ Y) + hit D (X ∪ Y) ≤ hit D X + hit D Y := by
  apply bit_pair
  · intro hn
    exact .inl (fun h => hn (h.mono_right inter_subset_left))
  · intro hn
    rwa [disjoint_union_right,not_and_or] at hn
  · exact fun hn _ => ⟨fun h => hn (h.mono_right inter_subset_left),
      fun h => hn (h.mono_right inter_subset_right)⟩

lemma hit_miss [Fintype α] (D X : Finset α) : hit D Xᶜ = miss D X := by
  apply bit_eq.mpr
  apply not_congr
  constructor
  · intro h a ha
    by_contra hn
    exact disjoint_left.mp h ha (mem_compl.mpr hn)
  · exact fun h => disjoint_left.mpr (fun _ hx hh => (mem_compl.mp hh) (h hx))

lemma miss_hit [Fintype α] (D X : Finset α) : miss D Xᶜ = hit D X := by
  rw [← hit_miss,compl_compl]

def fullFee (U T D X Y : Finset α) : ℤ :=
  if Disjoint D U ∨ Disjoint D T then fee D X Y
  else if D ⊆ U ∪ T then 1 + miss (D ∩ U) X + hit (D ∩ T) Y
  else 1

lemma full_meet (U T D : Finset α) (h : X ⊆ Y) (Z : Finset α) :
    fullFee U T D (X ∩ Z) (Y ∩ Z) + fullFee U T D (Y ∪ Z) (Y ∪ Z) ≤
      fullFee U T D X Y + fullFee U T D Z Z := by
  unfold fullFee
  split
  · exact fee_meet D h Z
  split
  · have := miss_meet (D ∩ U) h Z
    have := hit_submod (D ∩ T) Y Z
    omega
  · exact le_rfl

lemma full_join [Fintype α] (U T D : Finset α) (h : X ⊆ Y) (Z : Finset α) :
    fullFee U T D (X ∪ Z) (Y ∪ Z) + fullFee U T D (X ∩ Z) (X ∩ Z) ≤
      fullFee U T D X Y + fullFee U T D Z Z := by
  unfold fullFee
  split
  · exact fee_join D h Z
  split
  · have := miss_join (D ∩ U) X Z
    have := hit_submod (D ∩ T) Y Z
    have := hit_mono (D ∩ T) (show X ∩ Z ⊆ Y ∩ Z from inter_subset_inter_right h)
    omega
  · exact le_rfl

lemma dominates (U T D X Y : Finset α) : heldFee U T D X Y ≤ fullFee U T D X Y := by
  unfold heldFee fullFee
  split
  · exact le_rfl
  split
  · have hm : miss (D ∩ T) X ≤ 1 := (bit_bounds _).2
    have hh : 0 ≤ hit (D ∩ T) Y := (bit_bounds _).1
    omega
  · exact (bit_bounds _).2

lemma reverse [Fintype α] (U T D X Y : Finset α) :
    fullFee T U D Yᶜ Xᶜ = fullFee U T D X Y := by
  rw [fullFee,union_comm T U,fullFee]
  by_cases hh : Disjoint D T ∨ Disjoint D U
  · rw [if_pos hh,if_pos (or_comm.mp hh)]
    exact fee_reverse _ _ _
  rw [if_neg hh,if_neg (mt or_comm.mp hh)]
  split
  · rw [hit_miss,miss_hit]
    omega
  · rfl

lemma future (U D : Finset α) (h : X ⊆ Y) (hy : Disjoint Y T) :
    fullFee U T D X Y = heldFee U T D X Y := by
  unfold fullFee heldFee
  split
  · exact rfl
  next hn =>
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp (not_or.mp hn).2
    have hx' : x ∉ X := fun he => disjoint_left.mp hy (h he) ht
    split
    · have h₁ : ¬ D ∩ T ⊆ X := fun h => hx' (h (mem_inter.mpr ⟨hx,ht⟩))
      rw [miss_one h₁,hit_zero (hy.symm.mono_left inter_subset_right)]
      omega
    · exact (miss_one (fun hd : D ⊆ X => hx' (hd hx))).symm

end Planar.Sweep.Full
end

-- Planar.TreeLocalModel
section
/-!
# Weighted full comparison model and the three interval identities
-/

namespace Planar.Sweep.Full
open Finset Demand

variable {α : Type*} [DecidableEq α] {X Y U T D : Finset α}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop}

def model (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (U T : Finset α) : Model α Refined where
  permit := p
  step X Y := Held.eval ds es (fun D => fullFee U T D X Y)

theorem model_laws [Fintype α] (ds : Charges α) (es : Edges α)
    (hp : ∀ ⦃B C⦄, B ⊆ C → p C → p B) (U T : Finset α) : (model ds es p U T).Laws := by
  refine ⟨hp,?_,?_⟩
  · intro X Y h Z
    exact Held.eval_pair ds es (f := fun D => fullFee U T D (X ∩ Z) (Y ∩ Z))
      (g := fun D => fullFee U T D (Y ∪ Z) (Y ∪ Z))
      (f' := fun D => fullFee U T D X Y) (g' := fun D => fullFee U T D Z Z)
      (fun D => full_meet U T D h Z)
  · intro X Y h Z
    exact Held.eval_pair ds es (f := fun D => fullFee U T D (X ∪ Z) (Y ∪ Z))
      (g := fun D => fullFee U T D (X ∩ Z) (X ∩ Z))
      (f' := fun D => fullFee U T D X Y) (g' := fun D => fullFee U T D Z Z)
      (fun D => full_join U T D h Z)

theorem model_dom (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (U T X Y : Finset α) :
    (Held.model ds es p U T).step X Y ≤ (model ds es p U T).step X Y :=
  Held.eval_le ds es (f := fun D => Held.heldFee U T D X Y)
    (g := fun D => fullFee U T D X Y) (fun D => dominates U T D X Y)

theorem model_future (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (U : Finset α) (h : X ⊆ Y) (hy : Disjoint Y T) :
    (model ds es p U T).step X Y = (Held.model ds es p U T).step X Y :=
  congrArg (Held.eval ds es) (funext (fun D => future U D h hy))

theorem model_left (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hd : Disjoint U T) (h : X ⊆ Y) (hy : Y ⊆ U) :
    (model ds es p U T).step X Y + (refined ds es p).price (U ∪ T) =
      (refined ds es p).price U + (refined ds es p).step (X ∪ T) (Y ∪ T) := by
  rw [model_future ds es p U h (hd.mono_left hy)]
  exact Held.model_left ds es p hd h hy

theorem model_center (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hx : U ⊆ X) (h : X ⊆ Y) (hy : Disjoint Y T) :
    (model ds es p U T).step X Y = (refined ds es p).step X Y := by
  rw [model_future ds es p U h hy]
  exact Held.model_right ds es p T hx h

theorem model_reverse [Fintype α] (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (U T X Y : Finset α) :
    (model ds es p T U).step Yᶜ Xᶜ = (model ds es p U T).step X Y :=
  congrArg (Held.eval ds es) (funext (fun D => reverse U T D X Y))

theorem model_right [Fintype α] (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (hd : Disjoint U T) (h : X ⊆ Y) (hy : Y ⊆ T) :
    (model ds es p U T).step Yᶜ Xᶜ + (refined ds es p).price (T ∪ U) =
      (refined ds es p).price T + (refined ds es p).step (X ∪ U) (Y ∪ U) := by
  rw [model_reverse]
  exact model_left ds es p hd.symm h hy

end Planar.Sweep.Full
end

-- Planar.TreeLocalSeparation
section
/-!
# Separation for held and full comparison prices

A crossing ordinary edge can contribute two units in a held state or
three in a full state. The radix leaves room for these digits. A
single endpoint change always changes the corresponding digit.
-/

namespace Planar.Sweep.Local

open Finset Demand
variable {α : Type*} [DecidableEq α] {X Y U T L N : Finset α}
    {ds : Charges α} {es : Edges α} {p : Finset α → Prop} {a b : α}

def proofFee (full : Bool) (U T D X Y : Finset α) :=
  if full then Full.fullFee U T D X Y else Held.heldFee U T D X Y

def proofModel (full : Bool) (ds : Charges α) (es : Edges α) (p : Finset α → Prop)
    (U T : Finset α) : Model α Refined where
  permit := p
  step X Y := Held.eval ds es (fun D => proofFee full U T D X Y)

lemma proofFee_bound (full : Bool) (U T D X Y : Finset α) :
    0 ≤ proofFee full U T D X Y ∧ proofFee full U T D X Y ≤ 3 := by
  have hm (B : Finset α) : 0 ≤ Held.miss B X ∧ Held.miss B X ≤ 1 := bit_bounds _
  have hh : 0 ≤ Full.hit (D ∩ T) Y ∧ Full.hit (D ∩ T) Y ≤ 1 := bit_bounds _
  have hf : 0 ≤ fee D X Y ∧ fee D X Y ≤ 1 := bit_bounds _
  have := hm D
  have := hm (D ∩ U)
  have := hm (D ∩ T)
  unfold proofFee Full.fullFee Held.heldFee
  split_ifs <;> omega

private lemma crossing_pair (hd : Disjoint U T) (ha : a ∈ U) (hb : b ∈ T) :
    ¬ (Disjoint {a,b} U ∨ Disjoint {a,b} T) ∧ {a,b} ⊆ U ∪ T ∧
      ({a,b} : Finset α) ∩ U = {a} ∧ ({a,b} : Finset α) ∩ T = {b} := by
  have h₁ := disjoint_left.mp hd ha
  have h₂ := disjoint_left.mp hd.symm hb
  refine ⟨not_or.mpr ⟨fun h => disjoint_left.mp h (mem_insert_self ..) ha,
    fun h => disjoint_left.mp h (mem_insert_of_mem (mem_singleton_self _)) hb⟩,
    ?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ ha
    · rw [mem_singleton.mp hx]; exact mem_union_right _ hb
  · ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | rfl,h⟩
      · rfl
      · exact (h₂ h).elim
    · rintro rfl; exact ⟨.inl rfl,ha⟩
  · ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl | rfl,h⟩
      · exact (h₁ h).elim
      · rfl
    · rintro rfl; exact ⟨.inr rfl,hb⟩

private lemma same_cross {full : Bool} (hd : Disjoint U T) (ha : a ∈ U) (hb : b ∈ T)
    (h : proofFee full U T {a,b} X X = proofFee full U T {a,b} Y Y) :
    (a ∈ X ↔ a ∈ Y) ↔ (b ∈ X ↔ b ∈ Y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := crossing_pair hd ha hb
  simp only [proofFee,Full.fullFee,Held.heldFee,h₁,h₂,↓reduceIte,h₃,h₄] at h
  simp only [Held.miss,Full.hit,bit,singleton_subset_iff,disjoint_singleton_left] at h
  by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;>
    by_cases ux : b ∈ X <;> by_cases uy : b ∈ Y <;>
    cases full <;> simp [hx,hy,ux,uy] at h ⊢

lemma same_pair {full : Bool} (hd : Disjoint U T)
    (h : proofFee full U T {a,b} X X = proofFee full U T {a,b} Y Y) :
    (a ∈ X ↔ a ∈ Y) ↔ (b ∈ X ↔ b ∈ Y) := by
  by_cases hh : Disjoint {a,b} U ∨ Disjoint {a,b} T
  · apply same_edge
    simpa only [proofFee,Full.fullFee,Held.heldFee,edgeFee,hh,if_true,
      ite_self] using h
  obtain ⟨hn,hm⟩ := not_or.mp hh
  obtain ⟨x,hx,hxu⟩ := not_disjoint_iff.mp hn
  obtain ⟨y,hy,hyt⟩ := not_disjoint_iff.mp hm
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (disjoint_left.mp hd hxu hyt).elim
  · exact same_cross hd hxu hyt h
  · exact (same_cross (full := full) (X := X) (Y := Y) hd hxu hyt
      (by rw [pair_comm];exact h)).symm
  · exact (disjoint_left.mp hd hxu hyt).elim

lemma proof_separates (full : Bool) (ds : Charges α) (p : Finset α → Prop)
    (hc : Connects es) (hd : Disjoint U T) (pin : ∃ a : α, a ∈ L ∨ a ∉ N) :
    (proofModel full ds es p U T).Separates L N := by
  intro X Y hl hxy hn he
  let f := fun X (e : α × α) => proofFee full U T {e.1,e.2} X X
  have heq : place 16 es (f X) = place 16 es (f Y) :=
    congrArg (fun z => (ofLex z).2) he
  have hbound (Z : Finset α) (e : α × α) : 0 ≤ f Z e ∧ f Z e < 16 := by
    have := proofFee_bound full U T {e.1,e.2} Z Z
    unfold f
    omega
  have hdig := place_inj (by decide : (0 : ℤ) < 16) (fun e _ => hbound X e)
    (fun e _ => hbound Y e) heq
  have hall := hc (fun i => (i ∈ X ↔ i ∈ Y))
    (fun e hh => same_pair hd (hdig e hh))
  obtain ⟨a,ha⟩ := pin
  have ho : a ∈ X ↔ a ∈ Y :=
    ⟨fun h => hxy.1 h,fun hy => ha.elim (fun h => hl h) (fun h => (h (hn hy)).elim)⟩
  exact hxy.2 (fun b hb => ((hall a b).mp ho).mpr hb)

end Planar.Sweep.Local
end
