import Cases

set_option linter.unusedSectionVars false
namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

theorem primeField (n : ℕ) [NeZero n] : ∃ p : ℕ, Nat.Prime p ∧ n ∣ p-1 :=
  let ⟨p,hp,_,u⟩ := Nat.exists_prime_gt_modEq_one n (NeZero.ne n)
  ⟨p,hp,(Nat.modEq_iff_dvd' hp.one_lt.le).mp u.symm⟩

theorem finiteRoot {p : ℕ} [hp : Fact p.Prime] (h : n ∣ p-1) :
    ∃ z : ZMod p, IsPrimitiveRoot z n := by
  obtain ⟨g,e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at e
  have q : orderOf g ≠ 0 := by rw [e]; have := hp.out.one_lt; omega
  have r := orderOf_pow_orderOf_div q (show n ∣ orderOf g by rwa [e])
  refine ⟨↑(g ^ (orderOf g / n)), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  have a := IsPrimitiveRoot.orderOf (g ^ (orderOf g / n))
  rwa [r] at a

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def good (ζ : K) (σ : Equiv.Perm (Sub n k)) : Prop :=
  ∀ B, label (σ B) = weight B ∧ minor ζ (atS (σ B)) (atS B) ≠ 0

def test (ζ : K) [DecidableEq K] (σ : Equiv.Perm (Sub n k)) : Bool :=
  decide (∀ B, label (σ B) = weight B ∧ minor ζ (atS (σ B)) (atS B) ≠ 0)

theorem scan [DecidableEq K] (h : IsPrimitiveRoot ζ n) (le : k ≤ n)
    (xs : List (Equiv.Perm (Sub n k))) (complete : ∀ σ, σ ∈ xs) :
    ∃ σ, xs.find? (test ζ) = some σ ∧ good ζ σ := by
  cases e : xs.find? (test ζ) with
  | none =>
    obtain ⟨M⟩ := matching_exists h le
    have a := List.find?_eq_none.mp e M.perm (complete _)
    exact (a (decide_eq_true fun B => ⟨M.aligns B,M.supports B⟩)).elim
  | some σ => exact ⟨σ,rfl,by have a := List.find?_some e; unfold test at a; unfold good; exact of_decide_eq_true a⟩

def firstMatching [DecidableEq K] (h : IsPrimitiveRoot ζ n) (le : k ≤ n) : Matching ζ n k :=
  let t := scan h le (Finset.univ.toList) (by simp)
  ⟨t.choose, fun B => (t.choose_spec.2 B).1,fun B => (t.choose_spec.2 B).2⟩

def primeFor (n : ℕ) [NeZero n] := (primeField n).choose
instance primeFact (n : ℕ) [NeZero n] : Fact (primeFor n).Prime :=
  ⟨(primeField n).choose_spec.1⟩
def rootFor (n : ℕ) [NeZero n] : ZMod (primeFor n) :=
  (finiteRoot (p := primeFor n) (n := n) (primeField n).choose_spec.2).choose
theorem root_spec (n : ℕ) [NeZero n] : IsPrimitiveRoot (rootFor n) n :=
  (finiteRoot (p := primeFor n) (n := n) (primeField n).choose_spec.2).choose_spec
def solution (n k : ℕ) [NeZero n] (le : k ≤ n) : Matching (rootFor n) n k :=
  firstMatching (root_spec n) le

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

theorem universal (le : k ≤ n) (r : ZMod n) :
    ∃ f : Fiber k r ≃ Orbits k r, ∀ B,
      minor (rootFor n) (atS (f B).val) (atS B.val) ≠ 0 := by
  let M := solution n k le
  refine ⟨bij M r,?_⟩
  intro B
  change minor _ (atS (rep (M.perm B.val))) (atS B.val) ≠ 0
  intro z
  have v : ratio (rootFor n) (rep (M.perm B.val)) B.val = 0 := by rw [ratio,z,zero_div]
  have e := ratioShift (root_spec n) (offset (M.perm B.val)) (rep (M.perm B.val)) B.val
  rw [offset_spec,v,mul_zero,ratio] at e
  exact (div_ne_zero (M.supports B.val) (standard (root_spec n) le _ (inj _))) e

theorem posed1169 (le : k ≤ n) {r : ℕ} (hr : r < n) (p : conditions n k r) :
    Nonempty (Fiber k (r : ZMod n) ≃ Nr n k r) := ⟨problem64 (solution n k le) hr p⟩
theorem posed1167 (le : k ≤ n) (p : ABC n k) :
    Nonempty (Fiber k (0 : ZMod n) ≃ N n k) := ⟨problem62 (solution n k le) p⟩
theorem posed1165 (le : k ≤ n) (p : Odd n) :
    Nonempty (Fiber k (0 : ZMod n) ≃ N n k) := ⟨problem22 (solution n k le) p⟩
theorem posed1168 (le : k ≤ n) (p : 2 ≤ n) :
    Nonempty (Fiber k (1 : ZMod n) ≃ Lplus n k) := ⟨problem63 (solution n k le) p⟩

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def ones (B : Sub n k) : Finset ℕ := B.val.image ZMod.val
def inversions (B : Sub n k) := ∑ x ∈ ones B, ((Finset.range x) \ ones B).card

theorem pairs (s : Finset ℕ) :
    ∑ x ∈ s, (s.filter (· < x)).card = s.card.choose 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have e : a ∉ s := fun ha => (lt_irrefl _ (h a ha))
    rw [Finset.sum_insert e,Finset.card_insert_of_notMem e,Nat.choose_succ_succ,Nat.choose_one_right]
    simp only [Finset.filter_insert,lt_self_iff_false,if_false,Finset.filter_true_of_mem h]
    congr 1
    rw [← ih]
    exact Finset.sum_congr rfl fun x hx => by rw [if_neg (not_lt.mpr (h x hx).le)]

theorem inv_weight (B : Sub n k) :
    (inversions B : ZMod n) + (k.choose 2 : ZMod n) = weight B := by
  have hc : (ones B).card = k := by rw [ones,Finset.card_image_of_injective _ (ZMod.val_injective n),B.property]
  have z : inversions B + k.choose 2 = ∑ x ∈ ones B, x := by
    rw [inversions,← congrArg (fun m : ℕ => m.choose 2) hc,← pairs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have a : (ones B).filter (· < x) = (Finset.range x) ∩ ones B := by
      ext i; simp [and_comm]
    rw [a,Finset.card_sdiff_add_card_inter,Finset.card_range]
  rw [← Nat.cast_add,z,ones,Finset.sum_image (ZMod.val_injective n).injOn,Nat.cast_sum]
  simp [weight]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def rots (A : Sub n k) : Finset (Sub n k) :=
  (Finset.range (per A)).image fun t : ℕ => rot (t : ZMod n) A
theorem in_rots (A : Sub n k) : A ∈ rots (rep A) := by
  let d := per (rep A)
  let t := (offset A).val
  have p := (per_iff (rep A) (d * (t/d))).mpr (dvd_mul_right _ _)
  have e : rot (t : ZMod n) (rep A) = A := by rw [show t = _ from rfl,ZMod.natCast_zmod_val,offset_spec]
  rw [← Nat.mod_add_div t d,Nat.cast_add,rot_add,p] at e
  exact Finset.mem_image.mpr ⟨t%d,Finset.mem_range.mpr (Nat.mod_lt _ (per_pos _)),e⟩

variable (code : Sub n k → ℕ)
def index (A : Sub n k) := ((rots (rep A)).filter (fun B => code B < code A)).card
theorem small (A : Sub n k) : index code A < per (rep A) := by
  apply lt_of_lt_of_le (b := (rots (rep A)).card)
  · apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _,fun h => (lt_irrefl _ (Finset.mem_filter.mp (h (in_rots A))).2)⟩
  · exact Finset.card_image_le.trans (Finset.card_range _).le
theorem strict {A B : Sub n k} (e : rep A = rep B) (h : code A < code B) :
    index code A < index code B := by
  unfold index
  rw [← e]
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨p,q⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨p,q.trans h⟩
  · intro w
    have q := w (Finset.mem_filter.mpr ⟨in_rots A,h⟩)
    exact (lt_irrefl _ (Finset.mem_filter.mp q).2)

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

variable (code : Sub n k → ℕ)
def flex (A : Sub n k) := freq A * index code A
def place (A : Sub n k) := rot (index code A : ZMod n) (rep A)
theorem place_inj (hc : Function.Injective code) : Function.Injective (place code) := by
  intro A B e
  have p := congrArg rep e
  simp only [place,rep_rot,rep_rep] at p
  have q := congrArg label e
  simp only [place,label_rot,add_right_inj] at q
  have f : freq A = freq B := by rw [← freq_rep A,p,freq_rep]
  rw [f,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at q
  have g : freq B * per (rep B) = n := by rw [mul_comm,← freq_rep B,pf]
  have z : ∀ a b, a ≡ b [MOD n] → a ≡ b [MOD freq B * per (rep B)] := by
    intro a b; rw [g]; exact id
  have w := Nat.ModEq.mul_left_cancel' (freq_pos B).ne' (z _ _ q)
  have s := small code A
  rw [p] at s
  have u := w.eq_of_lt_of_lt s (small code B)
  apply hc
  exact le_antisymm (le_of_not_gt fun h => (strict code p.symm h).ne u.symm)
    (le_of_not_gt fun h => (strict code p h).ne u)

def placePerm (hc : Function.Injective code) : Equiv.Perm (Sub n k) :=
  Equiv.ofBijective (place code) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_inj code hc,rfl⟩)

theorem invToFlex (hc : Function.Injective code) (le : k ≤ n) :
    ∃ f : Equiv.Perm (Sub n k), ∀ B,
      (flex code (f B) : ZMod n) = (inversions B : ZMod n) := by
  let M := solution n k le
  let S := placePerm code hc
  refine ⟨M.perm.trans S.symm,fun B => ?_⟩
  let A := S.symm (M.perm B)
  have q : place code A = M.perm B := S.apply_symm_apply _
  have z := congrArg label q
  rw [place,label_rot,M.aligns,← inv_weight,add_comm (inversions B : ZMod n),add_right_inj] at z
  change (flex code A : ZMod n) = _
  rw [flex,Nat.cast_mul]
  exact z

end
end Necklace
