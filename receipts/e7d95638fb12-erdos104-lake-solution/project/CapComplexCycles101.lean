import CapRealIX101
import CapCompleteIX101

/- From the scalar and divisor hypotheses to constant gains on every
closed walk in the retained original graph. All thresholds are chosen
before the particular input graph. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono Accumulates)
open CapOrder101 (Complete)
open CapRank101 (PositiveRoots)
open CapLabels101 (slack)
noncomputable section
set_option maxHeartbeats 2000000
variable {K R ω ι α : Type} [Field K] [Field R] {v : ω → Place K} {d : Divisors v}
  {k : Scalars d R} {J M L D N : Nat} {z : K}
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)


omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Scalars.inject (k : Scalars d R) {x y : R} (he : k.map x=k.map y) : x=y := by
  have hz : k.map (x-y)+k.I*k.map 0=0 := by rw [k.sub,he,k.zero]; grind
  have := (k.separate _ _ hz).1
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Scalars.nat (k : Scalars d R) (n : Nat) : k.map (cnt R n)=cn K n := by
  induction n with
  | zero => exact k.zero
  | succ n ih =>
    rw [cnt_succ,k.add,k.one,ih]
    exact (Semiring.ofNat_add n 1).symm

theorem Scalars.char0 (k : Scalars d R) : IsCharP K 0 := by
  constructor
  intro x y
  simp only [Nat.mod_zero]
  constructor
  · intro h
    have he : cn K x=cn K y := h
    rw [←k.nat,←k.nat] at he
    have he' := k.inject he
    exact Nat.le_antisymm (cnt_reflect (R:=R) (by rw [he']; grind))
      (cnt_reflect (R:=R) (by rw [he']; grind))
  intro h; rw [h]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Scalars.no_divisor (k : Scalars d R) (x : K) (hn : x≠0)
    (h : ∀ w, (v w).ord x = 0) : ∃ a b, x=k.map a+k.I*k.map b := by
  apply k.split
  apply mass_zero
  intro w _
  simp [debt,hn,pole,h w]

def inputRate (M L : Nat) := 2*chargeRate (pruneJ M (2*L))

def gainRate (M L H : Nat) := 2*windowRate (pruneJ M (2*L))*H

def testRate (M L H : Nat) :=
  2+336*(2*M)*((2*L+1)*cycleCost M L (inputRate M L)
    (anchorCost (inputRate M L) (gainRate M L H)))

theorem complex_anchor (k : Scalars d R) (hc : Complete R) (res : ConstantResidue d)
    (hz : 0<sizeH d z) (J : Nat) :
    AnchorIX d α J (2*chargeRate J) (2*windowRate J*sizeH d z) := by
  have ha := complete_accumulates hc
  have root := complete_roots hc
  have coord := complex_coordinates (α:=α) k root
  have place := model_placement (capacity_model root (arch_size ha) (flag_capacity ha hc coord))
  exact rank_anchor res hz (placement_rank place J)


def IsScalar (k : Scalars d R) (x : K) := ∃ a b, x=k.map a+k.I*k.map b

theorem complex_cycles (k : Scalars d R) (hc : Complete R) (res : ConstantResidue d)
    (hz : 0<sizeH d z) (hM : 0<M) (hL : 0<L)
    (curves : CurveTail K α (testRate M L (sizeH d z)) N) :
    ∃ n₀ : Nat, ∀ (V : List α) E (X : α → XYZ → K),
      n₀ ≤ V.length → FrameGraph V E X → ThinLines V X →
      V.length^2 ≤ M*E.length → AffineTail V E (testRate M L (sizeH d z)) N →
      ∃ A : List (Quad α), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : α} {x : K} {t}, Walk X A a a x t → IsScalar k x := by
  haveI := k.char0
  have anchor := complex_anchor (α:=α) k hc res hz (pruneJ M (2*L))
  exact backed_field_cycles d (complete_roots hc) (complete_accumulates hc) hM hL anchor
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _)))
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) curves (IsScalar k) k.no_divisor

/-- A single ambient field fixed before the graph windows. If every
element has height zero the scalar conclusion is immediate. Otherwise
choose one pole only once, then both incidence thresholds, then n₀. -/
theorem complex_uniform (k : Scalars d R) (hc : Complete R) (res : ConstantResidue d)
    (hM : 0<M) (hL : 0<L)
    (curves : ∀ D, 2≤D → ∃ N, CurveTail K α D N) :
    ∃ D N₀ : Nat, 2≤D ∧ ∀ N≥N₀, ∃ n₀ : Nat, ∀ (V : List α) E (X : α → XYZ → K),
      n₀ ≤ V.length → FrameGraph V E X → ThinLines V X →
      V.length^2 ≤ M*E.length → AffineTail V E D N →
      ∃ A : List (Quad α), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : α} {x : K} {t}, Walk X A a a x t → IsScalar k x := by
  by_cases pos : ∃ z, 0<sizeH d z
  · obtain ⟨z,hz⟩ := pos
    let D := testRate M L (sizeH d z)
    have hD : 2≤D := Nat.le_add_right _ _
    obtain ⟨N,hn⟩ := curves D hD
    refine ⟨D,N,hD,?_⟩
    intro N' hN'
    exact complex_cycles k hc res hz hM hL
      (fun S G Y f thin bound => hn S G Y f thin (Nat.le_trans hN' bound))
  refine ⟨2,0,by decide,fun _ _ => ⟨0,?_⟩⟩
  intro V E X _ _ _ _ _
  refine ⟨E,List.Sublist.refl _,by simp,?_⟩
  intro a x t _
  exact k.split x (Nat.eq_zero_of_not_pos (fun h => pos ⟨x,h⟩))

end
end CapProjectionIX101
#print axioms CapProjectionIX101.complex_anchor
#print axioms CapProjectionIX101.complex_cycles
#print axioms CapProjectionIX101.complex_uniform
