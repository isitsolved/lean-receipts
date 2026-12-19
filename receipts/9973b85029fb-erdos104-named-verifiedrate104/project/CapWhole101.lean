import CapWarm101

import CapSmallSeed101

/-!
# Signed finite rigidity and extraction of uniformly integrable pixels

Quantifier order: η,D first, a common A next, then the packet parameters
and frequency floor, then C,κ,b uniformly across all finite arrays.
-/
namespace CapWhole101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101 CapPick101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b η δ ρ τ A : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}


open CapStartup101 CapCoerce101 CapGerm101 CapCover101 CapSigned101
  CapCrossPair101 CapBoxArea101 CapWarm101
variable {w β ε κ : R} {U : List (R×R)} {P : Batch V I R η A D m m₀}

def Forward (V I : Type) (η A : R) (D m m₀ : Nat) (τ κ g : R) :=
  ∀ P : Batch V I R η A D m m₀, P.scale=1 →
    Full P.p τ P.root → Signed η P.v.z →
    P.L P.root ≤ κ*counts P.p P.root → P.G P.root ≤ g*counts P.p P.root →
    ∀ u∈children P.root, P.L u ≤ κ*counts P.p u

theorem forward (ha : Accumulates R) (hc : Complete R) (hm : Law μ)
    (h : Small η (1/16) r b ρ) (hτ : 0<τ) (hε : 0<ε) :
    ∃ κ g : R, 0<κ ∧ κ≤ε ∧ 0<g ∧ Forward V I η A D m m₀ τ κ g := by
  obtain ⟨w,β,k,c,d,hw,hβ,hk,hsmall,hxy,hp⟩ :=
    CapSmallSeed101.seeds_zero (V:=V) (I:=I) (η:=η) (A:=A) (D:=D) (m:=m) (m₀:=m₀)
      ha hm h.2.1
  obtain ⟨κ,hκ,hκε,hκk⟩ := CapPropagation101.common hε hk
  have he : κ/16 * 16=κ := Field.div_mul_cancel (by grind)
  obtain ⟨g,hg,hu⟩ := CapWarm101.uniform (V:=V) (I:=I) (A:=A) (D:=D) (m:=m) (m₀:=m₀)
    ha hc hm h hτ hw hβ [c,d] (by grind : 0<κ/16)
  refine ⟨κ,g,hκ,hκε,hg,?_⟩
  intro P ht hf hs hl hh u hu'
  have h₀ := OrderedRing.mul_le_mul_of_nonneg_right hκk (P.future.conserved.1 P.root)
  obtain ⟨h₁,h₂⟩ := hp P (by grind)
  have h₃ := hu P ht hf hs ⟨c,by simp,d,by simp,hxy,h₁,h₂⟩ hh
  obtain ⟨h₄,h₅⟩ := CapSmallSeed101.child P hl (by grind) hu'
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left h₄ (show 0≤κ by grind)
  have h₇ := congrArg (fun z => z*counts P.p P.root) he
  have h₈ := OrderedRing.mul_nonneg (show 0≤κ by grind) (P.future.conserved.1 u)
  grind

theorem inward (ha : Accumulates R) (hc : Complete R) (hr : PositiveRoots R) (hm : Law μ)
    (h : Small η (1/16) r b ρ) (hA : 48≤A) (hρ : 6≤A*ρ) :
    InwardAnalytic V I η A D m m₀ := by
  intro τ hτ
  obtain ⟨C,ε,hC,hε,co⟩ := CapCoerce101.uniform (V:=V) (I:=I) (η:=η) (A:=A)
    (D:=D) (m:=m) (m₀:=m₀) ha hc hr hm hτ
  obtain ⟨κ,g,hκ,hκε,hg,hf⟩ := forward (V:=V) (I:=I) (A:=A)
    (D:=D) (m:=m) (m₀:=m₀) ha hc hm h hτ hε
  obtain ⟨t,ht,hst⟩ := starts (V:=V) (I:=I) (D:=D) (m:=m) (m₀:=m₀)
    ha hc hm h hA hρ hτ hκ
  obtain ⟨s,hs,hsg,hst'⟩ := CapPropagation101.common hg ht
  have he : s/3*3=s := Field.div_mul_cancel (by grind)
  refine ⟨C,κ,s/3,hC,hκ,by grind,?_⟩
  intro v p j e hsign he' hpos hfull L G hfut
  constructor
  · intro h₀
    apply hst p j e hsign he' hpos hfull L G hfut
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 3*(s/3)≤t by grind)
      (hfut.conserved.1 e.2)
    grind
  · intro a _ hh hl hk
    apply co p a L G hfut hh hl
    have := OrderedRing.mul_le_mul_of_nonneg_right hκε (hfut.conserved.1 a)
    grind
  · intro a _ hh hl hk h₀
    let P := initial hτ hl hh hfut (by grind : (0:R)<1) (by grind)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (show 3*(s/3)≤g by grind)
      (hfut.conserved.1 a)
    exact hf P rfl hl hsign hk (show G a ≤ g*counts p a by grind)

theorem rigidity (ha : Accumulates R) (hc : Complete R) (hr : PositiveRoots R) :
    SignedRigidity V I R := by
  obtain ⟨μ,hm⟩ := CapDyad101.law ha hc
  intro η D hη _
  have h₀ : (1:R)/16*16=1 := Field.div_mul_cancel (by grind)
  obtain ⟨r,b,ρ,h⟩ := radii hη (show (0:R)<1/16 by grind)
  obtain ⟨k,hk⟩ := CapContract101.above ha h.2.1 6
  let A := 48+cnt R k
  have hA : 48≤A := by have := cnt_nonneg (R:=R) k;unfold A;grind
  have hρ : 6≤A*ρ := by have := h.2.1;unfold A;grind
  exact ⟨A,hA,fun _ _ _ _ => inward ha hc hr hm h hA hρ⟩

/-- Input: hypothetical positive-density original finite counterexamples.
Output: actual tagged roots whose depth-J empirical pixel occupancies are
uniformly integrable. No analytic hypothesis on this family is required. -/
theorem pixels (hn : PositiveRoots R) (ha : Accumulates R) (hc : Complete R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length) :
    ∃ (η A : R) (D d m₀ : Nat) (Z : List R) (seq : Nat → Instance V I R η A D d m₀)
      (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
      0 < η ∧ 48 ≤ A ∧ 0 < D ∧ 0 < d ∧ 16 ≤ m₀ ∧
      (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z ∧ Signed η (seq n).view.z) ∧
      RealTail seq idx roots ∧ UI seq idx roots :=
  signed_pixels hn ha hδ hδ' large (rigidity ha hc hn)

end CapWhole101

#print axioms CapWhole101.forward
#print axioms CapWhole101.inward
#print axioms CapWhole101.rigidity
#print axioms CapWhole101.pixels
