import CapOrder101

/-!
# From the four common-role probes to a positive support pattern

One fixed reference partner is chosen per axis. The common finite
line-array responses enforce exact partner independence on the whole
range of tent probes used for support transfer.
-/
namespace CapPattern101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101 CapScaled101 CapPeriodic101 CapCalib101 CapIdent101
  CapContract101 CapOrder101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b L η δ ρ A s h w q : R} {μ Z : State R} {c : R×R}
  {i j l o : Role} {D m m₀ : Nat}
  {p : Setup η δ r b L c} {S : Nat → Batch V I R η A D m m₀}

noncomputable def line (p : Setup η δ r b L c) (Z : State R) (i j : Role) :=
  tentValue (fun u => p.pair Z Z i j u none)

noncomputable def test (p : Setup η δ r b L c) (i j : Role) (s h : R) :=
  fixed c r p.a p.k p.t i j (some (s,h)) none

theorem test_lip (p : Setup η δ r b L c) (hn : i≠j)
    (hs : Box (2*b) s) (hh : 0 < h) (hh' : h ≤ 5*b) :
    ∃ C, Lip C (test p i j s h) := by
  have hr := p.safe.1
  have hb := p.safe.2.1
  exact (p.room i j hn).lip
    ⟨_,target_bound hr (p.gain i) hb (u := some (s,h)) ⟨hs,hh,hh'⟩⟩
    ⟨_,target_bound hr (p.gain j) hb (u := none) True.intro⟩

theorem line_nonneg (p : Setup η δ r b L c) (hz : Algebra Z)
    (hp : CapPropagation101.Positive Z) (hn : i≠j)
    (hg : 0 < anchorValue Z c r p.t i j)
    (hs : Box (2*b) s) (hh : 0 < h) (hh' : h ≤ 5*b) : 0 ≤ line p Z i j s h := by
  obtain ⟨_,hf⟩ := test_lip p hn hs hh hh'
  have hc := OrderedRing.mul_nonneg (sq_nonneg (8*r)) (by have := (p.gain i).pos; grind : 0 ≤ p.k i)
  have hx : 0 ≤ Z (test p i j s h) := by
    apply CapOrder101.positive hz hp hf
    intro x y
    simp only [test,fixed,profile,target,CapRegular101.weight]
    exact OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hc (tent_bounds (by grind : 0 ≤ h) s _).1)
      (anchor_nonneg p.safe.1 _)
  have hy : 0 < (anchorValue Z c r p.t i j)⁻¹ := Setup.inv_pos hg
  change 0 ≤ Z (test p i j s h)/anchorValue Z c r p.t i j
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg hx (by grind)

theorem continuity (p : Setup η δ r b L c) (hz : Algebra Z)
    (hp : CapPropagation101.Positive Z) (hn : i≠j)
    (hg : 0 < anchorValue Z c r p.t i j)
    (hw : 0 < w) (hw' : w ≤ b) :
    AtZero (line p Z i j) w := by
  intro d hd
  have hb := p.safe.2.1
  let U := envelope r L b
  let C := CapRegular101.weight r*L*U*Z (fun _ _ => 1)
  obtain ⟨ε,he,he',he''⟩ := arbitrarily_small hg d hd C
  obtain ⟨ε',hf,hf',hf''⟩ := CapPropagation101.common he hb
  refine ⟨ε',hf,?_⟩
  intro s hs
  have h₁ : Box (2*b) s := by unfold Box at *; grind
  obtain ⟨_,h₂⟩ := test_lip p hn h₁ hw (by grind)
  obtain ⟨_,h₃⟩ := test_lip p hn (by unfold Box; grind : Box (2*b) 0) hw (by grind)
  have h₄ (x y : R) :
      Box (CapRegular101.weight r*L*ε*U) (test p i j s w x y-test p i j 0 w x y) := by
    let u := p.X i x y
    let v := CapApproach101.offset c (p.t j) x y
    have h₅ : Box ε ((u-s)-u) := by unfold Box at *; grind
    have h₆ := tent_lip 0 w h₅
    have h₇ : tent 0 w (u-s)=tent s w u := by
      rw [tent_pos (by grind),tent_pos (by grind)]
      grind
    rw [h₇] at h₆
    have h₈ := (Bound.anchor p.safe.1 (p.gain i).big hb).size v
    have h₉ := box_mul (box_mul (coefficient (p.gain i) r) h₆) h₈
    change Box _ (CapRegular101.weight r*p.k i*tent s w u*CapWindow101.anchor r v-
      CapRegular101.weight r*p.k i*tent 0 w u*CapWindow101.anchor r v)
    unfold U
    unfold Box at *
    grind
  have h₅ := difference hz hp h₂ h₃ h₄
  have h₆ (z : R) : line p Z i j z w*anchorValue Z c r p.t i j=Z (test p i j z w) :=
    Field.div_mul_cancel (by grind : anchorValue Z c r p.t i j≠0)
  have := h₆ s
  have := h₆ 0
  unfold C at he''
  unfold Box at h₅ ⊢
  constructor <;> apply le_mul_cancel hg <;> grind

structure PositiveData (p : Setup η δ r b L c) (Z : State R) (F : Role → Responses R) : Prop where
  algebra : Algebra Z
  mono : CapPropagation101.Positive Z
  unit : ∀ i, CapJet101.Normal (F i)
  mass : ∀ i j, i≠j → 0 < anchorValue Z c r p.t i j
  joint : ∀ i j, i≠j → PositivePair b (F i) (F j) (p.pair Z Z i j)

theorem data (ha : Accumulates R) (h : CapTangent101.Packet p S)
    (hz : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1) : PositiveData p Z (responses S) :=
  ⟨(CapFollows101.positive hz).1,(CapFollows101.positive hz).2.2,normal S,
    fun i j _ => h.base_mass hz i j,all_plain S ha h.tracks hz ht h.pos h.localMass h.often⟩

namespace PositiveData

variable {F : Role → Responses R} (H : PositiveData p Z F)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem transpose (p : Setup η δ r b L c) (Z : State R) (i j : Role) (u v : Probe R) :
    p.pair Z Z i j u v=p.pair Z Z j i v u :=
  congrFun (congrFun (form_flip Z Z c r p.a p.k p.t i j).symm u) v

include H

theorem consistent (hn : i≠j) (hl : i≠l) (hs : Box (2*b) s)
    (hh : 0 < h) (hh' : h ≤ 5*b) :
    line p Z i j s h=line p Z i l s h := by
  have hf : fits b (some (s,h)) := ⟨hs,hh,hh'⟩
  exact Tends.unique ((H.joint i j hn).left (H.unit j) hf)
    ((H.joint i l hl).left (H.unit l) hf)

theorem nonneg (hn : i≠j) (hs : Box b s) (hh : 0 < h) (hh' : h ≤ b) :
    0 ≤ line p Z i j s h :=
  line_nonneg p H.algebra H.mono hn (H.mass i j hn) (by unfold Box at *; grind) hh (by grind)

theorem product_xy (hn : i≠j) {a w : R}
    (ha : Box (2*b) a) (hw : 0 < w) (hw' : w ≤ 5*b)
    (hs : Box (2*b) s) (hh : 0 < h) (hh' : h ≤ 5*b) :
    p.projected Z i j 1 (xy a w s h)=
      (p.jac Z i j)⁻¹*line p Z i j a w*line p Z j i s h := by
  have hg := p.jac_pos (H.mass i j hn)
  have h₁ : fits b (some (a,w)) := ⟨ha,hw,hw'⟩
  have h₂ : fits b (some (s,h)) := ⟨hs,hh,hh'⟩
  rw [p.scale Z i j hg,← p.pair_xy H.algebra hn,
    (H.joint i j hn).expand (H.unit i) (H.unit j) h₁ h₂,
    transpose p Z i j none]
  unfold line tentValue
  grind

theorem product (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l)
    (ho : l≠o) :
    CapSlide101.Product b (p.projected Z i j 1)
      (line p Z i j) (line p Z j i) (line p Z l o)
      (p.jac Z i j)⁻¹ (p.jac Z l j)⁻¹ := by
  have hz : Algebra (p.projected Z i j 1) := (p.chart hn).algebra H.algebra c _
  refine ⟨Setup.inv_pos (p.jac_pos (H.mass i j hn)),CapIdent101.sub hz,
    dom hz (p.pos H.mono hn),?_,?_⟩
  · intro a w z h h₁ h₂ h₃ h₄ h₅ h₆
    exact H.product_xy hn h₁ h₂ h₃ (by unfold Box at *; grind) h₅ (by grind)
  · intro a w z h h₁ h₂ h₃ h₄ h₅ h₆
    have ha : Box (2*b) a := by unfold Box at *; grind
    have hu : Box (2*b) z := by unfold Box at *; grind
    rw [p.shear_id hs,H.product_xy hl ha h₂ (by grind) hu h₅ (by grind),
        H.consistent hl ho ha h₂ (by grind),
        H.consistent (Ne.symm hl) (Ne.symm hn) hu h₅ (by grind)]

theorem view (hc : Complete R) (hn : i≠j) (hl : i≠l) (ho : j≠o) :
    ViewPair b (extension Z) (points (p.X i)) (points (p.X j))
      (line p Z i l) (line p Z j o) := by
  have ch := p.chart hn
  have hx : Lip (2*L) (p.X i) := lip_axis ch.left ch.one c
  have hy : Lip (2*L) (p.X j) := lip_axis ch.right ch.two c
  refine ⟨_,Setup.inv_pos (p.jac_pos (H.mass i j hn)),?_⟩
  intro a s h ha hs hh hh'
  have h₁ : Box (2*b) a := by unfold Box at *; grind
  have h₂ : Box (2*b) s := by unfold Box at *; grind
  rw [CapOrder101.projected hc H.mono hx hy,H.consistent hl hn h₁ hh (by grind),
    H.consistent ho (Ne.symm hn) h₂ hh (by grind)]
  have hv := H.product_xy hn h₁ hh (by grind) h₂ hh (by grind)
  unfold Setup.projected pull at hv
  rw [Semiring.one_mul] at hv
  exact hv

end PositiveData

def fourth (p : Setup η δ r b L c) (i j o : Role) (q : R) :=
  ∀ x y, p.X o x y=p.X i x y+q*p.X j x y

namespace PositiveData

variable {F : Role → Responses R} (H : PositiveData p Z F)
include H

theorem origin (hc : Complete R) (hn : i≠j) (hp : CapPropagation101.Spot Z c) :
    Support b (line p Z i j) 0 := by
  obtain ⟨K,hK,hv⟩ := H.view hc hn hn (Ne.symm hn)
  have hb := p.safe.2.1
  have hz : Box b (0:R) := by unfold Box; grind
  have ch := p.chart hn
  have hx : Lip (2*L) (p.X i) := lip_axis ch.left ch.one c
  have hy : Lip (2*L) (p.X j) := lip_axis ch.right ch.two c
  have h₀ (o : Role) : p.X o c.1 c.2=0 := by unfold Setup.X axis; grind
  intro h hh hh'
  have ht := support_hit hc H.mono hx hy (a := c.1) (b := c.2) hp hh
  rw [h₀,h₀,hv 0 0 h hz hz hh hh'] at ht
  have hg := H.nonneg hn hz hh hh'
  apply Classical.byContradiction
  intro hf
  rw [show line p Z i j 0 h=0 by grind] at ht
  grind

theorem pattern (hc : Complete R) (hn : i≠j) (hl : l≠j) (hl' : l≠i)
    (ho : o≠j) (ho' : o≠i) (hs : p.Shear i j l) (ht : fourth p i j o q)
    (hq : 0 < q) (hq' : q < 1) (hp : CapPropagation101.Spot Z c) :
    Pattern b q (extension Z) (points (p.X i)) (points (p.X j))
      (line p Z i j) (line p Z j i) (line p Z l j) (line p Z o j) := by
  have hs' : (fun z => points (p.X i) z+points (p.X j) z)=points (p.X l) :=
    funext (fun _ => (hs _ _).symm)
  have ht' : (fun z => points (p.X i) z+q*points (p.X j) z)=points (p.X o) :=
    funext (fun _ => (ht _ _).symm)
  refine ⟨increasing hc H.mono,hq,hq',H.origin hc hn hp,H.origin hc (Ne.symm hn) hp,
    H.view hc hn hn (Ne.symm hn),?_,?_,?_,?_⟩
  · rw [hs']; exact H.view hc hl hl (Ne.symm hn)
  · rw [hs']; exact H.view hc hl' hl hn
  · rw [ht']; exact H.view hc ho ho (Ne.symm hn)
  · rw [ht']; exact H.view hc ho' ho hn

theorem independent (ha : Accumulates R) (hc : Complete R)
    (hn : i≠j) (hl : l≠j) (hl' : l≠i)
    (ho : o≠j) (ho' : o≠i) (hs : p.Shear i j l) (ht : fourth p i j o q)
    (hq : 0 < q) (hq' : q < 1) (hp : CapPropagation101.Spot Z c)
    {z : R×R} (hz : CapPropagation101.Spot Z z) (hne : c≠z)
    (hclose : Near ρ c z) (hρ : 2*L*ρ ≤ b) :
    Independent b (p.projected Z i j 1) := by
  have ch := p.chart hn
  have hx : Lip (2*L) (p.X i) := lip_axis ch.left ch.one c
  have hy : Lip (2*L) (p.X j) := lip_axis ch.right ch.two c
  have hc' : Near ρ z c := CapPropagation101.near_flip hclose
  have h₁ : Box b (p.X i z.1 z.2) := by
    have hv := axis_control ch.left ch.one c hc'.1 hc'.2
    unfold Setup.X
    unfold Box at *
    grind
  have h₂ : Box b (p.X j z.1 z.2) := by
    have hv := axis_control ch.right ch.two c hc'.1 hc'.2
    unfold Setup.X
    unfold Box at *
    grind
  have h₃ : p.X i z.1 z.2≠0 ∨ p.X j z.1 z.2≠0 := by
    obtain ⟨hs₁,hs₂⟩ := ch.forward c z.1 z.2
    apply Classical.byContradiction
    intro hn'
    have ha : axis c (p.t i) (p.a i) z.1 z.2=0 := by change p.X i _ _=0; grind
    have hb : axis c (p.t j) (p.a j) z.1 z.2=0 := by change p.X j _ _=0; grind
    rw [ha,hb] at hs₁ hs₂
    unfold first at hs₁
    unfold second first at hs₂
    exact hne (Prod.ext (by grind) (by grind))
  have hs' : p.Shear j i l := fun x y => by rw [hs x y]; grind
  apply of_product ha (H.pattern hc hn hl hl' ho ho' hs ht hq hq' hp)
    (H.product hn hl hs hl) (H.product (Ne.symm hn) hl' hs' hl) h₁ h₂ h₃
  · exact fun _ hh _ => support_hit hc H.mono hx hy hz hh
  · exact fun _ hh hh' => ⟨H.nonneg hn h₁ hh hh',H.nonneg (Ne.symm hn) h₂ hh hh'⟩
  · exact fun _ hw hw' => continuity p H.algebra H.mono hn (H.mass i j hn) hw hw'
  · exact fun _ hw hw' =>
      continuity p H.algebra H.mono (Ne.symm hn) (H.mass j i (Ne.symm hn)) hw hw'

end PositiveData

theorem anchor_area (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (p : Setup η δ r b L c) (hn : i≠j) :
    0 < anchorValue μ c r p.t i j := by
  have hr := p.safe.1
  have hv := p.room i j hn
  have hb := Bound.anchor hr (p.gain i).big p.safe.2.1
  have h₁ := profile_lip c hv.left hv.right hb hb
  have h₂ := lip_xy (by grind : 0 ≤ r) (by grind : 0 ≤ r) c.1 c.2
  have h₃ := CapFollows101.full ha hm hv.inside r hr
  have h₄ : μ (xy c.1 r c.2 r) ≤ anchorValue μ c r p.t i j := by
    apply hm.mono h₂ h₁
    intro x y _
    have h₅ := tent_bounds (by grind : 0 ≤ r) c.1 x
    have h₆ := tent_bounds (by grind : 0 ≤ r) c.2 y
    have h₇ := anchor_nonneg hr (CapApproach101.offset c (p.t i) x y)
    have h₈ := anchor_nonneg hr (CapApproach101.offset c (p.t j) x y)
    have := OrderedRing.mul_nonneg h₇ h₈
    unfold xy profile
    by_cases hx : tent c.1 r x=0
    · rw [hx]; grind
    by_cases hy : tent c.2 r y=0
    · rw [hy]; grind
    have h₉ : Near r (x,y) c := ⟨tent_mem hx,tent_mem hy⟩
    have h₁₀ : 4*r ≤ CapWindow101.anchor r (CapApproach101.offset c (p.t i) x y) :=
      anchor_high hr (proj_near h₉ hv.left)
    have h₁₁ : 4*r ≤ CapWindow101.anchor r (CapApproach101.offset c (p.t j) x y) :=
      anchor_high hr (proj_near h₉ hv.right)
    exact mul_le h₅.1 h₆.1 (by grind) (by grind)
  grind

theorem local_positive (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (H : CapTangent101.Packet p S)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z) (ht : ∀ n, (S n).scale=1)
    (hn : i≠j) (hl : l≠j) (hl' : l≠i)
    (ho : o≠j) (ho' : o≠i) (hs : p.Shear i j l) (hw : fourth p i j o q)
    (hq : 0 < q) (hq' : q < 1) (hp : CapPropagation101.Spot Z c)
    {z : R×R} (hz : CapPropagation101.Spot Z z) (hne : c≠z)
    (hclose : Near ρ c z) (hρ : 2*L*ρ ≤ b)
    {β : R} (hβ : 4*L*β ≤ b) :
    ∃ d, Here Z μ c β d := by
  have hd := data ha H hy ht
  have h₁ := hd.independent ha hc hn hl hl' ho ho' hs hw hq hq' hp hz hne hclose hρ
  have hg := anchor_area ha hm p hn
  obtain ⟨h₂,h₃⟩ := p.area ha hm hn hg
  exact local_area ha p.safe.2.1 (p.chart hn) hβ (by grind : (1:R)≠0)
    hd.algebra (CapFollows101.positive hy).2.1 hm.alg (fun s _ => hm.stable s) h₁ h₂ h₃


end CapPattern101

#print axioms CapPattern101.data
#print axioms CapPattern101.line_nonneg
#print axioms CapPattern101.continuity
#print axioms CapPattern101.PositiveData.consistent
#print axioms CapPattern101.PositiveData.view
#print axioms CapPattern101.PositiveData.pattern
#print axioms CapPattern101.PositiveData.independent
#print axioms CapPattern101.anchor_area
#print axioms CapPattern101.local_positive
