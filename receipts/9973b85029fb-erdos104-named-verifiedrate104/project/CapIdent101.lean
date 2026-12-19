import CapCalib101
import CapFollows101

/-!
# Limiting physical charts and shear normalization

The ratio of two local area constants is recovered by comparison on
thin tent products, not by a determinant or change of variables.
-/
namespace CapIdent101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101 CapScaled101 CapPeriodic101 CapCalib101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b s h w t u C E L a d K η δ ρ : R} {μ Z : State R} {c : R×R}
  {i j l : Role}

theorem all_xy (a w s h : R) : ∃ C, Lip C (xy a w s h) := by
  by_cases hp : 0 ≤ w ∧ 0 ≤ h
  · exact ⟨_,lip_xy hp.1 hp.2 a s⟩
  have hz : xy a w s h=fun _ _ => 0 := by
    funext x y
    apply Classical.byContradiction
    intro hn
    unfold xy at hn
    have h₁ := tent_mem (by intro ht; rw [ht] at hn; grind : tent a w x≠0)
    have h₂ := tent_mem (by intro ht; rw [ht] at hn; grind : tent s h y≠0)
    unfold Box at *
    grind
  rw [hz]
  exact ⟨0,CapBoxArea101.lip_const 0⟩

theorem all_zy (a w s h : R) : ∃ C, Lip C (zy a w s h) := by
  obtain ⟨_,hf⟩ := all_xy a w s h
  have hx : Lip 2 (fun x y : R => x+y) := by
    refine ⟨by grind,?_⟩
    intro x y u v b hx hy
    unfold Box at *
    grind
  have hy : Lip 1 (fun _ y : R => y) := by
    refine ⟨by grind,?_⟩
    intro x y u v b hx hy
    unfold Box at *
    grind
  have hxy := chain hx hy hf
  exact ⟨_,hxy⟩

theorem sub (hz : Algebra Z) : CapJet101.Sub Z := by
  intro a w s h
  obtain ⟨_,hx⟩ := all_xy (a-s) w s h
  obtain ⟨_,hy⟩ := all_zy a w s h
  have he : (fun x y => zy a w s h x y-xy (a-s) w s h x y)=
      (fun x y => zy a w s h x y+(-1)*xy (a-s) w s h x y) := by
    funext x y
    grind
  rw [he,hz.add hy (hx.scale _),hz.scale hx]
  grind

theorem dom (hz : Algebra Z) (hp : CapPropagation101.Positive Z) : Dom b Z := by
  intro a w s h hh
  obtain ⟨_,hx⟩ := all_xy 0 (5*b) s h
  obtain ⟨_,hy⟩ := all_xy (a-s) w s h
  obtain ⟨_,hz'⟩ := all_zy a w s h
  have he : CapSlide101.error a w s h =
      (fun x y => zy a w s h x y+(-1)*xy (a-s) w s h x y) := by
    rw [error_id]
    funext x y
    grind
  have hv := hz'.add (hy.scale (-1))
  rw [← he] at hv
  have h₁ := hp (hx.scale (-h)) (hv.scale b) (fun x y => by
    have := (hh x y).1; grind)
  have h₂ := hp (hv.scale b) (hx.scale h) (fun x y => (hh x y).2)
  rw [hz.scale hx,hz.scale hv] at h₁ h₂
  unfold Box
  grind

theorem pos_pull (hp : CapPropagation101.Positive Z) (ht : Chart t u a d L)
    (c : R×R) (hk : 0 ≤ K) :
    CapPropagation101.Positive (pull c t u a d K Z) := by
  intro C E f g hf hg hh
  have h₁ := lip_axis ht.left ht.one c
  have h₂ := lip_axis ht.right ht.two c
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (hp (chain h₁ h₂ hf) (chain h₁ h₂ hg) (fun x y => hh _ _)) hk

structure Setup (η δ r b L : R) (c : R×R) where
  t : Role → R
  a : Role → R
  k : Role → R
  gain : ∀ i, Gain L (a i) (k i)
  room : ∀ i j, i≠j → Room η δ c (t i) (t j)
  safe : Safe r L b η δ

namespace Setup

variable (p : Setup η δ r b L c)

def X (i : Role) := axis c (p.t i) (p.a i)

def projected (Z : State R) (i j : Role) (K : R) :=
  pull c (p.t i) (p.t j) (p.a i) (p.a j) K Z

def Shear (i j l : Role) :=
  ∀ x y, p.X l x y=p.X i x y+p.X j x y

def coeff (i j : Role) :=
  (CapRegular101.weight r*p.k i)*(CapRegular101.weight r*p.k j)

noncomputable def jac (Y : State R) (i j : Role) :=
  p.coeff i j/anchorValue Y c r p.t i j

noncomputable def pair (Y Z : State R) (i j : Role) :=
  form Z (anchorValue Y c r p.t i j) c r p.a p.k p.t i j

theorem chart (hne : i≠j) : Chart (p.t i) (p.t j) (p.a i) (p.a j) L := by
  have h₁ := p.room i j hne
  have h₂ (x : Role) : p.a x≠0 := by have := (p.gain x).abs; have := (p.gain x).pos; grind
  exact ⟨h₁.left,h₁.right,(p.gain i).bound,(p.gain j).bound,
    by have := h₁.gap; have := h₁.width; unfold Box at *; grind,h₂ i,h₂ j⟩

theorem coeff_pos (i j : Role) : 0 < p.coeff i j := by
  have hr : 0 < 8*r := by have := p.safe.1; grind
  have hh : 0 < CapRegular101.weight r := OrderedRing.mul_pos hr hr
  exact OrderedRing.mul_pos (OrderedRing.mul_pos hh (p.gain i).pos)
    (OrderedRing.mul_pos hh (p.gain j).pos)

theorem jac_pos (hg : 0 < anchorValue μ c r p.t i j) : 0 < p.jac μ i j := by
  have hp := p.coeff_pos i j
  have hq : p.jac μ i j*anchorValue μ c r p.t i j=p.coeff i j :=
    Field.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : p.jac μ i j ≤ 0) (by grind : 0 ≤ anchorValue μ c r p.t i j)
  grind

end Setup

namespace Setup
variable (p : Setup η δ r b L c)

theorem pair_xy (hz : Algebra Z) (hne : i≠j) (a w s h : R) :
    p.pair μ Z i j (some (a,w)) (some (s,h))=
    p.projected Z i j (p.jac μ i j) (xy a w s h) := by
  have ch := p.chart hne
  obtain ⟨C,hf⟩ := all_xy a w s h
  have hg := chain (lip_axis ch.left ch.one c) (lip_axis ch.right ch.two c) hf
  have he : fixed c r p.a p.k p.t i j (some (a,w)) (some (s,h))=
      fun x y => p.coeff i j*xy a w s h (p.X i x y) (p.X j x y) := by
    funext x y
    simp only [fixed,profile,target,coeff,xy,X,axis,CapApproach101.offset]
    grind
  unfold X at he
  unfold pair form projected pull jac
  rw [he,hz.scale hg]
  simp only [Field.div_eq_mul_inv]
  grind

theorem area_pair (ha : Accumulates R) (hm : CapBoxArea101.Law μ) (hn : i≠j)
    (hg : 0 < anchorValue μ c r p.t i j)
    {u v : Probe R} (hu : fits b u) (hv : fits b v) :
    p.pair μ μ i j u v=integral u*integral v := by
  have hh : μ (fixed c r p.a p.k p.t i j u v)=
      anchorValue μ c r p.t i j*(integral u*integral v) :=
    limiting ha hm (p.room i j hn) p.safe (p.gain i) (p.gain j) hu hv
  unfold pair form
  rw [hh,Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel (by grind : anchorValue μ c r p.t i j≠0)
  grind

theorem area_xy (ha : Accumulates R) (hm : CapBoxArea101.Law μ) (hn : i≠j)
    (hg : 0 < anchorValue μ c r p.t i j)
    (h₁ : Box (2*b) a) (h₂ : 0 < w) (h₃ : w ≤ 5*b)
    (h₄ : Box (2*b) s) (h₅ : 0 < h) (h₆ : h ≤ 5*b) :
    p.projected μ i j (p.jac μ i j) (xy a w s h)=(w*w)*(h*h) := by
  rw [← p.pair_xy hm.alg hn]
  exact p.area_pair ha hm hn hg (u := some (a,w)) (v := some (s,h))
    ⟨h₁,h₂,h₃⟩ ⟨h₄,h₅,h₆⟩

theorem area (ha : Accumulates R) (hm : CapBoxArea101.Law μ) (hn : i≠j)
    (hg : 0 < anchorValue μ c r p.t i j) :
    Independent b (p.projected μ i j (p.jac μ i j)) ∧
    p.projected μ i j (p.jac μ i j) (xy 0 b 0 b)≠0 := by
  have hb := p.safe.2.1
  have h₀ : Box (2*b) 0 := by unfold Box; grind
  constructor
  · intro a w s h h₁ h₂ h₃ h₄ h₅ h₆
    rw [p.area_xy ha hm hn hg (by unfold Box at *; grind : Box (2*b) a) h₂ (by grind)
      (by unfold Box at *; grind : Box (2*b) s) h₅ (by grind),
      p.area_xy ha hm hn hg h₀ h₂ (by grind) h₀ h₅ (by grind)]
  · rw [p.area_xy ha hm hn hg h₀ hb (by grind) h₀ hb (by grind)]
    have hh := OrderedRing.mul_pos hb hb
    have := OrderedRing.mul_pos hh hh
    grind

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem shear_id (hs : p.Shear i j l) (Z : State R) (K a w s h : R) :
    p.projected Z i j K (zy a w s h)=p.projected Z l j K (xy a w s h) := by
  have he : (fun x y => zy a w s h (p.X i x y) (p.X j x y))=
      (fun x y => xy a w s h (p.X l x y) (p.X j x y)) := by
    funext x y
    rw [hs]
    rfl
  exact congrArg (fun f => K*Z f) he

theorem scale (Z : State R) (i j : Role) {z : R} (hz : 0 < z) (f : Fn R) :
    p.projected Z i j 1 f=z⁻¹*p.projected Z i j z f := by
  have := Field.mul_inv_cancel (by grind : z≠0)
  unfold projected pull
  grind

theorem pos (hz : CapPropagation101.Positive Z) (hn : i≠j) :
    CapPropagation101.Positive (p.projected Z i j 1) :=
  pos_pull hz (p.chart hn) c (by grind)

theorem inv_pos {z : R} (hz : 0 < z) : 0 < z⁻¹ := by
  have := Field.mul_inv_cancel (by grind : z≠0)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : z⁻¹ ≤ 0) (by grind : 0 ≤ z)
  grind

end Setup

namespace Setup

variable (p : Setup η δ r b L c)

theorem equal_jac (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l)
    (hg : 0 < anchorValue μ c r p.t i j) (hg' : 0 < anchorValue μ c r p.t l j) :
    p.jac μ i j=p.jac μ l j := by
  let X := fun (_ w : R) => w*w
  have hb := p.safe.2.1
  have h₁ := p.jac_pos hg
  have h₂ := p.jac_pos hg'
  have h₃ : Algebra (p.projected μ i j 1) := (p.chart hn).algebra hm.alg c _
  have h₄ : CapPropagation101.Positive μ := fun hf hg hh => hm.mono hf hg (fun x y _ => hh x y)
  have hp : CapSlide101.Product b (p.projected μ i j 1) X X X
      (p.jac μ i j)⁻¹ (p.jac μ l j)⁻¹ := by
    refine ⟨inv_pos h₁,sub h₃,dom h₃ (p.pos h₄ hn),?_,?_⟩
    · intro a w s h h₅ h₆ h₇ h₈ h₉ h₁₀
      rw [p.scale μ i j h₁,p.area_xy ha hm hn hg h₅ h₆ h₇ (by unfold Box at *; grind) h₉ (by grind)]
      unfold X
      grind
    · intro a w s h h₅ h₆ h₇ h₈ h₉ h₁₀
      rw [p.shear_id hs,p.scale μ l j h₂,p.area_xy ha hm hl hg' (by unfold Box at *; grind)
        h₆ (by grind) (by unfold Box at *; grind) h₉ (by grind)]
      unfold X
      grind
  have h₅ : Box b 0 := by unfold Box; grind
  have hy : Support b X 0 := fun _ hh _ => OrderedRing.mul_pos hh hh
  have h₆ := product_id hp hy h₅ hb (by grind) h₅
  unfold X at h₆
  have h₇ : (p.jac μ i j)⁻¹=(p.jac μ l j)⁻¹ :=
    cancel (OrderedRing.mul_pos hb hb) (by grind)
  have h₈ := Field.mul_inv_cancel (by grind : p.jac μ i j≠0)
  have h₉ := Field.mul_inv_cancel (by grind : p.jac μ l j≠0)
  rw [h₇] at h₈
  exact cancel (inv_pos h₂) (by grind)

theorem identifies (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hz : Algebra Z) (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l)
    (hg : 0 < anchorValue μ c r p.t i j) (hg' : 0 < anchorValue μ c r p.t l j) :
    Identifies b (p.projected Z i j (p.jac μ i j)) (p.pair μ Z i j) (p.pair μ Z l j) := by
  intro a w s h _ _ _ _ _ _
  constructor
  · exact (p.pair_xy hz hn a w s h).symm
  · rw [p.shear_id hs,p.equal_jac ha hm hn hl hs hg hg',p.pair_xy hz hl]

theorem positive_identifies (hz : Algebra Z) (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l)
    (hg : 0 < anchorValue Z c r p.t i j) (hg' : 0 < anchorValue Z c r p.t l j) :
    Identifies b (p.projected Z i j 1)
      (fun u v => (p.jac Z i j)⁻¹*p.pair Z Z i j u v)
      (fun u v => (p.jac Z l j)⁻¹*p.pair Z Z l j u v) := by
  intro a w s h _ _ _ _ _ _
  dsimp only
  constructor
  · rw [p.scale Z i j (p.jac_pos hg),p.pair_xy hz hn]
  · rw [p.shear_id hs,p.scale Z l j (p.jac_pos hg'),p.pair_xy hz hl]

end Setup


end CapIdent101

#print axioms CapIdent101.sub
#print axioms CapIdent101.dom
#print axioms CapIdent101.Setup.chart
#print axioms CapIdent101.Setup.pair_xy
#print axioms CapIdent101.Setup.area
#print axioms CapIdent101.Setup.equal_jac
#print axioms CapIdent101.Setup.identifies
#print axioms CapIdent101.Setup.positive_identifies
