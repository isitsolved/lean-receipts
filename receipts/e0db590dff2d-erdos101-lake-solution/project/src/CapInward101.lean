import CapFirst101
import CapSigned101

/-!
# All four roles give inward cross-pairs with uniform room

At any point of the closed normalized square, reflect each axis toward
the center. Choose two roles with negative reflected slopes for the
projection and two with positive reflected slopes. Every mixed product
between narrow strips at z and strips at c, a diagonal translate of z,
is strictly interior. No angular partition is needed.
-/
namespace CapInward101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}
open CapBoxArea101 CapCellMean101 CapDiscrepancy101 CapCut101 CapCollar101
  CapSigned101 CapWindow101 CapScalar101 CapBump101 CapActive101 
variable {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
  {i j l : Role} {s t x y u v' h w τ ρ ε : R} {z c q : R×R}


structure Step (η w : R) : Prop where
  pos : 0<w
  short : 16*w ≤ 1
  small : 16*w ≤ η

theorem step_exists (hη : 0<η) : ∃ w, Step η w := by
  obtain ⟨u,hu,hu'⟩ : ∃ u:R, 0<u ∧ u≤1 ∧ u≤η := by
    by_cases hs : η≤1
    · exact ⟨η,hη,hs,by grind⟩
    exact ⟨1,by grind,by grind,by grind⟩
  have := Field.div_mul_cancel (x:=u) (by grind : (16:R)≠0)
  exact ⟨u/16,by constructor <;> grind⟩

theorem Step.square (hw : Step η w) : 0<w*w ∧ 16*(w*w)≤w := by
  have hp := hw.pos
  have := OrderedRing.mul_le_mul_of_nonneg_right hw.short (by grind : 0≤w)
  exact ⟨OrderedRing.mul_pos hp hp,by grind⟩

def Dir (x s : R) := (s=1 ∧ 0≤x ∧ 2*x≤1) ∨ (s= -1 ∧ 1≤2*x ∧ x≤1)

theorem toward (hx : 0≤x) (hx' : x≤1) : ∃ s, Dir x s := by
  by_cases h : 2*x≤1
  · exact ⟨1,Or.inl ⟨rfl,hx,h⟩⟩
  exact ⟨-1,Or.inr ⟨rfl,by grind,hx'⟩⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Dir.sign (hd : Dir x s) : s=1 ∨ s= -1 :=
  hd.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem Dir.deep (hd : Dir x s) (hl : h≤s*(y-x)) (hu : 4*(s*(y-x))≤1) :
    h≤y ∧ y+h≤1 := by
  rcases hd with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> grind

def shifted (z : R×R) (s t w : R) := (z.1+s*w,z.2+t*w)

theorem shifted_inside (hw : Step η w) (hx : Dir z.1 s) (hy : Dir z.2 t) :
    Inside (w*w) (shifted z s t w) := by
  have hs := hx.sign
  have ht := hy.sign
  have := hw.short
  obtain ⟨hp,hb⟩ := hw.square
  have h₁ : s*((shifted z s t w).1-z.1)=w := by rcases hs with rfl|rfl <;> unfold shifted <;> grind
  have h₂ : t*((shifted z s t w).2-z.2)=w := by rcases ht with rfl|rfl <;> unfold shifted <;> grind
  obtain ⟨ha,ha'⟩ := hx.deep (y:=(shifted z s t w).1) (h:=w*w) (by grind) (by grind)
  exact ⟨hp,ha,ha',hy.deep (by grind) (by grind)⟩

theorem inward_range (hw : Step η w)
    (ha : 2*η≤x) (ha' : x≤1) (hb : 2*η≤y) (hb' : y≤1)
    (h₁ : Box (w*w) (v'-x*u)) (h₂ : Box (w*w) (v'+y*u-(1+y)*w)) :
    w*w≤u ∧ 4*u≤1 ∧ w*w≤v' ∧ 4*v'≤1 := by
  have hp := hw.pos
  have hs := hw.small
  have hq := hw.short
  have hsq := hw.square
  have ha₀ : 0≤x := by grind
  have hb₀ : 0≤y := by grind
  have hp₀ : 0≤w := by grind
  have h₃ := OrderedRing.mul_nonneg hb₀ hp₀
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hb' hp₀
  unfold Box at h₁ h₂
  have h₅ : w≤4*u := by
    apply Classical.byContradiction
    intro h
    have h₆ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 4*u≤w) ha₀
    have h₇ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 4*u≤w) hb₀
    have h₈ := OrderedRing.mul_le_mul_of_nonneg_right ha' hp₀
    grind
  have h₆ : 8*u≤1 := by
    apply Classical.byContradiction
    intro h
    have h₇ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1≤8*u) ha₀
    have h₈ := OrderedRing.mul_nonneg hb₀ (by grind : 0≤u)
    grind
  have h₇ := mul_le (by grind : 0≤32*w) hp₀ (by grind : 32*w≤x) h₅
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_right ha' (by grind : 0≤u)
  grind

def Into (v : View V I R η A D d m₀) (i : Role) (s t : R) :=
  ∀ a, Band η v.z v.X i a → 2*η≤ -(s*t*v.X a)

def Out (v : View V I R η A D d m₀) (i : Role) (s t : R) :=
  ∀ a, Band η v.z v.X i a → 2*η≤s*t*v.X a

structure Choice (v : View V I R η A D d m₀) (s t : R) (i j u l : Role) : Prop where
  ij : Before i j
  ul : Before u l
  iu : i≠u
  jl : j≠l
  inward1 : Into v i s t
  inward2 : Into v j s t
  outward1 : Out v u s t
  outward2 : Out v l s t

theorem sort {i j : Role} (hne : i≠j) : Before i j ∨ Before j i := by
  cases i <;> cases j <;> simp [Before] at *

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem select_pairs {u : Role} (h : i≠j) (h' : u≠l) (hu : i≠u) (hl : i≠l)
    (hu' : j≠u) (hl' : j≠l) (hi : Into v i s t) (hj : Into v j s t)
    (hv : Out v u s t) (hw : Out v l s t) :
    ∃ i j u l, Choice v s t i j u l := by
  rcases sort h with h|h <;> rcases sort h' with h'|h'
  · exact ⟨i,j,u,l,h,h',hu,hl',hi,hj,hv,hw⟩
  · exact ⟨i,j,l,u,h,h',hl,hu',hi,hj,hw,hv⟩
  · exact ⟨j,i,u,l,h,h',hu',hl,hj,hi,hv,hw⟩
  · exact ⟨j,i,l,u,h,h',hl',hu,hj,hi,hw,hv⟩

theorem choose_pairs (h : Signed η v.z) (hx : Dir z.1 s) (hy : Dir z.2 t) :
    ∃ i j u l, Choice v s t i j u l := by
  obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hq
  have he : s*t=1 ∨ s*t= -1 := by
    rcases hx.sign with rfl|rfl <;> rcases hy.sign with rfl|rfl <;> grind
  rcases he with he|he
  · refine select_pairs hab hcd hac had hbc hbd ?_ ?_ ?_ ?_
    all_goals intro e hv; rw [he]; have := hv.2; unfold Box at *; grind
  · refine select_pairs hcd hab (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd)
      ?_ ?_ ?_ ?_
    all_goals intro e hv; rw [he]; have := hv.2; unfold Box at *; grind

theorem crossed (hw : Step η w) (hx : Dir z.1 s) (hy : Dir z.2 t)
    (ha : 2*η≤ -(s*t*x)) (ha' : Box 1 x) (hb : 2*η≤s*t*y) (hb' : Box 1 y)
    (h₁ : Box (w*w) (proj x q - proj x z))
    (h₂ : Box (w*w) (proj y q - proj y (shifted z s t w))) :
    Inside (w*w) q := by
  have h₃ : -(s*t*x)≤1 := by
    unfold Box at ha'
    rcases hx.sign with rfl|rfl <;> rcases hy.sign with rfl|rfl <;> grind
  have h₄ : s*t*y≤1 := by
    unfold Box at hb'
    rcases hx.sign with rfl|rfl <;> rcases hy.sign with rfl|rfl <;> grind
  have h₅ := inward_range (u:=s*(q.1-z.1)) (v':=t*(q.2-z.2)) hw ha h₃ hb h₄
  have hr := h₅ (by
    unfold Box proj at *
    rcases hx.sign with rfl|rfl <;> rcases hy.sign with rfl|rfl <;> grind) (by
    unfold Box proj shifted at *
    rcases hx.sign with rfl|rfl <;> rcases hy.sign with rfl|rfl <;> grind)
  exact ⟨hw.square.1,(hx.deep hr.1 hr.2.1).1,(hx.deep hr.1 hr.2.1).2,hy.deep hr.2.2.1 hr.2.2.2⟩

def SafeMix (v : View V I R η A D d m₀) (i j : Role) (z c : R×R) (δ : R) :=
  ∀ x y, Band η v.z v.X i x → Band η v.z v.X j y → ∀ q,
  Box δ (proj (v.X x) q-proj (v.X x) z) → Box δ (proj (v.X y) q-proj (v.X y) c) →
    Inside δ q

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem SafeMix.symm (h : SafeMix v i j z c δ) : SafeMix v j i c z δ :=
  fun x y hx hy q h₁ h₂ => h y x hy hx q h₂ h₁

theorem cross_pair (hw : Step η w) (hz : CapApproach101.unit z.1 z.2)
    (h : Signed η v.z) :
    ∃ c, Inside (w*w) c ∧ ∃ i j u l, Before i j ∧ Before u l ∧ i≠u ∧ j≠l ∧
      SafeMix v i u z c (w*w) ∧ SafeMix v j l z c (w*w) := by
  obtain ⟨s,hx⟩ := toward hz.1 hz.2.1
  obtain ⟨t,hy⟩ := toward hz.2.2.1 hz.2.2.2
  obtain ⟨i,j,u,l,hp⟩ := choose_pairs h hx hy
  refine ⟨_,shifted_inside hw hx hy,i,j,u,l,hp.ij,hp.ul,hp.iu,hp.jl,?_,?_⟩
  · exact fun a b ha hb _ h₁ h₂ =>
      crossed hw hx hy (hp.inward1 a ha) ha.1 (hp.outward1 b hb) hb.1 h₁ h₂
  · exact fun a b ha hb _ h₁ h₂ =>
      crossed hw hx hy (hp.inward2 a ha) ha.1 (hp.outward2 b hb) hb.1 h₁ h₂

end
end CapInward101

#print axioms CapInward101.cross_pair
