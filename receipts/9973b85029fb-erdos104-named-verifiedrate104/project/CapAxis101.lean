import CapPattern101

/-!
# Four limiting directions, normalized after angular selection

Order them x < v < z < y. Use the two exterior directions for X,Y;
the direction z gives X+Y and the direction v gives X+qY with 0<q<1.
All four multipliers are positive and uniformly bounded both ways.
-/
namespace CapAxis101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapCalib101 CapIdent101 CapPattern101
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b L η δ x y v z : R} {c : R×R} {t : Role → R}

def scale (η : R) := 2+η⁻¹

theorem scale_low (hη : 0 < η) : 2 ≤ scale η := by
  have := Setup.inv_pos hη
  unfold scale
  grind

theorem gain (hη : 0 < η) (hx : 4*η ≤ x) (hx' : x ≤ 2) : Gain (scale η) x x := by
  have h₀ := scale_low hη
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx (by grind : 0 ≤ scale η)
  have h₂ := Field.mul_inv_cancel (by grind : η≠0)
  have h₃ : scale η*(4*η)=8*η+4 := by unfold scale; grind
  exact ⟨by grind,by grind,.inl rfl,by grind,by grind⟩

theorem interpolate (hx : x<v) (hv : v<z) (hy : z<y) :
    ∃ k q : R, y-z ≤ k ∧ k ≤ y-x ∧ 0 < q ∧ q < 1 ∧
      k=(y-z)+q*(z-x) ∧ k*v=(y-z)*x+q*(z-x)*y := by
  let k := (y-z)*(y-x)/(y-v)
  have hk : k*(y-v)=(y-z)*(y-x) := Field.div_mul_cancel (by grind)
  have h₁ : y-z < k := by
    have := OrderedRing.mul_pos (by grind : 0 < y-z) (by grind : 0 < v-x)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : k ≤ y-z) (by grind : 0 ≤ y-v)
    grind
  have h₂ : k < y-x := by
    have := OrderedRing.mul_pos (by grind : 0 < z-v) (by grind : 0 < y-x)
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : y-x ≤ k) (by grind : 0 ≤ y-v)
    grind
  let q := (k-(y-z))/(z-x)
  have hq : q*(z-x)=k-(y-z) := Field.div_mul_cancel (by grind)
  have h₃ : 0 < q := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : q ≤ 0) (by grind : 0 ≤ z-x)
    grind
  have h₄ : q < 1 := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : 1 ≤ q) (by grind : 0 ≤ z-x)
    grind
  have := congrArg (fun x => x*y) hq
  exact ⟨k,q,by grind,by grind,h₃,h₄,by grind,by grind⟩

def Separated (η : R) (t : Role → R) :=
  (∀ i, Box 1 (t i)) ∧ ∀ i j, i≠j → ¬Box (4*η) (t i-t j)

structure Model (p : Setup η δ r b L c) where
  i : Role
  j : Role
  l : Role
  o : Role
  q : R
  outer : i≠j
  first : l≠j
  second : l≠i
  third : o≠j
  fourth : o≠i
  shear : p.Shear i j l
  other : CapPattern101.fourth p i j o q
  small : 0 < q
  large : q < 1

theorem normalize (hη : 0 < η) (h : Separated η t) (hc : Inside δ c)
    (hs : Safe r (scale η) b η δ) :
    ∃ p : Setup η δ r b (scale η) c, p.t=t ∧ Nonempty (Model p) := by
  let U : Quad Role := ⟨.A,.B,.C,.D⟩
  have hi (i j : Role) (_ : U.Uses i) (_ : U.Uses j) (he : t i=t j) : i=j := by
    apply Classical.byContradiction
    intro hn
    exact h.2 i j hn (by unfold Box; grind)
  obtain ⟨w,_,hw⟩ := sort_four U (by simp [U,Quad.Distinct]) hi
  let i := w.a
  let j := w.d
  let l := w.c
  let o := w.b
  have h₀ : t i<t o ∧ t o<t l ∧ t l<t j := hw
  have h₁ : i≠j := by grind
  have h₂ : l≠j := by grind
  have h₃ : l≠i := by grind
  have h₄ : o≠j := by grind
  have h₅ : o≠i := by grind
  have h₆ : o≠l := by grind
  obtain ⟨k,q,hk,hk',hq,hq',he,he'⟩ := interpolate h₀.1 h₀.2.1 h₀.2.2
  let a := fun v => if v=i then t j-t l else if v=j then t l-t i else if v=l then t j-t i else k
  have h₇ : 4*η ≤ t j-t l := by have := h.2 l j h₂; unfold Box at *; grind
  have h₈ : 4*η ≤ t l-t i := by have := h.2 l i h₃; unfold Box at *; grind
  have h₉ : t j-t i ≤ 2 := by have := h.1 j; have := h.1 i; unfold Box at *; grind
  have h₁₀ (u : Role) : Gain (scale η) (a u) (a u) := by
    apply gain hη <;> unfold a <;> split <;> try split <;> try split
    all_goals grind
  let p : Setup η δ r b (scale η) c :=
    ⟨t,a,a,h₁₀,fun i j hh => ⟨hη,hc,h.1 i,h.1 j,h.2 i j hh⟩,hs⟩
  refine ⟨p,rfl,⟨i,j,l,o,q,h₁,h₂,h₃,h₄,h₅,?_,?_,hq,hq'⟩⟩
  · intro x y
    simp only [p,Setup.X,axis,proj,a,if_pos,if_neg h₂,if_neg h₃,if_neg (Ne.symm h₁)]
    grind
  · intro x y
    simp only [p,Setup.X,axis,proj,a,if_pos,if_neg h₄,if_neg h₅,if_neg h₆,if_neg (Ne.symm h₁)]
    have := congrArg (fun u => u*(x-c.1)) he'
    have := congrArg (fun u => u*(y-c.2)) he
    grind

variable {V I : Type} {A : R} {D m m₀ : Nat}

theorem selected (p : Batch V I R η A D m m₀) (i : Role) :
    ∃ z, Band η p.v.z p.v.X i z ∧ 0 < p.H i (p.v.X z) := by
  apply Classical.byContradiction
  intro hn
  have hh : p.read i none=0 := by
    unfold Batch.read response CapSlice101.total weightedLines
    rw [mass_congr _ (g := fun _ => 0) ?_, mass_zero]
    intro z hz
    have h₁ : Band η p.v.z p.v.X i z := ((mem_choose _ _).mp hz).2
    have h₂ := p.nonneg i (p.v.X z)
    have he : p.H i (p.v.X z)=0 := by
      apply Classical.byContradiction
      intro hy
      exact hn ⟨z,h₁,by grind⟩
    unfold tube
    rw [he]
    grind
  have := p.den_pos i i
  rw [Batch.den,hh] at this
  grind

theorem finite_gaps (p : Batch V I R η A D m m₀) {d : R}
    (h : ∀ i j z, 0 < p.weight i j z →
      Box d (p.v.X z.1-t i) ∧ Box d (p.v.X z.2-t j)) :
    (∀ i, Box (1+d) (t i)) ∧ ∀ i j, i≠j → ¬Box (4*η-2*d) (t i-t j) := by
  constructor
  · intro i
    obtain ⟨x,hx,hx'⟩ := selected p i
    have := (h i i (x,x) (OrderedRing.mul_pos hx' hx')).1
    have := hx.1
    unfold Box at *
    grind
  · intro i j hn
    obtain ⟨x,hx,hx'⟩ := selected p i
    obtain ⟨y,hy,hy'⟩ := selected p j
    have := h i j (x,y) (OrderedRing.mul_pos hx' hy')
    have := band_sep p.v.frame.apart p.v.frame.width hx hy hn
    unfold Box at *
    grind

theorem separated (S : Nat → Batch V I R η A D m m₀)
    {w : Nat → R} {picks : Nat → Role → R}
    (hw : Tends w 0)
    (hp : ∀ i, Tends (fun n => picks n i) (t i))
    (h : ∀ n i, (S n).H i=window (picks n i) (w n)) :
    Separated (η/2) t := by
  have hh (e : R) (he : 0 < e) :
      (∀ i, Box (1+3*e) (t i)) ∧ ∀ i j, i≠j → ¬Box (4*η-2*(3*e)) (t i-t j) := by
    obtain ⟨P,hP⟩ := hw e he
    obtain ⟨A₁,h₁⟩ := hp .A e he
    obtain ⟨A₂,h₂⟩ := hp .B e he
    obtain ⟨A₃,h₃⟩ := hp .C e he
    obtain ⟨A₄,h₄⟩ := hp .D e he
    let n := P+A₁+A₂+A₃+A₄
    have hw' := hP n (by unfold n;omega)
    have hl (i : Role) : Box e (picks n i-t i) := by
      cases i
      · exact h₁ n (by unfold n;omega)
      · exact h₂ n (by unfold n;omega)
      · exact h₃ n (by unfold n;omega)
      · exact h₄ n (by unfold n;omega)
    apply finite_gaps (S n)
    intro i j z hz
    unfold Batch.weight at hz
    rw [h,h] at hz
    have := window_support (by intro he'; rw [he'] at hz; grind :
      window (picks n i) (w n) ((S n).v.X z.1)≠0)
    have := window_support (by intro he'; rw [he'] at hz; grind :
      window (picks n j) (w n) ((S n).v.X z.2)≠0)
    have := hl i
    have := hl j
    unfold Box at *
    grind
  have hη := (S 0).v.frame.width
  constructor
  · intro i
    unfold Box
    constructor
    · apply Classical.byContradiction
      intro hn
      have hd := CapContract101.quarter_width (-(t i)-1)
      have := (hh ((-(t i)-1)/4) (by grind)).1 i
      unfold Box at *
      grind
    · apply Classical.byContradiction
      intro hn
      have hd := CapContract101.quarter_width (t i-1)
      have := (hh ((t i-1)/4) (by grind)).1 i
      unfold Box at *
      grind
  · intro i j hn
    have := halve η
    have := CapContract101.quarter_width η
    have := (hh (η/4) (by grind)).2 i j hn
    unfold Box at *
    grind


end CapAxis101

#print axioms CapAxis101.gain
#print axioms CapAxis101.interpolate
#print axioms CapAxis101.normalize
#print axioms CapAxis101.selected
#print axioms CapAxis101.finite_gaps
#print axioms CapAxis101.separated
