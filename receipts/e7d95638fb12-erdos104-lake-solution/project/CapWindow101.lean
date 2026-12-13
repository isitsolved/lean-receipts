import CapBump101

/-!
# One angular window for each role, independent of the partner

For each positive small width there is a finite covering list common to
all the finite configurations. Each selected window has anchor mass at
least width / list-size times the unrestricted anchor mass. The same
four selections control every regularized offset-product comparison,
even on a new interior strip.
-/
namespace CapWindow101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a root : Tag} {i j : Role} {B C E M : R} {L G : Tag → R}
  {f g H K : R → R} {u c z : R×R} {w ε r : R} {Z : List R}

noncomputable def full (x : R) := mask (Box 1 x) (1:R)

theorem full_slope : Slope (full (R := R)) 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [full,mask_false (by unfold Box; grind : ¬ Box 1 (2:R))]
  · intro x hx
    rw [full,mask_true hx]
    unfold Box
    grind
  · intro x y hx hy h
    rw [full,full,mask_true hx,mask_true hy]
    unfold Box
    grind

theorem pick (l : List V) (X : V → R) (g : V → R)
    (hx : ∀ u ∈ l, Box 1 (X u)) (hg : ∀ u ∈ l, 0 ≤ g u)
    (hw : 0 < w) (hz : 0 < Z.length) (hc : ∀ t, Box 1 t → ∃ b ∈ Z, Box w (t-b)) :
    ∃ b ∈ Z, w*mass l (fun u => full (X u)*g u) ≤
      cnt R Z.length*mass l (fun u => window b w (X u)*g u) := by
  let val := fun b u => window b w (X u)*g u
  let F := fun b => mass l (val b)
  obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos hz
  obtain ⟨a,ha,_,hmax⟩ := last_of_list Z F (fun _ => True) ⟨b,hb,True.intro⟩
  have hm := mass_le Z (f := F) (g := fun _ => F a) (fun b hb => hmax b hb True.intro)
  rw [mass_const] at hm
  refine ⟨a,ha,Std.IsPreorder.le_trans _ _ _ ?_ hm⟩
  unfold F
  rw [swap_mass,← mass_mul]
  apply mass_le
  intro u hu
  obtain ⟨s,hs,ht⟩ := hc _ (hx u hu)
  have hp := one_term (l := Z) (f := fun b => val b u)
    (fun b _ => OrderedRing.mul_nonneg (window_nonneg b hw _) (hg u hu)) hs
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (window_high hw (hx u hu) ht) (hg u hu)
  rw [full,mask_true (hx u hu)]
  unfold val at *
  grind

noncomputable def response (p : Prepared v) (a : Tag) (c : R×R)
    (i : Role) (H f : R → R) := total p a i (tube H f c)

theorem choose_all (p : Prepared v) (a : Tag) (c : R×R)
    (hf : ∀ x, 0 ≤ f x) (hw : 0 < w) (hz : 0 < Z.length)
    (hc : ∀ t, Box 1 t → ∃ b ∈ Z, Box w (t-b)) :
    ∃ picks : Role → R, ∀ i, picks i ∈ Z ∧ w*response p a c i full f ≤
      cnt R Z.length*response p a c i (window (picks i) w) f := by
  have h (i : Role) : ∃ t ∈ Z, w*response p a c i full f ≤
      cnt R Z.length*response p a c i (window t w) f := by
    let Y := moved (tile p.J 0 a) v.X v.Y
    let l := lines v.input.s η v.z v.X i
    exact pick l v.X (fun u => f (Y u-proj (v.X u) c))
      (fun u hu => ((mem_choose _ _).mp hu).2.1)
      (fun _ _ => hf _) hw hz hc
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

noncomputable def anchor (r : R) := bump r 0 (8*r)

theorem anchor_shape (hr : 0 < r) : Shape (anchor r) (8*r+2*r+8+6/r) :=
  shape hr (by grind) 0

theorem anchor_nonneg (hr : 0 < r) (x : R) : 0 ≤ anchor r x :=
  bump_nonneg hr (by grind) 0 x

theorem anchor_support (hr : 0 < r) {x : R} (hx : anchor r x≠0) : Box (9*r) x := by
  have := bump_support hr (by grind : 0 ≤ 8*r) hx
  unfold Box at *
  grind

theorem anchor_size (hr : 0 < r) (x : R) : anchor r x ≤ 10*r := by
  have := bump_approx hr (by grind : 0 ≤ 8*r) 0 x
  have := tent_bounds (by grind : 0 ≤ 8*r) 0 x
  unfold Box anchor at *
  grind

theorem anchor_high (hr : 0 < r) {x : R} (hx : Box (2*r) x) : 4*r ≤ anchor r x := by
  have h₁ := bump_approx hr (by grind : 0 ≤ 8*r) 0 x
  have h₂ : 6*r ≤ tent 0 (8*r) x := by
    apply tent_high <;> try unfold Box at *
    all_goals grind
  unfold Box anchor at *
  grind

def localTest (p : Prepared v) (a : Tag) (c : R×R) (r : R) (u : V×V) :=
  Near r (norm (tile p.J 0 a) (v.pt u)) c

noncomputable def localCount (p : Prepared v) (a : Tag) (c : R×R) (r : R) :=
  cnt R (choose (tileAtoms p a) (localTest p a c r)).length

theorem compare_inner (p : Prepared v) (a : Tag) (c : R×R) (hr : 0 < r)
    {x y : R} (hx : Box 1 x) (hy : Box 1 y) :
    let K := kernel (tube full (anchor r) c) (tube full (anchor r) c) (tile p.J 0 a)
    let val := counts p a*mean (tileAtoms p a) (fun u => K (v.pt u) x y)
    16*r*r*localCount p a c r ≤ val ∧ val ≤ 100*r*r*counts p a := by
  let T := tile p.J 0 a
  let F := fun u : V×V => proj x (norm T (v.pt u))-proj x c
  let G := fun u : V×V => proj y (norm T (v.pt u))-proj y c
  change 16*r*r*localCount p a c r ≤ counts p a*mean _ _ ∧ _ ≤ _
  have he : counts p a*mean (tileAtoms p a) (fun u =>
      kernel (tube full (anchor r) c) (tube full (anchor r) c) T (v.pt u) x y) =
      mass (tileAtoms p a) (fun u => anchor r (F u)*anchor r (G u)) := by
    change cnt R (tileAtoms p a).length * _=_
    rw [expand_mean]
    apply mass_congr
    intro u _
    unfold kernel tube F G full
    rw [mask_true hx,mask_true hy]
    grind
  rw [he]
  constructor
  · have hh : 16*r*r*localCount p a c r = mass (tileAtoms p a)
        (fun u => mask (localTest p a c r u) (16*r*r)) := by
      rw [← mass_choose,mass_const]
      unfold localCount
      grind
    rw [hh]
    apply mass_le
    intro u _
    by_cases ht : localTest p a c r u
    · rw [mask_true ht]
      have hf : 4*r ≤ anchor r (F u) := anchor_high hr (proj_near ht hx)
      have hg : 4*r ≤ anchor r (G u) := anchor_high hr (proj_near ht hy)
      have := mul_le (by grind : 0 ≤ 4*r) (by grind : 0 ≤ 4*r) hf hg
      grind
    · rw [mask_false ht]
      exact OrderedRing.mul_nonneg (anchor_nonneg hr _) (anchor_nonneg hr _)
  · have hh : mass (tileAtoms p a) (fun _ => 100*r*r)=100*r*r*counts p a := by
      rw [mass_const]
      change counts p a*(100*r*r)=_
      grind
    rw [← hh]
    apply mass_le
    intro u _
    have := mul_le (anchor_nonneg hr (F u)) (anchor_nonneg hr (G u))
      (anchor_size hr _) (anchor_size hr _)
    grind

noncomputable def nPair (p : Prepared v) (a : Tag) (i j : Role) :=
  cnt R (pairs v.input.s η v.z v.X v.Y (Half (tile p.J 0 a)) i j).length

theorem baseline_bounds (p : Prepared v) (a : Tag) (i j : Role) (c : R×R) (hr : 0 < r) :
    let val := counts p a * baseline p a i j (tube full (anchor r) c) (tube full (anchor r) c)
    16*r*r*localCount p a c r*nPair p a i j ≤ val ∧
    val ≤ 100*r*r*counts p a*nPair p a i j := by
  let T := tile p.J 0 a
  let l := pairs v.input.s η v.z v.X v.Y (Half T) i j
  let K := kernel (tube full (anchor r) c) (tube full (anchor r) c) T
  let H := fun b : V×V => counts p a*mean (tileAtoms p a) (fun u =>
      K (v.pt u) (v.X b.1) (v.X b.2))
  have hh (b : V×V) (hb : b ∈ l) : 16*r*r*localCount p a c r ≤ H b ∧
      H b ≤ 100*r*r*counts p a := by
    have h₁ : Family η v.z v.X i j b := ((mem_choose _ _).mp hb).2
    exact compare_inner p a c hr h₁.1.1 h₁.2.1
  have hl := mass_le l (f := fun _ => 16*r*r*localCount p a c r) (g := H) (fun b hb => (hh b hb).1)
  have hu := mass_le l (f := H) (g := fun _ => 100*r*r*counts p a) (fun b hb => (hh b hb).2)
  rw [mass_const] at hl hu
  have he : counts p a * baseline p a i j (tube full (anchor r) c) (tube full (anchor r) c) =
      mass l H := by unfold baseline; rw [← mass_mul]
  rw [he]
  change nPair p a i j*(16*r*r*localCount p a c r) ≤ mass l H at hl
  change mass l H ≤ nPair p a i j*(100*r*r*counts p a) at hu
  grind

def Select (p : Prepared v) (a : Tag) (c : R×R) (r w : R) (Z : List R) (picks : Role → R) :=
  ∀ i, picks i ∈ Z ∧ w*response p a c i full (anchor r) ≤
    cnt R Z.length*response p a c i (window (picks i) w) (anchor r)

theorem empirical_anchor (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hb : Before i j) (hc : Inside δ c) (hh : 0 < counts p a)
    (hr : 0 < r) (hr' : 9*r ≤ η*δ) :
    let err := response p a c i full (anchor r) * response p a c j full (anchor r) -
      baseline p a i j (tube full (anchor r) c) (tube full (anchor r) c)
    let U := 2*(5*(8*r+2*r+8+6/r))*(5*(8*r+2*r+8+6/r))
    err*err ≤ 18*U*U*counts p a*G a := by
  have hh' (x : R) (hx : anchor r x≠0) : Box (η*δ) x := by
    have := anchor_support hr hx
    unfold Box at *
    grind
  have he := empirical ha hs hb hc hh full_slope (anchor_shape hr) hh' full_slope (anchor_shape hr) hh'
  have ht : (5:R)*1=5 := by grind
  rw [ht] at he
  exact he

def Valid (η δ W ε s u : R) := 4*ε ≤ u ∧ u ≤ W ∧ Box (η*δ-u-ε) s

theorem valid_offset {W s u : R} (h : Valid η δ W ε s u) (he : 0 < ε) :
    ∀ x, bump ε s u x ≠ 0 → Box (η*δ) x := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₄ := bump_support he (by grind : 0 ≤ u) hx
  unfold Box at *
  grind

def Estimates (p : Prepared v) (a : Tag) (G : Tag → R)
    (w : R) (picks : Role → R) :=
  ∀ i j, Before i j → ∀ (z : R×R) (δ W ε s u t b : R),
    Inside δ z → 0 < ε → Valid η δ W ε s u → Valid η δ W ε t b →
    let F := tube (window (picks i) w) (bump ε s u) z
    let H := tube (window (picks j) w) (bump ε t b) z
    let err := total p a i F * total p a j H - baseline p a i j F H
    let M := W+2*ε+8+6/ε
    let U := 2*(5*M)*(5*M)
    err*err ≤ 18*U*U*counts p a*G a

theorem windows (ha : Accumulates R) (hw : 0 < w) (hw' : 2*w ≤ 1) :
    ∃ Z : List R, 0 < Z.length ∧
      ∀ {v : View V I R η A D d m₀} (p : Prepared v) (a : Tag)
        (L G : Tag → R) (c : R×R) (r : R),
      0 < r → 0 < counts p a → Futures (counts p) p.E (tileScore p) L G →
      ∃ picks : Role → R, Select p a c r w Z picks ∧ Estimates p a G w picks := by
  obtain ⟨Z,hz,hc⟩ := grid_cover ha hw
  refine ⟨Z,hz,?_⟩
  intro v p a L G c r hr hh hs
  obtain ⟨picks,hp⟩ := choose_all p a c (anchor_nonneg hr) hw hz hc
  refine ⟨picks,hp,?_⟩
  intro i j hb z δ W ε s u t b hi he hv hv'
  have hh' := empirical ha hs hb hi hh (window_slope (picks i) hw hw')
    (shape_upto he hv.1 hv.2.1 s) (valid_offset hv he)
    (window_slope (picks j) hw hw') (shape_upto he hv'.1 hv'.2.1 t) (valid_offset hv' he)
  rw [show (5:R)*1=5 by grind] at hh'
  exact hh'

end CapWindow101

#print axioms CapWindow101.pick
#print axioms CapWindow101.choose_all
#print axioms CapWindow101.anchor_shape
#print axioms CapWindow101.anchor_high
#print axioms CapWindow101.baseline_bounds
#print axioms CapWindow101.empirical_anchor
#print axioms CapWindow101.valid_offset
#print axioms CapWindow101.windows
