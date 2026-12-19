import CapRegular101
import CapPhysical101

/-!
# Position limits under the actual moving probes

The angular windows may approach their limiting slopes arbitrarily
slowly relative to the C1 tangent scale. The only exact area calibration
is at the finite slopes. There is no differentiability in slope here.
-/
namespace CapApproach101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {a k L r b s h M N ε η δ A t d U : R} {u v : Probe R} {f g : R → R}
  {D m m₀ : Nat} {i j : Role} {ρ τ : R} {c : R×R}

def unit (x y : R) := 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1

def offset (c : R×R) (t x y : R) := proj t (x,y)-proj t c

def profile (c : R×R) (t s : R) (f g : R → R) (x y : R) :=
  f (offset c t x y)*g (offset c s x y)

theorem profile_lip (c : R×R) (ht : Box 1 t) (hs : Box 1 s)
    (hf : Bound U f) (hg : Bound U g) :
    Lip (4*U*U) (profile c t s f g) := by
  refine ⟨by have := sq_nonneg U; grind,?_⟩
  intro x y x' y' d hx hy
  have hp (a : R) (ha : Box 1 a) :
      Box (2*d) (offset c a x y-offset c a x' y') := by
    have := box_mul ha hx
    unfold offset proj
    unfold Box at *
    grind
  have h₁ := box_mul (hf.diff _ _ _ (hp t ht)) (hg.size (offset c s x y))
  have h₂ := box_mul (hf.size (offset c t x' y')) (hg.diff _ _ _ (hp s hs))
  unfold profile
  unfold Box at *
  grind

theorem change_offset (hc : Inside δ c) {x y T : R}
    (hxy : unit x y) (ht : Box d (t-T)) :
    Box d (offset c t x y-offset c T x y) := by
  have hb : Box 1 (x-c.1) := by unfold Inside at hc; unfold unit at hxy; unfold Box; grind
  have := box_mul ht hb
  unfold offset proj
  unfold Box at *
  grind

theorem change_axis (hr : 0 < r) (hb : 0 < b)
    (hc : Inside δ c) {x y T : R} (hxy : unit x y) (ht : Box d (t-T))
    (ha : Gain L a k) (he : 0 < ε) (hu : fits b u) :
    Box (weight r*L*(2*ε)+envelope r L b*d)
      (CapRegular101.approx r a k ε u (offset c t x y)-target r a k u (offset c T x y)) := by
  have h₁ := closeness ha he hu r (offset c t x y)
  have h₂ := (target_bound hr ha hb hu).diff _ _ _ (change_offset hc hxy ht)
  unfold Box at *
  grind

def err (r L b ε d : R) :=
  2*envelope r L b*(weight r*L*(2*ε)+envelope r L b*d)

theorem change_profile (hr : 0 < r) (hb : 0 < b)
    (hc : Inside δ c) {x y T S a' k' : R}
    (hxy : unit x y) (ht : Box d (t-T)) (hs : Box d (s-S))
    (ha : Gain L a k) (ha' : Gain L a' k') (he : 0 < ε) (he' : ε ≤ b)
    (hu : fits b u) (hv : fits b v) :
    Box (err r L b ε d)
      (profile c t s (CapRegular101.approx r a k ε u) (CapRegular101.approx r a' k' ε v) x y-
       profile c T S (target r a k u) (target r a' k' v) x y) := by
  have h₁ := box_mul (change_axis hr hb hc hxy ht ha he hu)
    ((finite_bound hr ha' hb he he' hv).size (offset c s x y))
  have h₂ := box_mul ((target_bound hr ha hb hu).size (offset c T x y))
    (change_axis hr hb hc hxy hs ha' he hv)
  unfold profile err
  unfold Box at *
  grind

theorem control {E B : R} (hr : 0 < r) (hb : 0 < b) (hl : 1 ≤ L)
    (he : ε ≤ E) (hs : err r L b 1 3*E ≤ B) :
    err r L b ε (3*E) ≤ B := by
  have h₀ : 0 ≤ weight r := sq_nonneg _
  have h₁ := OrderedRing.mul_nonneg h₀ (by grind : 0 ≤ L)
  have h₂ := (envelope_bounds hr hl hb).1
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left he h₁
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (by grind : 0 ≤ envelope r L b)
  unfold err at *
  grind

abbrev Fn (R : Type) := R → R → R
abbrev State (R : Type) := Fn R → R

noncomputable def sample (p : Batch V I R η A D m m₀) (f : Fn R) :=
  mean (tileAtoms p.p p.root) fun z =>
    let t := norm (tile p.p.J 0 p.root) (p.v.pt z)
    f t.1 t.2

noncomputable def actual (p : Batch V I R η A D m m₀)
    (i j : Role) (u v : Probe R) (z : V×V) :=
  profile p.c (p.v.X z.1) (p.v.X z.2) (p.test i u) (p.test j v)

theorem exact_sample (p : Batch V I R η A D m m₀)
    (i j : Role) (u v : Probe R) (z : V×V) :
    sample p (actual p i j u v z) = p.projected i j u v z := by
  rfl

def Follows (Y : Nat → State R) (Z : State R) :=
  ∀ C f, Lip C f → ∀ ε : R, 0 < ε →
    ∃ E : R, 0 < E ∧ ∃ N, ∀ n, N ≤ n → ∀ g, Lip C g →
      (∀ x y, unit x y → Box E (g x y-f x y)) → Box ε (Y n g-Z f)

variable (S : Nat → Batch V I R η A D m m₀)
  {a k t : Role → R} {w N ε : Nat → R} {picks : Nat → Role → R}

structure Tracks (S : Nat → Batch V I R η A D m m₀)
    (c : R×R) (L r b : R) (a k t : Role → R) : Prop where
  center : ∀ n, (S n).c=c
  anchor : 0 < r
  localRadius : 0 < b
  gains : ∀ i, Gain L (a i) (k i)
  slopes : ∀ i, Box 1 (t i)
  tracking : ∀ E : R, 0 < E → ∃ K, ∀ n, K ≤ n →
    ∃ ε, 0 < ε ∧ ε ≤ E ∧ (∀ i, (S n).test i=CapRegular101.approx r (a i) (k i) ε) ∧
    ∀ i j z, 0 < (S n).weight i j z →
      Box (3*E) ((S n).v.X z.1-t i) ∧ Box (3*E) ((S n).v.X z.2-t j)

theorem track (hr : 0 < r) (hb : 0 < b)
    (hc : ∀ n, Chosen (S n) (w n) (N n) r ρ τ (picks n))
    (hc' : ∀ n, (S n).c=c)
    (ht : ∀ n i, (S n).test i=CapRegular101.approx r (a i) (k i) (ε n))
    (ha : ∀ i, Gain L (a i) (k i)) (hx : ∀ i, Box 1 (t i))
    (hp : ∀ i, Tends (fun n => picks n i) (t i))
    (hw : Tends w 0) (he : ∀ n, 0 < ε n) (he' : Tends ε 0) :
    Tracks S c L r b a k t := by
  refine ⟨hc',hr,hb,ha,hx,?_⟩
  intro E hE
  obtain ⟨P,hP⟩ := hw E hE
  obtain ⟨Q,hQ⟩ := he' E hE
  obtain ⟨A₁,h₁⟩ := hp .A E hE
  obtain ⟨A₂,h₂⟩ := hp .B E hE
  obtain ⟨A₃,h₃⟩ := hp .C E hE
  obtain ⟨A₄,h₄⟩ := hp .D E hE
  refine ⟨P+Q+A₁+A₂+A₃+A₄,?_⟩
  intro n hn
  have hw' := hP n (by omega)
  have hε := hQ n (by omega)
  have hl (i : Role) : Box E (picks n i-t i) := by
    cases i
    · exact h₁ n (by omega)
    · exact h₂ n (by omega)
    · exact h₃ n (by omega)
    · exact h₄ n (by omega)
  refine ⟨ε n,he n,by unfold Box at hε; grind,ht n,?_⟩
  intro i j z hz
  have := (hc n).slopes i j z hz
  have := hl i
  have := hl j
  unfold Box at *
  grind

noncomputable def fixed (c : R×R) (r : R) (a k t : Role → R) (i j : Role) (u v : Probe R) :=
  profile c (t i) (t j) (target r (a i) (k i) u) (target r (a j) (k j) v)

theorem moves (h : Tracks S c L r b a k t) {Y : Nat → State R} {Z : State R}
    (hy : Follows Y Z) (i j : Role) (hu : fits b u) (hv : fits b v) {e : R} (he : 0 < e) :
    ∃ K, ∀ n, K ≤ n → ∀ z ∈ (S n).ids i j, 0 < (S n).weight i j z →
      Box e (Y n (actual (S n) i j u v z)-Z (fixed c r a k t i j u v)) := by
  have hr := h.anchor
  have hb := h.localRadius
  have hi := h.gains i
  have hj := h.gains j
  have hl := profile_lip c (h.slopes i) (h.slopes j)
    (target_bound hr hi hb hu) (target_bound hr hj hb hv)
  obtain ⟨B,hB,P,hP⟩ := hy _ _ hl e he
  have hq := Field.div_mul_cancel (x := B) (by grind : b≠0)
  have h₀ : 0 < B/b := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : B/b ≤ 0) (by grind : 0 ≤ b)
    grind
  obtain ⟨E,hE,hE',hE''⟩ := arbitrarily_small hb (B/b) h₀ (err r L b 1 3)
  obtain ⟨Q,hQ⟩ := h.tracking E hE
  refine ⟨P+Q,?_⟩
  intro n hn z hz hz'
  obtain ⟨ε,hε,hε',ht,hx⟩ := hQ n (by omega)
  have hc := (S n).inside
  rw [h.center] at hc
  have hε'' : ε ≤ b := by grind
  have hz₀ : Family η (S n).v.z (S n).v.X i j z := ((mem_choose _ _).mp hz).2
  unfold actual
  rw [ht,ht,h.center]
  apply hP n (by omega) _ (profile_lip _ hz₀.1.1 hz₀.2.1
    (finite_bound hr hi hb hε hε'' hu) (finite_bound hr hj hb hε hε'' hv))
  intro x y hxy
  obtain ⟨h₁,h₂⟩ := hx i j z hz'
  have := change_profile hr hb hc hxy h₁ h₂ hi hj hε hε'' hu hv
  have := control hr hb hi.big hε' (by grind : err r L b 1 3*E ≤ B)
  unfold Box at *
  grind

noncomputable def anchorValue (Z : State R) (c : R×R) (r : R) (t : Role → R) (i j : Role) :=
  Z (profile c (t i) (t j) (CapWindow101.anchor r) (CapWindow101.anchor r))

noncomputable def form (Z : State R) (g : R) (c : R×R) (r : R)
    (a k t : Role → R) (i j : Role) (u v : Probe R) :=
  Z (fixed c r a k t i j u v)/g

noncomputable def corrected (S : Nat → Batch V I R η A D m m₀) (B : State R) (n : Nat) (g : Fn R) :=
  (sample (S n) g-B g)/(S n).scale

def Calibration (B : State R) (i j : Role) (b : R) (J : Nat → V×V → R) :=
  ∀ u v, fits b u → fits b v →
    ∃ N, ∀ n, N ≤ n → ∀ z ∈ (S n).ids i j, 0 < (S n).weight i j z →
      B (actual (S n) i j u v z)=J n z*(integral u*integral v)

theorem transfer (h : Tracks S c L r b a k t) {B Y Z : State R} {J : Nat → V×V → R}
    (hy : Follows (fun n => sample (S n)) Y) (hz : Follows (corrected S B) Z)
    (hc : Calibration S B i j b J)
    (hg : 0 < anchorValue Y c r t i j) :
    PositionLimit S i j b J (form Z (anchorValue Y c r t i j) c r a k t i j) := by
  refine ⟨_,hg,?_⟩
  intro u v hu hv e he
  obtain ⟨N,hN⟩ := moves S h hy i j (u := none) (v := none) True.intro True.intro he
  obtain ⟨P,hP⟩ := moves S h hz i j hu hv he
  obtain ⟨Q,hQ⟩ := hc u v hu hv
  refine ⟨N+P+Q,?_⟩
  intro n hn z h₁ h₂
  constructor
  · exact hN n (by omega) z h₁ h₂
  · have hp := hP n (by omega) z h₁ h₂
    have hq := hQ n (by omega) z h₁ h₂
    unfold corrected at hp
    rw [hq,exact_sample] at hp
    rw [form,Field.div_mul_cancel (by grind : anchorValue Y c r t i j≠0)]
    exact hp

theorem plain (h : Tracks S c L r b a k t) {Z : State R}
    (hy : Follows (fun n => sample (S n)) Z) (ht : ∀ n, (S n).scale=1)
    (hg : 0 < anchorValue Z c r t i j) :
    PositionLimit S i j b (fun _ _ => 0) (form Z (anchorValue Z c r t i j) c r a k t i j) := by
  have hz : corrected S (fun _ => 0)=fun n => sample (S n) := by
    funext n f
    unfold corrected
    rw [ht]
    grind
  apply transfer S h hy (B := fun _ => 0) (by rw [hz]; exact hy) _ hg
  intro u v _ _
  exact ⟨0,fun _ _ _ _ _ => by grind⟩

theorem finite_lower (p : Batch V I R η A D m m₀) (hr : 0 < r)
    (hf : ρ*counts p.p p.root ≤ localCount p.p p.root c r)
    (ht : Box 1 (t i)) (hs : Box 1 (t j)) :
    16*r*r*ρ ≤ anchorValue (sample p) c r t i j := by
  have h₀ := (compare_inner p.p p.root c hr ht hs).1
  simp only [kernel,tube,CapWindow101.full,mask_true ht,mask_true hs,Semiring.one_mul] at h₀
  have h₁ : 16*r*r*localCount p.p p.root c r ≤
    counts p.p p.root*anchorValue (sample p) c r t i j := h₀
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hf (by have := sq_nonneg r; grind : 0 ≤ 16*r*r)
  apply le_mul_cancel p.populated
  grind

theorem positive (h : Tracks S c L r b a k t) {Y : State R}
    (hy : Follows (fun n => sample (S n)) Y)
    (hρ : 0 < ρ) (hf : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (i j : Role) : 0 < anchorValue Y c r t i j := by
  have hr := h.anchor
  have h₀ := Bound.anchor hr (h.gains i).big h.localRadius
  have hl := profile_lip c (h.slopes i) (h.slopes j) h₀ h₀
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos hr hr) hρ
  obtain ⟨B,hB,P,hP⟩ := hy _ _ hl (8*r*r*ρ) (by grind)
  have h₁ : Box (8*r*r*ρ) (anchorValue (sample (S P)) c r t i j-anchorValue Y c r t i j) :=
    hP P (by omega) _ hl (fun _ _ _ => by unfold Box; grind)
  have h₂ := finite_lower (S P) hr (hf P) (h.slopes i) (h.slopes j)
  unfold Box at *
  grind


end CapApproach101

#print axioms CapApproach101.profile_lip
#print axioms CapApproach101.change_profile
#print axioms CapApproach101.track
#print axioms CapApproach101.moves
#print axioms CapApproach101.transfer
#print axioms CapApproach101.plain
#print axioms CapApproach101.positive
