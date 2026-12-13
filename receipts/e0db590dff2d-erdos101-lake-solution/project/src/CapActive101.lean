import CapAverage101
/-!
# Positive simultaneous anchors from actual local mass

A local concentration lower bound and the six finite pair lower bounds
give a lower bound for every selected denominator. The finite angular
cost is independent of the selected slopes or response normalization.
-/
namespace CapActive101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101

variable {R V I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ r w τ ρ t e : R}
  {D m m₀ : Nat} {v : View V I R η A D m m₀} {p : Prepared v}
  {a : Tag} {L G : Tag → R} {i j : Role} {c : R×R} {Z : List R}

def base (r ρ τ : R) := 8*r*r*ρ*τ

def expense (M : R) :=
  let U := 2*(5*M)*(5*M)
  18*U*U

def reserve (r ρ τ H g : R) :=
  expense (8*r+2*r+8+6/r)*H*g ≤ (base r ρ τ*H)*(base r ρ τ*H)

theorem base_pos (hr : 0 < r) (hρ : 0 < ρ) (hτ : 0 < τ) : 0 < base r ρ τ :=
  OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (by grind : 0 < 8*r) hr) hρ) hτ

theorem coverage (h : Full p τ a) (hh : 0 < counts p a) (hb : Before i j) :
    τ*counts p a ≤ nPair p a i j := by
  have h₀ : τ ≤ nPair p a i j/counts p a := h i j hb
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right h₀ (by grind : 0 ≤ counts p a)
  rw [Field.div_mul_cancel (by grind : counts p a≠0)] at h₁
  exact h₁

theorem all_nonneg (p : Prepared v) (a : Tag) (c : R×R) (i : Role) (hr : 0 < r) :
    0 ≤ response p a c i full (anchor r) := by
  apply mass_nonneg
  intro u hu
  have hx : Box 1 (v.X u) := ((mem_choose _ _).mp hu).2.1
  unfold tube full
  rw [mask_true hx]
  exact OrderedRing.mul_nonneg (by grind) (anchor_nonneg hr _)

theorem active_pair (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hb : Before i j) (hc : Inside δ c) (hh : 0 < counts p a)
    (hr : 0 < r) (hr' : 9*r ≤ η*δ) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hl : ρ*counts p a ≤ localCount p a c r) (hf : Full p τ a)
    (hg : reserve r ρ τ (counts p a) (G a)) :
    base r ρ τ*counts p a ≤
      response p a c i full (anchor r)*response p a c j full (anchor r) := by
  let H := counts p a
  let B := baseline p a i j (tube full (anchor r) c) (tube full (anchor r) c)
  let X := response p a c i full (anchor r)*response p a c j full (anchor r)
  let z := base r ρ τ*H
  have hz : 0 < z := OrderedRing.mul_pos (base_pos hr hρ hτ) hh
  have h₁ := coverage hf hh hb
  have h₂ := mul_le (OrderedRing.mul_nonneg (by grind : 0 ≤ ρ) (by grind : 0 ≤ counts p a))
      (OrderedRing.mul_nonneg (by grind : 0 ≤ τ) (by grind : 0 ≤ counts p a)) hl h₁
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h₂
    (by have := sq_nonneg r; grind : 0 ≤ 16*r*r)
  have h₄ : 16*r*r*localCount p a c r*nPair p a i j ≤ H*B :=
    (baseline_bounds p a i j c hr).1
  have h₅ : 2*z ≤ B := by
    apply le_mul_cancel hh
    unfold z H base at *
    grind
  have h₆ : (X-B)*(X-B) ≤ expense (8*r+2*r+8+6/r)*H*G a :=
    empirical_anchor ha hs hb hc hh hr hr'
  have h₇ : expense (8*r+2*r+8+6/r)*H*G a ≤ z*z := hg
  change z ≤ X
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (by grind : 0 < B-X-z) (by grind : 0 < B-X+z)
  grind

structure Live (p : Prepared v) (a : Tag) (L G : Tag → R) (c : R×R) (δ r ρ τ : R) : Prop where
  future : Futures (counts p) p.E (tileScore p) L G
  inside : Inside δ c
  populated : 0 < counts p a
  radius : 0 < r
  safe : 9*r ≤ η*δ
  fraction : 0 < ρ
  floor : 0 < τ
  inner : ρ*counts p a ≤ localCount p a c r
  full : Full p τ a
  budget : reserve r ρ τ (counts p a) (G a)

namespace Live

variable {picks : Role → R}
  (h : Live p a L G c δ r ρ τ)
include h

theorem selected (ha : Accumulates R) (hb : Before i j)
    (hw : 0 < w) (hp : Select p a c r w Z picks) :
    w*w*(base r ρ τ*counts p a) ≤ cnt R Z.length*cnt R Z.length*
      (response p a c i (window (picks i) w) (anchor r)*
       response p a c j (window (picks j) w) (anchor r)) := by
  have h₁ := active_pair ha h.future hb h.inside h.populated h.radius h.safe h.fraction
    h.floor h.inner h.full h.budget
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (sq_nonneg w)
  have h₃ := mul_le
    (OrderedRing.mul_nonneg (by grind : 0 ≤ w) (all_nonneg p a c i h.radius))
    (OrderedRing.mul_nonneg (by grind : 0 ≤ w) (all_nonneg p a c j h.radius))
    (hp i).2 (hp j).2
  grind

theorem unweighted (ha : Accumulates R) (i : Role) :
    0 < response p a c i CapWindow101.full (anchor r) := by
  have h₀ := all_nonneg p a c i h.radius
  have h₁ := OrderedRing.mul_pos (base_pos h.radius h.fraction h.floor) h.populated
  have h₂ (u v : Role) (hb : Before u v) :=
    active_pair ha h.future hb h.inside h.populated h.radius h.safe h.fraction
      h.floor h.inner h.full h.budget
  apply Classical.byContradiction
  intro hn
  have hz : response p a c i CapWindow101.full (anchor r)=0 := by grind
  cases i with
  | A => have := h₂ .A .B True.intro; rw [hz] at this; grind
  | B => have := h₂ .A .B True.intro; rw [hz] at this; grind
  | C => have := h₂ .A .C True.intro; rw [hz] at this; grind
  | D => have := h₂ .A .D True.intro; rw [hz] at this; grind

theorem active (ha : Accumulates R) (hw : 0 < w) (hz : 0 < Z.length)
    (hp : Select p a c r w Z picks) (i : Role) :
    0 < response p a c i (window (picks i) w) (anchor r) := by
  have h₁ := OrderedRing.mul_pos hw (h.unweighted ha i)
  have h₂ := (hp i).2
  have h₃ : 0 < cnt R Z.length := cnt_pos hz
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : response p a c i (window (picks i) w) (anchor r) ≤ 0)
    (by grind : 0 ≤ cnt R Z.length)
  grind

noncomputable def batch (h : Live p a L G c δ r ρ τ) (ha : Accumulates R) (hw : 0 < w) (hw' : 2*w ≤ 1)
    (hz : 0 < Z.length) (hp : Select p a c r w Z picks)
    (test : Role → Probe R → R → R) (htest : ∀ i, test i none=CapWindow101.anchor r)
    (ht : 0 < t) (ht' : t ≤ 1) : Batch V I R η A D m m₀ where
  v := v
  p := p
  root := a
  L := L
  G := G
  future := h.future
  populated := h.populated
  c := c
  depth := δ
  inside := h.inside
  H i := window (picks i) w
  lip i := window_slope (picks i) hw hw'
  nonneg i := window_nonneg (picks i) hw
  test := test
  active i := by rw [htest]; exact h.active ha hw hz hp i
  scale := t
  positive := ht
  bounded := ht'

end Live

/-- A lower bound for test denominators, not a lower bound for line counts. -/
structure Chosen (S : Batch V I R η A D m m₀)
    (w Zsize r ρ τ : R) (picks : Role → R) : Prop where
  width : 0 < w
  grid : 0 < Zsize
  mass : 0 < base r ρ τ
  windows : ∀ i, S.H i=window (picks i) w
  lower : ∀ i j, Before i j → w*w*(base r ρ τ*counts S.p S.root) ≤
    Zsize*Zsize*S.den i j

theorem assemble (ha : Accumulates R) (hw : 0 < w) (hw' : 2*w ≤ 1)
    (hz : 0 < Z.length) (hc : ∀ t, Box 1 t → ∃ b ∈ Z, Box w (t-b))
    (h : Live p a L G c δ r ρ τ) (test : Role → Probe R → R → R)
    (htest : ∀ i, test i none=CapWindow101.anchor r)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ picks : Role → R, ∃ hp : Select p a c r w Z picks,
      Chosen (h.batch ha hw hw' hz hp test htest ht ht') w (cnt R Z.length) r ρ τ picks := by
  obtain ⟨picks,hp⟩ := choose_all p a c (anchor_nonneg h.radius) hw hz hc
  refine ⟨picks,hp,hw,cnt_pos hz,base_pos h.radius h.fraction h.floor,
    fun _ => rfl,?_⟩
  intro i j hb
  change w*w*(base r ρ τ*counts p a) ≤ cnt R Z.length*cnt R Z.length*
    (response p a c i (window (picks i) w) (test i none)*
     response p a c j (window (picks j) w) (test j none))
  rw [htest,htest]
  exact h.selected ha hb hw hp

def budget (M H g w N r ρ τ t e : R) :=
  (N*N)*(N*N)*(expense M*H*g) ≤
    (e*t*(w*w*(base r ρ τ*H)))*(e*t*(w*w*(base r ρ τ*H)))

theorem transfer {H g W N M X : R} (hX : 0 ≤ X) (hN : 0 < N)
    (h : X ≤ N*N*W) (he : 0 < e) (ht : 0 < t)
    (hb : (N*N)*(N*N)*(expense M*H*g) ≤ (e*t*X)*(e*t*X)) :
    expense M*H*g ≤ (e*t*W)*(e*t*W) := by
  have h₀ := OrderedRing.mul_pos he ht
  have h₁ := OrderedRing.mul_nonneg (by grind : 0 ≤ e*t) hX
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ e*t)
  have h₃ := mul_le h₁ h₁ h₂ h₂
  have h₄ := OrderedRing.mul_pos hN hN
  apply le_mul_cancel (OrderedRing.mul_pos h₄ h₄)
  grind

namespace Chosen

variable {S : Batch V I R η A D m m₀} {N M : R} {picks : Role → R}
  (h : Chosen S w N r ρ τ picks)
include h

theorem slopes (i j : Role) (z : V×V) (hz : 0 < S.weight i j z) :
    Box (2*w) (S.v.X z.1-picks i) ∧ Box (2*w) (S.v.X z.2-picks j) := by
  unfold Batch.weight at hz
  rw [h.windows,h.windows] at hz
  constructor <;> apply window_support <;> intro hn <;> rw [hn] at hz <;> grind

theorem accurate {u v' : Probe R} (hb : Before i j) (he : 0 < e)
    (hu : S.Allowed i u M) (hv : S.Allowed j v' M)
    (hg : budget M (counts S.p S.root) (S.G S.root) w N r ρ τ S.scale e) :
    S.Accurate i j u v' e := by
  have hh := OrderedRing.mul_pos h.mass S.populated
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos h.width h.width) hh
  refine ⟨M,hu,hv,?_⟩
  exact transfer (by grind : 0 ≤ w*w*(base r ρ τ*counts S.p S.root))
    h.grid (h.lower i j hb) he S.positive hg

end Chosen

theorem relax {S : Batch V I R η A D m m₀}
    {u v' : Probe R} {ε : R} (he : 0 < e) (he' : e ≤ ε)
    (h : S.Accurate i j u v' e) : S.Accurate i j u v' ε := by
  obtain ⟨M,hu,hv,h⟩ := h
  refine ⟨M,hu,hv,?_⟩
  have h₀ := OrderedRing.mul_pos (OrderedRing.mul_pos he S.positive) (S.den_pos i j)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right he'
    (by have := S.positive; grind : 0 ≤ S.scale)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h₁
    (by have := S.den_pos i j; grind : 0 ≤ S.den i j)
  have h₃ : 0 ≤ e*S.scale*S.den i j := by grind
  exact Std.IsPreorder.le_trans _ _ _ h (mul_le h₃ h₃ h₂ h₂)

/-- The budget condition no longer depends on a selected slope or on a probe. -/
theorem often (s : Nat → Batch V I R η A D m m₀) {w N M ε : Nat → R}
    {picks : Nat → Role → R} {b : R} (hb : Before i j)
    (hc : ∀ n, Chosen (s n) (w n) (N n) r ρ τ (picks n))
    (hg : ∀ n, budget (M n) (counts (s n).p (s n).root) ((s n).G (s n).root)
      (w n) (N n) r ρ τ (s n).scale (ε n))
    (he : ∀ n, 0 < ε n) (he' : Tends ε 0)
    (h : ∀ k u, fits b u → ∃ K, ∀ n, K ≤ n → (s n).Allowed k u (M n)) :
    OftenAccurate s i j b := by
  intro u v' hu hv e hp
  obtain ⟨K,hK⟩ := h i u hu
  obtain ⟨P,hP⟩ := h j v' hv
  obtain ⟨Q,hQ⟩ := he' e hp
  refine ⟨K+P+Q,?_⟩
  intro n hn
  have h₀ := hQ n (by omega)
  have h₁ := (hc n).accurate hb (he n) (hK n (by omega)) (hP n (by omega)) (hg n)
  exact relax (he n) (by unfold Box at h₀; grind) h₁


end CapActive101

#print axioms CapActive101.coverage
#print axioms CapActive101.active_pair
#print axioms CapActive101.Live.selected
#print axioms CapActive101.Live.active
#print axioms CapActive101.assemble
#print axioms CapActive101.Chosen.slopes
#print axioms CapActive101.Chosen.accurate
#print axioms CapActive101.often
