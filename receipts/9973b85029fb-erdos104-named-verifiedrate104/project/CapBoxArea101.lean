import CapRows101
import CapApproach101

/-!
# The elementary square-area law

These axioms ask only for normalization, monotonicity on the closed unit
square, Lipschitz linearity and the four equal quarters. All references
to averages on physical and normalized subtiles are derived.
-/
namespace CapBoxArea101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}

def edge (R : Type) [Field R] (b : Bool) : R := if b then 1/2 else 0

def quarter (i : Digit) (f : Fn R) (x y : R) :=
  f (edge R i.1+x/2) (edge R i.2+y/2)

structure Law (μ : State R) : Prop where
  alg : Algebra μ
  one : μ (fun _ _ => 1)=1
  mono : ∀ {C E f g}, Lip C f → Lip E g →
    (∀ x y, CapApproach101.unit x y → f x y≤g x y) → μ f≤μ g
  split : ∀ {C f}, Lip C f → mass digits (fun i => μ (quarter i f))=4*μ f

theorem lip_const (x : R) : Lip 0 (fun _ _ => x) := by
  constructor
  · grind
  · intro a b c d t _ _
    unfold Box
    grind

theorem Law.constant (h : Law μ) (c : R) : μ (fun _ _ => c)=c := by
  have h₁ := h.alg.scale (lip_const 1) c
  rw [h.one] at h₁
  simpa only [Semiring.mul_one] using h₁

theorem Law.bounds (h : Law μ) (hf : Lip C f)
    {a b : R} (hx : ∀ x y, CapApproach101.unit x y → a≤f x y ∧ f x y≤b) :
    a≤μ f ∧ μ f≤b := by
  have hl := h.mono (lip_const a) hf (fun x y h => (hx x y h).1)
  have hr := h.mono hf (lip_const b) (fun x y h => (hx x y h).2)
  rw [h.constant] at hl hr
  exact ⟨hl,hr⟩

theorem Law.same (h : Law μ) (hf : Lip C f) (hg : Lip E g)
    (hx : ∀ x y, CapApproach101.unit x y → f x y=g x y) :
    μ f=μ g := by
  have := h.mono hf hg (fun x y h => by rw [hx _ _ h];grind)
  have := h.mono hg hf (fun x y h => by rw [hx _ _ h];grind)
  grind

theorem Law.diff (h : Law μ) (hf : Lip C f) (hg : Lip E g)
    (hx : ∀ x y, CapApproach101.unit x y → Box B (f x y-g x y)) :
    Box B (μ f-μ g) := by
  have hh := h.bounds (hf.add (hg.scale (-1))) (a:=-B) (b:=B)
    (fun x y hu => by have := hx x y hu;unfold Box at *;grind)
  rw [h.alg.add hf (hg.scale (-1)),h.alg.scale hg] at hh
  unfold Box
  grind

theorem Law.stable (h : Law μ) (s : R) : Stable s μ := by
  intro C f F hf _ hF _ ht ε hε
  obtain ⟨N,hN⟩ := ht ε hε
  exact ⟨N,fun n hn => h.diff (hF n) hf (fun x y _ => hN n hn x y)⟩

theorem lip_quarter (i : Digit) (hf : Lip C f) : Lip C (quarter i f) := by
  refine ⟨hf.1,?_⟩
  intro x y p q t hx hy
  unfold quarter
  have := halve x
  have := halve y
  have := halve p
  have := halve q
  apply hf.2 <;> unfold Box at * <;> grind

theorem unit_quarter (i : Digit) {x y : R} (h : CapApproach101.unit x y) :
    CapApproach101.unit (edge R i.1+x/2) (edge R i.2+y/2) := by
  have := halve x
  have := halve y
  have := halve (1:R)
  unfold edge CapApproach101.unit at *
  split <;> split <;> grind

end
end CapBoxArea101

#print axioms CapBoxArea101.Law.stable
