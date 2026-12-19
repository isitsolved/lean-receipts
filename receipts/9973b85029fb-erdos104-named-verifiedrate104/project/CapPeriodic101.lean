import CapQuadratic101
import CapBoxArea101

/-!
# Translation invariance from the four equal quarters

A period-one identity on the unit interval is enough. The sum of the
four quarter pullbacks doubles the Lipschitz bound and quadruples the
area. It still obeys the period-one identity. Doubling a translation,
and reducing modulo one, therefore halves the uniform error bound.
-/
namespace CapPeriodic101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapPlaced101 CapSlide101 CapJet101
  CapHats101 CapPhysical101 CapApproach101 CapBoxArea101
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {x y z r s d B K C E : R} {μ : State R} {f g : Fn R}

def shift (s : R) (f : Fn R) : Fn R := fun x y => f (x+s) y

def period (f : Fn R) := ∀ x y, CapApproach101.unit x y → f (x+1) y=f x y

def mix (f : Fn R) : Fn R := fun x y =>
  quarter (false,false) f x y+quarter (false,true) f x y+
  quarter (true,false) f x y+quarter (true,true) f x y

theorem shift_lip (hf : Lip C f) (s : R) : Lip C (shift s f) := by
  refine ⟨hf.1,?_⟩
  intro x y u v b hx hy
  exact hf.2 (x+s) y (u+s) v b (by unfold Box at *; grind) hy

theorem mix_lip (hf : Lip C f) : Lip (2*C) (mix f) := by
  refine ⟨by have := hf.1; grind,?_⟩
  intro x y u v d hx hy
  have hx' : Box (d/2) (x/2-u/2) := by
    have := halve d; have := halve x; have := halve u
    unfold Box at *
    grind
  have hy' : Box (d/2) (y/2-v/2) := by
    have := halve d; have := halve y; have := halve v
    unfold Box at *
    grind
  have h (i : Digit) : Box (C*(d/2)) (quarter i f x y-quarter i f u v) := by
    unfold quarter
    apply hf.2 <;> unfold Box at * <;> grind
  have := h (false,false)
  have := h (false,true)
  have := h (true,false)
  have := h (true,true)
  have := congrArg (fun t => C*t) (halve d)
  clear h
  unfold mix
  unfold Box at *
  grind

theorem mix_period (hp : period f) : period (mix f) := by
  intro x y hxy
  have H := hp _ _ (unit_quarter (false,false) hxy)
  have H' := hp _ _ (unit_quarter (false,true) hxy)
  have := halve x
  have := halve (x+1)
  have := halve (1:R)
  simp only [mix,quarter,edge,if_true,Bool.false_eq_true,if_false] at *
  grind

theorem mix_shift (s : R) (f : Fn R) :
    mix (shift s f)=shift (2*s) (mix f) := by
  funext x y
  have := halve x
  have := halve (x+2*s)
  unfold mix shift quarter
  grind

theorem mix_area (h : Law μ) (hf : Lip C f) :
    μ (mix f)=4*μ f := by
  have h₁ := lip_quarter (false,false) hf
  have h₂ := lip_quarter (false,true) hf
  have h₃ := lip_quarter (true,false) hf
  have h₄ := lip_quarter (true,true) hf
  have hh := h.split hf
  simp only [digits,mass_cons,mass_nil] at hh
  unfold mix
  rw [h.alg.add ((h₁.add h₂).add h₃) h₄,h.alg.add (h₁.add h₂) h₃,h.alg.add h₁ h₂]
  grind

theorem reduce (h : Law μ) (hf : Lip C f) (hp : period f)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ d : R, 0 ≤ d ∧ d ≤ 1 ∧ μ (shift (2*s) (mix f))=μ (shift d (mix f)) := by
  by_cases h₀ : 2*s ≤ 1
  · exact ⟨2*s,by grind,h₀,rfl⟩
  refine ⟨2*s-1,by grind,by grind,?_⟩
  apply h.same (shift_lip (mix_lip hf) _) (shift_lip (mix_lip hf) _)
  intro x y hxy
  have := halve y
  have := halve (1:R)
  have := halve (x+(2*s-1))
  have := halve (x+2*s)
  have h₁ := hp ((x+(2*s-1))/2) (y/2) (by unfold CapApproach101.unit at *; grind)
  have h₂ := hp ((x+(2*s-1))/2) (1/2+y/2) (by unfold CapApproach101.unit at *; grind)
  simp only [shift,mix,quarter,edge,if_true,Bool.false_eq_true,if_false]
  grind

def Fits (μ : State R) (B : R) :=
  ∀ {C f}, Lip C f → period f → ∀ s, 0 ≤ s → s ≤ 1 →
    Box (B*C) (μ (shift s f)-μ f)

theorem begin_bound (h : Law μ) : Fits μ 1 := by
  intro C f hf _ s hs hs'
  apply h.diff (shift_lip hf _) hf
  intro x y _
  have := hf.2 (x+s) y x y 1 (by unfold Box; grind) (by unfold Box; grind)
  unfold shift
  unfold Box at *
  grind

theorem improve (h : Law μ) (hb : Fits μ B) : Fits μ (B/2) := by
  intro C f hf hp s hs hs'
  obtain ⟨d,hd,hd',he⟩ := reduce h hf hp hs hs'
  have h₁ := hb (mix_lip hf) (mix_period hp) d hd hd'
  rw [← he,← mix_shift,mix_area h (shift_lip hf _),mix_area h hf] at h₁
  have := congrArg (fun x => x*C) (halve B)
  unfold Box at *
  grind

theorem unchanged (ha : Accumulates R) (h : Law μ)
    (hf : Lip C f) (hp : period f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    μ (shift s f)=μ f := by
  let P := fun x : R => ∃ b, 0 ≤ b ∧ Fits μ b ∧ x=b*C
  have h₀ : P C := ⟨1,by grind,begin_bound h,by grind⟩
  have h₁ (x : R) (hx : P x) : ∃ d : R, 4*d ≤ 3*x ∧ P d := by
    obtain ⟨b,hb,hb',hx⟩ := hx
    have := OrderedRing.mul_nonneg hb hf.1
    have := congrArg (fun x => x*C) (halve b)
    have := halve b
    exact ⟨b/2*C,by grind,b/2,by grind,improve h hb',rfl⟩
  have h₂ (x : R) (hx : P x) : Box x (μ (shift s f)-μ f) := by
    obtain ⟨b,_,hb,hx⟩ := hx
    rw [hx]
    exact hb hf hp _ hs hs'
  have := CapQuadratic101.squeeze ha h₀ h₁ h₂
  grind

def Interior (f : Fn R) := ∀ x y, f x y≠0 → 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1

def closed (f : Fn R) := ∀ x y, f x y≠0 → 0 < x ∧ x < 1

theorem horizontal (ha : Accumulates R) (h : Law μ) (hf : Lip C f)
    (h₁ : closed f) (h₂ : closed (shift s f)) (hs : 0 ≤ s) :
    μ (shift s f)=μ f := by
  have h₃ := shift_lip hf s
  by_cases hb : 1 ≤ s
  · apply h.same h₃ hf
    intro x y hxy
    have hz : shift s f x y=0 := by
      apply Classical.byContradiction
      intro hn
      have := h₁ (x+s) y hn
      unfold CapApproach101.unit at hxy
      grind
    have hz' : f x y=0 := by
      apply Classical.byContradiction
      intro hn
      have : shift s f (x-s) y≠0 := by unfold shift; rw [show x-s+s=x by grind]; exact hn
      have := h₂ _ _ this
      unfold CapApproach101.unit at hxy
      grind
    exact hz.trans hz'.symm
  let g := fun x y => f x y+shift (-1) f x y
  have gh : Lip (C+C) g := hf.add (shift_lip hf (-1))
  have hp : period g := by
    intro x y hxy
    have h₄ : f (x+1) y=0 := by
      apply Classical.byContradiction
      intro hn
      have := h₁ _ _ hn
      unfold CapApproach101.unit at hxy
      grind
    have h₅ : f (x+ -1) y=0 := by
      apply Classical.byContradiction
      intro hn
      have := h₁ _ _ hn
      unfold CapApproach101.unit at hxy
      grind
    unfold g shift
    grind
  have eq₁ : μ g=μ f := by
    apply h.same gh hf
    intro x y hxy
    have h₄ : f (x+ -1) y=0 := by
      apply Classical.byContradiction
      intro hn
      have := h₁ _ _ hn
      unfold CapApproach101.unit at hxy
      grind
    unfold g shift
    grind
  have eq₂ : μ (shift s g)=μ (shift s f) := by
    apply h.same (shift_lip gh _) h₃
    intro x y hxy
    have h₄ : shift s f (x+ -1) y=0 := by
      apply Classical.byContradiction
      intro hn
      have := h₂ _ _ hn
      unfold CapApproach101.unit at hxy
      grind
    unfold shift at h₄
    unfold g shift
    grind
  rw [← eq₂,← eq₁]
  exact unchanged ha h gh hp hs (by grind)

theorem slide (ha : Accumulates R) (h : Law μ) (hf : Lip C f)
    (h₁ : closed f) (h₂ : closed g) (s : R) (he : ∀ x y, g x y=f (x+s) y) :
    μ g=μ f := by
  have h₃ : g=shift s f := funext (fun x => funext (he x))
  by_cases hs : 0 ≤ s
  · rw [h₃] at h₂ ⊢
    exact horizontal ha h hf h₁ h₂ hs
  have h₄ : shift (-s) g=f := by
    funext x y
    rw [shift,he,show x+ -s+s=x by grind]
  have h₅ : Lip C g := by rw [h₃]; exact shift_lip hf _
  have he' := horizontal ha h h₅ h₂ (by rw [h₄]; exact h₁ : closed (shift (-s) g)) (by grind)
  rw [h₄] at he'
  exact he'.symm

def turn (f : Fn R) := fun x y => f y x

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem turn_lip (hf : Lip C f) : Lip C (turn f) :=
  ⟨hf.1,fun _ _ _ _ _ h₁ h₂ => hf.2 _ _ _ _ _ h₂ h₁⟩

theorem turn_law (h : Law μ) : Law (fun f => μ (turn f)) := by
  refine ⟨⟨?_,?_⟩,h.one,?_,?_⟩
  · intro C E f g hf hg
    exact h.alg.add (turn_lip hf) (turn_lip hg)
  · intro C f hf t
    exact h.alg.scale (turn_lip hf) t
  · intro C E f g hf hg hh
    exact h.mono (turn_lip hf) (turn_lip hg)
      (fun x y hxy => hh y x (by unfold CapApproach101.unit at *; grind))
  · intro C f hf
    have hh := h.split (turn_lip hf)
    have he (x y : Bool) : turn (quarter (x,y) f)=quarter (y,x) (turn f) := rfl
    simp only [digits,mass_cons,mass_nil] at hh ⊢
    rw [he,he,he,he]
    grind

theorem translate (ha : Accumulates R) (h : Law μ) (hf : Lip C f)
    (h₁ : Interior f) (h₂ : Interior g) (s t : R) (he : ∀ x y, g x y=f (x+s) (y+t)) :
    μ g=μ f := by
  have h₃ : closed f := fun x y hx => ⟨(h₁ x y hx).1,(h₁ x y hx).2.1⟩
  have h₄ : closed (shift s f) := by
    intro x y hx
    have hh : g x (y-t)≠0 := by rw [he,show y-t+t=y by grind]; exact hx
    exact ⟨(h₂ _ _ hh).1,(h₂ _ _ hh).2.1⟩
  have h₅ := slide ha h hf h₃ h₄ s (fun _ _ => rfl)
  have h₆ : closed (turn (shift s f)) := fun x y hx => (h₁ (y+s) x hx).2.2
  have h₇ : closed (turn g) := fun x y hx => (h₂ y x hx).2.2
  have h₈ := slide ha (turn_law h) (turn_lip (shift_lip hf s)) h₆ h₇ t (fun x y => he y x)
  exact h₈.trans h₅


end CapPeriodic101

#print axioms CapPeriodic101.mix_lip
#print axioms CapPeriodic101.mix_period
#print axioms CapPeriodic101.mix_area
#print axioms CapPeriodic101.improve
#print axioms CapPeriodic101.unchanged
#print axioms CapPeriodic101.horizontal
#print axioms CapPeriodic101.turn_law
#print axioms CapPeriodic101.translate
