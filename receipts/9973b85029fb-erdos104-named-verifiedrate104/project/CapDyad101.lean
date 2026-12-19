import CapCoerce101

/-!
# Construction of the unit-square average in a complete ordered field

Use the dyadic corner averages directly. No measure or existence of a
translation-invariant functional is an assumption of uniform coercivity.
-/
namespace CapDyad101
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


open CapBoxArea101 CapCover101 CapDiscrepancy101
variable {C E b₀ : R} {f g : Fn R} {k n : Nat}

noncomputable def avg : Nat → State R
  | 0 => fun f => f 0 0
  | n+1 => fun f => mass digits (fun i => avg n (quarter i f))/4

theorem next_avg (n : Nat) (f : Fn R) :
    4*avg (n+1) f=mass digits (fun i => avg n (quarter i f)) := by
  rw [avg]
  exact CapContract101.quarter_width _

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem four_const (b : R) : mass digits (fun _ => b) = 4*b := by
  rw [mass_const]
  change cnt R 4 * b = 4*b
  rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero]
  grind

theorem alg (n : Nat) : Algebra (avg (R:=R) n) := by
  induction n with
  | zero => constructor <;> intros <;> rfl
  | succ n ih =>
    constructor
    · intro C E f g hf hg
      have he := next_avg n (fun x y => f x y+g x y)
      rw [mass_congr _ (f:=fun i => avg n (quarter i (fun x y => f x y+g x y))) (g:=fun i => avg n (quarter i f)+avg n (quarter i g))
        (fun i _ => ih.add (lip_quarter i hf) (lip_quarter i hg)),
        mass_add,←next_avg,←next_avg] at he
      grind
    · intro C f hf t
      have he := next_avg n (fun x y => t*f x y)
      rw [mass_congr _ (f:=fun i => avg n (quarter i (fun x y => t*f x y))) (g:=fun i => t*avg n (quarter i f))
        (fun i _ => ih.scale (lip_quarter i hf) t),mass_mul,←next_avg] at he
      grind

theorem constant (n : Nat) (b : R) : avg n (fun _ _ => b)=b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := next_avg n (fun _ _ => b)
    rw [mass_congr _ (f:=fun i => avg n (quarter i (fun _ _ => b))) (g:=fun _ => b) (fun _ _ => ih),four_const] at he
    grind

theorem mono (n : Nat) (h : ∀ x y, CapApproach101.unit x y → f x y≤g x y) :
    avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 (by unfold CapApproach101.unit;grind)
  | succ n ih =>
    have he := mass_le digits (f:=fun i => avg n (quarter i f))
      (g:=fun i => avg n (quarter i g)) (fun i _ => ih (fun _ _ hu => h _ _ (unit_quarter i hu)))
    rw [←next_avg,←next_avg] at he
    grind

theorem shrink_quarter (i : Digit) (hf : Lip C f) :
    Lip (C/2) (quarter i f) := by
  have h₀ := halve C
  refine ⟨by have := hf.1;grind,?_⟩
  intro x y u v t hx hy
  have := halve x
  have := halve y
  have := halve u
  have := halve v
  have := halve t
  have hh := congrArg (fun z => z*t) h₀
  have hl := congrArg (fun z => C*z) (halve t)
  unfold CapBoxArea101.quarter
  have h := hf.2 (edge R i.1+x/2) (edge R i.2+y/2)
    (edge R i.1+u/2) (edge R i.2+v/2) (t/2)
    (by unfold Box at *;grind) (by unfold Box at *;grind)
  unfold Box at *
  grind

theorem compare (hf : Lip C f) (hn : k≤n) :
    Box (C*step R k) (avg n f-avg k f) := by
  induction k generalizing C f n with
  | zero =>
    have h (x y : R) (hu : CapApproach101.unit x y) : Box C (f x y-f 0 0) := by
      unfold CapApproach101.unit at hu
      have h₀ := hf.2 x y 0 0 1 (by unfold Box;grind) (by unfold Box;grind)
      unfold Box at *
      grind
    have hl := mono (f:=fun _ _ => f 0 0-C) (g:=f) n
      (fun x y hu => by have := h x y hu;unfold Box at *;grind)
    have hr := mono (f:=f) (g:=fun _ _ => f 0 0+C) n
      (fun x y hu => by have := h x y hu;unfold Box at *;grind)
    rw [constant] at hl hr
    change Box (C*1) (avg n f-f 0 0)
    unfold Box
    grind
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h (i : Digit) := ih (shrink_quarter i hf) (by omega : k≤n)
      let t := C/2*step R k
      have hl := mass_le digits (f:=fun i => avg k (quarter i f)+(-t))
        (g:=fun i => avg n (quarter i f))
        (fun i _ => by have := h i;unfold t;unfold Box at *;grind)
      have hr := mass_le digits (f:=fun i => avg n (quarter i f))
        (g:=fun i => avg k (quarter i f)+t)
        (fun i _ => by have := h i;unfold t;unfold Box at *;grind)
      rw [mass_add,four_const,←next_avg,←next_avg] at hl hr
      change Box (C*(step R k/2)) _
      have := congrArg (fun z => z*step R k) (halve C)
      have := congrArg (fun z => C*z) (halve (step R k))
      unfold t at *
      unfold Box
      grind

theorem cauchy (ha : Accumulates R) (hf : Lip C f) : Cauchy (fun n => avg n f) := by
  intro e he
  obtain ⟨δ,hδ,hδ'⟩ := small_pos _ he (2*C)
  obtain ⟨k,hk⟩ := late_step ha hδ
  refine ⟨k,?_⟩
  intro n m hn hm
  have h₁ := compare hf hn
  have h₂ := compare hf hm
  have := OrderedRing.mul_le_mul_of_nonneg_left (hk _ (Nat.le_refl _)) hf.1
  unfold Box at *
  grind

theorem law (ha : Accumulates R) (hc : Complete R) :
    ∃ μ : State R, Law μ := by
  have h₀ (f : Fn R) : ∃ x, (∃ C, Lip C f) → Tends (fun n => avg n f) x := by
    by_cases h : ∃ C, Lip C f
    · obtain ⟨C,hf⟩ := h
      obtain ⟨x,hx⟩ := converges hc (cauchy ha hf)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun hh => False.elim (h hh)⟩
  obtain ⟨μ,hμ⟩ := Classical.axiomOfChoice h₀
  have ht {C : R} {f : Fn R} (hf : Lip C f) : Tends (fun n => avg n f) (μ f) :=
    hμ _ ⟨C,hf⟩
  refine ⟨μ,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · intro C E f g hf hg
    exact Tends.unique ((ht (hf.add hg)).congr (fun n => (alg n).add hf hg))
      ((ht hf).add (ht hg))
  · intro C f hf t
    exact Tends.unique ((ht (hf.scale t)).congr (fun n => (alg n).scale hf t))
      ((tend_const t).mul (ht hf))
  · exact Tends.unique ((ht (lip_const 1)).congr (fun n => constant n 1)) (tend_const 1)
  · intro C E f g hf hg h
    have := tends_le (y:=0) ((ht hf).sub (ht hg))
      ⟨0,fun n _ => by have := mono n h;grind⟩
    grind
  intro C f hf
  have hy (i : Digit) := ht (lip_quarter i hf)
  have hz : Tends (fun n => mass digits (fun i => avg n (quarter i f)))
      (mass digits (fun i => μ (quarter i f))) := by
    simp only [digits,mass_cons,mass_nil]
    exact (hy _).add ((hy _).add ((hy _).add ((hy _).add (tend_const _))))
  have hr := (tend_const 4).mul (reindex (ht hf) (φ:=fun n => n+1) (fun n => Nat.le_succ n))
  exact Tends.unique hz (hr.congr (fun n => next_avg n f))

theorem coercivity (ha : Accumulates R) (hc : Complete R) (hr : PositiveRoots R)
    (hτ : 0<τ) :
    ∃ C κ : R, 0≤C ∧ 0<κ ∧ CapCoerce101.Coerce V I η A D m m₀ τ C κ := by
  obtain ⟨μ,hm⟩ := law ha hc
  exact CapCoerce101.uniform ha hc hr hm hτ

end CapDyad101

#print axioms CapDyad101.compare
#print axioms CapDyad101.cauchy
#print axioms CapDyad101.law
#print axioms CapDyad101.coercivity
