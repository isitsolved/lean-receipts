import CapBuffer101

/-!
# Sequential extraction for the two finite-array contradictions

No ultrafilter and no strict index order are needed. A reindexing φ
satisfying n ≤ φ n preserves every eventual condition. The diagonal
lemma handles a finite list of coordinates at each countable depth.
-/
namespace CapSequential101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101 CapOrder101 CapApproach101

variable {R I : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {x b : R}
  {f : Nat → R} {φ ψ : Nat → Nat}

def After (φ : Nat → Nat) := ∀ n, n ≤ φ n

theorem After.comp (h : After φ) (k : After ψ) :
    After (fun n => φ (ψ n)) := fun n => Nat.le_trans (k n) (h _)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem reindex (h : Tends f x) (hφ : After φ) :
    Tends (fun n => f (φ n)) x := by
  intro e he
  obtain ⟨N,hN⟩ := h e he
  exact ⟨N,fun n hn => hN _ (Nat.le_trans hn (hφ n))⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem follow {Y : Nat → State R} {Z : State R}
    (h : Follows Y Z) (hφ : After φ) : Follows (fun n => Y (φ n)) Z := by
  intro C f hf e he
  obtain ⟨d,hd,N,hN⟩ := h C f hf e he
  exact ⟨d,hd,N,fun n hn => hN _ (Nat.le_trans hn (hφ n))⟩

theorem widths (ha : Accumulates R) (hb : 0 < b) :
    Tends (CapShift101.width b) 0 := by
  intro e he
  obtain ⟨N,hN⟩ := CapShift101.shrink (s := b) ha he
  refine ⟨N,?_⟩
  intro n hn
  have := width_antitone hb hn
  have := width_pos hb n
  unfold Box
  grind

def UpperTail (f : Nat → R) (x : R) :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ x ≤ f n

theorem cluster (hc : Complete R) (hb : ∀ n, Box b (f n)) :
    ∃ x, ∀ e : R, 0 < e → ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ Box e (f n-x) := by
  have h₁ : UpperTail f (-b) := fun n => ⟨n,Nat.le_refl _,(hb n).1⟩
  have h₂ (x : R) (hx : UpperTail f x) : x ≤ b := by
    obtain ⟨n,_,hn⟩ := hx 0
    have := (hb n).2
    grind
  obtain ⟨x,hup,hmin⟩ := hc _ ⟨_,h₁⟩ ⟨b,h₂⟩
  refine ⟨x,?_⟩
  intro e he N
  have h₃ : ∃ y, UpperTail f y ∧ x-e < y := by
    apply Classical.byContradiction
    intro hn
    have hx := hmin (x-e) (fun y hy => by
      apply Classical.byContradiction
      intro h
      exact hn ⟨y,hy,by grind⟩)
    grind
  obtain ⟨y,hy,hxy⟩ := h₃
  have h₄ : ∃ M : Nat, ∀ n, M ≤ n → f n ≤ x+e := by
    apply Classical.byContradiction
    intro hn
    have ht : UpperTail f (x+e) := by
      intro M
      apply Classical.byContradiction
      intro hz
      apply hn
      refine ⟨M,?_⟩
      intro n hmn
      apply Classical.byContradiction
      intro ht
      exact hz ⟨n,hmn,by grind⟩
    have := hup _ ht
    grind
  obtain ⟨M,hM⟩ := h₄
  obtain ⟨n,hn,hf⟩ := hy (N+M)
  have := hM n (by omega)
  exact ⟨n,by omega,by unfold Box; grind⟩

theorem sequence (ha : Accumulates R) (hc : Complete R) (hb : ∀ n, Box b (f n)) :
    ∃ φ, After φ ∧ ∃ x, Tends (fun n => f (φ n)) x := by
  obtain ⟨x,hx⟩ := cluster hc hb
  have hp : (0:R)<1 := by grind
  let g := fun n => hx _ (width_pos hp n) n
  let φ := fun n => Classical.choose (g n)
  have hg (n : Nat) := Classical.choose_spec (g n)
  refine ⟨φ,fun n => (hg n).1,x,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := CapShift101.shrink (s := 1) ha he
  refine ⟨N,?_⟩
  intro n hn
  have h : Box (CapShift101.width 1 n) (f (φ n)-x) := (hg n).2
  have := width_antitone hp hn
  unfold Box at *
  grind

def Cauchy (f : Nat → R) :=
  ∀ e : R, 0 < e → ∃ N, ∀ n m, N ≤ n → N ≤ m → Box e (f n-f m)

theorem cauchy_bound (h : Cauchy f) : ∃ b, ∀ n, Box b (f n) := by
  obtain ⟨N,hN⟩ := h 1 (by grind)
  have h₀ (k : Nat) : ∃ b : R, 0 ≤ b ∧ ∀ n, n ≤ k → Box b (f n) := by
    induction k with
    | zero =>
      refine ⟨1+f 0*f 0,?_,?_⟩
      · have := scalar_box (f 0)
        exact show 0 ≤ 1+f 0*f 0 by unfold Box at *; grind
      · intro n hn
        rw [show n=0 by omega]
        exact scalar_box _
    | succ k ih =>
      obtain ⟨b,hb,hk⟩ := ih
      have := scalar_box (f (k+1))
      have := sq_nonneg (f (k+1))
      refine ⟨b+(1+f (k+1)*f (k+1)),by grind,?_⟩
      intro n hn
      by_cases he : n=k+1
      · rw [he]; unfold Box at *; grind
      · have := hk n (by omega); unfold Box at *; grind
  obtain ⟨b,hb,h₁⟩ := h₀ N
  refine ⟨b+1,?_⟩
  intro n
  by_cases hn : N ≤ n
  · have := hN n N hn (by omega)
    have := h₁ N (by omega)
    unfold Box at *
    grind
  · have := h₁ n (by omega); unfold Box at *; grind

theorem converges (hc : Complete R) (h : Cauchy f) : ∃ x, Tends f x := by
  obtain ⟨_,hb⟩ := cauchy_bound h
  obtain ⟨x,hx⟩ := cluster hc hb
  refine ⟨x,?_⟩
  intro e he
  have := halve e
  obtain ⟨N,hN⟩ := h (e/2) (by grind)
  obtain ⟨m,hm,hf⟩ := hx (e/2) (by grind) N
  refine ⟨N,?_⟩
  intro n hn
  have := hN n m hn hm
  unfold Box at *
  grind

def Bounded (f : Nat → R) := ∃ b : R, ∃ N, ∀ n, N ≤ n → Box b (f n)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Bounded.after (h : Bounded f) (hφ : After φ) :
    Bounded (fun n => f (φ n)) := by
  obtain ⟨b,N,hN⟩ := h
  exact ⟨b,N,fun n hn => hN _ (Nat.le_trans hn (hφ n))⟩

theorem subsequence (ha : Accumulates R) (hc : Complete R) (hb : Bounded f) :
    ∃ φ, After φ ∧ ∃ x, Tends (fun n => f (φ n)) x := by
  obtain ⟨b,N,hN⟩ := hb
  obtain ⟨ψ,hψ,h⟩ := sequence ha hc (f := fun n => f (N+n)) (fun n => hN _ (by omega))
  exact ⟨fun n => N+ψ n,fun n => by have := hψ n; dsimp; omega,h⟩

def Convergent (f : Nat → R) := ∃ x, Tends f x

def All (l : List I) (F : I → Nat → R) (φ : Nat → Nat) :=
  ∀ i ∈ l, Convergent (fun n => F i (φ n))

theorem finite (ha : Accumulates R) (hc : Complete R)
    (l : List I) (F : I → Nat → R) (hb : ∀ i ∈ l, Bounded (F i)) :
    ∃ φ, After φ ∧ All l F φ := by
  induction l with
  | nil => exact ⟨id,fun _ => Nat.le_refl _,fun i hi => by cases hi⟩
  | cons x l ih =>
    obtain ⟨φ,hφ,hl⟩ := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    obtain ⟨ψ,hψ,hy⟩ := subsequence ha hc ((hb x List.mem_cons_self).after hφ)
    refine ⟨_,hφ.comp hψ,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hy
    · obtain ⟨z,hz⟩ := hl i hi
      exact ⟨z,reindex (f := fun n => F i (φ n)) hz hψ⟩

def Refines (φ ψ : Nat → Nat) := ∀ j, ∃ t, j ≤ t ∧ ψ j=φ t

theorem Refines.refl (φ : Nat → Nat) : Refines φ φ := fun j => ⟨j,Nat.le_refl _,rfl⟩

theorem Refines.trans {χ : Nat → Nat} (h : Refines φ ψ) (h' : Refines ψ χ) :
    Refines φ χ := by
  intro j
  obtain ⟨t,ht,he⟩ := h' j
  obtain ⟨u,hu,he'⟩ := h t
  exact ⟨u,Nat.le_trans ht hu,he.trans he'⟩

theorem layers (ha : Accumulates R) (hc : Complete R)
    (l : Nat → List I) (F : I → Nat → R) (hb : ∀ k, ∀ i ∈ l k, Bounded (F i)) :
    ∃ Φ : Nat → Nat → Nat, (∀ n, After (Φ n)) ∧
      (∀ n, Refines (Φ n) (Φ (n+1))) ∧ ∀ n, All (l n) F (Φ (n+1)) := by
  let T := {φ : Nat → Nat // After φ}
  have step (n : Nat) (u : T) :
      ∃ v : T, Refines u.val v.val ∧ All (l n) F v.val := by
    obtain ⟨ψ,hψ,hv⟩ := finite ha hc (l n) (fun i j => F i (u.val j))
      (fun i hi => (hb n i hi).after u.property)
    exact ⟨⟨_,u.property.comp hψ⟩,fun j => ⟨_,hψ j,rfl⟩,hv⟩
  let Φ : Nat → T := Nat.rec (motive := fun _ => T)
    ⟨id,fun j => Nat.le_refl j⟩ (fun n u => Classical.choose (step n u))
  have hh (n : Nat) : Refines (Φ n).val (Φ (n+1)).val ∧ All (l n) F (Φ (n+1)).val :=
    Classical.choose_spec (step n (Φ n))
  exact ⟨fun n => (Φ n).val,fun n => (Φ n).property,fun n => (hh n).1,fun n => (hh n).2⟩

theorem diagonal (ha : Accumulates R) (hc : Complete R)
    (l : Nat → List I) (F : I → Nat → R) (hb : ∀ k, ∀ i ∈ l k, Bounded (F i)) :
    ∃ φ, After φ ∧ ∀ k, All (l k) F φ := by
  obtain ⟨Φ,hΦ,href,hall⟩ := layers ha hc l F hb
  have h₀ (n m : Nat) (hle : n ≤ m) : Refines (Φ n) (Φ m) := by
    induction m with
    | zero =>
      rw [show n=0 by omega]
      exact Refines.refl _
    | succ m ih =>
      by_cases h : n=m+1
      · rw [h]; exact Refines.refl _
      · exact (ih (by omega)).trans (href _)
  refine ⟨fun n => Φ n n,fun n => hΦ n n,?_⟩
  intro k i hi
  obtain ⟨x,hx⟩ := hall k i hi
  refine ⟨x,?_⟩
  intro e he
  obtain ⟨N,hN⟩ := hx e he
  refine ⟨N+k+1,?_⟩
  intro n hn
  obtain ⟨t,ht,heq⟩ := h₀ (k+1) n (by omega) n
  dsimp only
  rw [heq]
  exact hN _ (by omega)


end CapSequential101

#print axioms CapSequential101.follow
#print axioms CapSequential101.widths
#print axioms CapSequential101.sequence
#print axioms CapSequential101.converges
#print axioms CapSequential101.finite
#print axioms CapSequential101.diagonal
