import CapSector101

/-!
# Median slope separation and opposite real orders on affine line blocks

Use the coordinate medians and one of four wide cones.  The strict order is
on the first group, while a weak reversed order suffices on the second.
-/

namespace CapSlopeOrder101
open Lean.Grind CapAD101 CapBall101 CapSector101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {F V I R : Type} [Field F] [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]


theorem max_at (s : List V) (h : 0<s.length) (f : V → R) :
    ∃ z∈s, ∀ a∈s, f a ≤ f z := by
  induction s with
  | nil => simp at h
  | cons z s ih =>
    by_cases h' : 0<s.length
    · obtain ⟨a,ha,hf⟩ := ih h'
      by_cases he : f z≤f a
      · exact ⟨a,List.mem_cons_of_mem _ ha,List.forall_mem_cons.mpr ⟨he,hf⟩⟩
      · exact ⟨z,List.mem_cons_self,List.forall_mem_cons.mpr ⟨by grind,by grind⟩⟩
    · have hz : s=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz]

theorem pop_mono (s : List V) {P Q : V → Prop} (h : ∀ z∈s, P z → Q z) :
    pop s P ≤ pop s Q := by
  apply mass_mono
  intro z hz
  by_cases hp : P z
  · rw [tick_true hp,tick_true (h z hz hp)];omega
  · rw [tick_false hp];omega

theorem pop_true (s : List V) {P : V → Prop} (h : ∀ z∈s, P z) :
    pop s P=s.length := by
  unfold pop
  have he := mass_congr (s:=s) (f:=fun z => tick (P z)) (g:=fun _ => 1)
    (fun z hz => tick_true (h z hz))
  rw [he,mass_const,Nat.mul_one]

theorem pop_alt (s : List V) (P : V → Prop) :
    pop s P+pop s (fun a => ¬P a)=s.length := by
  rw [←select_length,←select_length]
  exact CapOrient101.parts s P

theorem median (s : List V) (h : 0<s.length) (f : V → R) :
    ∃ m : R, 2*pop s (fun a => f a < m) ≤ s.length ∧
      2*pop s (fun a => m < f a) ≤ s.length := by
  let high := fun t => 2*pop s (fun a => f a ≤ t)≥s.length
  let l := CapBinary101.choose s (fun z => high (f z))
  obtain ⟨z,hz,hf⟩ := max_at s h f
  have hh : z∈l := by
    apply (CapBinary101.mem_choose _ _).mpr
    refine ⟨hz,?_⟩
    unfold high
    rw [pop_true s hf]
    omega
  obtain ⟨x,hx,hmin⟩ := max_at l (List.length_pos_of_mem hh) (fun a => -f a)
  refine ⟨f x,?_,?_⟩
  · let l' := CapBinary101.choose s (fun a => f a < f x)
    by_cases h' : 0<l'.length
    · obtain ⟨b,hb,he⟩ := max_at l' h' f
      have hm := pop_mono s (P:=fun a => f a<f x) (Q:=fun a => f a≤f b)
        (fun a ha h => he a ((CapBinary101.mem_choose _ _).mpr ⟨ha,h⟩))
      have hl := (CapBinary101.mem_choose _ _).mp hb
      have hn : ¬high (f b) := by
        intro hu
        have := hmin b ((CapBinary101.mem_choose _ _).mpr ⟨hl.1,hu⟩)
        grind
      unfold high at hn
      omega
    · rw [←select_length]
      change 2*l'.length ≤ _
      omega
  · have ht := ((CapBinary101.mem_choose _ _).mp hx).2
    unfold high at ht
    have he := pop_alt s (fun a => f a ≤ f x)
    have hm := pop_mono s (P:=fun a => f x<f a) (Q:=fun a => ¬f a≤f x)
      (fun _ _ _ => by grind)
    omega

def turns (R : Type) [Field R] : List (R × R) := [(1,0),(-1,0),(0,1),(0,-1)]

def main (e : Plane F R) (o t : R × R) (z : F) :=
  t.1*(e.re z-o.1)+t.2*(e.im z-o.2)

def side (e : Plane F R) (o t : R × R) (z : F) :=
  t.1*(e.im z-o.2)-t.2*(e.re z-o.1)

def Major (e : Plane F R) (o t : R × R) (z : F) :=
  0<main e o t z ∧ -(main e o t z) ≤ side e o t z ∧ side e o t z ≤ main e o t z

def Back (e : Plane F R) (o t : R × R) (r : Bool) (z : F) :=
  main e o t z≤0 ∧ (if r then side e o t z else -side e o t z) ≤ 0

theorem not_center (e : Plane F R) (o : R × R) {z : F} (h : (e.re z,e.im z)≠o) :
    ∃ t ∈ turns R, Major e o t z := by
  apply Classical.byContradiction
  intro h'
  have hh : ∀ t∈turns R, ¬Major e o t z := fun t ht h₁ => h' ⟨t,ht,h₁⟩
  simp only [turns,List.forall_mem_cons,Major,main,side] at hh
  exact h (Prod.ext (by simp only; grind) (by simp only;grind))

theorem choose_turn (e : Plane F R) (s : List V) (f : V → F) (o : R × R) :
    ∃ t∈turns R, pop s (fun a => (e.re (f a),e.im (f a))≠o) ≤
      4*pop s (fun a => Major e o t (f a)) := by
  have h : pop s (fun a => (e.re (f a),e.im (f a))≠o) ≤
      mass s (fun a => mass (turns R) (fun t => tick (Major e o t (f a)))) := by
    apply mass_mono
    intro a _
    by_cases hn : (e.re (f a),e.im (f a))≠o
    · obtain ⟨t,ht,hg⟩ := not_center e o hn
      have hu := mass_elem ht (fun t => tick (Major e o t (f a)))
      rw [tick_true hg] at hu
      rw [tick_true hn]
      exact hu
    · rw [tick_false hn];omega
  rw [mass_comm] at h
  obtain ⟨t,ht,hm⟩ := maximize (turns R) (by simp [turns]) (fun t => pop s (fun a => Major e o t (f a)))
  have h' := mass_mono (g:=fun _ => pop s (fun a => Major e o t (f a))) hm
  rw [mass_const] at h'
  exact ⟨t,ht,Nat.le_trans h h'⟩

theorem pop_join (s : List V) {P Q T : V → Prop} (h : ∀ a∈s, T a → P a ∨ Q a) :
    pop s T ≤ pop s P + pop s Q := by
  unfold pop
  rw [←mass_add]
  apply mass_mono
  intro a ha
  by_cases h' : T a
  · rw [tick_true h']
    rcases h a ha h' with hp|hq
    · rw [tick_true hp];omega
    · rw [tick_true hq];omega
  · rw [tick_false h'];omega

theorem median_turn (e : Plane F R) (s : List V) (h : 0<s.length) (f : V → F) :
    ∃ o t : R × R, ∃ r : Bool,
      pop s (fun a => (e.re (f a),e.im (f a))≠o) ≤ 4*pop s (fun a => Major e o t (f a)) ∧
      s.length ≤ 4*pop s (fun a => Back e o t r (f a)) := by
  obtain ⟨u,hu,hu'⟩ := median s h (fun a => e.re (f a))
  obtain ⟨w,hw,hw'⟩ := median s h (fun a => e.im (f a))
  let o := (u,w)
  obtain ⟨t,ht,hg⟩ := choose_turn e s f o
  have h₁ : 2*pop s (fun a => 0<main e o t (f a)) ≤ s.length := by
    simp only [turns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (pop_mono s
        (fun _ _ hh => by simp only [main,o,h] at hh;grind))) hu'
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (pop_mono s
        (fun _ _ hh => by simp only [main,o,h] at hh;grind))) hu
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (pop_mono s
        (fun _ _ hh => by simp only [main,o,h] at hh;grind))) hw'
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (pop_mono s
        (fun _ _ hh => by simp only [main,o,h] at hh;grind))) hw
  have hh := pop_alt s (fun a => 0<main e o t (f a))
  have h₂ := pop_join s (P:=fun a => Back e o t true (f a))
    (Q:=fun a => Back e o t false (f a)) (T:=fun a => ¬ 0<main e o t (f a))
    (fun _ _ _ => by simp only [Back,if_true,Bool.false_eq_true,if_false];grind)
  by_cases h₃ : s.length ≤ 4*pop s (fun a => Back e o t true (f a))
  · exact ⟨o,t,true,hg,h₃⟩
  · exact ⟨o,t,false,hg,by omega⟩

def test (e : Plane F R) (d o t : R × R) (r : Bool) (x y : F) :=
  let X := U e d y-o.1*U e d x+o.2*W e d x
  let Y := W e d y-o.2*U e d x-o.1*W e d x
  let u := t.1*X+t.2*Y
  let w := t.1*Y-t.2*X
  2*u+(if r then w else -w)

def form (u w a b : R) := 2*(a*u-b*w)+(b*u+a*w)

theorem form_pos {u w a b : R} (hn : Narrow u w)
    (hm : 0<a ∧ -a≤b ∧ b≤a) : 0<form u w a b := by
  have hu : 0<u := by unfold Narrow at hn;grind
  have hp := OrderedRing.mul_pos hm.1 hu
  have h₁ := OrderedRing.mul_pos hm.1 (by unfold Narrow at hn;grind : 0<u+3*w)
  have h₂ := OrderedRing.mul_nonneg (by grind : 0≤a+b)
    (by unfold Narrow at hn;grind : 0≤u-2*w)
  unfold form
  grind

theorem form_nonpos {u w a b : R} (hn : Narrow u w)
    (ha : a≤0) (hb : b≤0) : form u w a b ≤ 0 := by
  have h₁ := OrderedRing.mul_nonneg (by grind : 0≤ -a)
    (by unfold Narrow at hn;grind : 0≤2*u+w)
  have h₂ := OrderedRing.mul_nonneg (by grind : 0≤ -b)
    (by unfold Narrow at hn;grind : 0≤u-2*w)
  unfold form
  grind

theorem test_diff (e : Plane F R) (d o t : R × R) (r : Bool) {a b p q m : F}
    (hl : q-p=m*(b-a)) :
    test e d o t r b q - test e d o t r a p =
      form (U e d b-U e d a) (if r then W e d b-W e d a else -(W e d b-W e d a))
        (main e o t m) (if r then side e o t m else -(side e o t m)) := by
  have hr := congrArg e.re hl
  have hi := congrArg e.im hl
  rw [e.re_sub,e.re_mul,e.re_sub,e.im_sub] at hr
  rw [e.im_sub,e.im_mul,e.re_sub,e.im_sub] at hi
  have hx : e.re q=e.re p+(e.re m*(e.re b-e.re a)-e.im m*(e.im b-e.im a)) := by grind
  have hy : e.im q=e.im p+(e.im m*(e.re b-e.re a)+e.re m*(e.im b-e.im a)) := by grind
  simp only [test,form,U,W,main,side,hx,hy]
  cases r <;> simp only [if_true,Bool.false_eq_true,if_false] <;> grind

theorem increasing {e : Plane F R} {d o t : R × R} {r : Bool} {a b p q m : F}
    (h : sector e d a b) (hm : Major e o t m) (hl : q-p=m*(b-a)) :
    test e d o t r a p < test e d o t r b q := by
  have he := test_diff e d o t r hl
  have h₁ : Narrow (U e d b-U e d a) (if r then W e d b-W e d a else -(W e d b-W e d a)) := by
    unfold sector Narrow at h
    unfold Narrow
    split <;> grind
  have h₂ := form_pos (a:=main e o t m) (b:=if r then side e o t m else -(side e o t m))
    h₁ (by unfold Major at hm;split <;> grind)
  grind

theorem decreasing {e : Plane F R} {d o t : R × R} {r : Bool} {a b p q m : F}
    (h : sector e d a b) (hm : Back e o t r m) (hl : q-p=m*(b-a)) :
    test e d o t r b q ≤ test e d o t r a p := by
  have he := test_diff e d o t r hl
  have h₁ : Narrow (U e d b-U e d a) (if r then W e d b-W e d a else -(W e d b-W e d a)) := by
    unfold sector Narrow at h
    unfold Narrow
    split <;> grind
  have h₂ := form_nonpos h₁ hm.1 hm.2
  grind

end
end CapSlopeOrder101

#print axioms CapSlopeOrder101.median_turn
#print axioms CapSlopeOrder101.increasing
#print axioms CapSlopeOrder101.decreasing

