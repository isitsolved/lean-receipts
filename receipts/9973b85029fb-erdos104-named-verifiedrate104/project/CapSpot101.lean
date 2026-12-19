import CapOrder101
import CapPropagation101
/-!
# A positive tent contains a genuine support point

Dyadic refinements choose nested squares of positive value. Completeness gives
a point in their intersection; testing other positive radii requires only
monotonicity on Lipschitz functions, not countable additivity or stability.
-/
namespace CapSpot101
open Lean.Grind CapChart101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101 CapHats101 CapScalar101
  CapPropagation101 CapOrder101 CapApproach101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {r h a b t u s w x y : R} {Z : State R} {p c : R×R}

theorem split_hat (s x : R) (hh : 0≤h) :
    tent s (2*h) x = tent (s-h) h x+2*tent s h x+tent (s+h) h x := by
  have shift (a b : R) : tent (s+a) b x = tent a b (x-s) := by
    unfold tent
    split <;> split <;> grind
  have h₀ := shift 0 (2*h)
  have h₁ := shift (-h) h
  have h₂ := shift 0 h
  have h₃ := shift h h
  have h₄ := tent_refine h (x-s) hh
  rw [show s+0=s by grind] at h₀ h₂
  rw [show s+-h=s-h by grind] at h₁
  grind

theorem half_x (hz : Algebra Z) (hh : 0≤h) (hw : 0≤w)
    (hp : 0<Z (xy a (2*h) b w)) :
    ∃ x, Box h (a-x) ∧ 0<Z (xy x h b w) := by
  have he : xy a (2*h) b w = fun x y =>
      xy (a-h) h b w x y + 2*xy a h b w x y + xy (a+h) h b w x y := by
    funext x y
    unfold xy
    rw [split_hat a x hh]
    grind
  have hl := lip_xy hh hw
  rw [he,hz.blend (hl (a-h) b) (hl a b) (hl (a+h) b)] at hp
  by_cases h₁ : 0<Z (xy (a-h) h b w)
  · exact ⟨a-h,by unfold Box;grind,h₁⟩
  by_cases h₂ : 0<Z (xy a h b w)
  · exact ⟨a,by unfold Box;grind,h₂⟩
  exact ⟨a+h,by unfold Box;grind,by grind⟩

theorem half_y (hz : Algebra Z) (hh : 0≤h) (hw : 0≤w)
    (hp : 0<Z (xy a w b (2*h))) :
    ∃ y, Box h (b-y) ∧ 0<Z (xy a w y h) := by
  have he : xy a w b (2*h) = fun x y =>
      xy a w (b-h) h x y + 2*xy a w b h x y + xy a w (b+h) h x y := by
    funext x y
    unfold xy
    rw [split_hat b y hh]
    grind
  have hl := lip_xy hw hh a
  rw [he,hz.blend (hl (b-h)) (hl b) (hl (b+h))] at hp
  by_cases h₁ : 0<Z (xy a w (b-h) h)
  · exact ⟨b-h,by unfold Box;grind,h₁⟩
  by_cases h₂ : 0<Z (xy a w b h)
  · exact ⟨b,by unfold Box;grind,h₂⟩
  exact ⟨b+h,by unfold Box;grind,by grind⟩

def Hit (Z : State R) (p : R×R) (h : R) := 0<Z (xy p.1 h p.2 h)

theorem half (hz : Algebra Z) (hr : 0<r) (hp : Hit Z c r) :
    ∃ p, Near (r/2) c p ∧ Hit Z p (r/2) := by
  unfold Hit at hp
  have h₂ := halve r
  have h₁ : 0≤r/2 := by grind
  have h₃ : 0<Z (xy c.1 (2*(r/2)) c.2 r) := by rw [show 2*(r/2)=r by grind];exact hp
  obtain ⟨x,hx,h₄⟩ := half_x hz h₁ (by grind : 0≤r) h₃
  have h₅ : 0<Z (xy x (r/2) c.2 (2*(r/2))) := by rw [show 2*(r/2)=r by grind];exact h₄
  obtain ⟨y,hy,h₆⟩ := half_y hz h₁ h₁ h₅
  exact ⟨(x,y),⟨hx,hy⟩,h₆⟩

theorem nest (hz : Algebra Z) (hr : 0<r) (hp : Hit Z c r) :
    ∃ Q : Nat → R×R, Q 0=c ∧ (∀ n, Hit Z (Q n) (CapShift101.width r n)) ∧
      ∀ n, Near (CapShift101.width r (n+1)) (Q n) (Q (n+1)) := by
  have choose (s:Nat × (R×R)) :
      ∃ q, Hit Z s.2 (CapShift101.width r s.1) →
        Near (CapShift101.width r (s.1+1)) s.2 q ∧ Hit Z q (CapShift101.width r (s.1+1)) := by
    by_cases h : Hit Z s.2 (CapShift101.width r s.1)
    · obtain ⟨q,hq⟩ := half hz (width_pos hr s.1) h
      exact ⟨q,fun _ => hq⟩
    exact ⟨c,fun hp' => False.elim (h hp')⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice choose
  let Q : Nat → R×R := Nat.rec c (fun n p => f (n,p))
  have hQ (n:Nat) : Hit Z (Q n) (CapShift101.width r n) := by
    induction n with
    | zero => exact hp
    | succ n ih => exact (hf (n,Q n) ih).2
  exact ⟨Q,rfl,hQ,fun n => (hf (n,Q n) (hQ n)).1⟩

theorem limit (hc : Complete R) (hr : 0<r) (X : Nat → R)
    (hs : ∀n,Box (CapShift101.width r (n+1)) (X n-X (n+1))) :
    ∃ x,∀n,Box (CapShift101.width r n) (X n-x) := by
  have hh (i j : Nat) (h : i≤j) :
      X i-CapShift101.width r i≤X j-CapShift101.width r j ∧ X j+CapShift101.width r j≤X i+CapShift101.width r i := by
    induction h with
    | refl => grind
    | @step j _ ih =>
      have h₁ := hs j
      unfold Box at h₁
      have h₂ := halve (CapShift101.width r j)
      rw [CapShift101.width] at h₁ ⊢
      grind
  have hu (i j : Nat) : X i-CapShift101.width r i≤X j+CapShift101.width r j := by
    have hi := width_pos hr i
    have hj := width_pos hr j
    by_cases h : i≤j
    · have := hh i j h;grind
    have := hh j i (by omega);grind
  let P := fun x:R => ∃n,x=X n-CapShift101.width r n
  have hb (j:Nat) : ∀x, P x → x≤X j+CapShift101.width r j := by
    intro x hx
    obtain ⟨i,rfl⟩ := hx
    exact hu i j
  obtain ⟨x,hx,hm⟩ := hc P ⟨_,0,rfl⟩ ⟨_,hb 0⟩
  refine ⟨x,fun n => ?_⟩
  have := hx _ ⟨n,rfl⟩
  have := hm _ (hb n)
  unfold Box
  grind

theorem larger_tent (hp : Box h (a-b)) (hh : 2*h≤r) (x : R) :
    tent a h x ≤ tent b r x := by
  unfold tent Box at *
  split <;> split <;> grind

theorem larger (hp : Positive Z) (hh : 0<h) (hh' : 2*h≤r)
    (hc : Near h c p) (ht : Hit Z c h) : Hit Z p r := by
  have hu : 0≤h := by grind
  have hv : 0≤r := by grind
  have he : Z (xy c.1 h c.2 h) ≤ Z (xy p.1 r p.2 r) := by
    apply hp (lip_xy hu hu _ _) (lip_xy hv hv _ _)
    intro x y
    exact mul_le (tent_bounds hu _ _).1 (tent_bounds hu _ _).1
      (larger_tent hc.1 hh' x) (larger_tent hc.2 hh' y)
  unfold Hit at *
  grind

theorem inside (ha : Accumulates R) (hc : Complete R) (hp : Positive Z)
    (hz : Algebra Z) (hr : 0<r) (ht : 0<Z (xy c.1 r c.2 r)) :
    ∃ p, Near r c p ∧ Spot Z p := by
  obtain ⟨Q,h₀,hQ,hq⟩ := nest (c:=c) hz hr ht
  obtain ⟨x,hx⟩ := limit hc hr (fun n => (Q n).1) (fun n => (hq n).1)
  obtain ⟨y,hy⟩ := limit hc hr (fun n => (Q n).2) (fun n => (hq n).2)
  have hn (n:Nat) : Near (CapShift101.width r n) (Q n) (x,y) := ⟨hx n,hy n⟩
  refine ⟨(x,y),?_,?_⟩
  · rw [←h₀]
    exact hn 0
  intro s hs
  have hd := halve s
  obtain ⟨n,hns⟩ := CapShift101.shrink (s:=r) ha (show 0<s/2 by grind)
  exact larger hp (width_pos hr n) (by grind : 2*CapShift101.width r n≤s) (hn n) (hQ n)

theorem nearby (ha : Accumulates R) (hc : Complete R) (hp : Positive Z)
    (hz : Algebra Z) (hr : 0<r) (ht : 0<Z (xy c.1 r c.2 r)) :
    ∃ p, Near (2*r) c p ∧ Spot Z p := by
  obtain ⟨p,hp,hz⟩ := inside (c:=c) ha hc hp hz hr ht
  exact ⟨p,near_widen hp (by grind),hz⟩

end
end CapSpot101
