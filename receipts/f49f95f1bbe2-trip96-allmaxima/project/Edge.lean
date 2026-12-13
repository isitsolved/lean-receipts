import Preference
import Endpoints
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Trip.A486
theorem lin_nn {g : Vec → Int} (hg : Lin g) (h : ∀ x ∈ points, 0 ≤ g x)
    {x : Vec} (hx : Context x) : 0 ≤ g x := by
  rcases hx with ⟨i,rfl⟩|⟨i,v,hv,rfl⟩
  · exact h _ (by cases i <;> decide +kernel)
  have a := h (ap (mat i) e1) (by cases i <;> decide +kernel)
  have b := h (ap (mat i) e2) (by cases i <;> decide +kernel)
  have c := h (ap (mat i) e3) (by cases i <;> decide +kernel)
  have d : va (vm v.1 e1) (va (vm v.2.1 e2) (vm v.2.2 e3)) = v := by
    simp [va,vm,e1,e2,e3]
  have t := congrArg (fun w => g (ap (mat i) w)) d
  simp only [EvAdd,EvScale,hg.1 _ _,hg.2 _ _] at t
  rw [← t]
  have hl (j k : Int) (hj : 0 ≤ j) (hk : 0 ≤ k) : 0 ≤ j*k := Int.mul_nonneg hj hk
  have t1 := hl _ _ hv.1 a
  have t2 := hl _ _ hv.2.1 b
  have t3 := hl _ _ hv.2.2.1 c
  unfold Positive at hv
  omega

def Slide (x : Vec) (m g : Mat) (y : Vec) :=
  pair (ap g (ap m x)) y - pair (ap m (ap g x)) y
theorem slideLin (x : Vec) (m g : Mat) : Lin (Slide x m g) := by
  constructor <;> intros <;> simp only [Slide,pairAddR,pairScaleR] <;> grind
theorem liftSlide {x : Vec} {m g : Mat} (h : points.all (fun v => decide (0 ≤ Slide x m g v)) = true)
    {v : Vec} (hv : Context v) : 0 ≤ Slide x m g v := by
  apply lin_nn (slideLin _ _ _) _ hv
  intro u hu; exact of_decide_eq_true (List.all_eq_true.mp h u hu)
theorem liftSlideB {g : Mat}
    (h : options.all (fun i => decide (0 ≤ Slide a0 B4 g (init i))) = true)
    (h' : options.all (fun i => points.all (fun v => decide (0 ≤ Slide a0 B4 g (ap (mat i) v)))) = true)
    (j : Start) (w : W) : 0 ≤ Slide a0 B4 g (play w (init j)) := by
  cases e : w.reverse with
  | nil =>
    simp at e; subst w
    exact of_decide_eq_true (List.all_eq_true.mp h j (by cases j <;> decide))
  | cons i l =>
    rw [← List.reverse_reverse w,e,List.reverse_cons,play_cat]
    have hl : Lin (fun x => Slide a0 B4 g (ap (mat i) x)) := by
      constructor <;> intros <;> simp only [EvAdd,EvScale,(slideLin _ _ _).1 _ _,(slideLin _ _ _).2 _ _]
    apply lin_nn hl _ (ctx j l.reverse)
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h' i (by cases i <;> decide)) v hv)
def Edge (i l : Start) := (i = .a ∧ l = .z) ∨ (i = .z ∧ l = .b)
theorem slide {i l : Start} (e : Edge i l) (j : Start) (w : W) (k : Nat) :
    0 ≤ Slide (init i) (mat l) (pow k) (play w (init j)) := by
  refine gap (fun p => 0 ≤ Slide (init i) (mat l) p (play w (init j))) ?_ ?_ ?_ ?_ k
  · intro a b ha hb
    simp only [Slide,EvSum,EvAdd,pairAdd] at ha hb ⊢
    omega
  · simp [Slide,evI]
  all_goals
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact liftSlide (x := a3) (m := A) (by decide +kernel) (ctx j w)
    · exact liftSlideB (by decide +kernel) (by decide +kernel) j w
theorem replaceWord {n : Nat} {i j : Start} {w v : W} (hn : 100 ≤ n) (att : Attains n i j w)
    (e : wt v = wt w) (h : val i j w ≤ val i j v) : Attains n i j v := by
  have hh : size i j v = n := by rw [size,e]; exact att.1
  exact ⟨hh,Int.le_antisymm (bound (by omega) i j v hh) (by rw [← att.2]; exact h)⟩
theorem push {n : Nat} {i l j : Start} (hn : 100 ≤ n) (e : Edge i l) (k : Nat) (w : W)
    (att : Attains n i j (ys k ++ [l] ++ w)) : Attains n i j ([l] ++ ys k ++ w) := by
  apply replaceWord hn att
  · simp only [wt_cat]; omega
  · unfold val
    have H := slide e j w.reverse k
    simp only [Slide] at H
    rw [play_cat,play_cat _ w,back w,back w]
    simp only [play_cat,play_ys,play]
    exact Int.sub_nonneg.mp H
theorem ysrev (k : Nat) : (ys k).reverse = ys k := by simp [ys]
theorem pushR {n : Nat} {i l j : Start} (hn : 100 ≤ n) (e : Edge j l) (k : Nat) (w : W)
    (att : Attains n i j (w ++ [l] ++ ys k)) : Attains n i j (w ++ ys k ++ [l]) := by
  have a : Attains n j i (ys k ++ [l] ++ w.reverse) := by
    simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using revAttain att
  have b := revAttain (push hn e k w.reverse a)
  simpa only [List.reverse_append,List.reverse_reverse,ysrev,List.reverse_singleton,List.append_assoc] using b
theorem yadd (k l : Nat) : ys k ++ ys l = ys (k+l) := by
  induction k with
  | zero => simp [ys]
  | succ k ih => rw [Nat.succ_add,ys,List.replicate_succ,List.cons_append,← ys,ih]; simp only [ys,List.replicate_succ]
end Trip.A486
