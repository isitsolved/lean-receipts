import Words
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Trip.A486
def e1 : Vec := (1,0,0)
def e2 : Vec := (0,1,0)
def e3 : Vec := (0,0,1)
def options : List Start := [.z,.a,.b]
def points := options.map init ++ options.flatMap fun i => [ap (mat i) e1,ap (mat i) e2,ap (mat i) e3]
def Lin (g : Vec → Int) := (∀ x y, g (va x y) = g x + g y) ∧ (∀ t x, g (vm t x) = t*g x)
theorem lin_pos {g : Vec → Int} (hg : Lin g) (h : ∀ x ∈ points, 0 < g x)
    {x : Vec} (hx : Context x) : 0 < g x := by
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
  have hl (j k : Int) (hj : 0 ≤ j) (hk : 0 < k) : j ≤ j*k := by
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hj
  have t1 := hl _ _ hv.1 a
  have t2 := hl _ _ hv.2.1 b
  have t3 := hl _ _ hv.2.2.1 c
  unfold Positive at hv
  omega
theorem pairAddR (x y z : Vec) : pair x (va y z) = pair x y + pair x z := by
  rw [pairSym,pairAdd,pairSym y,pairSym z]
theorem pairScaleR (a : Int) (x z : Vec) : pair x (vm a z) = a*pair x z := by
  rw [pairSym,pairScale,pairSym]
abbrev wins (a b : Mat) (x y : Vec) := pair (ap a x) y < pair (ap b x) y
def winCheck (a b : Mat) := points.all fun x => points.all fun y => decide (wins a b x y)
def Wins (a b : Mat) := ∀ x y, Context x → Context y → wins a b x y
theorem win_ok (a b : Mat) (ok : winCheck a b = true) : Wins a b := by
  intro x y hx hy
  simp only [winCheck,List.all_eq_true,decide_eq_true_eq,wins] at ok
  let f := fun u v => pair (ap b u) v - pair (ap a u) v
  have hl : Lin (fun u => f u y) := by
    constructor <;> intros <;> simp only [f,EvAdd,EvScale,pairAdd,pairScale] <;> grind
  suffices 0 < f x y by unfold f at this; unfold wins; omega
  apply lin_pos hl _ hx
  intro u hu
  have hr : Lin (f u) := by
    constructor <;> intros <;> simp only [f,pairAddR,pairScaleR] <;> grind
  apply lin_pos hr _ hy
  intro v hv
  exact Int.sub_pos_of_lt (ok u hu v hv)
def Probe := Mat → Mat → Bool
def scan (p : Probe) : List (Mat × Mat) → Mat → Mat → Bool
 | [],a,b => p a b
 | (c,d)::l,a,b => scan p l (c ⬝ a) (d ⬝ b) &&
    scan p l (c ⬝ (Y ⬝ a)) (d ⬝ (Y ⬝ b)) &&
    scan p l (c ⬝ (Q ⬝ a)) (d ⬝ (Q ⬝ b))
def evalsM : List (Mat × Mat) → List Nat → Mat → Mat → Mat × Mat
 | (c,d)::l,k::ks,a,b => evalsM l ks (c ⬝ (pow k ⬝ a)) (d ⬝ (pow k ⬝ b))
 | _,_,a,b => (a,b)
theorem evalplus (l : List (Mat × Mat)) (ks : List Nat) (a b u v : Mat) :
    evalsM l ks (ma a u) (ma b v) =
    (ma (evalsM l ks a b).1 (evalsM l ks u v).1,ma (evalsM l ks a b).2 (evalsM l ks u v).2) := by
  induction l generalizing ks a b u v with
  | nil => rfl
  | cons cd l ih =>
    cases ks with
    | nil => rfl
    | cons k ks => simp only [evalsM,sumR]; exact ih _ _ _ _ _
theorem scan_ok (p : Probe) (x y : Vec)
    (h : ∀ a b, p a b = true → wins a b x y)
    (l : List (Mat × Mat)) (ks : List Nat) (e : ks.length = l.length) (a b : Mat)
    (ok : scan p l a b = true) : wins (evalsM l ks a b).1 (evalsM l ks a b).2 x y := by
  induction l generalizing ks a b with
  | nil => exact h _ _ ok
  | cons cd l ih =>
    obtain ⟨c,d⟩ := cd
    cases ks with
    | nil => simp at e
    | cons k ks =>
      simp only [scan,Bool.and_eq_true] at ok
      simp only [List.length_cons,Nat.succ.injEq] at e
      let g := fun m => evalsM l ks (c ⬝ (m ⬝ a)) (d ⬝ (m ⬝ b))
      refine gap (fun m => wins (g m).1 (g m).2 x y) ?_ ?_ ?_ ?_ k
      · intro t u ht hu
        simp only [g,wins,sumL,sumR,evalplus,EvSum,pairAdd] at ht hu ⊢
        omega
      · simp only [g,one_mul]; exact ih ks e _ _ ok.1.1
      · exact ih ks e _ _ ok.1.2
      · exact ih ks e _ _ ok.2
theorem sw (l : List (Mat × Mat)) (ks : List Nat) (a b : Mat)
    (e : ks.length = l.length) (ok : scan winCheck l a b = true)
    (x y : Vec) (hx : Context x) (hy : Context y) :
    wins (evalsM l ks a b).1 (evalsM l ks a b).2 x y :=
  scan_ok winCheck x y (fun i j h => win_ok i j h _ _ hx hy) l ks e a b ok
end Trip.A486
