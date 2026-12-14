import Skew
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Trip.A486
theorem rowSm (a : Int) (x y : Vec) : row (vm a x) y = a*row x y := by
  simp only [row,vm]; grind
theorem rowSmR (a : Int) (x y : Vec) : row x (vm a y) = a*row x y := by
  simp only [row,vm]; grind
theorem testP {d : Nat} {x y : Vec} {m : Mat}
    (h : options.all (fun i => options.all (fun j => decide (0 < sign d x y m i j))) = true) :
    Pass d x y m := by
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  intro i j
  exact h i (by cases i <;> decide) j (by cases j <;> decide)
theorem testU {d : Nat} {x : Vec} {m : Mat}
    (h : points.all (fun v => options.all (fun i => options.all
       (fun j => decide (0 < sign d (ap A v) x m i j)))) = true)
    {v : Vec} (hv : Context v) : Pass d (ap A v) x m := by
  intro i j
  apply lin_pos (g := fun w => sign d (ap A w) x m i j) _ _ hv
  · constructor <;> intros <;> simp only [sign,EvAdd,EvScale,rowAddR,rowSmR]
  · intro w hw; exact testP (List.all_eq_true.mp h w hw) i j
theorem testV {d : Nat} {x : Vec} {m : Mat}
    (h : points.all (fun v => options.all (fun i => options.all
       (fun j => decide (0 < sign d x (ap A v) m i j)))) = true)
    {v : Vec} (hv : Context v) : Pass d x (ap A v) m := by
  intro i j
  apply lin_pos (g := fun w => sign d x (ap A w) m i j) _ _ hv
  · constructor <;> intros <;> simp only [sign,EvAdd,EvScale,rowAdd,rowSm]
  · intro w hw; exact testP (List.all_eq_true.mp h w hw) i j
def twice (p : Mat) := A ⬝ (p ⬝ A)
theorem favor2 {d : Nat} {x y : Vec} (i : Pass d x y (twice I))
    (j : Pass d x y (twice Y)) (q : Pass d x y (twice Q)) (k : Nat) :
    Favors d x y (twice (pow k)) := by
  refine gap (fun p => Favors d x y (twice p)) ?_
    (favor (by unfold closed; decide +kernel) i)
    (favor (by unfold closed; decide +kernel) j)
    (favor (by unfold closed; decide +kernel) q) k
  intro a b ha hb l r e
  have t := ha l r e
  have u := hb l r e
  simp only [gain,twice,sumL,sumR,EvSum,EvAdd,pairAdd] at t u ⊢
  omega

abbrev p3 := ap A a3
abbrev bRoot := ap B4 a0
theorem oo : Favors 1 a0 a0 A :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem po : Favors 0 p3 a0 A :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem op : Favors 1 a0 p3 A :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem uo {v : Vec} (h : Context v) : Favors 0 (ap A v) a0 A :=
  favor (by unfold closed; decide +kernel) (testU (by decide +kernel) h)
theorem ou {v : Vec} (h : Context v) : Favors 1 a0 (ap A v) A :=
  favor (by unfold closed; decide +kernel) (testV (by decide +kernel) h)
theorem po2 (k : Nat) : Favors 0 p3 a0 (twice (pow k)) :=
  favor2 (testP (by decide +kernel)) (testP (by decide +kernel)) (testP (by decide +kernel)) k
theorem op2 (k : Nat) : Favors 1 a0 p3 (twice (pow k)) :=
  favor2 (testP (by decide +kernel)) (testP (by decide +kernel)) (testP (by decide +kernel)) k
theorem uo2 (k : Nat) {v : Vec} (h : Context v) : Favors 0 (ap A v) a0 (twice (pow k)) :=
  favor2 (testU (by decide +kernel) h) (testU (by decide +kernel) h) (testU (by decide +kernel) h) k
theorem ou2 (k : Nat) {v : Vec} (h : Context v) : Favors 1 a0 (ap A v) (twice (pow k)) :=
  favor2 (testV (by decide +kernel) h) (testV (by decide +kernel) h) (testV (by decide +kernel) h) k
theorem bb : Favors 1 bRoot bRoot B4 :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem bz : Favors 0 bRoot a7 B4 :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem zb : Favors 1 a7 bRoot B4 :=
  favor (by unfold closed; decide +kernel) (testP (by decide +kernel))
theorem pu (k : Nat) : Favors 0 p3 (ap A (ap (pow k) a0)) A := by
  apply favor (by unfold closed; decide +kernel)
  refine gap (fun t => Pass 0 p3 (ap A (ap t a0)) A) ?_ (testP (by decide +kernel))
    (testP (by decide +kernel)) (testP (by decide +kernel)) k
  intro a b ha hb i j
  have x := ha i j
  have y := hb i j
  simp only [sign,EvSum,EvAdd,rowAdd] at x y ⊢; omega
theorem up (k : Nat) : Favors 1 (ap A (ap (pow k) a0)) p3 A := by
  apply favor (by unfold closed; decide +kernel)
  refine gap (fun t => Pass 1 (ap A (ap t a0)) p3 A) ?_ (testP (by decide +kernel))
    (testP (by decide +kernel)) (testP (by decide +kernel)) k
  intro a b ha hb i j
  have x := ha i j
  have y := hb i j
  simp only [sign,EvSum,EvAdd,rowAddR] at x y ⊢; omega
end Trip.A486
