import Algebra
import EndGame
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Trip.A486
abbrev W := List Start
def cost : Start → Nat | .z => 10 | .a => 14 | .b => 18
def wt : W → Nat | [] => 0 | i::is => cost i + wt is
def play : W → Vec → Vec | [],v => v | i::is,v => play is (ap (mat i) v)
def val (i j : Start) (w : W) := pair (play w (init i)) (init j)
def size (i j : Start) (w : W) := 4 + age i + age j + wt w
theorem wt_cat (p q : W) : wt (p++q) = wt p + wt q := by
  induction p with
  | nil => simp [wt]
  | cons i p ih => simp only [List.cons_append,wt,ih,Nat.add_assoc]
theorem play_cat (p q : W) (v : Vec) : play (p++q) v = play q (play p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons i p ih => rw [List.cons_append,play,ih]; rfl
theorem back (p : W) (u v : Vec) : pair (play p u) v = pair u (play p.reverse v) := by
  induction p generalizing u with
  | nil => rfl
  | cons i p ih =>
    rw [play,ih,symmetric,List.reverse_cons,play_cat]; rfl
theorem reverseVal (i j : Start) (p : W) : val i j p = val j i p.reverse := by
  unfold val; rw [back,pairSym]
theorem reverseSize (i j : Start) (p : W) : size i j p = size j i p.reverse := by
  have h : wt p.reverse = wt p := by
    induction p with
    | nil => rfl
    | cons i p ih => simp only [List.reverse_cons,wt_cat,ih,wt]; omega
  unfold size; omega
def ys (n : Nat) : W := List.replicate n .a
theorem play_ys (n : Nat) (v : Vec) : play (ys n) v = ap (pow n) v := by
  induction n generalizing v with
  | zero => exact (evI v).symm
  | succ n ih =>
    rw [ys,List.replicate_succ,play,← ys,ih,← climb,evmm]; rfl
theorem wt_ys (n : Nat) : wt (ys n) = 14*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ys,List.replicate_succ,wt,← ys,ih,cost]; omega
def cv (v : V) : Vec := (v.1,v.2.1,v.2.2)
theorem block (i : Start) (v : V) : cv (run (Xs i) (run K v)) = ap (mat i) (cv v) := by
  cases i <;> simp [cv,run,f0,f1,K,X,Xs,ap,row,mat,A,Y,B4] <;> omega
theorem finish (i : Start) (v : V) :
    ((run ([false,false]++ending i++[true,false]) v).1 : Int) = pair (cv v) (init i) := by
  cases i <;> simp [cv,run,f0,f1,ending,X,init,a0,a3,a7,pair,J,ap,row] <;> omega
theorem seed_rep (i : Start) : ∃ v, cv v = init i ∧ run K v = seed i := by
  cases i
  · exact ⟨(1,1,1),rfl,rfl⟩
  · exact ⟨(2,3,3),rfl,rfl⟩
  · exact ⟨(8,11,11),rfl,rfl⟩
theorem routeScore (w : W) (k e : Start) (v : V) :
    ((run (route w (tail k e)) (run K v)).1 : Int) =
      pair (play (w++[k]) (cv v)) (init e) := by
  induction w generalizing v with
  | nil =>
    rw [route,tail,run_cat,finish,block]; rfl
  | cons i is ih =>
    have h : P i = K ++ Xs i := by cases i <;> rfl
    rw [route,run_cat,h,run_cat,ih,block]; rfl
theorem wordScore (i : Start) (w : W) (k e : Start) :
    ((hit (terminal (i,w,k,e)) seed).1 : Int) = val i e (w++[k]) := by
  obtain ⟨v,h,a⟩ := seed_rep i
  change ((run (route w (tail k e)) (seed i)).1 : Int) = _
  rw [← a,routeScore,h]; rfl
theorem wordSize (i : Start) (w : W) (k e : Start) :
    weight (terminal (i,w,k,e)) + 10 = size i e (w++[k]) := by
  have h : (route w (tail k e)).length = wt w + (tail k e).length := by
    induction w with
    | nil => simp [route,wt]
    | cons j w ih =>
      have t : (P j).length = cost j := by cases j <;> decide
      rw [route,List.length_append,ih,t,wt]; omega
  have b : (tail k e).length + 10 = 4+age e+cost k := by cases k <;> cases e <;> decide
  simp only [weight,terminal,size,wt_cat,wt,h]; omega
def Positive (v : Vec) := 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧ 0 < v.1 + v.2.1 + v.2.2
def Context (v : Vec) := (∃ i, v = init i) ∨ ∃ i x, Positive x ∧ v = ap (mat i) x
theorem mp (j : Start) {v : Vec} (h : Positive v) : Positive (ap (mat j) v) := by
  cases j <;> simp only [Positive,ap,row,mat,A,Y,B4] at * <;> omega
theorem cp {x : Vec} (h : Context x) : Positive x := by
  rcases h with ⟨i,rfl⟩|⟨i,y,h,rfl⟩
  · cases i <;> unfold Positive <;> decide
  · exact mp i h
theorem ctx (i : Start) (w : W) : Context (play w (init i)) := by
  suffices ∀ v, Context v → Context (play w v) from this _ (.inl ⟨i,rfl⟩)
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih => exact fun v h => ih _ (.inr ⟨a,v,cp h,rfl⟩)
end Trip.A486
