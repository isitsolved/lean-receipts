import Bellman
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Trip.A486
def f : Rule := (.p13,.p23)
abbrev F := step f
theorem f0 (v : V) : F false v = (v.1+v.2.2,v.2.2,v.2.1) := rfl
theorem f1 (v : V) : F true v = (v.1,v.1+v.2.2,v.2.1) := rfl
abbrev Word := List Bool
-- Most recent branch first.
def run : Word → V → V
 | [],v => v
 | b::w,v => F b (run w v)
theorem run_cat (p q : Word) (v : V) : run (p++q) v = run p (run q v) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp only [List.cons_append,run,ih]
def sm (a : Nat) (v : V) : V := (a*v.1,a*v.2.1,a*v.2.2)
theorem run_add (p : Word) (v w : V) :
    run p (plus v w) = plus (run p v) (run p w) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [run,ih]
    cases b <;> simp only [f0,f1,plus,Prod.mk.injEq] <;> grind
theorem run_mul (p : Word) (a : Nat) (v : V) :
    run p (sm a v) = sm a (run p v) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [run,ih]
    cases b <;> simp only [f0,f1,sm,Nat.mul_add]
theorem run_le (p : Word) {v w : V} (h : below v w) : below (run p v) (run p w) := by
  induction p with
  | nil => exact h
  | cons b p ih => exact mono _ _ ih
theorem plus_le {v w x y : V} (h : below v w) (j : below x y) :
    below (plus v x) (plus w y) := by simp only [below,plus] at *; omega
theorem sm_le (a : Nat) {v w : V} (h : below v w) : below (sm a v) (sm a w) :=
  ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2.1,Nat.mul_le_mul_left _ h.2.2⟩
theorem sm_cancel {a : Nat} {v w : V} (e : 0 < a) (h : below (sm a v) (sm a w)) :
    below v w :=
  ⟨Nat.le_of_mul_le_mul_left h.1 e,Nat.le_of_mul_le_mul_left h.2.1 e,
    Nat.le_of_mul_le_mul_left h.2.2 e⟩
def Box (v : V) := 1406*v.1 ≤ 1000*v.2.1 ∧ 1000*v.2.1 ≤ 1410*v.1 ∧
  1318*v.1 ≤ 1000*v.2.2 ∧ 1000*v.2.2 ≤ 1323*v.1
def r00 : V := (1000,1406,1318)
def r01 : V := (1000,1406,1323)
def r10 : V := (1000,1410,1318)
def r11 : V := (1000,1410,1323)
theorem span {v : V} (h : Box v) : ∃ a b c d,
    sm 20000 v = plus (plus (sm a r00) (sm b r01)) (plus (sm c r10) (sm d r11)) := by
  unfold Box at h
  let x := 5*(1000*v.2.1 - 1406*v.1)
  let y := 4*(1000*v.2.2 - 1318*v.1)
  let z := min x y
  refine ⟨20*v.1 - (x+y-z),y-z,x-z,z,?_⟩
  simp only [sm,plus,r00,r01,r10,r11,Prod.mk.injEq,z,x,y]; omega
theorem corners {p q : Word} {a b : Nat} {v : V}
    (h : Box v) (e : ∀ u, u = r00 ∨ u = r01 ∨ u = r10 ∨ u = r11 →
      below (sm a (run p u)) (sm b (run q u))) :
    below (sm a (run p v)) (sm b (run q v)) := by
  obtain ⟨i,j,k,l,eq⟩ := span h
  have aux (w : Word) (t : Nat) :
      sm 20000 (sm t (run w v)) = plus
        (plus (sm i (sm t (run w r00))) (sm j (sm t (run w r01))))
        (plus (sm k (sm t (run w r10))) (sm l (sm t (run w r11)))) := by
    have hh := congrArg (fun x => sm t (run w x)) eq
    simp only [run_mul,run_add] at hh
    simp only [sm,plus,Prod.mk.injEq] at hh ⊢
    grind
  apply sm_cancel (a := 20000) (by decide)
  rw [aux,aux]
  exact plus_le (plus_le (sm_le i (e _ (.inl rfl))) (sm_le j (e _ (.inr (.inl rfl)))))
    (plus_le (sm_le k (e _ (.inr (.inr (.inl rfl))))) (sm_le l (e _ (.inr (.inr (.inr rfl))))))
inductive Start | z | a | b deriving DecidableEq
def age : Start → Nat | .z => 0 | .a => 3 | .b => 7
def lo : Start → Nat | .z => 1000 | .a => 2677 | .b => 10032
def hi : Start → Nat | .z => 1000 | .a => 2690 | .b => 10069
abbrev Frame := Start → V
def Valid (u : Frame) := (∀ i, Box (u i)) ∧ (∀ i j, below (sm (lo j) (u i)) (sm (hi i) (u j)))
def seed : Frame | .z => (22,31,29) | .a => (59,83,78) | .b => (221,311,292)
theorem seed_ok : Valid seed := by
  constructor
  · intro i; cases i <;> unfold Box <;> decide
  · intro i j; cases i <;> cases j <;> unfold below <;> decide

def X : Word := [true,true,false,false]
def K : Word := X++X++[true,false]
def P : Start → Word | .z => K | .a => K++X | .b => K++X++X
def shift (i : Start) (u : Frame) : Frame := fun j => run (P i) (u j)
theorem shift_ok (i : Start) {u : Frame} (h : Valid u) : Valid (shift i u) := by
  constructor
  · intro j
    have e := h.1 j
    cases i <;> simp only [Box,shift,P,K,X,List.cons_append,List.nil_append,run,f0,f1] at * <;> omega
  · intro j k
    unfold shift
    rw [← run_mul,← run_mul]
    exact run_le _ (h.2 _ _)
end Trip.A486
