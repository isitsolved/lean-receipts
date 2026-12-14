import Series
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace GF
def Reads (f : S) (i : Nat) : P → Prop
 | [] => True
 | a::r => f i = a ∧ Reads f (i+1) r
theorem offset {f : S} {k : Nat} {p : P} (h : Reads f k p) {n : Nat} (e : n < p.length) :
    f (k+n) = cf p n := by
  induction p generalizing k n with
  | nil => simp at e
  | cons a p ih =>
    rw [Reads] at h
    cases n with
    | zero => exact h.1
    | succ n =>
      rw [show k+(n+1)=k+1+n by omega]
      exact ih h.2 (by simpa using e)
theorem takeCf (p : P) (k n : Nat) (h : n<k) : cf (p.take k) n = cf p n := by
  induction p generalizing k n with
  | nil => simp
  | cons a p ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases n with
      | zero => rfl
      | succ n => exact ih k n (by omega)
theorem realize (p q v : P) (f : S) (hs : Reads f 0 v)
    (he : eqP ((times q v).take v.length) p = true)
    (hp : p.length ≤ v.length)
    (hr : ∀ i, act q f (i+v.length) = 0) : act q f = cf p := by
  funext n
  by_cases hn : n < v.length
  · rw [dep q f (cf v) n (fun i a _ => by simpa using offset hs (show i<v.length by omega))]
    rw [← cfTimes,← takeCf _ _ _ hn,eqProof _ _ he]
  · have g := hr (n-v.length)
    rw [show n-v.length+v.length=n by omega] at g
    rw [g,ends _ _ (by omega)]
def pick (r : Nat) (f : S) : S := fun k => f (r+14*k)
def fill : P → P
  | [] => []
  | a::p => a::(List.replicate 13 0 ++ fill p)
theorem pickFill (p : P) (f : S) (r : Nat) (h : r<14) :
    pick r (act (fill p) f) = act p (pick r f) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    funext k
    cases k with
    | zero =>
      rw [hd];unfold pick
      have l : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨
          r=11 ∨ r=12 ∨ r=13 := by omega
      rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [fill,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
          Nat.reduceMul,Nat.add_zero,tl,hd,Int.zero_mul,Int.add_zero]
    | succ k =>
      have d := congrFun ih k
      unfold pick at *
      rw [tl,show r+14*(k+1)=r+14*k+14 by omega]
      simp only [fill,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
        tl,Int.zero_mul,Int.zero_add,d]
theorem cfDrop (p : P) (r n : Nat) : cf (p.drop r) n = cf p (r+n) := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    cases p with
    | nil => simp [cf,zero]
    | cons a p => rw [List.drop_succ_cons,ih,Nat.succ_add];rfl
def sample : Nat → P → P
 | 0,_ => []
 | k+1,p => cf p 0 :: sample k (p.drop 14)
theorem cfSample (p : P) (r k : Nat) (e : p.length ≤ r+14*k) :
    pick r (cf p) = cf (sample k (p.drop r)) := by
  induction k generalizing r with
  | zero =>
    funext j
    exact ends p _ (by omega)
  | succ k ih =>
    funext j
    cases j with
    | zero => exact (cfDrop p r 0).symm
    | succ j =>
      have d := congrFun (ih (r+14) (by omega)) j
      rw [← List.drop_drop] at d
      unfold pick at *
      rw [show r+14*(j+1)=r+14+14*j by omega]
      exact d
theorem emptyAct (p : P) (f : S) (h : p.all (· == 0) = true) : act p f = zero := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    funext n;cases n <;> simp only [hd,tl,ih h.2,h.1,Int.zero_mul,zero,Int.zero_add]
theorem eqAct (p q : P) (f : S) (h : eqP p q = true) : act p f = act q f := by
  induction p generalizing q with
  | nil => exact (emptyAct _ _ h).symm
  | cons a p ih =>
    cases q with
    | nil => exact emptyAct _ _ h
    | cons b q =>
      simp only [eqP,Bool.and_eq_true,beq_iff_eq] at h
      rw [act,act,h.1,ih _ h.2]
end GF
