import Std
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace GF
abbrev S := Nat → Int
abbrev P := List Int
def zero : S := fun _ => 0
def one : S | 0 => 1 | _+1 => 0
def add (f g : S) : S := fun n => f n + g n
def sm (a : Int) (f : S) : S := fun n => a*f n
def z (f : S) : S | 0 => 0 | n+1 => f n
def cf : P → S
  | [] => zero
  | a::p => fun n => match n with
    | 0 => a
    | k+1 => cf p k
def act : P → S → S
  | [],_ => zero
  | a::p,f => add (sm a f) (z (act p f))
theorem hd (a : Int) (p : P) (f : S) : act (a::p) f 0 = a*f 0 := by simp [act,add,sm,z]
theorem tl (a : Int) (p : P) (f : S) (n : Nat) :
    act (a::p) f (n+1) = a*f (n+1) + act p f n := rfl
theorem actZ (p : P) (f : S) : act p (z f) = z (act p f) := by
  induction p with
  | nil => funext n; cases n <;> rfl
  | cons a p ih => funext n; cases n <;> simp only [hd,tl,ih,z,Int.mul_zero] <;> rfl
theorem actSm (p : P) (a : Int) (f : S) : act p (sm a f) = sm a (act p f) := by
  induction p with
  | nil => funext n; simp [act,zero,sm]
  | cons c p ih => funext n; cases n <;> simp only [hd,tl,ih,sm] <;> grind
theorem actAdd (p : P) (f g : S) : act p (add f g) = add (act p f) (act p g) := by
  induction p with
  | nil => funext n; simp [act,zero,add]
  | cons c p ih => funext n; cases n <;> simp only [hd,tl,ih,add] <;> grind
theorem actZero (p : P) : act p zero = zero := by
  induction p with
  | nil => rfl
  | cons a p ih => funext n; cases n <;> simp [hd,tl,ih,zero]
theorem actComm (p q : P) (f : S) : act p (act q f) = act q (act p f) := by
  induction q with
  | nil => exact actZero p
  | cons a q ih => rw [act,actAdd,actSm,actZ,ih,act]
theorem actOne (p : P) : act p one = cf p := by
  induction p with
  | nil => rfl
  | cons a p ih => funext n; cases n <;> simp only [hd,tl,ih,one,cf,Int.mul_zero,Int.mul_one,Int.zero_add]
theorem comm (p q : P) : act p (cf q) = act q (cf p) := by
  rw [← actOne, ← actOne, actComm]
def Ends (f : S) (b : Nat) := ∀ n, b ≤ n → f n = 0
theorem ends (p : P) : Ends (cf p) p.length := by
  induction p with
  | nil => intro n _; rfl
  | cons a p ih =>
    intro n h
    cases n with
    | zero => simp at h
    | succ n => exact ih n (by simp at h;omega)
theorem finiteAct (p : P) {f : S} {k : Nat} (h : Ends f k) : Ends (act p f) (p.length+k) := by
  induction p with
  | nil => intro n _;rfl
  | cons a p ih =>
    intro n e
    simp only [List.length_cons] at e
    cases n with
    | zero => omega
    | succ n => rw [tl,h _ (by omega),ih n (by omega)];simp
theorem dep (p : P) (f g : S) (n : Nat)
    (h : ∀ i, i ≤ n → n < i+p.length → f i = g i) : act p f n = act p g n := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero => rw [hd,hd,h 0 (by omega) (by omega)]
    | succ n =>
      rw [tl,tl,h _ (by omega) (by omega),ih n]
      intro i e d; exact h i (by omega) (by omega)
theorem inject (a : Int) (p : P) (ha : a = 1) (f g : S)
    (h : act (a::p) f = act (a::p) g) : f=g := by
  subst a
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrFun h n
    cases n with
    | zero => simpa [hd] using e
    | succ n =>
      rw [tl,tl,dep p f g n (fun i l _ => ih _ (by omega))] at e
      omega
theorem transport (p q : P) (f : S) (a : Int) (b c : P)
    (ha : a=1) (h : act (a::b) f = cf c) (e : act (a::b) (cf p) = act q (cf c)) :
    act q f = cf p := by
  apply inject a b ha; rw [actComm,h,e]
def plus : P → P → P
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q
def times : P → P → P
  | [],_ => []
  | a::p,q => plus (q.map (a*·)) (0::times p q)
theorem cfPlus (p q : P) : cf (plus p q) = add (cf p) (cf q) := by
  induction p generalizing q with
  | nil => funext n; simp [plus,add,cf,zero]
  | cons a p ih =>
    cases q with
    | nil => funext n; simp only [plus,add,cf,zero,Int.add_zero]
    | cons b q =>
      funext n
      cases n with
      | zero => rfl
      | succ n => exact congrFun (ih q) n
theorem cfScale (p : P) (a : Int) : cf (p.map (a*·)) = sm a (cf p) := by
  induction p with
  | nil => funext n; simp [cf,sm,zero]
  | cons c p ih =>
    funext n
    cases n with
    | zero => rfl
    | succ n => exact congrFun ih n
theorem cfZ (p : P) : cf (0::p) = z (cf p) := by funext n;cases n <;> rfl
theorem cfTimes (p q : P) : cf (times p q) = act p (cf q) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [times,cfPlus,cfScale,cfZ,ih,act]
def eqP : P → P → Bool
  | [],q => q.all (· == 0)
  | a::p,[] => (a == 0) && p.all (· == 0)
  | a::p,b::q => (a == b) && eqP p q
theorem empty (p : P) (h : p.all (· == 0) = true) : cf p = zero := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp at h
    have e : a=0 := h.1
    have t : p.all (· == 0) = true := by simpa using h.2
    rw [e,cfZ,ih t]; funext n;cases n <;> rfl
theorem eqProof (p q : P) (h : eqP p q = true) : cf p = cf q := by
  induction p generalizing q with
  | nil => exact (empty _ h).symm
  | cons a p ih =>
    cases q with
    | nil => exact empty _ h
    | cons b q =>
      simp only [eqP,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1]
      funext n
      cases n with
      | zero => rfl
      | succ n => exact congrFun (ih q h.2) n
end GF
