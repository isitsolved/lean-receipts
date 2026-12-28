import Std
namespace Pack
inductive E where
  | c (n : Nat) | x | y | plus (a b : E) | mul (a b : E) | neg (a : E)

instance : Add E := ⟨E.plus⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩

def mass : E → Nat
  | .c n => n
  | .x | .y => 1
  | .plus a b => mass a + mass b
  | .mul a b => mass a * mass b
  | .neg a => mass a

def wd : E → Nat
  | .c _ | .y => 0
  | .x => 1
  | .plus a b => max (wd a) (wd b)
  | .mul a b => wd a + wd b
  | .neg a => wd a

def enc (X Y : Nat) : E → Int
  | .c n => (n:Int)
  | .x => (X:Int)
  | .y => (Y:Int)
  | .plus a b => enc X Y a + enc X Y b
  | .mul a b => enc X Y a * enc X Y b
  | .neg a => -enc X Y a

def mask (w : Nat) : Nat → Nat
  | 0 => 1 <<< (w-1)
  | n+1 => mask w n ||| (mask w n <<< (w*(2^n)))

def good (e : E) (depth : Nat) : Bool :=
  let w := (mass e).log2 + 2
  let s := wd e + 1
  let r := enc (1 <<< w) (1 <<< (s*w)) e
  decide (0 ≤ r) && (r.toNat >>> (w*2^depth) == 0) && ((r.toNat &&& mask w depth) == 0)

open E

def pow : E → Nat → E
  | _,0 => c 1
  | a,i+1 => pow a i * a

def prod (f : Nat → E) : Nat → E
  | 0 => c 1
  | i+1 => prod f i * f i

def sum (f : Nat → E) : Nat → E
  | 0 => c 0
  | i+1 => sum f i + f i

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, i+1 => choose n i + choose n (i+1)

/-- D_n / (i! D_(n-i) (a)_cut). -/
def gap (a : E) (n i cut : Nat) :=
  c (choose n i) * prod (fun j =>
    pow (a+c j) (n/(j+1)-(n-i)/(j+1)-(if j < cut then 1 else 0))) n

def sign (i : Nat) (e : E) := if i%2=0 then e else -e

def table (a : E) : Nat → Nat → E
  | 0, _ => c 1
  | n+1, j =>
    if j ≤ n then table a n j
    else sum (fun i => sign i (gap a (n+1) (i+1) (i+1) * table a n (n-i))) (n+1)



def P (a k : E) (n : Nat) : Nat → E
  | 0 => table a n n
  | i+1 => P a k n i * (a+k+c i) +
    sign (i+1) (gap a n (i+1) 0 * table a n (n-(i+1)))

def H (m : Nat) : E :=
  let a := x+c m
  let k := y+c 2
  let Z := (c 2*a+c 1+c 2*y)*(c 2*a+c 1+y)*(k+c (2*m))
  let W := (c 2*a+c 3+c 2*y)*(c 2*a+y)*(k+c (2*m+1))
  let b := P a k m m
  gap a (m+1) 1 0 * Z * (b*b) +
    -(gap a m 1 0 * W * (P a (y+c 1) (m+1) (m+1) * P a (y+c 3) (m-1) (m-1)))
end Pack

