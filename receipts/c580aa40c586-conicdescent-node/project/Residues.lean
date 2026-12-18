import Std
namespace MatchResidue
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
abbrev Point := Option (Int × Int)
def inv (p x : Int) := (x%p)^(p-2).toNat %p
def char (p x : Int) (m : Nat) := (x%p)^((p-1).toNat/m)%p
def add (p a : Int) (X Y : Point) : Point :=
  match X,Y with
  | none,V => V
  | V,none => V
  | some (x,y),some (u,v) =>
    if x==u && (y+v)%p==0 then none else
    let l := if x==u then (3*x*x+a)*inv p (2*y)%p else (y-v)*inv p (x-u)%p
    let z := (l*l-x-u)%p
    some (z,(l*(x-z)-y)%p)
def mul (p a : Int) (X : Point) : Nat → Point
 | 0 => none
 | n+1 => add p a (mul p a X n) X

-- Codes: -1 is a pole; -2 means an invalid calculation.
-- The second coordinate distinguishes square classes at one
-- and (only at 31 for n=10) cube classes at zero.
abbrev Key := Int × Int
def key (p j sq cu : Int) (refine : Bool) : Key :=
  (j, if j==1 then char p sq 2 else if refine && j==0 then char p cu 3 else 0)
def evalJ (p a b d : Int) (Z : Point) (refine : Bool) : Key :=
  match Z with
  | none => key p ((-64*a^3*inv p d)%p) d (-inv p d) refine
  | some (r,_) =>
    let f := (r^3+a*r+b)%p
    let k := (3*r*r+a)%p
    let q := (12*r*f-k^2)%p
    let u := 8*f^2%p
    let i := ((32*k^3-108*u+36*q*k)^2+81*(4*k^2*q^2+4*q^3-108*u^2+72*q*k*u))%p
    let z := (3*q^2-36*k*u+4*k^2*q)%p
    let den := (-729*1728*f^2*d*z^3)%p
    if den==0 then (if i==0 then -2 else -1,0) else
    key p (i^3*inv p den%p) (-d*z) (-f*inv p d) refine

def atT (p t : Int) (n : Nat) : Key :=
  let d := (t*(t-1)*(t^3-8*t^2+5*t+1)^7)%p
  if d==0 || char p (4*t^2-3) 2==p-1 then (-1,0) else
  let a := ((-3+708*t-4998*t^2+10080*t^3-10185*t^4+5208*t^5-126*t^6-684*t^7-3*t^8)*inv p 144)%p
  let b := ((2+1020*t-29262*t^2+160180*t^3-436116*t^4+632580*t^5-506478*t^6+263124*t^7-141996*t^8+75900*t^9-17910*t^10-1044*t^11+2*t^12)*inv p 1728)%p
  let R := (25*t^6+32*t^5-8*t^4-46*t^3-4*t^2+4*t-11)%p
  let refine := p==31 && n==10
  if (t+1)%p==0 then
    if R==0 then (-2,0) else evalJ p a b d none refine
  else
    let r := R*inv p (12*(t+1)^2)%p
    match (List.range p.toNat).find? fun (y : Nat) => ((y:Int)^2-r^3-a*r-b)%p==0 with
    | none => (-2,0)
    | some y => evalJ p a b d (mul p a (some (r,y)) n) refine

def atS (p s : Int) (n : Nat) : Key :=
  let N := (s^3-3*s^2-9*s+3)%p
  let H := (s^3+13*s^2-9*s-13)%p
  let x := N*inv p H%p
  let F := (2401*x^5-441*x^4-3366*x^3+2430*x^2-2187*x+2187)%p
  let R := (49*x^2+6*x+9)*(x+3)%p
  let den := 2^30*3^9*x^9*(x-1)^2%p
  if H==0 || den==0 then (-1,0) else
  let j := F^3*R*inv p den%p
  if n==10 && p==31 && j==0 && (N+3*H)%p==0 then (-2,0) else
  key p j x (4*(s^3+9*s^2-9*s-9)*inv p (H*(N-H)^2)) (p==31 && n==10)

def reject (n : Nat) (p c : Int) : Bool :=
  let ls := List.range p.toNat
  let image := ((-1,0):Key)::(ls.map fun (t : Nat) => atT p t n)
  c != 1 && !image.contains (-2,0) && ls.all fun (i : Nat) =>
    let s : Int := i
    let v := char p (s^3+9*s^2-9*s-9) 3
    let y := atS p s n
    (v != 0 && v != c) || (y.1 !=  -2 && !image.contains y)
theorem small : reject 10 13 3 = true := by decide +kernel
theorem nineteen : reject 3 19 11 && reject 5 19 11 && reject 11 19 11 := by decide +kernel
theorem thirtyOne : reject 3 31 25 && reject 11 31 25 && reject 10 31 5 := by decide +kernel
theorem sixtyOne : reject 10 61 47 = true := by decide +kernel
#print axioms small
#print axioms nineteen
#print axioms thirtyOne
#print axioms sixtyOne
end MatchResidue
