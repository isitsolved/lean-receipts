import Std

namespace Elations
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Entries are binary coefficients of 1,u,u² with u³=u+1.
def shift (a : Nat) : Nat := (a*2)%8 ^^^ (if a < 4 then 0 else 3)
def mul (a b : Nat) : Nat :=
  (if b%2==1 then a else 0) ^^^ (if b/2%2==1 then shift a else 0) ^^^
  (if b/4%2==1 then shift (shift a) else 0)

-- Flat row-major matrices, acting on columns.
abbrev M := List Nat
def idMat : M := [1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1]
def dot (a : M) (r : Nat) (b : M) (j step : Nat) :=
  mul a[r]! b[j]! ^^^ mul a[r+1]! b[j+step]! ^^^
  mul a[r+2]! b[j+2*step]! ^^^ mul a[r+3]! b[j+3*step]!
def mv (a v : M) : M := [dot a 0 v 0 1, dot a 4 v 0 1, dot a 8 v 0 1, dot a 12 v 0 1]
def mm (a b : M) : M := (List.range 16).map fun i => dot a (4*(i/4)) b (i%4) 4
def mm3 (a b : M) : M :=
  (List.range 9).map fun i =>
    let j := i%3
    let r := 3*(i/3)
    mul a[r]! b[j]! ^^^ mul a[r+1]! b[j+3]! ^^^ mul a[r+2]! b[j+6]!

def power (A : M) : Nat → Nat → M
  | 0,_ => idMat
  | n+1,k =>
    if k = 0 then idMat else
      let B := power A n (k/2)
      if k%2 = 1 then mm (mm B B) A else mm B B

def update (u f : M) : M :=
  (List.range 16).map fun i => idMat[i]! ^^^ mul u[i/4]! f[i%4]!

def valid (v : M) (n : Nat) := v.length == n && v.all (· < 8)

def reflection (R u f : M) (l : Nat) : Bool :=
  valid R 16 && valid u 4 && valid f 4 && u[2]! == 1 && 1 < l && l < 8 &&
  R == update u f && mv R u == u.map (mul l)

-- H R = (I + u phi) R H. The exponent fits in ten bits.
def cert (G : List M) (A u : M) (i k : Nat) (phi : M) : Bool :=
  let H := mm (power A 10 k) G[i]!
  let R := G[0]!
  k < 1024 && i < G.length && valid G[i]! 16 && valid A 16 &&
  valid phi 4 && dot phi 0 u 0 1 == 0 &&
  mm H R == mm (update u phi) (mm R H)

-- Delete column number three and give a right inverse of the three rows.
def independent (forms : List M) (B : M) : Bool :=
  let F := forms.flatMap (fun v => [v[0]!,v[1]!,v[3]!])
  forms.length == 3 && forms.all (fun v => valid v 4) &&
  valid B 9 && mm3 F B == [1,0,0,0,1,0,0,0,1]

def G1 : List M := [[1,0,0,0,0,1,0,0,0,0,7,6,0,0,5,4],[1,0,0,0,0,1,0,0,5,4,3,7,3,5,7,5],[1,0,0,0,0,4,7,2,0,0,1,0,0,3,4,6],[2,2,0,4,3,3,5,4,0,0,1,0,2,5,7,0],[3,0,0,3,0,1,0,0,0,0,1,0,6,0,0,4],[1,3,4,0,0,0,5,0,0,3,5,0,0,2,1,1],[0,7,3,0,6,5,1,0,6,4,0,0,4,1,7,1]]
def A1 : M := [2,2,0,1,3,5,1,1,2,6,1,4,6,5,2,7]
def G2 : List M := [[1,0,0,0,0,1,0,0,0,0,3,2,0,0,6,7],[1,0,0,0,0,1,0,0,5,6,1,1,7,3,0,4],[1,0,0,0,0,4,3,6,0,0,1,0,0,3,1,3],[5,3,2,3,4,2,4,3,0,0,1,0,6,7,5,6],[5,2,1,4,0,1,0,0,0,0,1,0,6,3,4,7],[1,3,1,0,0,6,4,0,0,3,0,0,0,7,4,1],[4,1,5,0,2,5,2,0,2,4,3,0,3,6,3,1]]
def A2 : M := [4,1,3,6,3,0,5,7,1,6,5,7,3,1,3,4]

def u1 : M := [0,0,1,4]
def u2 : M := [0,0,1,3]
def F1 : List M := [[3,3,0,0],[4,3,4,1],[0,0,6,4]]
def F2 : List M := [[1,0,6,2],[5,1,7,4],[3,0,6,2]]

theorem centres :
    reflection G1[0]! u1 [0,0,6,6] 2 ∧ reflection G2[0]! u2 [0,0,2,2] 5 := by
  decide +kernel

theorem forms :
    independent F1 [4,4,1,2,4,1,0,0,7] ∧ independent F2 [5,0,5,4,1,6,2,0,7] := by
  decide +kernel

theorem plusFirst : cert G1 A1 u1 1 211 F1[0]! := by decide +kernel
theorem plusSecond : cert G1 A1 u1 2 7 F1[1]! := by decide +kernel
theorem plusThird : cert G1 A1 u1 3 29 F1[2]! := by decide +kernel
theorem minusFirst : cert G2 A2 u2 1 293 F2[0]! := by decide +kernel
theorem minusSecond : cert G2 A2 u2 2 518 F2[1]! := by decide +kernel
theorem minusThird : cert G2 A2 u2 3 281 F2[2]! := by decide +kernel

#print axioms centres
#print axioms forms
#print axioms plusFirst
#print axioms plusSecond
#print axioms plusThird
#print axioms minusFirst
#print axioms minusSecond
#print axioms minusThird
end Elations
