import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace Second.Cert

def T : Nat := 10^30
def a : Nat := 292893218813452475599155637895
def b : Nat := 292893218813452475599155637896
def l : Nat := 541196100146196984399723205366
def r : Nat := 541196100146196984399723205368
theorem radicals :
    0 < l ∧ l^2 ≤ a*T ∧ b*T ≤ r^2 ∧
    2*(T-b)^2 < T^2 ∧ T^2 < 2*(T-a)^2 ∧ a+1=b ∧ 10*b<3*T ∧ 2*l>T := by
  decide +kernel

-- B = 4^n times the nth coefficient of ((1-2v)(1-v))^(-1/2).
def term (n B x j : Nat) :=
  T*B*x^(n+j)*(if j=0 then 1 else 2) / (4^n*T^(n+j)*(2*n+2*j+1))

-- Use separate sums for the positive and negative contributions.
structure Acc where
  last : Nat
  now : Nat
  lp : Nat
  lm : Nat
  up : Nat
  um : Nat

def fold : Nat → Acc
  | 0 => ⟨0,1,0,0,0,0⟩
  | n+1 =>
    let s := fold n
    let B := s.now
    ⟨B, ((12*n+6)*B-32*n*s.last)/(n+1),
     s.lp + term n B a 0 + term n B a 2,
     s.lm + term n B b 1 + 1,
     s.up + term n B b 0 + term n B b 2 + 2,
     s.um + term n B a 1⟩

def lo : Nat := 18253774105311639096
def hi : Nat := 18253774105311639097
def den : Nat := 10^19
-- 2 times the sum of (n+1)(3/5)^n beginning with n=101.
def tailNum : Nat := 2*3^101*(102*5-101*3)*5
def tailDen : Nat := 5^101*4

theorem finiteBounds :
    let s := fold 101
    s.lm*den + lo*r < s.lp*den ∧
    s.up*den*tailDen + l*den*tailNum < s.um*den*tailDen + hi*l*tailDen := by
  decide +kernel

end Second.Cert
