import Poly
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace Trip.A488
def claim (n : Nat) :=
  M f n + 15*M f (n-16) + 4*M f (n-36) =
    4*M f (n-4) + 15*M f (n-24) + M f (n-40)
theorem tail0 (k : Nat) : claim (4*k+58) := by
  unfold claim
  rw [show 4*k+58 - 16 = 4*(k+10)+2 by omega,at0 (k+10) (by omega)]
  rw [show 4*k+58 - 36 = 4*(k+5)+2 by omega,at0 (k+5) (by omega)]
  rw [show 4*k+58 - 4 = 4*(k+13)+2 by omega,at0 (k+13) (by omega)]
  rw [show 4*k+58 - 24 = 4*(k+8)+2 by omega,at0 (k+8) (by omega)]
  rw [show 4*k+58 - 40 = 4*(k+4)+2 by omega,at0 (k+4) (by omega)]
  rw [show 4*k+58 = 4*(k+14)+2 by omega,at0 (k+14) (by omega)]
  exact poly0 k
theorem tail1 (k : Nat) : claim (4*k+57) := by
  unfold claim
  rw [show 4*k+57 - 16 = 4*(k+9)+5 by omega,at1 (k+9) (by omega)]
  rw [show 4*k+57 - 36 = 4*(k+4)+5 by omega,at1 (k+4) (by omega)]
  rw [show 4*k+57 - 4 = 4*(k+12)+5 by omega,at1 (k+12) (by omega)]
  rw [show 4*k+57 - 24 = 4*(k+7)+5 by omega,at1 (k+7) (by omega)]
  rw [show 4*k+57 - 40 = 4*(k+3)+5 by omega,at1 (k+3) (by omega)]
  rw [show 4*k+57 = 4*(k+13)+5 by omega,at1 (k+13) (by omega)]
  exact poly1 k
theorem tail2 (k : Nat) : claim (8*k+56) := by
  unfold claim
  rw [show 8*k+56 - 16 = 8*(k+4)+8 by omega,at2 (k+4) (by omega)]
  rw [show 8*k+56 - 36 = 8*(k+1)+12 by omega,at3 (k+1) (by omega)]
  rw [show 8*k+56 - 4 = 8*(k+5)+12 by omega,at3 (k+5) (by omega)]
  rw [show 8*k+56 - 24 = 8*(k+3)+8 by omega,at2 (k+3) (by omega)]
  rw [show 8*k+56 - 40 = 8*(k+1)+8 by omega,at2 (k+1) (by omega)]
  rw [show 8*k+56 = 8*(k+6)+8 by omega,at2 (k+6) (by omega)]
  exact poly2 k
theorem tail3 (k : Nat) : claim (8*k+60) := by
  unfold claim
  rw [show 8*k+60 - 16 = 8*(k+4)+12 by omega,at3 (k+4) (by omega)]
  rw [show 8*k+60 - 36 = 8*(k+2)+8 by omega,at2 (k+2) (by omega)]
  rw [show 8*k+60 - 4 = 8*(k+6)+8 by omega,at2 (k+6) (by omega)]
  rw [show 8*k+60 - 24 = 8*(k+3)+12 by omega,at3 (k+3) (by omega)]
  rw [show 8*k+60 - 40 = 8*(k+1)+12 by omega,at3 (k+1) (by omega)]
  rw [show 8*k+60 = 8*(k+6)+12 by omega,at3 (k+6) (by omega)]
  exact poly3 k
theorem tail4 (k : Nat) : claim (12*k+63) := by
  unfold claim
  rw [show 12*k+63 - 16 = 12*(k+3)+11 by omega,at4 (k+3) (by omega)]
  rw [show 12*k+63 - 36 = 12*(k+1)+15 by omega,at5 (k+1) (by omega)]
  rw [show 12*k+63 - 4 = 12*(k+4)+11 by omega,at4 (k+4) (by omega)]
  rw [show 12*k+63 - 24 = 12*(k+2)+15 by omega,at5 (k+2) (by omega)]
  rw [show 12*k+63 - 40 = 12*(k+1)+11 by omega,at4 (k+1) (by omega)]
  rw [show 12*k+63 = 12*(k+4)+15 by omega,at5 (k+4) (by omega)]
  exact poly4 k
theorem tail5 (k : Nat) : claim (12*k+67) := by
  unfold claim
  rw [show 12*k+67 - 16 = 12*(k+3)+15 by omega,at5 (k+3) (by omega)]
  rw [show 12*k+67 - 36 = 12*(k+1)+19 by omega,at6 (k+1) (by omega)]
  rw [show 12*k+67 - 4 = 12*(k+4)+15 by omega,at5 (k+4) (by omega)]
  rw [show 12*k+67 - 24 = 12*(k+2)+19 by omega,at6 (k+2) (by omega)]
  rw [show 12*k+67 - 40 = 12*(k+1)+15 by omega,at5 (k+1) (by omega)]
  rw [show 12*k+67 = 12*(k+4)+19 by omega,at6 (k+4) (by omega)]
  exact poly5 k
theorem tail6 (k : Nat) : claim (12*k+59) := by
  unfold claim
  rw [show 12*k+59 - 16 = 12*(k+2)+19 by omega,at6 (k+2) (by omega)]
  rw [show 12*k+59 - 36 = 12*(k+1)+11 by omega,at4 (k+1) (by omega)]
  rw [show 12*k+59 - 4 = 12*(k+3)+19 by omega,at6 (k+3) (by omega)]
  rw [show 12*k+59 - 24 = 12*(k+2)+11 by omega,at4 (k+2) (by omega)]
  rw [show 12*k+59 - 40 = 12*k+19 by omega,at6 k (by omega)]
  rw [show 12*k+59 = 12*(k+4)+11 by omega,at4 (k+4) (by omega)]
  exact poly6 k
theorem recTail (n : Nat) (hn : 56 ≤ n) :
    M f n + 15*M f (n-16) + 4*M f (n-36) =
    4*M f (n-4) + 15*M f (n-24) + M f (n-40) := by
  have cases_n : (∃ k : Nat, n = 4*k+58) ∨
      (∃ k : Nat, n = 4*k+57) ∨
      (∃ k : Nat, n = 8*k+56) ∨
      (∃ k : Nat, n = 8*k+60) ∨
      (∃ k : Nat, n = 12*k+63) ∨
      (∃ k : Nat, n = 12*k+67) ∨
      (∃ k : Nat, n = 12*k+59) := by
    let q := (n-56)/24
    have h : n=24*q+56 ∨ n=24*q+57 ∨ n=24*q+58 ∨ n=24*q+59 ∨ n=24*q+60 ∨ n=24*q+61 ∨ n=24*q+62 ∨ n=24*q+63 ∨ n=24*q+64 ∨ n=24*q+65 ∨ n=24*q+66 ∨ n=24*q+67 ∨ n=24*q+68 ∨ n=24*q+69 ∨ n=24*q+70 ∨ n=24*q+71 ∨ n=24*q+72 ∨ n=24*q+73 ∨ n=24*q+74 ∨ n=24*q+75 ∨ n=24*q+76 ∨ n=24*q+77 ∨ n=24*q+78 ∨ n=24*q+79 := by unfold q; omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · right; right; left; exact ⟨3*q+0,by omega⟩
    · right; left; exact ⟨6*q+0,by omega⟩
    · left; exact ⟨6*q+0,by omega⟩
    · right; right; right; right; right; right; exact ⟨2*q+0,by omega⟩
    · right; right; right; left; exact ⟨3*q+0,by omega⟩
    · right; left; exact ⟨6*q+1,by omega⟩
    · left; exact ⟨6*q+1,by omega⟩
    · right; right; right; right; left; exact ⟨2*q+0,by omega⟩
    · right; right; left; exact ⟨3*q+1,by omega⟩
    · right; left; exact ⟨6*q+2,by omega⟩
    · left; exact ⟨6*q+2,by omega⟩
    · right; right; right; right; right; left; exact ⟨2*q+0,by omega⟩
    · right; right; right; left; exact ⟨3*q+1,by omega⟩
    · right; left; exact ⟨6*q+3,by omega⟩
    · left; exact ⟨6*q+3,by omega⟩
    · right; right; right; right; right; right; exact ⟨2*q+1,by omega⟩
    · right; right; left; exact ⟨3*q+2,by omega⟩
    · right; left; exact ⟨6*q+4,by omega⟩
    · left; exact ⟨6*q+4,by omega⟩
    · right; right; right; right; left; exact ⟨2*q+1,by omega⟩
    · right; right; right; left; exact ⟨3*q+2,by omega⟩
    · right; left; exact ⟨6*q+5,by omega⟩
    · left; exact ⟨6*q+5,by omega⟩
    · right; right; right; right; right; left; exact ⟨2*q+1,by omega⟩
  rcases cases_n with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact tail0 k
  · exact tail1 k
  · exact tail2 k
  · exact tail3 k
  · exact tail4 k
  · exact tail5 k
  · exact tail6 k
def fast : Nat → P → Nat
 | 0,v => max v.1 v.2
 | 1,v => v.1+v.2
 | n+2,v => max (fast (n+1) (B v)) (fast n (A v))
theorem fast_eq (n : Nat) (v : P) : H n v = fast n v := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    match n with
    | 0 => exact zero _
    | 1 => exact one _
    | k+2 => rw [split,fast,ih (k+1) (by omega),ih k (by omega)]
theorem m15 : M f 15 = 209 := by
  rw [← HM,fast_eq]; decide +kernel
theorem exception55 : ¬ claim 55 := by
  unfold claim
  have a : M f 55 = y6 3 := by simpa using at6 3 (by decide)
  have b : M f 39 = y5 2 := by simpa using at5 2 (by decide)
  have c : M f 19 = y6 0 := by simpa using at6 0 (by decide)
  have d : M f 51 = y5 3 := by simpa using at5 3 (by decide)
  have e : M f 31 = y6 1 := by simpa using at6 1 (by decide)
  simp only [Nat.reduceSub,a,b,c,d,e,m15]
  decide +kernel
#print axioms recTail
#print axioms exception55
end Trip.A488
