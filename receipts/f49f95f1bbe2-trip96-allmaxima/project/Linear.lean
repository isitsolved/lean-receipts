import Ann
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Trip.A486
def degree (n : Nat) : Nat :=
  let j := n%14
  if j = 6 then 4 else if j = 9 ∨ j = 10 then 3
  else if j = 0 ∨ j = 2 ∨ j = 5 ∨ j = 13 then 2 else 1
def coefficients (d : Nat) : List Int :=
  if d = 4 then poly4 else if d = 3 then poly3 else if d = 2 then poly2 else poly1
def linear (n : Nat) : Prop :=
  sumTerms (fun i => (M f (n+14*degree n*i) : Int)) (coefficients (degree n)) 0 = 0
theorem linear100 (n : Nat) (hn : 100 ≤ n) : linear n := by
  have H := formula n hn
  generalize (M f n : Int) = t at H
  cases H with
  | v0 k =>
    have e : degree (28*k+14) = 2 := by
      unfold degree
      rw [show (28*k+14)%14=0 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+14+14*2*i) : Int)) = fun i => term0 (k+i) := by
      funext i
      rw [show 28*k+14+14*2*i=28*(k+i)+14 by omega]
      exact valAt0 _ (by omega)
    rw [eq]
    exact ann0 k
  | v1 k =>
    have e : degree (28*k+28) = 2 := by
      unfold degree
      rw [show (28*k+28)%14=0 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+28+14*2*i) : Int)) = fun i => term1 (k+i) := by
      funext i
      rw [show 28*k+28+14*2*i=28*(k+i)+28 by omega]
      exact valAt1 _ (by omega)
    rw [eq]
    exact ann1 k
  | v2 k =>
    have e : degree (14*k+29) = 1 := by
      unfold degree
      rw [show (14*k+29)%14=1 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+29+14*1*i) : Int)) = fun i => term2 (k+i) := by
      funext i
      rw [show 14*k+29+14*1*i=14*(k+i)+29 by omega]
      exact valAt2 _ (by omega)
    rw [eq]
    exact ann2 k
  | v3 k =>
    have e : degree (28*k+58) = 2 := by
      unfold degree
      rw [show (28*k+58)%14=2 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+58+14*2*i) : Int)) = fun i => term3 (k+i) := by
      funext i
      rw [show 28*k+58+14*2*i=28*(k+i)+58 by omega]
      exact valAt3 _ (by omega)
    rw [eq]
    exact ann3 k
  | v4 k =>
    have e : degree (28*k+72) = 2 := by
      unfold degree
      rw [show (28*k+72)%14=2 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+72+14*2*i) : Int)) = fun i => term4 (k+i) := by
      funext i
      rw [show 28*k+72+14*2*i=28*(k+i)+72 by omega]
      exact valAt4 _ (by omega)
    rw [eq]
    exact ann4 k
  | v5 k =>
    have e : degree (14*k+17) = 1 := by
      unfold degree
      rw [show (14*k+17)%14=3 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+17+14*1*i) : Int)) = fun i => term5 (k+i) := by
      funext i
      rw [show 14*k+17+14*1*i=14*(k+i)+17 by omega]
      exact valAt5 _ (by omega)
    rw [eq]
    exact ann5 k
  | v6 k =>
    have e : degree (14*k+4) = 1 := by
      unfold degree
      rw [show (14*k+4)%14=4 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+4+14*1*i) : Int)) = fun i => term6 (k+i) := by
      funext i
      rw [show 14*k+4+14*1*i=14*(k+i)+4 by omega]
      exact valAt6 _ (by omega)
    rw [eq]
    exact ann6 k
  | v7 k =>
    have e : degree (28*k+47) = 2 := by
      unfold degree
      rw [show (28*k+47)%14=5 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+47+14*2*i) : Int)) = fun i => term7 (k+i) := by
      funext i
      rw [show 28*k+47+14*2*i=28*(k+i)+47 by omega]
      exact valAt7 _ (by omega)
    rw [eq]
    exact ann7 k
  | v8 k =>
    have e : degree (28*k+61) = 2 := by
      unfold degree
      rw [show (28*k+61)%14=5 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+61+14*2*i) : Int)) = fun i => term8 (k+i) := by
      funext i
      rw [show 28*k+61+14*2*i=28*(k+i)+61 by omega]
      exact valAt8 _ (by omega)
    rw [eq]
    exact ann8 k
  | v9 k =>
    have e : degree (56*k+34) = 4 := by
      unfold degree
      rw [show (56*k+34)%14=6 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (56*k+34+14*4*i) : Int)) = fun i => term9 (k+i) := by
      funext i
      rw [show 56*k+34+14*4*i=56*(k+i)+34 by omega]
      exact valAt9 _ (by omega)
    rw [eq]
    exact ann9 k
  | v10 k =>
    have e : degree (56*k+48) = 4 := by
      unfold degree
      rw [show (56*k+48)%14=6 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (56*k+48+14*4*i) : Int)) = fun i => term10 (k+i) := by
      funext i
      rw [show 56*k+48+14*4*i=56*(k+i)+48 by omega]
      exact valAt10 _ (by omega)
    rw [eq]
    exact ann10 k
  | v11 k =>
    have e : degree (56*k+62) = 4 := by
      unfold degree
      rw [show (56*k+62)%14=6 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (56*k+62+14*4*i) : Int)) = fun i => term11 (k+i) := by
      funext i
      rw [show 56*k+62+14*4*i=56*(k+i)+62 by omega]
      exact valAt11 _ (by omega)
    rw [eq]
    exact ann11 k
  | v12 k =>
    have e : degree (56*k+76) = 4 := by
      unfold degree
      rw [show (56*k+76)%14=6 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (56*k+76+14*4*i) : Int)) = fun i => term12 (k+i) := by
      funext i
      rw [show 56*k+76+14*4*i=56*(k+i)+76 by omega]
      exact valAt12 _ (by omega)
    rw [eq]
    exact ann12 k
  | v13 k =>
    have e : degree (14*k+7) = 1 := by
      unfold degree
      rw [show (14*k+7)%14=7 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+7+14*1*i) : Int)) = fun i => term13 (k+i) := by
      funext i
      rw [show 14*k+7+14*1*i=14*(k+i)+7 by omega]
      exact valAt13 _ (by omega)
    rw [eq]
    exact ann13 k
  | v14 k =>
    have e : degree (14*k+22) = 1 := by
      unfold degree
      rw [show (14*k+22)%14=8 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+22+14*1*i) : Int)) = fun i => term14 (k+i) := by
      funext i
      rw [show 14*k+22+14*1*i=14*(k+i)+22 by omega]
      exact valAt14 _ (by omega)
    rw [eq]
    exact ann14 k
  | v15 k =>
    have e : degree (42*k+37) = 3 := by
      unfold degree
      rw [show (42*k+37)%14=9 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+37+14*3*i) : Int)) = fun i => term15 (k+i) := by
      funext i
      rw [show 42*k+37+14*3*i=42*(k+i)+37 by omega]
      exact valAt15 _ (by omega)
    rw [eq]
    exact ann15 k
  | v16 k =>
    have e : degree (42*k+51) = 3 := by
      unfold degree
      rw [show (42*k+51)%14=9 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+51+14*3*i) : Int)) = fun i => term16 (k+i) := by
      funext i
      rw [show 42*k+51+14*3*i=42*(k+i)+51 by omega]
      exact valAt16 _ (by omega)
    rw [eq]
    exact ann16 k
  | v17 k =>
    have e : degree (42*k+65) = 3 := by
      unfold degree
      rw [show (42*k+65)%14=9 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+65+14*3*i) : Int)) = fun i => term17 (k+i) := by
      funext i
      rw [show 42*k+65+14*3*i=42*(k+i)+65 by omega]
      exact valAt17 _ (by omega)
    rw [eq]
    exact ann17 k
  | v18 k =>
    have e : degree (42*k+24) = 3 := by
      unfold degree
      rw [show (42*k+24)%14=10 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+24+14*3*i) : Int)) = fun i => term18 (k+i) := by
      funext i
      rw [show 42*k+24+14*3*i=42*(k+i)+24 by omega]
      exact valAt18 _ (by omega)
    rw [eq]
    exact ann18 k
  | v19 k =>
    have e : degree (42*k+38) = 3 := by
      unfold degree
      rw [show (42*k+38)%14=10 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+38+14*3*i) : Int)) = fun i => term19 (k+i) := by
      funext i
      rw [show 42*k+38+14*3*i=42*(k+i)+38 by omega]
      exact valAt19 _ (by omega)
    rw [eq]
    exact ann19 k
  | v20 k =>
    have e : degree (42*k+52) = 3 := by
      unfold degree
      rw [show (42*k+52)%14=10 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (42*k+52+14*3*i) : Int)) = fun i => term20 (k+i) := by
      funext i
      rw [show 42*k+52+14*3*i=42*(k+i)+52 by omega]
      exact valAt20 _ (by omega)
    rw [eq]
    exact ann20 k
  | v21 k =>
    have e : degree (14*k+11) = 1 := by
      unfold degree
      rw [show (14*k+11)%14=11 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+11+14*1*i) : Int)) = fun i => term21 (k+i) := by
      funext i
      rw [show 14*k+11+14*1*i=14*(k+i)+11 by omega]
      exact valAt21 _ (by omega)
    rw [eq]
    exact ann21 k
  | v22 k =>
    have e : degree (14*k+40) = 1 := by
      unfold degree
      rw [show (14*k+40)%14=12 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (14*k+40+14*1*i) : Int)) = fun i => term22 (k+i) := by
      funext i
      rw [show 14*k+40+14*1*i=14*(k+i)+40 by omega]
      exact valAt22 _ (by omega)
    rw [eq]
    exact ann22 k
  | v23 k =>
    have e : degree (28*k+27) = 2 := by
      unfold degree
      rw [show (28*k+27)%14=13 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+27+14*2*i) : Int)) = fun i => term23 (k+i) := by
      funext i
      rw [show 28*k+27+14*2*i=28*(k+i)+27 by omega]
      exact valAt23 _ (by omega)
    rw [eq]
    exact ann23 k
  | v24 k =>
    have e : degree (28*k+41) = 2 := by
      unfold degree
      rw [show (28*k+41)%14=13 by omega]
      decide
    unfold linear
    rw [e]
    have eq : (fun i => (M f (28*k+41+14*2*i) : Int)) = fun i => term24 (k+i) := by
      funext i
      rw [show 28*k+41+14*2*i=28*(k+i)+41 by omega]
      exact valAt24 _ (by omega)
    rw [eq]
    exact ann24 k
#print axioms linear100
end Trip.A486
