import Arranged
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 6400000
set_option linter.unusedSimpArgs false
namespace Trip.A486
def term0 (k : Nat) := val .z .z (ys k ++ [.z] ++ ys k)
def term1 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys k)
def term2 (k : Nat) := val .b .z (ys k ++ [.b])
def term3 (k : Nat) := val .z .z ([.b] ++ ys k ++ [.b] ++ ys k ++ [.b])
def term4 (k : Nat) := val .z .z ([.b] ++ ys (k+1) ++ [.b] ++ ys k ++ [.b])
def term5 (k : Nat) := val .a .z ([.z] ++ ys k)
def term6 (k : Nat) := val .z .z (ys k)
def term7 (k : Nat) := val .b .z (ys k ++ [.b] ++ ys k ++ [.b])
def term8 (k : Nat) := val .b .z (ys (k+1) ++ [.b] ++ ys k ++ [.b])
def term9 (k : Nat) := val .z .z (ys k ++ [.z] ++ ys k ++ [.z] ++ ys k ++ [.z] ++ ys k)
def term10 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys k ++ [.z] ++ ys k ++ [.z] ++ ys k)
def term11 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys k ++ [.z] ++ ys k ++ [.z] ++ ys (k+1))
def term12 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys (k+1) ++ [.z] ++ ys k ++ [.z] ++ ys (k+1))
def term13 (k : Nat) := val .a .z (ys k)
def term14 (k : Nat) := val .z .z (ys k ++ [.b])
def term15 (k : Nat) := val .a .z ([.z] ++ ys k ++ [.z] ++ ys k ++ [.z] ++ ys k)
def term16 (k : Nat) := val .a .z ([.z] ++ ys k ++ [.z] ++ ys k ++ [.z] ++ ys (k+1))
def term17 (k : Nat) := val .a .z ([.z] ++ ys k ++ [.z] ++ ys (k+1) ++ [.z] ++ ys (k+1))
def term18 (k : Nat) := val .z .z (ys k ++ [.z] ++ ys k ++ [.z] ++ ys k)
def term19 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys k ++ [.z] ++ ys k)
def term20 (k : Nat) := val .z .z (ys (k+1) ++ [.z] ++ ys k ++ [.z] ++ ys (k+1))
def term21 (k : Nat) := val .b .z (ys k)
def term22 (k : Nat) := val .z .z ([.b] ++ ys k ++ [.b])
def term23 (k : Nat) := val .a .z ([.z] ++ ys k ++ [.z] ++ ys k)
def term24 (k : Nat) := val .a .z ([.z] ++ ys k ++ [.z] ++ ys (k+1))
inductive Formula : Nat → Int → Prop
 | v0 (k : Nat) : Formula (28*k+14) (term0 k)
 | v1 (k : Nat) : Formula (28*k+28) (term1 k)
 | v2 (k : Nat) : Formula (14*k+29) (term2 k)
 | v3 (k : Nat) : Formula (28*k+58) (term3 k)
 | v4 (k : Nat) : Formula (28*k+72) (term4 k)
 | v5 (k : Nat) : Formula (14*k+17) (term5 k)
 | v6 (k : Nat) : Formula (14*k+4) (term6 k)
 | v7 (k : Nat) : Formula (28*k+47) (term7 k)
 | v8 (k : Nat) : Formula (28*k+61) (term8 k)
 | v9 (k : Nat) : Formula (56*k+34) (term9 k)
 | v10 (k : Nat) : Formula (56*k+48) (term10 k)
 | v11 (k : Nat) : Formula (56*k+62) (term11 k)
 | v12 (k : Nat) : Formula (56*k+76) (term12 k)
 | v13 (k : Nat) : Formula (14*k+7) (term13 k)
 | v14 (k : Nat) : Formula (14*k+22) (term14 k)
 | v15 (k : Nat) : Formula (42*k+37) (term15 k)
 | v16 (k : Nat) : Formula (42*k+51) (term16 k)
 | v17 (k : Nat) : Formula (42*k+65) (term17 k)
 | v18 (k : Nat) : Formula (42*k+24) (term18 k)
 | v19 (k : Nat) : Formula (42*k+38) (term19 k)
 | v20 (k : Nat) : Formula (42*k+52) (term20 k)
 | v21 (k : Nat) : Formula (14*k+11) (term21 k)
 | v22 (k : Nat) : Formula (14*k+40) (term22 k)
 | v23 (k : Nat) : Formula (28*k+27) (term23 k)
 | v24 (k : Nat) : Formula (28*k+41) (term24 k)
theorem formula (n : Nat) (hn : 100 ≤ n) : Formula n (M f n : Int) := by
  cases stage n hn with
  | r0 a b att =>
    have q := arrange0 a b (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a) ∨ (a=b+1) ∨ (b=a+1) := by omega
    rcases t with h0|h0|h0
    · have v := att.2
      rw [← v,show n = 28*a+14 by omega]
      simpa only [term0,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v0 a
    · have v := att.2
      rw [← v,show n = 28*b+28 by omega]
      simpa only [term1,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v1 b
    · have v := att.2
      rw [← v,show n = 28*a+28 by omega]
      rw [reverseVal]
      simpa only [term1,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v1 a
  | r1 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+29 by omega]
    simpa only [term2,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v2 a
  | r2 a b att =>
    have q := arrange2 a b (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a) ∨ (a=b+1) ∨ (b=a+1) := by omega
    rcases t with h0|h0|h0
    · have v := att.2
      rw [← v,show n = 28*a+58 by omega]
      simpa only [term3,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v3 a
    · have v := att.2
      rw [← v,show n = 28*b+72 by omega]
      simpa only [term4,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v4 b
    · have v := att.2
      rw [← v,show n = 28*a+72 by omega]
      rw [reverseVal]
      simpa only [term4,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v4 a
  | r3 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+17 by omega]
    simpa only [term5,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v5 a
  | r4 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+4 by omega]
    simpa only [term6,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v6 a
  | r5 a b att =>
    have q := arrange5 a b (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a) ∨ (a=b+1) := by omega
    rcases t with h0|h0
    · have v := att.2
      rw [← v,show n = 28*a+47 by omega]
      simpa only [term7,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v7 a
    · have v := att.2
      rw [← v,show n = 28*b+61 by omega]
      simpa only [term8,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v8 b
  | r6 a b c d att =>
    have q := arrange6 a b c d (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a ∧ c=a ∧ d=a) ∨ (a=b+1 ∧ c=b ∧ d=b) ∨ (b=a ∧ c=a ∧ d=a+1) ∨ (a=b+1 ∧ c=b ∧ d=b+1) ∨ (a=c+1 ∧ b=c+1 ∧ d=c+1) ∨ (a=b+1 ∧ c=b+1 ∧ d=b+1) := by omega
    rcases t with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
    · have v := att.2
      rw [← v,show n = 56*a+34 by omega]
      simpa only [term9,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v9 a
    · have v := att.2
      rw [← v,show n = 56*b+48 by omega]
      simpa only [term10,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v10 b
    · have v := att.2
      rw [← v,show n = 56*a+48 by omega]
      rw [reverseVal]
      simpa only [term10,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v10 a
    · have v := att.2
      rw [← v,show n = 56*b+62 by omega]
      simpa only [term11,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v11 b
    · have v := att.2
      rw [← v,show n = 56*c+76 by omega]
      simpa only [term12,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v12 c
    · have v := att.2
      rw [← v,show n = 56*b+76 by omega]
      rw [reverseVal]
      simpa only [term12,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1,h2] using Formula.v12 b
  | r7 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+7 by omega]
    simpa only [term13,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v13 a
  | r8 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+22 by omega]
    simpa only [term14,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v14 a
  | r9 a b c att =>
    have q := arrange9 a b c (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a ∧ c=a) ∨ (b=a ∧ c=a+1) ∨ (b=a+1 ∧ c=a+1) := by omega
    rcases t with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
    · have v := att.2
      rw [← v,show n = 42*a+37 by omega]
      simpa only [term15,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v15 a
    · have v := att.2
      rw [← v,show n = 42*a+51 by omega]
      simpa only [term16,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v16 a
    · have v := att.2
      rw [← v,show n = 42*a+65 by omega]
      simpa only [term17,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v17 a
  | r10 a b c att =>
    have q := arrange10 a b c (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a ∧ c=a) ∨ (a=b+1 ∧ c=b) ∨ (b=a ∧ c=a+1) ∨ (a=b+1 ∧ c=b+1) := by omega
    rcases t with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
    · have v := att.2
      rw [← v,show n = 42*a+24 by omega]
      simpa only [term18,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v18 a
    · have v := att.2
      rw [← v,show n = 42*b+38 by omega]
      simpa only [term19,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v19 b
    · have v := att.2
      rw [← v,show n = 42*a+38 by omega]
      rw [reverseVal]
      simpa only [term19,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v19 a
    · have v := att.2
      rw [← v,show n = 42*b+52 by omega]
      simpa only [term20,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0,h1] using Formula.v20 b
  | r11 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+11 by omega]
    simpa only [term21,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v21 a
  | r12 a att =>
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have v := att.2
    rw [← v,show n = 14*a+40 by omega]
    simpa only [term22,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc] using Formula.v22 a
  | r13 a b att =>
    have q := arrange13 a b (top (by omega) att)
    have e := att.1
    simp only [size,age,wt_cat,wt,wt_ys,cost] at e
    have t : (b=a) ∨ (b=a+1) := by omega
    rcases t with h0|h0
    · have v := att.2
      rw [← v,show n = 28*a+27 by omega]
      simpa only [term23,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v23 a
    · have v := att.2
      rw [← v,show n = 28*a+41 by omega]
      simpa only [term24,List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,h0] using Formula.v24 a
#print axioms formula
end Trip.A486
