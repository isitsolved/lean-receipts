import Opt
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Trip.A488
def Z (r v : P) : P :=
  ((r.1+2*r.2)*v.1+r.2*v.2,2*r.2*v.1+r.1*v.2)
def C : Nat → P
 | 0 => (1,0)
 | i+1 => ((C i).1+2*(C i).2,(C i).1+3*(C i).2)
theorem linC (k : Nat) (v : P) : G k v = Z (C k) v := by
  induction k with
  | zero => simp [C,G,Z]
  | succ k ih =>
    rw [G,ih,C]
    simp only [X,A,B,Z,Prod.mk.injEq]
    constructor <;> grind
theorem c1 (k : Nat) : C (k+1) = (1*(C k).1+2*(C k).2,1*(C k).1+3*(C k).2) := by
  rw [C]; apply Prod.ext <;> simp <;> omega
theorem c2 (k : Nat) : C (k+2) = (3*(C k).1+8*(C k).2,4*(C k).1+11*(C k).2) := by
  rw [C,c1]; apply Prod.ext <;> simp <;> omega
theorem c3 (k : Nat) : C (k+3) = (11*(C k).1+30*(C k).2,15*(C k).1+41*(C k).2) := by
  rw [C,c2]; apply Prod.ext <;> simp <;> omega
theorem c4 (k : Nat) : C (k+4) = (41*(C k).1+112*(C k).2,56*(C k).1+153*(C k).2) := by
  rw [C,c3]; apply Prod.ext <;> simp <;> omega
theorem c5 (k : Nat) : C (k+5) = (153*(C k).1+418*(C k).2,209*(C k).1+571*(C k).2) := by
  rw [C,c4]; apply Prod.ext <;> simp <;> omega
theorem c6 (k : Nat) : C (k+6) = (571*(C k).1+1560*(C k).2,780*(C k).1+2131*(C k).2) := by
  rw [C,c5]; apply Prod.ext <;> simp <;> omega
theorem c7 (k : Nat) : C (k+7) = (2131*(C k).1+5822*(C k).2,2911*(C k).1+7953*(C k).2) := by
  rw [C,c6]; apply Prod.ext <;> simp <;> omega
theorem c8 (k : Nat) : C (k+8) = (7953*(C k).1+21728*(C k).2,10864*(C k).1+29681*(C k).2) := by
  rw [C,c7]; apply Prod.ext <;> simp <;> omega
theorem c9 (k : Nat) : C (k+9) = (29681*(C k).1+81090*(C k).2,40545*(C k).1+110771*(C k).2) := by
  rw [C,c8]; apply Prod.ext <;> simp <;> omega
theorem c10 (k : Nat) : C (k+10) = (110771*(C k).1+302632*(C k).2,151316*(C k).1+413403*(C k).2) := by
  rw [C,c9]; apply Prod.ext <;> simp <;> omega
theorem c11 (k : Nat) : C (k+11) = (413403*(C k).1+1129438*(C k).2,564719*(C k).1+1542841*(C k).2) := by
  rw [C,c10]; apply Prod.ext <;> simp <;> omega
theorem c12 (k : Nat) : C (k+12) = (1542841*(C k).1+4215120*(C k).2,2107560*(C k).1+5757961*(C k).2) := by
  rw [C,c11]; apply Prod.ext <;> simp <;> omega
theorem c13 (k : Nat) : C (k+13) = (5757961*(C k).1+15731042*(C k).2,7865521*(C k).1+21489003*(C k).2) := by
  rw [C,c12]; apply Prod.ext <;> simp <;> omega
theorem c14 (k : Nat) : C (k+14) = (21489003*(C k).1+58709048*(C k).2,29354524*(C k).1+80198051*(C k).2) := by
  rw [C,c13]; apply Prod.ext <;> simp <;> omega
def y0 (i : Nat) := T 2 (G i o)
theorem at0 (i : Nat) (h : 16 ≤ 4*i+2) : M f (4*i+2) = y0 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 4*i+2) : t = y0 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y1 (i : Nat) := T 2 (G i s)
theorem at1 (i : Nat) (h : 16 ≤ 4*i+5) : M f (4*i+5) = y1 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 4*i+5) : t = y1 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y2 (i : Nat) := two i i
theorem at2 (i : Nat) (h : 16 ≤ 8*i+8) : M f (8*i+8) = y2 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 8*i+8) : t = y2 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y3 (i : Nat) := two i (i+1)
theorem at3 (i : Nat) (h : 16 ≤ 8*i+12) : M f (8*i+12) = y3 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 8*i+12) : t = y3 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y4 (i : Nat) := three i i i
theorem at4 (i : Nat) (h : 16 ≤ 12*i+11) : M f (12*i+11) = y4 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 12*i+11) : t = y4 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y5 (i : Nat) := three i (i+1) i
theorem at5 (i : Nat) (h : 16 ≤ 12*i+15) : M f (12*i+15) = y5 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 12*i+15) : t = y5 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
def y6 (i : Nat) := three i (i+1) (i+1)
theorem at6 (i : Nat) (h : 16 ≤ 12*i+19) : M f (12*i+19) = y6 i := by
  have aux {n t : Nat} (a : Shape n t) (e : n = 12*i+19) : t = y6 i := by
    cases a <;> rename_i j <;> try omega
    rw [show j = i by omega]
    rfl
  exact aux (shape _ h) rfl
theorem poly0 (k : Nat) :
    y0 (k+14) + 15*y0 (k+10) + 4*y0 (k+5) =
    4*y0 (k+13) + 15*y0 (k+8) + y0 (k+4) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly1 (k : Nat) :
    y1 (k+13) + 15*y1 (k+9) + 4*y1 (k+4) =
    4*y1 (k+12) + 15*y1 (k+7) + y1 (k+3) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly2 (k : Nat) :
    y2 (k+6) + 15*y2 (k+4) + 4*y3 (k+1) =
    4*y3 (k+5) + 15*y2 (k+3) + y2 (k+1) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly3 (k : Nat) :
    y3 (k+6) + 15*y3 (k+4) + 4*y2 (k+2) =
    4*y2 (k+6) + 15*y3 (k+3) + y3 (k+1) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly4 (k : Nat) :
    y5 (k+4) + 15*y4 (k+3) + 4*y5 (k+1) =
    4*y4 (k+4) + 15*y5 (k+2) + y4 (k+1) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly5 (k : Nat) :
    y6 (k+4) + 15*y5 (k+3) + 4*y6 (k+1) =
    4*y5 (k+4) + 15*y6 (k+2) + y5 (k+1) := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
theorem poly6 (k : Nat) :
    y4 (k+4) + 15*y6 (k+2) + 4*y4 (k+1) =
    4*y6 (k+3) + 15*y4 (k+2) + y6 k := by
  simp (config := {maxSteps := 500000}) only [y0,y1,y2,y3,y4,y5,y6,two,three,T,linC,Nat.add_assoc,Nat.reduceAdd,c14 k,c13 k,c12 k,c11 k,c10 k,c9 k,c8 k,c7 k,c6 k,c5 k,c4 k,c3 k,c2 k,c1 k,Z,s,o,D,A,B]
  grind
end Trip.A488
