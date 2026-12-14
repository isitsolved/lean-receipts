import Cone
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Trip.A486
abbrev Vec := Tri Int
abbrev Mat := Tri Vec
def row (x y : Vec) : Int := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def ap (m : Mat) (v : Vec) : Vec := (row m.1 v,row m.2.1 v,row m.2.2 v)
def tr (m : Mat) : Mat :=
  ((m.1.1,m.2.1.1,m.2.2.1),(m.1.2.1,m.2.1.2.1,m.2.2.2.1),(m.1.2.2,m.2.1.2.2,m.2.2.2.2))
def mm (a b : Mat) : Mat := (ap (tr b) a.1,ap (tr b) a.2.1,ap (tr b) a.2.2)
infixl:72 " ⬝ " => mm
def va (x y : Vec) : Vec := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def vm (a : Int) (x : Vec) : Vec := (a*x.1,a*x.2.1,a*x.2.2)
def ma (x y : Mat) : Mat := (va x.1 y.1,va x.2.1 y.2.1,va x.2.2 y.2.2)
def ms (a : Int) (x : Mat) : Mat := (vm a x.1,vm a x.2.1,vm a x.2.2)
def sub (x y : Mat) := ma x (ms (-1) y)
def I : Mat := ((1,0,0),(0,1,0),(0,0,1))
def A : Mat := ((7,4,11),(10,6,15),(9,5,15))
def Y : Mat := ((26,15,41),(36,21,56),(35,20,56))
def B4 : Mat := ((97,56,153),(133,77,209),(132,76,209))
def J : Mat := ((1,0,1),(0,0,1),(1,1,1))
def pair (x y : Vec) := row x (ap J y)
def a0 : Vec := (1,1,1)
def a3 : Vec := (2,3,3)
def a7 : Vec := (8,11,11)
def init : Start → Vec | .z => a0 | .a => a3 | .b => a7
def mat : Start → Mat | .z => A | .a => Y | .b => B4
def pow : Nat → Mat
 | 0 => I
 | n+1 => Y ⬝ pow n
theorem evmm (a b : Mat) (x : Vec) : ap (a ⬝ b) x = ap a (ap b x) := by
  simp only [mm,ap,row,tr,Prod.mk.injEq]; grind
theorem mext {a b : Mat} (h : ∀ x, ap a x = ap b x) : a = b := by
  have x := h (1,0,0)
  have y := h (0,1,0)
  have z := h (0,0,1)
  simp [ap,row] at x y z
  exact Prod.ext (Prod.ext x.1 (Prod.ext y.1 z.1))
    (Prod.ext (Prod.ext x.2.1 (Prod.ext y.2.1 z.2.1)) (Prod.ext x.2.2 (Prod.ext y.2.2 z.2.2)))
theorem mm_assoc (a b c : Mat) : a ⬝ b ⬝ c = a ⬝ (b ⬝ c) := by
  apply mext; intro x; simp only [evmm]
theorem evI (x : Vec) : ap I x = x := by simp [I,ap,row]
theorem one_mul (m : Mat) : I ⬝ m = m := by apply mext; intro x; rw [evmm,evI]
theorem mul_one (m : Mat) : m ⬝ I = m := by apply mext; intro x; rw [evmm,evI]
theorem climb (i : Nat) : pow i ⬝ Y = pow (i+1) := by
  induction i with
  | zero => simp only [pow,one_mul,mul_one]
  | succ i ih => rw [pow,mm_assoc,ih]; rfl
theorem power_add (i j : Nat) : pow (i+j) = pow j ⬝ pow i := by
  induction j with
  | zero => rw [pow,one_mul]; rfl
  | succ j ih => rw [Nat.add_succ,pow,ih,← mm_assoc]; rfl
theorem EvSum (a b : Mat) (x : Vec) : ap (ma a b) x = va (ap a x) (ap b x) := by
  simp only [ap,ma,va,row,Prod.mk.injEq]; grind
theorem EvSm (k : Int) (a : Mat) (x : Vec) : ap (ms k a) x = vm k (ap a x) := by
  simp only [ap,ms,vm,row,Prod.mk.injEq]; grind
theorem EvAdd (m : Mat) (x y : Vec) : ap m (va x y) = va (ap m x) (ap m y) := by
  simp only [ap,va,row,Prod.mk.injEq]; grind
theorem EvScale (m : Mat) (k : Int) (x : Vec) : ap m (vm k x) = vm k (ap m x) := by
  simp only [ap,vm,row,Prod.mk.injEq]; grind
theorem sumL (a b c : Mat) : ma a b ⬝ c = ma (a ⬝ c) (b ⬝ c) := by
  apply mext; intro x; simp only [evmm,EvSum]
theorem sumR (a b c : Mat) : a ⬝ ma b c = ma (a ⬝ b) (a ⬝ c) := by
  apply mext; intro x; simp only [evmm,EvSum,EvAdd]
theorem scaleL (k : Int) (a b : Mat) : ms k a ⬝ b = ms k (a ⬝ b) := by
  apply mext; intro x; simp only [evmm,EvSm]
theorem scaleR (k : Int) (a b : Mat) : a ⬝ ms k b = ms k (a ⬝ b) := by
  apply mext; intro x; simp only [evmm,EvSm,EvScale]
theorem pairAdd (x y z : Vec) : pair (va x y) z = pair x z + pair y z := by
  simp only [pair,row,va]; grind
theorem pairScale (a : Int) (x z : Vec) : pair (vm a x) z = a*pair x z := by
  simp only [pair,row,vm]; grind
theorem pairSym (x y : Vec) : pair x y = pair y x := by
  simp only [pair,J,ap,row]; grind
theorem rowAdd (x y z : Vec) : row (va x y) z = row x z + row y z := by
  simp only [row,va]; grind
theorem rowAddR (x y z : Vec) : row x (va y z) = row x y + row x z := by
  simp only [row,va]; grind
theorem transposed (m : Mat) (x y : Vec) : row (ap m x) y = row x (ap (tr m) y) := by
  simp only [row,ap,tr]; grind
theorem symmetric (i : Start) (x y : Vec) : pair (ap (mat i) x) y = pair x (ap (mat i) y) := by
  have e : tr (mat i) ⬝ J = J ⬝ mat i := by cases i <;> decide +kernel
  unfold pair
  rw [transposed,← evmm,e,evmm]
def Q := sub (Y ⬝ Y) Y
theorem gap (r : Mat → Prop) (add : ∀ a b, r a → r b → r (ma a b))
    (i : r I) (y : r Y) (q : r Q) (n : Nat) : r (pow n) := by
  have mul (k : Nat) (m : Mat) (h : r m) : r (ms (k+1 : Int) m) := by
    induction k with
    | zero => simpa [ms,vm] using h
    | succ k ih =>
      have e : ms ((↑(k+1 : Nat):Int)+1) m = ma (ms ((k:Int)+1) m) m := by
        simp only [ms,vm,ma,va,Prod.mk.injEq]; grind
      rw [e]; exact add _ _ ih h
  have H (k : Nat) : r (I ⬝ pow k) ∧ r (Y ⬝ pow k) ∧ r (Q ⬝ pow k) := by
    induction k with
    | zero => simpa only [pow,mul_one] using And.intro i (And.intro y q)
    | succ k ih =>
      rw [pow,one_mul,← mm_assoc,← mm_assoc,
        show Y ⬝ Y = ma Q Y by decide +kernel,
        show Q ⬝ Y = ma (ms 102 Q) (ma (ms 19 Y) I) by decide +kernel]
      simp only [sumL,scaleL]
      exact ⟨ih.2.1,add _ _ ih.2.2 ih.2.1,
        add _ _ (mul 101 _ ih.2.2) (add _ _ (mul 18 _ ih.2.1) ih.1)⟩
  simpa only [one_mul] using (H n).1
end Trip.A486
