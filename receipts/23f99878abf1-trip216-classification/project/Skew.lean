import Compare
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Trip.A486
def comm (m : Mat) := J ⬝ sub (Y ⬝ m) (m ⬝ Y)
def conj (m : Mat) := tr Y ⬝ (m ⬝ Y)
def iter : Nat → Mat → Mat
 | 0,m => m
 | i+1,m => conj (iter i m)
def third (m : Mat) := sub (conj (conj m)) (ms 2 (conj m))
def closed (m : Mat) :=
  conj (third m) = ma (ms 81 (third m)) (ma (ms 59 (conj m)) m)
theorem ma_sub (m n : Mat) : ma (sub m n) n = m := by
  simp only [sub,ma,ms,vm,va,Prod.mk.injEq]; grind
theorem conjA (m n : Mat) : conj (ma m n) = ma (conj m) (conj n) := by
  simp only [conj,sumL,sumR]
theorem conjS (k : Int) (m : Mat) : conj (ms k m) = ms k (conj m) := by
  simp only [conj,scaleL,scaleR]
theorem conjT (m : Mat) : third (conj m) = conj (third m) := by
  simp only [third,sub,conjA,conjS]
theorem conjC (m : Mat) (h : closed m) : closed (conj m) := by
  unfold closed at *
  rw [conjT,h,conjA,conjA,conjS,conjS,h]
theorem skew_gap (r : Mat → Prop) (add : ∀ a b, r a → r b → r (ma a b))
    (m : Mat) (c : closed m) (h : r m) (h1 : r (conj m)) (h2 : r (third m)) (n : Nat) :
    r (iter n m) := by
  have mul (k : Nat) (v : Mat) (e : r v) : r (ms (k+1 : Int) v) := by
    induction k with
    | zero => simpa [ms,vm] using e
    | succ k ih =>
      have d : ms ((↑(k+1 : Nat):Int)+1) v = ma (ms ((k:Int)+1) v) v := by
        simp only [ms,vm,ma,va,Prod.mk.injEq]; grind
      rw [d]; exact add _ _ ih e
  suffices r (iter n m) ∧ r (conj (iter n m)) ∧ r (third (iter n m)) ∧ closed (iter n m) from this.1
  induction n with
  | zero => exact ⟨h,h1,h2,c⟩
  | succ n ih =>
    rw [iter]
    refine ⟨ih.2.1,?_,?_,conjC _ ih.2.2.2⟩
    · rw [← ma_sub (conj (conj (iter n m))) (ms 2 (conj (iter n m)))]
      exact add _ _ ih.2.2.1 (mul 1 _ ih.2.1)
    · rw [conjT,ih.2.2.2]
      exact add _ _ (mul 80 _ ih.2.2.1) (add _ _ (mul 58 _ ih.2.1) ih.1)
theorem conjugate (n : Nat) (m : Mat) (v w : Vec) :
    row w (ap (iter n m) v) = row (ap (pow n) w) (ap m (ap (pow n) v)) := by
  induction n generalizing v w with
  | zero => simp only [iter,pow,evI]
  | succ n ih =>
    rw [iter,conj,evmm,← transposed,evmm,ih,← evmm,← evmm (pow n) Y,climb]
theorem rowSym (v w : Vec) : row v w = row w v := by
  simp only [row]; grind
theorem subscore (m : Mat) (x y : Vec) :
    row y (ap (comm m) x) = pair (ap Y (ap m x)) y - pair (ap m (ap Y x)) y := by
  rw [pairSym _ y,pairSym _ y]
  unfold pair comm sub
  simp only [evmm,EvSum,EvSm,EvAdd,EvScale]
  simp only [row,vm,va]; grind
theorem through (b : Nat) (v w : Vec) : pair v (ap (pow b) w) = pair (ap (pow b) v) w := by
  induction b generalizing v with
  | zero => simp [pow,evI]
  | succ b ih =>
    have H (l r : Vec) : pair l (ap Y r) = pair (ap Y l) r := (symmetric .a l r).symm
    rw [pow,evmm,H,ih,← evmm,climb]; rfl
def gain (x y : Vec) (m : Mat) (a b : Nat) := pair (ap (pow b) (ap m (ap (pow a) x))) y
theorem diff (x y : Vec) (m : Mat) (d b : Nat) :
    row y (ap (iter b (comm m)) (ap (pow d) x)) =
    gain x y m (d+b) (b+1) - gain x y m (d+b+1) b := by
  rw [conjugate,← evmm (pow b) (pow d),← power_add,subscore,through,through]
  unfold gain
  rw [← evmm (pow b) Y,climb,← evmm Y (pow (d+b))]; rfl
def gbase : Start → Mat | .z => I | .a => Y | .b => Q
def sbase (m : Mat) : Start → Mat | .z => m | .a => conj m | .b => third m
def Favors (d : Nat) (x y : Vec) (m : Mat) :=
  ∀ a b : Nat, b+d ≤ a → gain x y m (a+1) b < gain x y m a (b+1)
def sign (d : Nat) (x y : Vec) (m : Mat) (i j : Start) :=
  row y (ap (sbase (comm m) i) (ap (pow d) (ap (gbase j) x)))
def Pass (d : Nat) (x y : Vec) (m : Mat) := ∀ i j, 0 < sign d x y m i j
theorem favor {d : Nat} {x y : Vec} {m : Mat} (c : closed (comm m)) (h : Pass d x y m) :
    Favors d x y m := by
  intro a b hab
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le hab
  rw [show a=t+d+b by omega]
  apply Int.sub_pos.mp
  rw [← diff,power_add]
  have z (u : Mat) (e : ∀ j, 0 < row y (ap u (ap (pow d) (ap (gbase j) x)))) :
      0 < row y (ap u (ap (pow d ⬝ pow t) x)) := by
    rw [evmm]
    refine gap (fun p => 0 < row y (ap u (ap (pow d) (ap p x)))) ?_ (e .z) (e .a) (e .b) t
    intro l r hl hr
    simp only [EvSum,EvAdd,rowAddR]; omega
  refine skew_gap (fun u => 0 < row y (ap u (ap (pow d ⬝ pow t) x))) ?_ _ c
    (z _ (h .z)) (z _ (h .a)) (z _ (h .b)) b
  intro l r hl hr
  rw [EvSum,rowAddR]; omega
end Trip.A486
