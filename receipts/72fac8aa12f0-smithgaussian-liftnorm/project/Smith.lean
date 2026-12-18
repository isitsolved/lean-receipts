import Std
set_option autoImplicit false
namespace Smith
universe u v
def iter {X : Type u} (a : X → X) : Nat → X → X
  | 0, x => x
  | m+1, x => a (iter a m x)

structure Data (C : Nat → Type u) [∀ i, Zero (C i)] [∀ i, Add (C i)] where
  d : ∀ i, C (i+1) → C i
  Z : ∀ i, C i → Prop
  N : ∀ i, C i → C i
  A : ∀ i, C i → C i
  s : ∀ i, C i → C i
  cycle : ∀ i x, Z (i+1) x ↔ d i x = 0
  square : ∀ i x, d i (d (i+1) x) = 0
  dadd : ∀ i x y, d i (x+y) = d i x + d i y
  dN : ∀ i x, d i (N (i+1) x) = N i (d i x)
  dA : ∀ i x, d i (A (i+1) x) = A i (d i x)
  ds : ∀ i x, N (i+1) x = 0 → d i (s (i+1) x) = s i (d i x)
  Nadd : ∀ i x y, N i (x+y) = N i x + N i y
  NA : ∀ i x, N i (A i x) = A i (N i x)
  NN : ∀ i x, N i (N i x) = 0
  sN : ∀ i x, s i (N i x) = 0
  split : ∀ i x, N i x = 0 → ∃ y, N i y = x + s i x
  zeroA : ∀ i, A i 0 = 0
  za : ∀ i (x : C i), x + 0 = x
  two : ∀ i (x : C i), x + x = 0
  cycleA : ∀ i x, Z i x → Z i (A i x)

variable {C : Nat → Type u} [∀ i, Zero (C i)] [∀ i, Add (C i)] (b : Data C)
def bounds (i : Nat) (x : C i) := ∃ y, b.N (i+1) y = 0 ∧ b.d i y = x

theorem liftNorm (i : Nat) (x : C i) (h : bounds b i (b.N i x)) :
    ∃ v, b.N i (b.d i v) = b.N i x := by
  obtain ⟨y,hy,hd⟩ := h
  obtain ⟨v,hv⟩ := b.split _ y hy
  exact ⟨v, by rw [← b.dN, hv, b.dadd, b.ds i y hy, hd, b.sN, b.za]⟩

theorem iterN (i m : Nat) (x : C i) :
    b.N i (iter (b.A i) m x) = iter (b.A i) m (b.N i x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iter,b.NA,ih]

theorem iterd (i m : Nat) (x : C (i+1)) :
    b.d i (iter (b.A (i+1)) m x) = iter (b.A i) m (b.d i x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iter,b.dA,ih]

theorem step (i m : Nat) (kill : ∀ x, b.Z i x → ∃ y, b.d i y = b.A i x)
    (ih : ∀ y, b.Z (i+1) y → b.N (i+1) y = 0 →
      bounds b (i+1) (iter (b.A (i+1)) m y))
    (x : C i) (hx : b.Z i x) (hn : b.N i x = 0) :
    bounds b i (iter (b.A i) (m+1) x) := by
  obtain ⟨y,hy⟩ := kill x hx
  have hz : b.Z (i+1) (b.N (i+1) y) := by
    rw [b.cycle, b.dN, hy, b.NA, hn, b.zeroA]
  have h := ih _ hz (b.NN _ y)
  rw [← iterN] at h
  obtain ⟨v,hv⟩ := liftNorm b _ _ h
  refine ⟨iter (b.A (i+1)) m y + b.d (i+1) v, ?_, ?_⟩
  · rw [b.Nadd, hv, b.two]
  · rw [b.dadd, b.square, b.za, iterd, hy]
    suffices ∀ (n : Nat), iter (b.A i) n (b.A i x) = iter (b.A i) (n+1) x
      from this m
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (b.A i) ih

theorem descend (i m : Nat)
    (kill : ∀ j, i ≤ j → j < i+m → ∀ x, b.Z j x → ∃ y, b.d j y = b.A j x)
    (top : ∀ x, b.Z (i+m) x → b.N (i+m) x = 0 → bounds b (i+m) x)
    (x : C i) (hx : b.Z i x) (hn : b.N i x = 0) :
    bounds b i (iter (b.A i) m x) := by
  induction m generalizing i with
  | zero => exact top x hx hn
  | succ m ih =>
    apply step b i m (kill i (by omega) (by omega)) _ x hx hn
    have e : i + (m+1) = i+1+m := by omega
    rw [e] at top
    exact ih (i+1) (fun j lo hi => kill j (by omega) (by omega)) top

theorem detection {L : Type v} [Zero L] (i m : Nat)
    (top : ∀ x, b.Z (i+m) x → b.N (i+m) x = 0 → bounds b (i+m) x)
    (f : C i → L) (closed : ∀ y, b.N (i+1) y = 0 → f (b.d i y) = 0)
    (stable : ∀ x, b.Z i x → b.N i x = 0 → f (b.A i x) = f x)
    (x : C i) (hx : b.Z i x) (hn : b.N i x = 0) (nz : f x ≠ 0) :
    ∃ j, i ≤ j ∧ j < i+m ∧ ∃ z, b.Z j z ∧ ¬ ∃ y, b.d j y = b.A j z := by
  classical
  apply Classical.byContradiction
  intro neg
  have kill : ∀ j, i ≤ j → j < i+m → ∀ z, b.Z j z → ∃ y, b.d j y = b.A j z := by
    intro j lo hi z hz
    apply Classical.byContradiction
    intro h
    exact neg ⟨j,lo,hi,z,hz,h⟩
  have fixed : ∀ a, b.Z i (iter (b.A i) a x) ∧ b.N i (iter (b.A i) a x) = 0 ∧
      f (iter (b.A i) a x) = f x := by
    intro a
    induction a with
    | zero => exact ⟨hx,hn,rfl⟩
    | succ a ih =>
      simp only [iter]
      exact ⟨b.cycleA _ _ ih.1, by rw [b.NA,ih.2.1,b.zeroA],
        (stable _ ih.1 ih.2.1).trans ih.2.2⟩
  obtain ⟨y,hy,hd⟩ := descend b i m kill top x hx hn
  apply nz
  rw [← (fixed m).2.2, ← hd]
  exact closed y hy

#print axioms liftNorm
#print axioms iterN
#print axioms iterd
#print axioms step
#print axioms descend
#print axioms detection
end Smith
