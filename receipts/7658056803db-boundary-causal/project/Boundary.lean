import Std

/- Prefix transfer for the norm-reversal reduction. All coefficients are integers. -/
namespace Letac.Edge
abbrev Seq := Nat → Int
def Bit (z : Int) : Prop := 0 ≤ z ∧ z ≤ 1

def tailSum (A B : Seq) (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => tailSum A B n k + A (k+1) * B (n-(k+1))
def conv (A B : Seq) (n : Nat) := A 0 * B n + tailSum A B n n

theorem causal (A B D : Seq) (n k : Nat) (hk : k ≤ n) (h : ∀ i < n, B i = D i) :
    tailSum A B n k = tailSum A D n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tailSum, ih (by omega)]
    rw [h _ (show n-(k+1) < n by omega)]

theorem addTail (A B D : Seq) (n k : Nat) :
    tailSum A (fun i => B i + D i) n k = tailSum A B n k + tailSum A D n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tailSum, ih, Int.mul_add]; omega

theorem jump (A B D H : Seq) (n : Nat) (ha : A 0 = 1)
    (h : ∀ i < n, H i = B i + D i) :
    conv A H n = conv A B n + conv A D n + H n - B n - D n := by
  unfold conv
  rw [ha, causal A H (fun i => B i + D i) n n (by omega) h, addTail]
  simp only [Int.one_mul]
  omega

theorem early (c cp t j k : Int) (hc : Bit c) (hp : Bit cp) (hj : Bit j) (_hk : Bit k)
    (ht : 3*t = j + 2*k) (hs : cp = j + k - c) :
    t = cp ∧ t = c ∧ j = c ∧ k = c := by
  unfold Bit at *
  have : t = 0 ∨ t = 1 := by omega
  rcases this with h|h <;> omega

/-- A is the reversed first unit mask, P its first light mask, H the binary
projection of the reversed second factor. -/
theorem transfer (A B D H P C Cp J K : Seq) (N : Nat) (ha : A 0 = 1)
    (bits : ∀ n < N, Bit (C n) ∧ Bit (Cp n) ∧ Bit (J n) ∧ Bit (K n))
    (trace : ∀ n < N, 3 * (conv A B n + conv A D n) = J n + 2*K n)
    (prod : ∀ n < N, Cp n = J n + K n - C n)
    (crossing : ∀ n < N, P n ≠ 0 → conv A B n + conv A D n = 0)
    (first : ∀ n < N, (∀ i < n, P i = 0) → Cp n = conv A H n + P n)
    (ph : ∀ n < N, 0 ≤ P n ∧ 0 ≤ conv A H n) :
    ∀ n < N, P n = 0 ∧ H n = B n + D n ∧ J n = C n ∧ K n = C n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨hc,hp,hj,hk⟩ := bits n hn
    obtain ⟨he,_,h1,h2⟩ := early _ _ _ _ _ hc hp hj hk (trace n hn) (prod n hn)
    have hv := first n hn (fun i hi => (ih i hi (by omega)).1)
    have hw := jump A B D H n ha (fun i hi => (ih i hi (by omega)).2.1)
    have hz : P n = 0 := by
      apply Classical.byContradiction
      intro hne
      have := crossing n hn hne
      have := ph n hn
      omega
    exact ⟨hz, by omega,h1,h2⟩

/-- The shares at 2f in order FQ, FS, FW, PJ, RJ. The three
mass coordinates include the one compulsory PQ pair. -/
theorem second (A B D H : Seq) (N : Nat) (ha : A 0 = 1)
    (h : ∀ i < N, H i = B i + D i)
    (hd : Bit (D N)) (hh : 0 ≤ H N) (hb : conv A B N = 0)
    (j s w p r l k : Int) (hj : j = conv A D N)
    (pos : 0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r)
    (h0 : j-2*s+w = 1) (h1 : -j+2*s-2*w+p+1 = 0) (h2 : s+w+r = 1)
    (bits : Bit l ∧ Bit k ∧ Bit (conv A H N))
    (trace : 3*j-10*s-w+2 = l+2*k) (prod : conv A H N = l+k-1)
    (b0 : B N = 0) :
    j = 0 ∧ s = 0 ∧ w = 1 ∧ p = 1 ∧ r = 0 ∧ l = 1 ∧ k = 0 := by
  have := jump A B D H N ha h
  unfold Bit at *
  omega

/-- Third row when the second arrival was W. -/
theorem third (j s w p r t l k : Int)
    (pos : 0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ t)
    (h0 : j-2*s+w+2 = 1) (h1 : -j+2*s-2*w+p+t-1 = 0)
    (h2 : s+w+r-t-2 = 0) (bits : Bit l ∧ Bit k)
    (trace : 3*j-10*s-w+2*t+10-2 = l+2*k) :
    j = 1 ∧ s = 1 ∧ w = 0 ∧ p = 0 ∧ r = 1 ∧ t = 0 ∧ l = 1 ∧ k = 0 := by
  unfold Bit at *
  omega

/-- No mixed contribution at an ordinary occupied slot having a
second-side light single. In the gap below 3f the only double light
has type PQ. Here o counts unit pairs and x counts PQ. -/
theorem gap (o j s w p r x q : Int)
    (pos : 0 ≤ o ∧ 0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ x)
    (h0 : o+j-2*s+w = 1) (h1 : -j+2*s-2*w+p+x = 0)
    (h2 : s+w+r-x = 0) (unit : o = 0)
    (trace : 3*j-10*s-w+2*x = q) (bits : 0 ≤ q ∧ q ≤ 3) :
    (x = 0 ∧ j = 1 ∧ p = 1 ∧ q = 3) ∨
    (x = 1 ∧ j = 3 ∧ s = 1 ∧ q = 1) ∨
    (x = 1 ∧ w = 1 ∧ p = 1 ∧ q = 1) ∨
    (x = 2 ∧ w = 1 ∧ r = 1 ∧ q = 3) := by
  have dis : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases dis with a|a|a|a <;> omega

theorem emptySide (c o p r x : Int)
    (pos : 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ x)
    (h0 : o = c) (h1 : p+x = 0) (h2 : r-x = 0) :
    o = c ∧ p = 0 ∧ r = 0 ∧ x = 0 := by omega

theorem thirdCorrection (pq square trace q : Int)
    (divStep : square = pq - (-1) - 1)
    (normStep : q = trace + 2*square - (-10) - 2) :
    q = trace + 2*pq + 8 := by omega

/-- An independent arithmetic check when S is the first non-affine weight. -/
theorem thirdIfS (j s w p r t q : Int)
    (pos : 0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ t)
    (h0 : j-2*s+w+2 = 1) (h1 : -j+2*s-2*w+p+t-4 = 0)
    (h2 : s+w+r-t+2 = 0)
    (trace : q = 3*j-10*s-w+2*(t-3-1)+10-2) :
    q < 0 := by omega

end Letac.Edge
#print axioms Letac.Edge.causal
#print axioms Letac.Edge.addTail
#print axioms Letac.Edge.jump
#print axioms Letac.Edge.early
#print axioms Letac.Edge.transfer
#print axioms Letac.Edge.second
#print axioms Letac.Edge.third
#print axioms Letac.Edge.gap
#print axioms Letac.Edge.emptySide
#print axioms Letac.Edge.thirdCorrection
#print axioms Letac.Edge.thirdIfS

