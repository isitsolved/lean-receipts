import Chains
namespace CS
open Tree
abbrev Word := List Nat
-- No later pair y,z with y>x>z in this order.
def clear231 (x : Nat) : Word → Prop
 | [] => True
 | y::w => (x<y → ∀ z ∈ w, x ≤ z) ∧ clear231 x w
def avoids : Word → Prop
 | [] => True
 | x::w => clear231 x w ∧ avoids w
def valid (s n : Nat) (w : Word) := w.Perm (List.range' s n) ∧ avoids w
def lo (k : Nat) (w : Word) := w.filter (fun i => decide (i < k))
def hi (k : Nat) (w : Word) := w.filter (fun i => decide (k < i))
def lower (k : Nat) (a : Word) := ∀ i ∈ a, i < k
def higher (k : Nat) (b : Word) := ∀ i ∈ b, k < i
variable {k s n : Nat} {a b w : Word}
theorem in_range {i : Nat} : i ∈ List.range' s n ↔ s ≤ i ∧ i < s+n := by
  simp [List.mem_range']
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · rintro ⟨h,t⟩; exact ⟨i-s,by omega,by omega⟩
theorem interval (p : w.Perm (List.range' s n)) (i : Nat) (h : i ∈ w) :
    s ≤ i ∧ i < s+n := in_range.mp (p.mem_iff.mp h)
theorem small_left (p : a.Perm (List.range' s n)) : lower (s+n) a :=
  fun i u => (interval p i u).2
theorem big_right (p : b.Perm (List.range' (k+1) n)) : higher k b :=
  fun i u => (interval p i u).1

theorem separate (h : clear231 k w) (ne : k ∉ w) : lo k w ++ hi k w = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at ne
    obtain ⟨u,v⟩ := h
    specialize ih v ne.2
    unfold lo hi at *
    by_cases q : i<k
    · simp [q,show ¬k<i by omega,ih]
    · have r : k<i := by omega
      have z := u r
      have g : w.filter (fun j => decide (j<k)) = [] :=
        List.filter_eq_nil_iff.mpr (by intro j b; simp [z j b])
      have t : w.filter (fun j => decide (k<j)) = w :=
        List.filter_eq_self.mpr (by intro j b; have := z j b; simp; grind)
      simp [q,r,g,t]

theorem filters (l : lower k a) (r : higher k b) :
    lo k (a++b) = a ∧ hi k (a++b) = b := by
  have x : a.filter (fun i => decide (i<k)) = a :=
    List.filter_eq_self.mpr (by simpa [lower] using l)
  have y : b.filter (fun i => decide (k<i)) = b :=
    List.filter_eq_self.mpr (by simpa [higher] using r)
  have u : a.filter (fun i => decide (k<i)) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro i h; have := l i h; simp; omega
  have v : b.filter (fun i => decide (i<k)) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro i h; have := r i h; simp; omega
  simp [lo,hi,x,y,u,v]

theorem clear_top (r : higher k b) {x : Nat} (h : x≤k) : clear231 x b := by
  induction b with
  | nil => trivial
  | cons i b ih =>
    have u : higher k b := fun j t => r j (List.mem_cons_of_mem _ t)
    exact ⟨fun _ j t => Nat.le_trans h (Nat.le_of_lt (u j t)),ih u⟩
theorem clear_both (l : lower k a) (r : higher k b) :
    clear231 k (a++b) := by
  induction a with
  | nil => exact clear_top r (Nat.le_refl _)
  | cons i a ih =>
    have := l i List.mem_cons_self
    exact ⟨fun h => by omega,ih (fun j t => l j (List.mem_cons_of_mem _ t))⟩
theorem clear_ext (a : Word) (r : higher k b) {x : Nat} (h : x<k) :
    clear231 x (a++b) ↔ clear231 x a := by
  induction a with
  | nil => exact iff_true_intro (clear_top r (Nat.le_of_lt h))
  | cons i a ih =>
    simp only [List.cons_append,clear231,List.forall_mem_append,ih]
    have t : ∀ j ∈ b, x ≤ j := fun j u => Nat.le_of_lt (Nat.lt_trans h (r _ u))
    grind
theorem avoid_both (l : lower k a) (r : higher k b) :
    avoids (a++b) ↔ avoids a ∧ avoids b := by
  induction a with
  | nil => simp [avoids]
  | cons i a ih =>
    rw [List.cons_append,avoids,clear_ext a r (l i List.mem_cons_self),
      ih (fun j u => l j (List.mem_cons_of_mem _ u)),avoids,and_assoc]

theorem interval_split (s l r : Nat) :
    (List.range' s (l+r+1)).Perm ((s+l)::(List.range' s l ++ List.range' (s+l+1) r)) := by
  rw [Nat.add_assoc,← List.range'_append_1,List.range'_succ]
  exact List.perm_middle

theorem valid_build {i j : Nat} (l : valid s i a) (r : valid (s+i+1) j b) :
    valid s (i+j+1) ((s+i)::(a++b)) := by
  have h := small_left l.1
  have u := big_right r.1
  exact ⟨(List.Perm.cons _ (l.1.append r.1)).trans (interval_split _ _ _).symm,
    clear_both h u,(avoid_both h u).mpr ⟨l.2,r.2⟩⟩

theorem valid_cut (p : valid s n (k::w)) :
    valid s (k-s) (lo k w) ∧ valid (k+1) (s+n-k-1) (hi k w) ∧
    lo k w ++ hi k w = w ∧ s ≤ k := by
  have ne := (List.nodup_cons.mp (p.1.nodup_iff.mpr (List.nodup_range' 1))).1
  have e := separate p.2.1 ne
  obtain ⟨sk,kt⟩ := interval p.1 k List.mem_cons_self
  have q := interval_split s (k-s) (s+n-k-1)
  rw [show k-s+(s+n-k-1)+1=n by omega,show s+(k-s)=k by omega] at q
  have t := (p.1.trans q).cons_inv
  have a : lower k (List.range' s (k-s)) := by
    intro i u; have := in_range.mp u; omega
  have b : higher k (List.range' (k+1) (s+n-k-1)) := big_right (.refl _)
  have f := filters a b
  have l : (lo k w).Perm (List.range' s (k-s)) :=
    (t.filter _).trans (List.Perm.of_eq f.1)
  have r : (hi k w).Perm (List.range' (k+1) (s+n-k-1)) :=
    (t.filter _).trans (List.Perm.of_eq f.2)
  have h := avoid_both (k:=k) (a:=lo k w) (b:=hi k w)
    (fun i u => a i (l.mem_iff.mp u)) (fun i u => b i (r.mem_iff.mp u))
  rw [e] at h
  exact ⟨⟨l,(h.mp p.2.2).1⟩,⟨r,(h.mp p.2.2).2⟩,e,sk⟩
end CS
