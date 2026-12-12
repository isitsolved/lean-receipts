import Std

/- A small sound checker for disjunctive systems of linear inequalities.
   Coefficients on both sides of a row are nonnegative. They are encoded
   as natural numbers to use the kernel's reduction for large numerals.
   The constant term and a digit bound are tracked separately. -/
namespace HobbsExact.Certificate

abbrev base : Nat := 65536

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f n + base * pack n f

def dot : Nat → (Nat → Nat) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n+1, f, x => (f n : Int) * x n + dot n f x

def Small (n : Nat) (f : Nat → Nat) (w : Nat) : Prop := ∀ i, i < n → f i ≤ w

theorem unique_dot {n : Nat} {f g : Nat → Nat} {w : Nat}
    (hf : Small n f w) (hg : Small n g w) (hw : w < base)
    (h : pack n f = pack n g) (x : Nat → Int) : dot n f x = dot n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f0 := Nat.lt_of_le_of_lt (hf n (by omega)) hw
    have g0 := Nat.lt_of_le_of_lt (hg n (by omega)) hw
    rw [pack, pack] at h
    have first := congrArg (fun k => k % base) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt f0, Nat.mod_eq_of_lt g0] at first
    rw [first] at h
    have rest := Nat.eq_of_mul_eq_mul_left (by decide : 0 < base) (Nat.add_left_cancel h)
    have hs := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) rest
    rw [dot, dot, first, hs]

theorem pack_zero (n : Nat) : pack n (fun _ => 0) = 0 := by
  induction n <;> simp_all [pack]
theorem dot_zero (n : Nat) (x : Nat → Int) : dot n (fun _ => 0) x = 0 := by
  induction n <;> simp_all [dot]
theorem pack_sum (n k : Nat) (f g : Nat → Nat) :
    pack n (fun i => k*f i+g i) = k*pack n f + pack n g := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,ih,Nat.mul_add]
    ac_rfl
theorem dot_sum (n k : Nat) (f g : Nat → Nat) (x : Nat → Int) :
    dot n (fun i => k*f i+g i) x = (k : Int)*dot n f x + dot n g x := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot,ih,Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.mul_add]
    ac_rfl

/-- A row encodes sum fᵢxᵢ + a ≤ sum gᵢxᵢ + b. -/
structure Row where
  pos : Nat
  neg : Nat
  a : Nat
  b : Nat
  width : Nat

def Row.Holds (n : Nat) (x : Nat → Int) (r : Row) : Prop :=
  ∃ f g, pack n f = r.pos ∧ pack n g = r.neg ∧
    Small n f r.width ∧ Small n g r.width ∧
    dot n f x + r.a ≤ dot n g x + r.b

def zeroRow : Row := ⟨0,0,0,0,0⟩
def axpy (k : Nat) (r s : Row) : Row :=
  ⟨k*r.pos+s.pos,k*r.neg+s.neg,k*r.a+s.a,k*r.b+s.b,k*r.width+s.width⟩

variable {n : Nat} {x : Nat → Int}

theorem trivial_row : zeroRow.Holds n x := by
  exact ⟨fun _ => 0,fun _ => 0,pack_zero n,pack_zero n,fun _ _ => Nat.le_refl 0,
    fun _ _ => Nat.le_refl 0,Int.le_refl _⟩

theorem axpy_ok {r s : Row} (k : Nat) (hr : r.Holds n x) (hs : s.Holds n x) :
    (axpy k r s).Holds n x := by
  obtain ⟨f,g,fp,gn,fs,gs,h⟩ := hr
  obtain ⟨u,v,up,vn,us,vs,h'⟩ := hs
  refine ⟨fun i => k*f i+u i,fun i => k*g i+v i,?_,?_,?_,?_,?_⟩
  · rw [pack_sum, fp, up]; rfl
  · rw [pack_sum, gn, vn]; rfl
  · exact fun i hi => Nat.add_le_add (Nat.mul_le_mul_left k (fs i hi)) (us i hi)
  · exact fun i hi => Nat.add_le_add (Nat.mul_le_mul_left k (gs i hi)) (vs i hi)
  · have hs := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)
    rw [Int.mul_add,Int.mul_add] at hs
    simp only [dot_sum,axpy,Int.natCast_add,Int.natCast_mul]
    omega

def clash (r : Row) : Bool := r.pos == r.neg && r.b < r.a && r.width < base
theorem clash_false {r : Row} (hr : r.Holds n x) (c : clash r = true) : False := by
  obtain ⟨f,g,fp,gn,fs,gs,h⟩ := hr
  simp only [clash, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  have := unique_dot fs gs c.2 (fp.trans (c.1.1.trans gn.symm)) x
  omega

abbrev Rows := List Row
abbrev Comb := List (Nat × Nat)
def select : Rows → Nat → Row
  | [], _ => zeroRow
  | r::_, 0 => r
  | _::rs, i+1 => select rs i

def mix (rs : Rows) : Comb → Row
  | [] => zeroRow
  | (i,k)::cs => axpy k (select rs i) (mix rs cs)

def All (n : Nat) (x : Nat → Int) (rs : Rows) := ∀ r ∈ rs, r.Holds n x

theorem select_ok {rs : Rows} (h : All n x rs) (i : Nat) : (select rs i).Holds n x := by
  induction rs generalizing i with
  | nil => exact trivial_row
  | cons r rs ih =>
    cases i with
    | zero => exact h r (by simp)
    | succ i => exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) i

theorem mix_ok {rs : Rows} (h : All n x rs) (c : Comb) : (mix rs c).Holds n x := by
  induction c with
  | nil => exact trivial_row
  | cons z _ ih => exact axpy_ok z.2 (select_ok h z.1) ih

/-- At a fork the list of rows selected by either branch is added to
    the accumulated conjunction. The conclusion is about satisfiability
    of the disjunctive system. Leaf multipliers play no role in Fits. -/
inductive Tree where
  | leaf : Comb → Tree
  | fork : Rows → Tree → Rows → Tree → Tree

def Tree.Fits (n : Nat) (x : Nat → Int) : Tree → Prop
  | .leaf _ => True
  | .fork a p b q => (All n x a ∧ p.Fits n x) ∨ (All n x b ∧ q.Fits n x)

def check (rs : Rows) : Tree → Bool
  | .leaf c => clash (mix rs c)
  | .fork a p b q => check (a++rs) p && check (b++rs) q

theorem append_ok {rs ss : Rows} (h : All n x rs) (k : All n x ss) :
    All n x (rs++ss) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h r) (k r)

theorem sound {rs : Rows} {t : Tree} (ok : check rs t = true)
    (h : All n x rs) (f : t.Fits n x) : False := by
  induction t generalizing rs with
  | leaf c =>
    rw [check] at ok
    exact clash_false (mix_ok h c) ok
  | fork a p b q ip iq =>
    rw [check,Bool.and_eq_true] at ok
    rw [Tree.Fits] at f
    rcases f with h'|h'
    · exact ip ok.1 (append_ok h'.1 h) h'.2
    · exact iq ok.2 (append_ok h'.1 h) h'.2

structure Case where
  dim : Nat
  rows : Rows
  tree : Tree

def Case.Impossible (c : Case) : Prop :=
  ∀ (x : Nat → Int), All c.dim x c.rows → c.tree.Fits c.dim x → False

theorem certified (c : Case) (h : check c.rows c.tree = true) : c.Impossible :=
  fun _ ha hf => sound h ha hf

end HobbsExact.Certificate
#print axioms HobbsExact.Certificate.certified
