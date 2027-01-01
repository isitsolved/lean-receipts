import PlanarTreewidth.Part04

/-!
# Machine operations and graph encodings
-/

set_option linter.unusedSectionVars false

-- Planar.MachineBound
section
/-!
# Polynomial clocks

We use polynomials with nonnegative integer coefficients in one variable.
The inductive syntax gives pointwise monotonicity and a structural induction
principle for constructing a timer later. Every bound is dominated everywhere,
including at zero, by a clock of the form required by the target.
-/

namespace Planar.Stack

inductive Bound
  | const (k : ℕ)
  | size
  | add (p q : Bound)
  | mul (p q : Bound)

namespace Bound

def eval : Bound → ℕ → ℕ
  | .const k, _ => k
  | .size, n => n
  | .add p q, n => eval p n + eval q n
  | .mul p q, n => eval p n * eval q n

instance : CoeFun Bound (fun _ => ℕ → ℕ) := ⟨eval⟩
instance : Add Bound := ⟨add⟩
instance : Mul Bound := ⟨mul⟩
instance (n : ℕ) : OfNat Bound n := ⟨const n⟩

@[simp] theorem eval_const (k n : ℕ) : (const k) n = k := rfl
@[simp] theorem eval_num (k n : ℕ) : (ofNat(k) : Bound) n = k := rfl
@[simp] theorem eval_size (n : ℕ) : size n = n := rfl
@[simp] theorem eval_add (p q : Bound) (n : ℕ) : (p + q) n = p n + q n := rfl
@[simp] theorem eval_mul (p q : Bound) (n : ℕ) : (p * q) n = p n * q n := rfl

theorem mono (p : Bound) : Monotone p := by
  induction p with
  | const _ => exact fun _ _ _ => le_rfl
  | size => exact fun _ _ h => h
  | add p q hp hq => exact fun _ _ h => Nat.add_le_add (hp h) (hq h)
  | mul p q hp hq => exact fun _ _ h => Nat.mul_le_mul (hp h) (hq h)

def comp : Bound → Bound → Bound
  | .const k, _ => const k
  | .size, r => r
  | .add p q, r => comp p r + comp q r
  | .mul p q, r => comp p r * comp q r

@[simp] theorem eval_comp (p q : Bound) (n : ℕ) : (p.comp q) n = p (q n) := by
  induction p <;> simp [comp, eval, *]

theorem clock (p : Bound) :
    ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ n : ℕ, p n ≤ C * (n + 1) ^ k := by
  induction p with
  | const c =>
    refine ⟨c + 1, 1, by omega, le_rfl, ?_⟩
    intro n
    simpa using Nat.mul_le_mul (Nat.le_succ c) (Nat.succ_pos n)
  | size =>
    exact ⟨1, 1, le_rfl, le_rfl, fun n => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, k, hC, hk, hp⟩ := hp
    obtain ⟨D, l, hD, hl, hq⟩ := hq
    refine ⟨C + D, k + l, by omega, by omega, ?_⟩
    intro n
    rw [Nat.add_mul]
    exact Nat.add_le_add
      ((hp n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by omega))))
      ((hq n).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul p q hp hq =>
    obtain ⟨C, k, hC, hk, hp⟩ := hp
    obtain ⟨D, l, hD, hl, hq⟩ := hq
    refine ⟨C * D, k + l, Nat.mul_pos hC hD, by omega, ?_⟩
    intro n
    rw [pow_add]
    exact (Nat.mul_le_mul (hp n) (hq n)).trans_eq (by ac_rfl)

end Bound
end Planar.Stack
end

-- Planar.MachineCan
section
/-!
# Polynomial-time word transformations

The parameter type `X` describes a promise. A witness for `Can x y` is one device
and one polynomial, uniform in every parameter. Neither is given the parameter
itself. The device sees only the word `x i`. This form permits arbitrary relations,
including families indexed by proof-carrying objects. Before the final machine is
used on unrestricted inputs we will install a separate timer.
-/

namespace Planar.Stack
variable {X Y ι κ : Type}

namespace Device
noncomputable section

/-- Keep the main stack and rename all the scratch stacks. -/
def port (j : ι ↪ κ) : Option ι ↪ Option κ where
  toFun := Option.map j
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp [j.injective.eq_iff] at h ⊢
    exact h

def install (d : Device) (j : d.Aux ↪ κ) := d.code.embed (port j)

variable {a b d : Device} {x y z : Word} {n m : ℕ}

theorem Carries.install (h : d.Carries x y n) (j : d.Aux ↪ κ) (i o : Word) :
    (d.install j).Within (config x i o) n (config y i o) := by
  apply h.call (port j) (bank x) (bank y) i o
  · intro l
    cases l <;> rfl
  · intro l
    cases l <;> rfl
  · intro k hk
    cases k with
    | none => exact (hk ⟨none, rfl⟩).elim
    | some _ => rfl

def leftPort (ι κ : Type) : ι ↪ ι ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
def rightPort (ι κ : Type) : κ ↪ ι ⊕ κ := ⟨Sum.inr, Sum.inr_injective⟩

private theorem finiteSum (a b : Device) : Finite (a.Aux ⊕ b.Aux) := by
  let _ := Fintype.ofFinite a.Aux
  let _ := Fintype.ofFinite b.Aux
  infer_instance

def seq (a b : Device) : Device where
  Aux := a.Aux ⊕ b.Aux
  finite := finiteSum a b
  code := (a.install (leftPort _ _)).seq (b.install (rightPort _ _))

theorem Carries.seq (ha : a.Carries x y n) (hb : b.Carries y z m) :
    (a.seq b).Carries x z (n + m) :=
  fun i o => (ha.install (leftPort _ _) i o).seq (hb.install (rightPort _ _) i o)

def branch (test : Option Bool → Bool) (a b : Device) : Device where
  Aux := a.Aux ⊕ b.Aux
  finite := finiteSum a b
  code := Code.choose (fun v => test (v.top none)) fun t =>
    if t then a.install (leftPort _ _) else b.install (rightPort _ _)

theorem carries_branch (test : Option Bool → Bool) (a b : Device)
    (h : (if test x.head? then a else b).Carries x y n) :
    (branch test a b).Carries x y (n + 1) := by
  intro i o
  apply Code.Within.choose
  change (if test x.head? then a.install (leftPort _ b.Aux)
    else b.install (rightPort a.Aux _)).Within (config x i o) n (config y i o)
  cases ht : test x.head? <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact h.install (rightPort a.Aux _) _ _
  · exact h.install (leftPort _ b.Aux) _ _

end

def edit (e : Edit Bool) : Device where
  Aux := Empty
  finite := inferInstance
  code := Code.atom fun _ => { work := fun _ => e }

theorem carries_edit (e : Edit Bool) (w : Word) : (edit e).Carries w (e.act w) 1 := by
  intro i o
  have hs : (config (ι := Empty) w i o).act { work := fun _ => e } =
      config (e.act w) i o := by
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j with
    | none => rfl
    | some k => exact k.elim
  change (Code.atom (ι := Option Empty) (fun _ => { work := fun _ => e })).Within
    (config w i o) 1 (config (e.act w) i o)
  rw [← hs]
  exact (Code.Runs.atom _ _).within

end Device

/-- Polynomial-time transformation on a family of words, with no advice. -/
def Can (x y : X → Word) : Prop :=
  ∃ (d : Device) (p : Bound), ∀ i, d.Carries (x i) (y i) (p (x i).length)

namespace Can
open Planar.Stack.Bound
variable {x y z : X → Word}

theorem reindex (h : Can x y) (f : Y → X) : Can (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨d, p, h⟩ := h
  exact ⟨d, p, fun j => h (f j)⟩

theorem congr (h : Can x y) (he : ∀ i, y i = z i) : Can x z := by
  rwa [← funext he]

theorem length (h : Can x y) : ∃ p : Bound, ∀ i, (y i).length ≤ p (x i).length := by
  obtain ⟨d, p, h⟩ := h
  exact ⟨size + p, fun i => (h i).length⟩

theorem trans (h : Can x y) (h' : Can y z) : Can x z := by
  obtain ⟨a, p, ha⟩ := h
  obtain ⟨b, q, hb⟩ := h'
  refine ⟨a.seq b, p + q.comp (size + p), fun i => ((ha i).seq (hb i)).mono ?_⟩
  simp only [eval_add, eval_comp, eval_size]
  exact Nat.add_le_add_left (q.mono (ha i).length) _

theorem edit (x : X → Word) (e : Edit Bool) : Can x (fun i => e.act (x i)) :=
  ⟨Device.edit e, 1, fun i => Device.carries_edit e (x i)⟩

theorem refl (x : X → Word) : Can x x := edit x .keep

theorem cons (h : Can x y) (b : Bool) : Can x (fun i => b :: y i) :=
  h.trans (edit y (.push b))

theorem tail (h : Can x y) : Can x (fun i => (y i).tail) :=
  h.trans (edit y .pop)

theorem prepend (h : Can x y) (l : Word) : Can x (fun i => l ++ y i) := by
  induction l with
  | nil => exact h
  | cons b l ih => exact ih.cons b

/-- Split the promise using a test on the visible head. -/
theorem byHead (test : Option Bool → Bool)
    (ht : Can (fun i : {i // test (x i).head? = true} => x i) (fun i => y i))
    (hf : Can (fun i : {i // test (x i).head? = false} => x i) (fun i => y i)) :
    Can x y := by
  obtain ⟨a, p, ha⟩ := ht
  obtain ⟨b, q, hb⟩ := hf
  refine ⟨Device.branch test a b, p + q + 1, fun i => ?_⟩
  simp only [eval_add, eval_num]
  apply Device.carries_branch
  split
  next h => exact (ha ⟨i, h⟩).mono (Nat.le_add_right _ _)
  next h => exact (hb ⟨i, by simpa using h⟩).mono (Nat.le_add_left _ _)

end Can
end Planar.Stack
end

-- Planar.MachineScan
section
/-!
# Sequential scans

The loop invariant is parametrised by the processed initialSegment (stored in reverse
order) and the remaining suffix. The list in the proof may have any element type.
Only the result of the guard needs to range over a finite type.
-/

namespace Planar.Stack
variable {ι Γ α β X : Type}

namespace Code

theorem scan [Finite α] (read : View ι Γ → Option α) (body : α → Code ι Γ)
    (frame : List β → List β → Store ι Γ) (n : ℕ)
    (stop : ∀ l, read (frame l []).view = none)
    (step : ∀ l b r, ∃ a, read (frame l (b :: r)).view = some a ∧
      (body a).Within (frame l (b :: r)) n (frame (b :: l) r)) (l r : List β) :
    (whileSome read body).Within (frame l r) (r.length * (n + 1) + 1)
      (frame (r.reverse ++ l) []) := by
  induction r generalizing l with
  | nil => simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
      using (Runs.stop body (stop l)).within
  | cons b r ih =>
    obtain ⟨a, ha, hr⟩ := step l b r
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (Within.loop ha hr (ih (b :: l))).mono (by rw [Nat.succ_mul]; omega)

/-- A scan with one edit per letter. -/
def transfer (read : View ι Γ → Option Bool) (write : Bool → Effect ι Γ) : Code ι Γ :=
  whileSome read fun b => atom fun _ => write b

theorem transfer_runs (read : View ι Γ → Option Bool) (write : Bool → Effect ι Γ)
    (frame : Word → Word → Store ι Γ)
    (top : ∀ l r, read (frame l r).view = r.head?)
    (act : ∀ l b r, (frame l (b :: r)).act (write b) = frame (b :: l) r)
    (l r : Word) :
    (transfer read write).Within (frame l r) (r.length * 2 + 1) (frame (r.reverse ++ l) []) := by
  apply scan read _ frame 1 (fun l => top l [])
  intro l b r
  refine ⟨b, top _ _, ?_⟩
  rw [← act]
  exact (Runs.atom _ _).within

end Code

namespace Device

def erase : Device where
  Aux := Empty
  finite := inferInstance
  code := Code.transfer (fun v => v.top none) (fun _ => { work := fun _ => .pop })

theorem carries_erase (x : Word) : erase.Carries x [] (x.length * 2 + 1) := by
  intro i o
  refine Code.transfer_runs _ _ (fun _ r => config (ι := Empty) r i o)
    (fun _ _ => rfl) ?_ [] x
  intro l b r
  refine Store.ext rfl ?_ (List.append_nil _)
  funext j
  cases j with
  | none => rfl
  | some j => exact j.elim

end Device

theorem Can.const (x : X → Word) (w : Word) : Can x (fun _ => w) := by
  have h : Can x (fun _ => []) :=
    ⟨Device.erase, Bound.size * 2 + 1, fun i => Device.carries_erase (x i)⟩
  simpa only [List.append_nil] using h.prepend w

namespace Device.Fork

/-- The extra stacks are a second argument, a reversal buffer, and subroutine storage. -/
abbrev Slots (ι : Type) := Option (Option (Option ι))

def registers (a b c : Word) : Slots ι → Word
  | none => a
  | some none => b
  | some (some none) => c
  | some (some (some _)) => []

def frame (i o a b c : Word) : Store (Slots ι) Bool := ⟨i, registers a b c, o⟩

def takeMain : Code (Slots ι) Bool :=
  Code.transfer (fun v => v.top none) fun b => {
    work := fun
      | none => .pop
      | some (some none) => .push b
      | _ => .keep }

def takeSecond : Code (Slots ι) Bool :=
  Code.transfer (fun v => v.top (some none)) fun b => {
    work := fun
      | some none => .pop
      | some (some none) => .push b
      | _ => .keep }

def restore (dup : Bool) : Code (Slots ι) Bool :=
  Code.transfer (fun v => v.top (some (some none))) fun b => {
    work := fun
      | none => .push b
      | some none => if dup then .push b else .keep
      | some (some none) => .pop
      | _ => .keep }

theorem takeMain_runs (i o a b : Word) :
    (takeMain (ι := ι)).Within (frame i o a b []) (a.length * 2 + 1)
      (frame i o [] b a.reverse) := by
  have h : (takeMain (ι := ι)).Within (frame i o a b []) (a.length * 2 + 1)
      (frame i o [] b (a.reverse ++ [])) := by
    refine Code.transfer_runs _ _ (fun l r => frame i o r b l) (fun _ _ => rfl) ?_ [] a
    intro l c r
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  rw [List.append_nil] at h
  exact h

theorem takeSecond_runs (i o a b : Word) :
    (takeSecond (ι := ι)).Within (frame i o a b []) (b.length * 2 + 1)
      (frame i o a [] b.reverse) := by
  have h : (takeSecond (ι := ι)).Within (frame i o a b []) (b.length * 2 + 1)
      (frame i o a [] (b.reverse ++ [])) := by
    refine Code.transfer_runs _ _ (fun l r => frame i o a r l) (fun _ _ => rfl) ?_ [] b
    intro l c r
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  rw [List.append_nil] at h
  exact h

theorem restore_runs (i o a c : Word) :
    (restore (ι := ι) false).Within (frame i o a [] c) (c.length * 2 + 1)
      (frame i o (c.reverse ++ a) [] []) := by
  refine Code.transfer_runs _ _ (fun l r => frame i o l [] r) (fun _ _ => rfl) ?_ a c
  intro l b r
  refine Store.ext rfl ?_ (List.append_nil _)
  funext j
  rcases j with _ | (_ | (_ | j)) <;> rfl

theorem duplicate_runs (i o a : Word) :
    (restore (ι := ι) true).Within (frame i o [] [] a.reverse) (a.length * 2 + 1)
      (frame i o a a []) := by
  have h : (restore (ι := ι) true).Within (frame i o [] [] a.reverse)
      (a.reverse.length * 2 + 1)
      (frame i o (a.reverse.reverse ++ []) (a.reverse.reverse ++ []) []) := by
    refine Code.transfer_runs _ _ (fun l r => frame i o l l r) (fun _ _ => rfl) ?_ [] a.reverse
    intro l b r
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  simpa only [List.reverse_reverse, List.length_reverse, List.append_nil] using h

end Device.Fork
end Planar.Stack
end

-- Planar.MachineMap
section
/-!
# Letter-by-letter transductions

For a fixed function from a bit to a word, replace every bit by its image
and concatenate the results. The output is first built in reverse order
on one scratch stack and is then returned to the main stack.
-/

namespace Planar.Stack
variable {X : Type}

namespace Device.Duo

abbrev Slots := Option Unit

def regs (x y : Word) : Slots → Word
  | none => x
  | some _ => y

def frame (i o x y : Word) : Store Slots Bool := ⟨i, regs x y, o⟩

theorem frame_eq (i o x : Word) : frame i o x [] = config x i o := by
  refine Store.ext rfl ?_ rfl
  funext j
  cases j <;> rfl

def edit (main aux : Edit Bool) : Code Slots Bool :=
  Code.atom fun _ => { work := fun j => j.elim main (fun _ => aux) }

theorem edit_runs (i o x y : Word) (main aux : Edit Bool) :
    (edit main aux).Within (frame i o x y) 1 (frame i o (main.act x) (aux.act y)) := by
  let f : View Slots Bool → Effect Slots Bool :=
    fun _ => { work := fun j => j.elim main (fun _ => aux) }
  have hs : (frame i o x y).act (f (frame i o x y).view) = frame i o (main.act x) (aux.act y) := by
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j <;> rfl
  rw [← hs]
  exact (Code.Runs.atom f _).within

def push : Word → Code Slots Bool
  | [] => Code.skip
  | b :: w => (edit .keep (.push b)).seq (push w)

theorem push_runs (i o x y w : Word) :
    (push w).Within (frame i o x y) (w.length + 1) (frame i o x (w.reverse ++ y)) := by
  induction w generalizing y with
  | nil => exact (Code.Runs.skip _).within
  | cons b w ih =>
    simp only [push, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ((edit_runs i o x y .keep (.push b)).seq (ih (b :: y))).mono (by omega)

def back : Code Slots Bool :=
  Code.transfer (fun v => v.top (some ())) fun b => {
    work := fun j => j.elim (.push b) (fun _ => .pop) }

theorem back_runs (i o w : Word) :
    back.Within (frame i o [] w.reverse) (w.length * 2 + 1) (frame i o w []) := by
  have h : back.Within (frame i o [] w.reverse) (w.reverse.length * 2 + 1)
      (frame i o (w.reverse.reverse ++ []) []) := by
    refine Code.transfer_runs _ _ (frame i o) (fun _ _ => rfl) ?_ [] w.reverse
    intro l b r
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j <;> rfl
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using h

def produce (f : Bool → Word) : Code Slots Bool :=
  Code.whileSome (fun v => v.top none) fun b => (edit .pop .keep).seq (push (f b))

theorem produce_runs (i o x : Word) (f : Bool → Word) (n : ℕ) (hn : ∀ b, (f b).length ≤ n) :
    (produce f).Within (frame i o x []) (x.length * (n + 3) + 1)
      (frame i o [] (x.flatMap f).reverse) := by
  let state := fun (l r : Word) => frame i o r (l.reverse.flatMap f).reverse
  have h : (produce f).Within (state [] x) (x.length * (n + 2 + 1) + 1)
      (state (x.reverse ++ []) []) := by
    refine Code.scan _ _ state (n + 2) (fun _ => rfl) ?_ [] x
    intro l b r
    refine ⟨b, rfl, ?_⟩
    simp only [state, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.reverse_append]
    have hl := hn b
    exact ((edit_runs i o (b :: r) (l.reverse.flatMap f).reverse .pop .keep).seq
      (push_runs i o r (l.reverse.flatMap f).reverse (f b))).mono (by omega)
  simp only [state, List.reverse_nil, List.flatMap_nil, List.append_nil, List.reverse_reverse] at h
  exact h

end Device.Duo

namespace Device
open Duo

def mapChunks (f : Bool → Word) : Device :=
  ⟨Unit, inferInstance, (produce f).seq back⟩

theorem length_chunks (x : Word) (f : Bool → Word) (n : ℕ) (hn : ∀ b, (f b).length ≤ n) :
    (x.flatMap f).length ≤ x.length * n := by
  induction x with
  | nil => exact Nat.zero_le _
  | cons b x ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (hn b)

theorem carries_chunks (x : Word) (f : Bool → Word) (n : ℕ) (hn : ∀ b, (f b).length ≤ n) :
    (mapChunks f).Carries x (x.flatMap f) (x.length * (n + 3) + x.length * n * 2 + 2) := by
  intro i o
  have h := (produce_runs i o x f n hn).seq (back_runs i o (x.flatMap f))
  rw [frame_eq, frame_eq] at h
  exact h.mono (by have := length_chunks x f n hn; omega)

end Device

namespace Can
variable {x y : X → Word}

theorem flatMap (h : Can x y) (f : Bool → Word) : Can x (fun i => (y i).flatMap f) := by
  let n := (f false).length + (f true).length
  have hn : ∀ b, (f b).length ≤ n := by
    intro b
    cases b <;> unfold n <;> omega
  apply h.trans
  exact ⟨Device.mapChunks f,
    Bound.size * (Bound.const n + 3) + Bound.size * Bound.const n * 2 + 2,
    fun i => Device.carries_chunks (y i) f n hn⟩

theorem map (h : Can x y) (f : Bool → Bool) : Can x (fun i => (y i).map f) := by
  apply (h.flatMap (fun b => [f b])).congr
  intro i
  induction y i <;> simp [*]

end Can
end Planar.Stack
end

-- Planar.MachineAppend
section
/-!
# Running two computations on the same word

The first two scans duplicate the argument. Each subroutine works in its
own region. Two final scans prepend the first result to the second result.
Each of these scans is linear and all temporary stacks are cleared.
-/

namespace Planar.Stack
namespace Device
namespace Fork

variable {ι κ : Type}

def addr (second : Bool) (j : ι ↪ κ) : Option ι ↪ Slots κ where
  toFun := fun
    | none => if second then some none else none
    | some a => some (some (some (j a)))
  inj' := by
    intro l r e
    cases l <;> cases r <;> cases second <;> simp [j.injective.eq_iff] at e ⊢
    all_goals exact e

theorem frame_eq (i o x : Word) :
    frame (ι := ι) i o x [] [] = config x i o := by
  refine Store.ext rfl ?_ rfl
  funext j
  rcases j with _ | (_ | (_ | j)) <;> rfl

theorem call_second {a : Device} {x y : Word} {n : ℕ} (h : a.Carries x y n)
    (j : a.Aux ↪ κ) (i o z : Word) :
    (a.code.embed (addr true j)).Within (frame i o z x []) n (frame i o z y []) := by
  apply h.call (addr true j) _ _ i o
  · intro l
    cases l <;> rfl
  · intro l
    cases l <;> rfl
  · intro k hk
    rcases k with _ | (_ | (_ | k))
    · rfl
    · exact (hk ⟨none, rfl⟩).elim
    · rfl
    · rfl

theorem call_main {a : Device} {x y : Word} {n : ℕ} (h : a.Carries x y n)
    (j : a.Aux ↪ κ) (i o z : Word) :
    (a.code.embed (addr false j)).Within (frame i o x z []) n (frame i o y z []) := by
  apply h.call (addr false j) _ _ i o
  · intro l
    cases l <;> rfl
  · intro l
    cases l <;> rfl
  · intro k hk
    rcases k with _ | (_ | (_ | k))
    · exact (hk ⟨none, rfl⟩).elim
    · rfl
    · rfl
    · rfl

end Fork
open Fork

noncomputable def fork (a b : Device) : Device where
  Aux := Option (Option (a.Aux ⊕ b.Aux))
  finite := by
    let _ := Fintype.ofFinite a.Aux
    let _ := Fintype.ofFinite b.Aux
    infer_instance
  code :=
    ((((takeMain.seq (restore true)).seq (a.code.embed (addr true (leftPort _ _)))).seq
      (b.code.embed (addr false (rightPort _ _)))).seq takeSecond).seq (restore false)

theorem Carries.fork {a b : Device} {x y z : Word} {n m : ℕ}
    (ha : a.Carries x y n) (hb : b.Carries x z m) :
    (a.fork b).Carries x (y ++ z) (x.length * 8 + n * 5 + m + 4) := by
  intro i o
  have h := (takeMain_runs (ι := a.Aux ⊕ b.Aux) i o x []).seq (duplicate_runs i o x)
  have h' := (h.seq (call_second ha (leftPort _ _) i o x)).seq
    (call_main hb (rightPort _ _) i o y)
  have h'' := (h'.seq (takeSecond_runs i o z y)).seq (restore_runs i o z y.reverse)
  rw [List.reverse_reverse, List.length_reverse, frame_eq, frame_eq] at h''
  exact h''.mono (by have := ha.length; omega)

end Device

theorem Can.append {X : Type} {x y z : X → Word} (h : Can x y) (h' : Can x z) :
    Can x (fun i => y i ++ z i) := by
  obtain ⟨a, p, ha⟩ := h
  obtain ⟨b, q, hb⟩ := h'
  exact ⟨a.fork b, Bound.size * 8 + p * 5 + q + 4, fun i => (ha i).fork (hb i)⟩

end Planar.Stack
end

-- Planar.MachineLoop
section
/-!
# Bounded iteration on encoded states

The body returns a one-bit continuation flag before its result. The driver
has no supplied iteration count or size bound. Both bounds occur only in
the proof that one polynomial suffices across the input family.
-/

namespace Planar.Stack
variable {X ι : Type}

namespace Device

def pop : Code (Option ι) Bool :=
  Code.atom fun _ => { work := fun j => j.elim .pop (fun _ => .keep) }

theorem pop_runs (x : Word) (b : Bool) (i o : Word) :
    (pop (ι := ι)).Within (config (b :: x) i o) 1 (config x i o) := by
  let f : View (Option ι) Bool → Effect (Option ι) Bool :=
    fun _ => { work := fun j => j.elim .pop (fun _ => .keep) }
  have hs : (config (ι := ι) (b :: x) i o).act (f (config (b :: x) i o).view) =
      config x i o := by
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j <;> rfl
  rw [← hs]
  exact (Code.Runs.atom f _).within

def continueIf (v : View (Option ι) Bool) : Option Unit :=
  if v.top none = some true then some () else none

def driver (d : Device) : Code (Option d.Aux) Bool :=
  Code.whileSome continueIf fun _ => pop.seq d.code

def loop (d : Device) : Device :=
  ⟨d.Aux, d.finite, d.driver.seq pop⟩

theorem driver_step {d : Device} {x y z : Word} {n m : ℕ} (i o : Word)
    (h : d.Carries x y n) (hr : d.driver.Within (config y i o) m (config z i o)) :
    d.driver.Within (config (true :: x) i o) (1 + n + m + 1) (config z i o) := by
  exact Code.Within.loop (i := ()) rfl ((pop_runs x true i o).seq (h i o)) hr

theorem driver_runs (d : Device) (s : ℕ → Word) (y : Word) (k n : ℕ)
    (h : ∀ t ≤ k, d.Carries (s t) (if t < k then true :: s (t + 1) else false :: y) n)
    (i o : Word) :
    d.driver.Within (config (true :: s 0) i o) ((k + 1) * (n + 2) + 1)
      (config (false :: y) i o) := by
  induction k generalizing s with
  | zero =>
    have h₀ : d.Carries (s 0) (false :: y) n := h 0 le_rfl
    have hend : d.driver.Within (config (false :: y) i o) 1 (config (false :: y) i o) :=
      (Code.Runs.stop _ rfl).within
    exact (driver_step i o h₀ hend).mono (by omega)
  | succ k ih =>
    have h₀ : d.Carries (s 0) (true :: s 1) n := h 0 (Nat.zero_le _)
    have h' := ih (fun j => s (j + 1)) (by
      intro t ht
      simpa only [Nat.succ_lt_succ_iff] using h (t + 1) (Nat.succ_le_succ ht))
    exact (driver_step i o h₀ h').mono (by rw [Nat.succ_mul (k + 1)]; omega)

theorem carries_loop (d : Device) (s : ℕ → Word) (y : Word) (k n : ℕ)
    (h : ∀ t ≤ k, d.Carries (s t) (if t < k then true :: s (t + 1) else false :: y) n) :
    d.loop.Carries (true :: s 0) y ((k + 1) * (n + 2) + 2) :=
  fun i o => (driver_runs d s y k n h i o).seq (pop_runs y false i o)

end Device

/-- The permitted states at which a loop body is invoked. -/
structure Round (k : X → ℕ) where
  arg : X
  time : ℕ
  valid : time ≤ k arg

namespace Can
open Planar.Stack.Bound
variable {x y : X → Word}

/-- A uniform body, a polynomial bound on the number of iterations, and a
polynomial bound on each intermediate word suffice. In particular the bound
is not composed with itself once per iteration. -/
theorem loop (s : X → ℕ → Word) (k : X → ℕ)
    (start : Can x (fun i => s i 0))
    (step : Can (fun r : Round k => s r.arg r.time)
      (fun r => if r.time < k r.arg then true :: s r.arg (r.time + 1) else false :: y r.arg))
    (steps : ∃ p : Bound, ∀ i, k i ≤ p (x i).length)
    (space : ∃ p : Bound, ∀ i t, t ≤ k i → (s i t).length ≤ p (x i).length) :
    Can x y := by
  obtain ⟨a, p, ha⟩ := start.cons true
  obtain ⟨b, q, hb⟩ := step
  obtain ⟨m, hm⟩ := steps
  obtain ⟨l, hl⟩ := space
  refine ⟨a.seq b.loop, p + ((m + 1) * (q.comp l + 2) + 2), ?_⟩
  intro i
  have head : ∀ t ≤ k i, b.Carries (s i t)
      (if t < k i then true :: s i (t + 1) else false :: y i) (q (l (x i).length)) :=
    fun t ht => (hb ⟨i, t, ht⟩).mono (q.mono (hl i t ht))
  have hr := b.carries_loop (s i) (y i) (k i) _ head
  apply ((ha i).seq hr).mono
  simp only [eval_add, eval_num, eval_mul, eval_comp]
  exact Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hm i))) _) _

end Can
end Planar.Stack
end

-- Planar.MachinePair
section
/-!
# Pairs of words

The first component is escaped by writing a one before each bit.
A single zero then separates it from the second component. This gives
constant overhead per bit of the first component and leaves the suffix
unchanged, in particular when representing a list by repeated pairing.
-/

namespace Planar.Stack
variable {X : Type}

def pair (x y : Word) : Word := x.flatMap (fun b => [true, b]) ++ false :: y

@[simp] theorem pair_nil (y : Word) : pair [] y = false :: y := rfl
@[simp] theorem pair_cons (b : Bool) (x y : Word) :
    pair (b :: x) y = true :: b :: pair x y := rfl

@[simp] theorem length_pair (x y : Word) :
    (pair x y).length = 2 * x.length + y.length + 1 := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [pair_cons, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem pair_injective {a b c d : Word} (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons x a ih =>
    cases c with
    | nil => simp at h
    | cons y c =>
      simp only [pair_cons, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

namespace Device.Duo

def readBit (save : Bool) : Code Slots Bool :=
  Code.atom fun v => { work := fun
    | none => .pop
    | some _ => if save then .push ((v.top none).getD false) else .keep }

theorem readBit_runs (i o x y : Word) (b save : Bool) :
    (readBit save).Within (frame i o (b :: x) y) 1 (frame i o x (if save then b :: y else y)) := by
  let f : View Slots Bool → Effect Slots Bool := fun v => { work := fun
    | none => .pop
    | some _ => if save then .push ((v.top none).getD false) else .keep }
  have hs : (frame i o (b :: x) y).act (f (frame i o (b :: x) y).view) =
      frame i o x (if save then b :: y else y) := by
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j <;> cases save <;> rfl
  rw [← hs]
  exact (Code.Runs.atom f _).within

def unpack (save : Bool) : Code Slots Bool :=
  Code.whileSome continueIf fun _ => (edit .pop .keep).seq (readBit save)

theorem unpack_runs (i o x y : Word) (save : Bool) :
    (unpack save).Within (frame i o (pair x y) []) (x.length * 3 + 1)
      (frame i o (false :: y) (if save then x.reverse else [])) := by
  let state := fun l r => frame i o (pair r y) (if save then l else [])
  have h : (unpack save).Within (state [] x) (x.length * 3 + 1)
      (state (x.reverse ++ []) []) := by
    refine Code.scan _ _ state 2 (fun _ => rfl) ?_ [] x
    intro l b r
    refine ⟨(), rfl, ?_⟩
    cases save
    · exact (edit_runs i o (pair (b :: r) y) [] .pop .keep).seq
        (readBit_runs i o (pair r y) [] b false)
    · exact (edit_runs i o (pair (b :: r) y) l .pop .keep).seq
        (readBit_runs i o (pair r y) l b true)
  simpa only [state, ite_self, List.append_nil, pair_nil] using h

def discard : Code Slots Bool :=
  Code.transfer (fun v => v.top none) (fun _ => { work := fun j => j.elim .pop (fun _ => .keep) })

theorem discard_runs (i o x y : Word) :
    discard.Within (frame i o x y) (x.length * 2 + 1) (frame i o [] y) := by
  refine Code.transfer_runs _ _ (fun _ r => frame i o r y) (fun _ _ => rfl) ?_ [] x
  intro l b r
  refine Store.ext rfl ?_ (List.append_nil _)
  funext j
  cases j <;> rfl

end Device.Duo

namespace Device
open Duo

def fst : Device :=
  ⟨Unit, inferInstance, ((unpack true).seq discard).seq back⟩

def snd : Device :=
  ⟨Unit, inferInstance, (unpack false).seq (Duo.edit .pop .keep)⟩

theorem carries_fst (x y : Word) : fst.Carries (pair x y) x ((pair x y).length * 3 + 2) := by
  intro i o
  have h := ((unpack_runs i o x y true).seq (discard_runs i o (false :: y) x.reverse)).seq
    (back_runs i o x)
  rw [frame_eq, frame_eq] at h
  exact h.mono (by rw [length_pair, List.length_cons]; omega)

theorem carries_snd (x y : Word) : snd.Carries (pair x y) y ((pair x y).length * 2) := by
  intro i o
  have h := (unpack_runs i o x y false).seq (edit_runs i o (false :: y) [] .pop .keep)
  change (snd.code).Within (frame i o (pair x y) []) (x.length * 3 + 1 + 1) (frame i o y []) at h
  rw [frame_eq, frame_eq] at h
  exact h.mono (by rw [length_pair]; omega)

end Device

namespace Can
variable {x y z : X → Word}

theorem pair (hy : Can x y) (hz : Can x z) : Can x (fun i => Stack.pair (y i) (z i)) :=
  (hy.flatMap (fun b => [true, b])).append (hz.cons false)

theorem fst (h : Can x (fun i => Stack.pair (y i) (z i))) : Can x y :=
  h.trans ⟨Device.fst, Bound.size * 3 + 2, fun i => Device.carries_fst (y i) (z i)⟩

theorem snd (h : Can x (fun i => Stack.pair (y i) (z i))) : Can x z :=
  h.trans ⟨Device.snd, Bound.size * 2, fun i => Device.carries_snd (y i) (z i)⟩

end Can
end Planar.Stack
end

-- Planar.MachineTimer
section
/-!
# Unary arithmetic and polynomial fuel

The counter in multiplication advances by deleting one bit. The other
operand and a partial result are retained in a pair of words. The proof
bounds the length of every state by a single polynomial.
-/

namespace Planar.Stack
variable {X : Type}

/-- Unary natural numbers, with zero represented by the empty stack. -/
def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

theorem unary_add (a b : ℕ) : unary (a + b) = unary a ++ unary b := List.replicate_add _ _ _

theorem unary_tail (n : ℕ) : (unary n).tail = unary (n - 1) := by
  cases n <;> simp [unary, List.replicate_succ]

theorem unary_nonempty (n : ℕ) : (unary n).head?.isSome = decide (0 < n) := by
  cases n <;> simp [unary, List.replicate_succ]

namespace Can
open Planar.Stack.Bound
variable {x y z : X → Word} {flag : X → Bool} {a b : X → ℕ}

theorem test (h : Can x y) (f : Option Bool → Bool) :
    Can x (fun i => [f (y i).head?]) := by
  apply h.trans
  apply byHead f
  · exact (const _ [true]).congr fun i => by rw [i.property]
  · exact (const _ [false]).congr fun i => by rw [i.property]

/-- Evaluate a test, retain the input, and run just the selected branch.
The two branch programs need only be correct on their respective promises. -/
theorem branch (h : Can x (fun i => [flag i]))
    (ht : Can (fun i : {i // flag i = true} => x i) (fun i => y i))
    (hf : Can (fun i : {i // flag i = false} => x i) (fun i => y i)) : Can x y := by
  apply (h.append (refl x)).trans
  apply byHead (fun b => b.getD false)
  · exact (refl (fun i : {i // flag i = true} => flag i :: x i)).tail.trans ht
  · exact (refl (fun i : {i // flag i = false} => flag i :: x i)).tail.trans hf

theorem ite (h : Can x (fun i => [flag i])) (ht : Can x y) (hf : Can x z) :
    Can x (fun i => if flag i then y i else z i) := by
  apply h.branch
  · exact (ht.reindex Subtype.val).congr fun i => by rw [if_pos i.property]
  · exact (hf.reindex Subtype.val).congr fun i => by rw [if_neg (by simp [i.property])]

theorem unary_length (h : Can x y) : Can x (fun i => unary (y i).length) := by
  apply (h.map fun _ => true).congr
  intro i
  induction y i <;> simp [unary, List.replicate_succ, *]

theorem unary_bound (h : Can x (fun i => unary (a i))) :
    ∃ p : Bound, ∀ i, a i ≤ p (x i).length := by
  simpa only [length_unary] using h.length

theorem unary_add (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => unary (a i + b i)) :=
  (ha.append hb).congr (fun _ => (Stack.unary_add _ _).symm)

end Can

private def multState (a b : X → ℕ) (i : X) (t : ℕ) : Word :=
  pair (unary (a i - t)) (pair (unary (b i)) (unary (t * b i)))

private theorem multStep (a b : X → ℕ) :
    Can (fun r : Round a => multState a b r.arg r.time)
      (fun r => if r.time < a r.arg then true :: multState a b r.arg (r.time + 1)
        else false :: unary (a r.arg * b r.arg)) := by
  let src := fun r : Round a => multState a b r.arg r.time
  have ha : Can src (fun r => unary (a r.arg - r.time)) :=
    (Can.refl (fun r : Round a =>
      pair (unary (a r.arg - r.time)) (pair (unary (b r.arg)) (unary (r.time * b r.arg))))).fst
  have hz : Can src (fun r => pair (unary (b r.arg)) (unary (r.time * b r.arg))) :=
    (Can.refl (fun r : Round a =>
      pair (unary (a r.arg - r.time)) (pair (unary (b r.arg)) (unary (r.time * b r.arg))))).snd
  have hb := hz.fst
  have hc := hz.snd
  have hnext := (ha.tail.pair (hb.pair (hc.unary_add hb))).cons true
  apply ((ha.test Option.isSome).ite hnext (hc.cons false)).congr
  intro r
  simp only [unary_nonempty, decide_eq_true_eq, Nat.sub_pos_iff_lt, unary_tail, Nat.sub_sub,
    multState, Nat.succ_mul]
  split
  · rfl
  · have eq : r.time = a r.arg := Nat.le_antisymm r.valid (by omega)
    rw [eq]

namespace Can
open Planar.Stack.Bound
variable {x : X → Word} {a b : X → ℕ}

theorem unary_mul (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => unary (a i * b i)) := by
  have hs : Can x (fun i => multState a b i 0) := by
    simpa only [multState, Nat.sub_zero, Nat.zero_mul] using ha.pair (hb.pair (const x (unary 0)))
  refine loop (multState a b) a hs (multStep a b) ha.unary_bound ?_
  obtain ⟨p, hp⟩ := ha.unary_bound
  obtain ⟨q, hq⟩ := hb.unary_bound
  refine ⟨2 * p + 2 * q + p * q + 2, ?_⟩
  intro i t ht
  simp only [multState, length_pair, length_unary, eval_add, eval_mul, eval_num]
  have hm := Nat.mul_le_mul (ht.trans (hp i)) (hq i)
  have := hp i
  have := hq i
  omega

/-- Produce one unit of fuel per allowed source step on arbitrary words. -/
theorem timer (p : Bound) (x : X → Word) : Can x (fun i => unary (p (x i).length)) := by
  induction p with
  | const k => exact Can.const x (unary k)
  | size => exact (refl x).unary_length
  | add p q hp hq => exact hp.unary_add hq
  | mul p q hp hq => exact hp.unary_mul hq

end Can
end Planar.Stack
end

-- Planar.MachineIter
section
/-!
# Two bounded loop rules

`Can.descend` uses a decreasing natural rank and a nonincreasing space
potential. The stop test is computed by the body. `Can.repeatN` supplies
a unary counter to a routine, so the body only sees the current state.
-/

namespace Planar.Stack
variable {X : Type}

private theorem firstStop (go : X → Bool) (next : X → X) (rank : X → ℕ)
    (dec : ∀ i, go i = true → rank (next i) < rank i) (i : X) :
    ∃ k, k ≤ rank i ∧ ∀ t ≤ k, go (next^[t] i) = true ↔ t < k := by
  induction i using WellFounded.induction (measure rank).wf with
  | h i ih =>
    cases hg : go i with
    | false =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      intro t ht
      obtain rfl := Nat.eq_zero_of_le_zero ht
      simp [hg]
    | true =>
      obtain ⟨k, hk, hstop⟩ := ih (next i) (dec i hg)
      refine ⟨k + 1, Nat.le_trans (Nat.succ_le_succ hk) (dec i hg), ?_⟩
      intro t ht
      cases t with
      | zero => simp [hg]
      | succ t =>
        rw [Function.iterate_succ_apply, Nat.succ_lt_succ_iff]
        exact hstop t (Nat.le_of_succ_le_succ ht)

/-- A time at which the state transition is executed. -/
structure Tick (k : X → ℕ) where
  arg : X
  time : ℕ
  valid : time < k arg

namespace Can
open Planar.Stack.Bound
variable {x y : X → Word}

theorem descend (go : X → Bool) (next : X → X) (rank weight : X → ℕ)
    (step : Can x (fun i => if go i then true :: x (next i) else false :: y i))
    (dec : ∀ i, go i = true → rank (next i) < rank i)
    (safe : ∀ i, go i = true → weight (next i) ≤ weight i)
    (out : ∀ i, go i = true → y (next i) = y i)
    (size : ∀ i, (x i).length ≤ weight i)
    (bound : ∃ p : Bound, ∀ i, rank i + weight i ≤ p (x i).length) : Can x y := by
  obtain ⟨p, hp⟩ := bound
  choose k hk hstop using firstStop go next rank dec
  have inv (i : X) (t : ℕ) (ht : t ≤ k i) :
      y (next^[t] i) = y i ∧ weight (next^[t] i) ≤ weight i := by
    induction t with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ t ih =>
      have h := (hstop i t (by omega)).2 ht
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact ⟨(out _ h).trans h₁, (safe _ h).trans h₂⟩
  refine loop (fun i t => x (next^[t] i)) k (refl x) ?_ ⟨p, ?_⟩ ⟨p, ?_⟩
  · apply (step.reindex fun r : Round k => next^[r.time] r.arg).congr
    intro r
    simp only [hstop _ _ r.valid, (inv _ _ r.valid).1, Function.iterate_succ_apply']
  · exact fun i => (hk i).trans ((Nat.le_add_right _ _).trans (hp i))
  · exact fun i t ht =>
      (size _).trans ((inv i t ht).2.trans ((Nat.le_add_left _ _).trans (hp i)))

private theorem repeat_step (k : X → ℕ) (s : X → ℕ → Word)
    (step : Can (fun r : Tick k => s r.arg r.time) (fun r => s r.arg (r.time + 1))) :
    Can (fun r : Round k => Stack.pair (unary (k r.arg - r.time)) (s r.arg r.time))
      (fun r => if r.time < k r.arg then
        true :: Stack.pair (unary (k r.arg - (r.time + 1))) (s r.arg (r.time + 1))
        else false :: s r.arg (k r.arg)) := by
  let src := fun r : Round k => Stack.pair (unary (k r.arg - r.time)) (s r.arg r.time)
  have h := refl src
  have hl : Can src (fun r => unary (k r.arg - r.time)) := h.fst
  have hr : Can src (fun r => s r.arg r.time) := h.snd
  have hg : Can src (fun r => [decide (r.time < k r.arg)]) :=
    (hl.test Option.isSome).congr (by intro r; simp [unary_nonempty])
  apply hg.branch
  · let arg := {r : Round k // decide (r.time < k r.arg) = true}
    let toTick : arg → Tick k := fun r => ⟨r.val.arg, r.val.time, of_decide_eq_true r.property⟩
    have h' := (hr.reindex (fun r : arg => r.val)).trans (step.reindex toTick)
    apply (((hl.reindex (fun r : arg => r.val)).tail.pair h').cons true).congr
    intro r
    rw [if_pos (of_decide_eq_true r.property), unary_tail, Nat.sub_sub]
  · apply ((hr.reindex Subtype.val).cons false).congr
    intro r
    have hlt : ¬ r.val.time < k r.val.arg := of_decide_eq_false r.property
    rw [if_neg hlt, Nat.le_antisymm r.val.valid (Nat.le_of_not_gt hlt)]

theorem repeatN (k : X → ℕ) (s : X → ℕ → Word) (count : Can x (fun i => unary (k i)))
    (start : Can x (fun i => s i 0))
    (step : Can (fun r : Tick k => s r.arg r.time) (fun r => s r.arg (r.time + 1)))
    (space : ∃ p : Bound, ∀ i t, t ≤ k i → (s i t).length ≤ p (x i).length) :
    Can x (fun i => s i (k i)) := by
  refine loop (fun i t => Stack.pair (unary (k i - t)) (s i t)) k (count.pair start)
    (repeat_step k s step) count.unary_bound ?_
  obtain ⟨p, hp⟩ := space
  obtain ⟨q, hq⟩ := count.unary_bound
  refine ⟨2 * q + p + 1, ?_⟩
  intro i t ht
  simp only [length_pair, length_unary, eval_add, eval_num, eval_mul]
  have := hp i t ht
  have := hq i
  omega

end Can
end Planar.Stack
end

-- Planar.MachineTimeout
section
/-!
# A deadline enforced by the transition table

The extra stack holds one bit per remaining transition. On an empty
stack an active program takes one final transition directly to halt.
This also bounds programs which do not halt at all on malformed input.
-/

namespace Planar.Stack
variable {Q ι : Type}

def Store.withFuel (s : Store ι Bool) (fuel : Word) : Store (Option ι) Bool where
  input := s.input
  work := fun j => j.elim fuel s.work
  output := s.output

def View.withoutFuel (v : View (Option ι) Bool) : View ι Bool :=
  ⟨v.input, fun j => v.top (some j)⟩

def Effect.tick (a : Effect ι Bool) : Effect (Option ι) Bool where
  consume := a.consume
  work := fun j => j.elim .pop a.work
  emit := a.emit

theorem Store.act_tick (s : Store ι Bool) (b : Bool) (fuel : Word) (a : Effect ι Bool) :
    (s.withFuel (b :: fuel)).act a.tick = (s.act a).withFuel fuel := by
  refine Store.ext rfl ?_ rfl
  funext j
  cases j <;> rfl

namespace Program

def timeout (p : Program Q ι Bool) : Program Q (Option ι) Bool where
  start := p.start
  table := fun q v =>
    match v.top none with
    | none => (none, {})
    | some _ =>
      let a := p.table q v.withoutFuel
      (a.1, a.2.tick)

private theorem tick_table (p : Program Q ι Bool) (q : Q) (s : Store ι Bool)
    (b : Bool) (fuel : Word) :
    p.timeout.table q (s.withFuel (b :: fuel)).view =
      ((p.table q s.view).1, (p.table q s.view).2.tick) := rfl

/-- Adequately funded runs preserve every step, even the final storage edit. -/
theorem Trace.timeout {p : Program Q ι Bool} {q : Option Q} {s t : Store ι Bool} {n : ℕ}
    (h : p.Trace q s n t) (fuel : Word) (enough : n ≤ fuel.length) :
    p.timeout.Trace q (s.withFuel fuel) n (t.withFuel (fuel.drop n)) := by
  induction h generalizing fuel with
  | done => exact Trace.done _
  | step h ih =>
    cases fuel with
    | nil => simp at enough
    | cons b fuel =>
      apply Trace.step
      rw [tick_table, Store.act_tick]
      exact ih fuel (Nat.le_of_succ_le_succ enough)

/-- A bound for arbitrary programs and initial stores, with no hypothesis of termination. -/
theorem timeout_total (p : Program Q ι Bool) (q : Option Q) (s : Store ι Bool) (fuel : Word) :
    ∃ n t, n ≤ fuel.length + 1 ∧ p.timeout.Trace q (s.withFuel fuel) n t := by
  induction fuel generalizing q s with
  | nil =>
    cases q with
    | none => exact ⟨0, _, Nat.zero_le _, Trace.done _⟩
    | some q => exact ⟨1, _, le_rfl, Trace.step (Trace.done _)⟩
  | cons b fuel ih =>
    cases q with
    | none => exact ⟨0, _, Nat.zero_le _, Trace.done _⟩
    | some q =>
      obtain ⟨n, t, hn, h⟩ := ih (p.table q s.view).1 (s.act (p.table q s.view).2)
      refine ⟨n + 1, t, Nat.succ_le_succ hn, Trace.step ?_⟩
      rw [tick_table, Store.act_tick]
      exact h

end Program

namespace Code
variable {c : Code ι Bool} {s t : Store ι Bool} {n : ℕ}

def timeout (c : Code ι Bool) : Code (Option ι) Bool :=
  ⟨c.Label, c.finite, c.program.timeout⟩

theorem Within.timeout (h : c.Within s n t) (fuel : Word) (enough : n ≤ fuel.length) :
    ∃ rest, c.timeout.Within (s.withFuel fuel) n (t.withFuel rest) := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨_, k, hk, Program.Trace.timeout hr fuel (hk.trans enough)⟩

theorem timeout_total (c : Code ι Bool) (s : Store ι Bool) (fuel : Word) :
    ∃ t, c.timeout.Within (s.withFuel fuel) (fuel.length + 1) t := by
  obtain ⟨n, t, hn, h⟩ := c.program.timeout_total (some c.program.start) s fuel
  exact ⟨t, n, hn, h⟩

theorem Within.length (h : c.Within s n t) (j : ι) :
    (t.work j).length ≤ (s.work j).length + n := by
  obtain ⟨k, hk, hr⟩ := h
  exact (Program.Trace.length hr j).trans (Nat.add_le_add_left hk _)

end Code
end Planar.Stack
end

-- Planar.MachineTotal
section
/-!
# From a promise computation to an all-input machine

A preparation pass copies the input to two stacks. The timer computes
a unary deadline on the second copy. The actual program is run on the
first, with a forced halt if the deadline expires. Finally a pass over
the distinguished stack writes the result at output position zero.
-/

namespace Planar.Stack
namespace Device
namespace TapePorts
open Fork
variable {ι κ : Type}

def read : Code (Slots ι) Bool :=
  Code.transfer (fun v => v.input) fun b => {
    consume := true
    work := fun
      | some (some none) => .push b
      | _ => .keep }

theorem read_runs (x : Word) :
    (read (ι := ι)).Within (Store.initial x) (x.length * 2 + 1)
      (frame [] [] [] [] x.reverse) := by
  let state := fun l r => frame (ι := ι) r [] [] [] l
  have hs : state [] x = Store.initial x := by
    refine Store.ext rfl ?_ rfl
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  have h : read.Within (state [] x) (x.length * 2 + 1) (state (x.reverse ++ []) []) := by
    refine Code.transfer_runs _ _ state (fun _ _ => rfl) ?_ [] x
    intro l b r
    refine Store.ext rfl ?_ rfl
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  rw [hs, List.append_nil] at h
  exact h

def flush : Code (Option ι) Bool :=
  Code.transfer (fun v => v.top none) fun b => {
    work := fun j => j.elim .pop (fun _ => .keep)
    emit := some b }

theorem flush_runs (s : Store (Option ι) Bool) :
    ∃ t, flush.Within s ((s.work none).length * 2 + 1) t ∧
      t.output = s.output ++ s.work none := by
  let state := fun (l r : Word) =>
    (⟨s.input, fun j => j.elim r (fun k => s.work (some k)), s.output ++ l.reverse⟩ :
      Store (Option ι) Bool)
  have hs : state [] (s.work none) = s := by
    refine Store.ext rfl ?_ (List.append_nil _)
    funext j
    cases j <;> rfl
  refine ⟨state ((s.work none).reverse ++ []) [], ?_, ?_⟩
  · have h : flush.Within (state [] (s.work none)) ((s.work none).length * 2 + 1)
        (state ((s.work none).reverse ++ []) []) := by
      refine Code.transfer_runs _ _ state (fun _ _ => rfl) ?_ [] (s.work none)
      intro l b r
      refine Store.ext rfl ?_ ?_
      · funext j
        cases j <;> rfl
      · change s.output ++ l.reverse ++ [b] = s.output ++ (b :: l).reverse
        rw [List.reverse_cons, List.append_assoc]
    rw [hs] at h
    exact h
  · simp only [state, List.append_nil, List.reverse_reverse]

/-- The extra slot used for the deadline is the second argument. -/
def clockPort (j : ι ↪ κ) : Option (Option ι) ↪ Slots κ where
  toFun := fun
    | none => some none
    | some none => none
    | some (some a) => some (some (some (j a)))
  inj' := by
    intro x y h
    rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y) <;>
      simp [j.injective.eq_iff] at h ⊢
    exact h

theorem fueled_frame (j : ι ↪ κ) (x fuel : Word) :
    ((config x [] []).withFuel fuel).embed (clockPort j) (fun _ => []) = frame [] [] x fuel [] := by
  refine Store.ext rfl ?_ rfl
  funext k
  by_cases hk : ∃ l, clockPort j l = k
  · obtain ⟨l, rfl⟩ := hk
    simp only [Store.embed, (clockPort j).injective.extend_apply]
    rcases l with _ | (_ | l) <;> rfl
  · simp only [Store.embed, Function.extend_apply' _ _ _ hk]
    rcases k with _ | (_ | (_ | k))
    · exact (hk ⟨some none, rfl⟩).elim
    · exact (hk ⟨none, rfl⟩).elim
    · rfl
    · rfl

theorem budget_total (d : Device) (j : d.Aux ↪ κ) (x fuel : Word) :
    ∃ t, (d.code.timeout.embed (clockPort j)).Within
      (frame [] [] x fuel []) (fuel.length + 1) t := by
  obtain ⟨t, h⟩ := d.code.timeout_total (config x [] []) fuel
  have hr := h.embed (clockPort j) (fun _ => [])
  rw [fueled_frame] at hr
  exact ⟨_, hr⟩

theorem budget_ok {d : Device} (j : d.Aux ↪ κ) {x y : Word} {n : ℕ}
    (h : d.Carries x y n) :
    ∃ rest, (d.code.timeout.embed (clockPort j)).Within
      (frame [] [] x (unary n) []) n (frame [] [] y rest []) := by
  obtain ⟨rest, ht⟩ := (h [] []).timeout (unary n) (by rw [length_unary])
  have hr := ht.embed (clockPort j) (fun _ => [])
  rw [fueled_frame, fueled_frame] at hr
  exact ⟨rest, hr⟩

end TapePorts

open Fork

noncomputable def prepare (d timer : Device) : Code (Slots (d.Aux ⊕ timer.Aux)) Bool :=
  (TapePorts.read.seq (restore true)).seq (timer.code.embed (addr true (rightPort _ _)))

noncomputable def execute (d timer : Device) : Code (Slots (d.Aux ⊕ timer.Aux)) Bool :=
  ((d.prepare timer).seq (d.code.timeout.embed (TapePorts.clockPort (leftPort _ _)))).seq TapePorts.flush

def cost (n p q : ℕ) := n * 6 + p * 3 + q + 6

variable {d timer : Device} {x y : Word} {n m : ℕ}

theorem prepare_runs (d : Device) (ht : timer.Carries x (unary n) m) :
    (d.prepare timer).Within (Store.initial x) (x.length * 2 + 1 + (x.length * 2 + 1) + m)
      (frame [] [] x (unary n) []) :=
  ((TapePorts.read_runs x).seq (duplicate_runs [] [] x)).seq (call_second ht (rightPort _ _) [] [] x)

theorem execute_total (d : Device) (ht : timer.Carries x (unary n) m) :
    ∃ t, (d.execute timer).Within (Store.initial x) (cost x.length n m) t := by
  obtain ⟨s, hs⟩ := TapePorts.budget_total d (leftPort _ timer.Aux) x (unary n)
  obtain ⟨t, hflush, _⟩ := TapePorts.flush_runs s
  rw [length_unary] at hs
  have hlen : (s.work none).length ≤ x.length + (n + 1) := hs.length none
  exact ⟨t, (((prepare_runs d ht).seq hs).seq hflush).mono (by unfold cost; omega)⟩

theorem execute_ok (h : d.Carries x y n) (ht : timer.Carries x (unary n) m) :
    ∃ t, (d.execute timer).Within (Store.initial x) (cost x.length n m) t ∧ t.output = y := by
  obtain ⟨rest, hs⟩ := TapePorts.budget_ok (leftPort _ timer.Aux) h
  obtain ⟨t, hflush, hout⟩ := TapePorts.flush_runs (frame (ι := d.Aux ⊕ timer.Aux) [] [] y rest [])
  change TapePorts.flush.Within _ (y.length * 2 + 1) t at hflush
  exact ⟨t, (((prepare_runs d ht).seq hs).seq hflush).mono
    (by have := h.length; unfold cost; omega), hout⟩

end Device

open OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x y : X → Word}

/-- The compiled table is total in polynomial time, even if the original
program diverges off the promise. No decision procedure for the promise
is used anywhere in the construction. -/
theorem Can.compile (h : Can x y) :
    ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ z : Word, (M.atClock C k z).state = none) ∧
      ∀ i, Writes (M.atClock C k (x i)) (y i) := by
  obtain ⟨d, p, hd⟩ := h
  obtain ⟨timer, q, ht⟩ := Can.timer p (fun z : Word => z)
  let _ := Fintype.ofFinite d.Aux
  let _ := Fintype.ofFinite timer.Aux
  let c := d.execute timer
  obtain ⟨C, k, hC, hk, hcost⟩ := (Bound.size * 6 + p * 3 + q + 6).clock
  have hle (z : Word) :
      Device.cost z.length (p z.length) (q z.length) ≤ C * (z.length + 1) ^ k := hcost z.length
  refine ⟨c.program.compile, 2 * C, k, by omega, hk, ?_, ?_⟩
  · intro z
    obtain ⟨t, j, hj, hr⟩ := Device.execute_total d (ht z)
    exact (c.program.atClock (hj.trans (hle z)) hr.run).1
  · intro i
    obtain ⟨t, ⟨j, hj, hr⟩, hout⟩ := Device.execute_ok (hd i) (ht (x i))
    rw [← hout]
    exact (c.program.atClock (hj.trans (hle (x i))) hr.run).2

/-- Only graph encodings satisfying the promise have to be covered by
the high-level computation. Arbitrary malformed inputs are handled by the
timer, and no planarity test or graph decoder is required for totality. -/
theorem Can.target (h : Can x y)
    (cover : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
      ∃ (i : X) (w : ℤ), encode G = x i ∧ IsLeast (widths G) w ∧ y i = signedBinary w) :
    Planar.Target := by
  obtain ⟨M, C, k, hC, hk, halt, writes⟩ := h.compile
  refine ⟨M, C, k, hC, hk, halt, ?_⟩
  intro n G hG
  obtain ⟨i, w, hinput, hw, houtput⟩ := cover n G hG
  refine ⟨w, hw, ?_⟩
  rw [hinput, ← houtput]
  exact writes i

end Planar.Stack
end

-- Planar.MachineBinary
section
/-!
# Producing the signed binary output

A scan of a unary number obtains its parity and its quotient by two.
Repeated division records the remainders in reverse chronological order.
The cases of treewidth zero and the empty graph are both covered.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
variable {X : Type}

private def half (n : ℕ) := n.bodd :: unary n.div2

private theorem nextHalf (a : X → ℕ) :
    Can (fun i => half (a i)) (fun i => half (a i + 1)) := by
  have h := Can.refl (fun i => half (a i))
  have hg := h.test (fun b => b.getD false)
  apply (hg.ite ((h.tail.cons true).cons false) (h.tail.cons true)).congr
  intro i
  simp only [half, List.head?_cons, Option.getD_some, List.tail_cons, Nat.div2_succ, Nat.bodd_succ]
  rcases Bool.eq_false_or_eq_true (a i).bodd with h | h <;>
    simp [h, unary, List.replicate_succ]

namespace Can
variable {x : X → Word} {a : X → ℕ}

private theorem halfWord (h : Can x (fun i => unary (a i))) :
    Can x (fun i => half (a i)) := by
  refine repeatN a (fun _ t => half t) h (const x (half 0)) (nextHalf Tick.time) ?_
  obtain ⟨p, hp⟩ := h.unary_bound
  refine ⟨p + 1, ?_⟩
  intro i t ht
  simp only [half, List.length_cons, length_unary, Nat.div2_val, Bound.eval_add, Bound.eval_num]
  have := hp i
  omega

theorem div2 (h : Can x (fun i => unary (a i))) : Can x (fun i => unary (a i).div2) :=
  h.halfWord.tail

theorem bodd (h : Can x (fun i => unary (a i))) : Can x (fun i => [(a i).bodd]) :=
  h.halfWord.test (fun b => b.getD false)

end Can

private theorem bits_cons (n : ℕ) (hn : 0 < n) :
    n.bits = n.bodd :: n.div2.bits := by
  cases n using Nat.bitCasesOn with
  | bit b n =>
    rw [Nat.bodd_bit, Nat.div2_bit]
    apply Nat.bits_append_bit
    intro he
    subst n
    cases b
    · exact (Nat.not_lt_zero _ hn).elim
    · rfl

private def binSrc (a : ℕ × Word) := pair (unary a.1) a.2
private def binDst (a : ℕ × Word) := a.1.bits.reverse ++ a.2
private def binNext (a : ℕ × Word) := (a.1.div2, a.1.bodd :: a.2)

private theorem binaryAux : Can binSrc binDst := by
  have h := Can.refl (fun a : ℕ × Word => pair (unary a.1) a.2)
  have hg := h.fst.test Option.isSome
  have hn := (h.fst.div2.pair (h.fst.bodd.append h.snd)).cons true
  apply Can.descend (fun a => decide (0 < a.1)) binNext Prod.fst (fun a => (binSrc a).length)
  · apply (hg.ite hn (h.snd.cons false)).congr
    intro a
    simp only [unary_nonempty, decide_eq_true_eq]
    split
    · rfl
    · have hzero : a.1 = 0 := by omega
      simp [binDst, hzero]
  · intro a ha
    simp only [decide_eq_true_eq] at ha
    exact Nat.binaryRec_decreasing ha.ne'
  · intro a ha
    simp only [decide_eq_true_eq] at ha
    simp only [binSrc, binNext, length_pair, length_unary, List.length_cons, Nat.div2_val]
    omega
  · intro a ha
    simp only [decide_eq_true_eq] at ha
    simp only [binDst, binNext, bits_cons a.1 ha, List.reverse_cons, List.append_assoc,
      List.singleton_append]
  · exact fun _ => le_rfl
  · refine ⟨Bound.size * 2, fun a => ?_⟩
    simp only [binSrc, length_pair, length_unary, Bound.eval_mul, Bound.eval_num, Bound.eval_size]
    omega

namespace Can
variable {x : X → Word} {a : X → ℕ} {w : X → ℤ}

theorem binary (h : Can x (fun i => unary (a i))) :
    Can x (fun i => (a i).bits.reverse) := by
  apply (h.pair (const x [])).trans
  exact (binaryAux.reindex fun i : X => (a i, [])).congr (by intro i; simp [binDst])

theorem signed (hs : Can x (fun i => [decide (w i < 0)]))
    (hm : Can x (fun i => unary (w i).natAbs)) :
    Can x (fun i => signedBinary (w i)) := by
  apply (hs.append ((hm.test Option.isSome).ite hm.binary (const x [false]))).congr
  intro i
  simp only [signedBinary, List.singleton_append, unary_nonempty, decide_eq_true_eq]
  by_cases hw : w i = 0
  · simp [hw]
  · rw [if_pos (by omega), if_neg hw]

/-- Passing the maximum bag size as a unary word suffices for the target. -/
theorem signed_of_succ (hw : ∀ i, -1 ≤ w i)
    (h : Can x (fun i => unary (w i + 1).toNat)) : Can x (fun i => signedBinary (w i)) := by
  have hg := h.test Option.isSome
  apply signed
  · apply (hg.ite (const x [false]) (const x [true])).congr
    intro i
    simp only [unary_nonempty, decide_eq_true_eq]
    split
    · rw [decide_eq_false (by omega)]
    · rw [decide_eq_true (by omega)]
  · apply (hg.ite h.tail (const x (unary 1))).congr
    intro i
    have := hw i
    simp only [unary_nonempty, decide_eq_true_eq, unary_tail]
    split <;> congr 1 <;> omega

end Can
end Planar.Stack
end

-- Planar.Input
section
/-!
# Reading the graph code

The parser uses only list operations on the received word. The graph at
the end of the parser has decidable adjacency. Nothing in it depends on
a drawing or on the planarity promise.
-/

namespace Planar.Input
open OMA.S_b2_tcs_0771

variable {n : ℕ}

def header : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (header xs).map fun t => (t.1 + 1, t.2)

theorem header_ok (n : ℕ) (xs : List Bool) :
    header (List.replicate n true ++ false :: xs) = some (n, xs) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, header, ih]

theorem header_spec {xs ys : List Bool} (h : header xs = some (n, ys)) :
    xs = List.replicate n true ++ false :: ys := by
  induction xs generalizing n with
  | nil => simp [header] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [header] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      simp only [header] at h
      cases he : header xs with
      | none => simp [he] at h
      | some p =>
        rcases p with ⟨m, t⟩
        simp [he] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [List.replicate_succ, ih he]

def row (i : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

def positions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap row

theorem mem_row {i a b : Fin n} : (a,b) ∈ row i ↔ i = a ∧ i < b := by
  simp [row, List.mem_finRange, and_comm]

theorem mem_positions {i j : Fin n} : (i,j) ∈ positions n ↔ i < j := by
  simp [positions, List.mem_finRange, mem_row]

theorem nodup_positions (n : ℕ) : (positions n).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      ((List.nodup_finRange n).filter _)
  · apply (List.nodup_finRange n).imp
    intro i j h
    apply List.disjoint_left.mpr
    rintro ⟨a,b⟩ hi hj
    exact h ((mem_row.mp hi).1.trans (mem_row.mp hj).1.symm)

theorem length_positions_le (n : ℕ) : (positions n).length ≤ n*n := by
  have aux (l : List (Fin n)) : (l.flatMap row).length ≤ l.length * n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      apply Nat.add_le_add ih
      unfold row
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
  simpa [positions] using aux (List.finRange n)

def payload (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (positions n).map fun e => decide (G.Adj e.1 e.2)

theorem encode_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    encode G = List.replicate n true ++ false :: payload G := by
  simp [encode, payload, positions, row, List.map_flatMap, Function.comp_def]

theorem length_encode (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encode G).length = n + ((positions n).length + 1) := by
  simp [encode_eq, payload]

theorem length_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    n + 1 ≤ (encode G).length ∧ (encode G).length ≤ (n + 1)^2 := by
  rw [length_encode, pow_two, Nat.succ_mul, Nat.mul_succ]
  have := length_positions_le n
  omega

def upper (n : ℕ) (xs : List Bool) (i j : Fin n) : Prop :=
  i < j ∧ ((i,j), true) ∈ (positions n).zip xs

instance (xs : List Bool) (i j : Fin n) : Decidable (upper n xs i j) := by
  unfold upper
  infer_instance

def graph (n : ℕ) (xs : List Bool) : SimpleGraph (Fin n) where
  Adj i j := upper n xs i j ∨ upper n xs j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by simp [upper] at h⟩

instance graphDec (n : ℕ) (xs : List Bool) : DecidableRel (graph n xs).Adj := fun i j =>
  inferInstanceAs (Decidable (upper n xs i j ∨ upper n xs j i))

theorem mem_zip_map {α β : Type*} (l : List α) (f : α → β) (a : α) (b : β) :
    (a,b) ∈ l.zip (l.map f) ↔ a ∈ l ∧ f a = b := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨h,t⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h, t⟩
    · rintro ⟨(rfl | h),t⟩
      · exact Or.inl ⟨rfl,t.symm⟩
      · exact Or.inr ⟨h,t⟩

theorem graph_payload (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graph n (payload G) = G := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [graph, upper, payload, mem_zip_map, mem_positions, decide_eq_true_eq]
  constructor
  · rintro (⟨_,_,h⟩ | ⟨_,_,h⟩)
    · exact h
    · exact h.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact Or.inl ⟨hlt, hlt, h⟩
    · exact Or.inr ⟨hgt, hgt, h.symm⟩

theorem left_of_mem_zip {α β : Type*} {l : List α} {xs : List β} {a : α} {b : β}
    (h : (a,b) ∈ l.zip xs) : a ∈ l := by
  induction l generalizing xs with
  | nil => simp at h
  | cons u l ih =>
    cases xs with
    | nil => simp at h
    | cons c xs =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
      exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr (ih h))

/-- The zipper implements lookup even when the bit at a position is false. -/
theorem zip_lookup {α : Type*} (l : List α) (xs : List Bool) (a : α) (b : Bool)
    (hl : l.Nodup) (h : (a,b) ∈ l.zip xs) :
    a ∈ l ∧ ((a,true) ∈ l.zip xs ↔ b = true) := by
  induction l generalizing xs with
  | nil => simp at h
  | cons u l ih =>
    cases xs with
    | nil => simp at h
    | cons c xs =>
      obtain ⟨hu,hl'⟩ := List.nodup_cons.mp hl
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨ha,hb⟩ | ht
      · subst u c
        have hn : (a,true) ∉ l.zip xs := fun hmem => hu (left_of_mem_zip hmem)
        simp [hn, eq_comm]
      · obtain ⟨ha,hb⟩ := ih xs hl' ht
        have hne : a ≠ u := fun h => hu (h ▸ ha)
        simp [hne, ha, hb]

theorem map_of_mem_zip {α β : Type*} {l : List α} {xs : List β} (f : α → β)
    (hlen : xs.length = l.length)
    (h : ∀ a b, (a,b) ∈ l.zip xs → f a = b) : l.map f = xs := by
  induction l generalizing xs with
  | nil => simpa [eq_comm] using hlen
  | cons u l ih =>
    cases xs with
    | nil => simp at hlen
    | cons b xs =>
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rw [List.map_cons, h u b (Or.inl rfl), ih (by simpa using hlen)
        (fun a c hc => h a c (Or.inr hc))]

theorem payload_graph (xs : List Bool) (h : xs.length = (positions n).length) :
    payload (graph n xs) = xs := by
  apply map_of_mem_zip _ h
  rintro ⟨i,j⟩ b he
  obtain ⟨hpos, hb⟩ := zip_lookup _ _ _ _ (nodup_positions n) he
  have hij := mem_positions.mp hpos
  have hji := not_lt_of_ge hij.le
  cases b <;> simp [graph, upper, hij, hji, hb]

abbrev Instance := Σ n : ℕ, SimpleGraph (Fin n)

def decode (x : List Bool) : Option Instance :=
  match header x with
  | none => none
  | some (n, xs) =>
    if xs.length = (positions n).length then some ⟨n, graph n xs⟩ else none

theorem decode_encode (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    decode (encode G) = some ⟨n, G⟩ := by
  have len : (payload G).length = (positions n).length := by simp [payload]
  rw [encode_eq, decode, header_ok]
  simp only [len, ↓reduceIte, graph_payload]

theorem decode_iff {x : List Bool} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    decode x = some ⟨n, G⟩ ↔ x = encode G := by
  refine ⟨?_, fun h => h.symm ▸ decode_encode G⟩
  unfold decode
  cases hh : header x with
  | none => simp
  | some p =>
    rcases p with ⟨m, xs⟩
    dsimp only
    split
    · rename_i hlen
      intro h
      injection h with h'
      cases h'
      rw [header_spec hh, encode_eq]
      congr 1
      congr 1
      have ha (d : DecidableRel (graph n xs).Adj) : @payload n (graph n xs) d = xs := by
        rw [Subsingleton.elim d (graphDec n xs)]
        exact payload_graph xs hlen
      exact (ha _).symm
    · simp

theorem encode_injective {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : encode G = encode H) : G = H := by
  have he := decode_encode G
  rw [h, decode_encode H] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2.symm

end Planar.Input
end

-- Planar.Tree
section
/-!
# Finite tree decompositions and the signed width of the target

The definitions of `TreeDecomposition`, `TreewidthLE`, `treewidth` and the basic
monotonicity and minimum lemmas are adapted from Tom C. van der Zanden's
`SubgraphReconfiguration/Std/Defs.lean` and `Std/TreeDecomposition.lean`.
This file is self-contained relative to the target and Mathlib.

The natural number convention gives the empty graph treewidth zero.
The target takes the maximum bag size minus one in the integers. We relate
the two conventions via the maximum bag size, without identifying zero
with minus one or placing any bound on the number of nodes of a tree.
-/

namespace SimpleGraph

universe u
variable {V : Type u}

/-- A tree decomposition with a finite, nonempty indexing tree. Empty bags are allowed. -/
structure TreeDecomposition (G : SimpleGraph V) where
  ι : Type u
  [finite : Finite ι]
  tree : SimpleGraph ι
  isTree : tree.IsTree
  bag : ι → Finset V
  vertex_mem : ∀ v : V, ∃ i, v ∈ bag i
  edge_mem : ∀ ⦃v w : V⦄, G.Adj v w → ∃ i, v ∈ bag i ∧ w ∈ bag i
  connected : ∀ v : V, (tree.induce {i | v ∈ bag i}).Connected

instance {A : Type u} {H : SimpleGraph A} (d : TreeDecomposition H) : Finite d.ι := d.finite

/-- A decomposition of width at most `k` in the natural number convention. -/
def TreewidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : G.TreeDecomposition, ∀ i, (D.bag i).card ≤ k + 1

/-- The least natural number bounding the treewidth, for finite graphs. -/
noncomputable def treewidth (G : SimpleGraph V) : ℕ :=
  sInf {k | G.TreewidthLE k}

variable {G H : SimpleGraph V} {k k' : ℕ}

namespace TreeDecomposition

instance nonempty (D : G.TreeDecomposition) : Nonempty D.ι :=
  D.isTree.connected.nonempty

/-- Deleting edges preserves any decomposition. -/
def ofLE (D : H.TreeDecomposition) (h : G ≤ H) : G.TreeDecomposition where
  ι := D.ι
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  vertex_mem := D.vertex_mem
  edge_mem := fun _ _ hvw => D.edge_mem (h hvw)
  connected := D.connected

/-- A single bag containing all vertices. -/
def trivial [Fintype V] (G : SimpleGraph V) : G.TreeDecomposition where
  ι := ULift Unit
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag := fun _ => Finset.univ
  vertex_mem := fun _ => ⟨⟨()⟩, Finset.mem_univ _⟩
  edge_mem := fun _ _ _ => ⟨⟨()⟩, Finset.mem_univ _, Finset.mem_univ _⟩
  connected := fun _ => {
    preconnected := Preconnected.of_subsingleton
    nonempty := ⟨⟨⟨()⟩, Finset.mem_univ _⟩⟩
  }

/-- Pull back a connected induced subgraph along a bijection of node types. -/
lemma connected_comap {α β : Type*} {T : SimpleGraph β} {s : Set β}
    (e : α ≃ β) (h : (T.induce s).Connected) :
    ((T.comap e).induce (e ⁻¹' s)).Connected := by
  let f := Iso.comap e T
  exact (f.induce (f.bijective.bijOn_preimage (t := s))).connected_iff.mpr h

/-- Renumber the tree nodes without changing any bag. -/
def reindex (D : G.TreeDecomposition) {α : Type u} [Finite α] (e : α ≃ D.ι) :
    G.TreeDecomposition where
  ι := α
  tree := D.tree.comap e
  isTree := (Iso.comap e D.tree).isTree_iff.mpr D.isTree
  bag := D.bag ∘ e
  vertex_mem := fun v => e.surjective.exists.mp (D.vertex_mem v)
  edge_mem := fun _ _ h => e.surjective.exists.mp (D.edge_mem h)
  connected := fun v => connected_comap e (D.connected v)

/-- The largest cardinality of a bag, independent of the enumeration used. -/
noncomputable def maxBagCard (D : G.TreeDecomposition) : ℕ :=
  letI := Fintype.ofFinite D.ι
  Finset.univ.sup fun i => (D.bag i).card

lemma maxBagCard_le_iff {D : G.TreeDecomposition} :
    D.maxBagCard ≤ k ↔ ∀ i, (D.bag i).card ≤ k := by
  simp [maxBagCard, Finset.sup_le_iff]

lemma card_le_maxBagCard (D : G.TreeDecomposition) (i : D.ι) :
    (D.bag i).card ≤ D.maxBagCard :=
  maxBagCard_le_iff.mp le_rfl i

lemma maxBagCard_pos [Nonempty V] (D : G.TreeDecomposition) :
    0 < D.maxBagCard := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨i, hi⟩ := D.vertex_mem v
  exact (Finset.card_pos.mpr ⟨v, hi⟩).trans_le (D.card_le_maxBagCard i)

lemma maxBagCard_le_card [Fintype V] (D : G.TreeDecomposition) :
    D.maxBagCard ≤ Fintype.card V :=
  maxBagCard_le_iff.mpr fun _ => Finset.card_le_univ _

@[simp] lemma maxBagCard_reindex (D : G.TreeDecomposition) {α : Type u} [Finite α]
    (e : α ≃ D.ι) : (D.reindex e).maxBagCard = D.maxBagCard := by
  apply eq_of_forall_ge_iff
  intro k
  rw [maxBagCard_le_iff, maxBagCard_le_iff]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h j
  · exact fun h i => h (e i)

end TreeDecomposition

lemma TreewidthLE.mono (h : H.TreewidthLE k) (hG : G ≤ H) (hk : k ≤ k') :
    G.TreewidthLE k' := by
  obtain ⟨D, hD⟩ := h
  exact ⟨D.ofLE hG, fun i => (hD i).trans (Nat.add_le_add_right hk 1)⟩

lemma TreewidthLE.mono_left (h : H.TreewidthLE k) (hG : G ≤ H) :
    G.TreewidthLE k := h.mono hG le_rfl

lemma TreewidthLE.mono_right (h : G.TreewidthLE k) (hk : k ≤ k') :
    G.TreewidthLE k' := h.mono le_rfl hk

lemma treewidthLE_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.TreewidthLE (Fintype.card V - 1) := by
  refine ⟨.trivial G, fun i => ?_⟩
  exact ((TreeDecomposition.trivial G).card_le_maxBagCard i).trans
    ((TreeDecomposition.trivial G).maxBagCard_le_card.trans (by omega))

lemma treewidthLE_card [Fintype V] (G : SimpleGraph V) :
    G.TreewidthLE (Fintype.card V) :=
  (treewidthLE_card_sub_one G).mono_right (Nat.sub_le _ _)

lemma treewidth_le_iff [Finite V] : G.treewidth ≤ k ↔ G.TreewidthLE k := by
  let := Fintype.ofFinite V
  have hne : {k | G.TreewidthLE k}.Nonempty := ⟨_, treewidthLE_card G⟩
  exact ⟨fun h => (Nat.sInf_mem hne).mono_right h, fun h => Nat.sInf_le h⟩

lemma treewidthLE_treewidth [Finite V] (G : SimpleGraph V) : G.TreewidthLE G.treewidth :=
  treewidth_le_iff.mp le_rfl

lemma treewidth_mono [Finite V] (h : G ≤ H) : G.treewidth ≤ H.treewidth :=
  treewidth_le_iff.mpr ((treewidthLE_treewidth H).mono_left h)

lemma treewidth_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.treewidth ≤ Fintype.card V - 1 :=
  treewidth_le_iff.mpr (treewidthLE_card_sub_one G)

lemma treewidth_le_iff_maxBagCard [Finite V] :
    G.treewidth ≤ k ↔ ∃ D : G.TreeDecomposition, D.maxBagCard ≤ k + 1 := by
  simp only [treewidth_le_iff, TreewidthLE, TreeDecomposition.maxBagCard_le_iff]

lemma TreeDecomposition.treewidth_add_one_le [Finite V] [Nonempty V]
    (D : G.TreeDecomposition) : G.treewidth + 1 ≤ D.maxBagCard := by
  have ht : G.treewidth ≤ D.maxBagCard - 1 :=
    treewidth_le_iff_maxBagCard.mpr ⟨D, by omega⟩
  have := D.maxBagCard_pos
  omega

end SimpleGraph

namespace Planar

open OMA.S_b2_tcs_0771 SimpleGraph

variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {T : SimpleGraph (Fin m)}
    {bag : Fin m → Finset (Fin n)} {w : ℤ}

/-- Exact threshold including capacity zero. -/
lemma width_le_capacity_iff :
    width bag ≤ (k : ℤ) - 1 ↔ ∀ i, (bag i).card ≤ k := by
  change ((Finset.univ.sup (fun i => (bag i).card) : ℕ) : ℤ) - 1 ≤ (k : ℤ) - 1 ↔ _
  rw [sub_le_sub_iff_right, Int.ofNat_le]
  simp [Finset.sup_le_iff]

lemma width_le_iff :
    width bag ≤ (k : ℤ) ↔ ∀ i, (bag i).card ≤ k + 1 := by
  rw [← width_le_capacity_iff]
  simp

/-- Package an explicitly indexed decomposition as a finite decomposition. -/
def ofIsTreeDecomposition (h : IsTreeDecomposition G T bag) : G.TreeDecomposition where
  ι := Fin m
  tree := T
  isTree := h.1
  bag := bag
  vertex_mem := h.2.1
  edge_mem := h.2.2.1
  connected := h.2.2.2

lemma width_eq_maxBagCard_sub_one (h : IsTreeDecomposition G T bag) :
    width bag = ((ofIsTreeDecomposition h).maxBagCard : ℤ) - 1 := by
  unfold width
  have : (Finset.univ.sup fun i => (bag i).card) =
      (ofIsTreeDecomposition h).maxBagCard := by
    apply eq_of_forall_ge_iff
    intro r
    rw [TreeDecomposition.maxBagCard_le_iff]
    simp [Finset.sup_le_iff, ofIsTreeDecomposition]
  rw [this]
  rfl

/-- A tree over any finite type, even in a different universe, can be
renumbered with `Fin`. Both validity and the exact maximum bag size survive. -/
lemma mem_widths_of_fintype {ι : Type*} [Fintype ι]
    (S : SimpleGraph ι) (B : ι → Finset (Fin n)) (ht : S.IsTree)
    (hv : ∀ v, ∃ i, v ∈ B i)
    (he : ∀ v w, G.Adj v w → ∃ i, v ∈ B i ∧ w ∈ B i)
    (hc : ∀ v, (S.induce {i | v ∈ B i}).Connected) :
    ((Finset.univ.sup (fun i => (B i).card) : ℕ) : ℤ) - 1 ∈ widths G := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, S.comap e, B ∘ e, ?_, ?_⟩
  · exact ⟨(Iso.comap e S).isTree_iff.mpr ht,
      fun v => e.surjective.exists.mp (hv v),
      fun v w h => e.surjective.exists.mp (he v w h),
      fun v => TreeDecomposition.connected_comap e (hc v)⟩
  · unfold width
    have hsup : (Finset.univ.sup fun i => ((B ∘ e) i).card) =
        (Finset.univ.sup fun i => (B i).card) := by
      apply eq_of_forall_ge_iff
      intro r
      simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const, Function.comp_apply]
      constructor
      · intro h i
        obtain ⟨j, rfl⟩ := e.surjective i
        exact h j
      · exact fun h i => h (e i)
    rw [hsup]
    rfl

lemma maxBagCard_sub_one_mem_widths (D : G.TreeDecomposition) :
    (D.maxBagCard : ℤ) - 1 ∈ widths G := by
  let := Fintype.ofFinite D.ι
  exact mem_widths_of_fintype D.tree D.bag D.isTree D.vertex_mem
    (fun _ _ h => D.edge_mem h) D.connected

/-- All realizable widths, with no restriction on the finite index type. -/
lemma mem_widths_iff :
    w ∈ widths G ↔ ∃ D : G.TreeDecomposition, (D.maxBagCard : ℤ) - 1 = w := by
  constructor
  · rintro ⟨m, T, B, h, rfl⟩
    exact ⟨ofIsTreeDecomposition h, (width_eq_maxBagCard_sub_one h).symm⟩
  · rintro ⟨D, rfl⟩
    exact maxBagCard_sub_one_mem_widths D

lemma exists_width_le_capacity_iff :
    (∃ w ∈ widths G, w ≤ (k : ℤ) - 1) ↔
      ∃ D : G.TreeDecomposition, ∀ i, (D.bag i).card ≤ k := by
  simp only [mem_widths_iff, TreeDecomposition.maxBagCard_le_iff.symm]
  constructor
  · rintro ⟨w, ⟨D, rfl⟩, hw⟩
    exact ⟨D, by omega⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, ⟨D, rfl⟩, by omega⟩

lemma exists_width_le_iff :
    (∃ w ∈ widths G, w ≤ (k : ℤ)) ↔ G.treewidth ≤ k := by
  rw [treewidth_le_iff, TreewidthLE, ← exists_width_le_capacity_iff]
  simp

lemma treewidth_le_iff_bags :
    G.treewidth ≤ k ↔ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
      IsTreeDecomposition G T bag ∧ ∀ i, (bag i).card ≤ k + 1 := by
  rw [← exists_width_le_iff]
  constructor
  · rintro ⟨_, ⟨m, T, B, h, rfl⟩, hw⟩
    exact ⟨m, T, B, h, width_le_iff.mp hw⟩
  · rintro ⟨m, T, B, h, hb⟩
    exact ⟨_, ⟨m, T, B, h, rfl⟩, width_le_iff.mpr hb⟩

/-- Every width is between minus one and the one-bag upper bound. -/
lemma bounds_of_mem_widths (hw : w ∈ widths G) :
    -1 ≤ w ∧ w ≤ (n : ℤ) - 1 := by
  obtain ⟨D, rfl⟩ := mem_widths_iff.mp hw
  have h := D.maxBagCard_le_card
  rw [Fintype.card_fin] at h
  omega

lemma nonneg_of_mem_widths (hn : n ≠ 0) (hw : w ∈ widths G) : 0 ≤ w := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨D, rfl⟩ := mem_widths_iff.mp hw
  have := D.maxBagCard_pos
  omega

lemma card_sub_one_mem_widths (G : SimpleGraph (Fin n)) :
    (n : ℤ) - 1 ∈ widths G := by
  let D := TreeDecomposition.trivial G
  have hc : D.maxBagCard = n := by
    apply le_antisymm
    · simpa using D.maxBagCard_le_card
    · obtain ⟨i⟩ := D.nonempty
      simpa [D, TreeDecomposition.trivial] using D.card_le_maxBagCard i
  simpa only [hc] using maxBagCard_sub_one_mem_widths D

lemma widths_nonempty (G : SimpleGraph (Fin n)) : (widths G).Nonempty :=
  ⟨_, card_sub_one_mem_widths G⟩

@[simp] lemma widths_zero (G : SimpleGraph (Fin 0)) : widths G = {-1} := by
  ext w
  constructor
  · intro h
    have := bounds_of_mem_widths h
    change w = -1
    omega
  · rintro (rfl : w = -1)
    simpa using card_sub_one_mem_widths G

/-- Signed answer required by the target, computed from the natural treewidth. -/
noncomputable def signedTreewidth (G : SimpleGraph (Fin n)) : ℤ :=
  if n = 0 then -1 else (G.treewidth : ℤ)

@[simp] lemma signedTreewidth_zero (G : SimpleGraph (Fin 0)) : signedTreewidth G = -1 :=
  by simp [signedTreewidth]

lemma signedTreewidth_of_ne_zero (hn : n ≠ 0) :
    signedTreewidth G = (G.treewidth : ℤ) :=
  by simp [signedTreewidth, hn]

lemma signedTreewidth_le_of_mem (hw : w ∈ widths G) : signedTreewidth G ≤ w := by
  by_cases hn : n = 0
  · subst n
    rw [signedTreewidth_zero]
    exact (bounds_of_mem_widths hw).1
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨D, rfl⟩ := mem_widths_iff.mp hw
    rw [signedTreewidth_of_ne_zero hn]
    have := D.treewidth_add_one_le
    omega

lemma signedTreewidth_mem (G : SimpleGraph (Fin n)) : signedTreewidth G ∈ widths G := by
  by_cases hn : n = 0
  · subst n
    simp
  · obtain ⟨w, hw, hle⟩ := exists_width_le_iff.mpr (le_refl G.treewidth)
    have heq : signedTreewidth G = w := by
      apply le_antisymm (signedTreewidth_le_of_mem hw)
      rwa [signedTreewidth_of_ne_zero hn]
    exact heq.symm ▸ hw

lemma isLeast_widths (G : SimpleGraph (Fin n)) :
    IsLeast (widths G) (signedTreewidth G) :=
  ⟨signedTreewidth_mem G, fun _ hw => signedTreewidth_le_of_mem hw⟩

lemma isLeast_widths_iff :
    IsLeast (widths G) w ↔ w = if n = 0 then -1 else (G.treewidth : ℤ) :=
  ⟨fun h => h.unique (isLeast_widths G), fun h => h.symm ▸ isLeast_widths G⟩

lemma existsUnique_isLeast_widths (G : SimpleGraph (Fin n)) :
    ∃! w, IsLeast (widths G) w :=
  ⟨_, isLeast_widths G, fun _ hw => hw.unique (isLeast_widths G)⟩

lemma signedTreewidth_bounds (G : SimpleGraph (Fin n)) :
    -1 ≤ signedTreewidth G ∧ signedTreewidth G ≤ (n : ℤ) - 1 :=
  bounds_of_mem_widths (signedTreewidth_mem G)

lemma signedTreewidth_le_iff :
    signedTreewidth G ≤ w ↔ ∃ z ∈ widths G, z ≤ w :=
  ⟨fun h => ⟨_, signedTreewidth_mem G, h⟩, fun ⟨_, hz, h⟩ =>
    (signedTreewidth_le_of_mem hz).trans h⟩

lemma signedTreewidth_le_nat_iff :
    signedTreewidth G ≤ (k : ℤ) ↔ G.treewidth ≤ k :=
  signedTreewidth_le_iff.trans exists_width_le_iff

lemma signedTreewidth_le_capacity_iff :
    signedTreewidth G ≤ (k : ℤ) - 1 ↔
      ∃ D : G.TreeDecomposition, ∀ i, (D.bag i).card ≤ k :=
  signedTreewidth_le_iff.trans exists_width_le_capacity_iff

lemma exists_isLeast_widths_and_iff {p : ℤ → Prop} :
    (∃ w, IsLeast (widths G) w ∧ p w) ↔ p (signedTreewidth G) := by
  constructor
  · rintro ⟨z, hz, hp⟩
    exact hz.unique (isLeast_widths G) ▸ hp
  · exact fun h => ⟨_, isLeast_widths G, h⟩

open scoped Classical in
/-- The algorithm may compute the usual natural treewidth and handle the
empty input graph separately. The clock still applies to every bitstring. -/
theorem target_iff_signedTreewidth :
    Target ↔ ∃ (M : Machine) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      (∀ x : List Bool, (M.atClock C k x).state = none) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
        Writes (M.atClock C k (encode G)) (signedBinary (signedTreewidth G)) := by
  simp only [Target, exists_isLeast_widths_and_iff]

end Planar
end

-- Planar.MachineGraph
section
/-!
# Reduction to capacity queries

A query consists of the specified graph code and a unary upper
bound on bag cardinality, paired as two words. It is enough to solve
these queries for planar graphs with a bound at most the graph order.
We start at zero and stop on the first successful query. Totality on
arbitrary strings is supplied by `Can.compile`.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical

structure PlaneInput where
  n : ℕ
  graph : SimpleGraph (Fin n)
  planar : IsPlanar graph

namespace PlaneInput

noncomputable def word (g : PlaneInput) := encode g.graph

noncomputable def optimum (g : PlaneInput) := (signedTreewidth g.graph + 1).toNat

theorem optimum_le (g : PlaneInput) : g.optimum ≤ g.n := by
  have := signedTreewidth_bounds g.graph
  unfold optimum
  omega

theorem order_le (g : PlaneInput) : g.n ≤ g.word.length :=
  Nat.le_trans (Nat.le_succ _) (Input.length_bounds g.graph).1

end PlaneInput

structure Query where
  input : PlaneInput
  capacity : ℕ
  le : capacity ≤ input.n

namespace Query

noncomputable def word (q : Query) : Word := pair q.input.word (unary q.capacity)

noncomputable def answer (q : Query) : Bool :=
  decide (signedTreewidth q.input.graph ≤ (q.capacity : ℤ) - 1)

theorem answer_iff (q : Query) : q.answer = true ↔ q.input.optimum ≤ q.capacity := by
  have := signedTreewidth_bounds q.input.graph
  simp only [answer, PlaneInput.optimum, decide_eq_true_eq]
  omega

theorem answer_iff_bags (q : Query) : q.answer = true ↔
    ∃ D : q.input.graph.TreeDecomposition, ∀ i, (D.bag i).card ≤ q.capacity :=
  by rw [answer, decide_eq_true_eq, signedTreewidth_le_capacity_iff]

end Query

def CapacityDecision : Prop := Can Query.word (fun q => [q.answer])

noncomputable def queryAt (r : Round PlaneInput.optimum) : Query :=
  ⟨r.arg, r.time, r.valid.trans r.arg.optimum_le⟩

theorem CapacityDecision.optimize (h : CapacityDecision) :
    Can PlaneInput.word (fun g => unary g.optimum) := by
  let s := fun (g : PlaneInput) (t : ℕ) => pair g.word (unary t)
  refine Can.loop s PlaneInput.optimum
    ((Can.refl PlaneInput.word).pair (Can.const _ [])) ?_ ?_ ?_
  · have hh := Can.refl (fun r : Round PlaneInput.optimum => pair r.arg.word (unary r.time))
    have ans := Can.reindex h queryAt
    have advance := (hh.fst.pair (hh.snd.cons true)).cons true
    have finish := hh.snd.cons false
    apply (ans.ite finish advance).congr
    intro r
    simp only [Query.answer_iff, queryAt]
    by_cases hlt : r.time < r.arg.optimum
    · simp [hlt, Nat.not_le_of_lt hlt, s, unary, List.replicate_succ]
    · have heq := Nat.le_antisymm r.valid (Nat.le_of_not_gt hlt)
      simp [heq]
  · exact ⟨Bound.size, fun g => g.optimum_le.trans g.order_le⟩
  · refine ⟨Bound.size * 3 + 1, ?_⟩
    intro g t ht
    have := ht.trans (g.optimum_le.trans g.order_le)
    simp only [s, length_pair, length_unary, Bound.eval_add, Bound.eval_mul, Bound.eval_size,
      Bound.eval_num]
    omega

/-- A decision-to-optimization reduction for the exact target machine, including
the empty graph, the sign bit, and an unconditional polynomial clock. -/
theorem CapacityDecision.target (h : CapacityDecision) : Planar.Target := by
  have hw := Can.signed_of_succ (w := fun g : PlaneInput => signedTreewidth g.graph)
    (fun g => (signedTreewidth_bounds g.graph).1) h.optimize
  exact hw.target fun n G hG => ⟨⟨n, G, hG⟩, _, rfl, isLeast_widths G, rfl⟩

end Planar.Stack
end

-- Planar.MachineHeader
section
/-!
# Reading the graph header

The scan moves a leading one from the first word of a pair to the
counter in the second word. The first zero terminates the scan.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type}

private abbrev HeaderState := ℕ × Word × ℕ
private def source (u : HeaderState) := pair (unary u.1 ++ false :: u.2.1) (unary u.2.2)
private def result (u : HeaderState) := pair (unary (u.1 + u.2.2)) u.2.1
private def advance (u : HeaderState) : HeaderState := (u.1 - 1, u.2.1, u.2.2 + 1)

private theorem extract : Can source result := by
  let guard := fun u : HeaderState => decide (0 < u.1)
  have h := Can.refl (fun u : HeaderState => pair (unary u.1 ++ false :: u.2.1) (unary u.2.2))
  have hg := h.fst.test (fun b => b.getD false)
  have hn := (h.fst.tail.pair (h.snd.cons true)).cons true
  have he := (h.snd.pair h.fst.tail).cons false
  apply Can.descend guard advance Prod.fst (fun u => (source u).length)
  · apply (hg.ite hn he).congr
    rintro ⟨(_ | n), x, k⟩ <;>
      simp [guard, advance, source, result, unary, List.replicate_succ]
  · intro u hg
    simp [guard] at hg
    change u.1 - 1 < u.1
    omega
  · intro u hg
    simp [guard] at hg
    simp only [source, advance, length_pair, List.length_append, length_unary]
    omega
  · intro u hg
    simp [guard] at hg
    have hh : u.1 - 1 + (u.2.2 + 1) = u.1 + u.2.2 := by omega
    simp only [result, advance, hh]
  · exact fun _ => le_rfl
  · refine ⟨Bound.size * 2, fun u => ?_⟩
    simp only [source, length_pair, List.length_append, length_unary, Bound.eval_mul,
      Bound.eval_num, Bound.eval_size]
    omega

namespace Can
variable {x y : X → Word} {n : X → ℕ}

theorem header (h : Can x (fun i => unary (n i) ++ false :: y i)) :
    Can x (fun i => Stack.pair (unary (n i)) (y i)) := by
  apply (h.pair (const x [])).trans
  exact extract.reindex (fun i => (n i, y i, 0))

theorem graphParts (G : ∀ i, SimpleGraph (Fin (n i)))
    (h : Can x (fun i => encode (G i))) :
    Can x (fun i => Stack.pair (unary (n i)) (Input.payload (G i))) := by
  apply header
  exact h.congr (fun i => Input.encode_eq (G i))

end Can

theorem PlaneInput.parts :
    Can PlaneInput.word (fun g => pair (unary g.n) (Input.payload g.graph)) :=
  Can.graphParts (n := PlaneInput.n) PlaneInput.graph (Can.refl PlaneInput.word)

theorem Query.parts :
    Can Query.word (fun q => pair q.input.word (unary q.capacity)) := Can.refl Query.word

end Planar.Stack
end

-- Planar.MachineList
section
/-!
# Lists of encoded objects

The representation of a list is the concatenation of the individually
delimited representations of its elements. A list can be scanned from
left to right. Each step sees the original input, one element, and the
current accumulator. Only the accumulator needs a separate size bound.
The element type and its representation may depend on the input.
-/

namespace Planar.Stack
variable {α X : Type}

/-- No alphabet enlargement is needed to nest lists. -/
def pack (repr : α → Word) : List α → Word
  | [] => []
  | a :: l => pair (repr a) (pack repr l)

namespace Pack
variable {repr : α → Word} {l : List α}

@[simp] theorem nil (repr : α → Word) : pack repr [] = [] := rfl
@[simp] theorem cons (repr : α → Word) (a : α) (l : List α) :
    pack repr (a :: l) = pair (repr a) (pack repr l) := rfl

theorem append (repr : α → Word) (l r : List α) :
    pack repr (l ++ r) = pack repr l ++ pack repr r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, cons, ih, pair, List.append_assoc]

theorem flatMap (repr : α → Word) (l : List α) :
    l.flatMap (fun a => pair (repr a) []) = pack repr l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, cons]
    simp [pair]

theorem nonempty (repr : α → Word) (l : List α) :
    (pack repr l).head?.isSome = decide (0 < l.length) := by
  cases l with
  | nil => rfl
  | cons a l => cases h : repr a <;> simp [h]

theorem injective (h : Function.Injective repr) : Function.Injective (pack repr) := by
  intro l r e
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => cases hb : repr b <;> simp [hb] at e
  | cons a l ih =>
    cases r with
    | nil => cases ha : repr a <;> simp [ha] at e
    | cons b r =>
      obtain ⟨he, he'⟩ := pair_injective e
      rw [h he, ih he']

theorem length_le (repr : α → Word) (l : List α) : l.length ≤ (pack repr l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons, cons, length_pair]
    omega

theorem member {a : α} (repr : α → Word) (ha : a ∈ l) : (repr a).length ≤ (pack repr l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [cons, length_pair]
    rcases List.mem_cons.mp ha with he | he
    · subst b
      omega
    · have := ih he
      omega

theorem drop (repr : α → Word) (l : List α) (n : ℕ) :
    (pack repr (l.drop n)).length ≤ (pack repr l).length := by
  have h := append repr (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  conv => rhs; rw [h, List.length_append]
  exact Nat.le_add_left _ _

theorem length_flatMap (f : α → Word) (l : List α) (n : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
      (h a List.mem_cons_self)

end Pack

variable {A : X → Type}

/-- A position in the promise that a loop body receives an actual element. -/
structure Entry (l : ∀ i, List (A i)) where
  arg : X
  val : A arg
  mem : val ∈ l arg

def count (l : ∀ i, List (A i)) (i : X) := (l i).length

def atTick (l : ∀ i, List (A i)) (r : Tick (count l)) : A r.arg :=
  (l r.arg)[r.time]'r.valid

theorem atTick_mem (l : ∀ i, List (A i)) (r : Tick (count l)) :
    atTick l r ∈ l r.arg := List.getElem_mem r.valid

namespace Can
open Planar.Stack.Bound
variable {x : X → Word} {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem count_le (h : Can x (fun i => pack (repr i) (l i))) :
    ∃ p : Bound, ∀ i, count l i ≤ p (x i).length := by
  obtain ⟨p, hp⟩ := h.length
  exact ⟨p, fun i => (Pack.length_le _ _).trans (hp i)⟩

/-- The state after processing `t` elements is `s i t`. The time bound for the
body is measured in the size of its encoded arguments. -/
theorem scanList (l : ∀ i, List (A i)) (repr : ∀ i, A i → Word) (s : X → ℕ → Word)
    (items : Can x (fun i => pack (repr i) (l i)))
    (start : Can x (fun i => s i 0))
    (step : Can (fun r : Tick (count l) =>
      Stack.pair (x r.arg) (Stack.pair (repr r.arg (atTick l r)) (s r.arg r.time)))
      (fun r => s r.arg (r.time + 1)))
    (space : ∃ p : Bound, ∀ i t, t ≤ count l i → (s i t).length ≤ p (x i).length) :
    Can x (fun i => s i (count l i)) := by
  let state := fun i t =>
    Stack.pair (pack (repr i) ((l i).drop t)) (Stack.pair (x i) (s i t))
  refine loop state (count l) (items.pair ((refl x).pair start)) ?_ items.count_le ?_
  · let src := fun r : Round (count l) => state r.arg r.time
    have h := refl src
    have hrem : Can src (fun r => pack (repr r.arg) ((l r.arg).drop r.time)) := h.fst
    have hctx : Can src (fun r => Stack.pair (x r.arg) (s r.arg r.time)) := h.snd
    have hg : Can src (fun r => [decide (r.time < count l r.arg)]) :=
      (hrem.test Option.isSome).congr (by intro r; simp [Pack.nonempty, count]; rfl)
    apply hg.branch
    · let active := {r : Round (count l) // decide (r.time < count l r.arg) = true}
      let cur := fun r : active => r.val
      let tick := fun r : active =>
        (⟨r.val.arg, r.val.time, of_decide_eq_true r.property⟩ : Tick (count l))
      have hc := hctx.reindex cur
      have head : Can (fun r : active => src r.val) (fun r =>
          Stack.pair (repr r.val.arg (atTick l (tick r)))
            (pack (repr r.val.arg) ((l r.val.arg).drop (r.val.time + 1)))) := by
        apply (hrem.reindex cur).congr
        intro r
        change pack _ ((l r.val.arg).drop r.val.time) = _
        rw [List.drop_eq_getElem_cons (tick r).valid]
        rfl
      have hs := (hc.fst.pair (head.fst.pair hc.snd)).trans (step.reindex tick)
      apply ((head.snd.pair (hc.fst.pair hs)).cons true).congr
      intro r
      rw [if_pos (of_decide_eq_true r.property)]
    · apply ((hctx.snd.reindex Subtype.val).cons false).congr
      intro r
      have hlt : ¬ r.val.time < count l r.val.arg := of_decide_eq_false r.property
      rw [if_neg hlt, Nat.le_antisymm r.val.valid (Nat.le_of_not_gt hlt)]
  · obtain ⟨p, hp⟩ := items.length
    obtain ⟨q, hq⟩ := space
    refine ⟨2 * p + 2 * size + q + 2, ?_⟩
    intro i t ht
    have h₁ := (Pack.drop (repr i) (l i) t).trans (hp i)
    have h₂ := hq i t ht
    simp only [state, length_pair, eval_add, eval_mul, eval_num, eval_size]
    omega

end Can
end Planar.Stack
end

-- Planar.MachineTraverse
section
/-!
# List comprehensions

The program for an element sees both the complete outer argument and
the encoding of the element. In particular these rules can be nested.
The output bound follows from the one-step growth bound on stack lengths,
so no separate space certificate is necessary for list comprehensions.
-/

namespace Planar.Stack
variable {X : Type} {A B : X → Type}

/-- The context of one iteration of a list comprehension. -/
def entryWord (x : X → Word) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i))
    (e : Entry l) := pair (x e.arg) (repr e.arg e.val)

namespace Can
open Planar.Stack.Bound
variable {x : X → Word} {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem outer (x : X → Word) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i)) :
    Can (entryWord x repr l) (fun e => x e.arg) :=
  (refl (fun e : Entry l => Stack.pair (x e.arg) (repr e.arg e.val))).fst

theorem item (x : X → Word) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i)) :
    Can (entryWord x repr l) (fun e => repr e.arg e.val) :=
  (refl (fun e : Entry l => Stack.pair (x e.arg) (repr e.arg e.val))).snd

theorem traverse (items : Can x (fun i => pack (repr i) (l i)))
    (f : ∀ i, A i → Word)
    (body : Can (entryWord x repr l) (fun e => f e.arg e.val)) :
    Can x (fun i => (l i).flatMap (f i)) := by
  let s := fun i t => ((l i).take t).flatMap (f i)
  have h : Can x (fun i => s i (count l i)) := by
    refine scanList l repr s items (const x []) ?_ ?_
    · have h0 := refl (fun r : Tick (count l) =>
        Stack.pair (x r.arg) (Stack.pair (repr r.arg (atTick l r)) (s r.arg r.time)))
      let e := fun r : Tick (count l) =>
        (⟨r.arg, atTick l r, atTick_mem l r⟩ : Entry l)
      have hout := (h0.fst.pair h0.snd.fst).trans (body.reindex e)
      apply (h0.snd.snd.append hout).congr
      intro r
      simp only [s, List.take_succ_eq_append_getElem r.valid, List.flatMap_append,
        List.flatMap_singleton]
      rfl
    · obtain ⟨p, hp⟩ := items.length
      obtain ⟨q, hq⟩ := body.length
      refine ⟨p * q.comp (2 * size + p + 1), ?_⟩
      intro i t _
      simp only [eval_mul, eval_comp, eval_add, eval_num, eval_size]
      have hlen : ((l i).take t).length ≤ p (x i).length := by
        rw [List.length_take]
        exact (min_le_right _ _).trans ((Pack.length_le _ _).trans (hp i))
      refine (Pack.length_flatMap (f i) ((l i).take t) _ ?_).trans (Nat.mul_le_mul_right _ hlen)
      intro a ha
      have ha' := List.mem_of_mem_take ha
      apply (hq ⟨i, a, ha'⟩).trans
      apply q.mono
      change (Stack.pair (x i) (repr i a)).length ≤ _
      rw [length_pair]
      exact Nat.succ_le_succ (Nat.add_le_add_left ((Pack.member _ ha').trans (hp i)) _)
  simpa only [s, count, List.take_length] using h

theorem mapList (items : Can x (fun i => pack (repr i) (l i)))
    (out : ∀ i, B i → Word) (f : ∀ i, A i → B i)
    (body : Can (entryWord x repr l) (fun e => out e.arg (f e.arg e.val))) :
    Can x (fun i => pack (out i) ((l i).map (f i))) := by
  apply (items.traverse (fun i a => Stack.pair (out i (f i a)) [])
    (body.pair (const _ []))).congr
  intro i
  rw [← Pack.flatMap, List.flatMap_map]

theorem flatMapList (items : Can x (fun i => pack (repr i) (l i)))
    (out : ∀ i, B i → Word) (f : ∀ i, A i → List (B i))
    (body : Can (entryWord x repr l) (fun e => pack (out e.arg) (f e.arg e.val))) :
    Can x (fun i => pack (out i) ((l i).flatMap (f i))) := by
  apply (items.traverse (fun i a => pack (out i) (f i a)) body).congr
  intro i
  induction l i with
  | nil => rfl
  | cons a r ih => simp only [List.flatMap_cons, Pack.append, ih]

theorem filterList (items : Can x (fun i => pack (repr i) (l i)))
    (p : ∀ i, A i → Bool) (body : Can (entryWord x repr l) (fun e => [p e.arg e.val])) :
    Can x (fun i => pack (repr i) ((l i).filter (p i))) := by
  have keep := (item x repr l).pair (const _ [])
  apply (items.traverse (fun i a => if p i a then Stack.pair (repr i a) [] else [])
    (body.ite keep (const _ []))).congr
  intro i
  induction l i with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons, ih]
    cases h : p i a <;> simp [h, Stack.pair]

end Can
end Planar.Stack
end

-- Planar.MachineWord
section
/-!
# Word operations and elementary tests

The rules include dropping a computed initialSegment length, unary subtraction
and comparison, and equality of arbitrary words by a synchronized scan.
-/

namespace Planar.Stack
variable {X : Type}

namespace Can
variable {x y z : X → Word} {a b : X → ℕ} {u v : X → Bool}

theorem test₂ (hy : Can x y) (hz : Can x z) (f : Option Bool → Option Bool → Bool) :
    Can x (fun i => [f (y i).head? (z i).head?]) := by
  let k := fun b => hz.test (f b)
  apply ((hy.test Option.isSome).ite
    ((hy.test (fun b => b.getD false)).ite (k (some true)) (k (some false))) (k none)).congr
  intro i
  cases h : (y i).head? with
  | none => rfl
  | some b => cases b <;> rfl

theorem bool (h : Can x (fun i => [u i])) (f : Bool → Bool) :
    Can x (fun i => [f (u i)]) := h.test (fun b => f (b.getD false))

theorem bool₂ (hu : Can x (fun i => [u i])) (hv : Can x (fun i => [v i]))
    (f : Bool → Bool → Bool) : Can x (fun i => [f (u i) (v i)]) :=
  hu.test₂ hv (fun a b => f (a.getD false) (b.getD false))

theorem drop (hy : Can x y) (ha : Can x (fun i => unary (a i))) :
    Can x (fun i => (y i).drop (a i)) := by
  refine repeatN a (fun i t => (y i).drop t) ha hy ?_ ?_
  · apply (refl _).tail.congr
    intro r
    exact List.tail_drop
  · obtain ⟨p, hp⟩ := hy.length
    refine ⟨p, ?_⟩
    intro i t _
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans (hp i)

theorem unary_sub (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => unary (a i - b i)) := by
  apply (ha.drop hb).congr
  intro i
  simp [unary]

theorem unary_lt (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => [decide (a i < b i)]) := by
  apply ((hb.unary_sub ha).test Option.isSome).congr
  intro i
  simp [unary_nonempty]

theorem unary_le (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => [decide (a i ≤ b i)]) := by
  apply ((hb.unary_lt ha).bool (!·)).congr
  intro i
  by_cases hl : a i ≤ b i
  · simp [hl, Nat.not_lt_of_ge hl]
  · simp [hl, Nat.lt_of_not_ge hl]

theorem unary_eq (ha : Can x (fun i => unary (a i))) (hb : Can x (fun i => unary (b i))) :
    Can x (fun i => [decide (a i = b i)]) := by
  apply ((ha.unary_le hb).bool₂ (hb.unary_le ha) (· && ·)).congr
  intro i
  by_cases hl : a i ≤ b i
  · by_cases hr : b i ≤ a i
    · simp [Nat.le_antisymm hl hr]
    · simp [hr, ne_of_lt (Nat.lt_of_not_ge hr)]
  · simp [hl, ne_of_gt (Nat.lt_of_not_ge hl)]

end Can

private def agreeHead (u v : Option Bool) := u.isSome && (u == v)

private theorem eq_aux : Can (fun p : Word × Word => pair p.1 p.2)
    (fun p => [decide (p.1 = p.2)]) := by
  let go := fun p : Word × Word => agreeHead p.1.head? p.2.head?
  let next := fun p : Word × Word => (p.1.tail, p.2.tail)
  have h := Can.refl (fun p : Word × Word => pair p.1 p.2)
  apply Can.descend go next (fun p => p.1.length) (fun p => (pair p.1 p.2).length)
  · have step := (h.fst.tail.pair h.snd.tail).cons true
    have finish := (h.fst.test₂ h.snd (fun b c => b.isNone && c.isNone)).cons false
    apply ((h.fst.test₂ h.snd agreeHead).ite step finish).congr
    rintro ⟨(_ | ⟨b, l⟩), (_ | ⟨c, r⟩)⟩ <;> simp [go, next, agreeHead]
    cases b <;> cases c <;> simp
  · rintro ⟨(_ | ⟨b, l⟩), r⟩ hg <;> simp [go, next, agreeHead] at *
  · intro p _
    simp only [next, length_pair, List.length_tail]
    omega
  · rintro ⟨(_ | ⟨b, l⟩), (_ | ⟨c, r⟩)⟩ hg <;> simp [go, next, agreeHead] at *
    subst c
    simp
    rfl
  · exact fun _ => le_rfl
  · refine ⟨Bound.size * 2, fun p => ?_⟩
    simp only [length_pair, Bound.eval_mul, Bound.eval_size, Bound.eval_num]
    omega

theorem Can.eq {x y z : X → Word} (hy : Can x y) (hz : Can x z) :
    Can x (fun i => [decide (y i = z i)]) :=
  (hy.pair hz).trans (eq_aux.reindex fun i => (y i, z i))

end Planar.Stack
end

-- Planar.MachineLogic
section
/-!
# Boolean operations and quantification over encoded lists

A decision proof gives a single program for the truth bit, independently
of which `Decidable` instance might be used to state a subsequent test.
Existential and universal quantifiers range over lists the program can
actually construct. No bound on a quantified object is implicit.
-/

namespace Planar.Stack
variable {X Y : Type} {A : X → Type}
variable {x y : X → Word} {P Q : X → Prop}

/-- Polynomial-time decision on the indicated family of inputs. -/
def Decides (x : X → Word) (P : X → Prop) : Prop :=
  ∃ b : X → Bool, Can x (fun i => [b i]) ∧ ∀ i, b i = true ↔ P i

theorem Can.decides {b : X → Bool} (h : Can x (fun i => [b i]))
    (e : ∀ i, b i = true ↔ P i) : Decides x P := ⟨b, h, e⟩

namespace Decides

theorem bit (h : Decides x P) {b : X → Bool} (e : ∀ i, b i = true ↔ P i) :
    Can x (fun i => [b i]) := by
  obtain ⟨c, hc, he⟩ := h
  apply hc.congr
  intro i
  exact congrArg (fun t => [t]) (Bool.eq_iff_iff.mpr ((he i).trans (e i).symm))

theorem decide (h : Decides x P) [∀ i, Decidable (P i)] :
    Can x (fun i => [Decidable.decide (P i)]) := h.bit fun i => by simp

theorem congr (h : Decides x P) (e : ∀ i, P i ↔ Q i) : Decides x Q := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b, hb, fun i => (he i).trans (e i)⟩

theorem reindex (h : Decides x P) (f : Y → X) :
    Decides (fun j => x (f j)) (fun j => P (f j)) := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨_, hb.reindex f, fun j => he (f j)⟩

theorem after (h : Decides y P) (hx : Can x y) : Decides x P := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨_, hx.trans hb, he⟩

theorem const (x : X → Word) (p : Prop) : Decides x (fun _ => p) := by
  classical
  exact ⟨fun _ => Decidable.decide p, Can.const x _, fun _ => by simp⟩

theorem neg (h : Decides x P) : Decides x (fun i => ¬ P i) := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨_, hb.bool (!·), fun i => by simp [← he i]⟩

theorem and (h : Decides x P) (h' : Decides x Q) : Decides x (fun i => P i ∧ Q i) := by
  obtain ⟨b, hb, he⟩ := h
  obtain ⟨c, hc, he'⟩ := h'
  exact ⟨_, hb.bool₂ hc (· && ·), fun i => by simp [he i, he' i]⟩

theorem or (h : Decides x P) (h' : Decides x Q) : Decides x (fun i => P i ∨ Q i) := by
  obtain ⟨b, hb, he⟩ := h
  obtain ⟨c, hc, he'⟩ := h'
  exact ⟨_, hb.bool₂ hc (· || ·), fun i => by simp [he i, he' i]⟩

theorem imp (h : Decides x P) (h' : Decides x Q) : Decides x (fun i => P i → Q i) :=
  (h.neg.or h').congr fun _ => or_iff_not_imp_left.trans (by simp)

theorem iff (h : Decides x P) (h' : Decides x Q) : Decides x (fun i => P i ↔ Q i) :=
  ((h.imp h').and (h'.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem ite [∀ i, Decidable (P i)] (h : Decides x P) {z : X → Word}
    (ht : Can x y) (hf : Can x z) : Can x (fun i => if P i then y i else z i) :=
  (h.decide.ite ht hf).congr (by intro i; simp)

variable {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem exists_mem (items : Can x (fun i => pack (repr i) (l i))) (p : ∀ i, A i → Prop)
    (test : Decides (entryWord x repr l) (fun e => p e.arg e.val)) :
    Decides x (fun i => ∃ a ∈ l i, p i a) := by
  classical
  have hf := items.filterList (fun i a => Decidable.decide (p i a)) (test.bit (by intro e; simp))
  apply (hf.test Option.isSome).decides
  intro i
  simp [Pack.nonempty, List.length_pos_iff_exists_mem]

theorem forall_mem (items : Can x (fun i => pack (repr i) (l i))) (p : ∀ i, A i → Prop)
    (test : Decides (entryWord x repr l) (fun e => p e.arg e.val)) :
    Decides x (fun i => ∀ a ∈ l i, p i a) :=
  (exists_mem items (fun i a => ¬ p i a) test.neg).neg.congr (by intro i; simp)

theorem eq {a b : ∀ i, A i} (inj : ∀ i, Function.Injective (repr i))
    (ha : Can x (fun i => repr i (a i))) (hb : Can x (fun i => repr i (b i))) :
    Decides x (fun i => a i = b i) :=
  (ha.eq hb).decides (by intro i; simp [(inj i).eq_iff])

theorem mem {a : ∀ i, A i} (inj : ∀ i, Function.Injective (repr i))
    (ha : Can x (fun i => repr i (a i))) (items : Can x (fun i => pack (repr i) (l i))) :
    Decides x (fun i => a i ∈ l i) := by
  have test := (Can.outer x repr l).trans (ha.reindex Entry.arg)
  have he : Decides (entryWord x repr l) (fun e => a e.arg = e.val) :=
    (test.eq (Can.item x repr l)).decides (by intro e; simp [(inj e.arg).eq_iff])
  exact (exists_mem items (fun i u => a i = u) he).congr (by intro i; simp)

end Decides
end Planar.Stack
end

-- Planar.MachineRange
section
/-!
# Enumeration and raw words

Enumerating all vertices in a graph only requires its unary order.
The same list operations also apply to raw bitstrings by giving each
individual bit a delimiter.
-/

namespace Planar.Stack
variable {X α β : Type} {A : X → Type}

theorem Pack.map (repr : β → Word) (f : α → β) (l : List α) :
    pack repr (l.map f) = pack (fun a => repr (f a)) l := by
  induction l <;> simp [*]

theorem Pack.upper (repr : α → Word) (l : List α) (n : ℕ)
    (h : ∀ a ∈ l, (repr a).length ≤ n) : (pack repr l).length ≤ l.length * (2 * n + 1) := by
  rw [← Pack.flatMap]
  apply Pack.length_flatMap
  intro a ha
  have := h a ha
  rw [length_pair, List.length_nil]
  omega

private def upto (t : ℕ) := pair (unary t) (pack unary (List.range t))

private theorem upto_length (n : ℕ) : (upto n).length ≤ 2 * n + n * (2 * n + 1) + 1 := by
  have h := Pack.upper unary (List.range n) n (fun a ha => by
    rw [length_unary]; exact (List.mem_range.mp ha).le)
  rw [List.length_range] at h
  simp only [upto, length_pair, length_unary]
  omega

private theorem next_upto (a : X → ℕ) :
    Can (fun i => upto (a i)) (fun i => upto (a i + 1)) := by
  have h := Can.refl (fun i => pair (unary (a i)) (pack unary (List.range (a i))))
  apply ((h.fst.cons true).pair (h.snd.append (h.fst.pair (Can.const _ [])))).congr
  intro i
  simp [upto, List.range_succ, Pack.append, unary, List.replicate_succ]

namespace Can
open Planar.Stack.Bound
variable {x y : X → Word} {n : X → ℕ}

theorem range (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => pack unary (List.range (n i))) := by
  have h : Can x (fun i => upto (n i)) := by
    refine repeatN n (fun _ t => upto t) hn (const _ (upto 0)) (next_upto Tick.time) ?_
    obtain ⟨p, hp⟩ := hn.unary_bound
    let q := 2 * size + size * (2 * size + 1) + 1
    exact ⟨q.comp p, fun i t ht => (upto_length t).trans
      ((q.mono (ht.trans (hp i))).trans_eq (eval_comp q p _).symm)⟩
  exact h.snd

theorem finRange (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => pack (fun j : Fin (n i) => unary j.val) (List.finRange (n i))) := by
  apply hn.range.congr
  intro i
  have he : (List.finRange (n i)).map Fin.val = List.range (n i) := by
    apply List.ext_getElem <;> simp
  rw [← he, Pack.map]

theorem bits (h : Can x y) : Can x (fun i => pack (fun b => [b]) (y i)) := by
  apply (h.flatMap fun b => Stack.pair [b] []).congr
  intro i
  exact Pack.flatMap (fun b => [b]) (y i)

theorem listLength {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}
    (h : Can x (fun i => pack (repr i) (l i))) :
    Can x (fun i => unary (l i).length) := by
  apply (h.traverse (fun _ _ => [true]) (const _ [true])).congr
  intro i
  induction l i <;> simp [unary, List.replicate_succ, *]

theorem reverse (h : Can x y) : Can x (fun i => (y i).reverse) := by
  let s := fun i n => ((y i).take n).reverse
  have hr : Can x (fun i => s i (count y i)) := by
    refine scanList (A := fun _ => Bool) y (fun _ b => [b]) s h.bits (const _ []) ?_ ?_
    · have h0 := refl (fun r : Tick (count y) =>
        Stack.pair (x r.arg) (Stack.pair [atTick y r] (s r.arg r.time)))
      apply (h0.snd.fst.append h0.snd.snd).congr
      intro r
      simp only [s, List.take_succ_eq_append_getElem r.valid, List.reverse_append,
        List.reverse_singleton]
      rfl
    · obtain ⟨p, hp⟩ := h.length
      refine ⟨p, ?_⟩
      intro i t _
      simp only [s, List.length_reverse, List.length_take]
      exact (min_le_right _ _).trans (hp i)
  simpa only [s, count, List.take_length] using hr

end Can
end Planar.Stack
end

-- Planar.MachineZip
section
/-!
# Zipping two lists of the same length

A scan of the first list consumes one entry from the second at each step.
The two inputs and the zipped result are encoded by the ordinary list
representation. The element types can vary with the argument.
-/

namespace Planar.Stack
variable {X α β : Type}

def prodCode (f : α → Word) (g : β → Word) (a : α × β) := pair (f a.1) (g a.2)

theorem prodCode_injective {f : α → Word} {g : β → Word}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (prodCode f g) := by
  intro u v h
  obtain ⟨hl, hr⟩ := pair_injective h
  exact Prod.ext (hf hl) (hg hr)

theorem Pack.take (repr : α → Word) (l : List α) (n : ℕ) :
    (pack repr (l.take n)).length ≤ (pack repr l).length := by
  have h := Pack.append repr (l.take n) (l.drop n)
  rw [List.take_append_drop] at h
  conv => rhs; rw [h, List.length_append]
  exact Nat.le_add_right _ _

theorem Pack.zip (f : α → Word) (g : β → Word) (l : List α) (r : List β) :
    (pack (prodCode f g) (l.zip r)).length ≤ 2 * (pack f l).length + (pack g r).length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    cases r with
    | nil => simp
    | cons b r =>
      have := ih r
      simp only [List.zip_cons_cons, Pack.cons, prodCode, length_pair]
      omega

variable {A B : X → Type}
namespace Can
open Planar.Stack.Bound
variable {x : X → Word} {f : ∀ i, A i → Word} {g : ∀ i, B i → Word}
  {l : ∀ i, List (A i)} {r : ∀ i, List (B i)}

theorem zip (hl : Can x (fun i => pack (f i) (l i))) (hr : Can x (fun i => pack (g i) (r i)))
    (hlen : ∀ i, (l i).length = (r i).length) :
    Can x (fun i => pack (prodCode (f i) (g i)) ((l i).zip (r i))) := by
  let out := fun i => prodCode (f i) (g i)
  let pairs := fun i => (l i).zip (r i)
  let state := fun i t =>
    Stack.pair (pack (g i) ((r i).drop t)) (pack (out i) ((pairs i).take t))
  have hz (i) : (pairs i).length = count l i := by
    simp [pairs, count, hlen i]
  have h : Can x (fun i => state i (count l i)) := by
    refine scanList l f state hl (hr.pair (const x [])) ?_ ?_
    · let src := fun t : Tick (count l) =>
        Stack.pair (x t.arg) (Stack.pair (f t.arg (atTick l t)) (state t.arg t.time))
      have h0 := refl src
      have h1 : Can src (fun t => state t.arg t.time) := h0.snd.snd
      have hv (t : Tick (count l)) : t.time < (r t.arg).length :=
        (hlen t.arg) ▸ t.valid
      have h2 : Can src (fun t => Stack.pair (g t.arg ((r t.arg)[t.time]'(hv t)))
          (pack (g t.arg) ((r t.arg).drop (t.time + 1)))) := by
        apply h1.fst.congr
        intro t
        rw [List.drop_eq_getElem_cons (hv t)]
        rfl
      have one := (h0.snd.fst.pair h2.fst).pair (const src [])
      apply (h2.snd.pair (h1.snd.append one)).congr
      intro t
      have hv' : t.time < (pairs t.arg).length := by rw [hz]; exact t.valid
      simp only [state, List.take_succ_eq_append_getElem hv', Pack.append, Pack.cons, Pack.nil]
      simp only [pairs, List.getElem_zip, out, prodCode, atTick]
      rfl
    · obtain ⟨p, hp⟩ := hl.length
      obtain ⟨q, hq⟩ := hr.length
      refine ⟨2 * p + 3 * q + 1, ?_⟩
      intro i t _
      have h₁ := (Pack.drop (g i) (r i) t).trans (hq i)
      have h₂ := (Pack.take (out i) (pairs i) t).trans
        ((Pack.zip (f i) (g i) (l i) (r i)).trans
          (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp i)) (hq i)))
      simp only [state, length_pair, eval_add, eval_mul, eval_num]
      omega
  apply h.snd.congr
  intro i
  rw [← hz, List.take_length]

end Can
end Planar.Stack
end

-- Planar.MachineLookup
section
/-!
# Graph operations in polynomial time

A vertex label is a unary number. We enumerate exactly the strict upper
triangle of the target encoding, then zip these positions with the actual
payload. A pair of lookups handles both orientations of an undirected edge.
The construction is uniform in the graph and in the two queried labels.
-/

namespace Planar.Stack
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type}

theorem unary_injective : Function.Injective unary := by
  intro a b h
  simpa only [length_unary] using congrArg List.length h

def vertexCode {n : ℕ} (a : Fin n) : Word := unary a.val

theorem vertexCode_injective {n : ℕ} : Function.Injective (@vertexCode n) :=
  fun _ _ h => Fin.ext (unary_injective h)

def edgeCode {n : ℕ} : Fin n × Fin n → Word := prodCode vertexCode vertexCode

theorem edgeCode_injective {n : ℕ} : Function.Injective (@edgeCode n) :=
  prodCode_injective vertexCode_injective vertexCode_injective

namespace Can
variable {x y : X → Word} {A : X → Type}

theorem inEntry (h : Can x y) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i)) :
    Can (entryWord x repr l) (fun e => y e.arg) :=
  (outer x repr l).trans (h.reindex Entry.arg)

variable {n : X → ℕ} {a b : ∀ i, Fin (n i)}

theorem vertices (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => pack vertexCode (List.finRange (n i))) := hn.finRange

theorem row (hn : Can x (fun i => unary (n i))) (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => pack edgeCode (Input.row (a i))) := by
  let vs := fun i => List.finRange (n i)
  let code := fun i => @vertexCode (n i)
  let p := fun i (b : Fin (n i)) => decide (a i < b)
  have hc : Can (entryWord x code vs) (fun e => [p e.arg e.val]) :=
    (ha.inEntry code vs).unary_lt (item x code vs)
  have hl := hn.vertices.filterList p hc
  let rows := fun i => (vs i).filter (p i)
  exact hl.mapList (fun i => @edgeCode (n i)) (fun i b => (a i, b))
    ((ha.inEntry code rows).pair (item x code rows))

theorem positions (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => pack edgeCode (Input.positions (n i))) := by
  let vs := fun i => List.finRange (n i)
  let code := fun i => @vertexCode (n i)
  exact hn.vertices.flatMapList (fun i => @edgeCode (n i)) (fun _ => Input.row)
    ((hn.inEntry code vs).row (item x code vs))

theorem graphBits (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i))) :
    Can x (fun i => pack (prodCode edgeCode (fun b => [b]))
      ((Input.positions (n i)).zip (Input.payload (G i)))) := by
  have hp := graphParts G hg
  exact hp.fst.positions.zip hp.snd.bits (by intro i; simp [Input.payload])

theorem lookup (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (ha : Can x (fun i => vertexCode (a i))) (hb : Can x (fun i => vertexCode (b i))) :
    Decides x (fun i => ((a i, b i), true) ∈ (Input.positions (n i)).zip (Input.payload (G i))) := by
  refine Decides.mem (a := fun i => ((a i, b i), true))
    (repr := fun i => prodCode (@edgeCode (n i)) (fun b : Bool => [b]))
    (l := fun i => (Input.positions (n i)).zip (Input.payload (G i))) ?_
    ((ha.pair hb).pair (const x [true])) (graphBits G hg)
  intro i
  exact prodCode_injective edgeCode_injective (fun _ _ h => (List.cons.inj h).1)

theorem adj (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (ha : Can x (fun i => vertexCode (a i))) (hb : Can x (fun i => vertexCode (b i))) :
    Decides x (fun i => (G i).Adj (a i) (b i)) := by
  apply ((lookup G hg ha hb).or (lookup G hg hb ha)).congr
  intro i
  simp only [Input.payload, Input.mem_zip_map, Input.mem_positions, decide_eq_true_eq]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hl | hr
    · exact Or.inl ⟨hl, h⟩
    · exact Or.inr ⟨hr, h.symm⟩

end Can

end Planar.Stack
end

-- Planar.MachineDomain
section
/-!
# Polynomial domains and bounded quantification

A domain is a family of types with injective names and a uniform
polynomial-time enumeration of all its elements without repetitions.
Products remain such domains. A domain can be used inside any larger
computation that can reconstruct its original argument.
-/

namespace Planar.Stack
variable {X Y : Type} {x : X → Word} {y : Y → Word} {A B : X → Type}

theorem Can.product {f : ∀ i, A i → Word} {g : ∀ i, B i → Word}
    {l : ∀ i, List (A i)} {r : ∀ i, List (B i)}
    (hl : Can x (fun i => pack (f i) (l i))) (hr : Can x (fun i => pack (g i) (r i))) :
    Can x (fun i => pack (prodCode (f i) (g i)) (l i ×ˢ r i)) := by
  let g' := fun e : Entry l => g e.arg
  let r' := fun e : Entry l => r e.arg
  have ha := (Can.item x f l).inEntry g' r'
  have hb := Can.item (entryWord x f l) g' r'
  have h := (hr.inEntry f l).mapList
    (B := fun e : Entry l => A e.arg × B e.arg)
    (fun e : Entry l => prodCode (f e.arg) (g e.arg))
    (fun (e : Entry l) (b : B e.arg) => (e.val, b)) (ha.pair hb)
  exact hl.flatMapList (B := fun i => A i × B i) (fun i => prodCode (f i) (g i))
    (fun i a => (r i).map (fun b => (a, b))) h

structure Domain (x : X → Word) (A : X → Type) where
  code : ∀ i, A i → Word
  inj : ∀ i, Function.Injective (code i)
  rows : ∀ i, List (A i)
  covers : ∀ i a, a ∈ rows i
  nodup : ∀ i, (rows i).Nodup
  listed : Can x (fun i => pack (code i) (rows i))

namespace Domain

def fin {n : X → ℕ} (hn : Can x (fun i => unary (n i))) : Domain x (fun i => Fin (n i)) where
  code := fun _ => vertexCode
  inj := fun _ => vertexCode_injective
  rows := fun i => List.finRange (n i)
  covers := fun _ => List.mem_finRange
  nodup := fun _ => List.nodup_finRange _
  listed := hn.vertices

def product (d : Domain x A) (e : Domain x B) : Domain x (fun i => A i × B i) where
  code := fun i => prodCode (d.code i) (e.code i)
  inj := fun i => prodCode_injective (d.inj i) (e.inj i)
  rows := fun i => d.rows i ×ˢ e.rows i
  covers := by
    rintro i ⟨a, b⟩
    exact List.mem_product.mpr ⟨d.covers _ _, e.covers _ _⟩
  nodup := fun i => (d.nodup i).product (e.nodup i)
  listed := d.listed.product e.listed

def pull (d : Domain x A) (arg : Y → X) (h : Can y (fun j => x (arg j))) :
    Domain y (fun j => A (arg j)) where
  code := fun j => d.code (arg j)
  inj := fun j => d.inj (arg j)
  rows := fun j => d.rows (arg j)
  covers := fun j => d.covers (arg j)
  nodup := fun j => d.nodup (arg j)
  listed := h.trans (d.listed.reindex arg)

/-- A binding adds the current element to the original input. -/
def bind (d : Domain x A) (u : Σ i, A i) := pair (x u.1) (d.code u.1 u.2)

theorem outer (d : Domain x A) : Can d.bind (fun u => x u.1) :=
  (Can.refl (fun u : Σ i, A i => pair (x u.1) (d.code u.1 u.2))).fst

theorem var (d : Domain x A) : Can d.bind (fun u => d.code u.1 u.2) :=
  (Can.refl (fun u : Σ i, A i => pair (x u.1) (d.code u.1 u.2))).snd

theorem lift (d : Domain x A) {z : X → Word} (h : Can x z) : Can d.bind (fun u => z u.1) :=
  d.outer.trans (h.reindex Sigma.fst)

theorem ex (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun u => p u.1 u.2)) : Decides x (fun i => ∃ a, p i a) := by
  have h := test.reindex fun e : Entry d.rows => (⟨e.arg, e.val⟩ : Σ i, A i)
  exact (Decides.exists_mem d.listed p h).congr (by intro i; simp [d.covers])

theorem all (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun u => p u.1 u.2)) : Decides x (fun i => ∀ a, p i a) := by
  have h := test.reindex fun e : Entry d.rows => (⟨e.arg, e.val⟩ : Σ i, A i)
  exact (Decides.forall_mem d.listed p h).congr (by intro i; simp [d.covers])

end Domain
end Planar.Stack
end

-- Planar.MachineTable
section
/-!
# Relational tables and repeated updates

A table is the list of the names of the true rows, in the fixed order
of its domain. Its encoded size is bounded by the size of the domain
enumeration in every round. A uniform decision for one new row, with the
previous table available, suffices to implement simultaneous table
updates for a polynomial-time computable unary number of rounds.
-/

namespace Planar.Stack
open scoped Classical
variable {X Y α : Type} {x : X → Word} {y : Y → Word} {A : X → Type}

theorem Pack.filter (f : α → Word) (l : List α) (test : α → Bool) :
    (pack f (l.filter test)).length ≤ (pack f l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases ht : test a <;> simp [ht] <;> omega

/-- A row of an update sees the old table, not a partially updated copy. -/
structure Update (A : X → Type) where
  arg : X
  old : A arg → Prop
  cell : A arg

namespace Domain
open Planar.Stack.Bound

noncomputable def selected (d : Domain x A) (i : X) (p : A i → Prop) : List (A i) :=
  (d.rows i).filter (fun a => decide (p a))

@[simp] theorem mem_selected (d : Domain x A) (i : X) (p : A i → Prop) (a : A i) :
    a ∈ d.selected i p ↔ p a := by
  simp [selected, d.covers]

theorem selected_nodup (d : Domain x A) (i : X) (p : A i → Prop) :
    (d.selected i p).Nodup := (d.nodup i).filter _

noncomputable def table (d : Domain x A) (i : X) (p : A i → Prop) : Word :=
  pack (d.code i) (d.selected i p)

theorem table_le (d : Domain x A) (i : X) (p : A i → Prop) :
    (d.table i p).length ≤ (pack (d.code i) (d.rows i)).length := Pack.filter _ _ _

theorem collect (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun u => p u.1 u.2)) : Can x (fun i => d.table i (p i)) := by
  have h := test.reindex fun e : Entry d.rows => (⟨e.arg, e.val⟩ : Σ i, A i)
  exact d.listed.filterList (fun i a => decide (p i a)) (h.bit (by intro e; simp))

theorem lookup (d : Domain x A) {arg : Y → X} {p : ∀ j, A (arg j) → Prop}
    {a : ∀ j, A (arg j)}
    (ht : Can y (fun j => d.table (arg j) (p j)))
    (ha : Can y (fun j => d.code (arg j) (a j))) : Decides y (fun j => p j (a j)) := by
  exact (Decides.mem (repr := fun j => d.code (arg j)) (a := a)
    (l := fun j => d.selected (arg j) (p j)) (fun j => d.inj (arg j)) ha ht).congr
    (fun j => d.mem_selected _ _ _)

theorem table_iff (d : Domain x A) (p : ∀ i, A i → Prop) :
    Can x (fun i => d.table i (p i)) ↔ Decides d.bind (fun u => p u.1 u.2) := by
  refine ⟨fun h => ?_, d.collect p⟩
  exact d.lookup (arg := Sigma.fst) (p := fun u => p u.1) (a := Sigma.snd) (d.lift h) d.var

theorem empty (d : Domain x A) : Can x (fun i => d.table i (fun _ => False)) :=
  d.collect _ (Decides.const _ False)

theorem countRows (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun u => p u.1 u.2)) :
    Can x (fun i => unary (d.selected i (p i)).length) :=
  Can.listLength (repr := d.code) (l := fun i => d.selected i (p i)) (d.collect p test)

noncomputable def updateWord (d : Domain x A) (u : Update A) : Word :=
  pair (pair (x u.arg) (d.table u.arg u.old)) (d.code u.arg u.cell)

theorem updateOuter (d : Domain x A) : Can d.updateWord (fun u => x u.arg) := by
  have h := Can.refl (fun u : Update A =>
    pair (pair (x u.arg) (d.table u.arg u.old)) (d.code u.arg u.cell))
  exact h.fst.fst

theorem updateOld (d : Domain x A) :
    Can d.updateWord (fun u => d.table u.arg u.old) := by
  have h := Can.refl (fun u : Update A =>
    pair (pair (x u.arg) (d.table u.arg u.old)) (d.code u.arg u.cell))
  exact h.fst.snd

theorem updateCell (d : Domain x A) :
    Can d.updateWord (fun u => d.code u.arg u.cell) := by
  have h := Can.refl (fun u : Update A =>
    pair (pair (x u.arg) (d.table u.arg u.old)) (d.code u.arg u.cell))
  exact h.snd

theorem iterate (d : Domain x A) (p : ∀ i, A i → Prop)
    (f : ∀ i, (A i → Prop) → A i → Prop) {n : X → ℕ}
    (hn : Can x (fun i => unary (n i))) (hp : Can x (fun i => d.table i (p i)))
    (hf : Decides d.updateWord (fun u => f u.arg u.old u.cell)) :
    Can x (fun i => d.table i ((f i)^[n i] (p i))) := by
  let state := fun i t => pair (x i) (d.table i ((f i)^[t] (p i)))
  have ht : Can x (fun i => state i (n i)) := by
    refine Can.repeatN n state hn ((Can.refl x).pair hp) ?_ ?_
    · let old := fun t : Tick n => (f t.arg)^[t.time] (p t.arg)
      let cells := fun t : Tick n => d.rows t.arg
      have h := Can.refl (fun t : Tick n => pair (x t.arg) (d.table t.arg (old t)))
      have hl := h.fst.trans (d.listed.reindex Tick.arg)
      have hd := hf.reindex (fun e : Entry cells =>
        (⟨e.arg.arg, old e.arg, e.val⟩ : Update A))
      have ht' := hl.filterList (fun t a => decide (f t.arg (old t) a))
        (hd.bit (by intro e; simp))
      apply (h.fst.pair ht').congr
      intro t
      simp only [state, Function.iterate_succ_apply']
      rfl
    · obtain ⟨q, hq⟩ := d.listed.length
      refine ⟨2 * size + q + 1, ?_⟩
      intro i t _
      simp only [state, length_pair, eval_add, eval_num, eval_mul, eval_size]
      exact Nat.succ_le_succ (Nat.add_le_add_left ((d.table_le _ _).trans (hq i)) _)
  exact ht.snd

end Domain
end Planar.Stack
end

-- Planar.MachineSet
section
/-!
# Vertex-set operations

A set is represented by the increasing list of its labels, each in unary
and delimited by the list code. Membership, cardinality, comprehensions,
and the Boolean algebra operations give compositional rules on finite sets.
-/

namespace Planar.Stack
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n : X → ℕ} {m : ℕ}

noncomputable def vertexRows (S : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (fun a => @decide (a ∈ S) (Classical.propDecidable _))

noncomputable def setCode (S : Finset (Fin m)) : Word := pack vertexCode (vertexRows S)

@[simp] theorem mem_vertexRows (S : Finset (Fin m)) (a : Fin m) : a ∈ vertexRows S ↔ a ∈ S := by
  simp [vertexRows]

theorem vertexRows_length (S : Finset (Fin m)) : (vertexRows S).length = S.card := by
  have hn : (vertexRows S).Nodup := (List.nodup_finRange m).filter _
  have he : (vertexRows S).toFinset = S := by ext a; simp
  rw [← List.toFinset_card_of_nodup hn, he]

theorem setCode_injective : Function.Injective (@setCode m) := by
  intro S T h
  have he := Pack.injective vertexCode_injective h
  ext a
  exact (mem_vertexRows S a).symm.trans (he ▸ mem_vertexRows T a)

abbrev VertexCtx (n : X → ℕ) := Σ i, Fin (n i)
def bindV (x : X → Word) (n : X → ℕ) (u : VertexCtx n) := pair (x u.1) (vertexCode u.2)

namespace Can

theorem liftV {z : X → Word} (h : Can x z) (n : X → ℕ) :
    Can (bindV x n) (fun u => z u.1) :=
  (refl (fun u : VertexCtx n => Stack.pair (x u.1) (vertexCode u.2))).fst.trans
    (h.reindex Sigma.fst)

theorem varV (x : X → Word) (n : X → ℕ) : Can (bindV x n) (fun u => vertexCode u.2) :=
  (refl (fun u : VertexCtx n => Stack.pair (x u.1) (vertexCode u.2))).snd

theorem allV (hn : Can x (fun i => unary (n i))) (p : ∀ i, Fin (n i) → Prop)
    (test : Decides (bindV x n) (fun u => p u.1 u.2)) : Decides x (fun i => ∀ a, p i a) :=
  (Domain.fin hn).all p test

theorem exV (hn : Can x (fun i => unary (n i))) (p : ∀ i, Fin (n i) → Prop)
    (test : Decides (bindV x n) (fun u => p u.1 u.2)) : Decides x (fun i => ∃ a, p i a) :=
  (Domain.fin hn).ex p test

variable {S T : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)}

theorem eqV (ha : Can x (fun i => vertexCode (a i))) (hb : Can x (fun i => vertexCode (b i))) :
    Decides x (fun i => a i = b i) :=
  (ha.eq hb).decides (by intro i; simp [vertexCode_injective.eq_iff])

theorem collect (hn : Can x (fun i => unary (n i))) (S : ∀ i, Finset (Fin (n i)))
    (test : Decides (bindV x n) (fun u => u.2 ∈ S u.1)) : Can x (fun i => setCode (S i)) :=
  (Domain.fin hn).collect (fun i a => a ∈ S i) test

theorem memSet (hS : Can x (fun i => setCode (S i)))
    (ha : Can x (fun i => vertexCode (a i))) : Decides x (fun i => a i ∈ S i) :=
  (Decides.mem (a := a) (l := fun i => vertexRows (S i))
    (repr := fun _ => vertexCode) (fun _ => vertexCode_injective) ha hS).congr
    (fun _ => mem_vertexRows _ _)

theorem card (hS : Can x (fun i => setCode (S i))) : Can x (fun i => unary (S i).card) := by
  apply (Can.listLength (repr := fun i => @vertexCode (n i)) (l := fun i => vertexRows (S i)) hS).congr
  intro i
  rw [vertexRows_length]

theorem subset (hn : Can x (fun i => unary (n i))) (hS : Can x (fun i => setCode (S i)))
    (hT : Can x (fun i => setCode (T i))) : Decides x (fun i => S i ⊆ T i) := by
  have hs := (hS.liftV n).memSet (varV x n)
  have ht := (hT.liftV n).memSet (varV x n)
  exact (hn.allV (fun i a => a ∈ S i → a ∈ T i) (hs.imp ht)).congr
    (fun _ => ⟨fun h _ => h _, fun h _ he => h he⟩)

theorem emptySet (n : X → ℕ) :
    Can x (fun i => setCode (∅ : Finset (Fin (n i)))) := by
  apply (const x []).congr
  intro i
  have h : vertexRows (∅ : Finset (Fin (n i))) = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [vertexRows_length]
  rw [setCode, h, Pack.nil]

theorem univSet (hn : Can x (fun i => unary (n i))) :
    Can x (fun i => setCode (Finset.univ : Finset (Fin (n i)))) :=
  hn.collect _ ((Decides.const _ True).congr (by intro i; simp))

theorem singleton (hn : Can x (fun i => unary (n i))) (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => setCode {a i}) :=
  hn.collect _ (((varV x n).eqV (ha.liftV n)).congr (by intro i; simp))

theorem insert (hn : Can x (fun i => unary (n i))) (ha : Can x (fun i => vertexCode (a i)))
    (hS : Can x (fun i => setCode (S i))) : Can x (fun i => setCode (Insert.insert (a i) (S i))) :=
  hn.collect _ ((((varV x n).eqV (ha.liftV n)).or ((hS.liftV n).memSet (varV x n))).congr
    (by intro i; simp))

theorem union (hn : Can x (fun i => unary (n i))) (hS : Can x (fun i => setCode (S i)))
    (hT : Can x (fun i => setCode (T i))) : Can x (fun i => setCode (S i ∪ T i)) :=
  hn.collect _ ((((hS.liftV n).memSet (varV x n)).or ((hT.liftV n).memSet (varV x n))).congr
    (by intro i; simp))

theorem inter (hn : Can x (fun i => unary (n i))) (hS : Can x (fun i => setCode (S i)))
    (hT : Can x (fun i => setCode (T i))) : Can x (fun i => setCode (S i ∩ T i)) :=
  hn.collect _ ((((hS.liftV n).memSet (varV x n)).and ((hT.liftV n).memSet (varV x n))).congr
    (by intro i; simp))

theorem diff (hn : Can x (fun i => unary (n i))) (hS : Can x (fun i => setCode (S i)))
    (hT : Can x (fun i => setCode (T i))) : Can x (fun i => setCode (S i \ T i)) :=
  hn.collect _ ((((hS.liftV n).memSet (varV x n)).and ((hT.liftV n).memSet (varV x n)).neg).congr
    (by intro i; simp [Finset.mem_sdiff]))

end Can
end Planar.Stack
end

-- Planar.MachineMenger
section
/-!
# Interface for two paths from vertex connectivity

The sets of possible first and last vertices may overlap. In particular
a path consisting of a single common vertex is allowed.
-/

namespace Planar.Stack.Menger
open OMA.S_b2_tcs_0771
open scoped Classical
variable {V : Type} [DecidableEq V]

def Avoids (G : SimpleGraph V) (U S T : Finset V) : Prop :=
  ∀ z ∈ U, ∃ s ∈ S, ∃ t ∈ T, ∃ (hs : s ∈ U.erase z) (ht : t ∈ U.erase z),
    (G.induce (U.erase z : Set V)).Reachable ⟨s,hs⟩ ⟨t,ht⟩

structure Path (G : SimpleGraph V) (U S T : Finset V) (l : List V) : Prop where
  start : ∃ s ∈ S, l.head? = some s
  finish : ∃ t ∈ T, l.getLast? = some t
  inside : ∀ v ∈ l, v ∈ U
  chain : l.IsChain G.Adj
  nodup : l.Nodup

structure Pair (G : SimpleGraph V) (U S T : Finset V) (l r : List V) : Prop where
  left : Path G U S T l
  right : Path G U S T r
  disjoint : l.Disjoint r

/-- Uniform polynomial-time extraction from the graph and three sets.
The only promises are nonempty availability and a route after deletion
of each available vertex. -/
def Extraction : Prop :=
  ∀ {X : Type} {x : X → Word} {n : X → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    {U S T : ∀ i, Finset (Fin (n i))},
    Can x (fun i => encode (G i)) →
    Can x (fun i => setCode (U i)) → Can x (fun i => setCode (S i)) →
    Can x (fun i => setCode (T i)) →
    (∀ i, (U i).Nonempty) → (∀ i, Avoids (G i) (U i) (S i) (T i)) →
    ∃ l r : ∀ i, List (Fin (n i)), Can x (fun i => pack vertexCode (l i)) ∧
      Can x (fun i => pack vertexCode (r i)) ∧
      ∀ i, Pair (G i) (U i) (S i) (T i) (l i) (r i)

end Planar.Stack.Menger
end

-- Planar.MachineFlow
section
/-!
# Decomposing an integral flow into edge-disjoint routes

The residual cut identity is sufficient to extract a route. After peeling
off the selected trail its value decreases by one. Thus two units of flow
give two disjoint sets of active labels, each carrying a route.
-/

namespace Planar.Stack.Cut.Network
open Relation
open scoped Classical
variable {V A : Type} (N : Network V A)

def Value (l : List A) (f : A → Prop) (k : ℤ) := ∀ S, N.Separates S →
  N.cost l (fun _ => False) S = k + N.cost l f S

def narrow (f : A → Prop) : Network V A := { N with active := fun a => N.active a ∧ f a }

def Supports (f : A → Prop) :=
  ReflTransGen (Arc N.tail N.head (N.narrow f).active) N.src N.dst

theorem supports_iff (f : A → Prop) :
    N.Supports f ↔ (N.narrow f).Route (fun _ => False) (N.narrow f).active := by
  have he : (N.narrow f).fromV (fun _ => False) = N.tail := by
    funext a
    simp [fromV, narrow]
  have he' : (N.narrow f).toV (fun _ => False) = N.head := by
    funext a
    simp [toV, narrow]
  rw [Route, he, he']
  rfl

theorem final_value (l : List A) (full : ∀ a, a ∈ l)
    (low : ∀ S, N.Separates S → 2 ≤ N.cost l (fun _ => False) S) :
    ∃ k : ℤ, 2 ≤ k ∧ N.Value l (N.final l) k := by
  obtain ⟨k, _, hc⟩ := N.flow_invariant l full l.length
  have hs := N.side_separates l full
  have hz := (N.closed_iff l full _ _).mp (N.side_closed l)
  have he := hc _ hs
  unfold final at hz
  rw [hz, add_zero] at he
  exact ⟨k, he ▸ low _ hs, hc⟩

theorem positive_route {l : List A} {f : A → Prop} {k : ℤ}
    (hv : N.Value l f k) (hk : 0 < k) : N.Supports f := by
  by_contra hn
  let S := ReflTransGen (Arc N.tail N.head (N.narrow f).active) N.src
  have hs : N.Separates S := ⟨.refl, hn⟩
  have sub : l.toFinset.filter (N.outgoing (fun _ => False) S) ⊆
      l.toFinset.filter (N.outgoing f S) := by
    intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    simp [outgoing, fromV, toV] at he
    have hna : ¬f a := fun h =>
      he.2.2 (ReflTransGen.tail he.2.1 ⟨a, ⟨he.1,h⟩, rfl, rfl⟩)
    exact Finset.mem_filter.mpr ⟨ha, by simpa [outgoing, fromV, toV, hna] using he⟩
  have hle : N.cost l (fun _ => False) S ≤ N.cost l f S :=
    Int.ofNat_le.mpr (Finset.card_le_card sub)
  have := hv S hs
  omega

noncomputable def peel (l : List A) (f : A → Prop) :=
  (N.narrow f).chosen (fun _ => False) l

def leftOver (l : List A) (f : A → Prop) (a : A) := f a ∧ ¬ N.peel l f a

theorem peel_le (l : List A) (f : A → Prop) : N.peel l f ≤ (N.narrow f).active :=
  (N.narrow f).chosen_active _ _

theorem peel_supports (l : List A) (f : A → Prop) (h : N.Supports f) :
    N.Supports (N.peel l f) := by
  have hr := (N.narrow f).reduce_route (fun _ => False) l (N.narrow f).active ((N.supports_iff f).mp h)
  rw [N.supports_iff]
  apply (N.narrow f).route_mono hr
  exact fun a ha => ⟨(N.peel_le l f a ha).1, ha⟩

theorem peel_cost (l : List A) (full : ∀ a, a ∈ l) (f : A → Prop) (h : N.Supports f)
    (S : V → Prop) (hs : N.Separates S) :
    N.cost l (N.leftOver l f) S - N.cost l f S = 1 := by
  let m := N.peel l f
  let g := N.leftOver l f
  have hm : m ≤ N.active := fun a ha => (N.peel_le l f a ha).1
  have heq : flip g m = f := by
    funext a
    apply propext
    by_cases ha : m a
    · have hfa := (N.peel_le l f a ha).2
      simp only [flip, g, leftOver, ← show m = N.peel l f from rfl, ha, hfa]
      tauto
    · simp [flip, g, leftOver, ← show m = N.peel l f from rfl, ha]
  obtain ⟨r, trail, nd, mem⟩ := (N.narrow f).chosen_trail (fun _ => False) l full
    ((N.supports_iff f).mp h)
  have he : l.toFinset.filter m = r.toFinset := by
    ext a
    simp [full, mem, m, peel]
  have hsum : ∑ a ∈ r.toFinset, (bit (S (N.fromV g a)) - bit (S (N.toV g a))) = 1 := by
    have ht := trail.balance nd S
    have ht' : ∑ a ∈ r.toFinset, (bit (S (N.tail a)) - bit (S (N.head a))) = 1 := by
      simpa [fromV, toV, narrow, bit, hs.1, hs.2] using ht
    rw [← ht']
    apply Finset.sum_congr rfl
    intro a ha
    have hg : ¬g a := fun hx => hx.2 ((mem a).mp (List.mem_toFinset.mp ha))
    simp [fromV, toV, hg]
  have hh : N.cost l g S - N.cost l (flip g m) S = 1 := by
    rw [cost_sum, cost_sum, ← Finset.sum_sub_distrib]
    simp_rw [N.delta g m hm]
    rw [← Finset.sum_filter, he, hsum]
  rw [heq] at hh
  exact hh

theorem peel_value {l : List A} (full : ∀ a, a ∈ l) {f : A → Prop} {k : ℤ}
    (hv : N.Value l f k) (hk : 0 < k) : N.Value l (N.leftOver l f) (k-1) := by
  intro S hs
  have := N.peel_cost l full f (N.positive_route hv hk) S hs
  rw [hv S hs]
  omega

noncomputable def first (l : List A) := N.peel l (N.final l)
noncomputable def second (l : List A) := N.leftOver l (N.final l)

theorem disjoint (l : List A) (a : A) (h : N.first l a) : ¬N.second l a :=
  fun hs => hs.2 h

theorem two (l : List A) (full : ∀ a, a ∈ l)
    (low : ∀ S, N.Separates S → 2 ≤ N.cost l (fun _ => False) S) :
    N.Supports (N.first l) ∧ N.Supports (N.second l) := by
  obtain ⟨k, hk, hv⟩ := N.final_value l full low
  have hp := N.positive_route hv (by omega)
  exact ⟨N.peel_supports l _ hp, N.positive_route (N.peel_value full hv (by omega)) (by omega)⟩

end Planar.Stack.Cut.Network
end

-- Planar.MachineMengerNetwork
section
/-!
# Vertex splitting for two disjoint paths

Each available vertex has an incoming and an outgoing copy joined by
one bridge arc. All arcs have unit capacity. Every arc touches an original
vertex, so two routes which avoid a common one-vertex obstruction force
each separating cut to contain at least two arcs. No large capacities are
needed.
-/

namespace Planar.Stack.Menger
open Cut Relation
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U S T : Finset V}

abbrev Node (V : Type) := Bool × Option V
abbrev Label (V : Type) := Node V × Node V

def source : Node V := (false, none)
def sink : Node V := (true, none)
def entry (a : V) : Node V := (false, some a)
def exit (a : V) : Node V := (true, some a)
def bridge (a : V) : Label V := (entry a, exit a)

def Enabled (G : SimpleGraph V) (U S T : Finset V) (e : Label V) : Prop :=
  (∃ a, a ∈ U ∧ a ∈ S ∧ e = (source, entry a)) ∨
  (∃ a, a ∈ U ∧ e = bridge a) ∨
  (∃ a b, a ∈ U ∧ b ∈ U ∧ G.Adj a b ∧ e = (exit a, entry b)) ∨
  (∃ a, a ∈ U ∧ a ∈ T ∧ e = (exit a, sink))

def net (G : SimpleGraph V) (U S T : Finset V) : Network (Node V) (Label V) where
  src := source
  dst := sink
  different := by simp [source, sink]
  tail := Prod.fst
  head := Prod.snd
  active := Enabled G U S T

def Touches (e : Label V) (z : V) := e.1.2 = some z ∨ e.2.2 = some z

omit [DecidableEq V] in
theorem touches {e : Label V} (h : Enabled G U S T e) : ∃ z ∈ U, Touches e z := by
  rcases h with ⟨a, ha, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a,b,ha,_,_,rfl⟩ | ⟨a,ha,_,rfl⟩
  · exact ⟨a,ha,.inr rfl⟩
  · exact ⟨a,ha,.inl rfl⟩
  · exact ⟨a,ha,.inl rfl⟩
  · exact ⟨a,ha,.inl rfl⟩

theorem crossing (h : Avoids G U S T) {P : Node V → Prop} (hp : (net G U S T).Separates P)
    (z : V) (hz : z ∈ U) :
    ∃ e, (net G U S T).outgoing (fun _ => False) P e ∧ ¬Touches e z := by
  by_contra hn
  have move (e : Label V) (he : Enabled G U S T e) (hf : ¬Touches e z) (hu : P e.1) :
      P e.2 := by
    by_contra hv
    apply hn
    refine ⟨e, ?_, hf⟩
    simpa [Network.outgoing, Network.fromV, Network.toV, net] using And.intro he (And.intro hu hv)
  obtain ⟨s, hs, t, ht, hsu, htu, path⟩ := h z hz
  have here (v : ↥(U.erase z)) : v.val ≠ z ∧ v.val ∈ U := Finset.mem_erase.mp v.property
  have cross (v : ↥(U.erase z)) (ha : P (entry v.val)) : P (exit v.val) :=
    move (bridge v.val) (.inr (.inl ⟨v.val,(here v).2,rfl⟩))
      (by simp [Touches, bridge, entry, exit, (here v).1]) ha
  have start : P (exit s) := by
    apply cross ⟨s,hsu⟩
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hsu
    exact move (source, entry s) (.inl ⟨s,hu,hs,rfl⟩)
      (by simp [Touches, source, entry, hne]) hp.1
  have walk (t' : ↥(U.erase z))
      (hr : ReflTransGen (G.induce (U.erase z : Set V)).Adj ⟨s,hsu⟩ t') : P (exit t'.val) := by
    induction hr with
    | refl => exact start
    | @tail a b _ hab ih =>
      apply cross b
      exact move (exit a.val,entry b.val)
        (.inr (.inr (.inl ⟨a.val,b.val,(here a).2,(here b).2,hab,rfl⟩)))
        (by simp [Touches, entry, exit, (here a).1, (here b).1]) ih
  have finish := walk ⟨t,htu⟩ (((G.induce _).reachable_iff_reflTransGen _ _).mp path)
  obtain ⟨hne,hu⟩ := Finset.mem_erase.mp htu
  exact hp.2 (move (exit t,sink) (.inr (.inr (.inr ⟨t,hu,ht,rfl⟩)))
    (by simp [Touches, exit, sink, hne]) finish)

private theorem two_arcs {W A : Type} (N : Network W A) (l : List A) (full : ∀ a, a ∈ l)
    (P : W → Prop) {a b : A} (ha : N.outgoing (fun _ => False) P a)
    (hb : N.outgoing (fun _ => False) P b) (hne : a ≠ b) :
    2 ≤ N.cost l (fun _ => False) P := by
  apply Int.ofNat_le.mpr
  exact Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),ha⟩,
    b, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),hb⟩, hne⟩

theorem low (h : Avoids G U S T) (hu : U.Nonempty) (l : List (Label V)) (full : ∀ a, a ∈ l)
    (P : Node V → Prop) (hp : (net G U S T).Separates P) :
    2 ≤ (net G U S T).cost l (fun _ => False) P := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨a,ha,_⟩ := crossing h hp z hz
  obtain ⟨v,hv,he⟩ := touches (show Enabled G U S T a from ha.1)
  obtain ⟨b,hb,hb'⟩ := crossing h hp v hv
  exact two_arcs _ l full P ha hb (fun h => hb' (h ▸ he))

end Planar.Stack.Menger
end

-- Planar.MachineHyper
section
/-!
# Hyperedge charges as directed cuts

A unit charge is paid when its support is hit and also missed. Either
condition can be made unconditional to implement one-sided charges.
Each charge has its own bridge, even for repeated supports. Additional
hard implications and prescribed lower and upper sets restrict the
feasible choices of sites.
-/

namespace Planar.Stack.Cut
open scoped Classical
variable {V A : Type}

theorem Network.cost_univ [Fintype A] (N : Network V A) (l : List A) (full : ∀ a, a ∈ l)
    (P : V → Prop) : N.cost l (fun _ => False) P =
      ∑ a, bit (N.active a ∧ P (N.tail a) ∧ ¬P (N.head a)) := by
  have he : l.toFinset = Finset.univ := by ext; simp [full]
  rw [cost_sum,he]
  simp [outgoing,fromV,toV]

structure Bill (V : Type) where
  sites : Finset V
  forceIn : Bool
  forceOut : Bool

namespace Bill

def Hit (b : Bill V) (X : Finset V) := b.forceIn = true ∨ ∃ v ∈ b.sites, v ∈ X
def Miss (b : Bill V) (X : Finset V) := b.forceOut = true ∨ ∃ v ∈ b.sites, v ∉ X
noncomputable def fee (X : Finset V) (b : Bill V) := bit (b.Hit X ∧ b.Miss X)

end Bill

namespace Hyper

abbrev Node (V : Type) (n : ℕ) := V ⊕ Menger.Node (Fin n)

variable {n : ℕ}

def source : Node V n := .inr Menger.source
def sink : Node V n := .inr Menger.sink
def site (a : V) : Node V n := .inl a
def entry (a : Fin n) : Node V n := .inr (Menger.entry a)
def exit (a : Fin n) : Node V n := .inr (Menger.exit a)

def net (V : Type) (n : ℕ) : Network (Node V n) (Fin n) where
  src := source
  dst := sink
  different := by simp [source,sink,Menger.source,Menger.sink]
  tail := entry
  head := exit
  active := fun _ => True

def Allowed (R : V → V → Prop) (L U X : Finset V) :=
  L ⊆ X ∧ X ⊆ U ∧ Respects R (fun v => v ∈ X)

def rules (R : V → V → Prop) (L U : Finset V) (B : Fin n → Bill V) (u v : Node V n) :=
  (∃ i ∈ L, (u,v) = (source,site i)) ∨
  (∃ i, i ∉ U ∧ (u,v) = (site i,sink)) ∨
  (∃ i j, R i j ∧ (u,v) = (site i,site j)) ∨
  (∃ a, (B a).forceIn = true ∧ (u,v) = (source,entry a)) ∨
  (∃ a, (B a).forceOut = true ∧ (u,v) = (exit a,sink)) ∨
  (∃ a i, i ∈ (B a).sites ∧ (u,v) = (site i,entry a)) ∨
  (∃ a i, i ∈ (B a).sites ∧ (u,v) = (exit a,site i))

def mark (B : Fin n → Bill V) (X : Finset V) : Node V n → Prop
  | .inl i => i ∈ X
  | .inr (false,none) => True
  | .inr (true,none) => False
  | .inr (false,some a) => (B a).Hit X
  | .inr (true,some a) => ¬(B a).Miss X

variable {R : V → V → Prop} {L U X : Finset V} {B : Fin n → Bill V} {P : Node V n → Prop}

theorem mark_legal (B : Fin n → Bill V) (h : Allowed R L U X) :
    Legal source sink (rules R L U B) (mark B X) := by
  refine ⟨⟨True.intro,id⟩,?_⟩
  intro u v hr hv
  rcases hr with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ | ⟨i,j,hij,e⟩ | ⟨a,ha,e⟩ | ⟨a,ha,e⟩ |
    ⟨a,i,hi,e⟩ | ⟨a,i,hi,e⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h.1 hi
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hi (h.2.1 hv)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h.2.2 i j hij hv
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inl ha
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hv (.inl ha)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact Or.inr ⟨i,hi,hv⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change i ∈ X
    by_contra hn
    exact hv (.inr ⟨i,hi,hn⟩)

noncomputable def price (B : Fin n → Bill V) (X : Finset V) := ∑ a, Bill.fee X (B a)

theorem mark_cost (l : List (Fin n)) (full : ∀ a, a ∈ l) (B : Fin n → Bill V)
    (X : Finset V) :
    (net V n).cost l (fun _ => False) (mark B X) = price B X := by
  rw [Network.cost_univ _ l full]
  simp [price,net,entry,exit,Menger.entry,Menger.exit,mark,Bill.fee]

variable [Fintype V]

noncomputable def decode (P : Node V n → Prop) := Finset.univ.filter (fun v => P (site v))

@[simp] theorem mem_decode {v : V} : v ∈ decode P ↔ P (site v) := by simp [decode]

@[simp] theorem decode_mark (B : Fin n → Bill V) (X : Finset V) : decode (mark B X) = X := by
  ext v
  rw [mem_decode]
  rfl

theorem allowed (h : Legal source sink (rules R L U B) P) : Allowed R L U (decode P) := by
  refine ⟨fun i hi => mem_decode.mpr (h.2 _ _ (.inl ⟨i,hi,rfl⟩) h.1.1),?_,?_⟩
  · intro i hi
    by_contra hn
    exact h.1.2 (h.2 _ _ (.inr (.inl ⟨i,hn,rfl⟩)) (mem_decode.mp hi))
  · intro i j hij hi
    exact mem_decode.mpr (h.2 _ _ (.inr (.inr (.inl ⟨i,j,hij,rfl⟩))) (mem_decode.mp hi))

theorem paid (h : Legal source sink (rules R L U B) P) (a : Fin n)
    (hp : (B a).Hit (decode P) ∧ (B a).Miss (decode P)) : P (entry a) ∧ ¬ P (exit a) := by
  constructor
  · rcases hp.1 with h₁ | ⟨i,hi,hm⟩
    · exact h.2 _ _ (.inr (.inr (.inr (.inl ⟨a,h₁,rfl⟩)))) h.1.1
    · exact h.2 _ _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,i,hi,rfl⟩)))))) (mem_decode.mp hm)
  · intro he
    rcases hp.2 with h₂ | ⟨i,hi,hn⟩
    · exact h.1.2 (h.2 _ _ (.inr (.inr (.inr (.inr (.inl ⟨a,h₂,rfl⟩))))) he)
    · exact hn (mem_decode.mpr
        (h.2 _ _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,i,hi,rfl⟩)))))) he))

theorem decode_le (l : List (Fin n)) (full : ∀ a, a ∈ l)
    (h : Legal source sink (rules R L U B) P) :
    price B (decode P) ≤ (net V n).cost l (fun _ => False) P := by
  rw [Network.cost_univ _ l full]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : (B a).Hit (decode P) ∧ (B a).Miss (decode P)
  · have hh : (net V n).active a ∧ P ((net V n).tail a) ∧ ¬ P ((net V n).head a) :=
      ⟨True.intro,paid h a ha⟩
    simp [Bill.fee,bit,ha,hh]
  · rw [Bill.fee, bit, if_neg ha]
    unfold bit
    split <;> decide

end Hyper
end Planar.Stack.Cut
end

-- Planar.MachineFold
section
/-!
# Right-to-left folds and evolving lists

A right fold may inspect the original argument, the next item and the
value accumulated from the suffix. Its bound is checked on sublists of
the supplied list. For dynamic tables a bound on the number of records
and on the length of one record suffices, even if the set of records
changes from round to round.
-/

namespace Planar.Stack
variable {X α : Type} {x : X → Word} {A : X → Type}

theorem Pack.sublist (f : α → Word) {l r : List α} (h : List.Sublist l r) :
    (pack f l).length ≤ (pack f r).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [Pack.cons, length_pair]; omega
  | cons_cons _ _ ih => rw [Pack.cons, Pack.cons, length_pair, length_pair]; omega

theorem Pack.reverse (f : α → Word) (l : List α) :
    (pack f l.reverse).length = (pack f l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, Pack.append, List.length_append, ih, Pack.cons, Pack.cons,
      length_pair, length_pair, Pack.nil, List.length_nil]
    omega

/-- An item and an accumulator suffix from the same list. -/
structure FoldInput (l : ∀ i, List (A i)) where
  arg : X
  val : A arg
  rest : List (A arg)
  mem : val ∈ l arg
  sub : List.Sublist rest (l arg)

def foldWord (x : X → Word) (repr : ∀ i, A i → Word) (l : ∀ i, List (A i))
    (f : ∀ i, List (A i) → Word) (e : FoldInput l) :=
  pair (x e.arg) (pair (repr e.arg e.val) (f e.arg e.rest))

namespace Can
open Planar.Stack.Bound
variable {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

theorem reverseList (h : Can x (fun i => pack (repr i) (l i))) :
    Can x (fun i => pack (repr i) (l i).reverse) := by
  let s := fun i t => pack (repr i) ((l i).take t).reverse
  have hr : Can x (fun i => s i (count l i)) := by
    refine scanList l repr s h (const x []) ?_ ?_
    · have h₀ := refl (fun r : Tick (count l) =>
        Stack.pair (x r.arg) (Stack.pair (repr r.arg (atTick l r)) (s r.arg r.time)))
      apply (h₀.snd.fst.pair h₀.snd.snd).congr
      intro r
      simp only [s, List.take_succ_eq_append_getElem r.valid, List.reverse_append,
        List.reverse_singleton, List.singleton_append, Pack.cons]
      rfl
    · obtain ⟨p, hp⟩ := h.length
      refine ⟨p, ?_⟩
      intro i t _
      simp only [s, Pack.reverse]
      exact (Pack.sublist _ (List.take_sublist _ _)).trans (hp i)
  simpa only [s, count, List.take_length] using hr

theorem foldRight (h : Can x (fun i => pack (repr i) (l i)))
    (f : ∀ i, List (A i) → Word)
    (start : Can x (fun i => f i []))
    (step : Can (foldWord x repr l f) (fun e => f e.arg (e.val :: e.rest)))
    (space : ∃ p : Bound, ∀ i u, List.Sublist u (l i) → (f i u).length ≤ p (x i).length) :
    Can x (fun i => f i (l i)) := by
  let items := fun i => (l i).reverse
  let prev := fun i t => ((items i).take t).reverse
  have sub (i t) : List.Sublist (prev i t) (l i) := by
    simpa only [items, List.reverse_reverse] using (List.take_sublist t (items i)).reverse
  let e := fun r : Tick (count items) =>
    (⟨r.arg, atTick items r, prev r.arg r.time, List.mem_reverse.mp (atTick_mem items r),
      sub r.arg r.time⟩ : FoldInput l)
  have hr : Can x (fun i => f i (prev i (count items i))) := by
    refine scanList items repr (fun i t => f i (prev i t)) h.reverseList start ?_ ?_
    · apply (step.reindex e).congr
      intro r
      simp only [e, prev, List.take_succ_eq_append_getElem r.valid, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      rfl
    · obtain ⟨p, hp⟩ := space
      exact ⟨p, fun i t _ => hp _ _ (sub i t)⟩
  simpa only [prev, count, items, List.take_length, List.reverse_reverse] using hr

theorem rounds (s : ∀ i, ℕ → List (A i)) (repr : ∀ i, A i → Word) (k : X → ℕ)
    (steps : Can x (fun i => unary (k i)))
    (start : Can x (fun i => pack (repr i) (s i 0)))
    (step : Can (fun r : Tick k => Stack.pair (x r.arg) (pack (repr r.arg) (s r.arg r.time)))
      (fun r => pack (repr r.arg) (s r.arg (r.time + 1))))
    (rows : ∃ p : Bound, ∀ i t, t ≤ k i → (s i t).length ≤ p (x i).length)
    (cells : ∃ q : Bound, ∀ i t, t ≤ k i → ∀ a ∈ s i t, (repr i a).length ≤ q (x i).length) :
    Can x (fun i => pack (repr i) (s i (k i))) := by
  let state := fun i t => Stack.pair (x i) (pack (repr i) (s i t))
  have hr : Can x (fun i => state i (k i)) := by
    have h := refl (fun r : Tick k => Stack.pair (x r.arg) (pack (repr r.arg) (s r.arg r.time)))
    refine repeatN k state steps ((refl x).pair start) (h.fst.pair step) ?_
    obtain ⟨p, hp⟩ := rows
    obtain ⟨q, hq⟩ := cells
    refine ⟨2 * size + p * (2 * q + 1) + 1, ?_⟩
    intro i t ht
    simp only [state, length_pair, eval_add, eval_num, eval_mul, eval_size]
    have h₁ := Pack.upper (repr i) (s i t) _ (hq i t ht)
    exact Nat.succ_le_succ (Nat.add_le_add_left
      (h₁.trans (Nat.mul_le_mul_right _ (hp i t ht))) _)
  exact hr.snd

end Can
end Planar.Stack
end

-- Planar.MachineSubset
section
/-!
# Duplicate removal and subset enumeration

Powersets are generated only with an explicit bound on the number of
subsets. Thus a logarithmic number of pins is sufficient, while no
powerset of the whole graph is implicit in these rules.
-/

namespace Planar.Stack
variable {X : Type} {x : X → Word} {A : X → Type}
  {repr : ∀ i, A i → Word} {l : ∀ i, List (A i)}

namespace Can
open Planar.Stack.Bound

theorem dedup [∀ i, DecidableEq (A i)] (h : Can x (fun i => pack (repr i) (l i)))
    (inj : ∀ i, Function.Injective (repr i)) :
    Can x (fun i => pack (repr i) (l i).dedup) := by
  let f := fun i (r : List (A i)) => pack (repr i) r.dedup
  refine h.foldRight f (const _ []) ?_ ?_
  · have h₀ := Can.refl (foldWord x repr l f)
    have ht : Can (foldWord x repr l f)
        (fun e => Stack.pair (repr e.arg e.val) (pack (repr e.arg) e.rest.dedup)) := h₀.snd
    have hm := Decides.mem (a := fun e : FoldInput l => e.val)
      (repr := fun e => repr e.arg) (l := fun e => e.rest.dedup) (fun e => inj e.arg)
      ht.fst ht.snd
    apply (hm.ite ht.snd ht).congr
    intro e
    unfold f
    rw [List.dedup_cons']
    split <;> rfl
  · obtain ⟨p, hp⟩ := h.length
    exact ⟨p, fun i r hs => (Pack.sublist (repr i) ((List.dedup_sublist r).trans hs)).trans (hp i)⟩

theorem sublists (h : Can x (fun i => pack (repr i) (l i)))
    (small : ∃ p : Bound, ∀ i, 2 ^ (l i).length ≤ p (x i).length) :
    Can x (fun i => pack (pack (repr i)) (l i).sublists') := by
  let f := fun i (r : List (A i)) => pack (pack (repr i)) r.sublists'
  refine h.foldRight f (const _ [false]) ?_ ?_
  · let arg := fun e : FoldInput l => e.arg
    let code := fun e : FoldInput l => pack (repr (arg e))
    let prev := fun e : FoldInput l => e.rest.sublists'
    let src := foldWord x repr l f
    have ht : Can src (fun e => Stack.pair (repr e.arg e.val) (pack (code e) (prev e))) :=
      (Can.refl src).snd
    have hm := ht.snd.mapList (B := fun e => List (A (arg e))) code
      (fun e r => e.val :: r)
      (((Can.outer src code prev).trans (ht.fst.reindex Entry.arg)).pair (Can.item src code prev))
    apply (ht.snd.append hm).congr
    intro e
    simp only [f, List.sublists'_cons, Pack.append, code, prev, arg]
  · obtain ⟨p, hp⟩ := small
    obtain ⟨q, hq⟩ := h.length
    refine ⟨p * (2 * q + 1), ?_⟩
    intro i r hs
    have hm : r.sublists'.length ≤ p (x i).length := by
      rw [List.length_sublists']
      exact (Nat.pow_le_pow_right (by decide) hs.length_le).trans (hp i)
    simp only [f, eval_mul, eval_add, eval_num]
    refine (Pack.upper _ _ (q (x i).length) ?_).trans (Nat.mul_le_mul_right _ hm)
    intro a ha
    exact (Pack.sublist _ ((List.mem_sublists'.mp ha).trans hs)).trans (hq i)

end Can

end Planar.Stack
end

-- Planar.MachinePower
section
/-!
# Powerset domains for small universes

A subset is named by its ordinary table of selected elements. The
subsequence enumeration yields every subset exactly once. An explicit
polynomial majorant for the cardinality of the powerset is required.
-/

namespace Planar.Stack
open scoped Classical
variable {X α : Type} {x : X → Word} {A : X → Type}

theorem Pack.congr {f g : α → Word} {l : List α} (e : ∀ a ∈ l, f a = g a) :
    pack f l = pack g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Pack.cons, Pack.cons, e a List.mem_cons_self, ih (fun b hb => e b (List.mem_cons_of_mem _ hb))]

private theorem filter_eq_sublist {l r : List α} (h : List.Sublist l r) (nd : r.Nodup)
    (p : α → Bool) (test : ∀ a ∈ r, p a = true ↔ a ∈ l) : r.filter p = l := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    have hh : ¬p a = true := fun he => hn (h.subset ((test a List.mem_cons_self).mp he))
    rw [List.filter_cons_of_neg hh]
    exact ih nd (fun b hb => test b (List.mem_cons_of_mem _ hb))
  | cons_cons a h ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    have hh := (test a List.mem_cons_self).mpr List.mem_cons_self
    rw [List.filter_cons_of_pos hh]
    refine congrArg (List.cons a) (ih nd ?_)
    intro b hb
    have ne : b ≠ a := by rintro rfl; exact hn hb
    simpa [ne] using test b (List.mem_cons_of_mem a hb)

namespace Domain

noncomputable def subsetCode (d : Domain x A) (i : X) (s : Finset (A i)) :=
  d.table i (fun a => a ∈ s)

theorem subsetCode_injective (d : Domain x A) (i : X) : Function.Injective (d.subsetCode i) := by
  intro s t h
  have he := Pack.injective (d.inj i) h
  ext a
  exact (d.mem_selected i (fun a => a ∈ s) a).symm.trans
    ((congrArg (fun r => a ∈ r) he).to_iff.trans (d.mem_selected i (fun a => a ∈ t) a))

private theorem selected_sublist (d : Domain x A) (i : X) (r : List (A i))
    (hr : r ∈ (d.rows i).sublists') :
    d.selected i (fun a => a ∈ r.toFinset) = r := by
  unfold selected
  exact filter_eq_sublist (List.mem_sublists'.mp hr) (d.nodup i) _ (by intro a _; simp)

noncomputable def powerset (d : Domain x A)
    (small : ∃ p : Bound, ∀ i, 2 ^ (d.rows i).length ≤ p (x i).length) :
    Domain x (fun i => Finset (A i)) where
  code := d.subsetCode
  inj := d.subsetCode_injective
  rows := fun i => (d.rows i).sublists'.map List.toFinset
  covers := by
    intro i s
    exact List.mem_map.mpr ⟨d.selected i (fun a => a ∈ s),
      List.mem_sublists'.mpr List.filter_sublist, by ext a; simp⟩
  nodup := by
    intro i
    refine (List.nodup_sublists'.mpr (d.nodup i)).map_on ?_
    intro r hr s hs he
    have e := d.selected_sublist i r hr
    rw [he, d.selected_sublist i s hs] at e
    exact e.symm
  listed := by
    apply (d.listed.sublists small).congr
    intro i
    rw [Pack.map]
    apply Pack.congr
    intro r hr
    unfold subsetCode table
    rw [d.selected_sublist i r hr]

end Domain
end Planar.Stack
end

-- Planar.MachineFixedPoint
section
/-!
# Monotone least fixed points

Each nonstationary round starting at the empty table must add a row.
The length of the domain enumeration is therefore a sufficient clock.
The rule uses only simultaneous updates of the current table.
-/

namespace Planar.Stack
variable {X α : Type} {x : X → Word} {A : X → Type}

def Sat (f : (α → Prop) → α → Prop) (a : α) : Prop :=
  ∀ p : α → Prop, (∀ b, f p b → p b) → p a

private theorem fixed_round (l : List α) (full : ∀ a, a ∈ l)
    (f : (α → Prop) → α → Prop) (mono : Monotone f) :
    f (f^[l.length] (fun _ => False)) = f^[l.length] (fun _ => False) := by
  classical
  let s := fun n : ℕ => f^[n] (fun _ => False)
  let pool := fun n => l.toFinset.filter (s n)
  have mem (n : ℕ) (a : α) : a ∈ pool n ↔ s n a := by simp [pool, full]
  have next (n : ℕ) : s (n + 1) = f (s n) := Function.iterate_succ_apply' _ _ _
  have incl (n : ℕ) : s n ≤ s (n + 1) := by
    induction n with
    | zero => exact fun _ h => False.elim h
    | succ n ih =>
      rw [next (n + 1), next n]
      rw [next] at ih
      exact mono ih
  have grow (n : ℕ) (hn : s n ≠ s (n + 1)) : (pool n).card < (pool (n + 1)).card := by
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · exact fun a ha => (mem _ _).mpr (incl n a ((mem _ _).mp ha))
    · intro sub
      apply hn
      funext a
      exact propext ⟨incl n a, fun ha => (mem _ _).mp (sub ((mem _ _).mpr ha))⟩
  have many (n : ℕ) (hn : s n ≠ s (n + 1)) : n + 1 ≤ (pool (n + 1)).card := by
    induction n with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (grow 0 hn)
    | succ n ih =>
      have prev : s n ≠ s (n + 1) := by
        intro he
        exact hn ((next n).trans ((congrArg f he).trans (next (n + 1)).symm))
      exact lt_of_le_of_lt (ih prev) (grow (n + 1) hn)
  change f (s l.length) = s l.length
  rw [← next]
  by_contra hn
  have lower := many l.length (Ne.symm hn)
  have upper : (pool (l.length + 1)).card ≤ l.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  omega

theorem sat_eq_iterate (l : List α) (full : ∀ a, a ∈ l)
    (f : (α → Prop) → α → Prop) (mono : Monotone f) :
    Sat f = f^[l.length] (fun _ => False) := by
  have fix := fixed_round l full f mono
  funext a
  apply propext
  constructor
  · intro h
    exact h _ (fun b hb => (congrFun fix b).mp hb)
  · intro ha p hp
    have le (n : ℕ) : f^[n] (fun _ => False) ≤ p := by
      induction n with
      | zero => exact fun _ h => False.elim h
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact fun b h => hp b (mono ih b h)
    exact le l.length a ha

namespace Domain

theorem saturate (d : Domain x A) (f : ∀ i, (A i → Prop) → A i → Prop)
    (mono : ∀ i, Monotone (f i))
    (hf : Decides d.updateWord (fun u => f u.arg u.old u.cell)) :
    Can x (fun i => d.table i (Sat (f i))) := by
  apply (d.iterate (fun _ _ => False) f d.listed.listLength d.empty hf).congr
  intro i
  rw [sat_eq_iterate (d.rows i) (d.covers i) _ (mono i)]

end Domain
end Planar.Stack
end

-- Planar.MachineReach
section
/-!
# Reachability by simultaneous table updates

We use a single table indexed by vertices. Its fixed point contains
the source and is closed under one more edge. The rule applies to any
computable relation on a polynomial domain and in particular to adjacency
in the input graph.
-/

namespace Planar.Stack
open Relation OMA.S_b2_tcs_0771
open scoped Classical
variable {X Y α : Type} {x : X → Word} {y : Y → Word} {A : X → Type}

private def expand (r : α → α → Prop) (s : α) (p : α → Prop) (v : α) :=
  v = s ∨ ∃ u, p u ∧ r u v

private theorem expand_mono (r : α → α → Prop) (s : α) : Monotone (expand r s) := by
  intro p q hp v h
  rcases h with h | ⟨u, hu, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hp u hu, he⟩

private theorem sat_expand (r : α → α → Prop) (s : α) :
    Sat (expand r s) = ReflTransGen r s := by
  funext v
  apply propext
  constructor
  · intro h
    apply h (ReflTransGen r s)
    rintro u (rfl | ⟨w, hw, he⟩)
    · exact .refl
    · exact hw.tail he
  · intro h p hp
    induction h with
    | refl => exact hp _ (Or.inl rfl)
    | tail _ he ih => exact hp _ (Or.inr ⟨_, ih, he⟩)

namespace Domain

theorem ask (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun u => p u.1 u.2))
    (arg : Y → X) (a : ∀ j, A (arg j))
    (hx : Can y (fun j => x (arg j))) (ha : Can y (fun j => d.code (arg j) (a j))) :
    Decides y (fun j => p (arg j) (a j)) :=
  (test.reindex (fun j => (⟨arg j, a j⟩ : Σ i, A i))).after (hx.pair ha)

theorem reach (d : Domain x A) (r : ∀ i, A i → A i → Prop) (s : ∀ i, A i)
    (source : Can x (fun i => d.code i (s i)))
    (test : Decides (d.product d).bind (fun u => r u.1 u.2.1 u.2.2)) :
    Can x (fun i => d.table i (ReflTransGen (r i) (s i))) := by
  let f := fun i => expand (r i) (s i)
  have update : Decides d.updateWord (fun u => f u.arg u.old u.cell) := by
    have hs := d.updateOuter.trans (source.reindex Update.arg)
    have h₀ : Decides d.updateWord (fun u => u.cell = s u.arg) :=
      (d.updateCell.eq hs).decides (by intro u; simp [(d.inj u.arg).eq_iff])
    let e := d.pull Update.arg d.updateOuter
    have h₁ : Decides d.updateWord (fun u => ∃ a, u.old a ∧ r u.arg a u.cell) := by
      apply e.ex (fun u a => u.old a ∧ r u.arg a u.cell)
      have old := d.lookup (arg := fun u : Σ j : Update A, A j.arg => u.1.arg)
        (p := fun u => u.1.old) (a := Sigma.snd) (e.lift d.updateOld) e.var
      have edge := (d.product d).ask (fun i a => r i a.1 a.2) test
        (fun u : Σ j : Update A, A j.arg => u.1.arg) (fun u => (u.2, u.1.cell))
        (e.lift d.updateOuter) (e.var.pair (e.lift d.updateCell))
      exact old.and edge
    exact h₀.or h₁
  apply (d.saturate f (fun _ => expand_mono _ _) update).congr
  intro i
  rw [show f i = expand (r i) (s i) from rfl, sat_expand]

theorem reachable (d : Domain x A) (r : ∀ i, A i → A i → Prop) (s t : ∀ i, A i)
    (source : Can x (fun i => d.code i (s i))) (target : Can x (fun i => d.code i (t i)))
    (test : Decides (d.product d).bind (fun u => r u.1 u.2.1 u.2.2)) :
    Decides x (fun i => ReflTransGen (r i) (s i) (t i)) :=
  d.lookup (arg := id) (p := fun i => ReflTransGen (r i) (s i)) (a := t)
    (d.reach r s source test) target

end Domain

theorem Can.reachable {n : X → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) {a b : ∀ i, Fin (n i)}
    (ha : Can x (fun i => vertexCode (a i))) (hb : Can x (fun i => vertexCode (b i))) :
    Decides x (fun i => (G i).Reachable (a i) (b i)) := by
  let d := Domain.fin (Can.graphParts G hg).fst
  let e := d.product d
  have hc : Can e.bind (fun u => Stack.pair (vertexCode u.2.1) (vertexCode u.2.2)) := e.var
  have he : Decides e.bind (fun u => (G u.1).Adj u.2.1 u.2.2) :=
    Can.adj (n := fun u : Σ i, Fin (n i) × Fin (n i) => n u.1) (fun u => G u.1) (e.lift hg)
      (a := fun u => u.2.1) (b := fun u => u.2.2) hc.fst hc.snd
  exact (d.reachable (fun i => (G i).Adj) a b ha hb he).congr
    (fun i => ((G i).reachable_iff_reflTransGen _ _).symm)

end Planar.Stack
end

-- Planar.MachineAccumulator
section
/-!
# Table accumulators

Sequential updates use the same domain and state code as simultaneous
updates. At each step the old table and the current label are available.
A table occupying a subset of a polynomial domain has an automatic size
bound at every step.
-/

namespace Planar.Stack
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {A B : X → Type}

namespace Domain

theorem pairVar (d : Domain x A) (e : Domain x B) :
    Can (d.product e).bind (fun u => pair (d.code u.1 u.2.1) (e.code u.1 u.2.2)) :=
  (d.product e).var

theorem fetch (d : Domain x A) {z : (Σ i, A i) → Word} (h : Can d.bind z)
    (arg : Y → X) (a : ∀ j, A (arg j))
    (hx : Can y (fun j => x (arg j))) (ha : Can y (fun j => d.code (arg j) (a j))) :
    Can y (fun j => z ⟨arg j, a j⟩) :=
  (hx.pair ha).trans (h.reindex (fun j => (⟨arg j, a j⟩ : Σ i, A i)))

theorem eq (d : Domain x A) (arg : Y → X) {a b : ∀ j, A (arg j)}
    (ha : Can y (fun j => d.code (arg j) (a j)))
    (hb : Can y (fun j => d.code (arg j) (b j))) :
    Decides y (fun j => a j = b j) :=
  (ha.eq hb).decides (by intro j; simp [(d.inj _).eq_iff])

theorem iterateTables (d : Domain x A) (p : ∀ i, A i → Prop)
    (f : ∀ i, (A i → Prop) → A i → Prop) {n : X → ℕ}
    (hn : Can x (fun i => unary (n i))) (hp : Can x (fun i => d.table i (p i)))
    (hf : Can d.updateWord (fun u => d.table u.arg (f u.arg u.old))) :
    Can x (fun i => d.table i ((f i)^[n i] (p i))) := by
  apply d.iterate p f hn hp
  exact d.lookup (arg := Update.arg) (p := fun u => f u.arg u.old)
    (a := Update.cell) hf d.updateCell

theorem fold (d : Domain x A) (p : ∀ i, A i → Prop)
    (f : ∀ i, (A i → Prop) → A i → A i → Prop)
    (hp : Can x (fun i => d.table i (p i)))
    (hf : Can d.updateWord (fun u => d.table u.arg (f u.arg u.old u.cell))) :
    Can x (fun i => d.table i ((d.rows i).foldl (f i) (p i))) := by
  let old := fun i t => ((d.rows i).take t).foldl (f i) (p i)
  let state := fun i t => d.table i (old i t)
  have he : Can x (fun i => state i (count d.rows i)) := by
    refine Can.scanList d.rows d.code state d.listed hp ?_ ?_
    · have h := Can.refl (fun r : Tick (count d.rows) =>
        pair (x r.arg) (pair (d.code r.arg (atTick d.rows r)) (state r.arg r.time)))
      let arg := fun r : Tick (count d.rows) =>
        (⟨r.arg, old r.arg r.time, atTick d.rows r⟩ : Update A)
      apply (((h.fst.pair h.snd.snd).pair h.snd.fst).trans (hf.reindex arg)).congr
      intro r
      simp only [arg, old, state, List.take_succ_eq_append_getElem r.valid,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    · obtain ⟨q, hq⟩ := d.listed.length
      exact ⟨q, fun i _ _ => (d.table_le _ _).trans (hq i)⟩
  simpa only [state, old, count, List.take_length] using he

end Domain
end Planar.Stack
end
