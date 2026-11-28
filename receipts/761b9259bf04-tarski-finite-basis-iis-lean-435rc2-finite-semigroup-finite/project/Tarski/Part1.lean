module
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.FinRange
public import Std

@[expose] public section

set_option maxErrors 1000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

theorem p455MapFinRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/- Begin Problem455MachineLocal (from finite-semigroup-identity-bases). -/
section




namespace P455MachineLocal

inductive Direction | left | stay | right
  deriving DecidableEq

structure Ins (A Q : Type) where
  state : Q
  symbol : A
  dir : Direction
  deriving DecidableEq

structure Cell (A Q : Type) where
  sym : A
  head : Option Q
  deriving DecidableEq

def action (d : Q→A→Ins A Q) (c : Cell A Q) := c.head.map fun q=>d q c.sym

def sends (i : Ins A Q) (toward : Direction) : Option Q := if i.dir=toward then some i.state else none

def update (d : Q→A→Ins A Q) (l : Option (Cell A Q)) (c : Cell A Q) (r : Option (Cell A Q)) :
    Option (Cell A Q) :=
  match l.bind (action d), action d c, r.bind (action d) with
  | none,none,none => some ⟨c.sym,none⟩
  | some a,none,none => some ⟨c.sym,sends a .right⟩
  | none,none,some a => some ⟨c.sym,sends a .left⟩
  | none,some a,none =>
    if (a.dir=.left ∧ l.isNone=true) ∨ (a.dir=.right ∧ r.isNone=true) then none
    else some ⟨a.symbol,sends a .stay⟩
  | _,_,_ => none

def atCell (tape : Nat→A) (p : Nat) (q : Q) (x : Nat) : Cell A Q :=
  ⟨tape x,if x=p then some q else none⟩

def leftOf (row : Nat→α) (x : Nat) := if x=0 then none else some (row (x-1))
def rightOf (row : Nat→α) (w x : Nat) := if x+1=w then none else some (row (x+1))

def exits (dir : Direction) (w p : Nat) : Prop :=
  (dir=.left ∧ p=0) ∨ (dir=.right ∧ p+1=w)

instance (dir : Direction) (w p : Nat) : Decidable (exits dir w p) := by unfold exits; infer_instance

def dest (dir : Direction) (p : Nat) : Nat :=
  match dir with | .left => p-1 | .stay => p | .right => p+1

def writeAt (tape : Nat→A) (p : Nat) (a : A) (x : Nat) := if x=p then a else tape x

theorem center_action (d : Q→A→Ins A Q) (tape : Nat→A) (p : Nat) (q : Q) (x : Nat) :
    action d (atCell tape p q x) = if x=p then some (d q (tape p)) else none := by
  by_cases e : x=p <;> simp [action,atCell,e]

theorem left_action (d : Q→A→Ins A Q) (tape : Nat→A) (p : Nat) (q : Q) (x : Nat) :
    (leftOf (atCell tape p q) x).bind (action d) =
      if x=p+1 then some (d q (tape p)) else none := by
  by_cases e : x=0
  · subst x; simp [leftOf]
  · have eq : (x-1=p) ↔ x=p+1 := by omega
    simp [leftOf,e,center_action,eq]

theorem right_action (d : Q→A→Ins A Q) (tape : Nat→A) (p w : Nat) (hp : p<w) (q : Q) (x : Nat) :
    (rightOf (atCell tape p q) w x).bind (action d) =
      if x+1=p then some (d q (tape p)) else none := by
  by_cases e : x+1=w
  · simp [rightOf,e,show w≠p by omega]
  · simp [rightOf,e,center_action]

theorem left_boundary (row : Nat→α) (x : Nat) : (leftOf row x).isNone=true ↔ x=0 := by
  by_cases e : x=0 <;> simp [leftOf,e]

theorem right_boundary (row : Nat→α) (w x : Nat) : (rightOf row w x).isNone=true ↔ x+1=w := by
  by_cases e : x+1=w <;> simp [rightOf,e]

/-- When an entire bounded row has one head, the local rule at that head
is defined precisely when the physical move remains in the interval. -/
theorem defined_at_head (d : Q→A→Ins A Q) (tape : Nat→A) (w p : Nat) (q : Q) (hp : p<w) :
    update d (leftOf (atCell tape p q) p) (atCell tape p q p) (rightOf (atCell tape p q) w p)=none
      ↔ exits (d q (tape p)).dir w p := by
  unfold update
  rw [left_action,right_action _ _ _ _ hp,center_action]
  simp only [if_neg (show p≠p+1 by omega),if_neg (show p+1≠p by omega),if_pos rfl]
  simp only [left_boundary,right_boundary]
  change (if exits (d q (tape p)).dir w p then _ else _) = none ↔ _
  by_cases e : exits (d q (tape p)).dir w p <;> simp [e]

/-- Every cell of a nonescaping row has its exact next physical value. -/
theorem local_step (d : Q→A→Ins A Q) (tape : Nat→A) (w p : Nat) (q : Q)
    (hp : p<w) (safe : ¬exits (d q (tape p)).dir w p) (x : Nat) (hx : x<w) :
    let i := d q (tape p)
    update d (leftOf (atCell tape p q) x) (atCell tape p q x) (rightOf (atCell tape p q) w x)=
      some (atCell (writeAt tape p i.symbol) (dest i.dir p) i.state x) := by
  dsimp only
  unfold update
  rw [left_action,right_action _ _ _ _ hp,center_action]
  by_cases cp : x=p
  · subst x
    simp only [if_neg (show p≠p+1 by omega),if_neg (show p+1≠p by omega),if_pos rfl]
    change (if ((d q (tape p)).dir=.left ∧ (leftOf (atCell tape p q) p).isNone=true) ∨
      ((d q (tape p)).dir=.right ∧ (rightOf (atCell tape p q) w p).isNone=true)
      then none else some (Cell.mk (d q (tape p)).symbol (sends (d q (tape p)) .stay))) = _
    simp only [left_boundary,right_boundary]
    change (if exits (d q (tape p)).dir w p then _ else _) = _
    rw [if_neg safe]
    cases dir : (d q (tape p)).dir with
    | left =>
      have pos : p≠0 := by simpa [exits,dir] using safe
      simp [sends,dir,atCell,writeAt,dest,show p≠p-1 by omega]
    | stay => simp [sends,dir,atCell,writeAt,dest]
    | right => simp [sends,dir,atCell,writeAt,dest]
  · by_cases l : x=p+1
    · have r : x+1≠p := by omega
      simp only [if_pos l,if_neg cp,if_neg r]
      cases dir : (d q (tape p)).dir <;>
        simp [sends,dir,atCell,writeAt,dest,cp,show x≠p-1 by omega,l,show p+1≠p-1 by omega]
    · by_cases r : x+1=p
      · simp only [if_neg l,if_neg cp,if_pos r]
        cases dir : (d q (tape p)).dir <;>
          simp [sends,dir,atCell,writeAt,dest,cp,l,show x=p-1 by omega,show p-1≠p by omega,show p-1≠p+1 by omega]
      · simp only [if_neg l,if_neg cp,if_neg r]
        cases dir : (d q (tape p)).dir <;>
          simp [sends,dir,atCell,writeAt,dest,cp,l,show x≠p-1 by omega]

end P455MachineLocal

end

/- Begin Problem455Quotient (from finite-semigroup-identity-bases). -/
section




namespace P455Quotient

abbrev Word (α : Type) := List α

inductive Walk {α : Type} (s : α → α → Prop) : α → α → Prop
  | refl (a) : Walk s a a
  | snoc {a b c} : Walk s a b → s b c → Walk s a c

namespace Walk
theorem trans {s : α → α → Prop} (h : Walk s x y) (k : Walk s y z) : Walk s x z := by
  induction k with
  | refl => exact h
  | snoc _ step ih => exact .snoc ih step

theorem symm {s : α → α → Prop} (rev : ∀ {x y}, s x y → s y x) (h : Walk s x y) :
    Walk s y x := by
  induction h with
  | refl => exact .refl _
  | snoc _ step ih => exact (Walk.snoc (.refl _) (rev step)).trans ih

theorem transport {s : α → α → Prop} {P : α → Prop} (h : Walk s x y) (px : P x)
    (step : ∀ {u v}, s u v → P u → P v) : P y := by
  induction h with
  | refl => exact px
  | snoc _ move ih => exact step move ih
end Walk

section
variable {α : Type} [DecidableEq α]
local notation "W" => Word α
def Cap (r : Nat) (u : W) : Prop := ∀ a : α, u.count a ≤ r
structure Rules (α : Type) [DecidableEq α] where
  r : Nat
  step : Word α → Word α → Prop
  reverse : ∀ {u v}, step u v → step v u
  counts : ∀ {u v}, step u v → ∀ a, u.count a = v.count a
  extend : ∀ {u v}, step u v → ∀ l t, Cap r (l ++ u ++ t) →
    step (l ++ u ++ t) (l ++ v ++ t)

variable (R : Rules α)
abbrev Variant (T v : W) := Walk R.step T v
def Factor (u v : W) := ∃ l t : Word α, v = l ++ u ++ t
def Good (T u : W) := ∃ v, Variant R T v ∧ Factor u v

theorem count_walk {u v : W} (h : Walk R.step u v) (a : α) : u.count a = v.count a := by
  induction h with
  | refl => rfl
  | snoc _ step ih => exact ih.trans (R.counts step a)

theorem contextual_walk {u v : W} (h : Walk R.step u v) (l t : Word α)
    (hc : Cap R.r (l ++ u ++ t)) : Walk R.step (l ++ u ++ t) (l ++ v ++ t) := by
  induction h with
  | refl => exact .refl _
  | snoc pre mv ih =>
    apply Walk.snoc ih (R.extend mv l t ?_)
    intro a
    have eq := count_walk R pre a
    have bound := hc a
    simp only [List.count_append] at *
    omega

theorem good_context {T u v : W} (hc : Cap R.r T) (h : Walk R.step u v)
    (l t : Word α) : Good R T (l ++ u ++ t) ↔ Good R T (l ++ v ++ t) := by
  suffices f : ∀ {x y}, Walk R.step x y → Good R T (l ++ x ++ t) → Good R T (l ++ y ++ t) from
    ⟨f h, f (h.symm R.reverse)⟩
  intro x y path ⟨variant, reach, left, right, eq⟩
  subst variant
  have bound : Cap R.r ((left ++ l) ++ x ++ (t ++ right)) := by
    intro a
    have e := count_walk R reach a
    simp only [List.count_append] at *
    have := hc a
    omega
  have ext := contextual_walk R path (left ++ l) (t ++ right) bound
  simp only [List.append_assoc] at reach ext ⊢
  exact ⟨_, reach.trans ext, left, right, by simp [List.append_assoc]⟩

theorem good_cap {T u : W} (hc : Cap R.r T) (h : Good R T u) : Cap R.r u := by
  obtain ⟨_, reach, l, t, rfl⟩ := h
  intro a
  have e := count_walk R reach a
  have b := hc a
  simp only [List.count_append] at e
  omega

theorem factor_good {T u v : W} (g : Good R T v) (f : Factor u v) : Good R T u := by
  obtain ⟨w, path, l, t, hw⟩ := g
  obtain ⟨l', t', hv⟩ := f
  exact ⟨w, path, l ++ l', t' ++ t, by simp [hw, hv, List.append_assoc]⟩

abbrev Raw (α : Type) := Option (Word α)
def mulRaw : Raw α → Raw α → Raw α
  | some u, some v => some (u ++ v)
  | _, _ => none

def Live (T : W) : Raw α → Prop
  | none => False
  | some u => Good R T u

def Rel (T : W) (x y : Raw α) : Prop :=
  (¬ Live R T x ∧ ¬ Live R T y) ∨
  ∃ u v : W, x = some u ∧ y = some v ∧ Good R T u ∧ Good R T v ∧ Walk R.step u v

theorem rel_refl (T : W) (x : Raw α) : Rel R T x x := by
  by_cases h : Live R T x
  · cases x with
    | none => exact h.elim
    | some u => exact Or.inr ⟨u,u,rfl,rfl,h,h,.refl _⟩
  · exact Or.inl ⟨h,h⟩

theorem rel_symm {T : W} {x y : Raw α} : Rel R T x y → Rel R T y x := by
  rintro (⟨a,b⟩ | ⟨u,v,rfl,rfl,gu,gv,h⟩)
  · exact Or.inl ⟨b,a⟩
  · exact Or.inr ⟨v,u,rfl,rfl,gv,gu,h.symm R.reverse⟩

theorem rel_trans {T : W} {x y z : Raw α} : Rel R T x y → Rel R T y z → Rel R T x z := by
  rintro (⟨a,b⟩ | ⟨u,v,rfl,rfl,gu,gv,h⟩) k
  · rcases k with ⟨_,c⟩ | ⟨v,w,rfl,rfl,gv,_,_⟩
    · exact Or.inl ⟨a,c⟩
    · exact (b gv).elim
  · rcases k with ⟨b,_⟩ | ⟨v',w,e,rfl,_,gw,h'⟩
    · exact (b gv).elim
    · cases e
      exact Or.inr ⟨u,w,rfl,rfl,gu,gw,h.trans h'⟩

def setoid (T : W) : Setoid (Raw α) where
  r := Rel R T
  iseqv := ⟨rel_refl R T, rel_symm R, rel_trans R⟩

abbrev Q (T : W) := Quotient (setoid R T)

def context (l t : Word α) : Raw α → Raw α
  | none => none
  | some u => some (l ++ u ++ t)

theorem dead_context {T : W} {x : Raw α} (d : ¬ Live R T x) (l t : Word α) :
    ¬ Live R T (context l t x) := by
  cases x with
  | none => exact id
  | some u => exact fun g => d (factor_good R g ⟨l,t,rfl⟩)

theorem rel_context {T : W} (hc : Cap R.r T) {x y : Raw α} (h : Rel R T x y)
    (l t : Word α) : Rel R T (context l t x) (context l t y) := by
  rcases h with ⟨a,b⟩ | ⟨u,v,rfl,rfl,_,_,path⟩
  · exact Or.inl ⟨dead_context R a l t,dead_context R b l t⟩
  · have equiv := good_context R hc path l t
    by_cases gu : Good R T (l ++ u ++ t)
    · exact Or.inr ⟨_,_,rfl,rfl,gu,equiv.mp gu,contextual_walk R path l t (good_cap R hc gu)⟩
    · exact Or.inl ⟨gu,fun gv => gu (equiv.mpr gv)⟩

theorem mul_compat {T : W} (hc : Cap R.r T) {x y z t : Raw α}
    (h : Rel R T x y) (k : Rel R T z t) : Rel R T (mulRaw x z) (mulRaw y t) := by
  apply rel_trans R (y := mulRaw y z)
  · cases z with
    | none => cases x <;> cases y <;> exact rel_refl R _ _
    | some w =>
      have e := rel_context R hc h [] w
      cases x <;> cases y <;> exact e
  · cases y with
    | none => exact rel_refl R _ _
    | some w =>
      have e := rel_context R hc k w []
      cases z <;> cases t <;> simpa only [context, mulRaw, List.append_nil] using e

def cls (T : W) (x : Raw α) : Q R T := Quotient.mk _ x

set_option backward.isDefEq.respectTransparency false in
def mul {T : W} (hc : Cap R.r T) (x y : Q R T) : Q R T :=
  Quotient.liftOn₂ x y (fun a b => cls R T (mulRaw a b))
    (fun _ _ _ _ h k => Quotient.sound (mul_compat R hc h k))

def zero (T : W) : Q R T := cls R T none
def ofWord (T u : W) : Q R T := cls R T (some u)

theorem mul_assoc {T : W} (hc : Cap R.r T) (x y z : Q R T) :
    mul R hc (mul R hc x y) z = mul R hc x (mul R hc y z) := by
  induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
      induction z using Quotient.inductionOn with | _ c =>
        change cls R T (mulRaw (mulRaw a b) c) = cls R T (mulRaw a (mulRaw b c))
        apply congrArg (cls R T)
        cases a <;> cases b <;> cases c <;> simp only [mulRaw, List.append_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem unit_laws {T : W} (hc : Cap R.r T) (q : Q R T) :
    mul R hc (ofWord R T []) q = q ∧ mul R hc q (ofWord R T []) = q := by
  refine Quotient.inductionOn
    (motive := fun a : Q R T => mul R hc (ofWord R T []) a = a ∧ mul R hc a (ofWord R T []) = a)
    q ?_
  intro a
  change cls R T (mulRaw (some []) a) = cls R T a ∧ cls R T (mulRaw a (some [])) = cls R T a
  cases a <;> simp only [mulRaw, List.nil_append, List.append_nil, and_self]

set_option backward.isDefEq.respectTransparency false in
theorem absorbing {T : W} (hc : Cap R.r T) (q : Q R T) :
    mul R hc (zero R T) q = zero R T ∧ mul R hc q (zero R T) = zero R T := by
  induction q using Quotient.inductionOn with | _ a =>
    cases a <;> exact ⟨rfl,rfl⟩

theorem nonzero_iff {T u : W} : ofWord R T u ≠ zero R T ↔ Good R T u := by
  constructor
  · intro h
    by_cases good : Good R T u
    · exact good
    · exact (h (Quotient.sound (Or.inl ⟨good,id⟩ : Rel R T (some u) none))).elim
  · intro good eq
    have e : Rel R T (some u) none := Quotient.exact eq
    rcases e with ⟨bad,_⟩ | ⟨_,_,_,e,_,_,_⟩
    · exact bad good
    · contradiction

theorem good_empty (T : W) : Good R T [] :=
  ⟨T,.refl T,T,[],by simp⟩

theorem same_nonzero_class {T u v : W} (g : Good R T u) :
    ofWord R T u = ofWord R T v ↔ Good R T v ∧ Walk R.step u v := by
  constructor
  · intro e
    have h : Rel R T (some u) (some v) := Quotient.exact e
    rcases h with ⟨bad,_⟩ | ⟨_,_,ea,eb,_,gv,path⟩
    · exact (bad g).elim
    · cases ea
      cases eb
      exact ⟨gv,path⟩
  · rintro ⟨gv,path⟩
    exact Quotient.sound (Or.inr ⟨u,v,rfl,rfl,g,gv,path⟩ : Rel R T (some u) (some v))

theorem unit_rep_unique (T u : W) : ofWord R T u = ofWord R T [] ↔ u = [] := by
  constructor
  · intro eq
    have path := ((same_nonzero_class R (good_empty R T)).mp eq.symm).2
    exact (List.Perm.nil_eq (List.perm_iff_count.mpr (count_walk R path))).symm
  · rintro rfl; rfl

theorem nonzero_representative {T : W} (q : Q R T) (nz : q ≠ zero R T) :
    ∃ u, Good R T u ∧ ofWord R T u = q := by
  induction q using Quotient.inductionOn with | _ a =>
    cases a with
    | none => exact (nz rfl).elim
    | some u => exact ⟨u,(nonzero_iff R).mp nz,rfl⟩

def eval {T : W} (hc : Cap R.r T) (a : β → Q R T) : List β → Q R T
  | [] => ofWord R T []
  | x :: xs => mul R hc (a x) (eval hc a xs)

theorem eval_rep {T : W} (hc : Cap R.r T) (a : β → Q R T)
    (v : List β) (h : β → Word α) (reps : ∀ x ∈ v, ofWord R T (h x) = a x) :
    eval R hc a v = ofWord R T (v.flatMap h) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    rw [eval, ← reps x (by simp), ih (fun y hy => reps y (by simp [hy]))]
    rfl

theorem arbitrary_representatives {T : W} (hc : Cap R.r T) (a : β → Q R T)
    (v : List β) (h : β → Word α) (reps : ∀ x ∈ v, ofWord R T (h x) = a x) :
    eval R hc a v ≠ zero R T ↔
    ∃ variant l t, Variant R T variant ∧ variant = l ++ v.flatMap h ++ t := by
  rw [eval_rep R hc a v h reps, nonzero_iff]
  constructor
  · rintro ⟨z,path,l,t,e⟩; exact ⟨z,l,t,path,e⟩
  · rintro ⟨z,l,t,path,e⟩; exact ⟨z,path,l,t,e⟩

theorem live_inputs {T : W} (hc : Cap R.r T) (a : β → Q R T)
    (v : List β) (nz : eval R hc a v ≠ zero R T) : ∀ x ∈ v, a x ≠ zero R T := by
  induction v with
  | nil => simp
  | cons y ys ih =>
    have yn : a y ≠ zero R T := fun h => nz (by rw [eval,h,(absorbing R hc _).1])
    have ns : eval R hc a ys ≠ zero R T := fun h => nz (by rw [eval,h,(absorbing R hc _).2])
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · exact e ▸ yn
    · exact ih ns x hx

/-- For a fixed certificate, only preservation under ONE literal template move
    still has to be discharged. The certificate is read in the enclosing variant. -/
theorem designated {T : W} (hc : Cap R.r T) (a : β → Q R T) (v : List β)
    (h : β → Word α) (reps : ∀ x ∈ v, ofWord R T (h x) = a x)
    (nz : eval R hc a v ≠ zero R T) (P : Word α → Prop)
    (initial : P T) (one : ∀ {x y}, R.step x y → P x → P y) :
    ∃ variant l t, Variant R T variant ∧ variant = l ++ v.flatMap h ++ t ∧ P variant := by
  obtain ⟨z,l,t,path,eq⟩ := (arbitrary_representatives R hc a v h reps).mp nz
  exact ⟨z,l,t,path,eq,path.transport initial one⟩
end
end P455Quotient

end

/- Begin Problem455Slots (from finite-semigroup-identity-bases). -/
section
 
namespace Problem455.Slots

abbrev Word := List Nat
abbrev Event := Nat × Nat

def advance (n : Nat → Nat) (w : Word) : Nat → Nat :=
  fun a => n a + w.count a

def stamp (n : Nat → Nat) : Word → List Event
  | [] => []
  | a :: w => (a, n a) :: stamp (advance n [a]) w

def events (w : Word) := stamp (fun _ => 0) w

theorem advance_append (n : Nat → Nat) (u v : Word) :
    advance (advance n u) v = advance n (u ++ v) := by
  funext a
  simp [advance, List.count_append, Nat.add_assoc]

theorem stamp_append (n : Nat → Nat) (u v : Word) :
    stamp n (u ++ v) = stamp n u ++ stamp (advance n u) v := by
  induction u generalizing n with
  | nil =>
    have hn : advance n [] = n := by funext a; simp [advance]
    simp [stamp, hn]
  | cons a u ih =>
    simp only [List.cons_append, stamp, ih]
    rw [advance_append]
    rfl

theorem stamp_at (n : Nat → Nat) (m : Nat) (u : Word)
    (nd : u.Nodup) (hm : ∀ a ∈ u, n a = m) :
    stamp n u = u.map (fun a => (a, m)) := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    simp only [stamp, List.map_cons]
    rw [hm a (by simp), ih _ rest]
    intro b hb
    have hne : a ≠ b := by intro eq; exact fresh (eq ▸ hb)
    simp [advance, hne, Ne.symm hne, hm b (by simp [hb])]

structure Move (m : Nat) where
  pre : Word
  p : Word
  q : Word
  post : Word
  dp : p.Nodup
  dq : q.Nodup
  disjoint : ∀ a ∈ p, a ∉ q
  indexP : ∀ a ∈ p, pre.count a = m
  indexQ : ∀ a ∈ q, pre.count a = m

def before {m : Nat} (s : Move m) := s.pre ++ (s.p ++ (s.q ++ s.post))
def after {m : Nat} (s : Move m) := s.pre ++ (s.q ++ (s.p ++ s.post))
def tagged (m : Nat) (w : Word) : List Event := w.map (fun a => (a, m))

theorem move_events {m : Nat} (s : Move m) :
    ∃ lo hi : List Event,
      events (before s) = lo ++ (tagged m s.p ++ (tagged m s.q ++ hi)) ∧
      events (after s) = lo ++ (tagged m s.q ++ (tagged m s.p ++ hi)) := by
  let n := fun a => s.pre.count a
  have hn : advance (fun _ => 0) s.pre = n := by funext a; simp [advance, n]
  have hp : stamp n s.p = tagged m s.p := stamp_at _ _ _ s.dp s.indexP
  have hq : stamp n s.q = tagged m s.q := stamp_at _ _ _ s.dq s.indexQ
  have hp' : stamp (advance n s.q) s.p = tagged m s.p := by
    apply stamp_at _ _ _ s.dp
    intro a ha
    simp [advance, List.count_eq_zero.mpr (s.disjoint a ha), n, s.indexP a ha]
  have hq' : stamp (advance n s.p) s.q = tagged m s.q := by
    apply stamp_at _ _ _ s.dq
    intro a ha
    have fresh : a ∉ s.p := fun hp => s.disjoint a hp ha
    simp [advance, List.count_eq_zero.mpr fresh, n, s.indexQ a ha]
  have merge : advance (advance n s.p) s.q = advance (advance n s.q) s.p := by
    funext a
    simp [advance, Nat.add_right_comm]
  refine ⟨events s.pre, stamp (advance (advance n s.q) s.p) s.post, ?_, ?_⟩
  · simp only [events, before, stamp_append, hn]
    change _ ++ (stamp n s.p ++ (stamp (advance n s.p) s.q ++ _)) = _
    rw [hp, hq', merge]
  · simp only [events, after, stamp_append, hn]
    change _ ++ (stamp n s.q ++ (stamp (advance n s.q) s.p ++ _)) = _
    rw [hq, hp']

def select {α : Type} [DecidableEq α] (keep w : List α) : List α :=
  w.filter (fun e => decide (e ∈ keep))

theorem select_append {α : Type} [DecidableEq α] (keep u v : List α) :
    select keep (u ++ v) = select keep u ++ select keep v := List.filter_append ..

theorem select_nil {α : Type} [DecidableEq α] (keep w : List α)
    (h : ∀ a ∈ w, a ∉ keep) : select keep w = [] := by
  apply List.filter_eq_nil_iff.mpr
  simpa using h

theorem selected_swap {α : Type} [DecidableEq α] (keep lo p q hi : List α)
    (nc : (∀ a ∈ p, a ∉ keep) ∨ (∀ a ∈ q, a ∉ keep)) :
    select keep (lo ++ (p ++ (q ++ hi))) = select keep (lo ++ (q ++ (p ++ hi))) := by
  rcases nc with h | h
  · simp [select_append, select_nil keep p h]
  · simp [select_append, select_nil keep q h]

theorem protected_projection {m : Nat} (s : Move m) (keep : List Nat)
    (nc : (∀ a ∈ s.p, a ∉ keep) ∨ (∀ a ∈ s.q, a ∉ keep)) :
    select keep (before s) = select keep (after s) :=
  selected_swap keep _ _ _ _ nc

theorem observed_events {m : Nat} (s : Move m) (keep : List Event)
    (nc : (∀ a ∈ s.p, (a,m) ∉ keep) ∨ (∀ a ∈ s.q, (a,m) ∉ keep)) :
    select keep (events (before s)) = select keep (events (after s)) := by
  obtain ⟨lo, hi, h, h'⟩ := move_events s
  rw [h, h']
  apply selected_swap
  simpa [tagged] using nc

/- Observable order measured directly by the sublist relation on the word
of indexed occurrences.  The pattern need not consist of consecutive events. -/
def sees (w : Word) (pattern : List Event) := pattern.Sublist (events w)

theorem sublist_select_self {α : Type} [DecidableEq α] (t w : List α) :
    t.Sublist (select t w) ↔ t.Sublist w := by
  constructor
  · intro h
    exact h.trans (List.filter_sublist ..)
  · intro h
    have hf := h.filter (fun x => decide (x ∈ t))
    have self : t.filter (fun x => decide (x ∈ t)) = t := by
      apply List.filter_eq_self.mpr
      simp
    rwa [self] at hf

theorem sees_invariant {m : Nat} (s : Move m) (t : List Event)
    (nc : (∀ a ∈ s.p, (a,m) ∉ t) ∨ (∀ a ∈ s.q, (a,m) ∉ t)) :
    sees (before s) t ↔ sees (after s) t := by
  unfold sees
  rw [← sublist_select_self t (events (before s)),
      ← sublist_select_self t (events (after s)), observed_events s t nc]

theorem immutable_pattern {m : Nat} (s : Move m) (t : List Event)
    (hm : ∀ e ∈ t, e.2 ≠ m) :
    sees (before s) t ↔ sees (after s) t := by
  apply sees_invariant
  left
  exact fun a _ he => hm (a,m) he rfl

/- An occupant can have mutable occurrence index. Only the two specified
owner endpoints must be immutable. This covers unit-erasing as well as
multiletter representatives once their literal product has been located. -/
theorem open_slot_event {m : Nat} (s : Move m) (owner i j : Nat) (e : Event)
    (hi : i ≠ m) (hj : j ≠ m) :
    sees (before s) [(owner,i),e,(owner,j)] ↔
      sees (after s) [(owner,i),e,(owner,j)] := by
  apply sees_invariant
  by_cases h : e.1 ∈ s.p
  · right
    intro a ha
    have diff : (a,m) ≠ e := by
      intro eq
      have : a = e.1 := congrArg Prod.fst eq
      exact s.disjoint e.1 h (this ▸ ha)
    simp [diff, Ne.symm hi, Ne.symm hj]
  · left
    intro a ha
    have diff : (a,m) ≠ e := by
      intro eq
      have : a = e.1 := congrArg Prod.fst eq
      exact h (this ▸ ha)
    simp [diff, Ne.symm hi, Ne.symm hj]

def slotStart (i : Nat) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 11

def occupies (w : Word) (owner i a : Nat) : Prop :=
  ∃ j, sees w [(owner,i),(a,j),(owner,i+1)]

theorem seven_slots {k : Nat} (s : Move (14+k)) (owner i a : Nat)
    (hi : slotStart i) :
    occupies (before s) owner i a ↔ occupies (after s) owner i a := by
  have h1 : i ≠ 14+k := by unfold slotStart at hi; omega
  have h2 : i+1 ≠ 14+k := by unfold slotStart at hi; omega
  exact exists_congr (fun j => open_slot_event s owner i (i+1) (a,j) h1 h2)


def pair (a b : Nat) (bit : Bool) : Word := if bit then [b,a] else [a,b]

def profilePrefix (a b : Nat) (tag : List Bool) : Word :=
  [a,a,b,a,b,b] ++ (List.replicate 5 [a,b,a,b]).flatten ++
    tag.flatMap (pair a b) ++ [a,b]

def profile (a b : Nat) (tag : List Bool) (bit : Bool) : Word :=
  profilePrefix a b tag ++ (pair a b bit ++ [a,b])

def typed (w : Word) (a b : Nat) (tag : List Bool) : Prop :=
  ∃ bit, select [a,b] w = profile a b tag bit

theorem tag_length (a b : Nat) (tag : List Bool) :
    (tag.flatMap (pair a b)).length = 2 * tag.length := by
  induction tag with
  | nil => rfl
  | cons bit t ih => cases bit <;> simp [pair, ih] <;> omega

theorem profile_prefix_length (a b : Nat) (tag : List Bool) :
    (profilePrefix a b tag).length = 2 * (14+tag.length) := by
  unfold profilePrefix
  simp only [List.length_append, tag_length]
  change 6 + 20 + (2*tag.length) + 2 = _
  omega

theorem length_select_pair (a b : Nat) (hab : a ≠ b) (w : Word) :
    (select [a,b] w).length = w.count a + w.count b := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    unfold select at *
    simp at ih
    by_cases hca : c = a
    · subst c
      simp [List.count_cons, hab, Ne.symm hab, ih]; omega
    · by_cases hcb : c = b
      · subst c
        simp [List.count_cons, hab, Ne.symm hab, ih]; omega
      · simp [List.count_cons, hca, hcb, Ne.symm hca, Ne.symm hcb, ih]

theorem select_lone (a b : Nat) (w : Word) (hd : w.Nodup)
    (ha : a ∈ w) (hb : b ∉ w) :
    select [a,b] w = [a] := by
  induction w with
  | nil => simp at ha
  | cons c w ih =>
    obtain ⟨hc,ht⟩ := List.nodup_cons.mp hd
    by_cases hca : c = a
    · subst c
      have hnil : select [a,b] w = [] := by
        apply select_nil
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => hc (e ▸ hx),fun e => hb (by simp [e ▸ hx])⟩
      simpa [select, List.filter_cons] using congrArg (List.cons a) hnil
    · have hc' : c ≠ b := fun h => hb (by simp [h])
      have ha' : a ∈ w := by simpa [Ne.symm hca] using ha
      have hb' : b ∉ w := fun h => hb (by simp [h])
      simpa [select, hca, hc'] using ih ht ha' hb'

theorem select_pair_symm (a b : Nat) (w : Word) : select [b,a] w = select [a,b] w := by
  unfold select
  apply List.filter_congr
  intro x _
  simp [or_comm]

theorem exchange_at_split (a b : Nat) (lo hi fixed tail : Word)
    (len : lo.length = fixed.length) (bit : Bool) :
    (∃ b', lo ++ (pair a b bit ++ hi) = fixed ++ (pair a b b' ++ tail)) →
    (∃ b', lo ++ (pair a b (!bit) ++ hi) = fixed ++ (pair a b b' ++ tail)) := by
  rintro ⟨old,h⟩
  have eqPre : lo = fixed := by
    have ht := congrArg (List.take lo.length) h
    simpa [len] using ht
  subst fixed
  have he := List.append_cancel_left h
  have eqHi : hi = tail := by
    have hd := congrArg (List.drop 2) he
    cases bit <;> cases old <;> simpa [pair] using hd
  exact ⟨!bit,by rw [eqHi]⟩

theorem type_forward {m : Nat} (s : Move m) (a b : Nat) (tag : List Bool)
    (hab : a ≠ b) (hm : m = 14 + tag.length) :
    typed (before s) a b tag → typed (after s) a b tag := by
  let keep := [a,b]
  by_cases hp : ∀ x ∈ s.p, x ∉ keep
  · intro e
    unfold typed at *
    rw [← protected_projection s [a,b] (.inl hp)]; exact e
  by_cases hq : ∀ x ∈ s.q, x ∉ keep
  · intro e
    unfold typed at *
    rw [← protected_projection s [a,b] (.inr hq)]; exact e
  have shape : (a ∈ s.p ∧ b ∈ s.q) ∨ (b ∈ s.p ∧ a ∈ s.q) := by
    by_cases hap : a ∈ s.p
    · left
      refine ⟨hap,?_⟩
      apply Classical.byContradiction
      intro hbn
      apply hq
      intro x hx
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun eq => s.disjoint a hap (eq ▸ hx), fun eq => hbn (eq ▸ hx)⟩
    · have hbp : b ∈ s.p := by
        apply Classical.byContradiction
        intro hbn
        apply hp
        intro x hx
        simp only [keep, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun eq => hap (eq ▸ hx), fun eq => hbn (eq ▸ hx)⟩
      right
      refine ⟨hbp,?_⟩
      apply Classical.byContradiction
      intro han
      apply hq
      intro x hx
      simp only [keep, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun eq => han (eq ▸ hx),fun eq => s.disjoint b hbp (eq ▸ hx)⟩
  obtain ⟨bit,hp1,hq1,ca,cb⟩ :
      ∃ bit : Bool, select [a,b] s.p ++ select [a,b] s.q = pair a b bit ∧
        select [a,b] s.q ++ select [a,b] s.p = pair a b (!bit) ∧
        s.pre.count a = m ∧ s.pre.count b = m := by
    rcases shape with ⟨pa,qb⟩ | ⟨pb,qa⟩
    · have p' := select_lone a b s.p s.dp pa (fun pb => s.disjoint b pb qb)
      have q' := select_lone b a s.q s.dq qb (s.disjoint a pa)
      rw [select_pair_symm] at q'
      exact ⟨false,by rw [p',q']; rfl,by rw [p',q']; rfl,s.indexP a pa,s.indexQ b qb⟩
    · have p' := select_lone b a s.p s.dp pb (fun pa => s.disjoint a pa qa)
      rw [select_pair_symm] at p'
      have q' := select_lone a b s.q s.dq qa (s.disjoint b pb)
      exact ⟨true,by rw [p',q']; rfl,by rw [p',q']; rfl,s.indexQ a qa,s.indexP b pb⟩
  have len : (select [a,b] s.pre).length = (profilePrefix a b tag).length := by
    rw [length_select_pair a b hab, ca, cb, hm, profile_prefix_length]; omega
  unfold typed before after profile
  simp only [select_append]
  rw [← List.append_assoc (select [a,b] s.p), hp1,
      ← List.append_assoc (select [a,b] s.q), hq1]
  exact exchange_at_split a b _ _ _ _ len bit

end Problem455.Slots

end

/- Begin Problem455Closure (from finite-semigroup-identity-bases). -/
section






namespace P455Closure

universe u
variable {α : Type u} [DecidableEq α]

def Cap (r : Nat) (w : List α) : Prop := ∀ a, w.count a ≤ r

/-- false denotes block p and true denotes block q. -/
def phasePair (b : Bool) : List Bool := [b, !b]



def fixedPhases (tag : List Bool) : List Bool :=
  (List.replicate 5 [false,true,false,true]).flatten ++ tag.flatMap phasePair ++ phasePair false

/-- The fillers before fixed phase tokens, before the mutable pair, and
    before the two final tokens may be arbitrary lists, including empty.
    A frame spans from the first p to the last q. -/
structure Frame (α : Type u) where
  pHead : α
  pTail : List α
  qInit : List α
  qLast : α
  tag : List Bool
  middle : List (List α × Bool)
  beforeMutable : List α
  beforeFinalP : List α
  beforeFinalQ : List α

namespace Frame
variable (f : Frame α)
def p := f.pHead :: f.pTail
def q := f.qInit ++ [f.qLast]
def pair (b : Bool) := if b then f.q ++ f.p else f.p ++ f.q
def early := f.p ++ f.p ++ f.q ++ f.p ++ f.q ++ f.q
def mid := f.middle.flatMap fun e => e.1 ++ (if e.2 then f.q else f.p)
def core (b : Bool) := f.early ++ f.mid ++ f.beforeMutable ++ f.pair b ++
                        f.beforeFinalP ++ f.p ++ f.beforeFinalQ ++ f.q

/-- The count condition explicitly encodes that the r designated copies
    of each block exhaust its alphabet; all intervening fillers are inert
    for the two blocks. Mark may be stored in either order. -/
def Valid (r : Nat) (Allowed : List Bool → Prop) (Mark : α → α → Prop) : Prop :=
  r = 16 + f.tag.length ∧ Allowed f.tag ∧ f.middle.map Prod.snd = fixedPhases f.tag ∧
  f.p.Nodup ∧ f.q.Nodup ∧ (∀ a ∈ f.p, a ∉ f.q) ∧
  (∀ a ∈ f.p, ∀ b ∈ f.q, ¬ Mark a b ∧ ¬ Mark b a) ∧
  (∀ a, a ∈ f.p ∨ a ∈ f.q → (f.core false).count a = r)

theorem count_core (a : α) (b : Bool) : (f.core b).count a = (f.core (!b)).count a := by
  cases b <;> simp [core, pair, List.count_append] <;> omega

omit [DecidableEq α] in
theorem core_starts (b : Bool) : ∃ tail, f.core b = f.pHead :: tail := by
  simp [core, early, p]

omit [DecidableEq α] in
theorem core_ends (b : Bool) : ∃ ini, f.core b = ini ++ [f.qLast] := by
  unfold core q
  rw [← List.append_assoc]
  exact ⟨_, rfl⟩

theorem count_tag_pairs (tag : List Bool) (side : Bool) :
    (tag.flatMap phasePair).count side = tag.length := by
  induction tag with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases side <;> simp_all [phasePair,List.count_cons,Nat.add_comm]

theorem fixed_count (tag : List Bool) (side : Bool) :
    (fixedPhases tag).count side = 11 + tag.length := by
  cases side <;> simp [fixedPhases,count_tag_pairs,phasePair,List.count_cons,Nat.add_comm,
    List.replicate_succ] <;> omega

theorem token_count_le (p q : List α) (a : α) (side : Bool)
    (has : 1 ≤ (if side then q else p).count a) (es : List (List α × Bool)) :
    (es.map Prod.snd).count side ≤
      (es.flatMap fun e => e.1 ++ (if e.2 then q else p)).count a := by
  induction es with
  | nil => simp
  | cons hd es ih =>
    obtain ⟨w,b⟩ := hd
    cases b <;> cases side <;>
      simp only [Bool.false_eq_true,if_false,if_true] at has <;>
      simp [List.count_cons] <;> omega

theorem index_of_order {r : Nat} (hr : r = 16 + f.tag.length)
    (hmid : f.middle.map Prod.snd = fixedPhases f.tag) (bit : Bool) (l t : List α)
    (hc : Cap r (l ++ f.core bit ++ t)) (a : α) (ha : a ∈ f.p ∨ a ∈ f.q) :
    (l ++ f.early ++ f.mid ++ f.beforeMutable).count a = 14 + f.tag.length := by
  have hcap := hc a
  have hpq : 1 ≤ f.p.count a ∨ 1 ≤ f.q.count a := ha.imp List.count_pos_iff.mpr List.count_pos_iff.mpr
  have h1 : 11 + f.tag.length ≤ f.mid.count a := by
    rcases hpq with hp | hq
    · have h := token_count_le f.p f.q a false (by simpa using hp) f.middle
      simpa [hmid,fixed_count,mid] using h
    · have h := token_count_le f.p f.q a true (by simpa using hq) f.middle
      simpa [hmid,fixed_count,mid] using h
  have h2 : 3 ≤ f.early.count a := by simp [early]; omega
  have h3 : 1 ≤ (f.pair bit).count a := by cases bit <;> simp [pair] <;> omega
  simp only [core,List.count_append] at hcap ⊢
  omega

/-- Every block label has zero-based occurrence index 14+k at the mutable
    pair. Counts are derived from the actual profile and the cap; neither
    an index hypothesis nor any restriction on outsiders in context is needed. -/
theorem mutable_index {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop}
    (hf : f.Valid r Allowed Mark) (bit : Bool) (l t : List α)
    (hc : Cap r (l ++ f.core bit ++ t)) (a : α) (ha : a ∈ f.p ∨ a ∈ f.q) :
    (l ++ f.early ++ f.mid ++ f.beforeMutable).count a = 14 + f.tag.length := by
  exact f.index_of_order hf.1 hf.2.2.1 bit l t hc a ha

/-- Literal occurrence exhaustion follows from the phase order and cap.
    This shows the saturation field in Valid cannot exclude any capped
    arrangement of the prescribed blocks, including arrangements with
    previously unrestricted fillers. -/
theorem saturation_of_order {r : Nat} (hr : r = 16 + f.tag.length)
    (hmid : f.middle.map Prod.snd = fixedPhases f.tag) (bit : Bool) (l t : List α)
    (hc : Cap r (l ++ f.core bit ++ t)) (a : α) (ha : a ∈ f.p ∨ a ∈ f.q) :
    (f.core false).count a = r := by
  have hc' : Cap r ([] ++ f.core false ++ []) := by
    intro z
    have hh := hc z
    have hd : (f.core bit).count z = (f.core false).count z := by
      cases bit with
      | false => rfl
      | true => exact f.count_core z true
    simp only [List.count_append,hd, List.count_nil] at *
    omega
  have idx := f.index_of_order hr hmid false [] [] hc' a ha
  have bound := hc' a
  have sup : 1 ≤ f.p.count a ∨ 1 ≤ f.q.count a :=
    ha.imp List.count_pos_iff.mpr List.count_pos_iff.mpr
  simp only [List.nil_append,List.append_nil] at idx bound
  simp only [core,pair,Bool.false_eq_true,if_false,List.count_append] at idx bound ⊢
  omega

theorem valid_of_capped_shape {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop}
    (hr : r = 16 + f.tag.length) (ht : Allowed f.tag)
    (order : f.middle.map Prod.snd = fixedPhases f.tag)
    (dp : f.p.Nodup) (dq : f.q.Nodup) (apart : ∀ a ∈ f.p, a ∉ f.q)
    (unmarked : ∀ a ∈ f.p, ∀ b ∈ f.q, ¬ Mark a b ∧ ¬ Mark b a)
    (bit : Bool) (l t : List α) (hc : Cap r (l ++ f.core bit ++ t)) :
    f.Valid r Allowed Mark :=
  ⟨hr,ht,order,dp,dq,apart,unmarked,f.saturation_of_order hr order bit l t hc⟩

/-- A capped enclosing context contributes no extra occurrence of any
    moved label, for either choice of the mutable order. -/
theorem context_fresh {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop}
    (hf : f.Valid r Allowed Mark) (bit : Bool) (l t : List α)
    (hc : Cap r (l ++ f.core bit ++ t)) (a : α) (ha : a ∈ f.p ∨ a ∈ f.q) :
    a ∉ l ∧ a ∉ t := by
  have hs := hf.2.2.2.2.2.2.2 a ha
  have hs' : (f.core bit).count a = r := by
    cases bit with
    | false => exact hs
    | true => exact (f.count_core a true).trans hs
  have hh := hc a
  simp only [List.count_append,hs'] at hh
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

def profileBits (tag : List Bool) (bit : Bool) : List Bool :=
  [false,false,true,false,true,true] ++ fixedPhases tag ++ phasePair bit ++ phasePair false

def profileWord (x y : α) (tag : List Bool) (bit : Bool) : List α :=
  (profileBits tag bit).map (fun b => if b then y else x)

omit [DecidableEq α] in
theorem middle_trace (p q : List α) {x y : α} (hx : x ∈ p) (hy : y ∈ q)
    (es : List (List α × Bool)) :
    ((es.map Prod.snd).map (fun b => if b then y else x)).Sublist
      (es.flatMap fun e => e.1 ++ if e.2 then q else p) := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    obtain ⟨w,b⟩ := e
    have one : [if b then y else x].Sublist (w ++ (if b then q else p)) := by
      apply List.sublist_append_of_sublist_right
      cases b <;> simp [hx,hy]
    exact one.append ih

omit [DecidableEq α] in
theorem profile_trace (bit : Bool) (x y : α) (hx : x ∈ f.p) (hy : y ∈ f.q)
    (order : f.middle.map Prod.snd = fixedPhases f.tag) :
    (profileWord x y f.tag bit).Sublist (f.core bit) := by
  have px := List.singleton_sublist.mpr hx
  have qy := List.singleton_sublist.mpr hy
  have ea := ((((px.append px).append qy).append px).append qy).append qy
  have mi := middle_trace f.p f.q hx hy f.middle
  rw [order] at mi
  have swapped : ((phasePair bit).map (fun b => if b then y else x)).Sublist (f.pair bit) := by
    cases bit with
    | false => exact px.append qy
    | true => exact qy.append px
  have pref := (ea.append mi).append (List.nil_sublist f.beforeMutable)
  have whole := (((((pref.append swapped).append (List.nil_sublist f.beforeFinalP)).append px).append
    (List.nil_sublist f.beforeFinalQ)).append qy)
  simpa only [profileWord,profileBits,core,early,List.map_append,List.append_nil,
    phasePair,List.map_cons,List.map_nil,Bool.false_eq_true,if_false,if_true,
    List.append_assoc,List.cons_append,List.nil_append, mid, Bool.not_false] using whole

omit [DecidableEq α] in
theorem pattern_length (x y : α) (tag : List Bool) (bit : Bool) :
    (profileWord x y tag bit).length = 2 * (16 + tag.length) := by
  have tl : (tag.flatMap phasePair).length = 2 * tag.length := by
    induction tag with
    | nil => rfl
    | cons b t ih => simp [phasePair,ih]; omega
  simp [profileWord,profileBits,fixedPhases,phasePair,List.replicate_succ,tl]
  omega

theorem select_length (x y : α) (w : List α) :
    (w.filter (fun a => decide (a = x ∨ a = y))).length ≤ w.count x + w.count y := by
  induction w with
  | nil => simp
  | cons a as ih =>
    by_cases hx : a = x <;> by_cases hy : a = y <;>
      simp [hx,hy,List.count_cons,beq_iff_eq] at ih ⊢ <;> omega




theorem cross_projection {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop}
    (hf : f.Valid r Allowed Mark) (bit : Bool) (l t : List α)
    (hc : Cap r (l ++ f.core bit ++ t)) (x y : α) (hx : x ∈ f.p) (hy : y ∈ f.q) :
    (l ++ f.core bit ++ t).filter (fun a => decide (a = x ∨ a = y)) =
      profileWord x y f.tag bit := by
  have tr := f.profile_trace bit x y hx hy hf.2.2.1
  have tr' : (profileWord x y f.tag bit).Sublist (l ++ f.core bit ++ t) :=
    List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right tr)
  let keep := fun (a : α) => decide (a = x ∨ a = y)
  have intact : (profileWord x y f.tag bit).filter keep = profileWord x y f.tag bit := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> simp [keep]
  have tt := tr'.filter keep
  rw [intact] at tt
  apply Eq.symm
  apply tt.eq_of_length_le
  have h := select_length x y (l ++ f.core bit ++ t)
  have h1 := hc x
  have h2 := hc y
  have hr := hf.1
  change ((l ++ f.core bit ++ t).filter (fun a => decide (a = x ∨ a = y))).length ≤ _
  rw [pattern_length]
  omega

end Frame

/-- A single literal permitted swap, with both words written in the same
    external context. All r copies of p and q are in the frame. -/
def Move (r : Nat) (Allowed : List Bool → Prop) (Mark : α → α → Prop)
    (u v : List α) : Prop :=
  ∃ (f : Frame α) (b : Bool) (l t : List α),
    f.Valid r Allowed Mark ∧ u = l ++ f.core b ++ t ∧
    v = l ++ f.core (!b) ++ t ∧ Cap r u

variable {r : Nat} {Allowed : List Bool → Prop} {Mark : α → α → Prop} {u v : List α}

namespace Move

theorem count_eq (h : Move r Allowed Mark u v) (a : α) : u.count a = v.count a := by
  obtain ⟨f,b,l,t,_,hu,hv,_⟩ := h
  rw [hu,hv]
  simp only [List.count_append, f.count_core a b]

theorem cap_left (h : Move r Allowed Mark u v) : Cap r u := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := h
  exact hc

theorem cap_right (h : Move r Allowed Mark u v) : Cap r v := by
  intro a
  rw [← h.count_eq]
  exact h.cap_left a

theorem symm (h : Move r Allowed Mark u v) : Move r Allowed Mark v u := by
  have hc := h.cap_right
  obtain ⟨f,b,l,t,hf,hu,hv,_⟩ := h
  exact ⟨f,!b,l,t,hf,hv,by simpa using hu,hc⟩

/-- Extending a factor-local move to any capped context uses the same
    literal frame. Cap excludes a new occurrence of either block's labels. -/
theorem extend_of_cap (h : Move r Allowed Mark u v) (l t : List α)
    (hc : Cap r (l ++ u ++ t)) : Move r Allowed Mark (l ++ u ++ t) (l ++ v ++ t) := by
  obtain ⟨f,b,i,j,hf,hu,hv,_⟩ := h
  refine ⟨f,b,l ++ i,j ++ t,hf,?_,?_,hc⟩ <;> simp [hu,hv,List.append_assoc]

end Move

omit [DecidableEq α] in
/-- Two splittings of a word, when the prefix on the left avoids the
    displayed occurrence on the right. The shorter prefix is on the left. -/
theorem stripBefore {a : α} {l p z s : List α}
    (h : l ++ z = p ++ a :: s) (ha : a ∉ l) :
    ∃ d, p = l ++ d ∧ z = d ++ a :: s := by
  induction l generalizing p with
  | nil => exact ⟨p, by simp, by simpa using h⟩
  | cons x l ih =>
    cases p with
    | nil =>
      have hx : x = a := (List.cons.inj h).1
      exact False.elim (ha (by simp [hx]))
    | cons y p =>
      obtain ⟨hxy,hrest⟩ := List.cons.inj h
      obtain ⟨d,hp,hz⟩ := ih hrest (fun hm => ha (by simp [hm]))
      exact ⟨d,by simp [hp,hxy],hz⟩

omit [DecidableEq α] in
/-- In two splittings of a word, the factor x contains the whole core
    whenever the left context avoids its first symbol and the right
    context avoids its last symbol. Either context may be empty. -/
theorem containCore {l x t i c j : List α} {a b : α}
    (h : l ++ x ++ t = i ++ c ++ j)
    (ha : a ∉ l) (hb : b ∉ t)
    (hfirst : ∃ s, c = a :: s) (hlast : ∃ k, c = k ++ [b]) :
    ∃ d e, i = l ++ d ∧ j = e ++ t ∧ x = d ++ c ++ e := by
  obtain ⟨s,hs⟩ := hfirst
  have h1 : l ++ (x ++ t) = i ++ a :: (s ++ j) := by simpa [hs,List.append_assoc] using h
  obtain ⟨d,hi,hxt⟩ := stripBefore h1 ha
  obtain ⟨k,hk⟩ := hlast
  have h2 : t.reverse ++ x.reverse = j.reverse ++ b :: (k.reverse ++ d.reverse) := by
    have h' : x ++ t = d ++ c ++ j := by simpa [hs,List.append_assoc] using hxt
    simpa [hk,List.reverse_append,List.append_assoc] using congrArg List.reverse h'
  obtain ⟨e,hj,_⟩ := stripBefore h2 (by simpa using hb)
  have hj' : j = e.reverse ++ t := by
    simpa [List.reverse_append] using congrArg List.reverse hj
  have hx : l ++ (x ++ t) = l ++ ((d ++ c ++ e.reverse) ++ t) := by
    simpa [hi,hj',List.append_assoc] using h
  exact ⟨d,e.reverse,hi,hj',List.append_cancel_right (List.append_cancel_left hx)⟩

/-- Restrict a witnessed global swap to a factor containing all copies
    of the boundary anchors. Saturation of the other moving labels is
    automatic once this entire frame has been recovered. -/
theorem Frame.restrict_of_saturated (f : Frame α) (b : Bool)
    (hf : f.Valid r Allowed Mark) (l x t i j : List α)
    (whole : l ++ x ++ t = i ++ f.core b ++ j) (cap : Cap r (l ++ x ++ t))
    (hp : x.count f.pHead = r) (hq : x.count f.qLast = r) :
    ∃ y, Move r Allowed Mark x y ∧ l ++ y ++ t = i ++ f.core (!b) ++ j := by
  have hpl := cap f.pHead
  have hqt := cap f.qLast
  simp only [List.count_append,hp,hq] at hpl hqt
  have hpl' : l.count f.pHead = 0 := by omega
  have hqt' : t.count f.qLast = 0 := by omega
  obtain ⟨d,e,hi,hj,hx⟩ := containCore whole (List.count_eq_zero.mp hpl')
    (List.count_eq_zero.mp hqt') (f.core_starts b) (f.core_ends b)
  have hxcap : Cap r x := by
    intro a
    have hh := cap a
    simp only [List.count_append] at hh
    omega
  refine ⟨d ++ f.core (!b) ++ e,⟨f,b,d,e,hf,hx,rfl,hxcap⟩,?_⟩
  simp [hi,hj,List.append_assoc]

end P455Closure

end

/- Begin Problem455Swap (from finite-semigroup-identity-bases). -/
section





namespace Problem455Swap

abbrev Word := List Nat

def occ (a : Nat) : Word → Nat
  | [] => 0
  | b :: w => (if a = b then 1 else 0) + occ a w

def cap (r : Nat) (w : Word) : Prop := ∀ a, occ a w ≤ r

def hit (x y : Nat) (left right : Option Nat) : Nat :=
  if left = some x ∧ right = some y then 1 else 0

def bigram (x y : Nat) : Word → Nat
  | [] => 0
  | a :: w => hit x y (some a) w.head? + bigram x y w

def Link (r : Nat) (w : Word) (x y : Nat) : Prop := bigram x y w = r

theorem occ_append (a : Nat) (u v : Word) : occ a (u ++ v) = occ a u + occ a v := by
  induction u with
  | nil => simp [occ]
  | cons b u ih => simp [occ, ih, Nat.add_assoc]

theorem bigram_append (x y : Nat) (u v : Word) :
    bigram x y (u ++ v) = bigram x y u + bigram x y v + hit x y u.getLast? v.head? := by
  induction u with
  | nil => simp [bigram, hit]
  | cons a u ih =>
    cases u with
    | nil => simp [bigram, hit, Nat.add_comm]
    | cons b w =>
      change hit x y (some a) (some b) + bigram x y ((b :: w) ++ v) = _
      rw [ih]
      simp [bigram, List.getLast?_cons_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem out_bound (x y z : Nat) (hyz : y ≠ z) (w : Word) :
    bigram x y w + bigram x z w ≤ occ x w := by
  induction w with
  | nil => simp [bigram, occ]
  | cons a w ih =>
    simp only [bigram, occ]
    unfold hit
    split <;> split <;> split <;> simp_all <;> omega

theorem in_bound (x z y : Nat) (hxz : x ≠ z) (w : Word) :
    bigram x y w + bigram z y w ≤ occ y w.tail := by
  induction w with
  | nil => simp [bigram, occ]
  | cons a w ih =>
    cases w with
    | nil => simp [bigram, hit, occ]
    | cons b w =>
      change hit x y (some a) (some b) + bigram x y (b :: w) +
        (hit z y (some a) (some b) + bigram z y (b :: w)) ≤ occ y (b :: w)
      simp only [List.tail_cons] at ih
      simp only [occ]
      unfold hit
      split <;> split <;> split <;> simp_all <;> omega

theorem tail_occ_le (a : Nat) (w : Word) : occ a w.tail ≤ occ a w := by
  cases w <;> simp [occ]

def Factor (u w : Word) : Prop := ∃ l t, w = l ++ u ++ t

theorem factor_pos (x y : Nat) {u w : Word} (hu : Factor u w)
    (h : 0 < bigram x y u) : 0 < bigram x y w := by
  obtain ⟨l,t,rfl⟩ := hu
  rw [bigram_append, bigram_append]
  omega

def privatePhase (p q : Word) := p ++ p ++ q ++ p ++ q ++ q

theorem private_boundaries {p q w : Word} {i j s t : Nat}
    (hf : Factor (privatePhase p q) w)
    (hp : p.head? = some i) (hq : q.head? = some j)
    (ep : p.getLast? = some s) (eq : q.getLast? = some t) :
    0 < bigram s i w ∧ 0 < bigram s j w ∧ 0 < bigram t i w ∧ 0 < bigram t j w := by
  have pn : p ≠ [] := by intro e; simp [e] at hp
  have qn : q ≠ [] := by intro e; simp [e] at hq
  refine ⟨factor_pos _ _ hf ?_, factor_pos _ _ hf ?_, factor_pos _ _ hf ?_, factor_pos _ _ hf ?_⟩ <;>
    simp only [privatePhase, bigram_append, List.getLast?_append, ep, eq, hp, hq] <;>
    simp [hit] <;> omega

theorem safe_ends {p q w : Word} {i j s t x y r : Nat}
    (hc : cap r w) (hf : Factor (privatePhase p q) w)
    (hp : p.head? = some i) (hq : q.head? = some j)
    (ep : p.getLast? = some s) (eq : q.getLast? = some t)
    (hij : i ≠ j) (hst : s ≠ t) (hxy : Link r w x y) :
    x ≠ s ∧ x ≠ t ∧ y ≠ i ∧ y ≠ j := by
  obtain ⟨hsi,hsj,hti,htj⟩ := private_boundaries hf hp hq ep eq
  have outs (a : Nat) (hai : 0 < bigram a i w) (haj : 0 < bigram a j w) : x ≠ a := by
    intro h; subst a
    by_cases hy : y = i
    · subst y
      have b := out_bound x i j hij w
      have c := hc x
      unfold Link at hxy
      omega
    · have b := out_bound x y i hy w
      have c := hc x
      unfold Link at hxy
      omega
  have ins (a : Nat) (hsa : 0 < bigram s a w) (hta : 0 < bigram t a w) : y ≠ a := by
    intro h; subst a
    by_cases hx : x = s
    · subst x
      have b := in_bound s t y hst w
      have c := hc y
      have d := tail_occ_le y w
      unfold Link at hxy
      omega
    · have b := in_bound x s y hx w
      have c := hc y
      have d := tail_occ_le y w
      unfold Link at hxy
      omega
  exact ⟨outs s hsi hsj, outs t hti htj, ins i hsi hti, ins j hsj htj⟩

theorem safe_count_swap {p q : Word} {i j s t x y : Nat} (l u : Word)
    (hp : p.head? = some i) (hq : q.head? = some j)
    (ep : p.getLast? = some s) (eq : q.getLast? = some t)
    (h : x ≠ s ∧ x ≠ t ∧ y ≠ i ∧ y ≠ j) :
    bigram x y (l ++ p ++ q ++ u) = bigram x y (l ++ q ++ p ++ u) := by
  obtain ⟨xs,xt,yi,yj⟩ := h
  simp only [bigram_append, List.getLast?_append, ep, eq, hp, hq]
  simp [hit, Ne.symm xs, Ne.symm xt, Ne.symm yi, Ne.symm yj]
  omega




theorem repeatedLink_swap {p q : Word} {i j s t r : Nat} (l u : Word)
    (hp : p.head? = some i) (hq : q.head? = some j)
    (ep : p.getLast? = some s) (eq : q.getLast? = some t)
    (hij : i ≠ j) (hst : s ≠ t)
    (hc : cap r (l ++ p ++ q ++ u))
    (hf : Factor (privatePhase p q) (l ++ p ++ q ++ u))
    (hg : Factor (privatePhase p q) (l ++ q ++ p ++ u)) (x y : Nat) :
    Link r (l ++ p ++ q ++ u) x y ↔ Link r (l ++ q ++ p ++ u) x y := by
  have hd : cap r (l ++ q ++ p ++ u) := by
    intro a
    have b := hc a
    simp only [occ_append] at b ⊢
    omega
  constructor
  · intro h
    have good := safe_ends hc hf hp hq ep eq hij hst h
    exact (safe_count_swap l u hp hq ep eq good).symm.trans h
  · intro h
    have good := safe_ends hd hg hp hq ep eq hij hst h
    exact (safe_count_swap l u hp hq ep eq good).trans h

/-- Nonoriented finite paths generate the repeated-block partition on
    saturated letters. Singletons occur as paths of length zero. -/
inductive Joined (edges : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (x) : Joined edges x x
  | extend {x y z} : Joined edges x y → (edges y z ∨ edges z y) → Joined edges x z

def SameBlock (r : Nat) (w : Word) (x y : Nat) : Prop :=
  occ x w = r ∧ occ y w = r ∧ Joined (Link r w) x y

theorem sameBlock_swap {p q : Word} {i j s t r : Nat} (l u : Word)
    (hp : p.head? = some i) (hq : q.head? = some j)
    (ep : p.getLast? = some s) (eq : q.getLast? = some t)
    (hij : i ≠ j) (hst : s ≠ t)
    (hc : cap r (l ++ p ++ q ++ u))
    (hf : Factor (privatePhase p q) (l ++ p ++ q ++ u))
    (hg : Factor (privatePhase p q) (l ++ q ++ p ++ u)) (x y : Nat) :
    SameBlock r (l ++ p ++ q ++ u) x y ↔ SameBlock r (l ++ q ++ p ++ u) x y := by
  have e : Link r (l ++ p ++ q ++ u) = Link r (l ++ q ++ p ++ u) :=
    funext fun a => funext fun b => propext (repeatedLink_swap l u hp hq ep eq hij hst hc hf hg a b)
  simp only [SameBlock, e, occ_append]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by omega, by omega, h3⟩

/-- Every repeated link inside a proper or improper literal factor remains
    a link of a capped enclosing word. To pull a block distinction back
    from the enclosing tester, only this direction is needed. -/
theorem link_factor {r x y : Nat} {w u : Word} (f : Factor u w)
    (hc : cap r w) (h : Link r u x y) : Link r w x y := by
  have bound := out_bound x y (y+1) (by omega) w
  have ceil := hc x
  obtain ⟨l,t,rfl⟩ := f
  unfold Link at *
  rw [bigram_append, bigram_append] at bound ⊢
  omega

theorem joined_of_imp {e d : Nat → Nat → Prop} {a b : Nat}
    (h : ∀ x y, e x y → d x y) (j : Joined e a b) : Joined d a b := by
  induction j with
  | refl => exact .refl _
  | extend walk last ih =>
    exact .extend ih (last.imp (h _ _) (h _ _))

theorem sameBlock_factor {r x y : Nat} {w u : Word} (f : Factor u w)
    (hc : cap r w) (h : SameBlock r u x y) : SameBlock r w x y := by
  obtain ⟨hx,hy,hj⟩ := h
  refine ⟨?_,?_,joined_of_imp (fun _ _ hh => link_factor f hc hh) hj⟩
  all_goals
    obtain ⟨l,t,rfl⟩ := f
    have bx := hc x
    have by' := hc y
    simp only [occ_append] at bx by' ⊢
    omega

end Problem455Swap

end

/- Begin Problem455DonorInterval (from finite-semigroup-identity-bases). -/
section




namespace P455DonorInterval
universe u v
variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

/-- Count the contributions of one chosen donor and all other variables
    separately, with equality for every source word. -/
theorem split_contributions (h : α → List β) (w : List α) (x : α) (s : β) :
    (w.flatMap h).count s = w.count x * (h x).count s +
      ((w.filter (fun a => decide (a ≠ x))).flatMap h).count s := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases e : a = x
    · subst a
      simp [List.count_cons, Nat.add_mul, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    · simp [List.count_cons, e, Ne.symm e, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A label contributed by a positively saturated source variable is
    contributed exactly once per occurrence, and by no other variable
    present in the evaluated side. A global cap only on this label suffices. -/
theorem exclusive (h : α → List β) (w : List α) (x : α) (s : β) (r : Nat)
    (hr : 0 < r) (hx : w.count x = r) (mem : s ∈ h x)
    (bound : (w.flatMap h).count s ≤ r) :
    (h x).count s = 1 ∧
    (∀ y ∈ w, y ≠ x → s ∉ h y) ∧ (w.flatMap h).count s = r := by
  have spl := split_contributions h w x s
  rw [hx] at spl
  have pos := List.count_pos_iff.mpr mem
  have one : (h x).count s = 1 := by
    apply Classical.byContradiction
    intro diff
    have two : 2 ≤ (h x).count s := by omega
    have ge := Nat.mul_le_mul_left r two
    rw [Nat.mul_two] at ge
    omega
  rw [one,Nat.mul_one] at spl
  have none : s ∉ (w.filter (fun a => decide (a ≠ x))).flatMap h :=
    List.count_eq_zero.mp (by omega)
  refine ⟨one,?_,by omega⟩
  intro y hy hne in_y
  apply none
  exact List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr ⟨hy,by simpa using hne⟩,in_y⟩

/-- Within any chosen sublist of the evaluated source, occurrence numbers
    for an exclusively supplied label agree with those of its source variable. -/
theorem count_on_subword (h : α → List β) (w u : List α) (x : α) (s : β)
    (inside : ∀ y ∈ u, y ∈ w) (single : (h x).count s = 1)
    (exclusive : ∀ y ∈ w, y ≠ x → s ∉ h y) :
    (u.flatMap h).count s = u.count x := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have rest := ih (fun y hy => inside y (by simp [hy]))
    by_cases eq : a = x
    · subst a; simp [List.count_cons,single,rest,Nat.add_comm]
    · have na := exclusive a (inside a (by simp)) eq
      simp [List.count_cons,eq,Ne.symm eq,List.count_eq_zero.mpr na,rest]

/-- The literal open interval between corresponding consecutive copies of s.
    The final equality identifies the zero-based index of its left endpoint;
    the absence clause certifies consecutiveness in the output word. -/
theorem consecutive_interval (h : α → List β) (U L I R : List α)
    (x : α) (s : β) (p q : List β) (r : Nat)
    (cut : U = L ++ [x] ++ I ++ [x] ++ R) (consecutive : x ∉ I)
    (image : h x = p ++ [s] ++ q)
    (saturated : U.count x = r) (bounded : (U.flatMap h).count s ≤ r) :
    (∀ y ∈ U, y ≠ x → s ∉ h y) ∧ s ∉ p ∧ s ∉ q ∧
    s ∉ q ++ I.flatMap h ++ p ∧
    U.flatMap h = (L.flatMap h ++ p) ++ [s] ++ (q ++ I.flatMap h ++ p) ++
                   [s] ++ (q ++ R.flatMap h) ∧
    (L.flatMap h ++ p).count s = L.count x ∧ (U.flatMap h).count s = r := by
  have hr : 0 < r := by
    rw [← saturated]
    exact List.count_pos_iff.mpr (by simp [cut])
  have hx : s ∈ h x := by simp [image]
  obtain ⟨single,noOther,full⟩ := exclusive h U x s r hr saturated hx bounded
  have single' := single
  simp only [image,List.count_append,List.count_singleton_self] at single'
  have hp : s ∉ p := List.count_eq_zero.mp (by omega)
  have hq : s ∉ q := List.count_eq_zero.mp (by omega)
  have inner : (I.flatMap h).count s = I.count x := count_on_subword h U I x s
    (fun y hy => by simp [cut,hy]) single noOther
  have hi : s ∉ I.flatMap h := List.count_eq_zero.mp (inner.trans (List.count_eq_zero.mpr consecutive))
  have left := count_on_subword h U L x s (fun y hy => by simp [cut,hy]) single noOther
  exact ⟨noOther,hp,hq,by simp [hp,hq,hi],by simp [cut,image,List.flatMap_append,List.append_assoc],
    by simp [left,List.count_eq_zero.mpr hp],full⟩

omit [DecidableEq α] [DecidableEq β] in
/-- Once an occupant is excluded from the boundary donor's image, some
    literal name of the open source slot supplies it. No global condition
    on the other images or gap alphabets enters this inference. -/
theorem interior_supplier (h : α → List β) (I : List α) (x : α) (s t : β)
    (p q : List β) (image : h x = p ++ [s] ++ q)
    (occupies : t ∈ q ++ I.flatMap h ++ p) (other : t ∉ h x) :
    ∃ y ∈ I, t ∈ h y := by
  have nowhere := other
  simp only [image,List.mem_append,List.mem_singleton,not_or] at nowhere
  simp only [List.mem_append] at occupies
  rcases occupies with (hq | hi) | hp
  · exact False.elim (nowhere.2 hq)
  · exact List.mem_flatMap.mp hi
  · exact False.elim (nowhere.1.1 hp)

/-- If the literal output is a factor of a capped enclosing variant, every
    copy of s occurs in that factor. In particular external context cannot
    change the absolute occurrence indices of its two slot endpoints. -/
theorem enclosing_context (F left right : List β) (s : β) (r : Nat)
    (saturated : F.count s = r) (capped : (left ++ F ++ right).count s ≤ r) :
    s ∉ left ∧ s ∉ right := by
  simp only [List.count_append,saturated] at capped
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

end P455DonorInterval

end

/- Begin Problem455MathlibCode (from finite-semigroup-identity-bases). -/
section



namespace P455MathlibCode
open Turing Turing.PartrecToTM2

def pos : List Bool → PosNum
  | [] => .one
  | true :: xs => .bit1 (pos xs)
  | false :: xs => .bit0 (pos xs)

def wire (xs : List Bool) : Nat := pos xs.reverse

def letter : Bool → Γ' | false => .bit0 | true => .bit1

theorem trPos (xs : List Bool) : trPosNum (pos xs) = xs.map letter ++ [.bit1] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [pos,trPosNum,letter,ih]

theorem raw_main (xs : List Bool) :
    (trList [wire xs]).reverse = .cons :: .bit1 :: xs.map letter := by
  simp [wire,trNat,PosNum.of_to_nat,trNum,trPos,← List.map_reverse]

theorem pos_injective : Function.Injective pos := by
  intro xs
  induction xs with
  | nil => rintro (_|⟨_ | _,_⟩) h <;> simp [pos] at *
  | cons b xs ih =>
    rintro (_ | ⟨c,cs⟩) h
    · cases b <;> simp [pos] at h
    · cases b <;> cases c <;> simp [pos] at h ⊢ <;> exact ih h

theorem wire_injective : Function.Injective wire := by
  intro x y h
  have hn := congrArg (fun n : Nat => (n : Num)) h
  simp only [wire,PosNum.of_to_nat,Num.pos.injEq] at hn
  simpa using congrArg List.reverse (pos_injective hn)

def op (b : Bool) (n : Nat) := if b = true then (n+n)+1 else n+n

theorem pos_fold (xs : List Bool) : (pos xs : Nat) = xs.foldr op 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [pos,op,List.foldr,PosNum.cast_bit0,PosNum.cast_bit1,ih]

theorem wire_prim : Primrec wire := by
  have h : Primrec (fun z : Bool × Nat => op z.1 z.2) := by
    exact Primrec.ite (Primrec.eq.comp Primrec.fst (.const true))
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd Primrec.snd) (.const 1))
      (Primrec.nat_add.comp Primrec.snd Primrec.snd)
  exact (Primrec.list_foldr Primrec.list_reverse (.const 1) (h.comp Primrec.snd).to₂).of_eq
    fun xs => (pos_fold xs.reverse).symm

def candidate (n : Nat) := (Encodable.decode (α := List Bool) n).getD []
def check (z n : Nat) : Option (List Bool) :=
  if wire (candidate n) = z then some (candidate n) else none

theorem check_prim : Primrec₂ check := by
  have h : Primrec candidate := Primrec.option_getD.comp Primrec.decode (.const [])
  exact (Primrec.ite (Primrec.eq.comp (wire_prim.comp (h.comp Primrec.snd)) Primrec.fst)
    (Primrec.option_some.comp (h.comp Primrec.snd)) (.const none)).to₂

theorem find_wire (x : List Bool) : x ∈ Nat.rfindOpt (check (wire x)) := by
  have ok : check (wire x) (Encodable.encode x) = some x := by simp [check,candidate]
  have d := Nat.rfindOpt_dom.mpr ⟨_,x,ok⟩
  have h := Part.get_mem d
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  unfold check at hn
  split at hn
  next ht => exact Eq.mp (congrArg (fun b => b ∈ Nat.rfindOpt (check (wire x)))
    ((Option.some.inj hn).symm.trans (wire_injective ht))) h
  next => contradiction

/-- One finite partial-recursive instruction tree, fixed before all inputs,
    operates on the sentinel-terminated positive integer wire codes. -/
theorem compile {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ToPartrec.Code, ∀ x, [wire (f x)] ∈ c.eval [wire x] := by
  let F : Nat →. Nat := fun n => (Nat.rfindOpt (check n)).map (fun x => wire (f x))
  have hF : Partrec F := (Partrec.rfindOpt check_prim.to_comp).map (((wire_prim.to_comp.comp hf).comp Computable.snd).to₂)
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hF)
  refine ⟨c,fun x => ?_⟩
  let v : List.Vector Nat 1 := ⟨[wire x],rfl⟩
  rw [show c.eval [wire x] = _ from hc v]
  exact (Part.mem_map_iff _).mpr ⟨_,(Part.mem_map_iff _).mpr ⟨_,find_wire x,rfl⟩,rfl⟩

end P455MathlibCode

end

/- Begin Problem455MathlibMarker (from finite-semigroup-identity-bases). -/
section

namespace P455MathlibMarker
open Turing

variable {K : Type} {G : K → Type} {L V : Type} [DecidableEq K]

abbrev Track := TM2to1.Γ' K G

def safe : TM1.Stmt (Track (G := G)) L V → Prop
  | .move _ s | .load _ s => safe s
  | .write w s => (∀ a v, (w a v).1 = a.1) ∧ safe s
  | .branch _ p q => safe p ∧ safe q
  | .goto _ | .halt => True

omit [DecidableEq K] in
theorem trNormal_safe (s : TM2.Stmt G L V) : safe (TM2to1.trNormal s) := by
  induction s <;> simp_all [TM2to1.trNormal,safe]

theorem tr_safe (M : L → TM2.Stmt G L V) (q) : safe (TM2to1.tr M q) := by
  cases q with
  | normal => exact trNormal_safe _
  | ret => exact ⟨trNormal_safe _,True.intro⟩
  | go k s q => cases s <;> simp [TM2to1.tr,TM2to1.trStAct,safe]

variable [Inhabited L] [Inhabited V]
variable (M : L → TM1.Stmt (Track (G := G)) L V)

def safeState (q : TM1to0.Λ' M) := ∀ p ∈ q.1, safe p

def preserves (a : Track (G := G)) : TM0.Stmt (Track (G := G)) → Prop
  | .move _ => True
  | .write b => b.1=a.1

variable (hm : ∀ l, safe (M l))
include hm

omit [DecidableEq K] [Inhabited L] [Inhabited V] in
theorem trAux_safe (a : Track (G := G)) (p : TM1.Stmt (Track (G := G)) L V)
    (hp : safe p) (v) :
    safeState M (TM1to0.trAux M a p v).1 ∧ preserves a (TM1to0.trAux M a p v).2 := by
  induction p generalizing v with
  | move _ q => simpa [TM1to0.trAux,safeState,preserves,safe] using hp
  | write w q => exact ⟨fun _ h => Option.some.inj h ▸ hp.2, hp.1 _ _⟩
  | load _ _ ih => exact ih hp _
  | branch b p q ih₁ ih₂ =>
    cases e : b a v <;> simp only [TM1to0.trAux,e,cond] <;> first | exact ih₁ hp.1 v | exact ih₂ hp.2 v
  | goto l => simpa [TM1to0.trAux,safeState,preserves] using hm (l a v)
  | halt => simp [TM1to0.trAux,safeState,preserves]

omit [DecidableEq K] in
theorem guarded {S : Finset (TM1to0.Λ' M)} (hs : TM0.Supports (TM1to0.tr M) ↑S) :
    ∃ U : Finset (TM1to0.Λ' M), TM0.Supports (TM1to0.tr M) ↑U ∧
      ∀ q ∈ U, ∀ a q' b, (TM1to0.tr M) q a = some (q',.write b) → b.1=a.1 := by
  classical
  refine ⟨S.filter (safeState M), ⟨?_,?_⟩,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨hs.1, ?_⟩
    intro p hp
    change some (M default) = some p at hp
    exact (Option.some.inj hp) ▸ hm default
  · rintro ⟨_ | p,v⟩ a q' s step good
    · contradiction
    obtain ⟨mem,safeP⟩ := Finset.mem_filter.mp good
    have hp := safeP p rfl
    have h := (trAux_safe M hm a p hp v).1
    exact Finset.mem_filter.mpr ⟨hs.2 step mem,(congrArg (safeState M) (congrArg Prod.fst (Option.some.inj step))).mp h⟩
  · rintro ⟨_ | p,v⟩ good a q' b step
    · contradiction
    have hp := (Finset.mem_filter.mp good).2 p rfl
    have h := (trAux_safe M hm a p hp v).2
    exact (congrArg (preserves a) (congrArg Prod.snd (Option.some.inj step))).mp h

end P455MathlibMarker

end

/- Begin Problem455ObservationBridge (from finite-semigroup-identity-bases). -/
section
/- Literal profile-frame move and the observations of marked testers.
   Names are natural numbers. All occurrence indices in this file are zero-based. -/

namespace P455Closure.Move
open Problem455
variable {r : Nat} {Allowed : List Bool → Prop} {Mark : Nat → Nat → Prop}
  {u v : List Nat}

/-- Extract adjacent, commonly indexed block occurrences from a literal frame.
    No position, marked projection, or protected-slot preservation is a premise. -/
theorem asSlotMove (h : P455Closure.Move r Allowed Mark u v) :
    ∃ s : Slots.Move (r-2), u = Slots.before s ∧ v = Slots.after s ∧
      (∀ a ∈ s.p, ∀ b ∈ s.q, ¬ Mark a b ∧ ¬ Mark b a) ∧ 16 ≤ r := by
  obtain ⟨f,bit,l,t,hf,hu,hv,hc⟩ := h
  have hr := hf.1
  have hx : ∀ x, x ∈ f.p ∨ x ∈ f.q →
      (l ++ f.early ++ f.mid ++ f.beforeMutable).count x = r-2 := by
    intro x hx
    have hh := f.mutable_index hf bit l t (hu ▸ hc) x hx
    omega
  obtain ⟨_,_,_,np,nq,dis,marks,_⟩ := hf
  let s : Slots.Move (r-2) :=
    { pre := l ++ f.early ++ f.mid ++ f.beforeMutable
      p := f.p
      q := f.q
      post := f.beforeFinalP ++ f.p ++ f.beforeFinalQ ++ f.q ++ t
      dp := np
      dq := nq
      disjoint := dis
      indexP := fun x m => hx x (.inl m)
      indexQ := fun x m => hx x (.inr m) }
  cases bit with
  | false =>
    refine ⟨s,?_,?_,marks,by omega⟩ <;>
      simp [s, hu, hv, Slots.before, Slots.after, Frame.core, Frame.pair, List.append_assoc]
  | true =>
    let t' : Slots.Move (r-2) :=
      { pre := s.pre
        p := s.q
        q := s.p
        post := s.post
        dp := s.dq
        dq := s.dp
        disjoint := fun x hx hx' => s.disjoint x hx' hx
        indexP := s.indexQ
        indexQ := s.indexP }
    refine ⟨t',?_,?_,(fun x hx y hy => (marks y hy x hx).symm),by omega⟩ <;>
      simp [s, t', hu, hv, Slots.before, Slots.after, Frame.core, Frame.pair, List.append_assoc]

theorem order_iff (h : P455Closure.Move r Allowed Mark u v) (pat : List Slots.Event)
    (idx : ∀ e ∈ pat, e.2 ≠ r-2) : Slots.sees u pat ↔ Slots.sees v pat := by
  obtain ⟨s,rfl,rfl,_⟩ := asSlotMove h
  exact Slots.immutable_pattern s pat idx

theorem slot_iff (h : P455Closure.Move r Allowed Mark u v) (owner i a : Nat)
    (hi : Slots.slotStart i) : Slots.occupies u owner i a ↔ Slots.occupies v owner i a := by
  obtain ⟨s,rfl,rfl,_,hr⟩ := asSlotMove h
  have h1 : i ≠ r-2 := by unfold Slots.slotStart at hi; omega
  have h2 : i+1 ≠ r-2 := by unfold Slots.slotStart at hi; omega
  exact exists_congr (fun j => Slots.open_slot_event s owner i (i+1) (a,j) h1 h2)

theorem marked_proj (h : P455Closure.Move r Allowed Mark u v) (a b : Nat)
    (hm : Mark a b) : Slots.select [a,b] u = Slots.select [a,b] v := by
  obtain ⟨s,rfl,rfl,marks,_⟩ := asSlotMove h
  apply Slots.protected_projection
  by_cases hap : a ∈ s.p
  · right
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun eq => s.disjoint a hap (eq ▸ hx),
           fun eq => (marks a hap b (eq ▸ hx)).1 hm⟩
  · by_cases hbp : b ∈ s.p
    · right
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun eq => (marks b hbp a (eq ▸ hx)).2 hm,
             fun eq => s.disjoint b hbp (eq ▸ hx)⟩
    · left
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun eq => hap (eq ▸ hx),fun eq => hbp (eq ▸ hx)⟩

theorem typed_iff (h : P455Closure.Move r Allowed Mark u v) (a b : Nat)
    (tag : List Bool) (hne : a ≠ b) (hlen : tag.length+16 = r) :
    Slots.typed u a b tag ↔ Slots.typed v a b tag := by
  constructor
  · obtain ⟨s,rfl,rfl,_⟩ := asSlotMove h
    exact Slots.type_forward s a b tag hne (by omega)
  · obtain ⟨s,hu,hv,_⟩ := asSlotMove h.symm
    rw [hu,hv]
    exact Slots.type_forward s a b tag hne (by omega)

end P455Closure.Move

end

/- Begin Problem455Finite (from finite-semigroup-identity-bases). -/
section



namespace Problem455Finite

def rules (r : Nat) (allow : List Bool → Prop) (mark : Nat → Nat → Prop) :
    P455Quotient.Rules Nat where
  r := r
  step := P455Closure.Move r allow mark
  reverse := P455Closure.Move.symm
  counts := P455Closure.Move.count_eq
  extend h l t := P455Closure.Move.extend_of_cap h l t

open P455Quotient

/-- Enumerate all words of length at most n on the input list alphabet.
    Duplicates in the alphabet are harmless. -/
def wordsUpTo (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun a => (wordsUpTo alphabet n).map (List.cons a))

theorem covered (a : List α) (n : Nat) (w : List α) (len : w.length ≤ n)
    (names : ∀ x ∈ w, x ∈ a) : w ∈ wordsUpTo a n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp_all [wordsUpTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons x w =>
      have hx := names x (by simp)
      have hl : w.length ≤ n := by simpa using len
      have hw := ih w hl (fun z hz => names z (by simp [hz]))
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨x,hx,List.mem_map.mpr ⟨w,hw,rfl⟩⟩

theorem good_bound [DecidableEq α] (R : Rules α) (T w : Word α)
    (good : Good R T w) : w.length ≤ T.length ∧ ∀ x ∈ w, x ∈ T := by
  obtain ⟨v,path,l,t,hv⟩ := good
  have perm := List.perm_iff_count.mpr (count_walk R path)
  have len := perm.length_eq
  refine ⟨?_,?_⟩
  · simp only [hv,List.length_append] at len
    omega
  · intro x hx
    apply perm.mem_iff.mpr
    simp [hv,hx]

/-- A list of every quotient element, possibly with repeated entries.
    This enumerates the explicit zero even for an empty template. -/
def carrier [DecidableEq α] (R : Rules α) (T : Word α) : List (Q R T) :=
  zero R T :: (wordsUpTo T T.length).map (ofWord R T)

theorem carrier_complete [DecidableEq α] (R : Rules α) (T : Word α) (q : Q R T) :
    q ∈ carrier R T := by
  by_cases dead : q = zero R T
  · simp [carrier,dead]
  · obtain ⟨w,good,e⟩ := nonzero_representative R q dead
    obtain ⟨len,names⟩ := good_bound R T w good
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, covered T T.length w len names, e⟩)

end Problem455Finite

end

/- Begin Problem455BlockBridge (from finite-semigroup-identity-bases). -/
section



namespace Problem455BlockBridge
open P455Closure
open Problem455Swap

theorem occ_count (a : Nat) (w : List Nat) : occ a w = w.count a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : a = b
    · subst b; simp [occ, ih, List.count_cons, Nat.add_comm]
    · simp [occ, ih, List.count_cons, h, Ne.symm h]

def leftPart (f : Frame Nat) (l : List Nat) :=
  l ++ f.early ++ f.mid ++ f.beforeMutable
def rightPart (f : Frame Nat) (t : List Nat) :=
  f.beforeFinalP ++ f.p ++ f.beforeFinalQ ++ f.q ++ t

theorem frame_false (f : Frame Nat) (l t : List Nat) :
    l ++ f.core false ++ t = leftPart f l ++ f.p ++ f.q ++ rightPart f t := by
  simp [leftPart, rightPart, Frame.core, Frame.pair, List.append_assoc]

theorem frame_true (f : Frame Nat) (l t : List Nat) :
    l ++ f.core true ++ t = leftPart f l ++ f.q ++ f.p ++ rightPart f t := by
  simp [leftPart, rightPart, Frame.core, Frame.pair, List.append_assoc]

theorem early_factor (f : Frame Nat) (l t : List Nat) (b : Bool) :
    Factor (privatePhase f.p f.q) (l ++ f.core b ++ t) := by
  refine ⟨l, f.mid ++ f.beforeMutable ++ f.pair b ++ f.beforeFinalP ++ f.p ++
      f.beforeFinalQ ++ f.q ++ t, ?_⟩
  simp [Frame.core, Frame.early, privatePhase, List.append_assoc]

theorem frameLink {r : Nat} {allow : List Bool → Prop} {mark : Nat → Nat → Prop}
    (f : Frame Nat) (l t : List Nat) (wf : f.Valid r allow mark)
    (hc : Cap r (l ++ f.core false ++ t)) (x y : Nat) :
    Link r (l ++ f.core false ++ t) x y ↔ Link r (l ++ f.core true ++ t) x y := by
  have pn : f.p ≠ [] := by simp [Frame.p]
  have qn : f.q ≠ [] := by simp [Frame.q]
  let i := f.pHead
  let j := f.q.head qn
  let s := f.p.getLast pn
  let z := f.qLast
  have hp : f.p.head? = some i := rfl
  have hq : f.q.head? = some j := List.head?_eq_head qn
  have ep : f.p.getLast? = some s := List.getLast?_eq_getLast pn
  have eq : f.q.getLast? = some z := by simp [Frame.q,z]
  have disj := wf.2.2.2.2.2.1
  have hpMem : i ∈ f.p := by simp [i, Frame.p]
  have hqMem : j ∈ f.q := List.head_mem _
  have epMem : s ∈ f.p := List.getLast_mem _
  have eqMem : z ∈ f.q := by simp [z,Frame.q]
  have hij : i ≠ j := fun h => disj i hpMem (h ▸ hqMem)
  have hsz : s ≠ z := fun h => disj s epMem (h ▸ eqMem)
  have cf : cap r (l ++ f.core false ++ t) := by
    intro a
    rw [occ_count]
    exact hc a
  have ef := early_factor f l t false
  have et := early_factor f l t true
  rw [frame_false] at cf ef ⊢
  rw [frame_true] at et ⊢
  exact repeatedLink_swap _ _ hp hq ep eq hij hsz cf ef et x y

/-- Invariance of each repeated adjacent pair under the actual frame move. -/
theorem move_link {r : Nat} {allow : List Bool → Prop} {mark : Nat → Nat → Prop}
    {u v : List Nat} (h : Move r allow mark u v) (x y : Nat) :
    Link r u x y ↔ Link r v x y := by
  have hd := h.cap_right
  obtain ⟨f,b,l,t,hf,rfl,rfl,hc⟩ := h
  cases b
  · exact frameLink f l t hf hc x y
  · exact (frameLink f l t hf hd x y).symm

/-- The repeated-block relation consists of saturated endpoints and paths
    in the fixed graph of repeated links. -/
theorem move_sameBlock {r : Nat} {allow : List Bool → Prop} {mark : Nat → Nat → Prop}
    {u v : List Nat} (h : Move r allow mark u v) (x y : Nat) :
    SameBlock r u x y ↔ SameBlock r v x y := by
  have rel : Link r u = Link r v := funext fun a => funext fun b => propext (move_link h a b)
  simp only [SameBlock,rel,occ_count,h.count_eq]

end Problem455BlockBridge

end

/- Begin Problem455MathlibTM (from finite-semigroup-identity-bases). -/
section

/- The compilation fixes a finite machine before the input. Its exact
   terminal tape equals the same physical encoding of the output list. -/
namespace P455MathlibTM
open Turing PartrecToTM2 P455MathlibCode

abbrev Track := TM2to1.Γ' K' (fun _ => Γ')

instance stackFinite : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack},fun k => by cases k <;> simp⟩

def cell (bottom : Bool) (s : Γ') : Track :=
  (bottom, Function.update (fun _ => none) K'.main (some s))

def image (x : List Bool) : List Track :=
  cell true .cons :: cell false .bit1 :: x.map (fun b => cell false (letter b))

theorem tr_input (x : List Bool) :
    TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [wire x]) = image x := by
  unfold TM2to1.trInit
  rw [raw_main]
  simp [image,cell,List.map_map,Function.comp_def,List.headI]

theorem unique_sim {K : Type} {G : K → Type} {L V : Type}
    {u : TM2.Cfg G L V} {a b}
    (ha : TM2to1.TrCfg u a) (hb : TM2to1.TrCfg u b) : a=b := by
  cases ha with
  | mk t ht =>
    cases hb with
    | mk s hs =>
      have eq : t=s := by
        apply ListBlank.ext
        intro n
        funext k
        have h := congrArg (fun z => ListBlank.nth z n) ((ht k).trans (hs k).symm)
        simpa only [proj_map_nth] using h
      subst s
      rfl

theorem final_config {K : Type} {G : K → Type} {L V : Type}
    {u : TM2.Cfg G L V} {a} (h : TM2to1.TrCfg u a) (val : V) :
    TM2to1.TrCfg ⟨(none : Option L),val,u.stk⟩ ⟨none,val,a.Tape⟩ := by
  cases h with
  | mk t ht => exact .mk t ht

theorem stack_update (x : List Γ') :
    Function.update (fun _ : K' => ([] : List Γ')) .main x = K'.elim x [] [] [] := by
  funext k
  cases k <;> simp [K'.elim,Function.update]

/-- Finiteness of the actual alphabet, a finite support of reachable
    control labels and full bilateral tape equality at a genuine halt. -/
theorem supported {f : List Bool → List Bool} (hf : Computable f) :
    ∃ (L : Type) (_ : Inhabited L) (M : TM0.Machine Track L) (S : Finset L),
       TM0.Supports M (S : Set L) ∧
       (∀ q ∈ S, ∀ a q' b, M q a = some (q',.write b) → b.1=a.1) ∧
       ∀ x, ∃ q, (⟨q,Tape.mk₁ (image (f x))⟩ : TM0.Cfg Track L) ∈
         StateTransition.eval (TM0.step M) (TM0.init (image x)) := by
  classical
  obtain ⟨c, hc⟩ := compile hf
  letI : Inhabited PartrecToTM2.Λ' := ⟨trNormal c .halt⟩
  let M₁ := TM2to1.tr PartrecToTM2.tr
  let M₀ := TM1to0.tr M₁
  obtain ⟨S,hs,mark⟩ := P455MathlibMarker.guarded M₁ (P455MathlibMarker.tr_safe _)
    (TM1to0.tr_supports M₁ (TM2to1.tr_supports _ (PartrecToTM2.tr_supports c .halt)))
  refine ⟨_,inferInstance,M₀,S,hs,mark,?_⟩
  intro x
  let v := [wire x]
  let w := [wire (f x)]
  have run : PartrecToTM2.halt w ∈ StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c v) := by
    rw [PartrecToTM2.tr_eval]
    exact (Part.mem_map_iff _).mpr ⟨_,hc x,rfl⟩
  have e (u : List Nat) : PartrecToTM2.init c u = TM2.init (Λ := PartrecToTM2.Λ') (σ := Option Γ') K'.main (trList u) := by
    simp [PartrecToTM2.init,TM2.init,stack_update]
    rfl
  rw [e] at run
  obtain ⟨b, hb, rb⟩ := StateTransition.tr_eval (TM2to1.tr_respects PartrecToTM2.tr)
    (TM2to1.trCfg_init (Γ := fun _ : K' => Γ') (Λ := PartrecToTM2.Λ') (σ := Option Γ') K'.main (trList v)) run
  have standard := TM2to1.trCfg_init (Γ := fun _ : K' => Γ') (Λ := PartrecToTM2.Λ') (σ := Option Γ') K'.main (trList w)
  have target := final_config standard (none : Option Γ')
  simp only [TM2.init,stack_update,TM1.init] at target
  have eq := unique_sim hb target
  subst b
  obtain ⟨d, hd, rd⟩ := StateTransition.tr_eval (TM1to0.tr_respects M₁) rfl rb
  subst d
  refine ⟨(none,none),?_⟩
  dsimp only [v,w] at rd
  rw [tr_input, tr_input] at rd
  change (⟨(none, none), Tape.mk₁ (image (f x))⟩ : TM0.Cfg Track (TM1to0.Λ' M₁)) ∈
    StateTransition.eval (TM0.step (TM1to0.tr M₁))
      ⟨(some (M₁ default), none), Tape.mk₁ (image x)⟩
  exact rd

end P455MathlibTM

end

/- Begin Problem455FactorSlots (from finite-semigroup-identity-bases). -/
section




namespace Problem455.Slots

def shift (n : Nat → Nat) (e : Event) : Event := (e.1, n e.1 + e.2)
def unshift (n : Nat → Nat) (e : Event) : Event := (e.1, e.2 - n e.1)

@[simp] theorem unshift_shift (n : Nat → Nat) (e : Event) :
    unshift n (shift n e) = e := by cases e; simp [unshift, shift, Nat.add_sub_cancel_left]

theorem stamp_shift (extra n : Nat → Nat) (w : Word) :
    stamp (fun x => extra x + n x) w = (stamp n w).map (shift extra) := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    have he : advance (fun x => extra x + n x) [a] =
      (fun x => extra x + advance n [a] x) := by funext x; simp [advance, Nat.add_assoc]
    simp only [stamp, List.map_cons, he, ih, shift]

theorem labels_of_stamp (n : Nat → Nat) (w : Word) :
    (stamp n w).map Prod.fst = w := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih => simp [stamp, ih]

theorem stamped_mem_label (n : Nat → Nat) (w : Word) (e : Event)
    (h : e ∈ stamp n w) : e.1 ∈ w := by
  rw [← labels_of_stamp n w]
  exact List.mem_map_of_mem h

theorem events_of_factor (l f t : Word) :
    events (l ++ f ++ t) =
      events l ++ ((events f).map (shift (fun a => l.count a)) ++
        stamp (fun a => l.count a + f.count a) t) := by
  have hn : advance (fun _ => 0) l = (fun a => l.count a) := by funext a; simp [advance]
  have hh := stamp_shift (fun a => l.count a) (fun _ => 0) f
  simp only [Nat.add_zero] at hh
  simp only [List.append_assoc, events, stamp_append, hn, hh]
  rfl

theorem trim_left {α : Type} {a : α} {pat u v : List α}
    (ha : a ∉ u) (h : (a :: pat).Sublist (u ++ v)) : (a :: pat).Sublist v := by
  induction u with
  | nil => exact h
  | cons c u ih =>
    cases h with
    | cons _ h => exact ih (fun hh => ha (by simp [hh])) h
    | cons_cons _ _ => exact False.elim (ha (by simp))

theorem trim_three {α : Type} {a e b : α} {l f t : List α}
    (ha : a ∉ l) (hb : b ∉ t) :
    [a,e,b].Sublist (l ++ (f ++ t)) ↔ [a,e,b].Sublist f := by
  constructor
  · intro h
    have h' := (trim_left ha h).reverse
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.singleton_append] at h'
    have hh := (trim_left (by simpa using hb : b ∉ t.reverse) h').reverse
    simpa using hh
  · intro h
    exact List.sublist_append_of_sublist_right (List.sublist_append_of_sublist_left h)

/-- No assumption on the number of outside copies of the occupant. Its
    occurrence number is shifted on entering the surrounding word. -/
theorem factor_occupies (l f t : Word) (owner i a : Nat) (hl : owner ∉ l) (ht : owner ∉ t) :
    occupies (l ++ f ++ t) owner i a ↔ occupies f owner i a := by
  have hz := List.count_eq_zero.mpr hl
  have left : (owner, i) ∉ events l := fun hm => hl (stamped_mem_label _ _ _ hm)
  have right : (owner, i + 1) ∉ stamp (fun x => l.count x + f.count x) t :=
    fun hm => ht (stamped_mem_label _ _ _ hm)
  let n := fun x => l.count x
  have shiftS : ∀ j, unshift n (owner,j) = (owner,j) := by simp [unshift, n, hz]
  have shiftF : ∀ j, shift n (owner,j) = (owner,j) := by simp [shift,n,hz]
  constructor
  · rintro ⟨k,h⟩
    unfold sees at h
    rw [events_of_factor] at h
    have hh := ((trim_three left right).mp h).map (unshift n)
    refine ⟨k-n a,?_⟩
    simpa [sees, List.map_map, Function.comp_def, Nat.add_sub_cancel_left, shiftS, unshift, shift, n, hz] using hh
  · rintro ⟨k,h⟩
    refine ⟨n a+k,?_⟩
    unfold sees
    rw [events_of_factor]
    apply (trim_three left right).mpr
    have hh := h.map (shift n)
    simpa [shiftF, shift, n, hz] using hh

/-- In a capped variant, saturation in a factor supplies the owner hypothesis.
    This also applies to non-consecutive arbitrary slot endpoints through the
    underlying three-event trimming lemma. -/
theorem saturated_factor_occupies (l f t : Word) (owner i a r : Nat)
    (cap : P455Closure.Cap r (l ++ f ++ t)) (sat : f.count owner = r) :
    occupies (l ++ f ++ t) owner i a ↔ occupies f owner i a := by
  have h := cap owner
  simp only [List.count_append, sat] at h
  exact factor_occupies l f t owner i a
    (List.count_eq_zero.mp (by omega)) (List.count_eq_zero.mp (by omega))

theorem saturated_factor_sees (l f t : Word) (pat : List Event) (r : Nat)
    (cap : P455Closure.Cap r (l ++ f ++ t))
    (sat : ∀ e ∈ pat, f.count e.1 = r) :
    sees (l ++ f ++ t) pat ↔ sees f pat := by
  have fresh : ∀ e ∈ pat, l.count e.1 = 0 ∧ e.1 ∉ t := by
    intro e he
    have hh := cap e.1
    simp only [List.count_append, sat e he] at hh
    exact ⟨by omega,List.count_eq_zero.mp (by omega)⟩
  let n := fun x => l.count x
  have left : ∀ e ∈ pat, e ∉ events l := fun e he hc =>
    (List.count_eq_zero.mp (fresh e he).1) (stamped_mem_label _ _ _ hc)
  have right : ∀ e ∈ pat, e ∉ stamp (fun x => l.count x + f.count x) t := fun e he hc =>
    (fresh e he).2 (stamped_mem_label _ _ _ hc)
  have hs : pat.map (shift n) = pat := by
    conv => rhs; rw [← List.map_id (l := pat)]
    apply List.map_congr_left
    intro e he
    simp [shift,n,(fresh e he).1]
  have hr : pat.map (unshift n) = pat := by
    conv => rhs; rw [← List.map_id (l := pat)]
    apply List.map_congr_left
    intro e he
    simp [unshift,n,(fresh e he).1]
  unfold sees
  rw [events_of_factor]
  constructor
  · intro h
    have mid := (h.of_sublist_append_right left).of_sublist_append_left right
    have hh := mid.map (unshift n)
    simpa [hr, List.map_map, Function.comp_def, Nat.add_sub_cancel_left, unshift, shift, n] using hh
  · intro h
    have hh := h.map (shift n)
    rw [hs] at hh
    exact List.sublist_append_of_sublist_right (List.sublist_append_of_sublist_left hh)

/- If an occupant is not saturated, its occurrence number can change even
   when the owner is saturated. Here 3 is the owner and the leading 7 is
   outside the factor. These closed examples are separate from the lemmas. -/
example : sees [3,7,3] [(3,0),(7,0),(3,1)] := by unfold sees; decide
example : ¬ sees [7,3,7,3] [(3,0),(7,0),(3,1)] := by unfold sees; decide
example : sees [7,3,7,3] [(3,0),(7,1),(3,1)] := by unfold sees; decide

end Problem455.Slots

end

/- Begin Problem455Uncrossed (from finite-semigroup-identity-bases). -/
section



namespace P455Uncrossed
open P455Closure Problem455Finite
abbrev W := List Nat
abbrev Tags := List Bool → Prop
abbrev Marks := Nat → Nat → Prop

def side (f : Frame Nat) (l k : W) (bit : Bool) := l ++ f.core bit ++ k

def Unmarked (mark : Marks) (h : Nat → W) (x y : Nat) : Prop :=
  ∀ a ∈ h x, ∀ b ∈ h y, ¬ mark a b ∧ ¬ mark b a

theorem nodup_of_counts (w : W) (h : ∀ a ∈ w, w.count a ≤ 1) : w.Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    apply List.nodup_cons.mpr
    have one := h a (by simp)
    simp only [List.count_cons_self] at one
    exact ⟨List.count_eq_zero.mp (by omega),
      ih fun b hb => by have hh := h b (by simp [hb]); simp [List.count_cons] at hh; omega⟩

theorem core_mem {r A M} (f : Frame Nat) (valid : f.Valid r A M)
    (bit : Bool) (a : Nat) (mem : a ∈ f.p ∨ a ∈ f.q) : (f.core bit).count a = r := by
  have base := valid.2.2.2.2.2.2.2 a mem
  cases bit
  · exact base
  · exact (f.count_core a true).trans base

def mappedFrame (f : Frame Nat) (h : Nat → W) (pHead : Nat) (pTail qInit : W)
    (qLast : Nat) : Frame Nat where
  pHead := pHead
  pTail := pTail
  qInit := qInit
  qLast := qLast
  tag := f.tag
  middle := f.middle.map (fun e => (e.1.flatMap h, e.2))
  beforeMutable := f.beforeMutable.flatMap h
  beforeFinalP := f.beforeFinalP.flatMap h
  beforeFinalQ := f.beforeFinalQ.flatMap h

theorem mid_image (f : Frame Nat) (h : Nat → W) (phead : Nat) (pt qi : W) (qlast : Nat)
    (hp : f.p.flatMap h = phead :: pt) (hq : f.q.flatMap h = qi ++ [qlast]) :
    f.mid.flatMap h = (mappedFrame f h phead pt qi qlast).mid := by
  simp only [Frame.mid,mappedFrame,List.flatMap_assoc,List.flatMap_map]
  congr 1
  funext z
  obtain ⟨w,b⟩ := z
  cases b <;> simp only [Function.comp_apply, Bool.false_eq_true, if_false, if_true,
    List.flatMap_append, hp, hq] <;> rfl

theorem core_image (f : Frame Nat) (h : Nat → W) (phead : Nat) (pt qi : W) (qlast : Nat)
    (hp : f.p.flatMap h = phead :: pt) (hq : f.q.flatMap h = qi ++ [qlast]) (bit : Bool) :
    (f.core bit).flatMap h = (mappedFrame f h phead pt qi qlast).core bit := by
  have mid := mid_image f h phead pt qi qlast hp hq
  cases bit <;> simp only [Frame.core,Frame.early,Frame.pair,Bool.false_eq_true,if_false,if_true,
    List.flatMap_append, mid, hp, hq] <;> rfl

theorem equal_or_move {r allow mark} (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (h : Nat → W) (clear : Unmarked mark h x y)
    (cap : Cap r ((side f l k bit).flatMap h)) :
    (side f l k bit).flatMap h = (side f l k (!bit)).flatMap h ∨
    Move r allow mark ((side f l k bit).flatMap h) ((side f l k (!bit)).flatMap h) := by
  have xmap : f.p.flatMap h = h x := by simp [hp]
  have ymap : f.q.flatMap h = h y := by simp [hq]
  by_cases empty : h x = [] ∨ h y = []
  · left
    rcases empty with hx | hy <;> cases bit <;>
      simp [side,Frame.core,Frame.pair,List.flatMap_append,xmap,ymap, *]
  right
  have nonX : h x ≠ [] := fun e => empty (Or.inl e)
  have nonY : h y ≠ [] := fun e => empty (Or.inr e)
  obtain ⟨phead,pt,p⟩ : ∃ a t, h x = a :: t := by cases hv : h x <;> simp_all
  obtain ⟨qi,qlast,q⟩ : ∃ t a, h y = t ++ [a] := by
    cases hv : (h y).reverse with
    | nil => have e := congrArg List.reverse hv; simp_all
    | cons a t => exact ⟨t.reverse,a,by simpa using congrArg List.reverse hv⟩
  let g := mappedFrame f h phead pt qi qlast
  have gp : g.p = h x := p.symm
  have gq : g.q = h y := q.symm
  have eq (b : Bool) :
      (side f l k b).flatMap h = l.flatMap h ++ g.core b ++ k.flatMap h := by
    simp only [side,List.flatMap_append,core_image f h _ _ _ _ (xmap.trans p) (ymap.trans q),g]
  have capCore : Cap r ((f.core bit).flatMap h) := by
    intro a; have hh := cap a; simp only [side,List.flatMap_append,List.count_append] at hh; omega
  have xm : x ∈ f.p := by simp [hp]
  have ym : y ∈ f.q := by simp [hq]
  have ne : x ≠ y := fun e => valid.2.2.2.2.2.1 x xm (e ▸ ym)
  have hr : 0 < r := by have := valid.1; omega
  have cx := core_mem f valid bit x (.inl xm)
  have cy := core_mem f valid bit y (.inr ym)
  have usedY : y ∈ f.core bit := List.count_pos_iff.mp (cy.symm ▸ hr)
  have excl (a : Nat) (ha : a ∈ h x) :=
    P455DonorInterval.exclusive h (f.core bit) x a r hr cx ha (capCore a)
  have capImage := eq bit ▸ cap
  have gv : g.Valid r allow mark := by
    apply g.valid_of_capped_shape valid.1 valid.2.1 _ _ _ _ _ bit (l.flatMap h) (k.flatMap h) capImage
    · simpa [g,mappedFrame,List.map_map,Function.comp_def] using valid.2.2.1
    · rw [gp]; apply nodup_of_counts
      exact fun a ha => Nat.le_of_eq (excl a ha).1
    · rw [gq]; apply nodup_of_counts
      exact fun a ha => Nat.le_of_eq (P455DonorInterval.exclusive h (f.core bit) y a r hr cy ha (capCore a)).1
    · rw [gp,gq]; exact fun a ha => (excl a ha).2.1 y usedY ne.symm
    · simpa only [gp,gq,Unmarked] using clear
  exact ⟨g,bit,l.flatMap h,k.flatMap h,gv,eq bit,eq (!bit),cap⟩

theorem words_from_good {r allow mark T} (capT : P455Quotient.Cap r T)
    (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (h : Nat → W) (clear : Unmarked mark h x y)
    (good : P455Quotient.Good (rules r allow mark) T ((side f l k bit).flatMap h)) :
    P455Quotient.ofWord (rules r allow mark) T ((side f l k bit).flatMap h) =
      P455Quotient.ofWord (rules r allow mark) T ((side f l k (!bit)).flatMap h) := by
  let R := rules r allow mark
  have cap := P455Quotient.good_cap R capT good
  rcases equal_or_move f l k bit x y hp hq valid h clear cap with e | move
  · rw [e]
  · have path := P455Quotient.Walk.snoc (s := R.step) (.refl _) move
    have equiv := P455Quotient.good_context R capT path [] []
    simp only [List.nil_append,List.append_nil] at equiv
    exact (P455Quotient.same_nonzero_class R good).mpr ⟨equiv.mp good,path⟩

/-- Uncrossed literal representatives agree even if their product is zero.
    Any nonzero side supplies the cap on its evaluated factor. -/
theorem uncrossed_words {r allow mark T} (capT : P455Quotient.Cap r T)
    (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (h : Nat → W) (clear : Unmarked mark h x y) :
    P455Quotient.ofWord (rules r allow mark) T ((side f l k bit).flatMap h) =
      P455Quotient.ofWord (rules r allow mark) T ((side f l k (!bit)).flatMap h) := by
  let R := rules r allow mark
  by_cases g : P455Quotient.Good R T ((side f l k bit).flatMap h)
  · exact words_from_good capT f l k bit x y hp hq valid h clear g
  by_cases g' : P455Quotient.Good R T ((side f l k (!bit)).flatMap h)
  · simpa using (words_from_good capT f l k (!bit) x y hp hq valid h clear g').symm
  have dead (w : W) (h : ¬ P455Quotient.Good R T w) :
      P455Quotient.ofWord R T w = P455Quotient.zero R T := by
    apply Classical.byContradiction
    intro nz; exact h ((P455Quotient.nonzero_iff R).mp nz)
  exact (dead _ g).trans (dead _ g').symm

theorem same_letters (f : Frame Nat) (l k : W) (bit : Bool) (a : Nat) :
    a ∈ side f l k bit ↔ a ∈ side f l k (!bit) := by
  have c := f.count_core a bit
  have perm : (side f l k bit).count a = (side f l k (!bit)).count a := by
    simp only [side,List.count_append,c]
  rw [←List.count_pos_iff,←List.count_pos_iff,perm]

/-- Arbitrarily chosen quotient representatives for all occurring variables
    are enough for a decision for a fixed evaluation. -/
theorem uncrossed_eval {r allow mark T} (capT : P455Quotient.Cap r T)
    (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (val : Nat → P455Quotient.Q (rules r allow mark) T) (h : Nat → W)
    (reps : ∀ a ∈ side f l k bit, P455Quotient.ofWord (rules r allow mark) T (h a) = val a)
    (clear : Unmarked mark h x y) :
    P455Quotient.eval (rules r allow mark) capT val (side f l k bit) =
      P455Quotient.eval (rules r allow mark) capT val (side f l k (!bit)) := by
  rw [P455Quotient.eval_rep _ _ _ _ h reps,
      P455Quotient.eval_rep _ _ _ _ h (fun a ha => reps a ((same_letters f l k bit a).mpr ha))]
  exact uncrossed_words capT f l k bit x y hp hq valid h clear


/-- A distinguishing evaluation forces a cross-block mark in EVERY choice of
    representatives of its occurring variables. Both stored orientations count. -/
theorem difference_crosses {r allow mark T} (capT : P455Quotient.Cap r T)
    (f : Frame Nat) (l k : W) (bit : Bool) (x y : Nat)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allow (fun _ _ => False))
    (val : Nat → P455Quotient.Q (rules r allow mark) T) (h : Nat → W)
    (reps : ∀ a ∈ side f l k bit, P455Quotient.ofWord (rules r allow mark) T (h a) = val a)
    (diff : P455Quotient.eval (rules r allow mark) capT val (side f l k bit) ≠
      P455Quotient.eval (rules r allow mark) capT val (side f l k (!bit))) :
    ∃ a ∈ h x, ∃ b ∈ h y, mark a b ∨ mark b a := by
  apply Classical.byContradiction
  intro none
  apply diff
  apply uncrossed_eval capT f l k bit x y hp hq valid val h reps
  intro a ha b hb
  exact ⟨fun e => none ⟨a,ha,b,hb,Or.inl e⟩,fun e => none ⟨a,ha,b,hb,Or.inr e⟩⟩

/-- A distinguishing valuation has a live orientation and simultaneous arbitrary
    good-word representatives for its letters. Each such simultaneous choice
    occurs as a literal factor of a variant, including arbitrary proper factors. -/
theorem difference_live_representatives {r allow mark T} (capT : P455Quotient.Cap r T)
    (f : Frame Nat) (l k : W)
    (val : Nat → P455Quotient.Q (rules r allow mark) T)
    (diff : P455Quotient.eval (rules r allow mark) capT val (side f l k false) ≠
      P455Quotient.eval (rules r allow mark) capT val (side f l k true)) :
    ∃ bit : Bool,
      P455Quotient.eval (rules r allow mark) capT val (side f l k bit) ≠
        P455Quotient.zero (rules r allow mark) T ∧
      (∃ h : Nat → W, ∀ a ∈ side f l k bit,
        P455Quotient.Good (rules r allow mark) T (h a) ∧
        P455Quotient.ofWord (rules r allow mark) T (h a) = val a) ∧
      (∀ h : Nat → W, (∀ a ∈ side f l k bit,
        P455Quotient.ofWord (rules r allow mark) T (h a) = val a) →
        ∃ V left right, P455Quotient.Variant (rules r allow mark) T V ∧
          V = left ++ (side f l k bit).flatMap h ++ right) := by
  classical
  let R := rules r allow mark
  have live : ∃ bit, P455Quotient.eval R capT val (side f l k bit) ≠ P455Quotient.zero R T := by
    by_cases nz : P455Quotient.eval R capT val (side f l k false) ≠ P455Quotient.zero R T
    · exact ⟨false,nz⟩
    · exact ⟨true,fun z => diff ((Classical.not_not.mp nz).trans z.symm)⟩
  obtain ⟨bit,nz⟩ := live
  refine ⟨bit,nz,?_,?_⟩
  · have word (a) (ha : a ∈ side f l k bit) :=
      P455Quotient.nonzero_representative R (val a) (P455Quotient.live_inputs R capT val _ nz a ha)
    let h (a : Nat) := if ha : a ∈ side f l k bit then (word a ha).choose else []
    refine ⟨h,fun a ha => ?_⟩
    simpa only [h,dif_pos ha] using (word a ha).choose_spec
  · intro h reps
    exact (P455Quotient.arbitrary_representatives R capT val _ h reps).mp nz

end P455Uncrossed

end

/- Begin Problem455EffectiveQReach (from finite-semigroup-identity-bases). -/
section



namespace P455EffectiveQReach
open P455Quotient
variable {α : Type} [DecidableEq α]

def via (edge : α → α → Bool) : List α → α → α → Bool
  | [], x, y => decide (x=y) || edge x y
  | z::zs, x, y => via edge zs x y || (via edge zs x z && via edge zs z y)

theorem initial (e : α → α → Bool) (s : List α) {a b : α} (h : a=b ∨ e a b=true) :
    via e s a b = true := by
  induction s with
  | nil => simpa [via] using h
  | cons z zs ih => simp [via,ih]

theorem splice (e : α → α → Bool) (s : List α) {a b c : α} (mem : b∈s)
    (p : via e s a b=true) (q : via e s b c=true) : via e s a c=true := by
  induction s generalizing a b c with
  | nil => simp at mem
  | cons z zs ih =>
    simp only [via,Bool.or_eq_true,Bool.and_eq_true] at p q ⊢
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Or.inr ⟨p.elim id (·.1),q.elim id (·.2)⟩
    · rcases p with p|⟨px,py⟩ <;> rcases q with q|⟨qx,qy⟩
      · exact .inl (ih tail p q)
      · exact .inr ⟨ih tail p qx,qy⟩
      · exact .inr ⟨px,ih tail py q⟩
      · exact .inr ⟨px,qy⟩

theorem sound {rel : α → α → Prop} (e : α → α → Bool) (ok : ∀ x y,e x y=true → rel x y)
    (s : List α) {a b : α} (h : via e s a b = true) : Walk rel a b := by
  induction s generalizing a b with
  | nil =>
    simp only [via,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl|h
    · exact .refl _
    · exact .snoc (.refl _) (ok _ _ h)
  | cons z zs ih =>
    simp only [via,Bool.or_eq_true,Bool.and_eq_true] at h
    exact h.elim ih (fun ⟨p,q⟩ => (ih p).trans (ih q))

theorem complete {rel : α → α → Prop} (e : α → α → Bool) (ok : ∀ x y,rel x y → e x y=true)
    (s : List α) {a b : α} (cover : ∀ x, Walk rel a x → x∈s) (p : Walk rel a b) :
    via e s a b = true := by
  induction p with
  | refl => exact initial _ _ (.inl rfl)
  | snoc p step ih => exact splice _ _ (cover _ p) ih (initial _ _ (.inr (ok _ _ step)))

end P455EffectiveQReach

end

/- Begin Problem455Witness (from finite-semigroup-identity-bases). -/
section





namespace P455Witness
open Problem455.Slots
abbrev W := List Nat
abbrev Tag := List Bool
abbrev Marking := Nat → Nat → Prop

/- A finite conjunction/disjunction of observations on a single word.
   A static test depends only on the chosen certificate and tile alphabet. -/
inductive Query where
  | fixed (p : Prop)
  | count (a n : Nat)
  | deficient (a : Nat)
  | record (a b : Nat) (tag : Tag)
  | markedBit (a b : Nat) (tag : Tag) (bit : Bool)
  | order (pattern : List Event)
  | slot (owner i a : Nat)
  | separate (a b : Nat)
  | both (x y : Query)
  | either (x y : Query)

def Holds (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) : Query → Prop
  | .fixed p => p
  | .count a n => w.count a = n
  | .deficient a => w.count a < r
  | .record a b tag => a ≠ b ∧ tag.length + 16 = r ∧ allow tag ∧ typed w a b tag
  | .markedBit a b tag bit => a ≠ b ∧ tag.length + 16 = r ∧ allow tag ∧ (mark a b ∨ mark b a) ∧
        select [a,b] w = profile a b tag bit
  | .order pat => (∀ e ∈ pat, e.2 ≠ r - 2) ∧ sees w pat
  | .slot o i a => slotStart i ∧ occupies w o i a
  | .separate a b => ¬ Problem455Swap.SameBlock r w a b
  | .both x y => Holds r allow mark w x ∧ Holds r allow mark w y
  | .either x y => Holds r allow mark w x ∨ Holds r allow mark w y

theorem unordered_projection {r allow mark u v} (h : P455Closure.Move r allow mark u v)
    (a b : Nat) (hm : mark a b ∨ mark b a) : select [a,b] u = select [a,b] v := by
  rcases hm with forward | reverse
  · exact h.marked_proj a b forward
  · simpa only [select_pair_symm b a] using h.marked_proj b a reverse

theorem query_invariant {r allow mark u v} (h : P455Closure.Move r allow mark u v) (q : Query) :
    Holds r allow mark u q ↔ Holds r allow mark v q := by
  induction q with
  | fixed => rfl
  | count a n => simp only [Holds, h.count_eq a]
  | deficient a => simp only [Holds, h.count_eq a]
  | record a b tag =>
    simp only [Holds]
    constructor <;> rintro ⟨ne,len,ok,t⟩
    · exact ⟨ne,len,ok,(h.typed_iff a b tag ne len).mp t⟩
    · exact ⟨ne,len,ok,(h.typed_iff a b tag ne len).mpr t⟩
  | markedBit a b tag bit =>
    simp only [Holds]
    constructor <;> rintro ⟨ne,len,ok,mk,t⟩
    · exact ⟨ne,len,ok,mk,(unordered_projection h a b mk) ▸ t⟩
    · exact ⟨ne,len,ok,mk,(unordered_projection h a b mk).symm ▸ t⟩
  | order pat =>
    constructor <;> rintro ⟨imm,t⟩
    · exact ⟨imm,(h.order_iff pat imm).mp t⟩
    · exact ⟨imm,(h.order_iff pat imm).mpr t⟩
  | slot o i a =>
    constructor <;> rintro ⟨hi,t⟩
    · exact ⟨hi,(h.slot_iff o i a hi).mp t⟩
    · exact ⟨hi,(h.slot_iff o i a hi).mpr t⟩
  | separate a b => exact not_congr (Problem455BlockBridge.move_sameBlock h a b)
  | both _ _ ih jh => exact and_congr ih jh
  | either _ _ ih jh => exact or_congr ih jh

def allQ : List Query → Query
  | [] => .fixed True
  | q :: qs => .both q (allQ qs)
def flagQ (b : Bool) (q : Query) : Query := if b then q else .fixed True
structure Node where
  owner : Nat
  mate : Nat
  tag : Tag
  deriving DecidableEq

def typedNode (n : Node) := Query.record n.owner n.mate n.tag
def markedNode (n : Node) (b : Bool) := Query.markedBit n.owner n.mate n.tag b
def earlier (a i b j : Nat) := Query.order [(a,i),(b,j)]

/-- Last early copy of every role on the left precedes the first of every role
    on the right. Indices throughout are zero-based. -/
def earlyBefore (xs ys : W) := allQ (xs.flatMap fun x => ys.map fun y => earlier x 2 y 0)
def earlyDisjoint (xs ys : W) := Query.either (earlyBefore xs ys) (earlyBefore ys xs)

inductive ContactChoice where
  | record (tag : Tag) (reverseRoles : Bool)
  | port (phase : Fin 5) (reverseOrder : Bool)

def contact (r a b : Nat) : ContactChoice → Query
  | .record tag rev => if rev then .record b a tag else .record a b tag
  | .port port rev =>
    let i := 3 + 2 * port.val
    let x := if rev then b else a
    let y := if rev then a else b
    allQ [.fixed (a ≠ b), .count a r, .count b r, earlyDisjoint [a] [b],
          .order [(x,i),(y,i),(x,i+1),(y,i+1)]]

def route (r start : Nat) (steps : List (Nat × ContactChoice)) (terminal : Nat → Query) : Query :=
  match steps with
  | [] => terminal start
  | (b,c) :: rest => .both (contact r start b c) (route r b rest terminal)

inductive SlotDefect where
  | deficient (a : Nat)
  | overflow (occupants : List Nat)

def differentBlocks : W → Query
  | [] => .fixed True
  | a :: xs => .both (allQ (xs.map (Query.separate a))) (differentBlocks xs)

def terminalSlot (r owner i : Nat) : SlotDefect → Query
  | .deficient a => .both (.slot owner i a) (.deficient a)
  | .overflow xs =>
    allQ [.fixed (xs.length = 5), differentBlocks (owner :: xs),
          allQ (xs.map fun a => .both (.count a r) (.slot owner i a))]

structure SlotCertificate where
  anchor : Node
  bit : Bool
  startAtMate : Bool
  steps : List (Nat × ContactChoice)
  terminalIndex : Nat
  defect : SlotDefect

def SlotCertificate.query (s : SlotCertificate) (r : Nat) : Query :=
  let start := if s.startAtMate then s.anchor.mate else s.anchor.owner
  allQ [markedNode s.anchor s.bit, .fixed (s.steps.length ≤ 6),
        route r start s.steps (fun o => terminalSlot r o s.terminalIndex s.defect)]

/-- All data from machine tiles are fixed independently of the word. -/
structure Tiles where
  horizontal : Tag → Tag → Prop
  vertical : Tag → Tag → Prop
  left : Tag → Bool
  right : Tag → Bool
  top : Tag → Bool
  bottom : Tag → Bool
  oddColumn : Tag → Bool
  oddRow : Tag → Bool

def orientedPort (phase : Nat) (a b : Node) : Query :=
  let i := 3 + 2 * phase
  let x := a.owner; let y := a.mate; let z := b.owner; let t := b.mate
  allQ [typedNode a, typedNode b, earlyDisjoint [x,y] [z,t],
        .order [(x,i),(y,i),(z,i),(t,i),(x,i+1),(y,i+1),(z,i+1),(t,i+1)]]

inductive Dir | right | left | down | up

def rightward (ts : Tiles) (a b : Node) :=
  allQ [.fixed (ts.horizontal a.tag b.tag), orientedPort (if ts.oddColumn a.tag then 1 else 0) a b,
        earlier a.owner (13+a.tag.length) b.owner (13+a.tag.length)]

def downward (ts : Tiles) (a b : Node) : Query :=
  .both (.fixed (ts.vertical a.tag b.tag))
    (orientedPort (if ts.oddRow a.tag then 3 else 2) a b)

def neighbor (ts : Tiles) (a b : Node) : Dir → Query
  | .right => rightward ts a b
  | .left => rightward ts b a
  | .down => downward ts a b
  | .up => downward ts b a

structure FunctionalityCertificate where
  anchor : Node
  bit : Bool
  b : Node
  c : Node
  dir : Dir
  distinguishMate : Bool

def FunctionalityCertificate.query (f : FunctionalityCertificate) (ts : Tiles) :=
  let role := fun n : Node => if f.distinguishMate then n.mate else n.owner
  allQ [markedNode f.anchor f.bit, neighbor ts f.anchor f.b f.dir,
        neighbor ts f.anchor f.c f.dir, .separate (role f.b) (role f.c)]

structure EdgeCertificate where
  a : Node
  b : Node
  right : Node
  left : Node
  down : Node
  up : Node
  diagonal : Node

def endOfRow (ts : Tiles) (a : Node) :=
  if ts.oddRow a.tag then ts.left a.tag else ts.right a.tag

def localCert (ts : Tiles) (e : EdgeCertificate) :=
  let a := e.a
  allQ [flagQ (!ts.right a.tag) (rightward ts a e.right),
        flagQ (!ts.left a.tag) (rightward ts e.left a),
        flagQ (!ts.bottom a.tag) (downward ts a e.down),
        flagQ (!ts.top a.tag) (downward ts e.up a),
        flagQ (!ts.right a.tag && !ts.bottom a.tag)
          (.both (downward ts e.right e.diagonal) (rightward ts e.down e.diagonal))]

def chosenSuccessor (ts : Tiles) (e : EdgeCertificate) : Query :=
  let a := e.a; let b := e.b
  if endOfRow ts a && ts.bottom a.tag then
    allQ [.fixed ((ts.top b.tag && ts.left b.tag && !ts.oddRow b.tag && !ts.oddColumn b.tag) = true),
          .either (orientedPort 4 a b) (orientedPort 4 b a), earlier b.owner 0 a.owner 0]
  else
    let next := if endOfRow ts a then e.down else if ts.oddRow a.tag then e.left else e.right
    .both (.fixed (next = b)) (earlier a.owner 0 b.owner 0)

def EdgeCertificate.query (e : EdgeCertificate) (ts : Tiles) :=
  allQ [markedNode e.a true, markedNode e.b false, localCert ts e, chosenSuccessor ts e]

inductive Certificate where
  | slot (s : SlotCertificate)
  | functionality (f : FunctionalityCertificate)
  | edge (e : EdgeCertificate)

def Certificate.query (c : Certificate) (r : Nat) (ts : Tiles) :=
  match c with
  | .slot s => s.query r
  | .functionality f => f.query ts
  | .edge e => e.query ts

abbrev rules := Problem455Finite.rules

/-- Every enclosing variant keeps the same designated certificate, even when
    a chosen literal representative (or the whole product) is a proper factor. -/
theorem every_variant {r allow mark T w} (path : P455Quotient.Variant (rules r allow mark) T w)
    (c : Certificate) (ts : Tiles) :
    Holds r allow mark T (c.query r ts) → Holds r allow mark w (c.query r ts) := by
  intro h
  exact path.transport h (fun mv old => (query_invariant mv _).mp old)

theorem arbitrary_reps_designated {r allow mark T} (cap : P455Quotient.Cap r T)
    {β : Type} (val : β → P455Quotient.Q (rules r allow mark) T) (v : List β)
    (h : β → W) (reps : ∀ x ∈ v, P455Quotient.ofWord (rules r allow mark) T (h x) = val x)
    (live : P455Quotient.eval (rules r allow mark) cap val v ≠ P455Quotient.zero (rules r allow mark) T)
    (c : Certificate) (ts : Tiles) (initial : Holds r allow mark T (c.query r ts)) :
    ∃ w l t, P455Quotient.Variant (rules r allow mark) T w ∧
      w = l ++ v.flatMap h ++ t ∧ Holds r allow mark w (c.query r ts) := by
  apply P455Quotient.designated (rules r allow mark) cap val v h reps live _ initial
  exact fun mv old => (query_invariant mv _).mp old

end P455Witness

end

/- Begin Problem455SameDonor (from finite-semigroup-identity-bases). -/
section



namespace Problem455SameDonor
open Problem455Swap

theorem count_le_output {β : Type} [DecidableEq β] (h : β → Word)
    (x : β) (a : Nat) (ha : a ∈ h x) (v : List β) :
    v.count x ≤ occ a (v.flatMap h) := by
  have pos : 0 < occ a (h x) := by
    rw [Problem455BlockBridge.occ_count]
    exact List.count_pos_iff.mpr ha
  induction v with
  | nil => simp [occ]
  | cons b v ih =>
    simp only [List.flatMap_cons, occ_append]
    by_cases e : b = x
    · subst b; simp [List.count_cons]; omega
    · simp [List.count_cons, e]; omega

theorem count_le_edge {β : Type} [DecidableEq β] (h : β → Word)
    (x : β) (a b : Nat) (hab : 0 < bigram a b (h x)) (v : List β) :
    v.count x ≤ bigram a b (v.flatMap h) := by
  induction v with
  | nil => simp [bigram]
  | cons z v ih =>
    simp only [List.flatMap_cons, bigram_append]
    by_cases e : z = x
    · subst z; simp [List.count_cons]; omega
    · simp [List.count_cons, e]; omega

theorem transJoined {e : Nat → Nat → Prop} {a b c : Nat}
    (h1 : Joined e a b) (h2 : Joined e b c) : Joined e a c := by
  induction h2 with
  | refl => exact h1
  | extend _ z ih => exact .extend ih z

theorem symmJoined {e : Nat → Nat → Prop} {a b : Nat}
    (h : Joined e a b) : Joined e b a := by
  induction h with
  | refl => exact .refl _
  | extend _ z ih => exact transJoined (.extend (.refl _) z.symm) ih

theorem headConnected (r : Nat) (F : Word) (a : Nat) (t : Word)
    (links : ∀ i j, 0 < bigram i j (a :: t) → Link r F i j) :
    ∀ b ∈ a :: t, Joined (Link r F) a b := by
  induction t generalizing a with
  | nil =>
    intro b hb
    have := List.mem_singleton.mp hb
    subst b; exact .refl _
  | cons c t ih =>
    intro b hb
    rcases List.mem_cons.mp hb with h | hb
    · subst b; exact .refl _
    · have ac : Link r F a c := links a c (by simp [bigram, hit] <;> omega)
      have tailLinks : ∀ i j, 0 < bigram i j (c :: t) → Link r F i j := by
        intro i j pos
        apply links
        change 0 < hit i j (some a) (some c) + bigram i j (c :: t)
        omega
      exact transJoined (.extend (.refl _) (.inl ac)) (ih c tailLinks b hb)

/-- Under the cap, every label in the image of an r-occurring source variable
    is saturated and all such labels belong to one maximal repeated block.
    There is no condition on substitutions of any other source variable. -/
theorem sameDonor {β : Type} [DecidableEq β] {r : Nat} (v : List β)
    (h : β → Word) (x : β) (hx : v.count x = r)
    (hc : ∀ a, (v.flatMap h).count a ≤ r) (a b : Nat) (ha : a ∈ h x) (hb : b ∈ h x) :
    SameBlock r (v.flatMap h) a b := by
  have cap' : cap r (v.flatMap h) := by
    intro j; rw [Problem455BlockBridge.occ_count]; exact hc j
  have sat (i : Nat) (hi : i ∈ h x) : occ i (v.flatMap h) = r := by
    have lower := count_le_output h x i hi v
    have upper := cap' i
    omega
  have links (i j : Nat) (ij : 0 < bigram i j (h x)) : Link r (v.flatMap h) i j := by
    have lower := count_le_edge h x i j ij v
    have upper := out_bound i j (j+1) (by omega) (v.flatMap h)
    have ceiling := cap' i
    unfold Link
    omega
  refine ⟨sat a ha,sat b hb,?_⟩
  cases eq : h x with
  | nil => simp [eq] at ha
  | cons c t =>
    rw [eq] at ha hb links
    exact transJoined (symmJoined (headConnected r _ c t links a ha))
      (headConnected r _ c t links b hb)

theorem multiplicity_lower {β : Type} [DecidableEq β] (v : List β) (h : β → Word)
    (x : β) (a : Nat) : v.count x * (h x).count a ≤ (v.flatMap h).count a := by
  induction v with
  | nil => simp
  | cons b v ih =>
    simp only [List.flatMap_cons, List.count_append]
    by_cases e : b = x
    · subst b
      simp [List.count_cons, Nat.add_mul]
      omega
    · simp [List.count_cons, e]; omega

/-- A named letter donated by x appears exactly once in h(x), and no other
    variable USED by v donates that letter. Variables absent from v are
    legitimately unconstrained. -/
theorem uniqueDonor {β : Type} [DecidableEq β] {r : Nat} (v : List β)
    (h : β → Word) (x : β) (rpos : 0 < r) (hx : v.count x = r)
    (hc : ∀ a, (v.flatMap h).count a ≤ r) (a : Nat) (ha : a ∈ h x) :
    (h x).count a = 1 ∧ ∀ y ∈ v, y ≠ x → a ∉ h y := by
  constructor
  · have m := multiplicity_lower v h x a
    rw [hx] at m
    have p := List.count_pos_iff.mpr ha
    have c := hc a
    by_cases hn : (h x).count a = 1
    · exact hn
    · exfalso
      have two : 2 ≤ (h x).count a := by omega
      have bad := Nat.mul_le_mul_left r two
      omega
  · intro y hy yx ay
    obtain ⟨l,t,e⟩ := List.append_of_mem hy
    have h1 := count_le_output h x a ha l
    have h2 := count_le_output h x a ha t
    rw [Problem455BlockBridge.occ_count] at h1 h2
    have yPos := List.count_pos_iff.mpr ay
    have c := hc a
    simp only [e,List.flatMap_append,List.flatMap_cons,List.count_append] at c
    simp [e,List.count_append,List.count_cons,yx] at hx
    omega

end Problem455SameDonor

end

/- Begin Problem455MathlibFinite (from finite-semigroup-identity-bases). -/
section

namespace P455MathlibFinite
open Turing P455MathlibTM

/-- The states really form a finite type. Every instruction writing on
    the tape preserves its Boolean marker track, on all symbols. -/
theorem finite_machine {f : List Bool → List Bool} (hf : Computable f) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Track Q),
       (∀ q a q' b, M q a = some (q',.write b) → b.1=a.1) ∧
       ∀ x, ∃ q, (⟨q,Tape.mk₁ (image (f x))⟩ : TM0.Cfg Track Q) ∈
         StateTransition.eval (TM0.step M) (TM0.init (image x)) := by
  classical
  obtain ⟨L,I,M,S,hs,guard,run⟩ := supported hf
  let Q := {q : L // q ∈ S}
  letI : Inhabited Q := ⟨⟨default,hs.1⟩⟩
  let pick (q : L) : Q := if h : q ∈ S then ⟨q,h⟩ else default
  have proj (q : L) (h : q ∈ S) : (pick q).val = q := by simp [pick,h]
  let sym : PointedMap Track Track := ⟨id,rfl⟩
  let N := M.map sym sym pick Subtype.val
  refine ⟨Q,inferInstance,inferInstance,N,?_,?_⟩
  · intro q a q' b step
    change (M q.val a).map (Prod.map pick (TM0.Stmt.map sym)) = _ at step
    obtain ⟨⟨r,s⟩,hr,he⟩ := Option.map_eq_some_iff.mp step
    cases s with
    | move d =>
      change (pick r, TM0.Stmt.move d) = (q',TM0.Stmt.write b) at he
      cases he
    | write z =>
      change (pick r,TM0.Stmt.write z) = (q',TM0.Stmt.write b) at he
      have eq : z=b := TM0.Stmt.write.inj (congrArg Prod.snd he)
      exact eq ▸ guard q.val q.property a r z hr
  · intro x
    obtain ⟨r,stop⟩ := run x
    have sim := TM0.Machine.map_respects M sym sym (⟨pick,Subtype.ext (proj _ hs.1)⟩ : PointedMap L Q)
      Subtype.val hs (fun _ => rfl) proj
    have lift (q : L) (xs : List Track) :
        TM0.Cfg.map sym pick (⟨q,Tape.mk₁ xs⟩ : TM0.Cfg Track L) = ⟨pick q,Tape.mk₁ xs⟩ := by
      simp [TM0.Cfg.map,Tape.map_mk₁,sym]
    have eq : TM0.Cfg.map sym pick (TM0.init (Λ := L) (image x)) = TM0.init (Λ := Q) (image x) := by
      unfold TM0.init
      rw [lift]
      exact congrArg (fun q => TM0.Cfg.mk q (Tape.mk₁ (image x))) (Subtype.ext (proj _ hs.1))
    obtain ⟨b,⟨_,equ⟩,ok⟩ := StateTransition.tr_eval sim ⟨hs.1,eq⟩ stop
    subst b
    rw [lift] at ok
    exact ⟨_,ok⟩

end P455MathlibFinite

end

/- Begin Problem455SlotOrigin (from finite-semigroup-identity-bases). -/
section



namespace P455SlotOrigin
open Problem455.Slots

theorem event_bounds (n : Nat → Nat) (w : Word) (a j : Nat)
    (hj : (a,j) ∈ stamp n w) : n a ≤ j ∧ j < n a + w.count a := by
  induction w generalizing n with
  | nil => simp [stamp] at hj
  | cons b w ih =>
    rcases List.mem_cons.mp hj with he | he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [List.count_cons]
    · have h := ih (advance n [b]) he
      simp only [advance, List.count_cons, List.count_nil] at *
      omega

/-- The i-th (zero-based) occurrence exists exactly when the count exceeds i.
    This direction supplies a literal cut with its prefix count. -/
theorem occurrence_cut (w : Word) (x i : Nat) (hi : i < w.count x) :
    ∃ l t, w = l ++ x :: t ∧ l.count x = i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    by_cases h : a = x
    · subst a
      cases i with
      | zero => exact ⟨[],w,rfl,rfl⟩
      | succ i =>
        have c : i < w.count x := by simpa [List.count_cons] using hi
        obtain ⟨l,t,e,ei⟩ := ih i c
        exact ⟨x::l,t,by simp [e],by simp [List.count_cons,ei]⟩
    · have c : i < w.count x := by simpa [List.count_cons,h,Ne.symm h] using hi
      obtain ⟨l,t,e,ei⟩ := ih i c
      exact ⟨a::l,t,by simp [e],by simp [List.count_cons,h,Ne.symm h,ei]⟩

theorem slot_cut (w : Word) (x i : Nat) (hi : i+1 < w.count x) :
    ∃ l mid t, w = l ++ [x] ++ mid ++ [x] ++ t ∧ l.count x = i ∧ x ∉ mid := by
  obtain ⟨l,suffix,e,ei⟩ := occurrence_cut w x i (by omega)
  have hs : x ∈ suffix := by
    apply List.count_pos_iff.mp
    rw [e,List.count_append,ei] at hi
    simp only [List.count_cons_self] at hi
    omega
  obtain ⟨mid,t,et,hn⟩ := List.eq_append_cons_of_mem hs
  exact ⟨l,mid,t,by simp [e,et,List.append_assoc],ei,hn⟩

theorem trim_start {α : Type} (a : α) (xs l v : List α)
    (h : a ∉ l) (sub : (a :: xs).Sublist (l ++ v)) : (a::xs).Sublist v := by
  induction l with
  | nil => simpa using sub
  | cons b l ih =>
    cases sub with
    | cons _ sub => exact ih (fun m => h (by simp [m])) sub
    | cons_cons _ _ => exact (h (by simp)).elim

theorem framed_iff {α : Type} (l m t : List α) (a b y : α)
    (ha : a ∉ l) (hb : b ∉ t) :
    [a,y,b].Sublist (l ++ (a :: m ++ [b]) ++ t) ↔ y ∈ m := by
  constructor
  · intro sub
    rw [List.append_assoc] at sub
    have inner := (trim_start a _ l _ ha sub).reverse
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.append_nil,List.nil_append,List.singleton_append,List.cons_append] at inner
    rw [List.append_assoc] at inner
    have back := (trim_start b _ t.reverse _ (by simpa using hb) inner).reverse
    have mid : [a,y,b].Sublist (a :: (m ++ [b])) := by simpa using back
    have last : ([y] ++ [b]).Sublist (m ++ [b]) := List.cons_sublist_cons.mp mid
    simpa using (List.append_sublist_append_right [b]).mp last
  · intro hy
    have sub : ([y] : List α).Sublist m := by simpa using hy
    have sub₂ := (List.append_sublist_append_right [b]).mpr sub
    exact List.sublist_append_of_sublist_left (List.sublist_append_of_sublist_right (sub₂.cons₂ a))

/-- Slot membership in a fixed literal split, including a possibly deficient
    occupant. The occupant's own occurrence number is existential. -/
theorem occupies_at_cut (l mid t : Word) (x y : Nat) (hn : x ∉ mid) :
    occupies (l ++ [x] ++ mid ++ [x] ++ t) x (l.count x) y ↔ y ∈ mid := by
  let n := advance (fun _ => 0) (l ++ [x])
  let n' := advance (fun _ => 0) (l ++ [x] ++ mid ++ [x])
  have nm : (advance n mid) x = l.count x+1 := by
    simp [n,advance,List.count_append,List.count_eq_zero.mpr hn]
  have ne : n' x = l.count x+2 := by
    simp [n',advance,List.count_append,List.count_eq_zero.mpr hn]
  have eq : events (l ++ [x] ++ mid ++ [x] ++ t) =
      events l ++ ((x,l.count x) :: stamp n mid ++ [(x,l.count x+1)]) ++ stamp n' t := by
    unfold events
    simp only [stamp_append,stamp,List.append_nil,advance_append,n,n']
    simp [advance,List.count_append,List.count_eq_zero.mpr hn,List.append_assoc, Nat.add_assoc]
  have ha : (x,l.count x) ∉ events l := by
    intro h
    have hh := (event_bounds (fun _ => 0) l x _ h).2
    omega
  have hb : (x,l.count x+1) ∉ stamp n' t := by
    intro h
    have hh := (event_bounds n' t x _ h).1
    omega
  unfold occupies sees
  rw [eq]
  constructor
  · rintro ⟨j,hj⟩
    exact stamped_mem_label n mid (y,j) ((framed_iff _ _ _ _ _ _ ha hb).mp hj)
  · intro hy
    rw [← labels_of_stamp n mid] at hy
    obtain ⟨⟨a,j⟩,he,rfl⟩ := List.mem_map.mp hy
    exact ⟨j,(framed_iff _ _ _ _ _ _ ha hb).mpr he⟩

theorem supplier (v : Word) (h : Nat → Word) (l k : Word) (x s t i r : Nat)
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (hx : v.count x = r) (hs : s ∈ h x) (hout : t ∉ h x)
    (ho : occupies (l ++ v.flatMap h ++ k) s i t)
    (guard : ∀ y, occupies v x i y → v.count y = r) :
    ∃ y, occupies v x i y ∧ t ∈ h y ∧ v.count y = r ∧ x ≠ y := by
  have cb : (v.flatMap h).count s ≤ r := by
    have c := cap s
    simp only [List.count_append] at c
    omega
  have sat := (P455DonorInterval.exclusive h v x s r hr hx hs cb).2.2
  have hf := (saturated_factor_occupies l (v.flatMap h) k s i t r cap sat).mp ho
  have bound : i+1 < v.count x := by
    obtain ⟨j,hj⟩ := hf
    have he : (s,i+1) ∈ events (v.flatMap h) := hj.mem (by simp)
    have hh := (event_bounds (fun _ => 0) _ s _ he).2
    omega
  obtain ⟨L,I,R,cut,idx,cons⟩ := slot_cut v x i bound
  obtain ⟨p,q,split,_⟩ := List.eq_append_cons_of_mem hs
  have image : h x = p ++ [s] ++ q := by simpa [List.append_assoc] using split
  obtain ⟨_,_,_,hni,hw,hi,_⟩ :=
    P455DonorInterval.consecutive_interval h v L I R x s p q r cut cons image hx cb
  have hit : t ∈ q ++ I.flatMap h ++ p := by
    rw [← idx, ← hi, hw] at hf
    exact (occupies_at_cut _ _ _ _ _ hni).mp hf
  obtain ⟨y,hy,don⟩ := P455DonorInterval.interior_supplier h I x s t p q image hit hout
  have occ : occupies v x i y := by
    rw [cut,← idx]
    exact (occupies_at_cut _ _ _ _ _ cons).mpr hy
  exact ⟨y,occ,don,guard y occ,fun eq => hout (eq ▸ don)⟩

/-- A terminal slot may include the boundary donor. No contact or
    separate-block assumption is needed for this disjunction. -/
theorem supplier_or_boundary (v : Word) (h : Nat → Word) (l k : Word) (x s t i r : Nat)
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (hx : v.count x = r) (hs : s ∈ h x)
    (ho : occupies (l ++ v.flatMap h ++ k) s i t)
    (guard : ∀ y, occupies v x i y → v.count y = r) :
    t ∈ h x ∨ ∃ y, occupies v x i y ∧ t ∈ h y ∧ v.count y = r ∧ x ≠ y := by
  by_cases bound : t ∈ h x
  · exact .inl bound
  · exact .inr (supplier v h l k x s t i r hr cap hx hs bound ho guard)

end P455SlotOrigin

end

/- Begin Problem455EffectiveQ (from finite-semigroup-identity-bases). -/
section


namespace P455EffectiveQ
open P455Quotient Problem455Finite
abbrev W := List Nat

def words (u : W) := wordsUpTo u u.length

theorem subword {u v : W} (s : u.Sublist v) : u ∈ words v := covered v v.length u s.length_le s.subset

def factorB (u v : W) := (words v).any (fun l => (words v).any (fun t => decide (v=l++u++t)))

theorem factor_iff (u v : W) : factorB u v=true ↔ Factor u v := by
  simp only [factorB,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,_,t,_,h⟩; exact ⟨l,t,h⟩
  · rintro ⟨l,t,rfl⟩
    exact ⟨l,subword ((List.sublist_append_left l u).trans (List.sublist_append_left _ t)),
      t,subword (List.sublist_append_right _ _),rfl⟩

def walkB (e : W → W → Bool) (u v : W) := P455EffectiveQReach.via e (words u) u v

theorem walk_iff (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (u v : W) : walkB e u v=true ↔ Walk R.step u v := by
  constructor
  · exact P455EffectiveQReach.sound _ (fun x y => (ok x y).mp) _
  · intro path
    apply P455EffectiveQReach.complete _ (fun x y => (ok x y).mpr) _ _ path
    intro x reach
    have perm := List.perm_iff_count.mpr (count_walk R reach)
    exact covered _ _ _ (Nat.le_of_eq perm.length_eq.symm) (fun _ m => perm.mem_iff.mpr m)

def goodB (e : W → W → Bool) (T u : W) :=
  (words T).any fun v => walkB e T v && factorB u v

theorem good_iff (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (T u : W) : goodB e T u=true ↔ Good R T u := by
  simp only [goodB,List.any_eq_true,Bool.and_eq_true,walk_iff R e ok,factor_iff]
  constructor
  · rintro ⟨v,_,p,f⟩; exact ⟨v,p,f⟩
  · rintro ⟨v,p,f⟩
    have pe := List.perm_iff_count.mpr (count_walk R p)
    exact ⟨v,covered _ _ _ (Nat.le_of_eq pe.length_eq.symm) (fun _ m => pe.mem_iff.mpr m),p,f⟩

def liveB (e : W → W → Bool) (T : W) : Raw Nat → Bool
  | none => false
  | some u => goodB e T u

def paired (e : W → W → Bool) (T : W) : Raw Nat → Raw Nat → Bool
  | some u,some v => goodB e T u && goodB e T v && walkB e u v
  | _,_ => false

def relB (e : W → W → Bool) (T : W) (a b : Raw Nat) :=
  ((!liveB e T a) && (!liveB e T b)) || paired e T a b

theorem rel_iff (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (T : W) (a b : Raw Nat) : relB e T a b=true ↔ Rel R T a b := by
  have live (x : Raw Nat) : liveB e T x=true ↔ Live R T x := by
    cases x with
    | none => simp [liveB,Live]
    | some u => exact good_iff R e ok T u
  have no (x : Raw Nat) : (!liveB e T x)=true ↔ ¬Live R T x := by
    rw [←live]; cases liveB e T x <;> decide
  simp only [relB,Bool.or_eq_true,Bool.and_eq_true,no,P455Quotient.Rel]
  apply or_congr_right
  cases a <;> cases b <;> simp [paired,good_iff R e ok,walk_iff R e ok,and_assoc,Option.some.injEq]

def eqB (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (T : W) (x y : Q R T) : Bool :=
  Quotient.liftOn₂ x y (relB e T) (by
    intro a b c d ac bd
    apply Bool.eq_iff_iff.mpr
    rw [rel_iff R e ok,rel_iff R e ok]
    exact ⟨fun ab => rel_trans R (rel_symm R ac) (rel_trans R ab bd),
           fun cd => rel_trans R ac (rel_trans R cd (rel_symm R bd))⟩)

theorem eq_iff (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (T : W) (x y : Q R T) : eqB R e ok T x y=true ↔ x=y := by
  induction x,y using Quotient.inductionOn₂ with | _ a b =>
    exact (rel_iff R e ok T a b).trans ⟨fun h => Quotient.sound (s := setoid R T) h,fun h => Quotient.exact h⟩

def decEq (R : Rules Nat) (e : W → W → Bool) (ok : ∀ u v,e u v=true ↔ R.step u v)
    (T : W) : DecidableEq (Q R T) :=
  fun x y => decidable_of_bool _ (eq_iff R e ok T x y)

end P455EffectiveQ

end

/- Begin Problem455PaddedTiles (from finite-semigroup-identity-bases). -/
section




namespace P455PaddedTiles
open P455Witness

structure Tile (n : Nat) where
  left : Bool
  right : Bool
  top : Bool
  bottom : Bool
  oddRow : Bool
  oddColumn : Bool
  l : Option (Fin n)
  c : Fin n
  r : Option (Fin n)
  b : Fin n
  deriving DecidableEq

def digit (n k : Nat) : Tag := List.replicate k true ++ List.replicate (n-k) false
def letter : Option (Fin n) → Nat
  | none => 0
  | some a => a.val+1
def token {n : Nat} (s : Option (Fin n)) := digit (n+1) (letter s)
def code (p : Tile n) : Tag :=
  p.left :: p.right :: p.top :: p.bottom :: p.oddRow :: p.oddColumn ::
    (token p.l ++ (token (some p.c) ++ (token p.r ++ token (some p.b))))
def widthCode (n : Nat) := 6+4*(n+1)

theorem token_length (s : Option (Fin n)) : (token s).length=n+1 := by
  have lim : letter s ≤ n+1 := by cases s with
    | none => simp [letter]
    | some a => simp only [letter]; have := a.isLt; omega
  simp [token,digit]; omega

theorem code_length (p : Tile n) : (code p).length = widthCode n := by
  simp [code,widthCode,token_length]; omega

theorem token_inj {a b : Option (Fin n)} (eq : token a = token b) : a=b := by
  have ct := congrArg (List.count true) eq
  have zero (k : Nat) : (List.replicate k false).count true=0 := by
    apply List.count_eq_zero.mpr
    intro m
    have := List.eq_of_mem_replicate m
    contradiction
  simp [token,digit,zero] at ct
  cases a <;> cases b <;> simp_all [letter,Fin.ext_iff]

theorem code_inj {p q : Tile n} (eq : code p = code q) : p=q := by
  cases p with
  | mk l r t b row col ll cc rr bb =>
    cases q with
    | mk l' r' t' b' row' col' ll' cc' rr' bb' =>
      simp only [code,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,eq⟩ := eq
      obtain ⟨e1,e⟩ := List.append_inj eq ((token_length _).trans (token_length _).symm)
      obtain ⟨e2,e⟩ := List.append_inj e ((token_length _).trans (token_length _).symm)
      obtain ⟨e3,e4⟩ := List.append_inj e ((token_length _).trans (token_length _).symm)
      have z1 := token_inj e1; have z2 := Option.some.inj (token_inj e2)
      have z3 := token_inj e3; have z4 := Option.some.inj (token_inj e4)
      subst_vars; rfl

/-- Local alphabet of center symbols, including all possible head marks.
Undefined entries reject forbidden triples, including a head leaving the tape. -/
structure MachineTable (n : Nat) where
  marker : Fin n → Bool
  initial : Bool → Fin n
  accept : Fin n
  distinct : initial true ≠ accept
  next : Option (Fin n) → Fin n → Option (Fin n) → Option (Fin n)

def Admitted (M : MachineTable n) (p : Tile n) :=
  M.next p.l p.c p.r = some p.b ∧
  p.left = p.l.isNone ∧ p.right = p.r.isNone ∧ M.marker p.c = p.left ∧
  (p.left=true → p.oddColumn=false) ∧
  (p.top=true → p.oddRow=false ∧ p.c=M.initial p.left) ∧
  (p.bottom=true → p.left=true → p.c=M.accept)

def allowed (M : MachineTable n) (tag : Tag) := ∃ p, code p=tag ∧ Admitted M p

def Horizontal (p q : Tile n) :=
  p.right=false ∧ q.left=false ∧ p.top=q.top ∧ p.bottom=q.bottom ∧
  p.oddRow=q.oddRow ∧ p.oddColumn≠q.oddColumn ∧ q.l=some p.c ∧ p.r=some q.c

def Vertical (p q : Tile n) :=
  p.bottom=false ∧ q.top=false ∧ p.left=q.left ∧ p.right=q.right ∧
  p.oddColumn=q.oddColumn ∧ p.oddRow≠q.oddRow ∧ p.b=q.c

def system (n : Nat) : Tiles where
  horizontal := fun x y => ∃ p q : Tile n, code p=x ∧ code q=y ∧ Horizontal p q
  vertical := fun x y => ∃ p q : Tile n, code p=x ∧ code q=y ∧ Vertical p q
  left := fun t => t[0]?.getD false
  right := fun t => t[1]?.getD false
  top := fun t => t[2]?.getD false
  bottom := fun t => t[3]?.getD false
  oddRow := fun t => t[4]?.getD false
  oddColumn := fun t => t[5]?.getD false

def leftAt (row : Nat → Fin n) (x : Nat) := if x=0 then none else some (row (x-1))
def rightAt (row : Nat → Fin n) (w x : Nat) := if x+1=w then none else some (row (x+1))
def odd (i : Nat) : Bool := decide (i%2=1)

/-- Finite accepting trace through row s on w cells. The final local update
is checked once, including at both flagged boundaries. -/
structure Run (M : MachineTable n) (w s : Nat) where
  positive : 0<w
  rows : Nat → Nat → Fin n
  start : ∀ x, x<w → rows 0 x=M.initial (decide (x=0))
  marks : ∀ y, y≤s → ∀ x, x<w → M.marker (rows y x)=decide (x=0)
  steps : ∀ y, y<s → ∀ x, x<w →
    M.next (leftAt (rows y) x) (rows y x) (rightAt (rows y) w x)=some (rows (y+1) x)
  accept : rows s 0=M.accept
  stutter : ∀ x, x<w →
    M.next (leftAt (rows s) x) (rows s x) (rightAt (rows s) w x)=some (rows s x)

variable {n w s : Nat} {M : MachineTable n}

theorem positive_time (R : Run M w s) : 0<s := by
  cases s with
  | zero =>
    have z := (R.start 0 R.positive).symm.trans R.accept
    exact False.elim (M.distinct (by simpa using z))
  | succ => omega

def tileAt (R : Run M w s) (extra y x : Nat) : Tile n where
  left := decide (x=0)
  right := decide (x+1=w)
  top := decide (y=0)
  bottom := decide (y=s+extra)
  oddRow := odd y
  oddColumn := odd x
  l := leftAt (R.rows (min y s)) x
  c := R.rows (min y s) x
  r := rightAt (R.rows (min y s)) w x
  b := R.rows (min (y+1) s) x

theorem admits_tile (R : Run M w s) (extra y x : Nat) (hx : x<w) :
    Admitted M (tileAt R extra y x) := by
  refine ⟨?_,?_,?_,R.marks _ (Nat.min_le_right ..) _ hx,?_,?_,?_⟩
  · by_cases h : y<s
    · simpa [tileAt,Nat.min_eq_left (by omega : y≤s),Nat.min_eq_left (by omega : y+1≤s)] using R.steps y h x hx
    · simpa [tileAt,Nat.min_eq_right (by omega : s≤y),Nat.min_eq_right (by omega : s≤y+1)] using R.stutter x hx
  · by_cases e : x=0 <;> simp [tileAt,leftAt,e]
  · by_cases e : x+1=w <;> simp [tileAt,rightAt,e]
  · intro h; have e : x=0 := of_decide_eq_true h; simp [tileAt,odd,e]
  · intro h; have e : y=0 := of_decide_eq_true h; simpa [tileAt,odd,e] using R.start x hx
  · intro a b
    have ey : y=s+extra := of_decide_eq_true a
    have ex : x=0 := of_decide_eq_true b
    simpa [tileAt,ex,ey,Nat.min_eq_right (by omega : s≤s+extra)] using R.accept

theorem opposite (x : Nat) : odd x ≠ odd (x+1) := by
  unfold odd
  by_cases e : x%2=1
  · have f : (x+1)%2 ≠ 1 := by omega
    simp [e,f]
  · have f : (x+1)%2 = 1 := by omega
    simp [e,f]

theorem horizontal (R : Run M w s) (extra y x : Nat) (hx : x+1<w) :
    Horizontal (tileAt R extra y x) (tileAt R extra y (x+1)) := by
  refine ⟨?_,?_,rfl,rfl,rfl,opposite _,?_,?_⟩
  · simp [tileAt,show x+1≠w by omega]
  · simp [tileAt]
  · simp [tileAt,leftAt]
  · simp [tileAt,rightAt,show x+1≠w by omega]

theorem vertical (R : Run M w s) (extra y x : Nat) (hy : y<s+extra) :
    Vertical (tileAt R extra y x) (tileAt R extra (y+1) x) := by
  refine ⟨?_,?_,rfl,rfl,rfl,opposite _,rfl⟩
  · simp [tileAt,show y≠s+extra by omega]
  · simp [tileAt]

structure Rectangle (M : MachineTable n) (width height : Nat) where
  positiveW : 0<width
  positiveH : 0<height
  tag : Nat → Nat → Tag
  eligible : ∀ y, y<height → ∀ x, x<width → allowed M (tag y x)
  flags : ∀ y, y<height → ∀ x, x<width →
    (system n).left (tag y x)=decide (x=0) ∧ (system n).right (tag y x)=decide (x+1=width) ∧
    (system n).top (tag y x)=decide (y=0) ∧ (system n).bottom (tag y x)=decide (y+1=height) ∧
    (system n).oddRow (tag y x)=odd y ∧ (system n).oddColumn (tag y x)=odd x
  right : ∀ y, y<height → ∀ x, x+1<width → (system n).horizontal (tag y x) (tag y (x+1))
  down : ∀ y, y+1<height → ∀ x, x<width → (system n).vertical (tag y x) (tag (y+1) x)

def rectangle (R : Run M w s) (extra : Nat) : Rectangle M w (s+extra+1) where
  positiveW := R.positive
  positiveH := by omega
  tag := fun y x => code (tileAt R extra y x)
  eligible := fun y _ x hx => ⟨_,rfl,admits_tile R extra y x hx⟩
  flags := by
    intro y _ x _
    simp [system,code,tileAt]
  right := fun y _ x hx => ⟨_,_,rfl,rfl,horizontal R extra y x hx⟩
  down := fun y hy x _ => ⟨_,_,rfl,rfl,vertical R extra y x (by omega)⟩

/-- The same tag alphabet, tag length and tile relations work at every
bound. Width one is allowed. The construction pads time alone. -/
theorem unbounded (R : Run M w s) (k : Nat) :
    ∃ h, 1<h ∧ k<2*(w*h) ∧ Nonempty (Rectangle M w h) := by
  have time := positive_time R
  let h := s+k+1
  have hw : 1≤w := R.positive
  have size : h ≤ w*h := by simpa using Nat.mul_le_mul_right h hw
  exact ⟨h,by dsimp [h]; omega,by dsimp [h] at *; omega,⟨rectangle R k⟩⟩

end P455PaddedTiles

end

/- Begin Problem455GadgetPaths (from finite-semigroup-identity-bases). -/
section

/- Routes are expressed in the same concrete contact predicates as the
   certificate. Each step records its record or port orientation. -/
namespace P455Paths
open P455Witness Problem455.Slots

abbrev Step := Nat × ContactChoice
def Walk (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) (s : Nat) :
    List Step → Prop
  | [] => True
  | (b,c) :: rest => Holds r allow mark w (contact r s b c) ∧ Walk r allow mark w b rest

def endpoint (s : Nat) : List Step → Nat
  | [] => s
  | (b,_) :: rest => endpoint b rest

theorem route_iff {r allow mark w} (s : Nat) (p : List Step) (f : Nat → Query) :
    Holds r allow mark w (route r s p f) ↔
      Walk r allow mark w s p ∧ Holds r allow mark w (f (endpoint s p)) := by
  induction p generalizing s with
  | nil => simp [route, Walk, endpoint]
  | cons p ps ih => rcases p with ⟨b,c⟩; simp only [route,Holds,Walk,endpoint,ih,and_assoc]

def Near (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) (s b J : Nat) : Prop :=
  ∃ p, Walk r allow mark w s p ∧ endpoint s p = b ∧ p.length ≤ J

theorem near_self {r allow mark w} (s J : Nat) : Near r allow mark w s s J :=
  ⟨[],True.intro,rfl,Nat.zero_le _⟩

theorem near_one {r allow mark w s t} (c : ContactChoice)
    (hc : Holds r allow mark w (contact r s t c)) : Near r allow mark w s t 1 :=
  ⟨[(t,c)],⟨hc,True.intro⟩,rfl,Nat.le_refl _⟩

theorem near_mono {r allow mark w s b n m} (h : Near r allow mark w s b n) (le : n ≤ m) :
    Near r allow mark w s b m := by
  obtain ⟨p,v,e,len⟩ := h; exact ⟨p,v,e,Nat.le_trans len le⟩

theorem walk_append {r allow mark w} (a : Nat) (p q : List Step) :
    Walk r allow mark w a (p++q) ↔ Walk r allow mark w a p ∧ Walk r allow mark w (endpoint a p) q := by
  induction p generalizing a with
  | nil => simp [Walk,endpoint]
  | cons ab p ih => obtain ⟨b,c⟩ := ab; simp [Walk,endpoint,ih,and_assoc]

theorem endpoint_append (a : Nat) (p q : List Step) :
    endpoint a (p++q) = endpoint (endpoint a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons ab p ih => exact ih ab.1

theorem near_trans {r allow mark w a b c i j} (h : Near r allow mark w a b i)
    (g : Near r allow mark w b c j) : Near r allow mark w a c (i+j) := by
  obtain ⟨p,hp,ep,lp⟩ := h
  obtain ⟨q,hq,eq,lq⟩ := g
  exact ⟨p++q,(walk_append ..).mpr ⟨hp,ep.symm ▸ hq⟩,
         by rw [endpoint_append,ep,eq], by simp; omega⟩

abbrev V (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) := Holds r allow mark w

theorem allQ_iff {r allow mark w} (qs : List Query) :
    V r allow mark w (allQ qs) ↔ ∀ q ∈ qs, V r allow mark w q := by
  induction qs with
  | nil => simp [allQ,V,Holds]
  | cons x xs ih => change (_ ∧ V r allow mark w (allQ xs)) ↔ _; simp [ih]

theorem slot_route {r allow mark w} (s : SlotCertificate)
    (ok : V r allow mark w (s.query r)) :
    let a := if s.startAtMate then s.anchor.mate else s.anchor.owner
    s.steps.length ≤ 6 ∧ Walk r allow mark w a s.steps ∧
    V r allow mark w (terminalSlot r (endpoint a s.steps) s.terminalIndex s.defect) := by
  simp only [SlotCertificate.query,allQ,Holds,V] at ok
  exact ⟨ok.2.1,(route_iff ..).mp ok.2.2.1⟩

theorem record_counts {r allow mark w a b tag}
    (bound : P455Closure.Cap r w) (recProof : V r allow mark w (.record a b tag)) :
    w.count a = r ∧ w.count b = r := by
  obtain ⟨ne,hl,_,bit,eq⟩ := recProof
  have n := congrArg List.length eq
  simp only [length_select_pair a b ne,profile,List.length_append,profile_prefix_length] at n
  have ca := bound a; have cb := bound b
  cases bit <;> simp [pair] at n <;> omega

theorem record_pair {r allow mark w} {n : Node} (recProof : V r allow mark w (typedNode n)) :
    Near r allow mark w n.owner n.mate 1 ∧ Near r allow mark w n.mate n.owner 1 :=
  ⟨near_one (.record n.tag false) recProof, near_one (.record n.tag true) recProof⟩

theorem stamp_lower (n : Nat → Nat) (w : W) (a i : Nat)
    (h : (a,i) ∈ stamp n w) : n a ≤ i := by
  induction w generalizing n with
  | nil => simp [stamp] at h
  | cons b w ih =>
    rcases List.mem_cons.mp h with he|hh
    · cases he; exact Nat.le_refl _
    · have z := ih (advance n [b]) hh; simp only [advance] at z; omega

theorem stamp_unique (n : Nat → Nat) (w : W) : (stamp n w).Nodup := by
  induction w generalizing n with
  | nil => simp [stamp]
  | cons a w ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun bad => ?_, ih _⟩
    have low := stamp_lower (advance n [a]) w a (n a) bad
    simp [advance] at low <;> omega

theorem owner_early {r allow mark w} (a b : Node)
    (early : V r allow mark w (earlyDisjoint [a.owner,a.mate] [b.owner,b.mate])) :
    V r allow mark w (earlyDisjoint [a.owner] [b.owner]) := by
  rcases early with h|h
  · left; exact ⟨h.1,True.intro⟩
  · right; exact ⟨h.1,True.intro⟩

theorem owner_port {r allow mark w} (cap : P455Closure.Cap r w) (p : Fin 5) (a b : Node)
    (ok : V r allow mark w (orientedPort p a b)) :
    V r allow mark w (contact r a.owner b.owner (.port p false)) ∧
    V r allow mark w (contact r b.owner a.owner (.port p true)) := by
  obtain ⟨na,nb,early,order,_⟩ := ok
  let i := 3 + 2*p.val
  let pat := [(a.owner,i),(b.owner,i),(a.owner,i+1),(b.owner,i+1)]
  have sub : pat.Sublist [(a.owner,i),(a.mate,i),(b.owner,i),(b.mate,i),
            (a.owner,i+1),(a.mate,i+1),(b.owner,i+1),(b.mate,i+1)] := by
    exact .cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.cons₂ _ (.cons _ (.cons₂ _ (List.nil_sublist _)))))))
  have obs : V r allow mark w (.order pat) :=
    ⟨fun e he => order.1 e (sub.subset he),sub.trans order.2⟩
  have nd := (stamp_unique (fun _ => 0) w).sublist obs.2
  have ne : a.owner ≠ b.owner := by
    intro eq
    have := (List.nodup_cons.mp nd).1
    exact this (by simp [eq])
  have xa := (record_counts cap na).1
  have xb := (record_counts cap nb).1
  have ed := owner_early a b early
  exact ⟨⟨ne,xa,xb,ed,obs,True.intro⟩,⟨Ne.symm ne,xb,xa,ed.symm,obs,True.intro⟩⟩

/-- One actual port yields an owner contact in both directions. -/
def Joined (r : Nat) (allow : Tag → Prop) (mark : Marking) (w : W) (a b : Node) :=
  Near r allow mark w a.owner b.owner 1 ∧ Near r allow mark w b.owner a.owner 1

theorem port_joined {r allow mark w} (cap : P455Closure.Cap r w) (n : Nat) (hn : n < 5)
    {a b : Node} (ok : V r allow mark w (orientedPort n a b)) : Joined r allow mark w a b := by
  obtain ⟨f,g⟩ := owner_port cap ⟨n,hn⟩ a b ok
  exact ⟨near_one _ f,near_one _ g⟩

theorem right_paths {r allow mark w ts a b} (cap : P455Closure.Cap r w)
    (ok : V r allow mark w (rightward ts a b)) : Joined r allow mark w a b :=
  port_joined cap _ (by split <;> decide) ok.2.1
theorem down_paths {r allow mark w ts a b} (cap : P455Closure.Cap r w)
    (ok : V r allow mark w (downward ts a b)) : Joined r allow mark w a b :=
  port_joined cap _ (by split <;> decide) ok.2

theorem neighbor_paths {r allow mark w ts a b} (cap : P455Closure.Cap r w) (d : Dir)
    (ok : V r allow mark w (neighbor ts a b d)) : Joined r allow mark w a b := by
  cases d with
  | right => exact right_paths cap ok
  | left => exact (right_paths cap ok).symm
  | down => exact down_paths cap ok
  | up => exact (down_paths cap ok).symm

theorem neighbor_target_record {r allow mark w ts a b d}
    (ok : V r allow mark w (neighbor ts a b d)) : V r allow mark w (typedNode b) := by
  cases d with
  | right => exact ok.2.1.2.1
  | left => exact ok.2.1.1
  | down => exact ok.2.2.1
  | up => exact ok.2.1

theorem marked_typed {r allow mark w a bit} (m : V r allow mark w (markedNode a bit)) :
    V r allow mark w (typedNode a) := ⟨m.1,m.2.1,m.2.2.1,bit,m.2.2.2.2⟩

end P455Paths

end

/- Begin Problem455ContactGeometry (from finite-semigroup-identity-bases). -/
section



namespace P455ContactGeometry
open Problem455.Slots P455Witness

/-- Erasing unselected labels preserves the indices of selected labels. -/
theorem project_stamp (keep w : Word) (n n' : Nat → Nat)
    (agree : ∀ a ∈ keep, n a = n' a) :
    stamp n (select keep w) = (stamp n' w).filter (fun e => decide (e.1 ∈ keep)) := by
  induction w generalizing n n' with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a ∈ keep
    · simp only [select, List.filter_cons, decide_eq_true ha, if_true, stamp]
      rw [agree a ha]
      congr 1
      apply ih
      intro b hb
      simp [advance, agree b hb]
    · simp only [select, List.filter_cons, decide_eq_false ha, Bool.false_eq_true, if_false, stamp]
      apply ih
      intro b hb
      have ne : a ≠ b := fun e => ha (e ▸ hb)
      simp [advance, ne, Ne.symm ne, agree b hb]

theorem projected_events_sublist (keep w : Word) : (events (select keep w)).Sublist (events w) := by
  rw [events, project_stamp keep w (fun _ => 0) (fun _ => 0) (fun _ _ => rfl)]
  exact List.filter_sublist ..

theorem profile_initial {a b : Nat} (ab : a ≠ b) (tag : Tag) (bit : Bool) :
    [(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)].Sublist (events (profile a b tag bit)) := by
  have shape : ∃ t : Word, profile a b tag bit = [a,a,b,a,b,b] ++ t := by
    unfold profile profilePrefix
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨t,e⟩ := shape
  rw [e,events,stamp_append]
  have pre : stamp (fun _ => 0) [a,a,b,a,b,b] = [(a,0),(a,1),(b,0),(a,2),(b,1),(b,2)] := by
    simp [stamp,advance,ab,Ne.symm ab]
  rw [pre]
  exact List.sublist_append_left ..

/-- A record supplies the two open slot witnesses and an early order that
    cannot occur between two labels donated by one uniform variable. -/
theorem record_geometry {z : Word} {a b : Nat} {tag : Tag}
    (ab : a ≠ b) (typ : typed z a b tag) :
    occupies z a 1 b ∧ occupies z b 0 a ∧ sees z [(a,1),(b,0)] := by
  obtain ⟨bit,eq⟩ := typ
  have initial := profile_initial ab tag bit
  rw [← eq] at initial
  have sub := initial.trans (projected_events_sublist [a,b] z)
  refine ⟨⟨0,?_⟩,⟨2,?_⟩,?_⟩
  · exact (List.Sublist.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))))).trans sub
  · exact (List.Sublist.cons _ (.cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))))).trans sub
  · exact (List.Sublist.cons _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))).trans sub

/-- The seven slots and the obstruction to a shared donor follow from
    the actual record or port contact. The port can be read in either direction. -/
theorem geometry {r allow mark z a b c} (hc : Holds r allow mark z (contact r a b c)) :
    (∃ i, slotStart i ∧ occupies z a i b) ∧
    (∃ i, 0 < i ∧ (sees z [(a,i),(b,0)] ∨ sees z [(b,i),(a,0)])) := by
  cases c with
  | record tag rev =>
    cases rev
    · obtain ⟨ab,_,_,typ⟩ := hc
      obtain ⟨slot,_,ord⟩ := record_geometry ab typ
      exact ⟨⟨1,by simp [slotStart],slot⟩,⟨1,by decide,.inl ord⟩⟩
    · obtain ⟨ba,_,_,typ⟩ := hc
      obtain ⟨_,slot,ord⟩ := record_geometry ba typ
      exact ⟨⟨0,by simp [slotStart],slot⟩,⟨1,by decide,.inr ord⟩⟩
  | port phase rev =>
    let i := 3+2*phase.val
    have hi : slotStart i := by have := phase.isLt; unfold i slotStart; omega
    have early : Holds r allow mark z (earlyDisjoint [a] [b]) := hc.2.2.2.1
    have ord : sees z [(a,2),(b,0)] ∨ sees z [(b,2),(a,0)] := by
      rcases early with e | e
      · exact .inl e.1.2
      · exact .inr e.1.2
    refine ⟨⟨i,hi,?_⟩,⟨2,by decide,ord⟩⟩
    cases rev
    · have seq : sees z [(a,i),(b,i),(a,i+1),(b,i+1)] := hc.2.2.2.2.1.2
      exact ⟨i,(List.Sublist.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))).trans seq⟩
    · have seq : sees z [(b,i),(a,i),(b,i+1),(a,i+1)] := hc.2.2.2.2.1.2
      exact ⟨i+1,(List.Sublist.cons _ (.refl _)).trans seq⟩

theorem contact_slot {r allow mark z a b c} (hc : Holds r allow mark z (contact r a b c)) :
    ∃ i, slotStart i ∧ occupies z a i b := (geometry hc).1

/-- Membership of a stamped occurrence gives inclusive lower and exclusive
    upper bounds from the prefix counter and the number of copies in the segment. -/
theorem stamp_range (n : Nat → Nat) (w : Word) {a i : Nat} (h : (a,i) ∈ stamp n w) :
    n a ≤ i ∧ i < n a + w.count a := by
  induction w generalizing n with
  | nil => simp [stamp] at h
  | cons b w ih =>
    rcases List.mem_cons.mp h with head | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
      simp [List.count_cons]
    · have z := ih _ tail
      by_cases e : b = a
      · subst b; simp [advance,List.count_cons] at z ⊢; omega
      · simp [advance,List.count_cons,e,Ne.symm e] at z ⊢; omega

theorem impossible_order {z f t : Word} {a b i : Nat} (eq : z = f ++ t)
    (low : f.count a ≤ i) (positive : 0 < f.count b) : ¬ sees z [(a,i),(b,0)] := by
  intro e
  have h : [(a,i),(b,0)].Sublist (events f ++ stamp (advance (fun _ => 0) f) t) := by
    simpa only [sees, eq, events, stamp_append] using e
  have first : (a,i) ∉ events f := by
    intro mem
    have bad := (stamp_range (fun _ => 0) f mem).2
    simp only [Nat.zero_add] at bad
    omega
  have last : (b,0) ∉ stamp (advance (fun _ => 0) f) t := by
    intro mem
    have := stamp_range (advance (fun _ => 0) f) t mem
    simp [advance] at this
    omega
  have strip {α : Type} {x y : α} {l k : List α} (n : x ∉ l)
      (s : [x,y].Sublist (l ++ k)) : [x,y].Sublist k := by
    induction l with
    | nil => exact s
    | cons j l ih =>
      cases s with
      | cons _ rest => exact ih (fun e => n (by simp [e])) rest
      | cons_cons _ _ => exact (n (by simp)).elim
  exact last ((strip first h).subset (by simp))

/-- Initial source/prefix split at the first occurrence of one used name. -/
theorem first_split (x : Nat) (v : Word) (occ : x ∈ v) :
    ∃ l t, v = l ++ x :: t ∧ x ∉ l := by
  induction v with
  | nil => simp at occ
  | cons a v ih =>
    by_cases e : a = x
    · subst a; exact ⟨[],v,rfl,by simp⟩
    · obtain ⟨l,t,eq,nh⟩ := ih (by simpa [Ne.symm e] using occ)
      exact ⟨a::l,t,by simp [eq],by simp [e,Ne.symm e,nh]⟩

/-- Two labels from the same donor each have exactly one occurrence in
    the prefix ending at its first image, even if the labels coincide. -/
theorem same_image_no_early {r : Nat} {v : Word} {h : Nat → Word}
    {l t : Word} {x a b i : Nat} (hr : 0 < r)
    (bound : P455Closure.Cap r (l ++ v.flatMap h ++ t))
    (hx : v.count x = r) (ha : a ∈ h x) (hb : b ∈ h x) (hi : 0 < i) :
    ¬ sees (l ++ v.flatMap h ++ t) [(a,i),(b,0)] := by
  have px : x ∈ v := List.count_pos_iff.mp (hx ▸ hr)
  obtain ⟨pre,post,cut,avoid⟩ := first_split x v px
  have bounds (j : Nat) (mem : j ∈ h x) : (l ++ pre.flatMap h ++ h x).count j = 1 := by
    have bb := bound j
    simp only [List.count_append] at bb
    obtain ⟨one,exclusive,sat⟩ := P455DonorInterval.exclusive h v x j r hr hx mem (by omega)
    have fresh : j ∉ pre.flatMap h := by
      intro z
      obtain ⟨y,hy,yj⟩ := List.mem_flatMap.mp z
      exact exclusive y (by simp [cut,hy]) (fun e => avoid (e ▸ hy)) yj
    have left : l.count j = 0 := by omega
    simp [List.count_append,left,List.count_eq_zero.mpr fresh,one]
  have eq : l ++ v.flatMap h ++ t = (l ++ pre.flatMap h ++ h x) ++ (post.flatMap h ++ t) := by
    simp [cut,List.flatMap_append,List.append_assoc]
  exact impossible_order eq (by rw [bounds a ha]; omega) (by rw [bounds b hb]; decide)

/-- An actual contact to a label donated by x cannot be another letter of
    h(x). Saturation is required only of the owner donor. -/
theorem contact_excludes_image {r allow mark} {v : Word} {h : Nat → Word}
    {l t : Word} {x a b c} (hr : 0 < r)
    (bound : P455Closure.Cap r (l ++ v.flatMap h ++ t))
    (hx : v.count x = r) (ha : a ∈ h x)
    (hc : Holds r allow mark (l ++ v.flatMap h ++ t) (contact r a b c)) : b ∉ h x := by
  intro hb
  obtain ⟨i,hi,ord⟩ := (geometry hc).2
  rcases ord with ord | ord
  · exact same_image_no_early hr bound hx ha hb hi ord
  · exact same_image_no_early hr bound hx hb ha hi ord

end P455ContactGeometry

end

/- Begin Problem455ContactReflection (from finite-semigroup-identity-bases). -/
section




namespace P455ContactReflection
open Problem455.Slots P455Witness

def eventMap (d : Nat → Nat) (e : Event) : Event := (d e.1, e.2)

theorem select_stamped (keep w : W) (n n' : Nat → Nat)
    (eqn : ∀ a ∈ keep, n a = n' a) :
    (stamp n w).filter (fun e => decide (e.1 ∈ keep)) = stamp n' (select keep w) := by
  induction w generalizing n n' with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a ∈ keep
    · simp only [stamp, select, List.filter_cons, ha, decide_true, Bool.true_eq, if_true]
      rw [eqn a ha]
      congr 1
      apply ih
      intro b hb
      simp only [advance, eqn b hb]
    · simp only [stamp, select, List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false]
      apply ih
      intro b hb
      have ab : a ≠ b := fun e => ha (e ▸ hb)
      simp [advance, eqn b hb, ab]

theorem sees_select (keep w : W) (pat : List Event) (support : ∀ e ∈ pat, e.1 ∈ keep)
    (seen : sees w pat) : sees (select keep w) pat := by
  have filtered := seen.filter (fun e => decide (e.1 ∈ keep))
  have self : pat.filter (fun e => decide (e.1 ∈ keep)) = pat := by
    apply List.filter_eq_self.mpr; simpa using support
  rw [self] at filtered
  unfold sees events at *
  rw [select_stamped keep w _ (fun _ => 0) (fun _ _ => rfl)] at filtered
  exact filtered

theorem select_sees (keep w : W) (pat : List Event) (seen : sees (select keep w) pat) :
    sees w pat := by
  unfold sees events at *
  rw [← select_stamped keep w (fun _ => 0) _ (fun _ _ => rfl)] at seen
  exact seen.trans (List.filter_sublist ..)

theorem stamp_map (d : Nat → Nat) (w keep : W) (n n' : Nat → Nat)
    (inside : ∀ a ∈ w, a ∈ keep) (dinj : ∀ a ∈ keep, ∀ b ∈ keep, d a = d b → a = b)
    (eqn : ∀ a ∈ keep, n a = n' (d a)) :
    (stamp n w).map (eventMap d) = stamp n' (w.map d) := by
  induction w generalizing n n' with
  | nil => rfl
  | cons a w ih =>
    have ha := inside a (by simp)
    simp only [stamp, List.map_cons, eventMap, eqn a ha, List.cons.injEq, true_and]
    apply ih _ _ (fun b hb => inside b (by simp [hb]))
    intro b hb
    by_cases eq : a = b
    · subst b; simp [advance,eqn a ha]
    · have ne : d a ≠ d b := fun e => eq (dinj a ha b hb e)
      simp [advance, eq, ne, eqn b hb]

theorem selected_donor_word {r : Nat} {v l k : W} {h : Nat → W}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (keep : W) (d : Nat → Nat)
    (uniform : ∀ a ∈ keep, v.count (d a) = r ∧ a ∈ h (d a))
    (dinj : ∀ a ∈ keep, ∀ b ∈ keep, d a = d b → a = b) :
    (select keep (l ++ v.flatMap h ++ k)).map d = select (keep.map d) v := by
  have exclusive (a) (ha : a ∈ keep) :=
    P455DonorInterval.exclusive h v (d a) a r hr (uniform a ha).1 (uniform a ha).2
      (by have := cap a; simp only [List.count_append] at this; omega)
  have disjoint (a) (ha : a ∈ keep) := P455DonorInterval.enclosing_context
    (v.flatMap h) l k a r (exclusive a ha).2.2 (cap a)
  have sl := select_nil keep l (fun a hm ha => (disjoint a ha).1 hm)
  have sk := select_nil keep k (fun a hm ha => (disjoint a ha).2 hm)
  rw [select_append, select_append, sl, sk, List.nil_append, List.append_nil]
  have owner (x) (hx : x ∈ v) (a) (ha : a ∈ keep) (in_h : a ∈ h x) : d a = x := by
    by_cases eq : x = d a
    · exact eq.symm
    · exact ((exclusive a ha).2.1 x hx eq in_h).elim
  have per (x) (hx : x ∈ v) :
      (select keep (h x)).map d = select (keep.map d) [x] := by
    by_cases mem : x ∈ keep.map d
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
      have all_a (b) (hb : b ∈ select keep (h x)) : b = a := by
        obtain ⟨in_h,keep_b⟩ := List.mem_filter.mp hb
        have kb : b ∈ keep := by simpa using keep_b
        exact dinj b kb a ha ((owner x hx b kb in_h).trans eq.symm)
      have ct : (select keep (h x)).count a = 1 := by
        rw [select, List.count_filter (by simpa using ha), ← eq, (exclusive a ha).1]
      have len := List.count_eq_length.mpr (fun b hb => (all_a b hb).symm)
      have one : select keep (h x) = List.replicate 1 a :=
        List.eq_replicate_iff.mpr ⟨len.symm.trans ct, all_a⟩
      rw [one]
      simp only [select, List.filter_cons, mem, decide_true, if_true, List.filter_nil, List.replicate_succ, List.replicate_zero, List.map_cons, List.map_nil, eq]
    · have none := select_nil keep (h x) (fun a in_h ha =>
        mem (List.mem_map.mpr ⟨a,ha,owner x hx a ha in_h⟩))
      rw [none]
      simp only [select, List.filter_cons, mem, decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.map_nil]
  have fit (w : W) (sub : ∀ x ∈ w, x ∈ v) :
      (select keep (w.flatMap h)).map d = select (keep.map d) w := by
    induction w with
    | nil => rfl
    | cons a ws ih =>
      change (select keep (h a ++ ws.flatMap h)).map d = select (keep.map d) ([a] ++ ws)
      rw [select_append, List.map_append, select_append, per a (sub a (by simp)),
        ih (fun b hb => sub b (by simp [hb]))]
  exact fit v (fun _ hmem => hmem)

theorem reflect_order {r : Nat} {v l k : W} {h : Nat → W}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (keep : W) (d : Nat → Nat)
    (uniform : ∀ a ∈ keep, v.count (d a) = r ∧ a ∈ h (d a))
    (dinj : ∀ a ∈ keep, ∀ b ∈ keep, d a = d b → a = b)
    (pat : List Event) (inside : ∀ e ∈ pat, e.1 ∈ keep)
    (seen : sees (l ++ v.flatMap h ++ k) pat) : sees v (pat.map (eventMap d)) := by
  have selected := sees_select keep _ pat inside seen
  apply select_sees (keep.map d)
  have named := selected.map (eventMap d)
  unfold sees events at *
  rw [stamp_map d _ keep _ (fun _ => 0)
    (fun a ha => by have := (List.mem_filter.mp ha).2; simpa using this) dinj (fun _ _ => rfl),
    selected_donor_word hr cap keep d uniform dinj] at named
  exact named

theorem map_profile (d : Nat → Nat) (a b : Nat) (tag : Tag) (bit : Bool) :
    (profile a b tag bit).map d = profile (d a) (d b) tag bit := by
  have bp (c : Bool) : (pair a b c).map d = pair (d a) (d b) c := by cases c <;> rfl
  have tp : (tag.flatMap (pair a b)).map d = tag.flatMap (pair (d a) (d b)) := by
    induction tag with
    | nil => rfl
    | cons c tag ih => simp [bp, ih]
  simp only [profile,profilePrefix,List.map_append,bp,tp]
  rfl

theorem two_labels {r : Nat} {v l k : W} {h : Nat → W} {x y s t : Nat}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (hx : v.count x = r) (hy : v.count y = r) (hxy : x ≠ y) (hs : s ∈ h x) (ht : t ∈ h y) :
    ∃ d : Nat → Nat, d s = x ∧ d t = y ∧
        (∀ a ∈ [s,t], v.count (d a) = r ∧ a ∈ h (d a)) ∧
        (∀ a ∈ [s,t], ∀ b ∈ [s,t], d a = d b → a = b) := by
  have hy' : y ∈ v := List.count_pos_iff.mp (by omega)
  have diff : s ≠ t := by
    intro eq
    have excl := P455DonorInterval.exclusive h v x s r hr hx hs
      (by have := cap s; simp only [List.count_append] at this; omega)
    exact excl.2.1 y hy' (Ne.symm hxy) (eq ▸ ht)
  let d := fun a => if a = s then x else y
  have p : d s = x := by simp [d]
  have q : d t = y := by simp [d, Ne.symm diff]
  refine ⟨d,p,q,?_,?_⟩
  · intro a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact p.symm ▸ And.intro hx hs
    · exact q.symm ▸ And.intro hy ht
  · intro a ha b hb e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

theorem reflect_profile {r : Nat} {v l k : W} {h : Nat → W} {x y s t : Nat}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (hx : v.count x = r) (hy : v.count y = r) (hxy : x ≠ y) (hs : s ∈ h x) (ht : t ∈ h y)
    (tag : Tag) (bit : Bool) (eq : select [s,t] (l ++ v.flatMap h ++ k) = profile s t tag bit) :
    select [x,y] v = profile x y tag bit := by
  obtain ⟨d,p,q,uniform,inj⟩ := two_labels hr cap hx hy hxy hs ht
  have e := selected_donor_word hr cap [s,t] d uniform inj
  rw [eq,map_profile] at e
  simpa only [List.map_cons,List.map_nil,p,q] using e.symm

theorem reflect_order_query {r : Nat} {v l k : W} {h : Nat → W}
    {allow : Tag → Prop} {mark : Marking}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (keep : W) (d : Nat → Nat)
    (uniform : ∀ a ∈ keep, v.count (d a) = r ∧ a ∈ h (d a))
    (dinj : ∀ a ∈ keep, ∀ b ∈ keep, d a = d b → a = b)
    (pat : List Event) (inside : ∀ e ∈ pat, e.1 ∈ keep)
    (seen : Holds r allow mark (l ++ v.flatMap h ++ k) (.order pat)) :
    Holds r allow mark v (.order (pat.map (eventMap d))) := by
  obtain ⟨imm, order⟩ := seen
  refine ⟨?_, reflect_order hr cap keep d uniform dinj pat inside order⟩
  rintro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact imm a ha

theorem reflect_contact {r : Nat} {allow : Tag → Prop} {mark : Marking}
    {v l k : W} {h : Nat → W} {x y s t : Nat}
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (hx : v.count x = r) (hy : v.count y = r) (hxy : x ≠ y) (hs : s ∈ h x) (ht : t ∈ h y)
    (c : ContactChoice) :
    Holds r allow mark (l ++ v.flatMap h ++ k) (contact r s t c) →
      Holds r allow mark v (contact r x y c) := by
  cases c with
  | record tag rev =>
    cases rev
    · rintro ⟨_,len,code,bit,eq⟩
      exact ⟨hxy,len,code,bit,reflect_profile hr cap hx hy hxy hs ht tag bit eq⟩
    · rintro ⟨_,len,code,bit,eq⟩
      exact ⟨Ne.symm hxy,len,code,bit,reflect_profile hr cap hy hx (Ne.symm hxy) ht hs tag bit eq⟩
  | port phase rev =>
    obtain ⟨d,p,q,uniform,inj⟩ := two_labels hr cap hx hy hxy hs ht
    have orders := @reflect_order_query r v l k h allow mark hr cap [s,t] d uniform inj
    have left (i j : Nat) (sig : Holds r allow mark (l ++ v.flatMap h ++ k) (earlier s i t j)) :
        Holds r allow mark v (earlier x i y j) := by
      have o := orders [(s,i),(t,j)] (by simp) sig
      simpa [eventMap,p,q,earlier] using o
    have right (i j : Nat) (sig : Holds r allow mark (l ++ v.flatMap h ++ k) (earlier t i s j)) :
        Holds r allow mark v (earlier y i x j) := by
      have o := orders [(t,i),(s,j)] (by simp) sig
      simpa [eventMap,p,q,earlier] using o
    intro core
    obtain ⟨_,_,_,early,ordered,_⟩ := core
    refine ⟨hxy,hx,hy,?_,?_,True.intro⟩
    · rcases early with ⟨o,_⟩ | ⟨o,_⟩
      · exact Or.inl ⟨left 2 0 o,True.intro⟩
      · exact Or.inr ⟨right 2 0 o,True.intro⟩
    · let i := 3 + 2 * phase.val
      cases rev with
      | false =>
        have o := orders [(s,i),(t,i),(s,i+1),(t,i+1)] (by simp) ordered
        simpa [eventMap,p,q,i] using o
      | true =>
        have o := orders [(t,i),(s,i),(t,i+1),(s,i+1)] (by simp) ordered
        simpa [eventMap,p,q,i] using o

end P455ContactReflection

end

/- Begin Problem455TerminalTransfer (from finite-semigroup-identity-bases). -/
section



namespace P455TerminalTransfer
open Problem455.Slots P455Witness

/-- In the overflow branch the assignment is specified only on the five
    selected labels. Different source names are enough for the slot bound. -/
def Lift (v : Word) (h : Nat → Word) (x i r : Nat) : SlotDefect → Prop
  | .deficient _ => False
  | .overflow xs => ∃ assign : Nat → Nat, xs.length = 5 ∧ (x :: xs.map assign).Nodup ∧
      ∀ a ∈ xs, occupies v x i (assign a) ∧ a ∈ h (assign a) ∧ v.count (assign a) = r

theorem holds_all {r allow mark z} (qs : List Query) :
    Holds r allow mark z (allQ qs) ↔ ∀ q ∈ qs, Holds r allow mark z q := by
  induction qs with
  | nil => simp [allQ,Holds]
  | cons q qs ih => simp [allQ,Holds,ih]

theorem block_separation {r allow mark z} (xs : List Nat) :
    Holds r allow mark z (differentBlocks xs) ↔
      xs.Pairwise (fun a b => ¬ Problem455Swap.SameBlock r z a b) := by
  induction xs with
  | nil => simp [differentBlocks,Holds]
  | cons a xs ih =>
    simp [differentBlocks,Holds,holds_all,ih,List.pairwise_cons]

theorem terminal (v : Word) (h : Nat → Word) (l k : Word) (x s i r : Nat)
    (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (hx : v.count x = r)
    (hs : s ∈ h x) (guard : ∀ y, occupies v x i y → v.count y = r) {allow mark}
    (d : SlotDefect)
    (obs : Holds r allow mark (l ++ v.flatMap h ++ k) (terminalSlot r s i d)) :
    Lift v h x i r d := by
  let z := l ++ v.flatMap h ++ k
  have capF : ∀ j, (v.flatMap h).count j ≤ r := by
    intro a
    have c := cap a
    simp only [List.count_append] at c
    omega
  have satZ (a y : Nat) (hy : v.count y = r) (ha : a ∈ h y) : z.count a = r := by
    have full := (P455DonorInterval.exclusive h v y a r hr hy ha (capF a)).2.2
    have c := cap a
    simp only [z,List.count_append] at *
    omega
  have common (y a b : Nat) (hy : v.count y = r) (ha : a ∈ h y) (hb : b ∈ h y) :
      Problem455Swap.SameBlock r z a b := by
    have capZ : Problem455Swap.cap r z := by
      intro c
      rw [Problem455BlockBridge.occ_count]
      exact cap c
    exact Problem455Swap.sameBlock_factor ⟨l,k,rfl⟩ capZ
      (Problem455SameDonor.sameDonor v h y hy capF a b ha hb)
  cases d with
  | deficient a =>
    obtain ⟨⟨_,occ⟩,bad⟩ := obs
    change z.count a < r at bad
    rcases P455SlotOrigin.supplier_or_boundary v h l k x s a i r hr cap hx hs occ guard with
        bnd | ⟨y,_,ay,hy,_⟩
    · have := satZ a x hx bnd
      omega
    · have := satZ a y hy ay
      omega
  | overflow xs =>
    change Holds r allow mark z (allQ _) at obs
    have ob := (holds_all _).mp obs
    have len : xs.length = 5 := ob (.fixed _) (by simp)
    have sep := (block_separation (s::xs)).mp (ob _ (by simp))
    obtain ⟨ownerSep,tailSep⟩ := List.pairwise_cons.mp sep
    have rest : ∀ a ∈ xs, occupies z s i a := by
      intro a ha
      have htest : Holds r allow mark z
          (allQ (xs.map fun a => .both (.count a r) (.slot s i a))) := ob _ (by simp)
      have hin := (holds_all _).mp htest (.both (.count a r) (.slot s i a)) (List.mem_map.mpr ⟨a,ha,rfl⟩)
      exact hin.2.2
    classical
    have supply (a : Nat) (ha : a ∈ xs) :
        ∃ y, occupies v x i y ∧ a ∈ h y ∧ v.count y = r ∧ x ≠ y :=
      P455SlotOrigin.supplier v h l k x s a i r hr cap hx hs
        (fun shared => ownerSep a ha (common x s a hx hs shared)) (rest a ha) guard
    let assign := fun a => if ha : a ∈ xs then (supply a ha).choose else x
    have spec (a : Nat) (ha : a ∈ xs) :
        occupies v x i (assign a) ∧ a ∈ h (assign a) ∧ v.count (assign a) = r ∧ x ≠ assign a := by
      simpa [assign,ha] using (supply a ha).choose_spec
    have nodup : (xs.map assign).Nodup := by
      apply List.pairwise_map.mpr
      apply tailSep.imp_of_mem
      intro a b ha hb distinct e
      have A := spec a ha
      have B := spec b hb
      exact distinct (common (assign a) a b A.2.2.1 A.2.1 (e ▸ B.2.1))
    refine ⟨assign,len,List.nodup_cons.mpr ⟨?_,nodup⟩,?_⟩
    · rintro member
      obtain ⟨a,ha,e⟩ := List.mem_map.mp member
      exact (spec a ha).2.2.2 e.symm
    · intro a ha
      have e := spec a ha
      exact ⟨e.1,e.2.1,e.2.2.1⟩

end P455TerminalTransfer

end

/- Begin Problem455EffectiveQMove (from finite-semigroup-identity-bases). -/
section


namespace P455EffectiveQMove
open P455Closure P455EffectiveQ
abbrev W := List Nat

def capB (r : Nat) (u : W) := u.all fun a => decide (u.count a ≤ r)

theorem cap_iff (r : Nat) (u : W) : capB r u=true ↔ Cap r u := by
  simp only [capB,List.all_eq_true,decide_eq_true_eq,Cap]
  constructor
  · intro h a; by_cases m : a∈u
    · exact h a m
    · simp [List.count_eq_zero_of_not_mem m]
  · exact fun h a _ => h a

def validB (r : Nat) (tags : List (List Bool)) (marks : Nat → Nat → Bool) (f : Frame Nat) :=
  decide (r = 16 + f.tag.length ∧ f.tag∈tags ∧ f.middle.map Prod.snd=fixedPhases f.tag ∧
    f.p.Nodup ∧ f.q.Nodup ∧ (∀ a∈f.p, a∉f.q) ∧
    (∀ a∈f.p, ∀ b∈f.q, marks a b=false ∧ marks b a=false) ∧
    (∀ a∈f.p++f.q,(f.core false).count a=r))

theorem valid_iff {tags marks allow mark} (tag_ok : ∀ t, t∈tags ↔ allow t)
    (mark_ok : ∀ a b,marks a b=true ↔ mark a b)
    (r : Nat) (f : Frame Nat) : validB r tags marks f=true ↔ f.Valid r allow mark := by
  have unmarked (a b) : marks a b=false ↔ ¬mark a b := by
    rw [←mark_ok]; cases marks a b <;> decide
  simp only [validB,decide_eq_true_eq,Frame.Valid,tag_ok,unmarked,List.mem_append]

def entries (u : W) := (words u).flatMap (fun g => [(g,false),(g,true)])

def frames (tags : List (List Bool)) (u : W) : List (Frame Nat) :=
  tags.flatMap fun t => u.flatMap fun a => (words u).flatMap fun p =>
  (words u).flatMap fun q => u.flatMap fun z =>
  (Problem455Finite.wordsUpTo (entries u) (fixedPhases t).length).flatMap fun es =>
  (words u).flatMap fun m => (words u).flatMap fun l =>
  (words u).map fun n => ⟨a,p,q,z,t,es,m,l,n⟩

theorem left {u a b : W} (h : u.Sublist a) : u.Sublist (a++b) :=
  h.trans (List.sublist_append_left _ _)
theorem right {u a b : W} (h : u.Sublist b) : u.Sublist (a++b) :=
  h.trans (List.sublist_append_right _ _)

theorem frame_mem {tags allow r mark} (tag_ok : ∀ t,t∈tags ↔ allow t)
    (f : Frame Nat) (b : Bool) (l t : W) (fv : f.Valid r allow mark) :
    f ∈ frames tags (l++f.core b++t) := by
  let u := l++f.core b++t
  have core : (f.core b).Sublist u := left (right (List.Sublist.refl _))
  have within (s : W) (hs : s.Sublist (f.core b)) : s.Sublist u := hs.trans core
  have early : f.early.Sublist u := within _ (left (left (left (left (left (left (left (.refl _))))))))
  have pp : f.p.Sublist u :=
    (show f.p.Sublist f.early from left (left (left (left (left (.refl _)))))).trans early
  have qq : f.q.Sublist u := (right (.refl _) : f.q.Sublist f.early).trans early
  have a : f.pHead∈u := pp.subset (by simp [Frame.p])
  have z : f.qLast∈u := qq.subset (by simp [Frame.q])
  have pt : f.pTail∈words u := subword ((List.sublist_cons_self ..).trans pp)
  have qi : f.qInit∈words u := subword ((List.sublist_append_left ..).trans qq)
  have mid : f.mid.Sublist u := within _ (left (left (left (left (left (left (right (.refl _))))))))
  have m : f.beforeMutable∈words u := subword (within _ (left (left (left (left (left (right (.refl _))))))))
  have p : f.beforeFinalP∈words u := subword (within _ (left (left (left (right (.refl _))))))
  have n : f.beforeFinalQ∈words u := subword (within _ (left (right (.refl _))))
  have es : f.middle ∈ Problem455Finite.wordsUpTo (entries u) (fixedPhases f.tag).length := by
    have sz := congrArg List.length fv.2.2.1
    apply Problem455Finite.covered _ _ _ (by simpa using Nat.le_of_eq sz)
    rintro ⟨g,v⟩ mem
    have item : g.Sublist f.mid := by
      let B := fun e : W×Bool => e.1 ++ (if e.2 then f.q else f.p)
      have item : (B (g,v)).Sublist ((f.middle.map B).flatten) :=
        List.sublist_flatten_of_mem (List.mem_map_of_mem mem)
      exact (List.sublist_append_left g _).trans (by simpa [Frame.mid,List.flatMap_def,B] using item)
    have gg := subword (item.trans mid)
    apply List.mem_flatMap.mpr
    exact ⟨g,gg,by cases v <;> simp⟩
  change f ∈ frames tags u
  simp only [frames,List.mem_flatMap,List.mem_map]
  exact ⟨f.tag,(tag_ok _).mpr fv.2.1,f.pHead,a,f.pTail,pt,f.qInit,qi,f.qLast,z,f.middle,es,
    f.beforeMutable,m,f.beforeFinalP,p,f.beforeFinalQ,n,rfl⟩

theorem min_length {r allow} {mark : Nat → Nat → Prop} {u v : W} (h : Move r allow mark u v) : r ≤ u.length := by
  obtain ⟨f,b,l,t,valid,rfl,_,_⟩ := h
  have sat := valid.2.2.2.2.2.2.2 f.pHead (.inl (by simp [Frame.p]))
  have count : (f.core b).count f.pHead=r := by
    cases b with
    | false => exact sat
    | true => exact (f.count_core f.pHead true).trans sat
  have len := List.count_le_length (a := f.pHead) (l := f.core b)
  simp only [List.length_append]
  omega

def moveB (r : Nat) (tags : List (List Bool)) (marks : Nat → Nat → Bool) (u v : W) :=
  decide (r ≤ u.length) && capB r u && (frames tags u).any fun f => validB r tags marks f && [false,true].any fun b =>
    (words u).any fun l => (words u).any fun t =>
      decide (u=l++f.core b++t ∧ v=l++f.core (!b)++t)

theorem move_iff {tags marks allow mark} (tag_ok : ∀ t,t∈tags ↔ allow t)
    (mark_ok : ∀ a b,marks a b=true ↔ mark a b)
    (r : Nat) (u v : W) : moveB r tags marks u v=true ↔ Move r allow mark u v := by
  simp only [moveB,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,
    cap_iff,valid_iff tag_ok mark_ok]
  constructor
  · rintro ⟨⟨_,cap⟩,f,_,fv,b,_,l,_,t,_,src,dst⟩; exact ⟨f,b,l,t,fv,src,dst,cap⟩
  · intro h
    have len := min_length h
    obtain ⟨f,b,l,t,fv,rfl,rfl,cp⟩ := h
    exact ⟨⟨len,cp⟩,f,frame_mem tag_ok f b l t fv,fv,b,by cases b <;> simp,l,
      subword (left (left (.refl _))),t,subword (right (.refl _)),rfl,rfl⟩

def markedEq {tags : List (List Bool)} {marks : Nat → Nat → Bool}
    {allow : List Bool → Prop} {mark : Nat → Nat → Prop} (tag_ok : ∀ t,t∈tags ↔ allow t)
    (mark_ok : ∀ a b,marks a b=true ↔ mark a b) (r : Nat) (T : W) :
    DecidableEq (P455Quotient.Q (Problem455Finite.rules r allow mark) T) :=
  P455EffectiveQ.decEq _ (moveB r tags marks) (move_iff tag_ok mark_ok r) T

end P455EffectiveQMove

end

/- Begin Problem455RealizerGraph (from finite-semigroup-identity-bases). -/
section



namespace P455RealizerGraph
open P455EffectiveQ
variable {α : Type} [DecidableEq α]

def joinAt (k : α) (m : List (α × α)) := m ++ m.flatMap fun p =>
  if p.2=k then m.filterMap (fun q => if q.1=k then some (p.1,q.2) else none) else []

theorem mem_joinAt (k a b : α) (m : List (α × α)) :
    (a,b)∈joinAt k m ↔ (a,b)∈m ∨ ((a,k)∈m ∧ (k,b)∈m) := by
  simp only [joinAt,List.mem_append,List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨x,y⟩,px,h⟩
    by_cases eq : y=k
    · subst y
      rw [if_pos rfl] at h
      obtain ⟨⟨z,w⟩,qz,h⟩ := List.mem_filterMap.mp h
      dsimp only at h
      split at h
      · rename_i hzk
        obtain ⟨hxa,hwb⟩ := Prod.mk.inj (Option.some.inj h)
        subst z; subst x; subst w
        exact ⟨px,qz⟩
      · contradiction
    · simp [eq] at h
  · rintro ⟨p,q⟩
    refine ⟨(a,k),p,?_⟩
    simp [List.mem_filterMap]
    exact q

def initial (domain : List α) (edge : α → α → Bool) := domain.flatMap fun a =>
  (domain.filter fun b => decide (a=b) || edge a b).map fun b => (a,b)

theorem mem_initial {domain : List α} (edge : α → α → Bool) {a b : α} (ha : a∈domain) (hb : b∈domain) :
    (a,b)∈initial domain edge ↔ a=b ∨ edge a b=true := by
  simp only [initial,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x,_,y,⟨_,e⟩,rfl,rfl⟩; exact e
  · intro h; exact ⟨a,ha,b,⟨hb,h⟩,rfl,rfl⟩

theorem mem_fold {domain : List α} (e : α → α → Bool) (pivots : List α)
    (hp : ∀ x∈pivots,x∈domain) {a b : α} (ha : a∈domain) (hb : b∈domain) :
    (a,b)∈pivots.foldr joinAt (initial domain e) ↔ P455EffectiveQReach.via e pivots a b=true := by
  induction pivots generalizing a b with
  | nil => simpa [P455EffectiveQReach.via] using mem_initial e ha hb
  | cons k ks ih =>
    have mem := hp k List.mem_cons_self
    have rest : ∀ x∈ks,x∈domain := fun x h => hp x (List.mem_cons_of_mem _ h)
    simp only [List.foldr_cons,mem_joinAt,P455EffectiveQReach.via,Bool.or_eq_true,Bool.and_eq_true,
      ih rest ha hb,ih rest ha mem,ih rest mem hb]

def walk (e : W → W → Bool) (u v : W) :=
  let pivots := words u
  decide ((u,v)∈pivots.foldr joinAt (initial (u::v::pivots) e))

theorem walk_eq (e : W → W → Bool) (u v : W) : walk e u v=walkB e u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [walk,decide_eq_true_eq,walkB]
  exact mem_fold e _ (fun x h => by simp [h]) (by simp) (by simp)

end P455RealizerGraph

end

/- Begin Problem455PaddedReadback (from finite-semigroup-identity-bases). -/
section




namespace P455PaddedTiles
open P455Witness
variable {n w h : Nat} {M : MachineTable n}

theorem clip {v : Nat} (hv : 0<v) (k : Nat) : min k (v-1)<v := by
  have := Nat.min_le_right k (v-1)
  omega

noncomputable def readTile (R : Rectangle M w h) (y x : Nat) : Tile n :=
  (R.eligible (min y (h-1)) (clip R.positiveH _) (min x (w-1)) (clip R.positiveW _)).choose

theorem read_tile_data (R : Rectangle M w h) (y x : Nat) (hy : y<h) (hx : x<w) :
    code (readTile R y x)=R.tag y x ∧ Admitted M (readTile R y x) := by
  have d := (R.eligible (min y (h-1)) (clip R.positiveH _) (min x (w-1)) (clip R.positiveW _)).choose_spec
  refine ⟨?_,d.2⟩
  change code (readTile R y x) = R.tag (min y (h-1)) (min x (w-1)) ∧ _ at d
  simpa only [Nat.min_eq_left (by omega : y≤h-1),Nat.min_eq_left (by omega : x≤w-1)] using d.1

theorem read_flags (R : Rectangle M w h) (y x : Nat) (hy : y<h) (hx : x<w) :
    (readTile R y x).left=decide (x=0) ∧ (readTile R y x).right=decide (x+1=w) ∧
    (readTile R y x).top=decide (y=0) ∧ (readTile R y x).bottom=decide (y+1=h) := by
  have f := R.flags y hy x hx
  rw [← (read_tile_data R y x hy hx).1] at f
  exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩

theorem read_horizontal (R : Rectangle M w h) (y x : Nat) (hy : y<h) (hx : x+1<w) :
    Horizontal (readTile R y x) (readTile R y (x+1)) := by
  obtain ⟨a,b,pa,pb,H⟩ := R.right y hy x hx
  have ea := code_inj (pa.trans (read_tile_data R y x hy (by omega)).1.symm)
  have eb := code_inj (pb.trans (read_tile_data R y (x+1) hy hx).1.symm)
  simpa only [ea,eb] using H

theorem read_vertical (R : Rectangle M w h) (y x : Nat) (hy : y+1<h) (hx : x<w) :
    Vertical (readTile R y x) (readTile R (y+1) x) := by
  obtain ⟨a,b,pa,pb,V⟩ := R.down y hy x hx
  have ea := code_inj (pa.trans (read_tile_data R y x (by omega) hx).1.symm)
  have eb := code_inj (pb.trans (read_tile_data R (y+1) x hy hx).1.symm)
  simpa only [ea,eb] using V

noncomputable def centers (R : Rectangle M w h) (y x : Nat) := (readTile R y x).c

theorem read_triple (R : Rectangle M w h) (y x : Nat) (hy : y<h) (hx : x<w) :
    (readTile R y x).l=leftAt (centers R y) x ∧
    (readTile R y x).r=rightAt (centers R y) w x := by
  have d := (read_tile_data R y x hy hx).2
  have f := read_flags R y x hy hx
  constructor
  · by_cases e : x=0
    · have b := d.2.1.symm.trans f.1
      simp [e] at b
      simpa [leftAt,e] using b
    · have p := (read_horizontal R y (x-1) hy (by omega)).2.2.2.2.2.2.1
      simpa [leftAt,e,centers,show x-1+1=x by omega] using p
  · by_cases e : x+1=w
    · have b := d.2.2.1.symm.trans f.2.1
      simp [e] at b
      simpa [rightAt,e] using b
    · have p := (read_horizontal R y x hy (by omega)).2.2.2.2.2.2.2
      simpa [rightAt,e,centers] using p

/-- A trace on w cells, ending with the accepting center at its leftmost
cell. Stuttering beyond the last row uses the specific machine table. -/
structure AcceptingTrace (M : MachineTable n) (w s : Nat) where
  positive : 0<w
  rows : Nat → Nat → Fin n
  start : ∀ x, x<w → rows 0 x = M.initial (decide (x=0))
  marks : ∀ y, y≤s → ∀ x, x<w → M.marker (rows y x)=decide (x=0)
  steps : ∀ y, y<s → ∀ x, x<w →
    M.next (leftAt (rows y) x) (rows y x) (rightAt (rows y) w x)=some (rows (y+1) x)
  accept : rows s 0=M.accept

noncomputable def read_trace (R : Rectangle M w h) : AcceptingTrace M w (h-1) where
  positive := R.positiveW
  rows := centers R
  start := by
    intro x hx
    have d := (read_tile_data R 0 x R.positiveH hx).2
    have f := read_flags R 0 x R.positiveH hx
    exact ((d.2.2.2.2.2.1 (by simpa using f.2.2.1)).2).trans (congrArg M.initial f.1)
  marks := by
    intro y hy x hx
    have lt : y<h := by have := R.positiveH; omega
    exact (read_tile_data R y x lt hx).2.2.2.2.1.trans (read_flags R y x lt hx).1
  steps := by
    intro y hy x hx
    have lt : y<h := by omega
    have upd := (read_tile_data R y x lt hx).2.1
    have triple := read_triple R y x lt hx
    rw [triple.1,triple.2] at upd
    exact upd.trans (congrArg some (read_vertical R y x (by omega) hx).2.2.2.2.2.2)
  accept := by
    have hy : h-1<h := by have := R.positiveH; omega
    have e : h-1+1=h := by have := R.positiveH; omega
    have f := read_flags R (h-1) 0 hy R.positiveW
    exact (read_tile_data R (h-1) 0 hy R.positiveW).2.2.2.2.2.2.2
      (by simpa [e] using f.2.2.2) (by simpa using f.1)

theorem trace_iff_rectangles
    (stationary : ∀ {w s}, (T : AcceptingTrace M w s) → ∀ x, x<w →
      M.next (leftAt (T.rows s) x) (T.rows s x) (rightAt (T.rows s) w x)=some (T.rows s x)) :
    (∃ w s, Nonempty (AcceptingTrace M w s)) ↔
      (∃ w, ∀ k, ∃ h, 1<h ∧ k<2*(w*h) ∧ Nonempty (Rectangle M w h)) := by
  constructor
  · rintro ⟨w,s,⟨t⟩⟩
    let r : Run M w s := ⟨t.positive,t.rows,t.start,t.marks,t.steps,t.accept,stationary t⟩
    exact ⟨w,unbounded r⟩
  · rintro ⟨w,rects⟩
    obtain ⟨h,_,_,⟨r⟩⟩ := rects 0
    exact ⟨w,h-1,⟨read_trace r⟩⟩

end P455PaddedTiles

end

/- Begin Problem455CertificateReach (from finite-semigroup-identity-bases). -/
section




namespace P455CertificateReach
open P455Witness P455Paths

inductive Active (ts : Tiles) (e : EdgeCertificate) : Node → Prop
  | anchor : Active ts e e.a
  | successor : Active ts e e.b
  | right : ts.right e.a.tag = false → Active ts e e.right
  | left : ts.left e.a.tag = false → Active ts e e.left
  | down : ts.bottom e.a.tag = false → Active ts e e.down
  | up : ts.top e.a.tag = false → Active ts e e.up
  | diagonal : ts.right e.a.tag = false → ts.bottom e.a.tag = false → Active ts e e.diagonal

theorem role_near {r allow mark w n label} (recProof : V r allow mark w (typedNode n))
    (role : label = n.owner ∨ label = n.mate) : Near r allow mark w n.owner label 1 := by
  rcases role with h|h
  · simpa [h] using (near_self (r := r) (allow := allow) (mark := mark) (w := w) n.owner 1)
  · exact h ▸ (record_pair recProof).1

theorem functionality_reach {r allow mark w} (cap : P455Closure.Cap r w)
    (ts : Tiles) (f : FunctionalityCertificate) (ok : V r allow mark w (f.query ts))
    {n : Node} {label : Nat} (node : n = f.anchor ∨ n = f.b ∨ n = f.c)
    (role : label = n.owner ∨ label = n.mate) : Near r allow mark w f.anchor.owner label 2 := by
  rcases node with h|h|h <;> subst n
  · exact near_mono (role_near (marked_typed ok.1) role) (by decide)
  · have port := ok.2.1
    exact near_trans (neighbor_paths cap f.dir port).1 (role_near (neighbor_target_record port) role)
  · have port := ok.2.2.1
    exact near_trans (neighbor_paths cap f.dir port).1 (role_near (neighbor_target_record port) role)

theorem on_guard {r allow mark w b q} (hb : b = false)
    (h : V r allow mark w (flagQ (!b) q)) : V r allow mark w q := by
  simpa [flagQ,hb] using h

theorem local_right {r allow mark w ts e} (h : V r allow mark w (localCert ts e))
    (b : ts.right e.a.tag = false) : V r allow mark w (rightward ts e.a e.right) :=
  on_guard b h.1
theorem local_left {r allow mark w ts e} (h : V r allow mark w (localCert ts e))
    (b : ts.left e.a.tag = false) : V r allow mark w (rightward ts e.left e.a) :=
  on_guard b h.2.1
theorem local_down {r allow mark w ts e} (h : V r allow mark w (localCert ts e))
    (b : ts.bottom e.a.tag = false) : V r allow mark w (downward ts e.a e.down) :=
  on_guard b h.2.2.1
theorem local_up {r allow mark w ts e} (h : V r allow mark w (localCert ts e))
    (b : ts.top e.a.tag = false) : V r allow mark w (downward ts e.up e.a) :=
  on_guard b h.2.2.2.1
theorem local_square {r allow mark w ts e} (h : V r allow mark w (localCert ts e))
    (b : ts.right e.a.tag = false) (d : ts.bottom e.a.tag = false) :
    V r allow mark w (downward ts e.right e.diagonal) ∧
    V r allow mark w (rightward ts e.down e.diagonal) := by
  have sq := h.2.2.2.2.1
  simpa [flagQ,b,d,V,Holds] using sq

/-- Either the selected local neighbor is the second endpoint, or the
    certificate contains an actual return port in one of its two orientations. -/
theorem successor_joined {r allow mark w} {ts : Tiles} {e : EdgeCertificate} (cap : P455Closure.Cap r w)
    (ok : V r allow mark w (e.query ts)) : Joined r allow mark w e.a e.b := by
  have lc := ok.2.2.1
  have succ := ok.2.2.2.1
  unfold chosenSuccessor at succ
  dsimp only at succ
  split at succ
  next ret =>
    rcases succ.2.1 with f|b
    · exact port_joined cap 4 (by decide) f
    · exact (port_joined cap 4 (by decide) b).symm
  next noReturn =>
    have eq := succ.1
    cases row : endOfRow ts e.a with
    | true =>
      have bottom : ts.bottom e.a.tag = false := by simpa [row] using noReturn
      have target : e.down = e.b := by simpa [row,P455Witness.Holds] using eq
      exact target ▸ down_paths cap (local_down lc bottom)
    | false =>
      cases odd : ts.oddRow e.a.tag with
      | true =>
        have left : ts.left e.a.tag = false := by simpa [endOfRow,odd] using row
        have target : e.left = e.b := by simpa [row,odd,P455Witness.Holds] using eq
        exact target ▸ (right_paths cap (local_left lc left)).symm
      | false =>
        have right : ts.right e.a.tag = false := by simpa [endOfRow,odd] using row
        have target : e.right = e.b := by simpa [row,odd,P455Witness.Holds] using eq
        exact target ▸ right_paths cap (local_right lc right)

theorem active_owner {r allow mark w} (cap : P455Closure.Cap r w)
    (ts : Tiles) (e : EdgeCertificate) (ok : V r allow mark w (e.query ts))
    {n : Node} (active : Active ts e n) :
    Near r allow mark w e.a.owner n.owner 2 ∧ V r allow mark w (typedNode n) := by
  have lc := ok.2.2.1
  cases active with
  | anchor => exact ⟨near_self _ _,marked_typed ok.1⟩
  | successor => exact ⟨near_mono (successor_joined cap ok).1 (by decide),marked_typed ok.2.1⟩
  | right b =>
    have p := local_right lc b
    exact ⟨near_mono (right_paths cap p).1 (by decide),neighbor_target_record (d := .right) p⟩
  | left b =>
    have p := local_left lc b
    exact ⟨near_mono (right_paths cap p).2 (by decide),neighbor_target_record (d := .left) p⟩
  | down b =>
    have p := local_down lc b
    exact ⟨near_mono (down_paths cap p).1 (by decide),neighbor_target_record (d := .down) p⟩
  | up b =>
    have p := local_up lc b
    exact ⟨near_mono (down_paths cap p).2 (by decide),neighbor_target_record (d := .up) p⟩
  | diagonal rr dd =>
    have p := local_right lc rr
    have q := (local_square lc rr dd).1
    exact ⟨near_trans (right_paths cap p).1 (down_paths cap q).1,neighbor_target_record (d := .down) q⟩

/-- For either endpoint owner, every role genuinely used in the specified
    edge certificate is within four actual record/port contacts. -/
theorem edge_reach {r allow mark w} (cap : P455Closure.Cap r w)
    (ts : Tiles) (e : EdgeCertificate) (ok : V r allow mark w (e.query ts))
    {n : Node} {label : Nat} (active : Active ts e n) (role : label = n.owner ∨ label = n.mate) :
    Near r allow mark w e.a.owner label 4 ∧ Near r allow mark w e.b.owner label 4 := by
  obtain ⟨reach,recProof⟩ := active_owner cap ts e ok active
  have first := near_trans reach (role_near recProof role)
  exact ⟨near_mono first (by decide),near_trans (successor_joined cap ok).2 first⟩

end P455CertificateReach

end

/- Begin Problem455ContactLift (from finite-semigroup-identity-bases). -/
section




namespace P455ContactLift
open Problem455.Slots P455Witness P455Paths

def Supplies (v : W) (h : Nat → W) (r x s : Nat) := v.count x = r ∧ s ∈ h x
noncomputable def donor (v : W) (h : Nat → W) (r s : Nat) : Nat := by
  classical
  exact if hs : ∃ x, Supplies v h r x s then hs.choose else 0

theorem factor_cap {v l k : W} {h : Nat → W} {r : Nat}
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) : P455Closure.Cap r (v.flatMap h) := by
  intro s; have hs := cap s; simp only [List.count_append] at hs; omega

theorem donor_eq {v h r x s} (hr : 0 < r) (cap : P455Closure.Cap r (v.flatMap h))
    (supply : Supplies v h r x s) : donor v h r s = x := by
  classical
  have existsDonor : ∃ y, Supplies v h r y s := ⟨x,supply⟩
  have other := existsDonor.choose_spec
  have used : existsDonor.choose ∈ v := List.count_pos_iff.mp (other.1.symm ▸ hr)
  have exc := (P455DonorInterval.exclusive h v x s r hr supply.1 supply.2 (cap s)).2.1
  unfold donor; rw [dif_pos existsDonor]
  exact Classical.byContradiction (fun ne => exc _ used ne other.2)

def Guard (r : Nat) (allow : Tag → Prop) (mark : Marking) (v : W) (seed J : Nat) : Prop :=
  ∀ x, Near r allow mark v seed x J → ∀ i, slotStart i →
    ∀ y, occupies v x i y → v.count y = r

theorem guard_uniform {r allow mark v seed J} (uniform : ∀ x ∈ v, v.count x = r) :
    Guard r allow mark v seed J := by
  intro _ _ _ _ y hy
  obtain ⟨j,sub⟩ := hy
  have hm : (y,j) ∈ events v := sub.subset (by simp)
  exact uniform y (stamped_mem_label _ _ _ hm)

theorem contact_step {r allow mark v h l k x s t} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (sup : Supplies v h r x s)
    (guard : ∀ i, slotStart i → ∀ y, occupies v x i y → v.count y = r)
    (c : ContactChoice) (hc : Holds r allow mark (l ++ v.flatMap h ++ k) (contact r s t c)) :
    let y := donor v h r t
    Supplies v h r y t ∧ x ≠ y ∧ Holds r allow mark v (contact r x y c) := by
  obtain ⟨i,slot,occ⟩ := P455ContactGeometry.contact_slot hc
  have ext := P455ContactGeometry.contact_excludes_image hr cap sup.1 sup.2 hc
  obtain ⟨y,_,ht,hy,ne⟩ := P455SlotOrigin.supplier v h l k x s t i r hr cap sup.1 sup.2 ext occ (guard i slot)
  have g : Supplies v h r y t := ⟨hy,ht⟩
  have refl := P455ContactReflection.reflect_contact hr cap sup.1 hy ne sup.2 ht c hc
  simpa only [donor_eq hr (factor_cap cap) g] using And.intro g (And.intro ne refl)

def relabel (d : Nat → Nat) (p : List Step) := p.map fun bc => (d bc.1,bc.2)

theorem endpoint_relabel (d : Nat → Nat) (s : Nat) (p : List Step) :
    endpoint (d s) (relabel d p) = d (endpoint s p) := by
  induction p generalizing s with
  | nil => rfl
  | cons head p ih => exact ih head.1

/-- Each step comes from the concrete record/port test in the enclosing word.
    Induction keeps the length of the source prefix to which the guard applies. -/
theorem transfer_from {r allow mark v h l k seed J} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (guard : Guard r allow mark v seed J)
    (s : Nat) (p : List Step) (n : Nat) (sup : Supplies v h r (donor v h r s) s)
    (near : Near r allow mark v seed (donor v h r s) n) (bound : n+p.length ≤ J)
    (walk : Walk r allow mark (l ++ v.flatMap h ++ k) s p) :
    Walk r allow mark v (donor v h r s) (relabel (donor v h r) p) ∧
    Supplies v h r (donor v h r (endpoint s p)) (endpoint s p) := by
  induction p generalizing n s with
  | nil => exact ⟨True.intro,sup⟩
  | cons bc rest ih =>
    obtain ⟨b,c⟩ := bc
    have len : n+1+rest.length ≤ J := by simpa [Nat.add_assoc,Nat.add_comm 1 rest.length] using bound
    have g := guard _ (near_mono near (by omega))
    obtain ⟨next,_,edge⟩ := contact_step hr cap sup g c walk.1
    have more := near_trans near (near_one c edge)
    obtain ⟨tail,last⟩ := ih b (n+1) next more len walk.2
    exact ⟨⟨edge,tail⟩,last⟩

theorem lift_walk {r allow mark v h l k s seed J} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (start : Supplies v h r seed s)
    (guard : Guard r allow mark v seed J) (p : List Step) (bound : p.length ≤ J)
    (walk : Walk r allow mark (l ++ v.flatMap h ++ k) s p) :
    Walk r allow mark v seed (relabel (donor v h r) p) ∧
    Supplies v h r (donor v h r (endpoint s p)) (endpoint s p) := by
  have eq := donor_eq hr (factor_cap cap) start
  simpa only [eq] using transfer_from hr cap guard s p 0 (eq.symm ▸ start)
    (eq.symm ▸ near_self seed 0) (by simpa using bound) walk

theorem lift_near {r allow mark v h l k s seed J a n} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (start : Supplies v h r seed s)
    (guard : Guard r allow mark v seed J) (bound : n ≤ J)
    (near : Near r allow mark (l ++ v.flatMap h ++ k) s a n) :
    Supplies v h r (donor v h r a) a ∧ Near r allow mark v seed (donor v h r a) n := by
  obtain ⟨p,w,ep,len⟩ := near
  obtain ⟨sw,sup⟩ := lift_walk hr cap start guard p (Nat.le_trans len bound) w
  rw [ep] at sup
  refine ⟨sup,relabel (donor v h r) p,sw,?_,by simpa [relabel] using len⟩
  have eq := donor_eq hr (factor_cap cap) start
  rw [← eq,endpoint_relabel,ep]

end P455ContactLift

end

/- Begin Problem455PortReflection (from finite-semigroup-identity-bases). -/
section




namespace P455PortReflection
open Problem455.Slots P455Witness P455ContactReflection P455ContactGeometry

def roles (a : Node) : W := [a.owner,a.mate]
def sendNode (d : Nat → Nat) (a : Node) : Node := ⟨d a.owner,d a.mate,a.tag⟩
def UniformOn (r : Nat) (v : W) (h : Nat → W) (d : Nat → Nat) (xs : W) :=
  ∀ a ∈ xs, v.count (d a) = r ∧ a ∈ h (d a)

theorem holds_all {r allow mark w} (xs : List Query) :
    Holds r allow mark w (allQ xs) ↔ ∀ q ∈ xs, Holds r allow mark w q := by
  induction xs with
  | nil => simp [allQ,Holds]
  | cons q qs ih => simp only [allQ,Holds,ih,List.forall_mem_cons]

theorem earlyBefore_iff {r allow mark w} (xs ys : W) :
    Holds r allow mark w (earlyBefore xs ys) ↔
    ∀ a ∈ xs, ∀ b ∈ ys, Holds r allow mark w (earlier a 2 b 0) := by
  simp only [earlyBefore,holds_all,List.mem_flatMap,List.mem_map]
  constructor
  · intro h a ha b hb
    exact h _ ⟨a,ha,b,hb,rfl⟩
  · rintro h _ ⟨a,ha,b,hb,rfl⟩
    exact h a ha b hb

section Uniform
variable {r : Nat} {v l k : W} {h : Nat → W} {d : Nat → Nat}
    {allow : Tag → Prop} {mark : Marking}

theorem record_roles_distinct (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a : Node) (uniform : UniformOn r v h d (roles a))
    (recProof : Holds r allow mark (l ++ v.flatMap h ++ k) (typedNode a)) :
    d a.owner ≠ d a.mate := by
  intro eq
  obtain ⟨hx,hs⟩ := uniform a.owner (by simp [roles])
  obtain ⟨_,ht⟩ := uniform a.mate (by simp [roles])
  have nc := contact_excludes_image hr cap hx hs
    (c := .record a.tag false) (b := a.mate) recProof
  exact nc (eq ▸ ht)

theorem reflect_typedNode (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a : Node) (uniform : UniformOn r v h d (roles a))
    (recProof : Holds r allow mark (l ++ v.flatMap h ++ k) (typedNode a)) :
    Holds r allow mark v (typedNode (sendNode d a)) := by
  obtain ⟨hx,hs⟩ := uniform a.owner (by simp [roles])
  obtain ⟨hy,ht⟩ := uniform a.mate (by simp [roles])
  exact reflect_contact hr cap hx hy (record_roles_distinct hr cap a uniform recProof)
    hs ht (.record a.tag false) recProof

theorem reflect_markedNode (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a : Node) (bit : Bool) (uniform : UniformOn r v h d (roles a)) (sourceMark : Marking)
    (marked : sourceMark (d a.owner) (d a.mate) ∨ sourceMark (d a.mate) (d a.owner))
    (recProof : Holds r allow mark (l ++ v.flatMap h ++ k) (markedNode a bit)) :
    Holds r allow sourceMark v (markedNode (sendNode d a) bit) := by
  obtain ⟨ne,len,code,_,eq⟩ := recProof
  have rec' : Holds r allow mark (l ++ v.flatMap h ++ k) (typedNode a) :=
    ⟨ne,len,code,bit,eq⟩
  obtain ⟨hx,hs⟩ := uniform a.owner (by simp [roles])
  obtain ⟨hy,ht⟩ := uniform a.mate (by simp [roles])
  have diff := record_roles_distinct hr cap a uniform rec'
  exact ⟨diff,len,code,marked,reflect_profile hr cap hx hy diff hs ht a.tag bit eq⟩

theorem port_injective (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a b : Node) (phase : Nat) (uniform : UniformOn r v h d (roles a ++ roles b))
    (port : Holds r allow mark (l ++ v.flatMap h ++ k) (orientedPort phase a b)) :
    ∀ s ∈ roles a ++ roles b, ∀ t ∈ roles a ++ roles b, d s = d t → s = t := by
  have each (n : Node) (uni : UniformOn r v h d (roles n))
      (recProof : Holds r allow mark (l ++ v.flatMap h ++ k) (typedNode n)) :
      ∀ z ∈ roles n, ∀ t ∈ roles n, d z = d t → z = t := by
    have distinct := record_roles_distinct hr cap n uni recProof
    intro z hz t ht eq
    simp [roles] at hz ht
    rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
  have ua : UniformOn r v h d (roles a) := fun x hx => uniform x (by simp [hx])
  have ub : UniformOn r v h d (roles b) := fun x hx => uniform x (by simp [hx])
  have cross (s) (hs : s ∈ roles a) (t) (ht : t ∈ roles b) : d s ≠ d t := by
    intro eq
    obtain ⟨hx,sa⟩ := ua s hs
    obtain ⟨_,tb⟩ := ub t ht
    rw [← eq] at tb
    have early : Holds r allow mark (l ++ v.flatMap h ++ k) (earlyDisjoint (roles a) (roles b)) :=
      port.2.2.1
    rcases early with e | e
    · exact same_image_no_early hr cap hx sa tb (by decide : 0 < 2)
        (((earlyBefore_iff _ _).mp e s hs t ht).2)
    · exact same_image_no_early hr cap hx tb sa (by decide : 0 < 2)
        (((earlyBefore_iff _ _).mp e t ht s hs).2)
  intro s hs t ht eq
  rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ht with ht | ht
  · exact each a ua port.1 s hs t ht eq
  · exact (cross s hs t ht eq).elim
  · exact (cross t ht s hs eq.symm).elim
  · exact each b ub port.2.1 s hs t ht eq

theorem port_owner_order (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a b : Node) (phase : Nat) (uniform : UniformOn r v h d (roles a ++ roles b))
    (port : Holds r allow mark (l ++ v.flatMap h ++ k) (orientedPort phase a b))
    (pat : List Event) (inside : ∀ e ∈ pat, e.1 ∈ roles a ++ roles b)
    (order : Holds r allow mark (l ++ v.flatMap h ++ k) (.order pat)) :
    Holds r allow mark v (.order (pat.map (eventMap d))) :=
  reflect_order_query hr cap _ d uniform (port_injective hr cap a b phase uniform port)
    pat inside order

theorem reflect_port (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (a b : Node) (phase : Nat) (uniform : UniformOn r v h d (roles a ++ roles b))
    (port : Holds r allow mark (l ++ v.flatMap h ++ k) (orientedPort phase a b)) :
    Holds r allow mark v (orientedPort phase (sendNode d a) (sendNode d b)) := by
  have ua : UniformOn r v h d (roles a) := fun x hx => uniform x (by simp [hx])
  have ub : UniformOn r v h d (roles b) := fun x hx => uniform x (by simp [hx])
  have transfer := port_owner_order hr cap a b phase uniform port
  have early (xs ys : W) (within : ∀ z ∈ xs ++ ys, z ∈ roles a ++ roles b)
      (order : Holds r allow mark (l ++ v.flatMap h ++ k) (earlyBefore xs ys)) :
      Holds r allow mark v (earlyBefore (xs.map d) (ys.map d)) := by
    apply (earlyBefore_iff _ _).mpr
    intro u hu v' hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have pat := transfer [(i,2),(j,0)] (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact within i (by simp [hi])
      · exact within j (by simp [hj]))
      ((earlyBefore_iff _ _).mp order i hi j hj)
    simpa [eventMap,earlier] using pat
  refine ⟨reflect_typedNode hr cap a ua port.1,reflect_typedNode hr cap b ub port.2.1,?_,?_,True.intro⟩
  · rcases port.2.2.1 with e | e
    · exact Or.inl (early (roles a) (roles b) (fun _ hz => hz) e)
    · exact Or.inr (early (roles b) (roles a) (fun z hz => by simpa [or_comm] using hz) e)
  · let i := 3+2*phase
    have pat := transfer [(a.owner,i),(a.mate,i),(b.owner,i),(b.mate,i),
      (a.owner,i+1),(a.mate,i+1),(b.owner,i+1),(b.mate,i+1)] (by simp [roles]) port.2.2.2.1
    simpa [eventMap, sendNode, i] using pat

theorem reflect_rightward (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (ts : Tiles) (a b : Node) (uniform : UniformOn r v h d (roles a ++ roles b))
    (dir : Holds r allow mark (l ++ v.flatMap h ++ k) (rightward ts a b)) :
    Holds r allow mark v (rightward ts (sendNode d a) (sendNode d b)) := by
  have order := port_owner_order hr cap a b _ uniform dir.2.1
    [(a.owner,13+a.tag.length),(b.owner,13+a.tag.length)] (by simp [roles]) dir.2.2.1
  exact ⟨dir.1,reflect_port hr cap a b _ uniform dir.2.1,
    by simpa [sendNode,eventMap,earlier] using order,True.intro⟩

theorem reflect_downward (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (ts : Tiles) (a b : Node) (uniform : UniformOn r v h d (roles a ++ roles b))
    (dir : Holds r allow mark (l ++ v.flatMap h ++ k) (downward ts a b)) :
    Holds r allow mark v (downward ts (sendNode d a) (sendNode d b)) :=
  ⟨dir.1,reflect_port hr cap a b _ uniform dir.2⟩

theorem reflect_neighbor (hr : 0 < r) (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k))
    (ts : Tiles) (a b : Node) (dir : Dir) (uniform : UniformOn r v h d (roles a ++ roles b))
    (port : Holds r allow mark (l ++ v.flatMap h ++ k) (neighbor ts a b dir)) :
    Holds r allow mark v (neighbor ts (sendNode d a) (sendNode d b) dir) := by
  have rev : UniformOn r v h d (roles b ++ roles a) := fun x hx =>
    uniform x (by simpa [or_comm] using hx)
  cases dir
  · exact reflect_rightward hr cap ts a b uniform port
  · exact reflect_rightward hr cap ts b a rev port
  · exact reflect_downward hr cap ts a b uniform port
  · exact reflect_downward hr cap ts b a rev port

end Uniform

/-- Structural independence of the ambient marking. Only a designated
    marked-bit query reads it. The record and ordering parts of a port
    can therefore be used with any source marking. -/
def markFree : Query → Bool
  | .markedBit .. => false
  | .both x y | .either x y => markFree x && markFree y
  | _ => true

theorem remark {r w allow} {src dst : Marking} {q : Query} (free : markFree q = true)
    (holds : Holds r allow src w q) : Holds r allow dst w q := by
  induction q with
  | fixed | count | deficient | record | order | slot | separate => exact holds
  | markedBit => cases free
  | both x y hx hy =>
    have both := Bool.and_eq_true_iff.mp free
    exact ⟨hx both.1 holds.1, hy both.2 holds.2⟩
  | either x y hx hy =>
    have both := Bool.and_eq_true_iff.mp free
    exact holds.elim (fun a => Or.inl (hx both.1 a)) (fun b => Or.inr (hy both.2 b))

theorem free_port (i : Nat) (a b : Node) : markFree (orientedPort i a b) = true := rfl
theorem free_neighbor (ts : Tiles) (a b : Node) (dir : Dir) :
    markFree (neighbor ts a b dir) = true := by cases dir <;> rfl

theorem port_remark {r w allow} {src dst : Marking} {i a b}
    (holds : Holds r allow src w (orientedPort i a b)) : Holds r allow dst w (orientedPort i a b) :=
  remark (free_port i a b) holds

theorem neighbor_remark {r w allow} {src dst : Marking} {ts a b dir}
    (holds : Holds r allow src w (neighbor ts a b dir)) : Holds r allow dst w (neighbor ts a b dir) :=
  remark (free_neighbor ts a b dir) holds

end P455PortReflection

end

/- Begin Problem455RealizerPrim (from finite-semigroup-identity-bases). -/
section
/- Encoded first-order subroutines for the #455 computation. -/
namespace P455GraphPrim
open P455EffectiveQ P455RealizerGraph
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem filter {l : A → List B} {p : A → B → Bool}
    (hl : Primrec l) (hp : Primrec₂ p) : Primrec fun a => (l a).filter (p a) := by
  have k : Primrec₂ (fun a (x : B) => if p a x then some x else none) :=
    (Primrec.ite (show PrimrecPred (fun z : A×B => p z.1 z.2=true) by
      simpa [PrimrecPred, Primrec₂] using hp) (Primrec.option_some.comp Primrec.snd) (.const none)).to₂
  apply (Primrec.listFilterMap hl k).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h,ih]

theorem join [DecidableEq B] : Primrec₂ (@joinAt B _) := by
  apply Primrec₂.mk
  apply Primrec.list_append.comp Primrec.snd
  apply Primrec.list_flatMap Primrec.snd
  apply Primrec₂.mk
  apply Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  · apply Primrec.listFilterMap (Primrec.snd.comp Primrec.fst)
    apply Primrec₂.mk
    apply Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    · exact Primrec.option_some.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
    · exact .const none
  · exact .const []

theorem graphFold [DecidableEq B] {p : A → List B} {s : A → List (B×B)}
    (hp : Primrec p) (hs : Primrec s) : Primrec fun a => (p a).foldr joinAt (s a) := by
  exact Primrec.list_foldr (h := fun _ (ks : B × List (B×B)) => joinAt ks.1 ks.2) hp hs
    (((join.comp Primrec.fst Primrec.snd).comp Primrec.snd).to₂)

theorem wordsUpTo : Primrec₂ (@Problem455Finite.wordsUpTo B) := by
  let step (l : List B) (x : Nat × List (List B)) :=
    [] :: l.flatMap (fun a => x.2.map (List.cons a))
  have steprec : Primrec₂ step := by
    apply Primrec₂.mk
    apply Primrec.list_cons.comp (.const [])
    apply Primrec.list_flatMap Primrec.fst
    apply Primrec₂.mk
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  apply (Primrec.nat_rec (Primrec.const [[]]) steprec).of_eq
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => simp [Problem455Finite.wordsUpTo,step,ih]

theorem wordPool : Primrec words := (wordsUpTo.comp Primrec.id Primrec.list_length)

theorem initialized [DecidableEq B] {e : A → B → B → Bool}
    (he : Primrec (fun x : A×(B×B) => e x.1 x.2.1 x.2.2))
    {d : A → List B} (hd : Primrec d) :
    Primrec fun a => initial (d a) (e a) := by
  apply Primrec.list_flatMap hd
  apply Primrec₂.mk
  apply Primrec.list_map
  · apply filter (hd.comp Primrec.fst)
    apply Primrec₂.mk
    apply Primrec.or.comp
    · have same : PrimrecPred (fun z : (A × B) × B => z.1.2 = z.2) :=
        (Primrec.eq (α := B)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
      classical
      exact same.decide
    · exact he.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  · exact (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem contains [DecidableEq B] {v : A → B} {xs : A → List B}
    (hv : Primrec v) (hx : Primrec xs) : Primrec fun a => decide (v a∈xs a) := by
  apply ((Primrec.nat_lt.comp (Primrec.list_idxOf.comp hv hx) (Primrec.list_length.comp hx)).decide).of_eq
  intro a; simp [List.idxOf_lt_length_iff]

theorem reachable {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {u v : A → W} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => walkB (e a) (u a) (v a) := by
  have piv := wordPool.comp hu
  have dom := Primrec.list_cons.comp hu (Primrec.list_cons.comp hv piv)
  exact (contains (hu.pair hv) (graphFold piv (initialized he dom))).of_eq (fun a => by
    rw [←walk_eq (e a) (u a) (v a)]
    apply Bool.eq_iff_iff.mpr
    simp only [walk,decide_eq_true_eq])
theorem anyB {l : A → List B} {p : A → B → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).any (p a) := by
  apply (Primrec.list_foldr hl (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
       (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem factor {u v : A → W} (hu : Primrec u) (hv : Primrec v) : Primrec fun a => factorB (u a) (v a) := by
  apply anyB (wordPool.comp hv)
  apply Primrec₂.mk
  apply anyB (wordPool.comp (hv.comp Primrec.fst))
  apply Primrec₂.mk
  exact (Primrec.eq.comp (hv.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
      (hu.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)).decide

theorem good {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {t u : A → W} (ht : Primrec t) (hu : Primrec u) :
    Primrec fun a => goodB (e a) (t a) (u a) := by
  apply anyB (wordPool.comp ht)
  apply Primrec₂.mk
  exact Primrec.and.comp
    (reachable (A := A × W) (e := fun p => e p.1) (he.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (ht.comp Primrec.fst) Primrec.snd)
    (factor (hu.comp Primrec.fst) Primrec.snd)

end P455GraphPrim

end

/- Begin Problem455MachineTable (from finite-semigroup-identity-bases). -/
section



namespace P455MachineTable
open P455MachineLocal P455PaddedTiles

structure TM (g q : Nat) where
  marker : Fin g
  blank : Fin g
  blank_ne : blank≠marker
  start : Fin q
  accept : Fin q
  distinct : start≠accept
  delta : Fin q→Fin g→Ins (Fin g) (Fin q)
  keeps : ∀ z a,(delta z a).symbol=marker ↔ a=marker
  leftSafe : ∀ z,(delta z marker).dir≠.left
  stationary : delta accept marker=⟨accept,marker,.stay⟩

abbrev C (g q : Nat) := Cell (Fin g) (Fin q)
def headIndex (p : Option (Fin q)) : Nat := match p with | none => 0 | some x => x.val+1

def enc (c : C g q) : Fin (g*(q+1)) :=
  ⟨g*headIndex c.head+c.sym.val,by
    have v := c.sym.isLt
    have z : headIndex c.head ≤ q := by cases hh : c.head with
      | none => simp [headIndex]
      | some s => simp [headIndex]; have := s.isLt; omega
    have m := Nat.mul_le_mul_left g z
    rw [Nat.mul_add,Nat.mul_one]; omega⟩

def dec (M : TM g q) (x : Fin (g*(q+1))) : C g q :=
  let h := x.val/g
  let symbol := x.val%g
  let head := if e : 0<h then some (⟨h-1,by
    have gr := M.marker.isLt
    have pos : 0<g := by omega
    have div := (Nat.div_lt_iff_lt_mul pos).mpr (calc x.val < g*(q+1) := x.isLt
                                                     _ = _ := Nat.mul_comm ..)
    dsimp [h] at *; omega⟩ : Fin q) else none
  ⟨⟨symbol,Nat.mod_lt _ (by have := M.marker.isLt; omega)⟩,head⟩

theorem dec_enc (M : TM g q) (c : C g q) : dec M (enc c)=c := by
  obtain ⟨s,h⟩ := c
  have gpos : 0<g := by have := s.isLt; omega
  cases h with
  | none => simp [dec,enc,headIndex,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt]
  | some p =>
    simp [dec,enc,headIndex,Nat.mul_add_div gpos,Nat.div_eq_of_lt s.isLt,Nat.mul_add_mod,Nat.mod_eq_of_lt s.isLt]

theorem enc_inj (M : TM g q) {a b : C g q} (e : enc a=enc b) : a=b := by
  simpa [dec_enc] using congrArg (dec M) e

def compile (M : TM g q) : MachineTable (g*(q+1)) where
  marker := fun v=>decide ((dec M v).sym=M.marker)
  initial := fun left=>if left then enc ⟨M.marker,some M.start⟩ else enc ⟨M.blank,none⟩
  accept := enc ⟨M.marker,some M.accept⟩
  distinct := by
    intro eq
    have h := congrArg Cell.head (enc_inj M eq)
    exact M.distinct (Option.some.inj h)
  next := fun l c r => (update M.delta (l.map (dec M)) (dec M c) (r.map (dec M))).map enc

structure Config (g q : Nat) where
  tape : Nat→Fin g
  pos : Nat
  state : Fin q

def init (M : TM g q) : Config g q := ⟨(fun i=>if i=0 then M.marker else M.blank),0,M.start⟩

def step (M : TM g q) (c : Config g q) : Config g q :=
  let ins := M.delta c.state (c.tape c.pos)
  ⟨writeAt c.tape c.pos ins.symbol,dest ins.dir c.pos,ins.state⟩

def run (M : TM g q) : Nat→Config g q
  | 0 => init M
  | t+1 => step M (run M t)

def row (M : TM g q) (t x : Nat) := enc (atCell (run M t).tape (run M t).pos (run M t).state x)

theorem marker_iff (M : TM g q) (t x : Nat) : (run M t).tape x=M.marker ↔ x=0 := by
  induction t with
  | zero => by_cases e : x=0 <;> simp [run,init,e,M.blank_ne]
  | succ t ih =>
    change writeAt _ _ _ x=M.marker ↔ x=0
    by_cases e : x=(run M t).pos
    · rw [writeAt,if_pos e,M.keeps,←e]; exact ih
    · simpa [writeAt,e] using ih

theorem head_bound (M : TM g q) (t : Nat) : (run M t).pos ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    change dest (_ : Ins (Fin g) (Fin q)).dir (run M t).pos≤t+1
    cases d : (M.delta (run M t).state ((run M t).tape (run M t).pos)).dir <;>
      simp [dest] <;> omega

theorem physical_safe {t w : Nat} (M : TM g q) (wide : t+1<w) :
    ¬ exits (M.delta (run M t).state ((run M t).tape (run M t).pos)).dir w (run M t).pos := by
  intro bad
  rcases bad with ⟨left,at0⟩|⟨_,edge⟩
  · rw [at0,(marker_iff M t 0).mpr rfl] at left
    exact M.leftSafe _ left
  · have := head_bound M t; omega

theorem left_dec (M : TM g q) (t x : Nat) :
    (leftAt (row M t) x).map (dec M)=leftOf (atCell (run M t).tape (run M t).pos (run M t).state) x := by
  by_cases e : x=0 <;> simp [leftAt,leftOf,e,row,dec_enc]

theorem right_dec (M : TM g q) (t x w : Nat) :
    (rightAt (row M t) w x).map (dec M)=rightOf (atCell (run M t).tape (run M t).pos (run M t).state) w x := by
  by_cases e : x+1=w <;> simp [rightAt,rightOf,e,row,dec_enc]

theorem local_value (M : TM g q) (t w x : Nat) (head : (run M t).pos<w)
    (safe : ¬exits (M.delta (run M t).state ((run M t).tape (run M t).pos)).dir w (run M t).pos)
    (hx : x<w) :
    (compile M).next (leftAt (row M t) x) (row M t x) (rightAt (row M t) w x)=some (row M (t+1) x) := by
  change (update M.delta _ (dec M (enc _)) _).map enc=_
  rw [left_dec,right_dec,dec_enc,local_step _ _ _ _ _ head safe _ hx]
  rfl

end P455MachineTable

end

/- Begin Problem455Retained (from finite-semigroup-identity-bases). -/
section




namespace P455Retained
open Problem455.Slots P455Witness P455Paths P455ContactLift

structure Expansion (v : W) (e : Nat → W) (kept : Nat → Prop) : Prop where
  literal : ∀ x ∈ v, kept x → e x = [x]
  gaps : ∀ g ∈ v, ¬ kept g → v.count g = 1 ∧ e g ≠ [] ∧ ∀ a ∈ e g, ¬ kept a

/-- Projecting onto any chosen retained labels commutes with expansion. -/
theorem Expansion.select_eq {v e kept} (exp : Expansion v e kept)
    (s keep : W) (sub : ∀ a ∈ s, a ∈ v) (hk : ∀ a ∈ keep, kept a) :
    select keep (s.flatMap e) = select keep s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := sub x (by simp)
    have rs := ih (fun a ha => sub a (by simp [ha]))
    change select keep (e x ++ xs.flatMap e) = select keep ([x] ++ xs)
    rw [select_append,select_append,rs]
    by_cases keep_x : kept x
    · rw [exp.literal x hx keep_x]
    · have gap := exp.gaps x hx keep_x
      rw [select_nil keep (e x) (fun a ha ab => gap.2.2 a ha (hk a ab))]
      have no : x ∉ keep := fun h => keep_x (hk x h)
      simp [select,no]

theorem Expansion.count_eq {v e kept} (exp : Expansion v e kept)
    (s : W) (sub : ∀ a ∈ s, a ∈ v) (x : Nat) (hx : kept x) :
    (s.flatMap e).count x = s.count x := by
  have h := congrArg (List.count x) (exp.select_eq s [x] sub (by simpa using hx))
  simpa [select] using h

theorem Expansion.small_cap {v e kept r} (exp : Expansion v e kept) (hr : 1 < r)
    (cap : P455Closure.Cap r (v.flatMap e)) : P455Closure.Cap r v := by
  intro x
  by_cases use : x ∈ v
  · by_cases k : kept x
    · rw [← exp.count_eq v (fun _ h => h) x k]; exact cap x
    · rw [(exp.gaps x use k).1]; omega
  · rw [List.count_eq_zero.mpr use]; omega

theorem contact_counts {r allow mark v x y c} (cap : P455Closure.Cap r v)
    (h : Holds r allow mark v (contact r x y c)) : v.count x = r ∧ v.count y = r := by
  cases c with
  | record tag rev =>
    cases rev
    · exact record_counts cap h
    · exact (record_counts cap h).symm
  | port phase rev => exact ⟨h.2.1,h.2.2.1⟩

theorem Expansion.contact {v e kept r allow mark x y} (exp : Expansion v e kept) (hr : 1 < r)
    (cap : P455Closure.Cap r (v.flatMap e)) (c : ContactChoice)
    (edge : Holds r allow mark v (P455Witness.contact r x y c)) :
    Holds r allow mark (v.flatMap e) (P455Witness.contact r x y c) := by
  obtain ⟨xc,yc⟩ := contact_counts (exp.small_cap hr cap) edge
  have used (a) (count : v.count a = r) : kept a := by
    apply Classical.byContradiction
    intro k
    have hm : a ∈ v := List.count_pos_iff.mp (by omega)
    have := (exp.gaps a hm k).1; omega
  have xx := used x xc
  have yy := used y yc
  have eq (a b) (ha : kept a) (hb : kept b) : select [a,b] (v.flatMap e) = select [a,b] v :=
    exp.select_eq v [a,b] (fun _ h => h) (by simpa using And.intro ha hb)
  have ord (pat : List Event) (inside : ∀ a ∈ pat, a.1 ∈ [x,y])
      (old : Holds r allow mark v (.order pat)) : Holds r allow mark (v.flatMap e) (.order pat) := by
    refine ⟨old.1, P455ContactReflection.select_sees [x,y] _ pat ?_⟩
    rw [eq x y xx yy]
    exact P455ContactReflection.sees_select _ _ _ inside old.2
  cases c with
  | record tag rev =>
    cases rev with
    | false =>
      obtain ⟨ne,len,tag,bit,hp⟩ := edge
      exact ⟨ne,len,tag,bit,(eq x y xx yy).trans hp⟩
    | true =>
      obtain ⟨ne,len,tag,bit,hp⟩ := edge
      exact ⟨ne,len,tag,bit,(eq y x yy xx).trans hp⟩
  | port port rev =>
    obtain ⟨ne,_,_,early,order,_⟩ := edge
    refine ⟨ne,(exp.count_eq _ (fun _ h => h) x xx).trans xc,
      (exp.count_eq _ (fun _ h => h) y yy).trans yc,?_,?_,True.intro⟩
    · rcases early with l|rr
      · exact .inl ⟨ord _ (by simp) l.1,True.intro⟩
      · exact .inr ⟨ord _ (by simp) rr.1,True.intro⟩
    · cases rev <;> exact ord _ (by simp) order

theorem Expansion.walk {v e kept r allow mark} (exp : Expansion v e kept) (hr : 1 < r)
    (cap : P455Closure.Cap r (v.flatMap e)) (s : Nat) (p : List Step)
    (walk : Walk r allow mark v s p) : Walk r allow mark (v.flatMap e) s p := by
  induction p generalizing s with
  | nil => exact True.intro
  | cons step ps ih => exact ⟨exp.contact hr cap step.2 walk.1, ih _ walk.2⟩

theorem Expansion.near {v e kept r allow mark} (exp : Expansion v e kept) (hr : 1 < r)
    (cap : P455Closure.Cap r (v.flatMap e)) {s t J : Nat} (near : Near r allow mark v s t J) :
    Near r allow mark (v.flatMap e) s t J := by
  obtain ⟨p,h,ep,le⟩ := near
  exact ⟨p,exp.walk hr cap s p h,ep,le⟩

/-- An occurrence in a small open slot contributes every letter of its
    expansion inside the corresponding literal open slot of the original.
    For an unretained variable the nonempty gap gives a genuine occupant. -/
theorem Expansion.in_original_slot {v e kept} (exp : Expansion v e kept) (x i y : Nat) (kx : kept x)
    (ho : occupies v x i y) (a : Nat) (ha : a ∈ e y) : occupies (v.flatMap e) x i a := by
  obtain ⟨j,hj⟩ := ho
  have hm : (x,i+1) ∈ events v := hj.mem (by simp)
  have bound : i+1 < v.count x := by simpa using (P455SlotOrigin.event_bounds (fun _ => 0) _ x _ hm).2
  obtain ⟨L,I,R,cut,idx,cons⟩ := P455SlotOrigin.slot_cut v x i bound
  have hy : y ∈ I := by
    apply (P455SlotOrigin.occupies_at_cut L I R x y cons).mp
    rw [←cut,idx]; exact ⟨j,hj⟩
  have hI : (I.flatMap e).count x = I.count x := exp.count_eq I (fun a h => by simp [cut,h]) x kx
  have fresh : x ∉ I.flatMap e := List.count_eq_zero.mp (hI.trans (List.count_eq_zero.mpr cons))
  have pref := exp.count_eq L (fun a h => by simp [cut,h]) x kx
  have ex := exp.literal x (by simp [cut]) kx
  have expanded : v.flatMap e =
      (L.flatMap e) ++ [x] ++ I.flatMap e ++ [x] ++ R.flatMap e := by
    simp [cut,ex,List.flatMap_append]
  rw [expanded,←idx,←pref]
  exact (P455SlotOrigin.occupies_at_cut _ _ _ _ _ fresh).mpr (List.mem_flatMap.mpr ⟨y,hy,ha⟩)

theorem Expansion.slot_guard {v e kept r} (exp : Expansion v e kept)
    (x i : Nat) (kx : kept x)
    (original : ∀ a, occupies (v.flatMap e) x i a → kept a ∧ (v.flatMap e).count a = r) :
    ∀ y, occupies v x i y → v.count y = r := by
  intro y ho
  obtain ⟨j,obs⟩ := ho
  have used : y ∈ v := stamped_mem_label _ _ (y,j) (obs.mem (by simp))
  by_cases ky : kept y
  · have mem : y ∈ e y := by rw [exp.literal y used ky]; simp
    have claim := (original y (exp.in_original_slot x i y kx ⟨j,obs⟩ y mem)).2
    exact (exp.count_eq v (fun _ h => h) y ky).symm.trans claim
  · have gap := exp.gaps y used ky
    obtain ⟨a,ha⟩ : ∃ a, a ∈ e y := by
      cases he : e y with
      | nil => exact (gap.2.1 he).elim
      | cons a rest => exact ⟨a,by simp⟩
    exact (gap.2.2 a ha (original a (exp.in_original_slot x i y kx ⟨j,obs⟩ a ha)).1).elim

/-- Derive the guard on the actual smaller rule from the retention of the
    original radius-J contact ball and the uniformity of its slot occupants. -/
theorem Expansion.guard {v e kept r allow mark seed J} (exp : Expansion v e kept)
    (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    (original : ∀ x, Near r allow mark (v.flatMap e) seed x J →
      kept x ∧ ∀ i, slotStart i → ∀ y, occupies (v.flatMap e) x i y →
        kept y ∧ (v.flatMap e).count y = r) :
    Guard r allow mark v seed J := by
  intro x near i hi
  obtain ⟨kx,slots⟩ := original x (exp.near hr cap near)
  exact exp.slot_guard x i kx (slots i hi)

end P455Retained

end

/- Begin Problem455SourceFamilies (from finite-semigroup-identity-bases). -/
section

/- Source interpretations of the designated slot and duplicate-neighbor
   certificates. Block distinctions require no repeated links to be read
   literally back in the source. The weaker name/count conclusions do not. -/
namespace P455SourceFamilies
open P455Witness P455Paths P455ContactLift P455PortReflection Problem455.Slots

def markNode (a : Node) : Marking := fun x y => x = a.owner ∧ y = a.mate
def picked (s : SlotCertificate) := if s.startAtMate then s.anchor.mate else s.anchor.owner
def sendDefect (d : Nat → Nat) : SlotDefect → SlotDefect
  | .deficient a => .deficient (d a)
  | .overflow xs => .overflow (xs.map d)
def sendSlot (d : Nat → Nat) (s : SlotCertificate) : SlotCertificate :=
  { s with anchor := sendNode d s.anchor, steps := relabel d s.steps, defect := sendDefect d s.defect }
def sendFunc (d : Nat → Nat) (f : FunctionalityCertificate) : FunctionalityCertificate :=
  { f with anchor := sendNode d f.anchor, b := sendNode d f.b, c := sendNode d f.c }

def Compressed (r : Nat) (v : W) := ∀ a b, ¬ Problem455Swap.Link r v a b

theorem compressed_separates {r v} (cmp : Compressed r v) {a b : Nat} (ne : a ≠ b) :
    ¬ Problem455Swap.SameBlock r v a b := by
  intro same
  have joined := same.2.2
  cases joined with
  | refl => exact ne rfl
  | extend _ adj => rcases adj with f|b <;> exact cmp _ _ (by assumption)

theorem remark_contact {r allow mark src w a b} (c : ContactChoice)
    (obs : V r allow mark w (contact r a b c)) : V r allow src w (contact r a b c) := by
  apply remark _ obs
  cases c with
  | record tag rev => cases rev <;> rfl
  | port phase rev => rfl

theorem remark_walk {r allow mark src w} (a : Nat) (p : List Step)
    (h : Walk r allow mark w a p) : Walk r allow src w a p := by
  induction p generalizing a with
  | nil => exact True.intro
  | cons pair p ih => exact ⟨remark_contact pair.2 h.1,ih pair.1 h.2⟩

theorem valid_slot {r allow mark w o i} (d : SlotDefect)
    (q : V r allow mark w (terminalSlot r o i d)) : slotStart i := by
  cases d with
  | deficient a => exact q.1.1
  | overflow xs =>
    cases xs with
    | nil => have h : ([] : List Nat).length = 5 := q.1; contradiction
    | cons a _ => exact q.2.2.1.1.2.1

theorem rebuild_terminal_in {r v u h x i} (d : Nat → Nat) (a : SlotDefect)
    (slot : slotStart i) (cmp : Compressed r u)
    (unique : ∀ {a y}, Supplies v h r y a → d a = y)
    (inside : ∀ y, occupies v x i y → v.count y = r → occupies u x i y ∧ u.count y = r)
    {allow mark} (lifted : P455TerminalTransfer.Lift v h x i r a) :
    Holds r allow mark u (terminalSlot r x i (sendDefect d a)) := by
  cases a with
  | deficient s => exact lifted.elim
  | overflow xs =>
    obtain ⟨f,len,nd,spec⟩ := lifted
    have eq (a : Nat) (inxs : a∈xs) : d a = f a :=
      unique ⟨(spec a inxs).2.2,(spec a inxs).2.1⟩
    have maps : xs.map d = xs.map f := List.map_congr_left eq
    have bs : (x :: xs.map d).Pairwise (fun a b => ¬ Problem455Swap.SameBlock r u a b) := by
      rw [maps]; exact nd.imp (fun ne => compressed_separates cmp ne)
    refine ⟨by simpa [P455Witness.Holds] using len,(P455TerminalTransfer.block_separation _).mpr bs,?_,True.intro⟩
    apply (allQ_iff _).mpr
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have sp := spec a ha
    have out := inside (f a) sp.1 sp.2.2
    exact eq a ha ▸ And.intro out.2 (And.intro slot out.1)

theorem rebuild_terminal {r v h x i} (d : Nat → Nat) (a : SlotDefect)
    (slot : slotStart i) (cmp : Compressed r v)
    (unique : ∀ {a y}, Supplies v h r y a → d a = y)
    {allow mark} (lifted : P455TerminalTransfer.Lift v h x i r a) :
    Holds r allow mark v (terminalSlot r x i (sendDefect d a)) :=
  rebuild_terminal_in d a slot cmp unique (fun _ o cnt => ⟨o,cnt⟩) lifted

def SlotResult (r : Nat) (allow : Tag → Prop) (v : W) (h : Nat → W) (seed : Nat)
    (s : SlotCertificate) : Prop :=
  let d := donor v h r
  let s' := sendSlot d s
  let m := markNode s'.anchor
  Holds r allow m v (markedNode s'.anchor s.bit) ∧
  Walk r allow m v seed s'.steps ∧
  P455TerminalTransfer.Lift v h (d (endpoint (picked s) s.steps)) s.terminalIndex r s.defect ∧
  (Compressed r v → Holds r allow m v (s'.query r))

theorem slot_source {r allow mark v h l k seed} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (s : SlotCertificate)
    (ok : V r allow mark (l ++ v.flatMap h ++ k) (s.query r))
    (start : Supplies v h r seed (picked s)) (guard : Guard r allow mark v seed 6) :
    SlotResult r allow v h seed s := by
  let d := donor v h r
  let m := markNode (sendNode d s.anchor)
  have seedEq : d (picked s) = seed := donor_eq hr (factor_cap cap) start
  have anch : V r allow mark (l ++ v.flatMap h ++ k) (markedNode s.anchor s.bit) := ok.1
  have ports := record_pair (marked_typed anch)
  have rolesU : UniformOn r v h d (roles s.anchor) := by
    intro u mem
    have links : Near r allow mark (l ++ v.flatMap h ++ k) (picked s) u 1 := by
      rcases (show u=s.anchor.owner ∨ u=s.anchor.mate by simpa [roles] using mem) with rfl|rfl
      · cases z : s.startAtMate <;> simp only [picked,z,Bool.false_eq_true,if_false,if_true]
        · exact near_self _ _
        · exact ports.2
      · cases z : s.startAtMate <;> simp only [picked,z,Bool.false_eq_true,if_false,if_true]
        · exact ports.1
        · exact near_self _ _
    exact (lift_near hr cap start guard (by decide : 1 ≤ 6) links).1
  have bit := reflect_markedNode hr cap s.anchor s.bit rolesU m (.inl ⟨rfl,rfl⟩) anch
  obtain ⟨len,outputWalk,terminal⟩ := slot_route s ok
  have walks := lift_walk hr cap start guard s.steps len outputWalk
  let endLabel := endpoint (picked s) s.steps
  have ext : Near r allow mark (l ++ v.flatMap h ++ k) (picked s) endLabel 6 :=
    ⟨s.steps,outputWalk,rfl,len⟩
  obtain ⟨en,towards⟩ := lift_near hr cap start guard (Nat.le_refl _) ext
  have slot := valid_slot s.defect terminal
  have g := guard (d endLabel) towards s.terminalIndex slot
  have lf := P455TerminalTransfer.terminal v h l k (d endLabel) endLabel s.terminalIndex r
    hr cap en.1 en.2 g s.defect terminal
  have sw : Walk r allow m v seed (relabel d s.steps) := remark_walk _ _ walks.1
  refine ⟨bit,sw,lf,?_⟩
  intro cmp
  have term : V r allow m v (terminalSlot r (d endLabel) s.terminalIndex (sendDefect d s.defect)) :=
    rebuild_terminal d s.defect slot cmp (fun hh => donor_eq hr (factor_cap cap) hh) lf
  have pickEq : picked (sendSlot d s) = d (picked s) := by
    cases z : s.startAtMate <;> simp [picked,sendSlot,sendNode,z]
  refine ⟨bit,by simpa [sendSlot,relabel,P455Witness.Holds] using len,?_,True.intro⟩
  apply (route_iff ..).mpr
  change Walk r allow m v (picked (sendSlot d s)) (relabel d s.steps) ∧
    V r allow m v (terminalSlot r (endpoint (picked (sendSlot d s)) (relabel d s.steps))
        s.terminalIndex (sendDefect d s.defect))
  rw [pickEq,endpoint_relabel]
  exact ⟨seedEq.symm ▸ sw,term⟩

def roleOf (b : Bool) (n : Node) := if b then n.mate else n.owner

def FuncResult (r : Nat) (allow : Tag → Prop) (ts : Tiles) (v : W) (h : Nat → W)
    (f : FunctionalityCertificate) : Prop :=
  let f' := sendFunc (donor v h r) f
  let m := markNode f'.anchor
  Holds r allow m v (markedNode f'.anchor f'.bit) ∧
  Holds r allow m v (neighbor ts f'.anchor f'.b f'.dir) ∧
  Holds r allow m v (neighbor ts f'.anchor f'.c f'.dir) ∧
  roleOf f'.distinguishMate f'.b ≠ roleOf f'.distinguishMate f'.c ∧
  (Compressed r v → Holds r allow m v (f'.query ts))

theorem functionality_source {r allow mark v h l k seed} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (ts : Tiles) (f : FunctionalityCertificate)
    (ok : V r allow mark (l ++ v.flatMap h ++ k) (f.query ts))
    (start : Supplies v h r seed f.anchor.owner) (guard : Guard r allow mark v seed 6) :
    FuncResult r allow ts v h f := by
  let d := donor v h r
  let m := markNode (sendNode d f.anchor)
  have supplies (n : Node) (use : n=f.anchor ∨ n=f.b ∨ n=f.c) : UniformOn r v h d (roles n) := by
    intro a ha
    have reach := P455CertificateReach.functionality_reach cap ts f ok use
      (show a=n.owner ∨ a=n.mate by simpa [roles] using ha)
    exact (lift_near hr cap start guard (by decide : 2 ≤ 6) reach).1
  have union (n : Node) (use : n=f.anchor ∨ n=f.b ∨ n=f.c) :
      UniformOn r v h d (roles f.anchor ++ roles n) := by
    intro a ha
    rcases List.mem_append.mp ha with h1|h2
    · exact supplies _ (.inl rfl) _ h1
    · exact supplies n use _ h2
  have bit := reflect_markedNode hr cap f.anchor f.bit (supplies _ (.inl rfl)) m (.inl ⟨rfl,rfl⟩) ok.1
  have b := neighbor_remark (dst := m) (reflect_neighbor hr cap ts f.anchor f.b f.dir (union _ (.inr (.inl rfl))) ok.2.1)
  have c := neighbor_remark (dst := m) (reflect_neighbor hr cap ts f.anchor f.c f.dir (union _ (.inr (.inr rfl))) ok.2.2.1)
  have rb (n : Node) : roleOf f.distinguishMate n ∈ roles n := by
    cases e : f.distinguishMate <;> simp [roleOf,roles,e]
  have sb := supplies f.b (.inr (.inl rfl)) _ (rb f.b)
  have sc := supplies f.c (.inr (.inr rfl)) _ (rb f.c)
  have neat : d (roleOf f.distinguishMate f.b) ≠ d (roleOf f.distinguishMate f.c) := by
    intro eq
    have same := Problem455SameDonor.sameDonor v h _ sb.1 (factor_cap cap) _ _ sb.2 (eq.symm ▸ sc.2)
    apply ok.2.2.2.1
    exact Problem455Swap.sameBlock_factor ⟨l,k,rfl⟩
      (fun a => by rw [Problem455BlockBridge.occ_count]; exact cap a) same
  have mapped (n : Node) : roleOf f.distinguishMate (sendNode d n) = d (roleOf f.distinguishMate n) := by
    cases f.distinguishMate <;> rfl
  have neq : roleOf f.distinguishMate (sendNode d f.b) ≠ roleOf f.distinguishMate (sendNode d f.c) := by
    simpa only [mapped] using neat
  exact ⟨bit,b,c,neq,fun cmp => ⟨bit,b,c,compressed_separates cmp neq,True.intro⟩⟩

end P455SourceFamilies

end

/- Begin Problem455EdgeSource (from finite-semigroup-identity-bases). -/
section



namespace P455EdgeSource
open P455Witness P455Paths P455CertificateReach P455PortReflection P455ContactReflection
open P455ContactLift

def sendEdge (d : Nat → Nat) (e : EdgeCertificate) : EdgeCertificate :=
  ⟨sendNode d e.a, sendNode d e.b, sendNode d e.right, sendNode d e.left,
    sendNode d e.down, sendNode d e.up, sendNode d e.diagonal⟩

def endpointMarks (d : Nat → Nat) (e : EdgeCertificate) (s t : Nat) : Prop :=
  (s = d e.a.owner ∧ t = d e.a.mate) ∨ (s = d e.b.owner ∧ t = d e.b.mate)

theorem when_true {r allow mark w b q} (f : b = true → Holds r allow mark w q) :
    Holds r allow mark w (flagQ b q) := by
  cases b
  · exact True.intro
  · exact f rfl

theorem read_guard {r allow mark w b q} (hb : b = true)
    (f : Holds r allow mark w (flagQ b q)) : Holds r allow mark w q := by simpa [flagQ,hb] using f

/-- Retain one real four-role port between the endpoints. This also supplies
    the injectivity needed for the final first-owner comparison. -/
theorem endpoint_port {r allow mark w} (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark w (e.query ts)) :
    ∃ p, Holds r allow mark w (orientedPort p e.a e.b) ∨
         Holds r allow mark w (orientedPort p e.b e.a) := by
  have lc := ok.2.2.1
  have succ := ok.2.2.2.1
  unfold chosenSuccessor at succ
  dsimp only at succ
  split at succ
  next ret => exact ⟨4,succ.2.1⟩
  next noReturn =>
    have eq := succ.1
    cases row : endOfRow ts e.a with
    | true =>
      have down : ts.bottom e.a.tag = false := by simpa [row] using noReturn
      have target : e.down = e.b := by simpa [row,P455Witness.Holds] using eq
      have ok := read_guard (by simp [down]) lc.2.2.1
      exact ⟨_,.inl (target ▸ ok.2)⟩
    | false =>
      cases odd : ts.oddRow e.a.tag with
      | true =>
        have left : ts.left e.a.tag = false := by simpa [endOfRow,odd] using row
        have target : e.left = e.b := by simpa [row,odd,P455Witness.Holds] using eq
        have ok := read_guard (by simp [left]) lc.2.1
        exact ⟨_,.inr (target ▸ ok.2.1)⟩
      | false =>
        have right : ts.right e.a.tag = false := by simpa [endOfRow,odd] using row
        have target : e.right = e.b := by simpa [row,odd,P455Witness.Holds] using eq
        have ok := read_guard (by simp [right]) lc.1
        exact ⟨_,.inl (target ▸ ok.2.1)⟩

theorem edge_source {r allow mark v h l k d} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (ts : Tiles) (e : EdgeCertificate)
    (supply : ∀ n, Active ts e n → UniformOn r v h d (roles n))
    (ok : Holds r allow mark (l ++ v.flatMap h ++ k) (e.query ts)) :
    Holds r allow (endpointMarks d e) v ((sendEdge d e).query ts) := by
  have both {n m} (an : Active ts e n) (am : Active ts e m) :
      UniformOn r v h d (roles n ++ roles m) := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact supply n an y h
    · exact supply m am y h
  have localRight (rr : ts.right e.a.tag = false) :=
    read_guard (by simp [rr]) ok.2.2.1.1
  have localLeft (ll : ts.left e.a.tag = false) :=
    read_guard (by simp [ll]) ok.2.2.1.2.1
  have localDown (dd : ts.bottom e.a.tag = false) :=
    read_guard (by simp [dd]) ok.2.2.1.2.2.1
  have localUp (uu : ts.top e.a.tag = false) :=
    read_guard (by simp [uu]) ok.2.2.1.2.2.2.1
  have localSq (rr : ts.right e.a.tag = false) (dd : ts.bottom e.a.tag = false) :=
    read_guard (by simp [rr,dd]) ok.2.2.1.2.2.2.2.1
  have hs : Holds r allow (endpointMarks d e) v (localCert ts (sendEdge d e)) := by
    refine ⟨when_true (fun b => ?_),when_true (fun b => ?_),when_true (fun b => ?_),
            when_true (fun b => ?_),when_true (fun b => ?_),True.intro⟩
    · have rr : ts.right e.a.tag = false := by simpa [sendEdge,sendNode] using b
      exact reflect_rightward hr cap ts _ _ (both .anchor (.right rr)) (localRight rr)
    · have ll : ts.left e.a.tag = false := by simpa [sendEdge,sendNode] using b
      exact reflect_rightward hr cap ts _ _ (both (.left ll) .anchor) (localLeft ll)
    · have dd : ts.bottom e.a.tag = false := by simpa [sendEdge,sendNode] using b
      exact reflect_downward hr cap ts _ _ (both .anchor (.down dd)) (localDown dd)
    · have uu : ts.top e.a.tag = false := by simpa [sendEdge,sendNode] using b
      exact reflect_downward hr cap ts _ _ (both (.up uu) .anchor) (localUp uu)
    · obtain ⟨rr,dd⟩ : ts.right e.a.tag = false ∧ ts.bottom e.a.tag = false := by
        simpa [sendEdge,sendNode] using b
      exact ⟨reflect_downward hr cap ts _ _ (both (.right rr) (.diagonal rr dd)) (localSq rr dd).1,
             reflect_rightward hr cap ts _ _ (both (.down dd) (.diagonal rr dd)) (localSq rr dd).2⟩
  have aBit := reflect_markedNode hr cap e.a true (supply _ .anchor) (endpointMarks d e)
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) ok.1
  have bBit := reflect_markedNode hr cap e.b false (supply _ .successor) (endpointMarks d e)
    (Or.inl (Or.inr ⟨rfl,rfl⟩)) ok.2.1
  refine ⟨aBit,bBit,hs,?_,True.intro⟩
  have rel (pat) (mem : ∀ u ∈ pat, u.1 ∈ roles e.a ++ roles e.b) (ord :
      Holds r allow mark (l ++ v.flatMap h ++ k) (.order pat)) :
      Holds r allow mark v (.order (pat.map (eventMap d))) := by
    obtain ⟨p,forward|back⟩ := endpoint_port ts e ok
    · exact port_owner_order hr cap _ _ p (both .anchor .successor) forward pat mem ord
    · exact port_owner_order hr cap _ _ p (both .successor .anchor) back pat
        (fun u hu => by have := mem u hu; simpa [or_comm] using this) ord
  have suc := ok.2.2.2.1
  unfold chosenSuccessor at suc ⊢
  dsimp only [sendEdge,sendNode] at suc ⊢
  change Holds r allow _ v (if endOfRow ts e.a && ts.bottom e.a.tag then _ else _) 
  split at suc
  next ret =>
    rw [if_pos ret]
    have ord := rel [(e.b.owner,0),(e.a.owner,0)] (by simp [roles]) suc.2.2.1
    refine ⟨suc.1,?_,ord,True.intro⟩
    rcases suc.2.1 with f|b
    · exact .inl (reflect_port hr cap _ _ _ (both .anchor .successor) f)
    · exact .inr (reflect_port hr cap _ _ _ (both .successor .anchor) b)
  next noReturn =>
    rw [if_neg noReturn]
    have ord := rel [(e.a.owner,0),(e.b.owner,0)] (by simp [roles]) suc.2
    refine ⟨?_,ord⟩
    change (if endOfRow ts e.a then sendNode d e.down else
      if ts.oddRow e.a.tag then sendNode d e.left else sendNode d e.right) = sendNode d e.b
    have eq := suc.1
    cases row : endOfRow ts e.a <;> cases parity : ts.oddRow e.a.tag <;>
      simp only [row,parity,Bool.false_eq_true,if_false,if_true] at eq ⊢ <;>
      exact congrArg (sendNode d) eq

/-- A guarded source seed on the owner of either marked endpoint supplies
    every active record used above. No map of the tester alphabet is assumed. -/
theorem edge_source_of_seed {r allow mark v h l k seed J} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark (l ++ v.flatMap h ++ k) (e.query ts))
    (startAtSecond : Bool)
    (start : Supplies v h r seed (if startAtSecond then e.b.owner else e.a.owner))
    (guard : Guard r allow mark v seed J) (budget : 4 ≤ J) :
    Holds r allow (endpointMarks (donor v h r) e) v ((sendEdge (donor v h r) e).query ts) := by
  apply edge_source hr cap ts e _ ok
  intro n active y hy
  have role : y = n.owner ∨ y = n.mate := by simpa [roles] using hy
  obtain ⟨a,b⟩ := edge_reach cap ts e ok active role
  have near : Near r allow mark (l ++ v.flatMap h ++ k)
      (if startAtSecond then e.b.owner else e.a.owner) y 4 := by cases startAtSecond <;> assumption
  exact (lift_near hr cap start guard budget near).1

/-- Starting at a mate rather than an owner costs one record contact.
    Only a donor for this one chosen occurrence label is needed. -/
theorem edge_source_from_role {r allow mark v h l k seed J} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (ts : Tiles) (e : EdgeCertificate)
    (ok : Holds r allow mark (l ++ v.flatMap h ++ k) (e.query ts))
    (atSecond atMate : Bool)
    (start : let a := if atSecond then e.b else e.a
             Supplies v h r seed (if atMate then a.mate else a.owner))
    (guard : Guard r allow mark v seed J) (budget : (if atMate then 5 else 4) ≤ J) :
    Holds r allow (endpointMarks (donor v h r) e) v ((sendEdge (donor v h r) e).query ts) := by
  cases atMate with
  | false =>
    cases atSecond
    · exact edge_source_of_seed hr cap ts e ok false start guard budget
    · exact edge_source_of_seed hr cap ts e ok true start guard budget
  | true =>
    apply edge_source hr cap ts e _ ok
    intro n active y hy
    have role : y = n.owner ∨ y = n.mate := by simpa [roles] using hy
    obtain ⟨a,b⟩ := edge_reach cap ts e ok active role
    cases atSecond
    · have step := (record_pair (marked_typed ok.1)).2
      exact (lift_near hr cap start guard budget (near_trans step a)).1
    · have step := (record_pair (marked_typed ok.2.1)).2
      exact (lift_near hr cap start guard budget (near_trans step b)).1

end P455EdgeSource

end

/- Begin Problem455RealizerClass (from finite-semigroup-identity-bases). -/
section
namespace P455ClassPrim
open P455EffectiveQ P455GraphPrim

variable {A : Type} [Primcodable A]
abbrev Raw := Option W

theorem live {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {T : A → W} {z : A → Raw} (ht : Primrec T) (hz : Primrec z) :
    Primrec fun a => liveB (e a) (T a) (z a) := by
  let h (a : A) (w : W) := goodB (e a) (T a) w
  have recProof : Primrec₂ h :=
    Primrec₂.mk (good (A := A × W) (e := fun q => e q.1)
      (he.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (ht.comp Primrec.fst) Primrec.snd)
  exact (Primrec.option_casesOn hz (Primrec.const false) recProof).of_eq
    (fun a => by cases z a <;> rfl)

theorem pairedRec {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {T : A → W} {x y : A → Raw} (ht : Primrec T) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => paired (e a) (T a) (x a) (y a) := by
  let inside (a : A) (u v : W) := goodB (e a) (T a) u && goodB (e a) (T a) v && walkB (e a) u v
  have ep : Primrec (fun p : ((A×W)×W)×(W×W) => e p.1.1.1 p.2.1 p.2.2) :=
    he.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have rr : Primrec (fun p : (A×W)×W => inside p.1.1 p.1.2 p.2) :=
    Primrec.and.comp (Primrec.and.comp
      (good (A := (A×W)×W) (e := fun p => e p.1.1) ep (ht.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      (good (A := (A×W)×W) (e := fun p => e p.1.1) ep (ht.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (reachable (A := (A×W)×W) (e := fun p => e p.1.1) ep (Primrec.snd.comp Primrec.fst) Primrec.snd)
  let tail (a : A) (u : W) : Bool := Option.casesOn (y a) false (inside a u)
  have tr : Primrec₂ tail := Primrec₂.mk
    (Primrec.option_casesOn (hy.comp Primrec.fst) (Primrec.const false) rr.to₂)
  exact (Primrec.option_casesOn hx (Primrec.const false) tr).of_eq
    (fun a => by cases x a <;> cases h : y a <;> simp [tail,inside,h,paired])

theorem relation {e : A → W → W → Bool} (he : Primrec (fun x : A×(W×W) => e x.1 x.2.1 x.2.2))
    {T : A → W} {x y : A → Raw} (ht : Primrec T) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => relB (e a) (T a) (x a) (y a) :=
  Primrec.or.comp (Primrec.and.comp (Primrec.not.comp (live he ht hx)) (Primrec.not.comp (live he ht hy)))
    (pairedRec he ht hx hy)
end P455ClassPrim

end

/- Begin Problem455RealizerFrameOps (from finite-semigroup-identity-bases). -/
section
namespace P455FramePrim
open P455Closure P455EffectiveQ P455GraphPrim

abbrev Tag := List Bool
abbrev Marks := List (Nat×Nat)
abbrev PairList := List (List Nat×Bool)
abbrev FrameData := Nat × W × W × Nat × Tag × PairList × W × W × W

def packing : Frame Nat ≃ FrameData where
  toFun f := (f.pHead,f.pTail,f.qInit,f.qLast,f.tag,f.middle,f.beforeMutable,f.beforeFinalP,f.beforeFinalQ)
  invFun d := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1,
    d.2.2.2.2.2.2.2.1,d.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance framePrimcodable : Primcodable (Frame Nat) := Primcodable.ofEquiv _ packing

theorem pack : Primrec packing := Primrec.of_equiv
theorem unpack : Primrec packing.symm := Primrec.of_equiv_symm

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem allB {l : A → List B} {p : A → B → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).all (p a) := by
  apply (Primrec.not.comp (anyB hl (Primrec.not.comp₂ hp))).of_eq
  intro a; simp only [List.not_any_eq_all_not,Bool.not_not]

theorem countN {z : A → Nat} {l : A → W} (hz : Primrec z) (hl : Primrec l) :
    Primrec fun a => (l a).count (z a) := by
  apply (Primrec.list_length.comp (P455GraphPrim.filter hl
    ((Primrec.beq.comp Primrec.snd (hz.comp Primrec.fst)).to₂))).of_eq
  intro a
  simp [List.count_eq_countP,List.countP_eq_length_filter,BEq.comm]

theorem nodup {l : A → W} (hl : Primrec l) : Primrec fun a => decide (l a).Nodup := by
  apply (allB hl ((Primrec.eq.comp (countN Primrec.snd (hl.comp Primrec.fst)) (.const 1)).decide.to₂)).of_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq,List.nodup_iff_count_eq_one]

theorem singleton {v : A → B} (hv : Primrec v) : Primrec fun a => [v a] := Primrec.list_cons.comp hv (.const [])

theorem pairs : Primrec phasePair :=
  Primrec.list_cons.comp Primrec.id (singleton Primrec.not)

theorem phases : Primrec fixedPhases :=
  Primrec.list_append.comp (Primrec.list_append.comp (.const _) (Primrec.list_flatMap Primrec.id (pairs.comp₂ .right))) (.const _)

theorem pHead : Primrec (@Frame.pHead Nat) := (Primrec.fst.comp pack)
theorem pTail : Primrec (@Frame.pTail Nat) := (Primrec.fst.comp (Primrec.snd.comp pack))
theorem qInit : Primrec (@Frame.qInit Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pack)))
theorem qLast : Primrec (@Frame.qLast Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack))))
theorem tag : Primrec (@Frame.tag Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack)))))
theorem middle : Primrec (@Frame.middle Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack))))))
theorem beforeMutable : Primrec (@Frame.beforeMutable Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack)))))))
theorem beforeFinalP : Primrec (@Frame.beforeFinalP Nat) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack))))))))
theorem beforeFinalQ : Primrec (@Frame.beforeFinalQ Nat) := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp pack))))))))

theorem p : Primrec (@Frame.p Nat) := Primrec.list_cons.comp pHead pTail
theorem q : Primrec (@Frame.q Nat) := Primrec.list_append.comp qInit (singleton qLast)
theorem early : Primrec (@Frame.early Nat) :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp p p) q) p) q) q
theorem mid : Primrec (@Frame.mid Nat) := Primrec.list_flatMap middle <| Primrec₂.mk <|
  Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (.const true))
       (q.comp Primrec.fst) (p.comp Primrec.fst))

theorem pairCore : Primrec₂ (@Frame.pair Nat) := Primrec₂.mk <|
  Primrec.ite (Primrec.eq.comp Primrec.snd (.const true))
    (Primrec.list_append.comp (q.comp Primrec.fst) (p.comp Primrec.fst))
    (Primrec.list_append.comp (p.comp Primrec.fst) (q.comp Primrec.fst))
theorem core : Primrec₂ (@Frame.core Nat) := Primrec₂.mk <|
  (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (early.comp Primrec.fst) (mid.comp Primrec.fst)) (beforeMutable.comp Primrec.fst)) (pairCore.comp Primrec.fst Primrec.snd)) (beforeFinalP.comp Primrec.fst)) (p.comp Primrec.fst)) (beforeFinalQ.comp Primrec.fst)) (q.comp Primrec.fst))

end P455FramePrim

end

/- Begin Problem455MachineTrace (from finite-semigroup-identity-bases). -/
section



namespace P455MachineTable
open P455MachineLocal P455PaddedTiles

theorem left_agree {u v : Nat→Fin n} {w x : Nat} (hx : x<w) (eq : ∀ j,j<w→u j=v j) :
    leftAt u x=leftAt v x := by
  by_cases e : x=0 <;> simp [leftAt,e,eq (x-1) (by omega)]

theorem right_agree {u v : Nat→Fin n} {w x : Nat} (hx : x<w) (eq : ∀ j,j<w→u j=v j) :
    rightAt u w x=rightAt v w x := by
  by_cases e : x+1=w
  · simp [rightAt,e]
  · simp [rightAt,e,eq _ (by omega : x+1<w)]

theorem next_inside {d : Direction} {p w : Nat} (hp : p<w) (safe : ¬exits d w p) : dest d p<w := by
  cases d <;> simp [exits,dest] at * <;> omega

theorem agrees (M : TM g q) {w s : Nat} (T : AcceptingTrace (compile M) w s) :
    ∀ t,t≤s → (run M t).pos<w ∧ ∀ x,x<w → T.rows t x=row M t x := by
  intro t; induction t with
  | zero =>
    intro _
    refine ⟨T.positive,?_⟩
    intro x hx
    rw [T.start x hx]
    by_cases e : x=0 <;> simp [compile,row,run,init,atCell,e]
  | succ t ih =>
    intro st
    obtain ⟨hp,eq⟩ := ih (by omega)
    have moves (x : Nat) (hx : x<w) :=
      T.steps t (by omega) x hx
    have atStep (x : Nat) (hx : x<w) :
        (compile M).next (leftAt (row M t) x) (row M t x) (rightAt (row M t) w x)=some (T.rows (t+1) x) := by
      simpa only [left_agree hx eq,right_agree hx eq,eq x hx] using moves x hx
    let p := (run M t).pos
    let z := (run M t).state
    let tape := (run M t).tape
    have safe : ¬exits (M.delta z (tape p)).dir w p := by
      intro bad
      have e := (defined_at_head M.delta tape w p z hp).mpr bad
      have observed := atStep p hp
      change (update M.delta _ (dec M (enc _)) _).map enc=_ at observed
      rw [left_dec,right_dec,dec_enc] at observed
      change (update M.delta (leftOf (atCell tape p z) p) (atCell tape p z p) (rightOf (atCell tape p z) w p)).map enc=_ at observed
      rw [e] at observed
      contradiction
    refine ⟨next_inside hp safe,?_⟩
    intro x hx
    exact Option.some.inj ((atStep x hx).symm.trans (local_value M t w x hp safe hx))

def Genuine (M : TM g q) (t : Nat) := (run M t).pos=0 ∧ (run M t).state=M.accept

theorem genuine_of_trace (M : TM g q) {w s : Nat} (T : AcceptingTrace (compile M) w s) : Genuine M s := by
  have eq := ((agrees M T s (by omega)).2 0 T.positive).symm.trans T.accept
  have old := enc_inj M eq
  change atCell (run M s).tape (run M s).pos (run M s).state 0=⟨M.marker,some M.accept⟩ at old
  have head := congrArg Cell.head old
  by_cases e : (run M s).pos=0
  · exact ⟨e,by simpa [atCell,e] using head⟩
  · simp [atCell,Ne.symm e] at head

theorem fixed_accept (M : TM g q) {s : Nat} (accepts : Genuine M s) : run M (s+1)=run M s := by
  have fixedCfg (c : Config g q) (at0 : c.pos=0) (state : c.state=M.accept) (eq0 : c.tape 0=M.marker) :
      step M c=c := by
    cases c with
    | mk tape pos st =>
      change pos=0 at at0; change st=M.accept at state
      subst pos; subst st
      change tape 0=M.marker at eq0
      have fixed : writeAt tape 0 M.marker=tape := by funext x; by_cases e : x=0 <;> simp [writeAt,e,eq0]
      simp [step,eq0,M.stationary,dest,fixed]
  exact fixedCfg (run M s) accepts.1 accepts.2 ((marker_iff M s 0).mpr rfl)

theorem same_value (M : TM g q) {s : Nat} (genuine : Genuine M s) (x : Nat) :
    row M (s+1) x=row M s x := by unfold row; rw [fixed_accept M genuine]

/-- Every accepting trace of a compiled machine supplies its own full-row
stutter, including the unwritten cells and both strip boundaries. -/
theorem trace_stutters (M : TM g q) {w s : Nat} (T : AcceptingTrace (compile M) w s) :
    ∀ x,x<w → (compile M).next (leftAt (T.rows s) x) (T.rows s x) (rightAt (T.rows s) w x)=some (T.rows s x) := by
  have ⟨hp,eq⟩ := agrees M T s (by omega)
  have g := genuine_of_trace M T
  have safe : ¬exits (M.delta (run M s).state ((run M s).tape (run M s).pos)).dir w (run M s).pos := by
    simp [g.1,g.2,(marker_iff M s 0).mpr rfl,M.stationary,exits]
  intro x hx
  rw [left_agree hx eq,right_agree hx eq,eq x hx,local_value M s w x hp safe hx,same_value M g]

theorem trace_of_genuine (M : TM g q) {s : Nat} (g : Genuine M s) : Nonempty (AcceptingTrace (compile M) (s+2) s) := by
  refine ⟨⟨by omega,row M,?_,?_,?_,?_⟩⟩
  · intro x _; by_cases e : x=0 <;> simp [row,run,init,atCell,compile,e]
  · intro y _ x _; simp only [compile,row,dec_enc,atCell]
    by_cases e : x=0
    · simp [e,(marker_iff M y 0).mpr rfl]
    · have f : (run M y).tape x ≠ M.marker := fun h=>e ((marker_iff M y x).mp h)
      simp [e,f]
  · intro y hy x hx; exact local_value M _ _ _ (by have := head_bound M y; omega) (physical_safe M (by omega)) hx
  · simp [row,compile,atCell,g.1,g.2,(marker_iff M s 0).mpr rfl]

theorem trace_iff (M : TM g q) : (∃ t,Genuine M t) ↔ ∃ w s, Nonempty (AcceptingTrace (compile M) w s) := by
  constructor
  · rintro ⟨s,g⟩; exact ⟨_,s,trace_of_genuine M g⟩
  · rintro ⟨w,s,⟨T⟩⟩; exact ⟨s,genuine_of_trace M T⟩

theorem rectangles_iff (M : TM g q) : (∃ t,Genuine M t) ↔
    ∃ w, ∀ k, ∃ h, 1<h ∧ k<2*(w*h) ∧ Nonempty (Rectangle (compile M) w h) :=
  (trace_iff M).trans (trace_iff_rectangles (fun T => trace_stutters M T))

end P455MachineTable

end

/- Begin Problem455OriginalWalk (from finite-semigroup-identity-bases). -/
section

/- End-to-end transport of a designated marked-word path to its original
   word after expanding the small rule's gaps. Both valuations may use the
   same Nat name for unrelated alphabet entries. Only e expands the rule;
   h supplies the actual tester representatives. -/
namespace P455OriginalWalk
open Problem455.Slots P455Witness P455Paths P455ContactLift P455Retained

def OriginalGuard (r : Nat) (allow : Tag → Prop) (mark : Marking) (u : W)
    (kept : Nat → Prop) (seed J : Nat) : Prop :=
  ∀ x, Near r allow mark u seed x J →
    kept x ∧ ∀ i, slotStart i → ∀ y, occupies u x i y → kept y ∧ u.count y = r

/-- Every output step of the recorded list is read in the original once its
    reached labels are replaced by their unique donors. No injectivity of the
    entire reached-label map is asserted. -/
theorem lift_walk {v e kept r allow mark seed J h l k s}
    (exp : Expansion v e kept) (hr : 1 < r) (capU : P455Closure.Cap r (v.flatMap e))
    (original : OriginalGuard r allow mark (v.flatMap e) kept seed J)
    (capZ : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (start : Supplies v h r seed s)
    (p : List Step) (len : p.length ≤ J)
    (walk : Walk r allow mark (l ++ v.flatMap h ++ k) s p) :
    let d := donor v h r
    let y := d (endpoint s p)
    Walk r allow mark (v.flatMap e) seed (relabel d p) ∧
      endpoint seed (relabel d p) = y ∧ (relabel d p).length = p.length ∧ kept y ∧
      Supplies v h r y (endpoint s p) ∧ Supplies (v.flatMap e) h r y (endpoint s p) := by
  let d := donor v h r
  have pos : 0 < r := by omega
  have eq : d s = seed := donor_eq pos (factor_cap capZ) start
  obtain ⟨small,supply⟩ := P455ContactLift.lift_walk pos capZ start (exp.guard hr capU original) p len walk
  have large := exp.walk hr capU seed _ small
  have ep : endpoint seed (relabel d p) = d (endpoint s p) := by rw [← eq,endpoint_relabel]
  have lp : (relabel d p).length = p.length := by simp [relabel]
  have reach : Near r allow mark (v.flatMap e) seed (d (endpoint s p)) J :=
    ⟨relabel d p,large,ep,lp ▸ len⟩
  have ky := (original _ reach).1
  exact ⟨large,ep,lp,ky,supply,(exp.count_eq v (fun _ h => h) _ ky).trans supply.1,supply.2⟩

theorem lift_near {v e kept r allow mark seed J h l k s a n}
    (exp : Expansion v e kept) (hr : 1 < r) (capU : P455Closure.Cap r (v.flatMap e))
    (original : OriginalGuard r allow mark (v.flatMap e) kept seed J)
    (capZ : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (start : Supplies v h r seed s)
    (bound : n ≤ J) (near : Near r allow mark (l ++ v.flatMap h ++ k) s a n) :
    let y := donor v h r a
    Near r allow mark (v.flatMap e) seed y n ∧ kept y ∧
      Supplies v h r y a ∧ Supplies (v.flatMap e) h r y a := by
  obtain ⟨p,walk,ea,len⟩ := near
  obtain ⟨w,ep,lp,kp,small,full⟩ := lift_walk exp hr capU original capZ start p (Nat.le_trans len bound) walk
  rw [ea] at ep kp small full
  exact ⟨⟨_,w,ep,lp ▸ len⟩,kp,small,full⟩

end P455OriginalWalk

end

/- Begin Problem455OriginalEdges (from finite-semigroup-identity-bases). -/
section




namespace P455OriginalEdges
open Problem455.Slots P455Witness P455Paths P455Retained P455PortReflection

section
variable {r : Nat} {v : W} {e : Nat → W} {kept : Nat → Prop}
    {allow : Tag → Prop} {mark : Marking}

theorem kept_roles (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {a : Node} (recProof : Holds r allow mark v (typedNode a)) : ∀ x ∈ roles a, kept x := by
  obtain ⟨cnt,cn'⟩ := record_counts (exp.small_cap hr cap) recProof
  intro x hx
  have ct : v.count x = r := by
    rcases (show x = a.owner ∨ x = a.mate by simpa [roles] using hx) with eq|eq
    · exact eq ▸ cnt
    · exact eq ▸ cn'
  apply Classical.byContradiction
  intro gap
  have := (exp.gaps x (List.count_pos_iff.mp (by omega)) gap).1
  omega

theorem expand_markedNode (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {a : Node} {bit : Bool} (recProof : Holds r allow mark v (markedNode a bit)) :
    Holds r allow mark (v.flatMap e) (markedNode a bit) := by
  have eq := exp.select_eq v (roles a) (fun _ h => h) (kept_roles exp hr cap (marked_typed recProof))
  exact ⟨recProof.1,recProof.2.1,recProof.2.2.1,recProof.2.2.2.1,eq.trans recProof.2.2.2.2⟩

theorem expand_typedNode (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {a : Node} (recProof : Holds r allow mark v (typedNode a)) : Holds r allow mark (v.flatMap e) (typedNode a) :=
  exp.contact hr cap (.record a.tag false) recProof

theorem expand_order (exp : Expansion v e kept) {p : List Event}
    (labels : ∀ ev ∈ p, kept ev.1) (ord : Holds r allow mark v (.order p)) :
    Holds r allow mark (v.flatMap e) (.order p) := by
  let ks := p.map Prod.fst
  have all : ∀ a ∈ ks, kept a := by
    intro a h
    obtain ⟨ev,he,rfl⟩ := List.mem_map.mp h
    exact labels ev he
  refine ⟨ord.1,P455ContactReflection.select_sees ks _ p ?_⟩
  rw [exp.select_eq v ks (fun _ h => h) all]
  exact P455ContactReflection.sees_select ks _ p (fun ev he => List.mem_map_of_mem he) ord.2

theorem expand_earlier (exp : Expansion v e kept) {a i b j}
    (ha : kept a) (hb : kept b) (ord : Holds r allow mark v (earlier a i b j)) :
    Holds r allow mark (v.flatMap e) (earlier a i b j) :=
  expand_order exp (by simp [ha,hb]) ord

theorem expand_port (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {p : Nat} {a b : Node} (port : Holds r allow mark v (orientedPort p a b)) :
    Holds r allow mark (v.flatMap e) (orientedPort p a b) := by
  obtain ⟨ra,rb,early,order,_⟩ := port
  have ka := kept_roles exp hr cap ra
  have kb := kept_roles exp hr cap rb
  have earl {xs ys : W} (kx : ∀ a ∈ xs, kept a) (ky : ∀ a ∈ ys, kept a)
      (obs : Holds r allow mark v (earlyBefore xs ys)) :
      Holds r allow mark (v.flatMap e) (earlyBefore xs ys) := by
    apply (earlyBefore_iff _ _).mpr
    exact fun a ha b hb => expand_earlier exp (kx a ha) (ky b hb) ((earlyBefore_iff _ _).mp obs a ha b hb)
  refine ⟨expand_typedNode exp hr cap ra,expand_typedNode exp hr cap rb,?_,?_,True.intro⟩
  · exact early.elim (fun h => Or.inl (earl ka kb h)) (fun h => Or.inr (earl kb ka h))
  · have ka' : kept a.owner ∧ kept a.mate := by simpa [roles] using ka
    have kb' : kept b.owner ∧ kept b.mate := by simpa [roles] using kb
    exact expand_order exp (by simp [ka'.1,ka'.2,kb'.1,kb'.2]) order

theorem expand_right (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {ts : Tiles} {a b : Node} (q : Holds r allow mark v (rightward ts a b)) :
    Holds r allow mark (v.flatMap e) (rightward ts a b) := by
  have p := q.2.1
  exact ⟨q.1,expand_port exp hr cap p,expand_earlier exp (kept_roles exp hr cap p.1 _ (by simp [roles]))
    (kept_roles exp hr cap p.2.1 _ (by simp [roles])) q.2.2.1,True.intro⟩

theorem expand_down (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {ts : Tiles} {a b : Node} (q : Holds r allow mark v (downward ts a b)) :
    Holds r allow mark (v.flatMap e) (downward ts a b) := ⟨q.1,expand_port exp hr cap q.2⟩

theorem expand_neighbor (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {ts : Tiles} {a b : Node} (d : Dir) (q : Holds r allow mark v (neighbor ts a b d)) :
    Holds r allow mark (v.flatMap e) (neighbor ts a b d) := by
  cases d with
  | right => exact expand_right exp hr cap q
  | left => exact expand_right exp hr cap q
  | down => exact expand_down exp hr cap q
  | up => exact expand_down exp hr cap q

theorem flag {b : Bool} {q : Query}
    (f : Holds r allow mark v q → Holds r allow mark (v.flatMap e) q)
    (h : Holds r allow mark v (flagQ b q)) : Holds r allow mark (v.flatMap e) (flagQ b q) := by
  cases b
  · exact True.intro
  · exact f h

theorem expand_edge (exp : Expansion v e kept) (hr : 1 < r) (cap : P455Closure.Cap r (v.flatMap e))
    {ts : Tiles} {edge : EdgeCertificate} (query : Holds r allow mark v (edge.query ts)) :
    Holds r allow mark (v.flatMap e) (edge.query ts) := by
  obtain ⟨a,b,localQ,succ,_⟩ := query
  refine ⟨expand_markedNode exp hr cap a,expand_markedNode exp hr cap b,?_,?_,True.intro⟩
  · exact ⟨flag (expand_right exp hr cap) localQ.1,flag (expand_right exp hr cap) localQ.2.1,
      flag (expand_down exp hr cap) localQ.2.2.1,flag (expand_down exp hr cap) localQ.2.2.2.1,
      flag (fun ⟨d,r⟩ => ⟨expand_down exp hr cap d,expand_right exp hr cap r⟩) localQ.2.2.2.2.1,
      True.intro⟩
  · have ka : kept edge.a.owner := kept_roles exp hr cap (marked_typed a) _ (by simp [roles])
    have kb : kept edge.b.owner := kept_roles exp hr cap (marked_typed b) _ (by simp [roles])
    unfold chosenSuccessor at succ ⊢
    dsimp only at succ ⊢
    split at succ
    next ret =>
      rw [if_pos ret]
      exact ⟨succ.1,succ.2.1.elim (fun f => Or.inl (expand_port exp hr cap f))
        (fun b => Or.inr (expand_port exp hr cap b)),expand_earlier exp kb ka succ.2.2.1,True.intro⟩
    next notRet =>
      rw [if_neg notRet]
      exact ⟨succ.1,expand_earlier exp ka kb succ.2⟩

end
end P455OriginalEdges

end

/- Begin Problem455Compression (from finite-semigroup-identity-bases). -/
section




namespace P455Compression
open P455Witness P455Retained

inductive Piece where
  | literal (a : Nat)
  | gap (w : W)
  deriving DecidableEq

def body : Piece → W | .literal a => [a] | .gap w => w

def prependOutside (a : Nat) : List Piece → List Piece
  | .gap w :: tail => .gap (a::w) :: tail
  | cs => .gap [a] :: cs

def pieces (names : W) : W → List Piece
  | [] => []
  | a :: u =>
    let rest := pieces names u
    if a ∈ names then .literal a :: rest else prependOutside a rest

def good (names : W) : Piece → Prop
  | .literal a => a ∈ names
  | .gap w => w ≠ [] ∧ ∀ a ∈ w, a ∉ names

/-- Adjacency of gap pieces is prohibited; with good and exact decoding this
    expresses maximality of every omitted run, also at the two ends. -/
def noTouch : List Piece → Prop
  | .gap _ :: .gap _ :: _ => False
  | _ :: tail => noTouch tail
  | [] => True

theorem prepend_body (a : Nat) (cs : List Piece) :
    (prependOutside a cs).flatMap body = a :: cs.flatMap body := by
  cases cs with
  | nil => rfl
  | cons p tail => cases p <;> rfl

theorem decoded (names u : W) : (pieces names u).flatMap body = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases c : a ∈ names
    · simp [pieces,c,body,ih]
    · simp [pieces,c,prepend_body,ih]

theorem prepend_good {a : Nat} {cs : List Piece} {names : W} (ha : a ∉ names)
    (all : ∀ c ∈ cs, good names c) : ∀ c ∈ prependOutside a cs, good names c := by
  cases cs with
  | nil => simp [prependOutside,good,ha]
  | cons p tail =>
    cases p with
    | literal b => simp [prependOutside,good,ha] at *; exact all
    | gap w =>
      have h := all (.gap w) (by simp)
      simp only [good] at h
      simp only [prependOutside,List.forall_mem_cons,good,List.cons_ne_nil,not_false_eq_true,true_and]
      exact ⟨⟨by simp,ha,h.2⟩,fun c hc => all c (by simp [hc])⟩

theorem pieces_good (names u : W) : ∀ c ∈ pieces names u, good names c := by
  induction u with
  | nil => simp [pieces]
  | cons a u ih =>
    by_cases k : a ∈ names
    · simp only [pieces,if_pos k,List.forall_mem_cons]
      exact ⟨k,ih⟩
    · simpa only [pieces,if_neg k] using prepend_good k ih

theorem prepend_sep {cs : List Piece} (a : Nat) (ok : noTouch cs) :
    noTouch (prependOutside a cs) := by
  cases cs with
  | nil => exact True.intro
  | cons p tail =>
    cases p with
    | literal b => exact ok
    | gap w => cases tail with
      | nil => exact True.intro
      | cons p' rest => cases p' <;> exact ok

theorem maximal (names u : W) : noTouch (pieces names u) := by
  induction u with
  | nil => exact True.intro
  | cons a u ih =>
    by_cases k : a ∈ names
    · simpa only [pieces,if_pos k,noTouch] using ih
    · simpa only [pieces,if_neg k] using prepend_sep a ih

/-- The numerical bound counts even retained names not occurring in u. -/
def base (u names : W) := u.sum + names.sum + 1

theorem le_sum {a : Nat} {w : W} (ha : a ∈ w) : a ≤ w.sum := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with h|h
    · omega
    · have := ih h; omega

def code : Nat → List Piece → W
  | _,[] => []
  | n,.literal a :: cs => a :: code (n+1) cs
  | n,.gap _ :: cs => n :: code (n+1) cs

def lookup : Nat → List Piece → Nat → W
  | _,[],a => [a]
  | n,.literal _ :: cs,a => lookup (n+1) cs a
  | n,.gap w :: cs,a => if a=n then w else lookup (n+1) cs a

def small (u names : W) := code (base u names) (pieces names u)
def expand (u names : W) := lookup (base u names) (pieces names u)

theorem low_fixed (cs : List Piece) (a n : Nat) (low : a < n) :
    lookup n cs a = [a] := by
  induction cs generalizing n with
  | nil => rfl
  | cons p cs ih =>
    cases p <;> simp [lookup,show a ≠ n by omega,ih (n+1) (by omega)]

theorem low_kept (cs : List Piece) (names : W)
    (all : ∀ c ∈ cs, good names c) (a n : Nat) (low : a < n) (use : a ∈ code n cs) :
    a ∈ names := by
  induction cs generalizing n with
  | nil => cases use
  | cons c cs ih =>
    have rest := ih (fun c hc => all c (by simp [hc])) (n+1) (by omega)
    cases c with
    | literal b =>
      rcases List.mem_cons.mp use with eq|mem
      · obtain rfl := eq; exact all (.literal a) (by simp)
      · exact rest mem
    | gap w =>
      rcases List.mem_cons.mp use with eq|mem
      · omega
      · exact rest mem

theorem decode_code (cs : List Piece) (names : W) (n : Nat)
    (all : ∀ c ∈ cs, good names c) (large : ∀ a ∈ names, a < n) :
    (code n cs).flatMap (lookup n cs) = cs.flatMap body := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    have goodTail (p) (hp : p ∈ cs) : good names p := all _ (by simp [hp])
    have tail := ih (n+1) goodTail (fun a ha => by have := large a ha; omega)
    cases c with
    | literal a =>
      have low := large a (all (.literal a) (by simp))
      simp [code,lookup,low_fixed cs a (n+1) (by omega),body,tail]
    | gap w =>
      have miss : n ∉ code (n+1) cs := by
        intro h
        have := large n (low_kept cs names goodTail n (n+1) (by omega) h)
        omega
      have eq : (code (n+1) cs).flatMap (lookup n (.gap w :: cs)) =
          (code (n+1) cs).flatMap (lookup (n+1) cs) := by
        simp only [List.flatMap_def]
        apply congrArg List.flatten
        exact List.map_congr_left (fun a ha => by
          have dif : a ≠ n := fun d => miss (d ▸ ha)
          simp [lookup,dif])
      change lookup n (.gap w::cs) n ++ (code (n+1) cs).flatMap _ = w ++ cs.flatMap body
      rw [eq,tail]
      simp [lookup]

theorem gap_code (cs : List Piece) (names : W) (n : Nat)
    (all : ∀ c ∈ cs, good names c) (large : ∀ a ∈ names, a < n) :
    ∀ g ∈ code n cs, g ∉ names →
    (code n cs).count g = 1 ∧ lookup n cs g ≠ [] ∧ ∀ a ∈ lookup n cs g, a ∉ names := by
  induction cs generalizing n with
  | nil => simp [code]
  | cons c cs ih =>
    intro g use outside
    have goodTail (p) (hp : p ∈ cs) : good names p := all _ (by simp [hp])
    have tail := ih (n+1) goodTail (fun a ha => by have := large a ha; omega) g
    cases c with
    | literal a =>
      have dif : g ≠ a := fun d => outside (d ▸ all (.literal a) (by simp))
      have occurs : g ∈ code (n+1) cs := by simpa [code,dif] using use
      simpa [code,lookup,List.count_cons,dif,Ne.symm dif] using tail occurs outside
    | gap w =>
      by_cases same : g=n
      · subst g
        have miss : n ∉ code (n+1) cs := fun u =>
          outside (low_kept cs names goodTail n (n+1) (by omega) u)
        have gw := all (.gap w) (by simp)
        simpa [code,lookup,List.count_cons,List.count_eq_zero.mpr miss,good] using gw
      · have occurs : g ∈ code (n+1) cs := by simpa [code,same] using use
        simpa [code,lookup,List.count_cons,same,Ne.symm same] using tail occurs outside

theorem recover (u names : W) : (small u names).flatMap (expand u names) = u :=
  (decode_code (pieces names u) names (base u names) (pieces_good names u)
    (fun a h => by have := le_sum h; unfold base; omega)).trans (decoded names u)

theorem canonical (u names : W) : Expansion (small u names) (expand u names) (fun a => a ∈ names) where
  literal x _ kept := low_fixed _ _ _ (by have := le_sum kept; unfold base; omega)
  gaps := gap_code (pieces names u) names (base u names) (pieces_good names u)
    (fun a h => by have := le_sum h; unfold base; omega)

/-- Every generated gap name lies outside the original alphabet. -/
theorem gap_fresh (u names : W) (g : Nat) (use : g ∈ small u names) (unkept : g ∉ names) : g ∉ u := by
  intro orig
  apply unkept
  apply low_kept (pieces names u) names (pieces_good names u) g (base u names) _ use
  have := le_sum orig
  unfold base; omega

theorem counts_retained (u names : W) (x : Nat) (hx : x ∈ names) :
    (small u names).count x = u.count x := by
  have c := (canonical u names).count_eq (small u names) (fun _ h => h) x hx
  rw [recover] at c
  exact c.symm

end P455Compression

end

/- Begin Problem455DefectProjection (from finite-semigroup-identity-bases). -/
section




namespace P455DefectProjection
open P455Witness P455Paths P455SourceFamilies Problem455.Slots

theorem select_sub (keep smaller u : W) (hs : ∀ a ∈ smaller, a ∈ keep) :
    select smaller (select keep u) = select smaller u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    by_cases hx : x ∈ keep
    · by_cases hm : x ∈ smaller <;> simp_all [select]
    · have hm : x ∉ smaller := fun h => hx (hs _ h)
      simp_all [select]

theorem select_count (keep u : W) (a : Nat) (mem : a ∈ keep) :
    (select keep u).count a = u.count a :=
  List.count_filter (by simpa using mem)

theorem select_cap {r u} (keep : W) (cap : P455Closure.Cap r u) :
    P455Closure.Cap r (select keep u) := by
  intro a
  by_cases mem : a ∈ keep
  · simpa only [select_count keep u _ mem] using cap a
  · have missing : a ∉ select keep u := by simp [select,mem]
    simp [List.count_eq_zero.mpr missing]

theorem select_order {r allow mark u} (keep : W) (pat : List Event)
    (hs : ∀ e ∈ pat, e.1 ∈ keep) (obs : Holds r allow mark u (.order pat)) :
    Holds r allow mark (select keep u) (.order pat) :=
  ⟨obs.1, P455ContactReflection.sees_select keep u pat hs obs.2⟩

theorem select_marked {r allow mark u} (keep : W) (n : Node) (b : Bool)
    (ho : n.owner ∈ keep) (hm : n.mate ∈ keep) (obs : Holds r allow mark u (markedNode n b)) :
    Holds r allow mark (select keep u) (markedNode n b) := by
  obtain ⟨ne,len,tag,mk,eq⟩ := obs
  refine ⟨ne,len,tag,mk,(select_sub keep [n.owner,n.mate] u ?_).trans eq⟩
  simpa using And.intro ho hm

theorem select_record {r allow mark u} (keep : W) (a b : Nat) (tag : Tag) (ha : a ∈ keep)
    (hb : b ∈ keep) (obs : Holds r allow mark u (.record a b tag)) :
    Holds r allow mark (select keep u) (.record a b tag) := by
  obtain ⟨ne,len,ok,bit,eq⟩ := obs
  exact ⟨ne,len,ok,bit,(select_sub keep [a,b] u (by simpa using And.intro ha hb)).trans eq⟩

theorem select_contact {r allow mark u} (keep : W) (a b : Nat) (c : ContactChoice)
    (ha : a ∈ keep) (hb : b ∈ keep) (obs : Holds r allow mark u (contact r a b c)) :
    Holds r allow mark (select keep u) (contact r a b c) := by
  cases c with
  | record tag rev =>
    cases rev with
    | false => exact select_record keep a b tag ha hb obs
    | true => exact select_record keep b a tag hb ha obs
  | port phase rev =>
    obtain ⟨ab,ac,bc,early,order,endQ⟩ := obs
    refine ⟨ab,(select_count keep u a ha).trans ac,(select_count keep u b hb).trans bc,?_,?_,endQ⟩
    · rcases early with ⟨f,_⟩|⟨f,_⟩
      · exact .inl ⟨select_order keep _ (by simpa using And.intro ha hb) f,True.intro⟩
      · exact .inr ⟨select_order keep _ (by simpa using And.intro hb ha) f,True.intro⟩
    · cases rev <;> apply select_order keep _ _ order <;> simp [ha,hb]

theorem select_walk {r allow mark u} (keep : W) (a : Nat) (p : List Step)
    (ha : a ∈ keep) (hs : ∀ m ∈ p, m.1 ∈ keep) (w : Walk r allow mark u a p) :
    Walk r allow mark (select keep u) a p := by
  induction p generalizing a with
  | nil => trivial
  | cons bc rest ih =>
    obtain ⟨b,c⟩ := bc
    have hb := hs (b,c) (by simp)
    exact ⟨select_contact keep a b c ha hb w.1,ih b hb (fun s h => hs s (by simp [h])) w.2⟩

theorem endpoint_kept (keep : W) (a : Nat) (p : List Step) (ha : a ∈ keep)
    (hs : ∀ m ∈ p, m.1 ∈ keep) : endpoint a p ∈ keep := by
  induction p generalizing a with
  | nil => exact ha
  | cons bc p ih => exact ih bc.1 (hs bc (by simp)) (fun s h => hs s (by simp [h]))

theorem select_slot {u : W} (keep : W) (t i b : Nat)
    (ht : t ∈ keep) (hb : b ∈ keep) (obs : occupies u t i b) :
    occupies (select keep u) t i b := by
  obtain ⟨j,h⟩ := obs
  exact ⟨j,P455ContactReflection.sees_select keep u _ (by simp [hb,ht]) h⟩

/-- A genuine slot component of alphabet size at most nine suffices for a
    deficient occupant. The cap and all unchanged occurrence indices are
    derived in the projection. Both orientations and length-zero routes
    are allowed; the keep list can repeat names. -/
theorem bounded_defect_kind {r allow mark u} (cap : P455Closure.Cap r u) (n : Node) (bit side : Bool)
    (t i bad : Nat) (anchor : Holds r allow (markNode n) u (markedNode n bit))
    (near : Near r allow mark u (if side then n.mate else n.owner) t 6)
    (slot : slotStart i) (occ : occupies u t i bad) (deficient : u.count bad < r) :
    ∃ (keep : W) (s : SlotCertificate), keep.length ≤ 9 ∧ n.owner ∈ keep ∧ n.mate ∈ keep ∧
      bad ∈ keep ∧ s.defect = .deficient bad ∧ s.anchor = n ∧ s.bit = bit ∧ P455Closure.Cap r (select keep u) ∧
      Holds r allow (markNode n) (select keep u) (s.query r) := by
  let a := if side then n.mate else n.owner
  obtain ⟨p,w,ep,len⟩ := near
  let keep := n.owner :: n.mate :: bad :: p.map Prod.fst
  have h1 : n.owner ∈ keep := by simp [keep]
  have h2 : n.mate ∈ keep := by simp [keep]
  have h3 : bad ∈ keep := by simp [keep]
  have start : a ∈ keep := by cases side <;> simp [a,h1,h2]
  have ins : ∀ m ∈ p, m.1 ∈ keep := fun m hm => by simp [keep,List.mem_map_of_mem hm]
  have last : t ∈ keep := ep ▸ endpoint_kept keep a p start ins
  let s : SlotCertificate := ⟨n,bit,side,p,i,.deficient bad⟩
  refine ⟨keep,s,by simpa [keep] using (show p.length + 3 ≤ 9 by omega),h1,h2,h3,rfl,rfl,rfl,
    select_cap keep cap,select_marked keep n bit h1 h2 anchor,len,?_,True.intro⟩
  apply (route_iff ..).mpr
  refine ⟨remark_walk _ _ (select_walk keep a p start ins w),?_⟩
  change (slotStart i ∧ occupies (select keep u) (endpoint a p) i bad) ∧ (select keep u).count bad < r
  rw [show endpoint a p = t from ep, select_count keep u bad h3]
  exact ⟨⟨slot,select_slot keep t i bad last h3 occ⟩,deficient⟩

theorem bounded_defect {r allow mark u} (cap : P455Closure.Cap r u) (n : Node) (bit side : Bool)
    (t i bad : Nat) (anchor : Holds r allow (markNode n) u (markedNode n bit))
    (near : Near r allow mark u (if side then n.mate else n.owner) t 6)
    (slot : slotStart i) (occ : occupies u t i bad) (deficient : u.count bad < r) :
    ∃ (keep : W) (s : SlotCertificate), keep.length ≤ 9 ∧ n.owner ∈ keep ∧ n.mate ∈ keep ∧
      s.anchor = n ∧ s.bit = bit ∧ P455Closure.Cap r (select keep u) ∧
      Holds r allow (markNode n) (select keep u) (s.query r) := by
  obtain ⟨keep,s,len,ho,hm,_,_,anc,bs,cp,h⟩ :=
    bounded_defect_kind cap n bit side t i bad anchor near slot occ deficient
  exact ⟨keep,s,len,ho,hm,anc,bs,cp,h⟩

end P455DefectProjection

end

/- Begin Problem455FirstRewrite (from finite-semigroup-identity-bases). -/
section




namespace P455FirstRewrite
abbrev W := List Nat
abbrev Sub := Nat → W
def Step (G : W → W → Prop) (A B : W) : Prop :=
  ∃ (u v p q : W) (h : Sub), (G u v ∨ G v u) ∧ u ≠ [] ∧ v ≠ [] ∧
    (∀ x, h x ≠ []) ∧ A = p ++ u.flatMap h ++ q ∧ B = p ++ v.flatMap h ++ q
abbrev Derives (G : W → W → Prop) := P455Quotient.Walk (Step G)

/-- A deduction entirely in a two-word class contains an actual one-step
instance from the initial to the other word. Self steps may occur anywhere. -/
theorem first_change {G : W → W → Prop} {A B : W} (ne : A ≠ B)
    (two : ∀ w, Derives G A w → w = A ∨ w = B) (path : Derives G A B) : Step G A B := by
  suffices go : ∀ w, Derives G A w → w = A ∨ Step G A B by
    exact (go B path).resolve_left ne.symm
  intro w walk
  induction walk with
  | refl => exact Or.inl rfl
  | @snoc v w prev step ih =>
    rcases ih with h | done
    · rcases two w (.snoc prev step) with f | f
      · exact Or.inl f
      · exact Or.inr (h ▸ f ▸ step)
    · exact Or.inr done

def proj (a b : Nat) (w : W) : W := w.filter (fun x => decide (x = a ∨ x = b))
theorem proj_append (a b : Nat) (p q : W) :
    proj a b (p ++ q) = proj a b p ++ proj a b q := List.filter_append p q
theorem filter_erase (f : Nat → Bool) (a : Nat) (w : W) :
    (w.erase a).filter f = (w.filter f).erase a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = a
    · subst x
      by_cases h : f a = true
      · simp [h]
      · have n : a ∉ xs.filter f := by simp [h]
        simp [h, List.erase_of_not_mem n]
    · by_cases h : f x = true <;> simp [List.erase_cons, e, h, ih]
theorem first_split {a : Nat} {v : W} (mem : a ∈ v) :
    ∃ L R : W, v = L ++ a :: R ∧ a ∉ L := by
  induction v with
  | nil => simp at mem
  | cons z zs ih =>
    by_cases e : z = a
    · subst z; exact ⟨[],zs,rfl,by simp⟩
    · obtain ⟨l,r,f,n⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      exact ⟨z::l,r,by simp [f],by simp [Ne.symm e,n]⟩

theorem prefix_head {a z : Nat} {L : W} (n : a ∉ L) (m : z ∈ L) :
    ∃ t, proj a z L = z :: t := by
  induction L with
  | nil => simp at m
  | cons c L ih =>
    have ca : c ≠ a := fun e => n (e ▸ List.mem_cons_self)
    by_cases cz : c = z
    · subst c; exact ⟨proj a z L,by simp [proj]⟩
    · have mz := (List.mem_cons.mp m).resolve_left (Ne.symm cz)
      obtain ⟨t,e⟩ := ih (fun h => n (List.mem_cons_of_mem c h)) mz
      exact ⟨t, by simpa [proj,ca,cz] using e⟩

theorem flatten_commute (g : Sub) (a : Nat) (L : W)
    (ok : ∀ z ∈ L, g a ++ g z = g z ++ g a) :
    g a ++ L.flatMap g = L.flatMap g ++ g a := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have tail := ih (fun x h => ok x (List.mem_cons_of_mem z h))
    have head := ok z (List.mem_cons_self)
    simp only [List.flatMap_cons]
    calc
      _ = (g a ++ g z) ++ L.flatMap g := (List.append_assoc ..).symm
      _ = (g z ++ g a) ++ L.flatMap g := by rw [head]
      _ = _ := by simp only [List.append_assoc,tail]

/-- Multiplicities and two-letter projections of all pairs with noncommuting
images determine the whole substituted word, even for erasing substitutions. -/
theorem trace {u v : W} (g : Sub) (counts : ∀ x, u.count x = v.count x)
    (pairs : ∀ i j, g i ++ g j ≠ g j ++ g i → proj i j u = proj i j v) :
    u.flatMap g = v.flatMap g := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b t => simpa using counts b
  | cons a u ih =>
    have m : a ∈ v := List.count_pos_iff.mp (by rw [← counts]; simp)
    obtain ⟨L,R,rfl,n⟩ := first_split m
    have cross (z) (mz : z ∈ L) : g a ++ g z = g z ++ g a := by
      apply Classical.byContradiction
      intro bad
      have pair := pairs a z bad
      obtain ⟨t,eq⟩ := prefix_head n mz
      rw [proj_append,eq] at pair
      have az : a = z := by simpa [proj] using congrArg List.head? pair
      exact n (az ▸ mz)
    have er : (L ++ a :: R).erase a = L ++ R := by
      rw [List.erase_append_right _ n, List.erase_cons_head]
    have cnt (x) : u.count x = (L ++ R).count x := by
      have orig := counts x
      simp only [List.count_append,List.count_cons] at orig ⊢
      omega
    have rest (i j) (bad : g i ++ g j ≠ g j ++ g i) : proj i j u = proj i j (L ++ R) := by
      have eq := congrArg (fun w : W => w.erase a) (pairs i j bad)
      unfold proj at eq
      rw [← filter_erase, ← filter_erase, List.erase_cons_head, er] at eq
      exact eq
    have sub := ih cnt rest
    simp only [List.flatMap_cons,List.flatMap_append] at sub ⊢
    calc
      _ = g a ++ (L.flatMap g ++ R.flatMap g) := by rw [sub]
      _ = _ := by rw [← List.append_assoc, flatten_commute g a L cross, List.append_assoc]
/-- The two tester consequences required of a rule in the chosen orientation.
Clipping at r+1 records the overflow class. -/
structure TesterRule (r : Nat) (u v : W) : Prop where
  unary : ∀ x, min (u.count x) (r+1) = min (v.count x) (r+1)
  binary : P455Quotient.Cap r u → P455Quotient.Cap r v →
    ∀ i j, proj i j u ≠ proj i j v → u.count i = r ∧ u.count j = r

theorem cap_rule {r : Nat} {p q u : W} {h : Sub} (ne : ∀ x, h x ≠ [])
    (cap : P455Quotient.Cap r (p ++ u.flatMap h ++ q)) : P455Quotient.Cap r u := by
  intro x
  obtain ⟨a,hm⟩ : ∃ a, a ∈ h x := by
    cases e : h x with
    | nil => exact False.elim (ne x e)
    | cons a t => exact ⟨a,List.mem_cons_self⟩
  have pos := List.count_pos_iff.mpr hm
  have mul := Nat.mul_le_mul_left (u.count x) pos
  have ct := P455DonorInterval.split_contributions h u x a
  have bound := cap a
  simp only [List.count_append] at bound
  simp only [Nat.mul_one] at mul
  omega

theorem counted_edge (h : Sub) (x a b : Nat)
    (pos : 0 < Problem455Swap.bigram a b (h x)) (u : W) :
    u.count x ≤ Problem455Swap.bigram a b (u.flatMap h) := by
  induction u with
  | nil => simp [Problem455Swap.bigram]
  | cons z u ih =>
    simp only [List.flatMap_cons,Problem455Swap.bigram_append]
    by_cases e : z = x
    · subst z; simp [List.count_cons]; omega
    · simp [List.count_cons,e]; omega

theorem singleton {r : Nat} {p q u : W} {h : Sub}
    (ne : ∀ x, h x ≠ []) (cap : P455Quotient.Cap r (p ++ u.flatMap h ++ q))
    (compressed : P455SourceFamilies.Compressed r (p ++ u.flatMap h ++ q))
    {x : Nat} (sat : u.count x = r) : ∃ a, h x = [a] := by
  cases e : h x with
  | nil => exact False.elim (ne x e)
  | cons a t =>
    cases t with
    | nil => exact ⟨a,rfl⟩
    | cons b tail =>
      have edge : 0 < Problem455Swap.bigram a b (h x) := by
        rw [e]; simp [Problem455Swap.bigram,Problem455Swap.hit] <;> omega
      have lo := counted_edge h x a b edge u
      let U := p ++ u.flatMap h ++ q
      have lower : r ≤ Problem455Swap.bigram a b U := by
        dsimp [U]; rw [Problem455Swap.bigram_append,Problem455Swap.bigram_append]; omega
      have upper := Problem455Swap.out_bound a b (b+1) (by omega) U
      rw [Problem455BlockBridge.occ_count] at upper
      have hc : U.count a ≤ r := cap a
      exact False.elim (compressed a b (by change Problem455Swap.bigram a b U = r; omega))

theorem project_images (a b : Nat) (u : W) (h : Sub) :
    proj a b (u.flatMap h) = u.flatMap (fun x => proj a b (h x)) := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [List.flatMap_cons,proj_append,ih]

theorem projected_commutes_without (a b c d : Nat) (ca : c ≠ a) (da : d ≠ a) :
    proj a b [c] ++ proj a b [d] = proj a b [d] ++ proj a b [c] := by
  by_cases cb : c = b <;> by_cases db : d = b <;> simp_all [proj]

/-- Every literal name in a changed binary projection is the singleton image
of an actual matched-side rule variable. This uses no occurrence indexing. -/
theorem changed_name {r : Nat} (hr : 0 < r) {p q u v : W} {h : Sub}
    (ne : ∀ x, h x ≠ []) (cap : P455Quotient.Cap r (p ++ u.flatMap h ++ q))
    (compressed : P455SourceFamilies.Compressed r (p ++ u.flatMap h ++ q))
    (rule : TesterRule r u v) (a b : Nat)
    (changed : proj a b (p ++ u.flatMap h ++ q) ≠ proj a b (p ++ v.flatMap h ++ q)) :
    ∃ x ∈ u, h x = [a] := by
  have cu := cap_rule ne cap
  have counts (x) : u.count x = v.count x := by
    have eq := rule.unary x
    have bound := cu x
    omega
  have cv : P455Quotient.Cap r v := fun x => counts x ▸ cu x
  let g : Sub := fun x => proj a b (h x)
  apply Classical.byContradiction
  intro absent
  apply changed
  simp only [proj_append,project_images]
  have pair (i j) (bad : g i ++ g j ≠ g j ++ g i) : proj i j u = proj i j v := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨ci,cj⟩ := rule.binary cu cv i j diff
    obtain ⟨c,ec⟩ := singleton ne cap compressed ci
    obtain ⟨d,ed⟩ := singleton ne cap compressed cj
    have mi : i ∈ u := List.count_pos_iff.mp (ci ▸ hr)
    have mj : j ∈ u := List.count_pos_iff.mp (cj ▸ hr)
    have ca : c ≠ a := fun e => absent ⟨i,mi,ec.trans (e ▸ rfl)⟩
    have da : d ≠ a := fun e => absent ⟨j,mj,ed.trans (e ▸ rfl)⟩
    apply bad
    simpa [g,ec,ed] using projected_commutes_without a b c d ca da
  rw [show u.flatMap (fun x => proj a b (h x)) = v.flatMap (fun x => proj a b (h x))
      from trace g counts pair]

/-- A list of distinct names included in an arbitrary covering list gives a
numeric lower bound on its length, even if that covering list contains repeats. -/
theorem size_le {D C : W} (uniq : D.Nodup) (sub : ∀ a ∈ D, a ∈ C) : D.length ≤ C.length := by
  induction D generalizing C with
  | nil => simp
  | cons a t ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    have mem := sub a List.mem_cons_self
    have le := ih tail (C := C.erase a) (fun x hx =>
      (List.mem_erase_of_ne (a := x) (b := a) (fun e => fresh (e ▸ hx))).mpr (sub x (List.mem_cons_of_mem _ hx)))
    have len := List.length_erase_of_mem mem
    have pos : 0 < C.length := by cases C <;> simp_all
    simp only [List.length_cons]
    omega

/-- Any explicit list of rule variables covering the matched side must have
at least as many entries as there are distinct literal participants. -/
theorem instance_rank {r : Nat} (hr : 0 < r) {p q u v D C : W} {h : Sub}
    (ne : ∀ x, h x ≠ []) (cap : P455Quotient.Cap r (p ++ u.flatMap h ++ q))
    (compressed : P455SourceFamilies.Compressed r (p ++ u.flatMap h ++ q))
    (rule : TesterRule r u v) (uniq : D.Nodup) (cover : ∀ x ∈ u, x ∈ C)
    (changes : ∀ a ∈ D, ∃ b, proj a b (p ++ u.flatMap h ++ q) ≠
      proj a b (p ++ v.flatMap h ++ q)) : D.length ≤ C.length := by
  have sub (a) (ma : a ∈ D) : a ∈ C.map (fun x => (h x).headD 0) := by
    obtain ⟨b,diff⟩ := changes a ma
    obtain ⟨x,mx,e⟩ := changed_name hr ne cap compressed rule a b diff
    exact List.mem_map.mpr ⟨x,cover x mx,by simp [e]⟩
  simpa using size_le uniq sub

/-- The list of distinct variables of an oriented rule pair. -/
def names : W → W
  | [] => []
  | x :: w => if x ∈ w then names w else x :: names w

@[simp] theorem mem_names (a : Nat) (w : W) : a ∈ names w ↔ a ∈ w := by
  induction w with
  | nil => simp [names]
  | cons x w ih =>
    by_cases e : x ∈ w
    · simp only [names,if_pos e,ih,List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ e) id⟩
    · simp [names,e,ih]

theorem names_distinct (w : W) : (names w).Nodup := by
  induction w with
  | nil => simp [names]
  | cons x w ih => by_cases e : x ∈ w <;> simp [names,e,ih]

def rank (u v : W) := (names (u ++ v)).length

theorem rank_swap (u v : W) : rank u v = rank v u := by
  apply Nat.le_antisymm
  · apply size_le (names_distinct _)
    simp [List.mem_append,Or.comm]
  · apply size_le (names_distinct _)
    simp [List.mem_append,Or.comm]

/-- This is the usual semigroup-word semantics in a monoid. The operation
alone occurs in rule terms. Empty contexts use the unit when evaluated. -/
structure Model (A : Type) where
  op : A → A → A
  unit : A
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  oneL : ∀ x, op unit x = x
  oneR : ∀ x, op x unit = x

namespace Model
variable {A : Type} (M : Model A)
def eval (f : Nat → A) : W → A
  | [] => M.unit
  | x :: xs => M.op (f x) (eval f xs)

def Valid (u v : W) := ∀ f, M.eval f u = M.eval f v

theorem eval_append (f : Nat → A) (u v : W) :
    M.eval f (u ++ v) = M.op (M.eval f u) (M.eval f v) := by
  induction u with
  | nil => simp [eval,M.oneL]
  | cons x t ih => simp [eval,ih,M.assoc]

theorem eval_instance (f : Nat → A) (h : Sub) (w : W) :
    M.eval f (w.flatMap h) = M.eval (fun x => M.eval f (h x)) w := by
  induction w with
  | nil => rfl
  | cons x t ih => simp [eval,eval_append,ih]

theorem step_sound {G : W → W → Prop} (valid : ∀ u v, G u v → M.Valid u v)
    {U V : W} (s : Step G U V) : M.Valid U V := by
  obtain ⟨u,v,p,q,h,orient,_,_,_,rfl,rfl⟩ := s
  intro f
  simp only [M.eval_append,M.eval_instance]
  rcases orient with g | g
  · rw [valid u v g]
  · rw [valid v u g]

theorem derives_sound {G : W → W → Prop} (valid : ∀ u v, G u v → M.Valid u v)
    {U V : W} (walk : Derives G U V) : M.Valid U V := by
  induction walk with
  | refl => intro _; rfl
  | snoc _ st ih => exact fun f => (ih f).trans (M.step_sound valid st f)
end Model

/-- Hypotheses on one actual pair of witness words; validity of the
distinguished identity and exhaustion of its semantic class are separate. -/
structure RankWitness {A : Type} (M : Model A) (r : Nat) (U V D : W) : Prop where
  nonempty : U ≠ [] ∧ V ≠ []
  different : U ≠ V
  identity : M.Valid U V
  two : ∀ w, M.Valid U w → w = U ∨ w = V
  cap : P455Quotient.Cap r U
  compressed : P455SourceFamilies.Compressed r U
  distinct : D.Nodup
  participants : ∀ a ∈ D, ∃ b, proj a b U ≠ proj a b V

/-- Every actual step which first leaves U has rule rank at least |D|. -/
theorem step_rank {A : Type} {M : Model A} {r : Nat} (hr : 0 < r)
    {U V D : W} (wit : RankWitness M r U V D)
    (testers : ∀ u v, M.Valid u v → TesterRule r u v)
    {G : W → W → Prop} (valid : ∀ u v, G u v → M.Valid u v) {T : W}
    (s : Step G U T) (diff : U ≠ T) :
    ∃ u v, G u v ∧ D.length ≤ rank u v := by
  have iden := M.step_sound valid s
  have direct := (wit.two T iden).resolve_left diff.symm
  subst T
  obtain ⟨u,v,p,q,h,oriented,_,_,ne,eq1,eq2⟩ := s
  have vr : M.Valid u v := oriented.elim (valid u v) (fun rev f => (valid v u rev f).symm)
  have cover (x) (m : x ∈ u) : x ∈ names (u ++ v) := by simp [m]
  have bound : D.length ≤ rank u v := by
    apply instance_rank hr ne (eq1 ▸ wit.cap) (eq1 ▸ wit.compressed) (testers _ _ vr)
      wit.distinct cover
    simpa only [← eq1, ← eq2] using wit.participants
  rcases oriented with forward | backward
  · exact ⟨u,v,forward,bound⟩
  · exact ⟨v,u,backward,rank_swap u v ▸ bound⟩

theorem derivation_rank {A : Type} {M : Model A} {r : Nat} (hr : 0 < r)
    {U V D : W} (wit : RankWitness M r U V D)
    (testers : ∀ u v, M.Valid u v → TesterRule r u v)
    {G : W → W → Prop} (valid : ∀ u v, G u v → M.Valid u v) (path : Derives G U V) :
    ∃ u v, G u v ∧ D.length ≤ rank u v :=
  step_rank hr wit testers valid (first_change wit.different
    (fun w walk => wit.two w (M.derives_sound valid walk)) path) wit.different

/-- The monoid M is fixed before the padding bound is chosen. No assumption
about the existence of an accepting computation or rectangle is encoded. -/
theorem no_finite_basis_of_witnesses {A : Type} (M : Model A) (r : Nat) (hr : 0 < r)
    (testers : ∀ u v, M.Valid u v → TesterRule r u v)
    (witnesses : ∀ k : Nat, ∃ U V D, RankWitness M r U V D ∧ k < D.length)
    (G : List (W × W)) (valid : ∀ u v, (u,v) ∈ G → M.Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ M.Valid U V ∧ ¬ Derives (fun u v => (u,v) ∈ G) U V := by
  let sizes := G.map (fun t => rank t.1 t.2)
  obtain ⟨U,V,D,w,large⟩ := witnesses sizes.sum
  refine ⟨U,V,w.nonempty.1,w.nonempty.2,w.identity,?_⟩
  intro derivation
  obtain ⟨u,v,mem,bound⟩ := derivation_rank hr w testers valid derivation
  have inSizes : rank u v ∈ sizes := List.mem_map.mpr ⟨(u,v),mem,rfl⟩
  have less (s : List Nat) (n) (m : n ∈ s) : n ≤ s.sum := by
    induction s with
    | nil => simp at m
    | cons z t ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp m with e | m
      · omega
      · have := ih m; omega
  have := less sizes (rank u v) inSizes
  omega

end P455FirstRewrite

end

/- Begin Problem455LiteralMovePrim (from finite-semigroup-identity-bases). -/
section

/- Primitive recursive literal-move search on standard natural-number
   encodings, uniformly in the cap, tags and finitely stored mark relation. -/
namespace P455FrameProof
set_option maxHeartbeats 450000
open P455Closure P455EffectiveQ P455GraphPrim P455FramePrim
open P455EffectiveQMove (capB frames entries validB moveB)
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem same_decision {p : Prop} (a b : Decidable p) : @decide p a = @decide p b := by
  rw [Subsingleton.elim a b]

theorem forNames {l : A → List B} {pr : A → B → Prop} [d : ∀ a, DecidablePred (pr a)]
    (hl : Primrec l) (hp : Primrec₂ fun a b => decide (pr a b)) : PrimrecPred fun a => ∀ b∈l a,pr a b := by
  apply Primrec.primrecPred
  apply (allB hl hp).of_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]

theorem capCheck {r : A → Nat} {w : A → W} (hr : Primrec r) (hw : Primrec w) :
    Primrec fun a => capB (r a) (w a) := by
  apply allB hw
  exact (Primrec.nat_le.comp (countN Primrec.snd (hw.comp Primrec.fst)) (hr.comp Primrec.fst)).decide.to₂

theorem validity {r : A → Nat} {tags : A → List Tag} {marks : A → Marks} {f : A → Frame Nat}
    (hr : Primrec r) (ht : Primrec tags) (hm : Primrec marks) (hf : Primrec f) :
    Primrec fun a => validB (r a) (tags a) (fun x y => decide ((x,y)∈marks a)) (f a) := by
  unfold validB
  apply PrimrecPred.decide
  let Fp := P455FramePrim.p.comp hf
  let Fq := P455FramePrim.q.comp hf
  let Ft := P455FramePrim.tag.comp hf
  let Fm := P455FramePrim.middle.comp hf
  have apart : PrimrecPred (fun a => ∀ x∈(f a).p, x∉(f a).q) := by
    apply forNames Fp
    exact (PrimrecPred.not (contains Primrec.snd (Fq.comp Primrec.fst)).primrecPred).decide.to₂
  have marksOK : PrimrecPred (fun a => ∀ x∈(f a).p, ∀ y∈(f a).q,
      decide ((x,y)∈marks a)=false ∧ decide ((y,x)∈marks a)=false) := by
    apply forNames Fp
    apply Primrec₂.mk
    apply PrimrecPred.decide
    apply forNames (Fq.comp Primrec.fst)
    apply Primrec₂.mk
    have old : Primrec (fun s : (A×Nat)×Nat => marks s.1.1) := (hm.comp Primrec.fst).comp Primrec.fst
    have xy : Primrec (fun s : (A×Nat)×Nat => decide ((s.1.2,s.2)∈marks s.1.1)) :=
      (contains (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd) old).of_eq (fun _ => same_decision _ _)
    have yx : Primrec (fun s : (A×Nat)×Nat => decide ((s.2,s.1.2)∈marks s.1.1)) :=
      (contains (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)) old).of_eq (fun _ => same_decision _ _)
    exact (PrimrecPred.and (Primrec.eq.comp xy (.const false)) (Primrec.eq.comp yx (.const false))).decide
  have saturated : PrimrecPred (fun a => ∀ x∈(f a).p++(f a).q, ((f a).core false).count x = r a) := by
    apply forNames (Primrec.list_append.comp Fp Fq)
    exact (Primrec.eq.comp (countN Primrec.snd ((P455FramePrim.core.comp hf (.const false)).comp Primrec.fst))
      (hr.comp Primrec.fst)).decide.to₂
  apply PrimrecPred.and (Primrec.eq.comp hr (Primrec.nat_add.comp (.const 16) (Primrec.list_length.comp Ft)))
  have member : Primrec (fun a => decide ((f a).tag ∈ tags a)) := (contains Ft ht).of_eq (fun _ => same_decision _ _)
  apply PrimrecPred.and member.primrecPred
  apply PrimrecPred.and (Primrec.eq.comp (Primrec.list_map Fm (Primrec.snd.comp₂ Primrec₂.right)) (phases.comp Ft))
  apply PrimrecPred.and (nodup Fp).primrecPred
  apply PrimrecPred.and (nodup Fq).primrecPred
  apply PrimrecPred.and apart
  apply PrimrecPred.and marksOK
  exact saturated

theorem entriesRec {w : A → W} (hw : Primrec w) : Primrec fun a => entries (w a) := by
  apply Primrec.list_flatMap (wordPool.comp hw)
  apply Primrec₂.mk
  exact Primrec.list_cons.comp (Primrec.pair Primrec.snd (.const false))
    (singleton (Primrec.pair Primrec.snd (.const true)))

def choices {X Y : Type} (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem map_choices {X Y Z : Type} (xs : List X) (ys : List Y) (f : X × Y → Z) :
    (choices xs ys).map f = xs.flatMap fun x => ys.map fun y => f (x,y) := by
  simp only [choices, List.map_flatMap, List.map_map, Function.comp_def]

theorem choices_rec {X Y : Type} [Primcodable X] [Primcodable Y]
    {xs : A → List X} {ys : A → List Y} (hx : Primrec xs) (hy : Primrec ys) :
    Primrec fun a => choices (xs a) (ys a) := by
  apply Primrec.list_flatMap hx
  apply Primrec₂.mk
  apply Primrec.list_map (hy.comp Primrec.fst)
  exact (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

abbrev Body := Nat × W × W × Nat × PairList × W × W × W

def insertTag (t : Tag) (b : Body) : FrameData :=
  (b.1,b.2.1,b.2.2.1,b.2.2.2.1,t,b.2.2.2.2)

theorem insert_rec : Primrec₂ insertTag := by
  apply Primrec₂.mk
  have tail1 : Primrec (fun s : Tag × Body => s.2.2) := Primrec.snd.comp Primrec.snd
  have tail2 := Primrec.snd.comp tail1
  have tail3 := Primrec.snd.comp tail2
  have tail4 := Primrec.snd.comp tail3
  exact Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.fst.comp tail1)
    (Primrec.pair (Primrec.fst.comp tail2) (Primrec.pair (Primrec.fst.comp tail3)
    (Primrec.pair Primrec.fst tail4))))

theorem frameList {tags : A → List Tag} {w : A → W} (ht : Primrec tags) (hw : Primrec w) :
    Primrec fun a => frames (tags a) (w a) := by
  apply Primrec.list_flatMap ht
  apply Primrec₂.mk
  let U : (A × Tag) → W := fun s => w s.1
  let S : (A × Tag) → List W := fun s => P455EffectiveQ.words (U s)
  let E : (A × Tag) → List PairList := fun s =>
    Problem455Finite.wordsUpTo (entries (U s)) (fixedPhases s.2).length
  have hU : Primrec U := hw.comp Primrec.fst
  have hS : Primrec S := wordPool.comp hU
  have hE : Primrec E := wordsUpTo.comp (entriesRec hU) (Primrec.list_length.comp (phases.comp Primrec.snd))
  have bodies := choices_rec hU (choices_rec hS (choices_rec hS (choices_rec hU
    (choices_rec hE (choices_rec hS (choices_rec hS hS))))))
  have attach : Primrec₂ (fun (s : A × Tag) (b : Body) => packing.symm (insertTag s.2 b)) :=
    unpack.comp₂ (insert_rec.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  apply (Primrec.list_map bodies attach).of_eq
  intro s
  simp only [map_choices, insertTag, packing]
  rfl

theorem literalMove {r : A → Nat} {tags : A → List Tag} {marks : A → Marks} {u v : A → W}
    (hr : Primrec r) (ht : Primrec tags) (hm : Primrec marks) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => moveB (r a) (tags a) (fun x y => decide ((x,y)∈marks a)) (u a) (v a) := by
  apply Primrec.and.comp (Primrec.and.comp (Primrec.nat_le.comp hr (Primrec.list_length.comp hu)).decide (capCheck hr hu))
  apply anyB (frameList ht hu)
  apply Primrec₂.mk
  apply Primrec.and.comp (validity (hr.comp Primrec.fst) (ht.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd)
  apply anyB (Primrec.const [false,true])
  apply Primrec₂.mk
  apply anyB (wordPool.comp ((hu.comp Primrec.fst).comp Primrec.fst))
  apply Primrec₂.mk
  apply anyB (wordPool.comp (((hu.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst))
  apply Primrec₂.mk
  let C := ((((A × Frame Nat) × Bool) × W) × W)
  have f : Primrec (fun x : C => x.1.1.1.2) := (((Primrec.snd.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst)
  have b : Primrec (fun x : C => x.1.1.2) := ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
  have l : Primrec (fun x : C => x.1.2) := (Primrec.snd.comp Primrec.fst)
  have t : Primrec (fun x : C => x.2) := Primrec.snd
  apply PrimrecPred.decide
  exact PrimrecPred.and
    (Primrec.eq.comp ((((hu.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) (Primrec.list_append.comp (Primrec.list_append.comp l (P455FramePrim.core.comp f b)) t))
    (Primrec.eq.comp ((((hv.comp Primrec.fst).comp Primrec.fst).comp Primrec.fst).comp Primrec.fst) (Primrec.list_append.comp (Primrec.list_append.comp l (P455FramePrim.core.comp f (Primrec.not.comp b))) t))

end P455FrameProof

end

/- Begin Problem455MachineCleanup (from finite-semigroup-identity-bases). -/
section



namespace P455MachineCleanup
open P455MachineLocal P455MachineTable P455PaddedTiles

structure Ordinary (g q : Nat) where
  marker : Fin g
  blank : Fin g
  blank_ne : blank≠marker
  start : Fin q
  delta : Fin q→Fin g→Option (Ins (Fin g) (Fin q))
  keeps : ∀ z a ins, delta z a=some ins → (ins.symbol=marker ↔ a=marker)
  leftSafe : ∀ z ins, delta z marker=some ins → ins.dir≠.left

def old (z : Fin q) : Fin (q+2) := ⟨z.val,by have := z.isLt; omega⟩
def cleanState (q : Nat) : Fin (q+2) := ⟨q,by omega⟩
def acceptState (q : Nat) : Fin (q+2) := ⟨q+1,by omega⟩

def extend (ins : Ins (Fin g) (Fin q)) : Ins (Fin g) (Fin (q+2)) :=
  ⟨old ins.state,ins.symbol,ins.dir⟩

def trans (M : Ordinary g q) (z : Fin (q+2)) (a : Fin g) : Ins (Fin g) (Fin (q+2)) :=
  if h : z.val<q then
    match M.delta ⟨z.val,h⟩ a with
    | none => ⟨cleanState q,a,.stay⟩
    | some i => extend i
  else if z.val=q then
    if a=M.marker then ⟨acceptState q,a,.stay⟩ else ⟨cleanState q,a,.left⟩
  else ⟨acceptState q,a,.stay⟩

theorem old_step (M : Ordinary g q) (z : Fin q) (a : Fin g) : trans M (old z) a =
    match M.delta z a with
    | none => ⟨cleanState q,a,.stay⟩
    | some i => extend i := by simp [trans,old,z.isLt]

theorem clean_step (M : Ordinary g q) (a : Fin g) : trans M (cleanState q) a =
    if a=M.marker then ⟨acceptState q,a,.stay⟩ else ⟨cleanState q,a,.left⟩ := by
  simp [trans,cleanState]

def normalized (M : Ordinary g q) : TM g (q+2) where
  marker := M.marker
  blank := M.blank
  blank_ne := M.blank_ne
  start := old M.start
  accept := acceptState q
  distinct := by intro e; have v := congrArg Fin.val e; change M.start.val=q+1 at v; have := M.start.isLt; omega
  delta := trans M
  keeps := by
    intro z a
    unfold trans
    split
    next bound =>
      cases e : M.delta ⟨z.val,bound⟩ a with
      | none => rfl
      | some i => exact M.keeps _ _ _ e
    next =>
      split
      · split <;> rfl
      · rfl
  leftSafe := by
    intro z
    unfold trans
    split
    next bound =>
      cases e : M.delta ⟨z.val,bound⟩ M.marker with
      | none => simp
      | some i => exact M.leftSafe _ _ e
    next =>
      split <;> simp
  stationary := by simp [trans,acceptState,show ¬q+1<q by omega]

def config₀ (M : Ordinary g q) : Config g q :=
  ⟨fun x=>if x=0 then M.marker else M.blank,0,M.start⟩

def instruction (M : Ordinary g q) (c : Config g q) := M.delta c.state (c.tape c.pos)

def once (M : Ordinary g q) (c : Config g q) : Config g q :=
  match instruction M c with
  | none => c
  | some ins => ⟨writeAt c.tape c.pos ins.symbol,dest ins.dir c.pos,ins.state⟩

def original (M : Ordinary g q) : Nat→Config g q
  | 0 => config₀ M
  | t+1 => once M (original M t)

def stopped (M : Ordinary g q) (t : Nat) := instruction M (original M t)=none

def lift (c : Config g q) : Config g (q+2) := ⟨c.tape,c.pos,old c.state⟩

theorem simulates (M : Ordinary g q) (t : Nat) (prior : ∀ j,j<t→¬stopped M j) :
    run (normalized M) t=lift (original M t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have now := prior t (by omega)
    change step (normalized M) (run (normalized M) t) = lift (once M (original M t))
    rw [ih (fun j lt=>prior j (by omega))]
    cases eq : instruction M (original M t) with
    | none => exact (now eq).elim
    | some ins =>
      have instr : trans M (old (original M t).state) ((original M t).tape (original M t).pos)=extend ins := by
        rw [old_step]; change (match instruction M (original M t) with | none => _ | some i => extend i) = _
        rw [eq]
      simp [step,normalized,lift,instr,once,eq,extend]

theorem eventually_clean (M : Ordinary g q) (p : Nat) :
    ∀ t, (run (normalized M) t).pos=p → (run (normalized M) t).state=cleanState q →
      ∃ s,Genuine (normalized M) s := by
  induction p with
  | zero =>
    intro t pos state
    have marker := (marker_iff (normalized M) t 0).mpr rfl
    change (run (normalized M) t).tape 0=M.marker at marker
    refine ⟨t+1,?_⟩
    change dest (trans M _ _).dir _=0 ∧ (trans M _ _).state=acceptState q
    rw [state,pos,marker,clean_step]
    simp [dest]
  | succ p ih =>
    intro t pos state
    have neq : (run (normalized M) t).tape (p+1)≠M.marker := by
      intro e; have z := (marker_iff (normalized M) t (p+1)).mp e; omega
    apply ih (t+1)
    · change dest (trans M _ _).dir _=p
      rw [state,pos,clean_step,if_neg neq]; simp [dest]
    · change (trans M _ _).state=cleanState q
      rw [state,pos,clean_step,if_neg neq]

theorem first_stop (M : Ordinary g q) (t : Nat) (h : stopped M t) :
    ∃ j, stopped M j ∧ (∀ i,i<j→¬stopped M i) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases early : ∃ i,i<t ∧ stopped M i
    · obtain ⟨i,lt,yes⟩ := early; exact ih i lt yes
    · exact ⟨t,h,fun i lt st=>early ⟨i,lt,st⟩⟩

theorem halts_iff_genuine (M : Ordinary g q) :
    (∃ t,stopped M t) ↔ ∃ s,Genuine (normalized M) s := by
  constructor
  · rintro ⟨t,yes⟩
    obtain ⟨j,st,prior⟩ := first_stop M t yes
    have exactAt := simulates M j prior
    have instr : trans M (old (original M j).state) ((original M j).tape (original M j).pos) =
        ⟨cleanState q,(original M j).tape (original M j).pos,.stay⟩ := by
      rw [old_step]; unfold stopped instruction at st; rw [st]
    apply eventually_clean M (original M j).pos (j+1)
    · change (step (normalized M) (run (normalized M) j)).pos=_
      rw [exactAt]; simp [normalized,step,lift,instr,dest]
    · change (step (normalized M) (run (normalized M) j)).state=_
      rw [exactAt]; simp [normalized,step,lift,instr]
  · rintro ⟨s,_,accept⟩
    apply Classical.byContradiction
    intro none
    have eq := simulates M s (fun j _ h=>none ⟨j,h⟩)
    rw [eq] at accept
    have indices := congrArg Fin.val accept
    change (original M s).state.val=q+1 at indices
    have := (original M s).state.isLt; omega

/-- Compilation targets the very same numerical tile system as the word
testers. The halt may occur at *any* tape position, including at time zero. -/
theorem halts_iff_trace (M : Ordinary g q) : (∃ t,stopped M t) ↔
    ∃ w s, Nonempty (AcceptingTrace (compile (normalized M)) w s) :=
  (halts_iff_genuine M).trans (trace_iff (normalized M))

theorem halts_iff_rectangles (M : Ordinary g q) : (∃ t,stopped M t) ↔
    ∃ w, ∀ k, ∃ h, 1<h ∧ k<2*(w*h) ∧ Nonempty (Rectangle (compile (normalized M)) w h) :=
  (halts_iff_genuine M).trans (rectangles_iff (normalized M))

end P455MachineCleanup

end

/- Begin Problem455OriginalTerminal (from finite-semigroup-identity-bases). -/
section

/- Endpoint obstruction in the actual original source word after all gap
   variables of the smaller rule have been expanded. -/
namespace P455OriginalTerminal
open Problem455.Slots P455Witness P455Retained P455TerminalTransfer

/-- Keep the identical five selected output names and the identical five
    donor variables when an overflow obstruction is taken back to the
    original word. Deficiency already gives a contradiction. -/
theorem expand {r : Nat} {v : Word} {e h : Nat → Word} {kept : Nat → Prop} {x i : Nat}
    (exp : Expansion v e kept) (hr : 1 < r) (kx : kept x)
    (d : SlotDefect) (small : Lift v h x i r d) :
    Lift (v.flatMap e) h x i r d := by
  cases d with
  | deficient a => exact small
  | overflow xs =>
    obtain ⟨assign,len,nd,valid⟩ := small
    refine ⟨assign,len,nd,?_⟩
    intro a ha
    obtain ⟨obs,ha',cnt⟩ := valid a ha
    have used : assign a ∈ v := List.count_pos_iff.mp (by omega)
    have keep : kept (assign a) := by
      apply Classical.byContradiction
      intro gap
      have := (exp.gaps (assign a) used gap).1
      omega
    have hx : assign a ∈ e (assign a) := by rw [exp.literal _ used keep]; simp
    exact ⟨exp.in_original_slot x i _ kx obs _ hx,ha',(exp.count_eq _ (fun _ h => h) _ keep).trans cnt⟩

end P455OriginalTerminal

end

/- Begin Problem455CompressedFrame (from finite-semigroup-identity-bases). -/
section



namespace P455CompressedFrame
open P455Closure P455Compression P455Uncrossed

theorem prepend_cut (a x : Nat) (cs tail : List Piece) :
    prependOutside a (cs ++ .literal x :: tail) =
      prependOutside a cs ++ .literal x :: tail := by
  cases cs with
  | nil => rfl
  | cons p cs => cases p <;> rfl

theorem pieces_cut (names u v : W) (x : Nat) (hx : x ∈ names) :
    pieces names (u ++ x :: v) = pieces names u ++ .literal x :: pieces names v := by
  induction u with
  | nil => simp [pieces,hx]
  | cons a u ih =>
    by_cases k : a ∈ names
    · simp [pieces,k,ih]
    · simp [pieces,k,ih,prepend_cut]

theorem code_append (n : Nat) (p q : List Piece) :
    code n (p ++ q) = code n p ++ code (n+p.length) q := by
  induction p generalizing n with
  | nil => simp [code]
  | cons e p ih => cases e <;> simp [code,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def enc (names : W) (n : Nat) (w : W) := code n (pieces names w)
def span (names w : W) := (pieces names w).length
theorem enc_cut {names : W} {x : Nat} (hx : x ∈ names) (n : Nat) (u v : W) :
    enc names n (u ++ x :: v) = enc names n u ++ x :: enc names (n+span names u+1) v := by
  simp only [enc,span,pieces_cut _ _ _ _ hx,code_append,code]

theorem enc_cons {names : W} {x : Nat} (hx : x ∈ names) (n : Nat) (v : W) :
    enc names n (x :: v) = x :: enc names (n+1) v := by simp [enc,pieces,hx,code]

def pick (x y : Nat) (b : Bool) := if b then y else x
def middleWord (x y : Nat) (es : List (W × Bool)) : W :=
  es.flatMap fun e => e.1 ++ [pick x y e.2]

def encodeMiddle (names : W) (n : Nat) : List (W × Bool) → List (W × Bool)
  | [] => []
  | (u,b)::es => (enc names n u,b) :: encodeMiddle names (n+span names u+1) es

def finish (names : W) (n : Nat) : List (W × Bool) → Nat
  | [] => n
  | (u,_)::es => finish names (n+span names u+1) es

theorem enc_middle {names : W} {x y : Nat} (hx : x ∈ names) (hy : y ∈ names)
    (n : Nat) (es : List (W × Bool)) (tail : W) :
    enc names n (middleWord x y es ++ tail) =
      middleWord x y (encodeMiddle names n es) ++ enc names (finish names n es) tail := by
  induction es generalizing n with
  | nil => simp [middleWord,encodeMiddle,finish]
  | cons e es ih =>
    obtain ⟨gap,b⟩ := e
    have hk : pick x y b ∈ names := by cases b <;> simp [pick,hx,hy]
    change enc names n (((gap ++ [pick x y b]) ++ middleWord x y es) ++ tail) =
      (((enc names n gap ++ [pick x y b]) ++ middleWord x y (encodeMiddle names _ es)) ++
      enc names (finish names _ es) tail)
    simp only [List.append_assoc,List.singleton_append,enc_cut hk,ih,List.cons_append,List.nil_append]

theorem mid_tags (names : W) (n : Nat) (es : List (W × Bool)) :
    (encodeMiddle names n es).map Prod.snd = es.map Prod.snd := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih => cases e; simp [encodeMiddle,ih]

theorem singleton_mid (f : Frame Nat) {x y : Nat} (hp : f.p = [x]) (hq : f.q = [y]) :
    f.mid = middleWord x y f.middle := by
  unfold Frame.mid middleWord
  congr 1
  funext e
  cases e.2 <;> simp [hp,hq,pick]

def firstSuffix (f : Frame Nat) (l : W) (x y : Nat) :=
  l ++ [x,x,y,x,y,y] ++ middleWord x y f.middle ++ f.beforeMutable

def lastSuffix (f : Frame Nat) (k : W) (x y : Nat) :=
  f.beforeFinalP ++ x :: (f.beforeFinalQ ++ y :: k)

theorem literal_pair (f : Frame Nat) (l k : W) {x y : Nat} (hp : f.p = [x])
    (hq : f.q = [y]) (b : Bool) :
    side f l k b = firstSuffix f l x y ++ pick x y b :: pick x y (!b) :: lastSuffix f k x y := by
  cases b <;> simp [side,Frame.core,Frame.early,Frame.pair,firstSuffix,lastSuffix,hp,hq,
    singleton_mid f hp hq,pick,List.append_assoc]

theorem sum_append (a b : W) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem same_base (f : Frame Nat) (l k names : W) {x y : Nat} (hp : f.p = [x])
    (hq : f.q = [y]) (b : Bool) :
    base (side f l k b) names = base (side f l k false) names := by
  cases b <;> simp [literal_pair f l k hp hq,base,sum_append,pick,Nat.add_comm,
    Nat.add_left_comm,Nat.add_assoc]

def make (f : Frame Nat) (names : W) (x y head : Nat) : Frame Nat :=
  let n := finish names head f.middle
  let p := n+span names f.beforeMutable+2
  { pHead := x, pTail := [], qInit := [], qLast := y, tag := f.tag,
    middle := encodeMiddle names head f.middle, beforeMutable := enc names n f.beforeMutable,
    beforeFinalP := enc names p f.beforeFinalP,
    beforeFinalQ := enc names (p+span names f.beforeFinalP+1) f.beforeFinalQ }

theorem enc_frame (f : Frame Nat) (l k names : W) {x y : Nat} (hx : x ∈ names)
    (hy : y ∈ names) (hp : f.p = [x]) (hq : f.q = [y]) (start : Nat) :
    let head := start+span names l+6
    let n := finish names head f.middle
    let p := n+span names f.beforeMutable+2
    let q := p+span names f.beforeFinalP+1
    let g := make f names x y head
    ∀ b, enc names start (side f l k b) =
      side g (enc names start l) (enc names (q+span names f.beforeFinalQ+1) k) b := by
  dsimp only
  intro b
  let head := start+span names l+6
  let g := make f names x y head
  have gp : g.p = [x] := rfl
  have gq : g.q = [y] := rfl
  change _ = side g _ _ b
  cases b <;>
    simp only [literal_pair f l k hp hq,literal_pair g _ _ gp gq,firstSuffix,lastSuffix,
      pick,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
      List.append_assoc,List.cons_append,List.nil_append] <;>
    rw [enc_cut hx,enc_cons hx,enc_cons hy,enc_cons hx,enc_cons hy,enc_cons hy,
      enc_middle hx hy] <;>
    first
    | rw [enc_cut hx,enc_cons hy,enc_cut hx,enc_cut hy]
    | rw [enc_cut hy,enc_cons hx,enc_cut hx,enc_cut hy]
  all_goals rfl

theorem lookup_congr (pre p q : List Piece)
    (same : ∀ n, lookup n p = lookup n q) (n : Nat) :
    lookup n (pre ++ p) = lookup n (pre ++ q) := by
  induction pre generalizing n with
  | nil => exact same n
  | cons c cs ih =>
    cases c with
    | literal a => exact ih (n+1)
    | gap w => funext a; simp [lookup,congrFun (ih (n+1)) a]

/-- Both smaller words use the same expansion, including corresponding gap
    variables on either side of the mutable pair. -/
theorem same_expansion (f : Frame Nat) (l k names : W) {x y : Nat} (hx : x ∈ names)
    (hy : y ∈ names) (hp : f.p = [x]) (hq : f.q = [y]) (b : Bool) :
    expand (side f l k b) names = expand (side f l k false) names := by
  unfold expand
  rw [same_base f l k names hp hq b]
  cases b with
  | false => rfl
  | true =>
    rw [literal_pair f l k hp hq true,literal_pair f l k hp hq false]
    simp only [pick,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,
      pieces_cut _ _ _ _ hx,pieces_cut _ _ _ _ hy,pieces,hx,hy,if_true]
    apply lookup_congr
    intro n
    rfl

/-- For any common retained list containing x and y, both canonical shorter
    words form one common valid literal singleton frame with equal contexts.
    Its one expansion simultaneously recovers the two original words. -/
theorem canonical_pair {r allow} (f : Frame Nat) (l k names : W) {x y : Nat}
    (hx : x ∈ names) (hy : y ∈ names) (hp : f.p = [x]) (hq : f.q = [y])
    (valid : f.Valid r allow (fun _ _ => False)) (origBit : Bool)
    (cap : Cap r (side f l k origBit)) :
    ∃ (g : Frame Nat) (left right : W),
      g.p = [x] ∧ g.q = [y] ∧ g.Valid r allow (fun _ _ => False) ∧
      (∀ b, small (side f l k b) names = side g left right b) ∧
      (∀ b, (side g left right b).flatMap (expand (side f l k origBit) names) = side f l k b) := by
  let start := base (side f l k false) names
  let head := start+span names l+6
  let n := finish names head f.middle
  let p := n+span names f.beforeMutable+2
  let q := p+span names f.beforeFinalP+1
  let g := make f names x y head
  let left := enc names start l
  let right := enc names (q+span names f.beforeFinalQ+1) k
  have gp : g.p = [x] := rfl
  have gq : g.q = [y] := rfl
  have eq (b : Bool) : small (side f l k b) names = side g left right b := by
    unfold small
    rw [same_base f l k names hp hq b]
    exact enc_frame f l k names hx hy hp hq start b
  have bound : Cap r (side g left right origBit) := by
    rw [← eq]
    apply (canonical (side f l k origBit) names).small_cap (by have := valid.1; omega)
    rw [recover]
    exact cap
  have v : g.Valid r allow (fun _ _ => False) := by
    apply g.valid_of_capped_shape valid.1 valid.2.1 _ _ _ _ _ origBit left right bound
    · exact (mid_tags names head f.middle).trans valid.2.2.1
    · simpa only [gp,← hp] using valid.2.2.2.1
    · simpa only [gq,← hq] using valid.2.2.2.2.1
    · simpa only [gp,gq,← hp,← hq] using valid.2.2.2.2.2.1
    · simp
  refine ⟨g,left,right,gp,gq,v,eq,?_⟩
  intro b
  rw [← eq,(same_expansion f l k names hx hy hp hq origBit).trans
    (same_expansion f l k names hx hy hp hq b).symm]
  exact recover _ _

end P455CompressedFrame

end

/- Begin Problem455DefectRename (from finite-semigroup-identity-bases). -/
section



namespace P455DefectRename
open P455Witness P455Paths P455ContactLift P455SourceFamilies
open P455ContactReflection P455PortReflection P455DefectProjection Problem455.Slots

def decode (keep : W) (i : Nat) : Nat := (keep[i]?).getD 0

theorem decode_idx (keep : W) {a : Nat} (h : a ∈ keep) : decode keep (keep.idxOf a) = a := by
  induction keep with
  | nil => contradiction
  | cons b keep ih =>
    by_cases eq : b = a
    · subst b; simp [decode]
    · have ha : a ∈ keep := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [decode,List.idxOf_cons,cond_eq_if,beq_iff_eq,eq] using ih ha

theorem decode_map {keep w : W} (hs : ∀ a ∈ w, a ∈ keep) :
    (w.map keep.idxOf).map (decode keep) = w := by
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left (fun a ha => decode_idx keep (hs a ha))
    _ = w := List.map_id w

def extend (keep : W) (a : Nat) := if a ∈ keep then keep.idxOf a else keep.length + a

theorem extend_inj (keep : W) {a b : Nat} (h : extend keep a = extend keep b) : a = b := by
  by_cases ha : a ∈ keep <;> by_cases hb : b ∈ keep <;> simp only [extend,ha,hb,if_true,if_false] at h
  · simpa only [decode_idx keep ha, decode_idx keep hb] using congrArg (decode keep) h
  · have := List.idxOf_lt_length_of_mem ha; omega
  · have := List.idxOf_lt_length_of_mem hb; omega
  · omega

abbrev Injects (d : Nat → Nat) := ∀ {a b}, d a = d b → a = b

theorem select_map_inj (d : Nat → Nat) (inj : Injects d) (keep w : W) :
    select (keep.map d) (w.map d) = (select keep w).map d := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have iff : d a ∈ keep.map d ↔ a ∈ keep := by
      constructor
      · intro h; obtain ⟨b,hb,eq⟩ := List.mem_map.mp h; exact inj eq ▸ hb
      · exact List.mem_map_of_mem
    by_cases ha : a ∈ keep <;> simp_all [select]

theorem kept {keep w : W} {a : Nat} (h : a ∈ select keep w) : a ∈ keep := by
  simpa using (List.mem_filter.mp h).2

theorem extend_map {keep w : W} (hs : ∀ a ∈ w, a ∈ keep) :
    w.map (extend keep) = w.map keep.idxOf :=
  List.map_congr_left (fun a ha => by simp [extend, hs a ha])

theorem binary_select_map (keep w : W) {x y : Nat} (hx : x ∈ keep) (hy : y ∈ keep) :
    (select [x,y] w).map keep.idxOf =
    select [keep.idxOf x,keep.idxOf y] ((select keep w).map keep.idxOf) := by
  have h := select_map_inj (extend keep) (extend_inj keep) [x,y] (select keep w)
  rw [select_sub keep [x,y] w (by simpa using And.intro hx hy),
      extend_map (fun _ ha => kept ha),
      extend_map (keep := keep) (w := select [x,y] w) (by
        intro a ha; have hxy : a = x ∨ a = y := by simpa using kept ha
        rcases hxy with rfl|rfl <;> assumption)] at h
  simpa [extend,hx,hy] using h.symm

theorem count_rename (d : Nat → Nat) (inj : Injects d) (w : W) (a : Nat) :
    (w.map d).count (d a) = w.count a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [ih]
    · have ne : d b ≠ d a := fun e => eq (inj e)
      simp [eq,ne,ih, List.count_cons, beq_iff_eq]

theorem cap_rename {r w} (d : Nat → Nat) (inj : Injects d) (cp : P455Closure.Cap r w) :
    P455Closure.Cap r (w.map d) := by
  intro a
  by_cases mem : a ∈ w.map d
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    simpa only [count_rename d inj] using cp b
  · simp [List.count_eq_zero.mpr mem]

theorem rename_sees (d : Nat → Nat) (inj : Injects d) {w pat} (obs : sees w pat) :
    sees (w.map d) (pat.map (eventMap d)) := by
  unfold sees events at *
  rw [← stamp_map d w w (fun _ => 0) (fun _ => 0) (fun _ h => h) (fun _ _ _ _ h => inj h) (fun _ _ => rfl)]
  exact obs.map _

theorem rename_order {r allow src dst w} (d : Nat → Nat) (inj : Injects d) (pat : List Event)
    (h : Holds r allow src w (.order pat)) :
    Holds r allow dst (w.map d) (.order (pat.map (eventMap d))) := by
  refine ⟨?_,rename_sees d inj h.2⟩
  intro e he; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he; exact h.1 f hf

theorem rename_pattern (d : Nat → Nat) (inj : Injects d) {w a b tag bit}
    (h : select [a,b] w = profile a b tag bit) :
    select [d a,d b] (w.map d) = profile (d a) (d b) tag bit := by
  rw [← map_profile d a b tag bit, ← h, ← select_map_inj d inj [a,b] w]
  rfl

theorem rename_marked {r allow src w} (d : Nat → Nat) (inj : Injects d) (n : Node) (bit : Bool)
    (h : Holds r allow src w (markedNode n bit)) :
    Holds r allow (markNode (sendNode d n)) (w.map d) (markedNode (sendNode d n) bit) :=
  ⟨fun e => h.1 (inj e),h.2.1,h.2.2.1,.inl ⟨rfl,rfl⟩,rename_pattern d inj h.2.2.2.2⟩

theorem rename_record {r allow src dst w a b tag} (d : Nat → Nat) (inj : Injects d)
    (h : Holds r allow src w (.record a b tag)) :
    Holds r allow dst (w.map d) (.record (d a) (d b) tag) := by
  obtain ⟨ne,len,ok,bit,pr⟩ := h
  exact ⟨fun e => ne (inj e),len,ok,bit,rename_pattern d inj pr⟩

theorem rename_contact {r allow src dst w} (d : Nat → Nat) (inj : Injects d) (a b : Nat) (c : ContactChoice)
    (h : Holds r allow src w (contact r a b c)) :
    Holds r allow dst (w.map d) (contact r (d a) (d b) c) := by
  cases c with
  | record tag rev => cases rev <;> exact rename_record d inj h
  | port phase rev =>
    obtain ⟨ab,ac,bc,early,obs,last⟩ := h
    refine ⟨fun e => ab (inj e),(count_rename d inj w a).trans ac,(count_rename d inj w b).trans bc,?_,?_,last⟩
    · rcases early with ⟨h,_⟩|⟨h,_⟩
      · exact .inl ⟨rename_order d inj [(a,2),(b,0)] h,True.intro⟩
      · exact .inr ⟨rename_order d inj [(b,2),(a,0)] h,True.intro⟩
    · cases rev <;> exact rename_order d inj _ obs

theorem rename_walk {r allow src dst w} (d : Nat → Nat) (inj : Injects d) (a : Nat) (p : List Step)
    (h : Walk r allow src w a p) :
    Walk r allow dst (w.map d) (d a) (relabel d p) := by
  induction p generalizing a with
  | nil => trivial
  | cons bc p ih => exact ⟨rename_contact d inj a bc.1 bc.2 h.1,ih _ h.2⟩

theorem rename_deficient {r allow w} (d : Nat → Nat) (inj : Injects d) (s : SlotCertificate)
    (b : Nat) (kind : s.defect = .deficient b) (h : Holds r allow (markNode s.anchor) w (s.query r)) :
    Holds r allow (markNode (sendSlot d s).anchor) (w.map d) ((sendSlot d s).query r) := by
  obtain ⟨len,walk,term⟩ := slot_route s h
  let start := picked s
  have start' : picked (sendSlot d s) = d start := by
    cases side : s.startAtMate <;> simp [sendSlot,picked,sendNode,start,side]
  rw [kind] at term
  obtain ⟨⟨slot,j,seen⟩,cnt⟩ := term
  refine ⟨rename_marked d inj s.anchor s.bit h.1,by simpa [sendSlot,relabel,P455Witness.Holds] using len,?_,True.intro⟩
  apply (route_iff ..).mpr
  change Walk _ _ _ _ (picked (sendSlot d s)) (relabel d s.steps) ∧ Holds _ _ _ _
    (terminalSlot r (endpoint (picked (sendSlot d s)) (relabel d s.steps)) s.terminalIndex (sendDefect d s.defect))
  rw [start',endpoint_relabel,kind]
  exact ⟨rename_walk d inj start s.steps walk,⟨slot,j,rename_sees d inj seen⟩,by simpa only [Holds,count_rename d inj] using cnt⟩

theorem canonical_defect {r allow mark u} (cap : P455Closure.Cap r u) (n : Node) (bit side : Bool)
    (t i bad : Nat) (anchor : Holds r allow (markNode n) u (markedNode n bit))
    (near : Near r allow mark u (if side then n.mate else n.owner) t 6)
    (slot : slotStart i) (occ : occupies u t i bad) (deficient : u.count bad < r) :
    ∃ (keep : W) (s : SlotCertificate), keep.length ≤ 9 ∧ n.owner ∈ keep ∧ n.mate ∈ keep ∧
      s.anchor.owner = keep.idxOf n.owner ∧ s.anchor.mate = keep.idxOf n.mate ∧ s.bit = bit ∧
      s.defect = .deficient (keep.idxOf bad) ∧ (∀ a ∈ (select keep u).map keep.idxOf, a < 9) ∧
      P455Closure.Cap r ((select keep u).map keep.idxOf) ∧
      Holds r allow (markNode s.anchor) ((select keep u).map keep.idxOf) (s.query r) := by
  obtain ⟨keep,s,len,ho,hm,hb,kind,anc,bs,cp,h⟩ :=
    bounded_defect_kind cap n bit side t i bad anchor near slot occ deficient
  let d := extend keep
  have mapEq := extend_map (keep := keep) (w := select keep u) (fun _ ha => kept ha)
  have valid := rename_deficient d (extend_inj keep) s bad kind (by simpa only [anc] using h)
  refine ⟨keep,sendSlot d s,len,ho,hm,by simp [sendSlot,sendNode,d,extend,anc,ho],
    by simp [sendSlot,sendNode,d,extend,anc,hm],bs,by simp [sendSlot,sendDefect,kind,d,extend,hb],?_,?_,?_⟩
  · intro a ha; obtain ⟨b,bm,rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (kept bm)) len
  · rw [← mapEq]; exact cap_rename d (extend_inj keep) cp
  · rw [← mapEq]; exact valid

end P455DefectRename

end

/- Begin Problem455BlockSeparators (from finite-semigroup-identity-bases). -/
section

 
namespace P455BlockSeparators
open P455Witness Problem455.Slots Problem455Swap

/-- A directed path of the literal repeated bigrams. -/
inductive Directed (e : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (a) : Directed e a a
  | snoc {a b c} : Directed e a b → e b c → Directed e a c

theorem prepend {e a b c} (h : e a b) (p : Directed e b c) : Directed e a c := by
  induction p with
  | refl => exact .snoc (.refl _) h
  | snoc _ last ih => exact .snoc ih last

theorem split_first {e a b} (p : Directed e a b) :
    a = b ∨ ∃ c, e a c ∧ Directed e c b := by
  induction p with
  | refl => exact .inl rfl
  | @snoc y z _ last ih =>
    rcases ih with eq|⟨c,first,rest⟩
    · exact .inr ⟨z, eq ▸ last,.refl z⟩
    · exact .inr ⟨c,first,.snoc rest last⟩

theorem orient {e a b} (outgoing : ∀ {x y z}, e x y → e x z → y = z)
    (incoming : ∀ {x y z}, e y x → e z x → y = z) (p : Joined e a b) :
    Directed e a b ∨ Directed e b a := by
  induction p with
  | refl => exact .inl (.refl _)
  | @extend y z prev h ih =>
    rcases ih with f|b
    · rcases h with f'|b'
      · exact .inl (.snoc f f')
      · cases f with
        | refl => exact .inr (.snoc (.refl _) b')
        | snoc rest last => exact .inl (incoming last b' ▸ rest)
    · rcases h with f'|b'
      · rcases split_first b with eq|⟨c,first,rest⟩
        · exact .inl (eq ▸ Directed.snoc (.refl _) f')
        · exact .inr (outgoing first f' ▸ rest)
      · exact .inr (prepend b' b)

theorem directed_of_same {r w a b} (hr : 0 < r) (cap : P455Closure.Cap r w)
    (same : SameBlock r w a b) : Directed (Link r w) a b ∨ Directed (Link r w) b a := by
  apply orient _ _ same.2.2
  · intro x y z xy xz
    apply Classical.byContradiction; intro ne
    have h := out_bound x y z ne w
    rw [show bigram x y w = r from xy,show bigram x z w = r from xz,Problem455BlockBridge.occ_count] at h
    have hx := cap x; omega
  · intro x y z yx zx
    apply Classical.byContradiction; intro ne
    have h := Nat.le_trans (in_bound y z x ne w) (tail_occ_le x w)
    rw [show bigram y x w = r from yx,show bigram z x w = r from zx,Problem455BlockBridge.occ_count] at h
    have hx := cap x; omega

/-- Suffixes starting at each occurrence, listed in word order. -/
def rows (a : Nat) : W → List W
  | [] => []
  | b :: w => if a = b then (b :: w) :: rows a w else rows a w

theorem rows_length (a : Nat) (w : W) : (rows a w).length = w.count a := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases eq : a = b <;> simp_all [rows,List.count_cons,beq_iff_eq,Ne.symm]

/-- Each row can be shifted exactly one position across a repeated
link. This includes equality of the entire remaining suffix, rather
than a numerical comparison of positions. -/
def edgeRows (a b : Nat) : W → List W
  | [] => []
  | c :: w => if c = a ∧ w.head? = some b then w :: edgeRows a b w else edgeRows a b w

theorem edgeRows_length (a b : Nat) (w : W) : (edgeRows a b w).length = bigram a b w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases test : c = a ∧ w.head? = some b <;> simp [edgeRows,bigram,hit,test,ih,Nat.add_comm]

theorem edge_sub_left (a b : Nat) (w : W) :
    ((edgeRows a b w).map (List.cons a)).Sublist (rows a w) := by
  induction w with
  | nil => exact .slnil
  | cons c w ih =>
    by_cases k : c = a
    · subst c
      by_cases h : w.head? = some b
      · simpa [edgeRows,rows,h] using ih.cons₂ (a::w)
      · simpa [edgeRows,rows,h] using ih.cons (a::w)
    · simpa [rows,edgeRows,k,Ne.symm k] using ih

theorem edge_sub_right (a b : Nat) (w : W) :
    (edgeRows a b w).Sublist (rows b w.tail) := by
  induction w with
  | nil => exact .slnil
  | cons c w ih =>
    cases w with
    | nil => simp [rows,edgeRows]
    | cons x t =>
      by_cases mem : x = b
      · subst x
        by_cases yes : c = a
        · simpa [rows,edgeRows,yes] using ih.cons₂ (b::t)
        · simpa [rows,edgeRows,yes] using ih.cons (b::t)
      · simpa [rows,edgeRows,mem,Ne.symm mem] using ih

theorem link_rows {r a b w} (cap : P455Closure.Cap r w) (link : Link r w a b) :
    rows a w = (rows b w).map (List.cons a) := by
  have l := edge_sub_left a b w
  have f := edge_sub_right a b w
  have s : (rows b w.tail).Sublist (rows b w) := by
    cases w with
    | nil => exact .slnil
    | cons x t =>
      by_cases eq : b=x
      · simp [rows,eq]
      · simp [rows,eq]
  have t := f.trans s
  have len : (edgeRows a b w).length = r := (edgeRows_length ..).trans link
  have e := t.eq_of_length_le (by rw [rows_length,len]; exact cap b)
  have g := l.eq_of_length_le (by rw [List.length_map,rows_length,len]; exact cap a)
  rw [← g,e]

theorem directed_prefix {r w a b} (cap : P455Closure.Cap r w) (p : Directed (Link r w) a b) :
    ∃ pre : W, rows a w = (rows b w).map (pre ++ ·) := by
  induction p with
  | refl => exact ⟨[],by simp⟩
  | @snoc y z prev edge ih =>
    obtain ⟨pre,h⟩ := ih
    refine ⟨pre ++ [y],?_⟩
    rw [h,link_rows cap edge,List.map_map]
    apply List.map_congr_left
    intro row _; simp


theorem row_head {a : Nat} {w row : W} (h : row ∈ rows a w) : row.head? = some a := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    by_cases eq : a=x
    · subst x; rcases (show row = a::w ∨ row ∈ rows a w by simpa [rows] using h) with rfl|old
      · rfl
      · exact ih old
    · exact ih (by simpa [rows,eq] using h)

theorem all_next {w : W} (a b : Nat)
    (h : ∀ z ∈ rows a w, z.tail.head? = some b) : bigram a b w = w.count a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases eq : x=a
    · subst x
      have next := h (a::w) (by simp [rows])
      have recProof := ih (fun z hz => h z (by simp [rows,hz]))
      simp [bigram,hit,show w.head? = some b from next,recProof,Nat.add_comm]
    · have recProof := ih (fun z hz => h z (by simp [rows,Ne.symm eq,hz]))
      simp [bigram,hit,eq,recProof,List.count_cons,beq_iff_eq]

theorem directed_of_prefix {r w b} (hr : 0 < r) (cap : P455Closure.Cap r w)
    (cb : w.count b = r) (pre : W) (a : Nat)
    (eq : rows a w = (rows b w).map (pre ++ ·)) : Directed (Link r w) a b := by
  have non : rows b w ≠ [] := by
    intro z; have h := rows_length b w; rw [z,cb] at h; simp at h; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ non
  induction pre generalizing a with
  | nil =>
    have e : rows a w = rows b w := by simpa using eq
    have ma := row_head (e ▸ hz : z ∈ rows a w)
    exact (show a=b by simpa [row_head hz] using ma.symm) ▸ Directed.refl _
  | cons c p ih =>
    have ma := row_head (w := w) (a := a) (row := (c::p)++z)
      (eq ▸ List.mem_map_of_mem hz)
    have ac : c=a := by simpa using ma
    subst c
    let next := p.head?.getD b
    have all (v) (hv : v ∈ rows b w) : (p ++ v).head? = some next := by
      cases p with
      | nil => simpa [next] using row_head hv
      | cons x xs => rfl
    have ct : w.count a = r := by simpa [rows_length,cb] using congrArg List.length eq
    have li : Link r w a next := by
      apply Eq.trans _ ct; apply all_next
      intro t ht
      rw [eq] at ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact all v hv
    apply prepend li
    apply ih
    have strip := congrArg (List.map List.tail) ((link_rows cap li).symm.trans eq)
    simpa [List.map_map,Function.comp_def] using strip

theorem directed_joined {e a b} (p : Directed e a b) : Joined e a b := by
  induction p with
  | refl => exact .refl _
  | snoc _ last ih => exact .extend ih (.inl last)

theorem reversed_joined {e a b} (p : Directed e a b) : Joined e b a := by
  induction p with
  | refl => exact .refl _
  | snoc _ last ih =>
    have cat {x y z} (p : Joined e x y) (q : Joined e y z) : Joined e x z := by
      induction q with
      | refl => exact p
      | extend _ t j => exact .extend j t
    exact cat (.extend (.refl _) (.inr last)) ih

theorem project_rows (keep : W) {a : Nat} (ha : a ∈ keep) (w : W) :
    rows a (select keep w) = (rows a w).map (select keep) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases eq : a=b
    · subst b; simp [rows,select,ha,ih] at *
    · by_cases hb : b ∈ keep <;> simp [rows,select,ha,hb,eq,ih] at *


theorem pair_ext {w v : W} (pairs : ∀ c d : Nat, select [c,d] w = select [c,d] v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simpa [select] using pairs b b
  | cons a w ih =>
    cases v with
    | nil => simpa [select] using pairs a a
    | cons b v =>
      have eq : a = b := by simpa [select] using congrArg List.head? (pairs a b)
      subst b
      apply congrArg (List.cons a)
      apply ih
      intro c d
      by_cases ac : a = c <;> by_cases ad : a = d <;> simpa [select,ac,ad] using pairs c d

theorem rowmaps_ext {as bs : List W} (pairs : ∀ c d : Nat,
    as.map (select [c,d]) = bs.map (select [c,d])) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with
           | nil => rfl
           | cons b bs => simpa using pairs 0 0
  | cons a as ih =>
    cases bs with
    | nil => simpa using pairs 0 0
    | cons b bs =>
      have h (c d) := List.cons.inj (show select [c,d] a :: as.map (select [c,d]) =
        select [c,d] b :: bs.map (select [c,d]) from pairs c d)
      exact List.cons.injEq _ _ _ _ |>.mpr ⟨pair_ext fun c d => (h c d).1,ih fun c d => (h c d).2⟩

theorem row_suffix {a : Nat} {w row : W} (m : row ∈ rows a w) : row <:+ w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    by_cases eq : a=x
    · subst x; rcases (show row = a::w ∨ row ∈ rows a w by simpa [rows] using m) with rfl|old
      · exact List.suffix_refl _
      · exact (ih old).trans (List.suffix_cons _ _)
    · exact (ih (by simpa [rows,eq] using m)).trans (List.suffix_cons _ _)

theorem project_prefix (keep : W) (pre : W) (bs : List W) :
    (bs.map (pre ++ ·)).map (select keep) =
    (bs.map (select keep)).map (select keep pre ++ ·) := by
  simp [List.map_map, Function.comp_def, select, List.filter_append]

/-- A putative merger in every extension of some two extra names
    recovers an actual directed repeated block in the original word.
    The orientation is fixed by the first rows in the original word. -/
theorem reconstruct {r w a b} (hr : 0 < r) (cp : P455Closure.Cap r w)
    (cb : w.count b = r) (ne : a ≠ b) (A B : W) (As Bs : List W)
    (aa : rows a w = A::As) (bb : rows b w = B::Bs) (pre : W) (first : A = pre ++ B)
    (merges : ∀ c d : Nat, ∃ keep : W, a ∈ keep ∧ b ∈ keep ∧ c ∈ keep ∧ d ∈ keep ∧
        SameBlock r (select keep w) a b) : Directed (Link r w) a b := by
  have ma : A ∈ rows a w := by simp [aa]
  have mb : B ∈ rows b w := by simp [bb]
  have headA := row_head ma
  have headB := row_head mb
  have pre_head : pre.head? = some a := by
    cases pre with
    | nil => simp_all
    | cons x p => simpa [first] using headA
  apply directed_of_prefix hr cp cb pre
  apply rowmaps_ext
  intro c d
  obtain ⟨keep,ha,hb,hc,hd,sm⟩ := merges c d
  have not_empty : select keep pre ≠ [] := by
    cases pre with
    | nil => contradiction
    | cons x p =>
      have eq : x=a := by simpa using pre_head
      simp [select,eq,ha]
  have rx := project_rows keep ha w
  have ry := project_rows keep hb w
  have capK := P455DefectProjection.select_cap keep cp
  have hdir := directed_of_same hr capK sm
  have orient' : ∃ k : W, rows a (select keep w) = (rows b (select keep w)).map (k ++ ·) := by
    rcases hdir with f|g
    · exact directed_prefix capK f
    · obtain ⟨k,h⟩ := directed_prefix capK g
      rw [rx,ry,aa,bb] at h
      have eq := (List.cons.inj h).1
      have len := congrArg List.length eq
      simp only [first,select_append,List.length_append] at len
      have pos := List.length_pos_iff.mpr not_empty
      omega
  obtain ⟨k,h⟩ := orient'
  rw [rx,ry] at h
  have fst := h
  rw [aa,bb] at fst
  have eq := (List.cons.inj fst).1
  change select keep A = k ++ select keep B at eq
  rw [first,select_append] at eq
  have := List.append_cancel_right eq
  subst k
  rw [← project_prefix] at h
  let f := select [c,d]
  have nested : ∀ z : W, f (select keep z) = f z := fun z =>
    P455DefectProjection.select_sub keep [c,d] z (by simpa using And.intro hc hd)
  have proj := congrArg (List.map f) h
  simpa only [List.map_map, Function.comp_def,nested] using proj

theorem robust_separators {r w a b} (hr : 0 < r) (cp : P455Closure.Cap r w)
    (ca : w.count a = r) (cb : w.count b = r) (apart : ¬ SameBlock r w a b) :
    ∃ c d : Nat, ∀ keep : W, a ∈ keep → b ∈ keep → c ∈ keep → d ∈ keep →
      ¬ SameBlock r (select keep w) a b := by
  classical
  apply Classical.byContradiction
  intro contra
  have merges : ∀ c d : Nat, ∃ keep : W, a ∈ keep ∧ b ∈ keep ∧ c ∈ keep ∧ d ∈ keep ∧
        SameBlock r (select keep w) a b := by
    intro c d
    apply Classical.byContradiction; intro miss
    apply contra; refine ⟨c,d,?_⟩
    intro keep ha hb hc hd hm
    exact miss ⟨keep,ha,hb,hc,hd,hm⟩
  have oba : occ a w = r := (Problem455BlockBridge.occ_count ..).trans ca
  have obb : occ b w = r := (Problem455BlockBridge.occ_count ..).trans cb
  have ne : a ≠ b := by rintro rfl; exact apart ⟨oba,obb,.refl _⟩
  apply apart
  refine ⟨oba,obb,?_⟩
  have split (z : Nat) (cz : w.count z = r) : ∃ h t, rows z w = h::t := by
    cases eq : rows z w with
    | nil => have := rows_length z w; rw [eq,cz] at this; simp at this; omega
    | cons h t => exact ⟨h,t,rfl⟩
  obtain ⟨A,As,aa⟩ := split a ca
  obtain ⟨B,Bs,bb⟩ := split b cb
  rcases List.suffix_or_suffix_of_suffix (row_suffix (a := b) (by simp [bb] : B ∈ rows b w))
    (row_suffix (a := a) (by simp [aa] : A ∈ rows a w)) with ⟨pre,h⟩|⟨pre,h⟩
  · exact directed_joined (reconstruct hr cp cb ne A B As Bs aa bb pre h.symm merges)
  · apply reversed_joined (reconstruct hr cp ca ne.symm B A Bs As bb aa pre h.symm ?_)
    intro c d
    obtain ⟨keep,ha,hb,hc,hd,m⟩ := merges c d
    refine ⟨keep,hb,ha,hc,hd,m.2.1,m.1,?_⟩
    rcases directed_of_same hr (P455DefectProjection.select_cap keep cp) m with f|g
    · exact reversed_joined f
    · exact directed_joined g

end P455BlockSeparators

end

/- Begin Problem455FirstTesters (from finite-semigroup-identity-bases). -/
section



namespace P455FirstTesters
open P455FirstRewrite P455Quotient

def plain (r : Nat) : Rules Nat where
  r := r
  step := fun _ _ => False
  reverse := False.elim
  counts := False.elim
  extend := False.elim

def power (r : Nat) : W := List.replicate r 0

def Binary (r : Nat) (T : W) := (∀ x ∈ T, x = 0 ∨ x = 1) ∧
  Cap r T ∧ 0 < T.count 0 ∧ 0 < T.count 1 ∧ (T.count 0 < r ∨ T.count 1 < r)

abbrev Index (r : Nat) := { T : W // T = power r ∨ Binary r T }
def Index.cap {r : Nat} (i : Index r) : Cap (plain r).r i.val := by
  rcases i.property with e | b
  · intro x; rw [e,power,List.count_replicate]; split <;> simp [plain]
  · exact b.2.1

theorem binary_length {T : W} (letters : ∀ x ∈ T, x = 0 ∨ x = 1) :
    T.length = T.count 0 + T.count 1 := by
  induction T with
  | nil => rfl
  | cons x t ih =>
    have tail := ih (fun y m => letters y (List.mem_cons_of_mem _ m))
    rcases letters x List.mem_cons_self with rfl | rfl <;> simp [List.count_cons] <;> omega

theorem index_covered {r : Nat} (i : Index r) : i.val ∈ Problem455Finite.wordsUpTo [0, 1] (2*r) := by
  apply Problem455Finite.covered
  · rcases i.property with e | b
    · rw [e,power,List.length_replicate]; omega
    · have cnt := binary_length b.1
      have l := b.2.1 0
      have h := b.2.1 1
      omega
  · intro x m
    rcases i.property with e | b
    · rw [e] at m; have := List.eq_of_mem_replicate m; simp_all [power]
    · simpa using b.1 x m

abbrev Carrier (r : Nat) := (i : Index r) → Q (plain r) i.val

def product (r : Nat) : Model (Carrier r) where
  op := fun x y i => mul (plain r) i.cap (x i) (y i)
  unit := fun i => ofWord (plain r) i.val []
  assoc := fun x y z => funext (fun i => mul_assoc (plain r) i.cap (x i) (y i) (z i))
  oneL := fun x => funext (fun i => (unit_laws (plain r) i.cap (x i)).1)
  oneR := fun x => funext (fun i => (unit_laws (plain r) i.cap (x i)).2)

theorem observed {r u v} (h : (product r).Valid u v) (i : Index r) (f : Sub) :
    ofWord (plain r) i.val (u.flatMap f) = ofWord (plain r) i.val (v.flatMap f) := by
  let val : Nat → Carrier r := fun x j => ofWord (plain r) j.val (f x)
  have comp (w : W) : (product r).eval val w i = ofWord (plain r) i.val (w.flatMap f) := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      change mul (plain r) i.cap (ofWord (plain r) i.val (f x)) ((product r).eval val xs i) = _
      rw [ih]; rfl
  exact (comp u).symm.trans ((congrFun (h val) i).trans (comp v))

theorem reflect {r : Nat} {T A B : W} (factor : Factor A T)
    (eq : ofWord (plain r) T A = ofWord (plain r) T B) : A = B := by
  have good : Good (plain r) T A := ⟨T,.refl T,factor⟩
  have path := ((same_nonzero_class (plain r) good).mp eq).2
  induction path with
  | refl => rfl
  | snoc _ f _ => exact False.elim f

def unaryImage (x z : Nat) : W := if z = x then [0] else []
theorem unary_word (x : Nat) (w : W) :
    w.flatMap (unaryImage x) = power (w.count x) := by
  induction w with
  | nil => rfl
  | cons z t ih =>
    by_cases e : z = x <;> simp [List.flatMap_cons,unaryImage,e,List.count_cons,ih,power,
      List.replicate_succ]

theorem small_count {r u v} (h : (product r).Valid u v) {x : Nat} (bd : u.count x ≤ r) :
    u.count x = v.count x := by
  let i : Index r := ⟨power r,Or.inl rfl⟩
  have eq := observed h i (unaryImage x)
  simp only [unary_word] at eq
  have fac : Factor (power (u.count x)) (power r) := by
    refine ⟨[], power (r-u.count x), ?_⟩
    simp only [List.nil_append,power,List.replicate_append_replicate]
    congr 1; omega
  simpa [power] using congrArg List.length (reflect fac eq)

def code (i j x : Nat) : W := if x = i then [0] else if x = j then [1] else []
theorem code_letters (i j : Nat) (w : W) (x : Nat) (m : x ∈ w.flatMap (code i j)) :
    x = 0 ∨ x = 1 := by
  obtain ⟨y,_,m⟩ := List.mem_flatMap.mp m
  unfold code at m
  split at m
  · exact Or.inl (List.mem_singleton.mp m)
  · split at m
    · exact Or.inr (List.mem_singleton.mp m)
    · simp at m

theorem code_counts (i j : Nat) (ne : i ≠ j) (w : W) :
    (w.flatMap (code i j)).count 0 = w.count i ∧ (w.flatMap (code i j)).count 1 = w.count j := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases xi : x=i <;> by_cases xj : x=j <;>
      simp_all [List.flatMap_cons,code,List.count_cons]

theorem decode (i j : Nat) (w : W) :
    (w.flatMap (code i j)).map (fun z => if z = 0 then i else j) = proj i j w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    by_cases e : x=i <;> by_cases f : x=j <;> simp_all [List.flatMap_cons,code,proj]

theorem only_one {i j : Nat} (u : W) (miss : j ∉ u) :
    proj i j u = List.replicate (u.count i) i := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    have nx : x ≠ j := fun e => miss (e ▸ List.mem_cons_self)
    have tail := ih (fun m => miss (List.mem_cons_of_mem x m))
    by_cases xi : x=i <;> simp_all [proj,List.count_cons,List.replicate_succ]

theorem proj_swap (i j : Nat) (w : W) : proj i j w = proj j i w := by
  simp only [proj,Or.comm]

theorem identical_letter (i : Nat) (w : W) :
    proj i i w = List.replicate (w.count i) i := by
  induction w with
  | nil => rfl
  | cons z t ih => by_cases eq : z = i <;> simp_all [proj,List.count_cons,List.replicate_succ]

/-- Every identity in this fixed finite tester product satisfies the actual
clipped unary and binary restrictions used by the first-change proof. -/
theorem tester_rule {r u v} (h : (product r).Valid u v) : TesterRule r u v := by
  have clipped (x) : min (u.count x) (r+1) = min (v.count x) (r+1) := by
    by_cases a : u.count x ≤ r
    · rw [small_count h a]
    · by_cases b : v.count x ≤ r
      · rw [small_count (fun f => (h f).symm) b]
      · omega
  refine ⟨clipped,?_⟩
  intro cu cv i j diff
  have counts (x) : u.count x = v.count x := by have := clipped x; have := cu x; omega
  have ne : i ≠ j := by
    intro e; subst j; apply diff; rw [identical_letter, identical_letter, counts]
  have positive (a b) (d : proj a b u ≠ proj a b v) : 0 < u.count b := by
    apply Nat.pos_of_ne_zero; intro zero; apply d
    have zv : v.count b = 0 := (counts b).symm.trans zero
    rw [only_one u (List.count_eq_zero.mp zero),only_one v (List.count_eq_zero.mp zv),counts]
  have pj := positive i j diff
  have pi := positive j i (by simpa only [proj_swap j i] using diff)
  apply Classical.byContradiction
  intro fail
  have low : u.count i < r ∨ u.count j < r := by
    have := cu i; have := cu j; omega
  let T := u.flatMap (code i j)
  obtain ⟨c0,c1⟩ := code_counts i j ne u
  have letters := code_letters i j u
  have cap : Cap r T := by
    intro x
    by_cases mem : x ∈ T
    · rcases letters x mem with rfl | rfl
      · exact c0 ▸ cu i
      · exact c1 ▸ cu j
    · rw [List.count_eq_zero_of_not_mem mem]; omega
  let ix : Index r := ⟨T,Or.inr ⟨letters,cap,c0 ▸ pi,c1 ▸ pj,by simpa only [T,c0,c1] using low⟩⟩
  have eq := observed h ix (code i j)
  have fac : Factor T T := ⟨[],[],by simp⟩
  have ee := reflect fac eq
  dsimp [T] at ee
  apply diff
  rw [← decode i j u,← decode i j v,ee]

/-- Extra components of the final direct product are arbitrary. Including the
unmarked testers forces their consequences for every valid multiplication identity. -/
def combine {A B : Type} (M : Model A) (N : Model B) : Model (A × B) where
  op := fun x y => (M.op x.1 y.1,N.op x.2 y.2)
  unit := (M.unit,N.unit)
  assoc := fun _ _ _ => Prod.ext (M.assoc ..) (N.assoc ..)
  oneL := fun _ => Prod.ext (M.oneL _) (N.oneL _)
  oneR := fun _ => Prod.ext (M.oneR _) (N.oneR _)

theorem valid_left {A B : Type} (M : Model A) (N : Model B) {u v}
    (h : (combine M N).Valid u v) : M.Valid u v := by
  intro f
  let g := fun x => (f x,N.unit)
  have fst (w : W) : ((combine M N).eval g w).1 = M.eval f w := by
    induction w with
    | nil => rfl
    | cons x t ih => exact congrArg (M.op (f x)) ih
  exact (fst u).symm.trans ((congrArg Prod.fst (h g)).trans (fst v))

theorem first_change_no_finite_basis {A : Type} (N : Model A) (r : Nat) (hr : 0 < r)
    (witnesses : ∀ k, ∃ U V D, RankWitness (combine (product r) N) r U V D ∧ k < D.length)
    (G : List (W × W)) (valid : ∀ u v, (u,v) ∈ G → (combine (product r) N).Valid u v) :
    ∃ U V, U ≠ [] ∧ V ≠ [] ∧ (combine (product r) N).Valid U V ∧
      ¬ Derives (fun u v => (u,v) ∈ G) U V :=
  no_finite_basis_of_witnesses _ r hr (fun _ _ h => tester_rule (valid_left _ _ h))
    witnesses G valid

end P455FirstTesters

end

/- Begin Problem455Schedule (from finite-semigroup-identity-bases). -/
section



namespace P455Schedule
abbrev Edges := Nat → Nat → Prop
abbrev Bits := Nat → Bool

inductive Path (R : Edges) : Nat → Nat → Prop
  | edge {x y} (e : R x y) : Path R x y
  | join {x y z} (l : Path R x y) (r : Path R y z) : Path R x z

def induced (C : List Nat) (E : Edges) : Edges := fun a b => a ∈ C ∧ b ∈ C ∧ E a b

def Acyclic (C : List Nat) (E : Edges) := ∀ a, ¬Path (induced C E) a a

def Good (C : List Nat) (E : Edges) (s : Bits) :=
  ∀ a b, E a b → (a ∈ C ∨ b ∈ C) → s a = true → s b = true

def Flip (C : List Nat) (E : Edges) (available : Nat → Prop) (s t : Bits) :=
  Good C E s ∧ Good C E t ∧ ∃ a ∈ C, available a ∧ s a ≠ t a ∧ ∀ b, b ≠ a → s b = t b

def Down (C : List Nat) (E : Edges) (available : Nat → Prop) (s t : Bits) :=
  Flip C E available s t ∧ ∀ a, t a = true → s a = true

def meet (A B : Bits) : Bits := fun a => A a && B a

theorem minimal {R : Edges} (no : ∀ a, ¬ R a a)
    (tr : ∀ {a b c}, R a b → R b c → R a c) (xs : List Nat) (ne : xs ≠ []) :
    ∃ a ∈ xs, ∀ b ∈ xs, ¬ R b a := by
  induction xs with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    by_cases emp : xs = []
    · subst xs
      refine ⟨x,List.mem_cons_self,?_⟩
      intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact no b
    obtain ⟨a,mem,first⟩ := ih emp
    by_cases e : R x a
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with eq|hit
      · exact eq ▸ no x
      · exact fun k => first b hit (tr k e)
    · refine ⟨a,List.mem_cons_of_mem _ mem,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with eq|hit
      · exact eq ▸ e
      · exact first b hit

theorem switch {C E} (acy : Acyclic C E) (available : Nat → Prop) (s t : Bits)
    (sOK : Good C E s) (tOK : Good C E t) (todo : List Nat)
    (uniq : todo.Nodup)
    (all : ∀ a ∈ todo, a ∈ C ∧ available a ∧ s a = true ∧ t a = false)
    (cover : ∀ a, s a ≠ t a → a ∈ todo) :
    P455Quotient.Walk (Down C E available) s t := by
  classical
  by_cases empty : todo = []
  · have eq : s = t := by
      funext a; apply Classical.byContradiction; intro diff
      exact List.not_mem_nil (empty ▸ cover a diff)
    rw [eq]; exact .refl _
  obtain ⟨a,am,first⟩ :=
    minimal (R := Path (induced C E)) acy (fun m n => .join m n) todo empty
  obtain ⟨ac,ch,sa,ta⟩ := all a am
  let v : Bits := fun j => if j=a then false else s j
  have change : v a = false := by simp [v]
  have fixed (j) (h : j ≠ a) : v j = s j := by simp [v,h]
  have vOK : Good C E v := by
    intro i j edge touch on
    have si : s i = true := by
      by_cases eq : i = a
      · subst i; simp [change] at on
      · exact (fixed i eq).symm.trans on
    by_cases eq : j = a
    · subst j
      have off : t i = false := by
        cases e : t i with
        | false => rfl
        | true => have impossible := tOK i a edge (.inr ac) e; simp [ta] at impossible
      have active := cover i (by simp [si,off])
      exact False.elim (first i active (.edge ⟨(all i active).1,ac,edge⟩))
    · exact (fixed j eq).trans (sOK i j edge touch si)
  have single : Down C E available s v := by
    refine ⟨⟨sOK,vOK,a,ac,ch,by simp [sa,change],fun j ne => (fixed j ne).symm⟩,?_⟩
    intro j h
    by_cases eq : j=a
    · subst j; simp [change] at h
    · exact (fixed j eq).symm.trans h
  have next (j) (hj : j ∈ todo.erase a) :
      j ∈ C ∧ available j ∧ v j = true ∧ t j = false := by
    obtain ⟨ne,hit⟩ := uniq.mem_erase_iff.mp hj
    obtain ⟨h1,h2,h3,h4⟩ := all j hit
    exact ⟨h1,h2,(fixed j ne).trans h3,h4⟩
  have rem (j) (diff : v j ≠ t j) : j ∈ todo.erase a := by
    by_cases eq : j=a
    · subst j; exact False.elim (diff (change.trans ta.symm))
    · exact uniq.mem_erase_iff.mpr ⟨eq,cover j (fun h => diff ((fixed j eq).trans h))⟩
  have tail := switch acy available v t vOK tOK (todo.erase a) (uniq.erase a) next rem
  exact (P455Quotient.Walk.snoc (.refl _) single).trans tail
termination_by todo.length
decreasing_by
  have n := List.length_erase_of_mem am
  have pos : 0 < todo.length := List.length_pos_iff.mpr empty
  omega

theorem down_to_meet {C E} (acy : Acyclic C E) (A B : Bits) (gA : Good C E A) (gB : Good C E B)
    (fixed : ∀ a, A a ≠ B a → a ∈ C) :
    P455Quotient.Walk (Down C E (fun a => A a=true ∧ B a=false)) A (meet A B) := by
  let todo := (P455FirstRewrite.names C).filter (fun a => A a && !B a)
  have inTodo (a) : a ∈ todo ↔ a ∈ C ∧ A a = true ∧ B a = false := by
    simp [todo,P455FirstRewrite.mem_names]
  have ok : Good C E (meet A B) := by
    intro i j edge hit h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨gA i j edge hit a,gB i j edge hit b⟩
  apply switch acy _ _ _ gA ok todo ((P455FirstRewrite.names_distinct C).sublist List.filter_sublist)
  · intro a ha
    obtain ⟨hc,h1,h2⟩ := (inTodo a).mp ha
    exact ⟨hc,⟨h1,h2⟩,h1,by simp [meet,h2]⟩
  · intro a diff
    cases ha : A a <;> cases hb : B a <;> simp [meet,ha,hb] at diff
    exact (inTodo a).mpr ⟨fixed a (by simp [ha,hb]),ha,hb⟩

/-- Explicit two phases. Within each phase every changed vertex moves in a
    single direction. The starting-only and target-only vertex sets are disjoint. -/
theorem phases {C E} (acy : Acyclic C E) (A B : Bits) (gA : Good C E A) (gB : Good C E B)
    (fixed : ∀ a, A a ≠ B a → a ∈ C) :
    P455Quotient.Walk (Down C E (fun a => A a=true ∧ B a=false)) A (meet A B) ∧
    P455Quotient.Walk (Down C E (fun a => B a=true ∧ A a=false)) B (meet A B) := by
  have eq : meet B A = meet A B := by funext a; exact Bool.and_comm ..
  exact ⟨down_to_meet acy A B gA gB fixed,eq ▸ down_to_meet acy B A gB gA (fun a d => fixed a (Ne.symm d))⟩

def Toward (C : List Nat) (E : Edges) (goal : Bits) (s t : Bits) :=
  Flip C E (fun a => t a = goal a) s t

theorem map_walk {R S : Bits → Bits → Prop} {a b : Bits}
    (path : P455Quotient.Walk R a b) (one : ∀ {u v}, R u v → S u v) : P455Quotient.Walk S a b := by
  induction path with
  | refl => exact .refl _
  | snoc _ m ih => exact .snoc ih (one m)

theorem reverse_path {R : Bits → Bits → Prop} {a b : Bits}
    (h : P455Quotient.Walk (fun s t => R t s) a b) : P455Quotient.Walk R b a := by
  induction h with
  | refl => exact .refl _
  | snoc _ m ih => exact (P455Quotient.Walk.snoc (.refl _) m).trans ih

theorem schedule {C E} (acy : Acyclic C E) (A B : Bits) (gA : Good C E A) (gB : Good C E B)
    (fixed : ∀ a, A a ≠ B a → a ∈ C) :
    P455Quotient.Walk (Toward C E B) A B := by
  obtain ⟨lhs,rhs⟩ := phases acy A B gA gB fixed
  apply (map_walk lhs (S := Toward C E B) ?_).trans
  · exact reverse_path (map_walk rhs (S := fun s t => Toward C E B t s) (by
      intro s t st
      obtain ⟨⟨ok1,ok2,a,hc,ab,ne,unch⟩,down⟩ := st
      have ons : s a = true := by cases h : s a <;> cases k : t a <;> simp_all
      exact ⟨ok2,ok1,a,hc,ons.trans ab.1.symm,Ne.symm ne,fun j h => (unch j h).symm⟩))
  · intro s t st
    obtain ⟨⟨ok1,ok2,a,hc,ab,ne,unch⟩,down⟩ := st
    have off : t a = false := by cases h : s a <;> cases k : t a <;> simp_all
    exact ⟨ok1,ok2,a,hc,off.trans ab.2.symm,ne,unch⟩

/-- Realizing the safe Boolean singletons by bounded-rank word steps produces
    an ordinary multiplication-only equational deduction for the two words. -/
theorem derivation {C E} (acy : Acyclic C E) (A B : Bits) (gA : Good C E A) (gB : Good C E B)
    (fixed : ∀ a, A a ≠ B a → a ∈ C) (word : Bits → P455FirstRewrite.W)
    {M : P455FirstRewrite.Model α} (k : Nat)
    (one : ∀ s t, Toward C E B s t →
      P455FirstRewrite.Step (fun u v => M.Valid u v ∧ P455FirstRewrite.rank u v ≤ k) (word s) (word t)) :
    P455FirstRewrite.Derives (fun u v => M.Valid u v ∧ P455FirstRewrite.rank u v ≤ k) (word A) (word B) := by
  have lift {a b : Bits} (path : P455Quotient.Walk (Toward C E B) a b) :
      P455FirstRewrite.Derives (fun u v => M.Valid u v ∧ P455FirstRewrite.rank u v ≤ k)
        (word a) (word b) := by
    induction path with
    | refl => exact .refl _
    | snoc _ move ih => exact .snoc ih (one _ _ move)
  exact lift (schedule acy A B gA gB fixed)

end P455Schedule

end

/- Begin Problem455EffectiveMachineCode (from finite-semigroup-identity-bases). -/
section

/- Explicit finite instruction arrays for the machines of the reduction. -/
namespace P455EffectiveMachine
open P455MachineLocal P455MachineCleanup

structure Code (g q : Nat) where
  marker : Fin g
  blank : Fin g
  start : Fin q
  rows : Vector (Vector (Option (Ins (Fin g) (Fin q))) g) q

def Code.read (C : Code g q) (s : Fin q) (a : Fin g) := (C.rows.get s).get a

def Code.Safe (C : Code g q) : Prop := C.blank ≠ C.marker ∧ ∀ s a,
  match C.read s a with
  | none => True
  | some i => (i.symbol=C.marker ↔ a=C.marker) ∧ (a=C.marker → i.dir≠.left)

def finiteAll (p : Fin n → Prop) (d : ∀ i,Decidable (p i)) : Decidable (∀ i,p i) := by
  let f (i : Fin n) := @decide (p i) (d i)
  apply decidable_of_iff ((List.finRange n).all f=true)
  rw [List.all_eq_true]
  constructor
  · intro h i
    have mem : i∈List.finRange n := by
      have bound : i.val < (List.finRange n).length := by simp
      simpa using (List.getElem_mem (l:=List.finRange n) bound)
    exact of_decide_eq_true (h i mem)
  · intro h i _
    exact @decide_eq_true (p i) (d i) (h i)

instance (C : Code g q) : Decidable C.Safe := by
  let p (s : Fin q) (a : Fin g) : Prop := match C.read s a with
    | none => True
    | some i => (i.symbol=C.marker ↔ a=C.marker) ∧ (a=C.marker → i.dir≠.left)
  let check (s : Fin q) (a : Fin g) : Decidable (p s a) := by
    unfold p; split <;> infer_instance
  letI alld : Decidable (∀ s a,p s a) := finiteAll _ (fun s => finiteAll _ (check s))
  change Decidable (C.blank≠C.marker ∧ ∀ s a,p s a)
  infer_instance

def Code.machine (C : Code g q) (v : C.Safe) : Ordinary g q where
  marker := C.marker
  blank := C.blank
  blank_ne := v.1
  start := C.start
  delta := C.read
  keeps := by
    intro s a i e
    have h := v.2 s a
    rw [e] at h
    exact h.1
  leftSafe := by
    intro s i e
    have h := v.2 s C.marker
    rw [e] at h
    exact h.2 rfl

def Code.decode (C : Code g q) : Option (Ordinary g q) :=
  if h : C.Safe then some (C.machine h) else none

def quote (M : Ordinary g q) : Code g q :=
  ⟨M.marker,M.blank,M.start,Vector.ofFn (fun s => Vector.ofFn (M.delta s))⟩

@[simp] theorem read_quote (M : Ordinary g q) (s a) : (quote M).read s a=M.delta s a := by
  simp [Code.read,quote,Vector.get]

theorem safe_quote (M : Ordinary g q) : (quote M).Safe := by
  refine ⟨M.blank_ne,fun s a => ?_⟩
  rw [read_quote]
  cases e : M.delta s a with
  | none => trivial
  | some i =>
    exact ⟨M.keeps s a i e, fun h => M.leftSafe s i (by change a=M.marker at h; simpa [h] using e)⟩

@[simp] theorem quote_decode (M : Ordinary g q) : (quote M).decode=some M := by
  rw [Code.decode,dif_pos (safe_quote M)]
  congr 1
  have ext (X Y : Ordinary g q) (mr : X.marker=Y.marker) (bl : X.blank=Y.blank)
      (st : X.start=Y.start) (dt : X.delta=Y.delta) : X=Y := by
    cases X; cases Y; simp_all
  exact ext _ _ rfl rfl rfl (funext fun s => funext fun a => read_quote M s a)

/-- Names and a rectangular array of ordinary natural numbers give the public
machine-code payload. 0 is an undefined instruction. 1+3*(g*s+a)+d codes
a next state s, write symbol a and direction d (left/stay/right). -/
def dirCode : Direction → Nat | .left => 0 | .stay => 1 | .right => 2

def entryCode (g : Nat) (i : Option (Ins (Fin g) (Fin q))) : Nat :=
  match i with
  | none => 0
  | some x => 1+3*(g*x.state.val+x.symbol.val)+dirCode x.dir

def Code.numerals (C : Code g q) : List Nat :=
  [g,q,C.marker.val,C.blank.val,C.start.val] ++
  C.rows.toList.flatMap (fun row => row.toList.map (entryCode g))

def unary (n : Nat) := List.replicate n true ++ [false]

def Code.bits (C : Code g q) : List Bool := C.numerals.flatMap unary

end P455EffectiveMachine

end

/- Begin Problem455SourceTheorem (from finite-semigroup-identity-bases). -/
section




namespace P455SourceTheorem
open P455Witness P455Paths P455ContactLift P455SourceFamilies P455PortReflection
open P455EdgeSource P455Retained P455OriginalWalk Problem455.Slots

def startLabel (c : Certificate) (second mate : Bool) : Nat :=
  match c with
  | .slot s => picked s
  | .functionality f => f.anchor.owner
  | .edge e =>
    let n := if second then e.b else e.a
    if mate then n.mate else n.owner

def transferred (d : Nat → Nat) : Certificate → Certificate
  | .slot s => .slot (sendSlot d s)
  | .functionality f => .functionality (sendFunc d f)
  | .edge e => .edge (sendEdge d e)

def sourceMarks (d : Nat → Nat) : Certificate → Marking
  | .slot s => markNode (sendNode d s.anchor)
  | .functionality f => markNode (sendNode d f.anchor)
  | .edge e => endpointMarks d e

def SourceEvidence (r : Nat) (allow : Tag → Prop) (ts : Tiles) (v : W) (h : Nat → W)
    (seed : Nat) : Certificate → Prop
  | .slot s => SlotResult r allow v h seed s
  | .functionality f => FuncResult r allow ts v h f
  | .edge e => Holds r allow (endpointMarks (donor v h r) e) v ((sendEdge (donor v h r) e).query ts)

theorem in_source {r allow mark v h l k seed} (hr : 0 < r)
    (cap : P455Closure.Cap r (l ++ v.flatMap h ++ k)) (ts : Tiles) (c : Certificate)
    (second mate : Bool) (ok : Holds r allow mark (l ++ v.flatMap h ++ k) (c.query r ts))
    (start : Supplies v h r seed (startLabel c second mate)) (guard : Guard r allow mark v seed 6) :
    SourceEvidence r allow ts v h seed c := by
  cases c with
  | slot s => exact slot_source hr cap s ok start guard
  | functionality f => exact functionality_source hr cap ts f ok start guard
  | edge e => exact edge_source_from_role hr cap ts e ok second mate start guard (by split <;> decide)

theorem compressed_query {r allow ts v h seed c} (ev : SourceEvidence r allow ts v h seed c)
    (cmp : Compressed r v) :
    Holds r allow (sourceMarks (donor v h r) c) v ((transferred (donor v h r) c).query r ts) := by
  cases c with
  | slot s => exact ev.2.2.2 cmp
  | functionality f => exact ev.2.2.2.2 cmp
  | edge e => exact ev

/-- Form in the evaluated rule word. Each bounded literal contact walk is
    transported with the identical sequence of choices. -/
theorem arbitrary_reps_source_gadget {r allow mark T} (capT : P455Quotient.Cap r T)
    (val : Nat → P455Quotient.Q (rules r allow mark) T) (v : W) (h : Nat → W)
    (reps : ∀ x ∈ v, P455Quotient.ofWord (rules r allow mark) T (h x) = val x)
    (live : P455Quotient.eval (rules r allow mark) capT val v ≠ P455Quotient.zero (rules r allow mark) T)
    (ts : Tiles) (c : Certificate) (initial : Holds r allow mark T (c.query r ts))
    (second mate : Bool) (seed : Nat) (hr : 0 < r)
    (start : Supplies v h r seed (startLabel c second mate)) (guard : Guard r allow mark v seed 6) :
    ∃ z l k, P455Quotient.Variant (rules r allow mark) T z ∧ z = l ++ v.flatMap h ++ k ∧
      Holds r allow mark z (c.query r ts) ∧ SourceEvidence r allow ts v h seed c ∧
      ∀ p : List Step, p.length ≤ 6 → Walk r allow mark z (startLabel c second mate) p →
        Walk r allow mark v seed (relabel (donor v h r) p) ∧
        Supplies v h r (donor v h r (endpoint (startLabel c second mate) p))
                        (endpoint (startLabel c second mate) p) := by
  obtain ⟨z,l,k,path,eq,ok⟩ := arbitrary_reps_designated capT val v h reps live c ts initial
  subst z
  have cap : P455Closure.Cap r (l ++ v.flatMap h ++ k) :=
    fun s => (P455Quotient.count_walk _ path s) ▸ capT s
  exact ⟨_,l,k,path,rfl,ok,in_source hr cap ts c second mate ok start guard,
    fun p bp wp => P455ContactLift.lift_walk hr cap start guard p bp wp⟩

theorem expanded_query {r allow mark ts v h e kept seed c second mate T}
    (exp : Expansion v e kept) (hr : 1 < r) (capU : P455Closure.Cap r (v.flatMap e))
    (capF : P455Closure.Cap r (v.flatMap h))
    (original : OriginalGuard r allow mark (v.flatMap e) kept seed 6)
    (start : Supplies v h r seed (startLabel c second mate))
    (ev : SourceEvidence r allow ts v h seed c)
    (initial : Holds r allow mark T (c.query r ts)) (cmp : Compressed r (v.flatMap e)) :
    let d := donor v h r
    Holds r allow (sourceMarks d c) (v.flatMap e) ((transferred d c).query r ts) := by
  let d := donor v h r
  have pos : 0 < r := by omega
  cases c with
  | edge ed =>
    exact P455OriginalEdges.expand_edge exp hr capU ev
  | functionality f =>
    obtain ⟨bit,b,c,dist,_⟩ := ev
    exact ⟨P455OriginalEdges.expand_markedNode exp hr capU bit,
      P455OriginalEdges.expand_neighbor exp hr capU f.dir b,
      P455OriginalEdges.expand_neighbor exp hr capU f.dir c,compressed_separates cmp dist,True.intro⟩
  | slot s =>
    obtain ⟨bit,walk,terminal,_⟩ := ev
    have eq : d (picked s) = seed := donor_eq pos capF start
    have big := exp.walk hr capU _ _ walk
    let m := markNode (sendNode d s.anchor)
    let finalLabel := endpoint (picked s) s.steps
    have ep : endpoint seed (relabel d s.steps) = d finalLabel := by rw [← eq,endpoint_relabel]
    have pickEq : picked (sendSlot d s) = d (picked s) := by
      cases z : s.startAtMate <;> simp [picked,sendSlot,sendNode,z]
    obtain ⟨len,_,termT⟩ := slot_route s initial
    have valid := valid_slot s.defect termT
    have bigWalk : Walk r allow mark (v.flatMap e) seed (relabel d s.steps) :=
      remark_walk _ _ big
    have reach : Near r allow mark (v.flatMap e) seed (d finalLabel) 6 :=
      ⟨relabel d s.steps,bigWalk,ep,by simpa [relabel] using len⟩
    have ownerKept := (original _ reach).1
    have transfer (y : Nat) (inside : occupies v (d finalLabel) s.terminalIndex y) (cnt : v.count y = r) :
        occupies (v.flatMap e) (d finalLabel) s.terminalIndex y ∧ (v.flatMap e).count y = r := by
      have present : y ∈ v := List.count_pos_iff.mp (by omega)
      have ky : kept y := by
        apply Classical.byContradiction
        intro absent
        have := (exp.gaps y present absent).1
        omega
      have mem : y ∈ e y := by rw [exp.literal y present ky]; simp
      exact ⟨exp.in_original_slot _ _ _ ownerKept inside y mem,(exp.count_eq _ (fun _ h => h) y ky).trans cnt⟩
    have term : Holds r allow m (v.flatMap e)
        (terminalSlot r (d finalLabel) s.terminalIndex (sendDefect d s.defect)) :=
      rebuild_terminal_in d s.defect valid cmp (fun hh => donor_eq pos capF hh) transfer terminal
    refine ⟨P455OriginalEdges.expand_markedNode exp hr capU bit,by simpa [sendSlot,relabel,P455Witness.Holds] using len,?_,True.intro⟩
    apply (route_iff ..).mpr
    change Walk r allow m (v.flatMap e) (picked (sendSlot d s)) (relabel d s.steps) ∧
      Holds r allow m (v.flatMap e) (terminalSlot r (endpoint (picked (sendSlot d s)) (relabel d s.steps))
          s.terminalIndex (sendDefect d s.defect))
    rw [pickEq,endpoint_relabel]
    exact ⟨eq.symm ▸ big,term⟩

/-- The complete quotient-to-original-word result. The evaluation substitutes h
    in the smaller word v. Independently e expands the fresh gaps of v to the
    original source word U. No equality between these two substitutions is used. -/
theorem arbitrary_reps_original_gadget {r allow mark T} (capT : P455Quotient.Cap r T)
    (val : Nat → P455Quotient.Q (rules r allow mark) T) (v : W) (h : Nat → W)
    (reps : ∀ x ∈ v, P455Quotient.ofWord (rules r allow mark) T (h x) = val x)
    (live : P455Quotient.eval (rules r allow mark) capT val v ≠ P455Quotient.zero (rules r allow mark) T)
    (ts : Tiles) (c : Certificate) (initial : Holds r allow mark T (c.query r ts))
    (second mate : Bool) (seed : Nat) (hr : 1 < r)
    (start : Supplies v h r seed (startLabel c second mate))
    {e kept} (exp : Expansion v e kept) (capU : P455Closure.Cap r (v.flatMap e))
    (original : OriginalGuard r allow mark (v.flatMap e) kept seed 6) :
    let d := donor v h r
    let u := v.flatMap e
    let a := startLabel c second mate
    ∃ z l k, P455Quotient.Variant (rules r allow mark) T z ∧ z = l ++ v.flatMap h ++ k ∧
      Holds r allow mark z (c.query r ts) ∧ SourceEvidence r allow ts v h seed c ∧
      (Compressed r u → Holds r allow (sourceMarks d c) u ((transferred d c).query r ts)) ∧
      ∀ p : List Step, p.length ≤ 6 → Walk r allow mark z a p →
        Walk r allow mark u seed (relabel d p) ∧ endpoint seed (relabel d p) = d (endpoint a p) ∧
        (relabel d p).length = p.length ∧ kept (d (endpoint a p)) ∧
        Supplies v h r (d (endpoint a p)) (endpoint a p) ∧ Supplies u h r (d (endpoint a p)) (endpoint a p) := by
  obtain ⟨z,l,k,path,eq,ok,source,_⟩ := arbitrary_reps_source_gadget capT val v h reps live ts c initial
    second mate seed (by omega) start (exp.guard hr capU original)
  subst z
  have cap : P455Closure.Cap r (l ++ v.flatMap h ++ k) :=
    fun s => (P455Quotient.count_walk _ path s) ▸ capT s
  exact ⟨_,l,k,path,rfl,ok,source,expanded_query exp hr capU (factor_cap cap) original start source initial,
    fun p len walk => P455OriginalWalk.lift_walk exp hr capU original cap start p len walk⟩

end P455SourceTheorem

end

/- Begin Problem455SmallRank (from finite-semigroup-identity-bases). -/
section



namespace P455SmallRank
open P455Closure P455Compression P455Uncrossed
open P455FirstRewrite (names rank size_le mem_names names_distinct Step Model)

def lits : List Piece → W
  | [] => []
  | .literal a :: t => a :: lits t
  | .gap _ :: t => lits t

def gaps (n : Nat) : List Piece → W
  | [] => []
  | .literal _ :: t => gaps (n+1) t
  | .gap _ :: t => n :: gaps (n+1) t

theorem gap_bound (n : Nat) : ∀ (cs : List Piece), noTouch cs →
    (gaps n cs).length ≤ (lits cs).length + 1
  | [],_ => by simp [gaps,lits]
  | .literal _ :: cs,ok => by
    have := gap_bound (n+1) cs ok
    simpa [gaps,lits] using Nat.le_step this
  | [.gap _],_ => by simp [gaps,lits]
  | .gap _ :: .literal _ :: cs,ok => by
    have h := gap_bound (n+1+1) cs ok
    simp only [gaps,lits,List.length_cons]
    omega
  | .gap _ :: .gap _ :: _,ok => False.elim ok

theorem lit_subset (cs : List Piece) : (lits cs).Sublist (cs.flatMap body) := by
  induction cs with
  | nil => exact .slnil
  | cons p cs ih =>
    cases p with
    | literal a => exact ih.cons₂ a
    | gap w => exact ih.trans (List.sublist_append_right _ _)

theorem cover (keep : W) (n : Nat) (cs : List Piece)
    (all : ∀ c ∈ cs,good keep c) (a : Nat) (ha : a ∈ code n cs) :
    a ∈ keep ∨ a ∈ gaps n cs := by
  induction cs generalizing n with
  | nil => cases ha
  | cons c cs ih =>
    have tail (p) (hp : p ∈ cs) := all p (List.mem_cons_of_mem _ hp)
    cases c with
    | literal x =>
      rcases List.mem_cons.mp ha with e|m
      · exact .inl (e ▸ all (.literal x) List.mem_cons_self)
      · exact ih (n+1) tail m
    | gap w =>
      rcases List.mem_cons.mp ha with e|m
      · exact .inr (List.mem_cons.mpr (.inl e))
      · exact (ih (n+1) tail m).imp_right (List.mem_cons_of_mem _)

theorem lit_mem {keep : W} (cs : List Piece) (all : ∀ c ∈ cs,good keep c) :
    ∀ a ∈ lits cs, a ∈ keep := by
  induction cs with
  | nil => simp [lits]
  | cons c cs ih =>
    have tail (p) (hp : p ∈ cs) := all p (List.mem_cons_of_mem _ hp)
    cases c with
    | literal x =>
      intro a m; rcases List.mem_cons.mp m with e|h
      · exact e ▸ all (.literal x) List.mem_cons_self
      · exact ih tail a h
    | gap _ => exact ih tail

theorem count_away (a : Nat) (w : W) :
    w.length = w.count a + (w.filter (· != a)).length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases e : b = a <;> simp [e,List.count_cons] <;> omega

theorem length_bound (r : Nat) (C w : W) (cap : Cap r w)
    (covered : ∀ a ∈ w, a ∈ C) : w.length ≤ r*C.length := by
  induction C generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons a t => exact (List.not_mem_nil (covered a List.mem_cons_self)).elim
  | cons a C ih =>
    let t := w.filter (· != a)
    have subset : t.Sublist w := List.filter_sublist
    have ht : Cap r t := fun b => Nat.le_trans (subset.count_le b) (cap b)
    have tc (b) (hb : b ∈ t) : b ∈ C := by
      obtain ⟨bw,ba⟩ := List.mem_filter.mp hb
      exact (List.mem_cons.mp (covered b bw)).resolve_left (by simpa using ba)
    have h := ih t ht tc
    have split := count_away a w
    have c := cap a
    simp only [List.length_cons,Nat.mul_succ]
    dsimp [t] at h; omega

theorem literal_bound {r : Nat} (u keep : W) (cap : Cap r u) :
    (lits (pieces keep u)).length ≤ r*(names keep).length := by
  have sub := lit_subset (pieces keep u)
  rw [decoded] at sub
  apply length_bound
  · exact fun a => Nat.le_trans (sub.count_le a) (cap a)
  · exact fun a h => (mem_names a keep).mpr (lit_mem _ (pieces_good keep u) a h)

theorem code_length (n : Nat) (cs : List Piece) :
    (code n cs).length = (lits cs).length + (gaps n cs).length := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [code,lits,gaps,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem small_length {r : Nat} (u keep : W) (cap : Cap r u) :
    (small u keep).length ≤ 2*(r*(names keep).length)+1 := by
  have l := literal_bound u keep cap
  have g := gap_bound (base u keep) (pieces keep u) (maximal keep u)
  unfold small; rw [code_length]; omega

/-- Covers the joint rank of both sides when they have identical support,
    counting each kept name only once even when the given list contains repeats. -/
theorem joint_rank {r : Nat} (u keep v : W) (cap : Cap r u)
    (same : ∀ a ∈ v, a ∈ small u keep) :
    rank (small u keep) v ≤ (names keep).length + r*(names keep).length + 1 := by
  let cs := pieces keep u
  let n := base u keep
  have l := literal_bound u keep cap
  have g := gap_bound n cs (maximal keep u)
  have le : rank (small u keep) v ≤ ((names keep) ++ gaps n cs).length := by
    apply size_le (names_distinct _)
    intro a ha
    have ma := (List.mem_append.mp ((mem_names _ _).mp ha)).elim id (same a)
    have mem := cover keep n cs (pieces_good keep u) a ma
    exact List.mem_append.mpr (mem.imp_left (mem_names a keep).mpr)
  simp only [List.length_append] at le
  dsimp only [cs] at g; dsimp only [cs] at le; omega

theorem lookup_nonempty (keep : W) (cs : List Piece) (all : ∀ c ∈ cs,good keep c)
    (n a : Nat) : lookup n cs a ≠ [] := by
  induction cs generalizing n with
  | nil => simp [lookup]
  | cons c cs ih =>
    have tail (p) (hp : p ∈ cs) := all p (List.mem_cons_of_mem _ hp)
    cases c with
    | literal x => exact ih tail (n+1)
    | gap w =>
      by_cases e : a=n
      · simpa only [lookup,if_pos e] using (all (.gap w) List.mem_cons_self).1
      · simpa only [lookup,if_neg e] using ih tail (n+1)

theorem expansion_nonempty (u keep : W) (a : Nat) : expand u keep a ≠ [] :=
  lookup_nonempty keep _ (pieces_good keep u) _ a

/-- The literal source flip is one step using a semantically valid identity on
    at most N + r*N + 1 variables. All substitution images, even for unused
    variables, are nonempty semigroup words. -/
theorem bounded_step {A : Type} (M : Model A) {r allowed} (f : Frame Nat)
    (l k keep : W) {x y : Nat} (hx : x ∈ keep) (hy : y ∈ keep)
    (hp : f.p = [x]) (hq : f.q = [y]) (valid : f.Valid r allowed (fun _ _ => False))
    (b : Bool) (cap : Cap r (side f l k b))
    (semantic : M.Valid (small (side f l k b) keep) (small (side f l k (!b)) keep)) :
    let N := (names keep).length
    Step (fun u v => M.Valid u v ∧ rank u v ≤ N+r*N+1)
      (side f l k b) (side f l k (!b)) := by
  dsimp only
  obtain ⟨g,left,right,gp,_,_,eq,expanded⟩ :=
    P455CompressedFrame.canonical_pair f l k keep hx hy hp hq valid b cap
  have letters (a) (ha : a ∈ small (side f l k (!b)) keep) : a ∈ small (side f l k b) keep := by
    rw [eq] at ha ⊢
    exact (P455Uncrossed.same_letters g left right b a).mpr ha
  have nonempty (c : Bool) : small (side f l k c) keep ≠ [] := by
    rw [eq]; obtain ⟨t,e⟩ := g.core_starts c
    simp [side,e]
  refine ⟨_,_,[],[],expand (side f l k b) keep,.inl ⟨semantic,joint_rank _ _ _ cap letters⟩,
    nonempty b,nonempty (!b),expansion_nonempty _ _,?_,?_⟩
  all_goals simp only [List.nil_append,List.append_nil,eq,expanded]

end P455SmallRank

end


end
