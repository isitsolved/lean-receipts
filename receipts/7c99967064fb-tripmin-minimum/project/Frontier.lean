import Std
/-! An exact induction principle for maxima of the TRIP-Stern tree.
No external checker is used: finite certificate obligations are evaluated by Lean. -/
set_option autoImplicit false
namespace Trip
abbrev Tri (α : Type) := α × α × α
abbrev V := Tri Nat
abbrev B := Tri V
def each {α β : Type} (f : α → β) (v : Tri α) : Tri β :=
  (f v.1, f v.2.1, f v.2.2)
def plus (x y : V) : V := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
def below (x y : V) : Prop := x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2
def leq (x y : V) := x.1.ble y.1 && x.2.1.ble y.2.1 && x.2.2.ble y.2.2
theorem leq_spec {x y : V} : leq x y = true ↔ below x y := by
  simp [leq, below, Nat.ble_eq, and_assoc]
theorem trans {x y z : V} (a : below x y) (b : below y z) : below x z :=
  ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, Nat.le_trans a.2.2 b.2.2⟩

inductive Perm | e | p12 | p13 | p23 | p123 | p132 deriving DecidableEq
abbrev Rule := Perm × Perm
def perm {α : Type} (p : Perm) (x y z : α) : Tri α :=
  match p with
  | .e => (x,y,z)
  | .p12 => (y,x,z)
  | .p13 => (z,y,x)
  | .p23 => (x,z,y)
  | .p123 => (z,x,y)
  | .p132 => (y,z,x)

def go {α : Type} (add : α → α → α) (F : Rule) (b : Bool) (x : Tri α) : Tri α :=
  if b then perm F.2 x.1 x.2.1 (add x.1 x.2.2)
  else perm F.1 x.2.1 x.2.2 (add x.1 x.2.2)
abbrev step := @go Nat Nat.add
abbrev child := @go V plus
def root : V := (1,1,1)
def peak (x : V) := max x.1 (max x.2.1 x.2.2)
theorem mono (F : Rule) (b : Bool) {x y : V} (h : below x y) :
    below (step F b x) (step F b y) := by
  have ha := Nat.add_le_add h.1 h.2.2
  cases b
  · cases hP : F.1 <;> simp [step, go, perm, hP, below, ha, h.2.1, h.2.2]
  · cases hP : F.2 <;> simp [step, go, perm, hP, below, ha, h.1, h.2.1]

inductive Reach (F : Rule) : Nat → V → Prop
  | zero : Reach F 0 root
  | next {n x} (b : Bool) : Reach F n x → Reach F (n+1) (step F b x)
def Cover (F : Rule) (n : Nat) (L : List V) :=
  (∀ x ∈ L, Reach F n x) ∧ (∀ x, Reach F n x → ∃ y ∈ L, below x y)
def IsPeak (F : Rule) (n m : Nat) :=
  (∃ x, Reach F n x ∧ peak x = m) ∧ (∀ x, Reach F n x → peak x ≤ m)

inductive Mode | nar | pad | fib | neg | two | one deriving DecidableEq
-- neg stores (u, v-u, w-v); its shift is a nonnegative linear map.
def tick (d : Mode) (x : V) : V :=
  let (a,b,c) := x
  match d with
  | .nar => (b,c,c+a)
  | .pad => (b,c,b+a)
  | .fib => (a+b,c,b+c)
  | .neg => (a+b,c,a+2*b+c)
  | .two => (b,c,2*c+2*b+a)
  | .one => (b,c,2*c+b+a)
def ev (d : Mode) : Nat → V → Nat
  | 0, x => x.1
  | r+1, x => ev d r (tick d x)
theorem ev_add (d : Mode) (r : Nat) (x y : V) :
    ev d r (plus x y) = ev d r x + ev d r y := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    have e : tick d (plus x y) = plus (tick d x) (tick d y) := by
      obtain ⟨a,b,c⟩ := x
      obtain ⟨u,v,w⟩ := y
      cases d <;> simp [tick, plus] <;> omega
    simp only [ev,e,ih]
theorem ev_le (d : Mode) (r : Nat) {x y : V} (h : below x y) :
    ev d r x ≤ ev d r y := by
  induction r generalizing x y with
  | zero => exact h.1
  | succ r ih =>
    apply ih
    obtain ⟨a,b,c⟩ := x
    obtain ⟨u,v,w⟩ := y
    simp only [below] at *
    cases d <;> simp [tick] <;> omega
theorem eval_child (d : Mode) (r : Nat) (F : Rule) (b : Bool) (x : B) :
    each (ev d r) (child F b x) = step F b (each (ev d r) x) := by
  cases b
  · cases h : F.1 <;> simp [step,child,go,perm,h,each,ev_add]
  · cases h : F.2 <;> simp [step,child,go,perm,h,each,ev_add]

def evals (d : Mode) (r : Nat) (L : List B) := L.map (each (ev d r))
def kids (F : Rule) (L : List B) :=
  L.flatMap fun x => [child F false x, child F true x]
def dom (x y : B) : Bool := leq x.1 y.1 && leq x.2.1 y.2.1 && leq x.2.2 y.2.2
def link (F : Rule) (U V : List B) : Bool :=
  let Z := kids F U
  V.all (fun v => Z.contains v) && Z.all fun z => V.any (dom z)
def checkPeak (L : List B) (m : V) : Bool :=
  L.all (fun x => leq x.1 m && leq x.2.1 m && leq x.2.2 m) &&
  L.any (fun x => x.1 == m || x.2.1 == m || x.2.2 == m)

variable {F : Rule} {n : Nat} {U W : List B} {d : Mode} {r : Nat}
theorem advance (h : Cover F n (evals d r U)) (ok : link F U W = true) :
    Cover F (n+1) (evals d r W) := by
  simp only [link, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem] at ok
  constructor
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨u,hu,huv⟩ := List.mem_flatMap.mp (ok.1 v hv)
    have hh := h.1 _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at huv
    rcases huv with rfl | rfl <;> rw [eval_child] <;> exact .next _ hh
  · intro y hy
    cases hy with
    | @next _ x b hx =>
      obtain ⟨v,hv,hxv⟩ := h.2 x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      have hk : child F b u ∈ kids F U := by
        apply List.mem_flatMap.mpr
        exact ⟨u,hu,by cases b <;> simp⟩
      obtain ⟨w,hw,hw'⟩ := ok.2 _ hk
      refine ⟨_, List.mem_map.mpr ⟨w,hw,rfl⟩, trans (mono _ _ hxv) ?_⟩
      rw [← eval_child]
      simp only [dom,Bool.and_eq_true,leq_spec] at hw'
      exact ⟨ev_le d r hw'.1.1,ev_le d r hw'.1.2,ev_le d r hw'.2⟩

theorem readPeak {m : V} (h : Cover F n (evals d r U)) (ok : checkPeak U m = true) :
    IsPeak F n (ev d r m) := by
  simp only [checkPeak, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, leq_spec] at ok
  have bnd : ∀ x, Reach F n x → peak x ≤ ev d r m := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h.2 _ hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have H := ok.1 _ hv
    exact Nat.max_le.mpr ⟨Nat.le_trans hxy.1 (ev_le d r H.1.1),
      Nat.max_le.mpr ⟨Nat.le_trans hxy.2.1 (ev_le d r H.1.2),
      Nat.le_trans hxy.2.2 (ev_le d r H.2)⟩⟩
  refine ⟨?_,bnd⟩
  obtain ⟨v,hv,e⟩ := ok.2
  have hh := h.1 _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  refine ⟨_,hh,Nat.le_antisymm (bnd _ hh) ?_⟩
  simp only [peak,each]
  rcases e with (e|e)|e <;> rw [← e] <;> omega

def allRows (F : Rule) : Nat → List V
  | 0 => [root]
  | i+1 => (allRows F i).flatMap fun x => [step F false x,step F true x]
theorem allRows_spec {v : V} : v ∈ allRows F n ↔ Reach F n v := by
  induction n generalizing v with
  | zero =>
    simp only [allRows, List.mem_singleton]
    exact ⟨fun h => h ▸ Reach.zero,fun h => by cases h; rfl⟩
  | succ n ih =>
    simp only [allRows,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,ih]
    constructor
    · rintro ⟨x,hx,rfl | rfl⟩ <;> exact .next _ hx
    · intro h
      cases h with
      | next b hx => exact ⟨_,hx,by cases b <;> simp⟩

def rowMax : List V → Nat
  | [] => 0
  | x :: xs => max (peak x) (rowMax xs)
def M (F : Rule) (n : Nat) := rowMax (allRows F n)
theorem max_iff (L : List V) (m : Nat) : rowMax L ≤ m ↔ ∀ x ∈ L, peak x ≤ m := by
  induction L with
  | nil => simp [rowMax]
  | cons x L ih => simp [rowMax, Nat.max_le, ih]
theorem M_eq {m : Nat} (h : IsPeak F n m) : M F n = m := by
  obtain ⟨⟨x,hx,he⟩,hu⟩ := h
  exact Nat.le_antisymm ((max_iff _ _).mpr fun y hy => hu _ (allRows_spec.mp hy))
    (he ▸ (max_iff _ _).mp (Nat.le_refl _) x (allRows_spec.mpr hx))
theorem base (F : Rule) : Cover F 0 [root] := by
  constructor
  · intro x hx
    rw [List.mem_singleton] at hx
    exact hx ▸ .zero
  · intro x hx
    cases hx
    exact ⟨root,by simp, by simp [below]⟩

def liftV (v : V) : B := each (fun x => (x,0,0)) v
def promote (L : List V) := L.map liftV
theorem initEq (L : List V) : evals .one 0 (promote L) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih
theorem boot {L L' : List V} (h : Cover F n L)
    (ok : link F (promote L) (promote L') = true) : Cover F (n+1) L' := by
  rw [← initEq L] at h
  rw [← initEq L']
  exact advance h ok
theorem valAt {L : List V} {m : Nat} (h : Cover F n L)
    (ok : checkPeak (promote L) (m,0,0) = true) : M F n = m := by
  rw [← initEq L] at h
  exact M_eq (readPeak h ok)

def shift (d : Mode) (L : List B) := L.map (each (tick d))
theorem eval_shift (d : Mode) (r : Nat) (L : List B) :
    evals d r (shift d L) = evals d (r+1) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih
def relation (d : Mode) (u v w z : Nat) : Prop :=
  match d with
  | .nar => z = w+u
  | .pad => z = v+u
  | .fib => z+u = 2*w
  | .neg => z + u = 2*w+v
  | .two => z = 2*w+2*v+u
  | .one => z = 2*w+v+u
theorem ev_rec (d : Mode) (k : Nat) (v : V) :
    relation d (ev d k v) (ev d (k+1) v) (ev d (k+2) v) (ev d (k+3) v) := by
  induction k generalizing v with
  | zero =>
    obtain ⟨x,y,z⟩ := v
    cases d <;> simp [relation,ev,tick] <;> omega
  | succ k ih => exact ih (tick d v)
end Trip

