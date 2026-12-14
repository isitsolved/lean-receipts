import Symmetry
import Series
set_option autoImplicit false
namespace Trip
def perms : List Perm := [.e,.p12,.p13,.p23,.p123,.p132]
-- Composition in row-vector order.
def compose : Perm → Perm → Perm
 | .e, .e => .e
 | .e, .p12 => .p12
 | .e, .p13 => .p13
 | .e, .p23 => .p23
 | .e, .p123 => .p123
 | .e, .p132 => .p132
 | .p12, .e => .p12
 | .p12, .p12 => .e
 | .p12, .p13 => .p123
 | .p12, .p23 => .p132
 | .p12, .p123 => .p13
 | .p12, .p132 => .p23
 | .p13, .e => .p13
 | .p13, .p12 => .p132
 | .p13, .p13 => .e
 | .p13, .p23 => .p123
 | .p13, .p123 => .p23
 | .p13, .p132 => .p12
 | .p23, .e => .p23
 | .p23, .p12 => .p123
 | .p23, .p13 => .p132
 | .p23, .p23 => .e
 | .p23, .p123 => .p12
 | .p23, .p132 => .p13
 | .p123, .e => .p123
 | .p123, .p12 => .p23
 | .p123, .p13 => .p12
 | .p123, .p23 => .p13
 | .p123, .p123 => .p132
 | .p123, .p132 => .e
 | .p132, .e => .p132
 | .p132, .p12 => .p13
 | .p132, .p13 => .p23
 | .p132, .p23 => .p12
 | .p132, .p123 => .e
 | .p132, .p132 => .p123
theorem compose_ok (p q : Perm) (x : V) :
    turn (compose p q) x = turn q (turn p x) := by cases p <;> cases q <;> rfl
abbrev Triple := Perm × Rule
def translate (p : Perm) (F : Rule) : Triple :=
  (p,compose F.1 (inv p),compose F.2 (inv p))
def actual (t : Triple) (b : Bool) (x : V) := step t.2 b (turn t.1 x)
theorem matchesFull (p : Perm) (F : Rule) : actual (translate p F) = fullStep p F := by
  funext b x
  cases b
  · exact compose_ok F.1 (inv p) ((turn p x).2.1,(turn p x).2.2,(turn p x).1+(turn p x).2.2)
  · exact compose_ok F.2 (inv p) ((turn p x).1,(turn p x).2.1,(turn p x).1+(turn p x).2.2)
def norm (t : Triple) : Rule := (compose t.2.1 t.1, compose t.2.2 t.1)
theorem normal (t : Triple) (w : List Bool) :
    turn t.1 (walk (actual t) w) = walk (step (norm t)) w := by
  induction w with
  | nil => cases t.1 <;> rfl
  | cons b w h =>
    simp only [walk, ← h, actual]
    cases b
    · exact (compose_ok t.2.1 t.1 ((turn t.1 _).2.1,(turn t.1 _).2.2,
        (turn t.1 _).1+(turn t.1 _).2.2)).symm
    · exact (compose_ok t.2.2 t.1 ((turn t.1 _).1,(turn t.1 _).2.1,
        (turn t.1 _).1+(turn t.1 _).2.2)).symm
namespace Low
abbrev Mask := Tri Bool
def start : Mask := (true,true,true)
def ones (v : V) : Mask := each (fun n => n == 1) v
def alive (u : Mask) := u.1 || u.2.1 || u.2.2
def wt (h : Bool) (u : Mask) : Int :=
  if h then (alive u).toNat else u.1.toNat + u.2.1.toNat + u.2.2.toNat
def pos (v : V) := 0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2
def δ (f : Rule) := go (fun (_ _ : Bool) => false) f
def turnB (p : Perm) (u : Mask) := perm p u.1 u.2.1 u.2.2
def run {α : Type} (T : Bool → α → α) (u : α) : List Bool → α
  | [] => u
  | b::w => run T (T b u) w
theorem runRev (f : Rule) (w : List Bool) :
    run (step f) root w = walk (step f) w.reverse := by
  have aux (u : V) (b : Bool) (l : List Bool) :
      run (step f) u (l ++ [b]) = step f b (run (step f) u l) := by
    induction l generalizing u with
    | nil => rfl
    | cons a l ih => exact ih _
  suffices ∀ l, run (step f) root l.reverse = walk (step f) l by
    simpa using this w.reverse
  intro l
  induction l with
  | nil => rfl
  | cons b w ih => rw [List.reverse_cons,aux,ih]; rfl
theorem oneStep (f : Rule) (b : Bool) (v : V) (h : pos v) :
    pos (step f b v) ∧ ones (step f b v) = δ f b (ones v) := by
  rcases f with ⟨p,q⟩
  cases b
  · cases p <;> simp [step,go,perm,pos,ones,each,δ] <;> unfold pos at h <;> omega
  · cases q <;> simp [step,go,perm,pos,ones,each,δ] <;> unfold pos at h <;> omega
theorem exactRun (f : Rule) (w : List Bool) (v : V) (h : pos v) :
    pos (run (step f) v w) ∧ ones (run (step f) v w) = run (δ f) (ones v) w := by
  induction w generalizing v with
  | nil => exact ⟨h,rfl⟩
  | cons b w ih =>
    obtain ⟨h1,h2⟩ := oneStep f b v h
    simpa only [run,h2] using ih _ h1
def vertex (t : Triple) (w : List Bool) := walk (actual t) w.reverse
def readMask (t : Triple) (w : List Bool) :=
  turnB (inv t.1) (run (δ (norm t)) start w)
theorem positions (t : Triple) (w : List Bool) :
    pos (vertex t w) ∧ ones (vertex t w) = readMask t w := by
  have a := exactRun (norm t) w root (by unfold pos root; decide)
  rw [runRev,← normal] at a
  change pos (turn t.1 (vertex t w)) ∧ ones (turn t.1 (vertex t w)) =
    run (δ (norm t)) start w at a
  unfold readMask
  rw [← a.2]
  have aux (p : Perm) (v : V) (hp : pos (turn p v)) :
      pos v ∧ ones v = turnB (inv p) (ones (turn p v)) := by
    cases p <;> simp [turn,perm,pos] at hp <;> exact ⟨by unfold pos; omega,rfl⟩
  exact aux _ _ a.1
theorem liveStep (f : Rule) (u : Mask) (h : alive u = true) :
    ∃ b, alive (δ f b u) = true := by
  have e (p : Perm) (x y : Bool) : alive (perm p x y false) = (x || y) := by
    cases p <;> cases x <;> cases y <;> rfl
  by_cases k : (u.2.1 || u.2.2) = true
  · exact ⟨false,(e _ _ _).trans k⟩
  · refine ⟨true,(e f.2 u.1 u.2.1).trans ?_⟩
    simp [alive] at h k ⊢
    grind
theorem live (f : Rule) (n : Nat) (u : Mask) (h : alive u = true) :
    ∃ w : List Bool, w.length = n ∧ alive (run (δ f) u w) = true := by
  induction n generalizing u with
  | zero => exact ⟨[],rfl,h⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := liveStep f u h
    obtain ⟨w,hw,ha⟩ := ih _ hb
    exact ⟨b::w,by simp [hw],ha⟩
theorem minimum (t : Triple) (n : Nat) :
    (∀ w, List.length w = n → pos (vertex t w)) ∧
    ∃ w, List.length w = n ∧ alive (ones (vertex t w)) = true := by
  refine ⟨fun w _ => (positions t w).1,?_⟩
  obtain ⟨w,hw,h⟩ := live (norm t) n start rfl
  refine ⟨w,hw,?_⟩
  have e (p : Perm) (u : Mask) : alive (turnB p u) = alive u := by
    cases p <;> simp [alive,turnB,perm,Bool.or_comm,Bool.or_left_comm]
  rw [(positions t w).2,readMask,e]; exact h
def sumWords (g : List Bool → Int) : Nat → Int
  | 0 => g []
  | n+1 => sumWords (fun w => g (false::w)) n + sumWords (fun w => g (true::w)) n
def count (t : Triple) (h : Bool) := sumWords fun w => wt h (ones (vertex t w))
def seq (f : Rule) (h : Bool) (u : Mask) := sumWords fun w => wt h (run (δ f) u w)
theorem normalized (t : Triple) (h : Bool) : count t h = seq (norm t) h start := by
  unfold count seq
  congr 1
  funext w
  rw [(positions t w).2,readMask]
  have e (p : Perm) (u : Mask) : wt h (turnB p u) = wt h u := by
    rcases u with ⟨a,b,c⟩
    cases p <;> cases a <;> cases b <;> cases c <;> cases h <;> rfl
  exact e _ _
#print axioms positions
#print axioms minimum
end Low
end Trip

