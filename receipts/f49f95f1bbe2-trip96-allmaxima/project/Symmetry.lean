import Frontier
set_option autoImplicit false
namespace Trip
def turn (p : Perm) (x : V) := perm p x.1 x.2.1 x.2.2
def inv : Perm → Perm
  | .p123 => .p132
  | .p132 => .p123
  | p => p
theorem turn_inv (p : Perm) (x : V) : turn p (turn (inv p) x) = x := by
  cases p <;> rfl
theorem peak_turn (p : Perm) (x : V) : peak (turn p x) = peak x := by
  cases p <;> simp [peak,turn,perm] <;> omega
def walk (T : Bool → V → V) : List Bool → V
  | [] => root
  | b::w => T b (walk T w)
theorem reach_walk (F : Rule) (w : List Bool) :
    Reach F w.length (walk (step F) w) := by
  induction w with
  | nil => exact .zero
  | cons b w ih => exact .next b ih
theorem walk_reach {F : Rule} {n : Nat} {v : V} (h : Reach F n v) :
    ∃ w : List Bool, w.length = n ∧ walk (step F) w = v := by
  induction h with
  | zero => exact ⟨[],rfl,rfl⟩
  | next b _ ih =>
    obtain ⟨w,rfl,rfl⟩ := ih
    exact ⟨b::w,rfl,rfl⟩
theorem M_le (F : Rule) (n m : Nat) :
    M F n ≤ m ↔ ∀ w : List Bool, w.length = n → peak (walk (step F) w) ≤ m := by
  unfold M
  rw [max_iff]
  constructor
  · rintro h w rfl
    exact h _ (allRows_spec.mpr (reach_walk F w))
  · intro h v hv
    obtain ⟨w,e,rfl⟩ := walk_reach (allRows_spec.mp hv)
    exact h w e
-- Row-vector rule (p, tau0 p^{-1}, tau1 p^{-1}) with canonical (e,tau0,tau1).
def fullStep (p : Perm) (F : Rule) (b : Bool) (x : V) :=
  turn (inv p) (step F b (turn p x))
theorem normalize (p : Perm) (F : Rule) (w : List Bool) :
    turn p (walk (fullStep p F) w) = walk (step F) w := by
  induction w with
  | nil => cases p <;> rfl
  | cons b w ih => simp only [walk,fullStep,turn_inv,ih]
theorem full_max (p : Perm) (F : Rule) (n m : Nat) :
    M F n ≤ m ↔ ∀ w : List Bool, w.length = n → peak (walk (fullStep p F) w) ≤ m := by
  rw [M_le]
  simp only [← normalize p F, peak_turn]

def flips (F G : Rule) := ∀ (b : Bool) (v : V),
  turn .p13 (step F b v) = step G (!b) (turn .p13 v)
theorem flip_walk {F G : Rule} (h : flips F G) (w : List Bool) :
    turn .p13 (walk (step F) w) = walk (step G) (w.map Bool.not) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [walk,List.map_cons,h b,ih]
theorem flip_le {F G : Rule} (h : flips F G) (n : Nat) : M F n ≤ M G n := by
  apply (M_le _ _ _).mpr
  intro w e
  rw [← peak_turn .p13, flip_walk h]
  exact (M_le _ _ _).mp (Nat.le_refl (M G n)) _ (by simp [e])
theorem flip_eq {F G : Rule} (h : flips F G) : M F = M G := by
  have hh : flips G F := by
    intro b x
    have e := h (!b) (turn .p13 x)
    rw [Bool.not_not, show turn .p13 (turn .p13 x) = x from rfl] at e
    rw [← e]
    rfl
  funext n
  exact Nat.le_antisymm (flip_le h n) (flip_le hh n)
theorem mirror485 : M (.p13, .e) = M (.p123, .p12) := by
  apply flip_eq
  intro t x
  cases t <;> simp [turn,step,go,perm,Nat.add_comm]
theorem mirror486 : M (.p13, .p23) = M (.p23, .p12) := by
  apply flip_eq
  intro t x
  cases t <;> simp [turn,step,go,perm,Nat.add_comm]
theorem mirror487 : M (.p13, .p132) = M (.p132, .p12) := by
  apply flip_eq
  intro t x
  cases t <;> simp [turn,step,go,perm,Nat.add_comm]
theorem mirror488 : M (.p23, .e) = M (.p123, .p23) := by
  apply flip_eq
  intro t x
  cases t <;> simp [turn,step,go,perm,Nat.add_comm]
theorem mirror489 : M (.p123, .p132) = M (.p132, .e) := by
  apply flip_eq
  intro t x
  cases t <;> simp [turn,step,go,perm,Nat.add_comm]
#print axioms full_max
#print axioms mirror489
end Trip
