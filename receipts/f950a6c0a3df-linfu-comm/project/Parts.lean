import Std
namespace LF
abbrev W := List Nat
abbrev Ser := W → Rat
def good (s : W) := s.Pairwise (· < ·)
def small (m : Nat) (s : W) := ∀ x ∈ s, m < x
def hi : W → Nat
 | [] => 0
 | x::xs => max x (hi xs)

inductive Cut : W → W → W → Prop
 | nil : Cut [] [] []
 | l {s x y} (a : Nat) : Cut s x y → Cut (a::s) (a::x) y
 | r {s x y} (a : Nat) : Cut s x y → Cut (a::s) x (a::y)

def part : W → (W → W → Rat) → Rat
 | [], f => f [] []
 | a::s, f => part s (fun x y => f (a::x) y) + part s (fun x y => f x (a::y))

variable {s x y : W}
theorem Cut.sub (h : Cut s x y) : x.Sublist s ∧ y.Sublist s := by
  induction h with
  | nil => exact ⟨.slnil,.slnil⟩
  | l a _ ih => exact ⟨.cons_cons a ih.1,.cons a ih.2⟩
  | r a _ ih => exact ⟨.cons a ih.1,.cons_cons a ih.2⟩
theorem Cut.lens (h : Cut s x y) : x.length + y.length = s.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] at * <;> omega
theorem Cut.high (h : Cut s x y) : hi s = max (hi x) (hi y) := by
  induction h <;> simp [hi] at * <;> omega
theorem good.sub {t : W} (h : good s) (p : t.Sublist s) : good t :=
  List.Pairwise.sublist p h
theorem small.sub {m : Nat} {t : W} (h : small m s) (p : t.Sublist s) :
    small m t := fun v hv => h v (p.subset hv)
theorem small.lt {m : Nat} (h : small m s) (e : s ≠ []) : m < hi s := by
  cases s with
  | nil => contradiction
  | cons a s => have := h a (by simp); simp [hi]; omega
theorem part_congr {f g : W → W → Rat} (h : ∀ a b, Cut s a b → f a b = g a b) :
    part s f = part s g := by
  induction s generalizing f g with
  | nil => exact h _ _ .nil
  | cons a s ih =>
    rw [part,part]
    congr 1
    · exact ih (fun _ _ c => h _ _ (.l a c))
    · exact ih (fun _ _ c => h _ _ (.r a c))
theorem part_add (s : W) (f g : W → W → Rat) :
    part s (fun x y => f x y + g x y) = part s f + part s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    simp only [part,ih]; grind
theorem part_mul (s : W) (z : Rat) (f : W → W → Rat) :
    part s (fun x y => z * f x y) = z * part s f := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih => simp only [part,ih,Rat.mul_add]
theorem part_zero (s : W) : part s (fun _ _ => 0) = 0 := by
  induction s <;> simp_all [part,Rat.add_zero]

theorem part_assoc (s : W) (f : W → W → W → Rat) :
    part s (fun xy z => part xy (fun x y => f x y z)) =
    part s (fun x yz => part yz (fun y z => f x y z)) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [part,part]
    simp only [part,part_add]
    rw [ih (fun x y z => f (a::x) y z),ih (fun x y z => f x (a::y) z),
        ih (fun x y z => f x y (a::z))]
    grind

def unit : Ser | [] => 1 | _::_ => 0
theorem part_l (s : W) (f : W → W → Rat) :
    part s (fun x y => unit x * f x y) = f [] s := by
  induction s generalizing f with
  | nil => simp [part,unit]
  | cons a s ih => simp only [part,show ∀ x : W, unit (a::x) = 0 from fun _ => rfl,Rat.zero_mul,part_zero,Rat.zero_add,ih]
theorem part_r (s : W) (f : W → W → Rat) :
    part s (fun x y => unit y * f x y) = f s [] := by
  induction s generalizing f with
  | nil => simp [part,unit]
  | cons a s ih => simp only [part,show ∀ x : W, unit (a::x) = 0 from fun _ => rfl,Rat.zero_mul,part_zero,Rat.add_zero,ih]
end LF
