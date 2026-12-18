import Std

/-! Elementary finite-set counting, with a fixed enumeration of the vertex type. -/
namespace DMatch
open Classical
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

abbrev S (α : Type) := α → Prop
variable {α β : Type}
def incl (P Q : S α) := ∀ ⦃x⦄, P x → Q x
def apart (P Q : S α) := ∀ ⦃x⦄, P x → Q x → False
def join (P Q : S α) : S α := fun x => P x ∨ Q x
def meet (P Q : S α) : S α := fun x => P x ∧ Q x
def diff (P Q : S α) : S α := fun x => P x ∧ ¬Q x
def one (x : α) : S α := fun y => y = x
def two (x y : α) : S α := fun z => z = x ∨ z = y
def allV : S α := fun _ => True
def noneV : S α := fun _ => False
infix:50 " ⊑ " => incl
infixl:65 " ∪ₛ " => join
infixl:70 " ∩ₛ " => meet
infixl:70 " ∖ₛ " => diff

theorem minBy (P : β → Prop) (c : β → Nat) (h : ∃ b, P b) :
    ∃ x, P x ∧ ∀ y, P y → c x ≤ c y := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ n, ∀ b, P b → c b ≤ n → ∃ x, P x ∧ ∀ y, P y → c x ≤ c y from this _ x hx (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro b hb cb; exact ⟨b,hb,fun y _ => by omega⟩
  | succ n ih =>
    intro b hb cb
    by_cases ex : ∃ y, P y ∧ c y ≤ n
    · obtain ⟨y,hy,cy⟩ := ex; exact ih y hy cy
    · refine ⟨b,hb,?_⟩
      intro y hy; have : ¬ c y ≤ n := fun h => ex ⟨y,hy,h⟩; omega

theorem maxBy (P : β → Prop) (c : β → Nat) (h : ∃ b, P b) (m : Nat)
    (bnd : ∀ x, P x → c x ≤ m) : ∃ x, P x ∧ ∀ y, P y → c y ≤ c x := by
  obtain ⟨x,hx,hm⟩ := minBy P (fun z => m - c z) h
  refine ⟨x,hx,?_⟩; intro y hy
  have := hm y hy; have := bnd y hy; omega

structure Graph (α : Type) where
  vs : List α
  uniq : vs.Nodup
  full : ∀ x, x ∈ vs
  E : α → α → Prop
  sym : ∀ ⦃x y⦄, E x y → E y x
  irr : ∀ x, ¬ E x x

namespace Graph
variable (G : Graph α)

def num : List α → S α → Nat
| [], _ => 0
| x :: xs, A => (if A x then 1 else 0) + num xs A

def c (A : S α) : Nat := num G.vs A

theorem mono {A B : S α} (h : A ⊑ B) : G.c A ≤ G.c B := by
  unfold c
  induction G.vs with
  | nil => simp [num]
  | cons x l ih =>
    simp only [num]; apply Nat.add_le_add _ ih
    by_cases ax : A x
    · simp [ax,h ax]
    · simp [ax]

theorem exte {A B : S α} (h : ∀ x, A x ↔ B x) : G.c A = G.c B := by
  rw [show A = B from funext (fun x => propext (h x))]

theorem part (A B : S α) : G.c (A ∩ₛ B) + G.c (A ∖ₛ B) = G.c A := by
  unfold c
  induction G.vs with
  | nil => simp [num]
  | cons x l ih =>
    simp only [num]; by_cases a : A x <;> by_cases b : B x <;>
      simp only [show (A ∩ₛ B) x ↔ A x ∧ B x from Iff.rfl,
        show (A ∖ₛ B) x ↔ A x ∧ ¬B x from Iff.rfl,a,b,not_true_eq_false,not_false_eq_true,
        and_true,and_false,true_and,false_and,if_true,if_false] <;> omega

theorem sumdiff {A B : S α} (h : B ⊑ A) : G.c (A ∖ₛ B) + G.c B = G.c A := by
  have e : G.c (A ∩ₛ B) = G.c B := G.exte (fun _ => ⟨fun a => a.2,fun b => ⟨h b,b⟩⟩)
  have := G.part A B; omega

theorem add (A B : S α) : G.c (A ∪ₛ B) + G.c (A ∩ₛ B) = G.c A + G.c B := by
  have p := G.sumdiff (A:= A ∪ₛ B) (B:=B) (fun _ b => Or.inr b)
  have e : G.c ((A ∪ₛ B) ∖ₛ B) = G.c (A ∖ₛ B) := G.exte (fun x =>
    ⟨fun a => ⟨a.1.resolve_right a.2,a.2⟩,fun b => ⟨Or.inl b.1,b.2⟩⟩)
  have := G.part A B; omega

theorem bound (A B : S α) : G.c (A ∪ₛ B) ≤ G.c A + G.c B := by
  have := G.add A B; omega

theorem zero {A : S α} (h : ∀ x, ¬A x) : G.c A = 0 := by
  unfold c; induction G.vs with
  | nil => rfl
  | cons a l ih => simp [num,h a,ih]

theorem nilc : G.c noneV = 0 := G.zero (fun _ => id)

theorem onec (x : α) : G.c (one x) = 1 := by
  suffices ∀ l : List α, l.Nodup → num l (one x) = if x ∈ l then 1 else 0 by
    simpa [c, G.full x] using this G.vs G.uniq
  intro l; induction l with
  | nil => simp [num]
  | cons a l ih =>
    intro h
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [num,ih hl]; by_cases ae : a = x
    · subst a; simp [one,ha]
    · simp [one,ae,Ne.symm ae]

theorem pos {A : S α} {x : α} (h : A x) : 1 ≤ G.c A := by
  rw [← G.onec x]; exact G.mono (fun _ a => by rw [show _ = x from a]; exact h)

theorem somev {A : S α} (h : 0 < G.c A) : ∃ x, A x := by
  apply Classical.byContradiction; intro hh; have := G.zero (A:=A) (fun x t => hh ⟨x,t⟩); omega

theorem sep {A B : S α} (h : apart A B) : G.c (A ∪ₛ B) = G.c A + G.c B := by
  have p := G.zero (A:=A ∩ₛ B) (fun _ a => h a.1 a.2); have := G.add A B; omega

theorem disle {A B C : S α} (ha : A ⊑ C) (hb : B ⊑ C) (h : apart A B) : G.c A + G.c B ≤ G.c C := by
  rw [← G.sep h]; exact G.mono (fun _ t => t.elim (fun a => ha a) (fun b => hb b))

theorem twoc {x y : α} (ne : x ≠ y) : G.c (two x y) = 2 := by
  have ap : apart (one x) (one y) := fun _ a b => ne (Eq.trans (Eq.symm a) b)
  change G.c (one x ∪ₛ one y) = 2
  rw [G.sep ap,G.onec,G.onec]

theorem ge2 {A : S α} {x y : α} (a : A x) (b : A y) (ne : x ≠ y) : 2 ≤ G.c A := by
  rw [← G.twoc ne]; apply G.mono; intro z h; rcases h with rfl|rfl <;> assumption

theorem push (A : S α) (x : α) : G.c (A ∪ₛ one x) ≤ G.c A + 1 := by
  simpa only [G.onec] using G.bound A (one x)

theorem grow {A : S α} {x : α} (hx : ¬A x) : G.c (A ∪ₛ one x) = G.c A + 1 := by
  have : apart A (one x) := by intro y hy ye; change y = x at ye; subst y; exact hx hy
  rw [G.sep this,G.onec]

theorem up {A B : S α} {x : α} (h : A ⊑ B) (a : ¬A x) (b : B x) : G.c A + 1 ≤ G.c B := by
  rw [← G.grow a]; apply G.mono; intro y m
  exact m.elim (fun t => h t) (fun e => by rw [show y=x from e]; exact b)

theorem drop {A : S α} {x : α} (a : A x) : G.c (A ∖ₛ one x) + 1 = G.c A := by
  rw [← G.onec x]; exact G.sumdiff (by intro y e; rw [show y=x from e]; exact a)

theorem drop2 {A : S α} {x y : α} (ax : A x) (ay : A y) (ne : x ≠ y) :
    G.c (A ∖ₛ two x y) + 2 = G.c A := by
  rw [← G.twoc ne]; apply G.sumdiff; intro z h; rcases h with rfl|rfl <;> assumption

theorem pick {A : S α} {k : Nat} (h : k ≤ G.c A) : ∃ B, B ⊑ A ∧ G.c B = k := by
  induction k with
  | zero => exact ⟨noneV,fun _ e => False.elim e,G.nilc⟩
  | succ k ih =>
    obtain ⟨B,b,e⟩ := ih (by omega)
    have := G.sumdiff b
    obtain ⟨x,ax,bx⟩ := G.somev (A:=A ∖ₛ B) (by omega)
    refine ⟨B ∪ₛ one x,?_,by rw [G.grow bx,e]⟩
    intro y m; exact m.elim (fun t => b t) (fun t => by rw [show y=x from t]; exact ax)

theorem cardall : G.c allV = G.vs.length := by
  unfold c; induction G.vs with
  | nil => rfl
  | cons x l ih => simp only [num,show allV x from trivial, if_true,ih,List.length_cons]; omega

theorem cap (A : S α) : G.c A ≤ G.c allV := G.mono (fun _ _ => trivial)

theorem ne {x y : α} (e : G.E x y) : x ≠ y := by intro h; subst y; exact G.irr x e

def TF := ∀ ⦃x y z⦄, G.E x y → G.E y z → G.E z x → False

def nb (A : S α) (v : α) : S α := fun x => A x ∧ G.E v x
def degree (A : S α) (v : α) : Nat := G.c (G.nb A v)
def Low (A : S α) (b : Nat) := ∀ ⦃x⦄, A x → b ≤ G.degree A x
def sees (w x : α) := x = w ∨ G.E w x
def taken (D : S α) : S α := fun x => ∃ w, D w ∧ G.sees w x
def Dom (A D : S α) := A ⊑ G.taken D

theorem self {D : S α} {x : α} (h : D x) : G.taken D x := ⟨x,h,Or.inl rfl⟩

theorem domL {D F : S α} {x : α} (h : G.taken D x) : G.taken (D ∪ₛ F) x := by
  obtain ⟨w,a,b⟩ := h; exact ⟨w,Or.inl a,b⟩

theorem domR {D F : S α} {x : α} (h : G.taken F x) : G.taken (D ∪ₛ F) x := by
  obtain ⟨w,a,b⟩ := h; exact ⟨w,Or.inr a,b⟩

theorem near {A : S α} {v : α} {b : Nat} (h : G.Low A b) (hv : A v) (hb : 1 ≤ b) :
    ∃ w, A w ∧ G.E v w := G.somev (A:=G.nb A v) (Nat.le_trans hb (h hv))

end Graph
end
end DMatch
