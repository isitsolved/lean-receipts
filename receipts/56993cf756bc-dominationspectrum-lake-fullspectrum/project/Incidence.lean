import Dense
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def sumL : List α → (α → Nat) → Nat
| [], _ => 0
| x :: l, f => f x + sumL l f

def total (f : α → Nat) := sumL G.vs f

theorem totAdd (f g : α → Nat) : G.total (fun x => f x + g x) = G.total f + G.total g := by
  unfold total; induction G.vs with
  | nil => rfl
  | cons x l ih => simp only [sumL,ih]; omega

theorem totLe {f g : α → Nat} (h : ∀ x, f x ≤ g x) : G.total f ≤ G.total g := by
  unfold total; induction G.vs with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x) ih

def wt (A : S α) (k : Nat) (x : α) := if A x then k else 0

theorem totWt (A : S α) (k : Nat) : G.total (wt A k) = G.c A * k := by
  unfold total c; induction G.vs with
  | nil => simp [num,sumL]
  | cons x l ih => rw [sumL,num,ih,Nat.add_mul]; by_cases h : A x <;> simp [wt,h]

theorem flipList (l r : List α) (B : α → α → Prop) :
    sumL l (fun x => num r (B x)) = sumL r (fun y => num l (fun x => B x y)) := by
  induction l with
  | nil => induction r with
    | nil => rfl
    | cons x r ih => simp only [sumL,num] at *; omega
  | cons x l ih =>
    rw [sumL,ih]
    clear ih
    induction r with
    | nil => simp [num,sumL]
    | cons y r ih => simp only [num,sumL] at ih ⊢; omega

theorem flip (B : α → α → Prop) :
    G.total (fun x => G.c (B x)) = G.total (fun y => G.c (fun x => B x y)) :=
  flipList G.vs G.vs B

theorem point {P : S α} (x : α) (p : P x) (n : Nat) : wt P n x = n := by simp [wt,p]

theorem incidence {R W : S α} {u v : Nat} (B : α → α → Prop)
    (lower : ∀ x, R x → u ≤ G.c (fun y => B x y))
    (upper : ∀ y, G.c (fun x => B x y) ≤ wt W v y) :
    G.c R * u ≤ G.c W * v := by
  rw [← G.totWt,← G.totWt]
  apply Nat.le_trans _ (G.totLe upper)
  rw [← G.flip B]
  apply G.totLe; intro x; by_cases p : R x
  · rw [point x p]; exact lower x p
  · simp [wt,p]

theorem largeTriple {A : S α} {x y : α} {d : Nat} (lo : G.Low A d) (hd : 2 ≤ d)
    (ax : A x) (ay : A y) (xy : x ≠ y)
    (sz : G.c A ≤ 2*d + G.c (A ∖ₛ G.taken (two x y)))
    (many : 5 ≤ G.c (A ∖ₛ G.taken (two x y))) :
    ∃ z, 3 ≤ G.c ((A ∖ₛ G.taken (two x y)) ∩ₛ G.sees z) := by
  apply Classical.byContradiction; intro small
  let R := A ∖ₛ G.taken (two x y)
  let B := fun a b => R a ∧ A b ∧ G.sees b a
  have l : ∀ a, R a → d+1 ≤ G.c (fun b => B a b) := by
    intro a ra
    have t : d ≤ G.c (G.nb A a) := lo ra.1
    have p := G.up (A:=G.nb A a) (B:=fun b => B a b)
      (fun b h => ⟨ra,h.1,Or.inr (G.sym h.2)⟩) (fun h => G.irr _ h.2) ⟨ra,ra.1,Or.inl rfl⟩
    omega
  have u : ∀ b, G.c (fun a => B a b) ≤ wt (A ∖ₛ two x y) 2 b := by
    intro b; by_cases p : (A ∖ₛ two x y) b
    · rw [point b p]; apply Nat.le_trans (G.mono (B:=R ∩ₛ G.sees b) (fun _ h => ⟨h.1,h.2.2⟩))
      have f : ¬3 ≤ G.c (R ∩ₛ G.sees b) := fun h => small ⟨_,h⟩; omega
    · rw [G.zero (A:=fun a => B a b) (by
        intro a h; apply p; exact ⟨h.2.1,fun t => h.1.2 ⟨b,t,h.2.2⟩⟩)]
      exact Nat.zero_le _
  have z := G.incidence B l u
  have p := G.drop2 ax ay xy
  change G.c A ≤ 2*d + G.c R at sz
  change 5 ≤ G.c R at many
  rw [Nat.mul_add,Nat.mul_one] at z
  have v := Nat.mul_le_mul_left (G.c R-4) hd
  rw [Nat.sub_mul,Nat.sub_mul] at v
  have j := Nat.mul_le_mul_right d many
  omega

end
end DMatch.Graph
