import Std
set_option autoImplicit false
namespace Wave
abbrev Cells := Int → Int → Prop
def Sub (P Q : Cells) := ∀ ⦃x y⦄, P x y → Q x y
def Box (a b : Int) : Cells := fun x y => a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b
def dot (a : Int) : Cells := fun x y => x = a ∧ y = a
def union (P Q : Cells) : Cells := fun x y => P x y ∨ Q x y

inductive Step (P : Cells) (x y : Int) : Prop where
  | keep : P x y → Step P x y
  | diag : P (x-1) (y-1) → P (x+1) (y+1) → Step P x y
  | anti : P (x-1) (y+1) → P (x+1) (y-1) → Step P x y
  | hor : P (x-1) y → P (x+1) y → Step P x y
  | ver : P x (y-1) → P x (y+1) → Step P x y
  | nw : P (x-1) y → P x (y+1) → Step P x y
  | sw : P (x-1) y → P x (y-1) → Step P x y
  | ne : P (x+1) y → P x (y+1) → Step P x y
  | se : P (x+1) y → P x (y-1) → Step P x y

def run (P : Cells) : Nat → Cells
  | 0 => P
  | t+1 => Step (run P t)

variable {P Q : Cells} {a b x y : Int} {t u : Nat}
theorem mono (h : Sub P Q) (t : Nat) : Sub (run P t) (run Q t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i j e
    change Step _ _ _ at e
    change Step _ _ _
    cases e with
    | keep p => exact .keep (ih p)
    | diag p q => exact .diag (ih p) (ih q)
    | anti p q => exact .anti (ih p) (ih q)
    | hor p q => exact .hor (ih p) (ih q)
    | ver p q => exact .ver (ih p) (ih q)
    | nw p q => exact .nw (ih p) (ih q)
    | sw p q => exact .sw (ih p) (ih q)
    | ne p q => exact .ne (ih p) (ih q)
    | se p q => exact .se (ih p) (ih q)

theorem later (h : t ≤ u) : Sub (run P t) (run P u) := by
  intro i j p
  induction h with
  | refl => exact p
  | step _ ih => exact Step.keep ih

theorem bounded (h : Sub P (Box a b)) (t : Nat) : Sub (run P t) (Box a b) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i j e
    have d := mono ih 1 e
    change Step (Box a b) _ _ at d
    cases d <;> unfold Box at * <;> omega

def flipY (c : Int) (P : Cells) : Cells := fun i j => P i (c-j)

theorem flip_run (P : Cells) (c : Int) (t : Nat) :
    Sub (flipY c (run P t)) (run (flipY c P) t) := by
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih =>
    intro i j e
    change Step (run P t) i (c-j) at e
    change Step _ _ _
    have z (x y : Int) (p : run P t x (c-y)) := @ih x y p
    have m (x : Int) (p : run P t x (c-j-1)) := z x (j+1) (by rwa [show c-(j+1)=c-j-1 by omega])
    have n (x : Int) (p : run P t x (c-j+1)) := z x (j-1) (by rwa [show c-(j-1)=c-j+1 by omega])
    cases e with
    | keep p => exact .keep (z _ _ p)
    | diag p q => exact .anti (m _ p) (n _ q)
    | anti p q => exact .diag (n _ p) (m _ q)
    | hor p q => exact .hor (z _ _ p) (z _ _ q)
    | ver p q => exact .ver (n _ q) (m _ p)
    | nw p q => exact .sw (z _ _ p) (n _ q)
    | sw p q => exact .nw (z _ _ p) (m _ q)
    | ne p q => exact .se (z _ _ p) (n _ q)
    | se p q => exact .ne (z _ _ p) (m _ q)

theorem flip_iff (P : Cells) (c : Int) (t : Nat) (x y : Int) :
    run (flipY c P) t x y ↔ run P t x (c-y) := by
  refine ⟨fun h => ?_,fun h => @flip_run P c t x y h⟩
  have inv : flipY c (flipY c P) = P := by
    funext i j
    simp [flipY, show c-(c-j)=j by omega]
  have w := @flip_run (flipY c P) c t x (c-y)
  rw [inv] at w
  apply w
  change run (flipY c P) t x (c-(c-y))
  rwa [show c-(c-y)=y by omega]

/-- An empty pair of opposite quadrants has a one-speed inner boundary. -/
def Front (m : Int) (u : Nat) : Cells := fun i j =>
  (i ≤ m → m ≤ j → j - i < (u : Int)) ∧
  (j ≤ m → m ≤ i → i - j < (u : Int))

theorem advance (m : Int) (u : Nat) : Sub (Step (Front m u)) (Front m (u+1)) := by
  intro i j e
  cases e <;> unfold Front at * <;> omega

theorem barrier {m : Int} (h : Sub (run P t) (Front m 0)) (u : Nat) :
    Sub (run P (t+u)) (Front m u) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    intro i j e
    exact advance m u (mono ih 1 e)

def Cap (a b : Int) (P : Cells) : Cells := fun i j =>
  (i < a-1 ∧ j < a-1) ∨ (i > b+1 ∧ j > b+1) ∨ (Box a b i j ∧ P i j)

set_option maxHeartbeats 2400000 in
theorem cap_step (ab : a ≤ b) (l : ¬P a a) (r : ¬P b b) :
    Sub (Step (Cap a b P)) (Cap a b (Step P)) := by
  have f {i j} (h : Cap a b P i j) :
      (i < a-1 ∧ j < a-1) ∨ (i > b+1 ∧ j > b+1) ∨
      (Box a b i j ∧ (i ≠ a ∨ j ≠ a) ∧ (i ≠ b ∨ j ≠ b) ∧ P i j) := by
    rcases h with p | p | ⟨p,q⟩
    · exact .inl p
    · exact .inr (.inl p)
    · refine .inr (.inr ⟨p,?_,?_,q⟩)
      · by_cases hi : i = a
        · exact .inr (fun hj => l (by subst i; subst j; assumption))
        · exact .inl hi
      · by_cases hi : i = b
        · exact .inr (fun hj => r (by subst i; subst j; assumption))
        · exact .inl hi
  intro i j e
  by_cases left : i < a-1 ∧ j < a-1
  · exact .inl left
  by_cases right : i > b+1 ∧ j > b+1
  · exact .inr (.inl right)
  refine .inr (.inr ?_)
  cases e with
  | keep p =>
    obtain ⟨s,w⟩ := ((show _ ∨ _ ∨ _ from p).resolve_left left).resolve_left right
    exact ⟨s,.keep w⟩
  | diag p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .diag p' q'⟩
  | anti p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .anti p' q'⟩
  | hor p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .hor p' q'⟩
  | ver p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .ver p' q'⟩
  | nw p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .nw p' q'⟩
  | sw p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .sw p' q'⟩
  | ne p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .ne p' q'⟩
  | se p q =>
    rcases f p with h1|h2|⟨hp,hl,hr,p'⟩ <;> rcases f q with h3|h4|⟨hq,ql,qr,q'⟩ <;>
      unfold Box at * <;> first | omega | exact ⟨by omega, .se p' q'⟩
end Wave

