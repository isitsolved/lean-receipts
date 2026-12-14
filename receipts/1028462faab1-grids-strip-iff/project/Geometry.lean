import Std
set_option autoImplicit false
namespace Grid

abbrev Cells := Nat → Nat → Prop
def Adj (a b : Nat) := a + 1 = b ∨ b + 1 = a
def Near (a b : Nat) := a ≤ b + 1 ∧ b ≤ a + 1
def Inside (l r i : Nat) := l ≤ i ∧ i ≤ r

/-- The eight pairs in Fig. 2, four of them grouped in turn. -/
structure Closed (P : Cells) : Prop where
  hor : ∀ {i j}, P i j → P (i+2) j → P (i+1) j
  ver : ∀ {i j}, P i j → P i (j+2) → P i (j+1)
  pos : ∀ {i j}, P i j → P (i+2) (j+2) → P (i+1) (j+1)
  neg : ∀ {i j}, P i (j+2) → P (i+2) j → P (i+1) (j+1)
  turn : ∀ {i j a b}, Adj i a → Adj j b → P a j → P i b → P i j

def Sub (S P : Cells) := ∀ ⦃x y⦄, S x y → P x y
def Spans (S R : Cells) := ∀ P : Cells, Closed P → Sub S P → Sub R P

theorem Closed.flip {P : Cells} (h : Closed P) : Closed (fun x y => P y x) :=
  ⟨fun a b => h.ver a b, fun a b => h.hor a b, fun a b => h.pos a b,
   fun a b => h.neg b a, fun a b p q => h.turn b a q p⟩

theorem walk {a b s : Nat} {F : Nat → Prop} (hs : Inside a b s) (f : F s)
    (step : ∀ i j, Inside a b i → Inside a b j → Adj i j → F i → F j) :
    ∀ i, Inside a b i → F i := by
  intro i hi
  suffices ∀ d : Nat, i ≤ s + d → s ≤ i + d → F i from this (s+i) (by omega) (by omega)
  intro d
  induction d generalizing i with
  | zero =>
    intro h k
    rwa [show i = s by omega]
  | succ d ih =>
    intro h k
    unfold Inside at *
    by_cases t : i = s
    · exact t.symm ▸ f
    by_cases e : i < s
    · exact step (i+1) i (by omega) hi (.inr rfl) (ih _ (by omega) (by omega) (by omega))
    · exact step (i-1) i (by omega) hi (.inl (by omega)) (ih _ (by omega) (by omega) (by omega))

theorem band {P : Cells} (h : Closed P) {l r b t m : Nat}
    (mid : Inside b t m) (row : ∀ i, Inside l r i → P i m)
    (hit : ∀ j, Inside b t j → ∃ i, Inside l r i ∧ P i j) :
    ∀ j, Inside b t j → ∀ i, Inside l r i → P i j := by
  refine walk (F:=fun j => ∀ i, Inside l r i → P i j) mid row ?_
  intro y z _ hz adj prev
  obtain ⟨i,hi,p⟩ := hit z hz
  refine walk (F:=fun x => P x z) hi p ?_
  intro x w _ hw a old
  exact h.turn (Or.symm a) (Or.symm adj) old (prev w hw)

structure Box where
  l : Nat
  r : Nat
  b : Nat
  t : Nat
  deriving DecidableEq, Repr

namespace Box
def mem (A : Box) : Cells := fun x y => Inside A.l A.r x ∧ Inside A.b A.t y
def hull (A B : Box) : Box := ⟨min A.l B.l, max A.r B.r, min A.b B.b, max A.t B.t⟩
def OK (A : Box) := A.l ≤ A.r ∧ A.b ≤ A.t
def Join (A B : Box) := A.r + 2 = B.l ∧ (A.t + 2 = B.b ∨ B.t + 2 = A.b)
theorem left (A B : Box) : Sub A.mem (A.hull B).mem := by
  intro x y m
  unfold mem hull Inside at *
  simp only at *
  omega
theorem right (A B : Box) : Sub B.mem (A.hull B).mem := by
  intro x y m
  simp only [mem, hull, Inside] at *
  omega

theorem overlap {P : Cells} (h : Closed P) {A B : Box} {x y : Nat}
    (a : A.mem x y) (b : B.mem x y) (p : Sub A.mem P) (q : Sub B.mem P) :
    Sub (A.hull B).mem P := by
  simp only [mem, Inside] at a b
  intro i j m
  simp only [mem, hull, Inside] at m
  have col : ∀ v, Inside (min A.b B.b) (max A.t B.t) v → P x v := by
    intro v hv
    unfold Inside at hv
    by_cases hv' : Inside A.b A.t v
    · exact p ⟨a.1,hv'⟩
    · unfold Inside at hv'
      exact q ⟨b.1,by unfold Inside; omega⟩
  apply band h.flip (l := min A.b B.b) (r := max A.t B.t)
    (b := min A.l B.l) (t := max A.r B.r) (m := x)
    (by unfold Inside; omega) col _ i m.1 j m.2
  intro v hv
  refine ⟨y,by unfold Inside; omega,?_⟩
  unfold Inside at hv
  by_cases hv' : Inside A.l A.r v
  · exact p ⟨hv',a.2⟩
  · unfold Inside at hv'
    exact q ⟨by unfold Inside; omega,b.2⟩

theorem bridge {P : Cells} (h : Closed P) {x y : Nat}
    (s : (P x y ∧ P (x+2) (y+2)) ∨ (P x (y+2) ∧ P (x+2) y)) :
    Sub (Box.mk x (x+2) y (y+2)).mem P := by
  have c : P (x+1) (y+1) := s.elim (fun a => h.pos a.1 a.2) (fun a => h.neg a.1 a.2)
  have f : P x (y+1) ∧ P (x+2) (y+1) := by
    rcases s with a|a
    · exact ⟨h.turn (.inl rfl) (.inr rfl) c a.1, h.turn (.inr rfl) (.inl rfl) c a.2⟩
    · exact ⟨h.turn (.inl rfl) (.inl rfl) c a.1, h.turn (.inr rfl) (.inr rfl) c a.2⟩
  intro i j m
  apply band h (b := y) (t := y+2) (l := x) (r := x+2) (m := y+1)
    (by unfold Inside; omega) _ _ j m.2 i m.1
  · intro w hw
    unfold Inside at hw
    rcases (show w=x ∨ w=x+1 ∨ w=x+2 by omega) with rfl|rfl|rfl
    · exact f.1
    · exact c
    · exact f.2
  · intro w hw
    unfold Inside at hw
    rcases (show w=y ∨ w=y+1 ∨ w=y+2 by omega) with rfl|rfl|rfl
    · exact s.elim (fun a => ⟨x,by unfold Inside; omega,a.1⟩) (fun a => ⟨x+2,by unfold Inside; omega,a.2⟩)
    · exact ⟨x+1,by unfold Inside; omega,c⟩
    · exact s.elim (fun a => ⟨x+2,by unfold Inside; omega,a.2⟩) (fun a => ⟨x,by unfold Inside; omega,a.1⟩)

theorem glue {P : Cells} (h : Closed P) {A B : Box} (a : A.OK) (b : B.OK)
    (j : A.Join B) (p : Sub A.mem P) (q : Sub B.mem P) :
    Sub (A.hull B).mem P := by
  unfold OK at *
  obtain ⟨d,e⟩ := j
  let C := Box.mk A.r (A.r+2) (min A.t B.t) (min A.t B.t+2)
  have hc : Sub C.mem P := by
    apply bridge h
    rcases e with e|e
    · left; constructor
      · apply p; unfold mem Inside; omega
      · apply q; unfold mem Inside; omega
    · right; constructor
      · apply p; unfold mem Inside; omega
      · apply q; unfold mem Inside; omega
  have ha := overlap h (A:=A) (B:=C) (x:=A.r) (y:=min A.t (max A.b B.t))
    (by simp only [mem, Inside]; omega) (by simp only [C, mem, Inside]; omega) p hc
  have hb := overlap h (A:=A.hull C) (B:=B) (x:=B.l) (y:=min B.t (max B.b A.t))
    (by simp only [hull,C,mem,Inside]; omega) (by simp only [mem,Inside]; omega) ha q
  intro x y m
  apply hb
  simp only [mem, Inside, hull,C] at *
  omega
end Box
end Grid
