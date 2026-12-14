import Square
set_option autoImplicit false
namespace Grid

/-- Two orthogonal neighbours suffice. No diagonal midpoint rule. -/
structure Ordinary (P : Cells) : Prop where
  hor : ∀ {i j}, P i j → P (i+2) j → P (i+1) j
  ver : ∀ {i j}, P i j → P i (j+2) → P i (j+1)
  turn : ∀ {i j a b}, Adj i a → Adj j b → P a j → P i b → P i j

def Reach (S : Cells) : Cells := fun i j => ∀ P, Closed P → Sub S P → P i j
def Boot (S : Cells) : Cells := fun i j => ∀ P, Ordinary P → Sub S P → P i j
def Small (k : Nat) (π : Nat → Nat) : Cells := fun x y => x ≤ k ∧ y = π x

theorem reach_boxes {S : Cells} {m : Nat} {T : List Box} (h : Terminal S m T) :
    Reach S = Cover T := by
  obtain ⟨d,s,c,o,_⟩ := h
  funext x y
  apply propext
  constructor
  · intro p
    exact p _ (stopped d s) c
  · rintro ⟨A,a,p⟩ P h b
    exact (o A a).fills P h b p

theorem Ordinary.cross {P : Cells} (h : Ordinary P) {i j a b : Nat}
    (e : Near i a) (f : Near j b) (p : P a j) (q : P i b) : P i j := by
  by_cases g : i=a
  · rwa [g]
  by_cases k : j=b
  · rwa [k]
  unfold Near at e f
  exact h.turn (by unfold Adj; omega) (by unfold Adj; omega) p q

theorem inflate {P : Cells} (h : Ordinary P) : Closed (fun i j => P (i/2) (j/2)) := by
  constructor
  · intro i j p q
    rcases (show (i+1)/2=i/2 ∨ (i+1)/2=(i+2)/2 by omega) with e|e
    · simpa only [e] using p
    · simpa only [e] using q
  · intro i j p q
    rcases (show (j+1)/2=j/2 ∨ (j+1)/2=(j+2)/2 by omega) with e|e
    · simpa only [e] using p
    · simpa only [e] using q
  · intro i j p q
    rcases (show (i+1)/2=i/2 ∨ (i+1)/2=(i+2)/2 by omega) with e|e <;>
      rcases (show (j+1)/2=j/2 ∨ (j+1)/2=(j+2)/2 by omega) with f|f <;> rw [e,f]
    · exact p
    · exact h.cross (by unfold Near; omega) (by unfold Near; omega) q p
    · exact h.cross (by unfold Near; omega) (by unfold Near; omega) p q
    · exact q
  · intro i j p q
    rcases (show (i+1)/2=i/2 ∨ (i+1)/2=(i+2)/2 by omega) with e|e <;>
      rcases (show (j+1)/2=j/2 ∨ (j+1)/2=(j+2)/2 by omega) with f|f <;> rw [e,f]
    · exact h.cross (by unfold Near; omega) (by unfold Near; omega) q p
    · exact p
    · exact q
    · exact h.cross (by unfold Near; omega) (by unfold Near; omega) p q
  · intro i j a b e f p q
    unfold Adj at e f
    exact h.cross (by unfold Near; omega) (by unfold Near; omega) p q

theorem compress {T : List Box} (d : Split T) (s : Stuck T) :
    Ordinary (fun i j => Cover T (2*i) (2*j)) := by
  constructor
  · intro i j p q
    obtain ⟨A,a,p⟩ := p
    obtain ⟨B,b,q⟩ := q
    have e : A=B := by
      by_cases e : A=B
      · exact e
      have g := (d A a B b e).2
      simp only [Gap,Box.mem,Inside] at g p q
      omega
    subst B
    refine ⟨A,a,?_⟩
    simp only [Box.mem,Inside] at p q ⊢
    omega
  · intro i j p q
    obtain ⟨A,a,p⟩ := p
    obtain ⟨B,b,q⟩ := q
    have e : A=B := by
      by_cases e : A=B
      · exact e
      have g := (d A a B b e).1
      simp only [Gap,Box.mem,Inside] at g p q
      omega
    subst B
    refine ⟨A,a,?_⟩
    simp only [Box.mem,Inside] at p q ⊢
    omega
  · intro i j a b e f p q
    unfold Adj at e f
    apply within d s p q <;> omega

/-- Equality of the final occupied cells at every even-even site, not just
    equivalence of complete percolation. -/
theorem dilation (k : Nat) (π : Nat → Nat) (v : Plot k π) (i j : Nat) :
    Reach (Dots k π) (2*i) (2*j) ↔ Boot (Small k π) i j := by
  constructor
  · intro p P h b
    have t : Sub (Dots k π) (fun x y => P (x/2) (y/2)) := by
      rintro x y ⟨z,u,rfl,rfl⟩
      rw [show 2*z/2=z by omega,show 2*π z/2=π z by omega]
      exact b ⟨u,rfl⟩
    have q := p _ (inflate h) t
    rwa [show 2*i/2=i by omega,show 2*j/2=j by omega] at q
  · intro p
    obtain ⟨T,a⟩ := decompose k π v
    rw [reach_boxes a]
    exact p _ (compress a.1 a.2.1) (fun x y b =>
      a.2.2.1 ⟨x,b.1,rfl,by rw [b.2]⟩)
#print axioms dilation

def EvenEnds (A : Box) :=
  A.l % 2 = 0 ∧ A.r % 2 = 0 ∧ A.b % 2 = 0 ∧ A.t % 2 = 0

theorem boundaries {k : Nat} {π : Nat → Nat} {A : Box} (h : Tree (Dots k π) A) :
    EvenEnds A := by
  induction h with
  | dot a =>
    obtain ⟨i,_,rfl,rfl⟩ := a
    simp [EvenEnds]
  | node _ _ g a b =>
    simp only [Box.hull,EvenEnds] at *
    rcases a with ⟨al,ar,ab,at'⟩
    rcases b with ⟨bl,br,bb,bt⟩
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [Nat.min_def,Nat.max_def] <;> split <;> assumption

theorem interpolation {P : Cells} (h : Closed P) (x y : Nat)
    (a : ∀ i j, Near x (2*i) → Near y (2*j) → P (2*i) (2*j)) : P x y := by
  have v (i) (d : Near x (2*i)) : P (2*i) y := by
    by_cases e : y=2*(y/2)
    · exact e.symm ▸ a i (y/2) d (by unfold Near; omega)
    have p := a i (y/2) d (by unfold Near; omega)
    have q := a i (y/2+1) d (by unfold Near; omega)
    rw [show 2*(y/2+1)=2*(y/2)+2 by omega] at q
    exact (show y=2*(y/2)+1 by omega).symm ▸ h.ver p q
  by_cases e : x=2*(x/2)
  · exact e.symm ▸ v (x/2) (by unfold Near; omega)
  have p := v (x/2) (by unfold Near; omega)
  have q := v (x/2+1) (by unfold Near; omega)
  rw [show 2*(x/2+1)=2*(x/2)+2 by omega] at q
  exact (show x=2*(x/2)+1 by omega).symm ▸ h.hor p q

/-- Every intervening edge or face is present iff ALL its incident
    vertices are present in the ordinary terminal configuration. -/
theorem reconstruction (k : Nat) (π : Nat → Nat) (v : Plot k π) (x y : Nat) :
    Reach (Dots k π) x y ↔
      ∀ i j, Near x (2*i) → Near y (2*j) → Boot (Small k π) i j := by
  constructor
  · intro r i j a b
    apply (dilation k π v i j).mp
    obtain ⟨T,g⟩ := decompose k π v
    rw [reach_boxes g] at r ⊢
    obtain ⟨A,u,m⟩ := r
    have e := boundaries (g.2.2.2.1 A u)
    refine ⟨A,u,?_⟩
    simp only [EvenEnds,Box.mem,Inside,Near] at a b m e ⊢
    omega
  · intro z P c s
    exact interpolation c x y (fun i j a b => (dilation k π v i j).mpr (z i j a b) P c s)

theorem percolation_iff (k : Nat) (π : Nat → Nat) (v : Plot k π) :
    Spans (Dots k π) (frame k).mem ↔
      ∀ i j, i ≤ k → j ≤ k → Boot (Small k π) i j := by
  constructor
  · intro h i j a b
    apply (dilation k π v i j).mp
    intro P c s
    apply h P c s
    simp only [frame, Box.mem, Inside]; omega
  · intro h P c s x y m
    apply (reconstruction k π v x y).mpr _ P c s
    intro i j a b
    simp only [frame, Box.mem, Inside, Near] at m a b
    exact h i j (by omega) (by omega)
#print axioms reconstruction
#print axioms percolation_iff
end Grid

