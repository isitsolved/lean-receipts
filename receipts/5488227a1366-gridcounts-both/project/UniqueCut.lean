import Blocks
set_option autoImplicit false
namespace Grid

def Order (d : Bool) (i j : Nat) := if d then i < j else j < i
def Orient (d : Bool) (x n : Nat) (S : Cells) :=
  ∀ i j, S x i → S (x+2*n) j → Order d i j

def Dir (d : Bool) (x y n : Nat) (S : Cells) := Gen x y n S ∧ Orient d x n S
def Free (d : Bool) (x y n : Nat) (S : Cells) := Gen x y n S ∧ ¬Orient d x n S

def Piece (d : Bool) (x y a b : Nat) :=
  PairImage cup (Free d x (low d y b) a) (Gen (next x a) (high d y a) b)

theorem oppose {d x n y S} (p : Gen x y n S) (h : Orient d x n S)
    (g : Orient (!d) x n S) : False := by
  obtain ⟨i,u⟩ := p.runs 0 (Nat.zero_le _)
  simp only [Nat.mul_zero,Nat.add_zero] at u
  obtain ⟨j,v⟩ := p.runs n (Nat.le_refl _)
  have f := h i j u v
  have t := g i j u v
  cases d <;> simp [Order] at f t <;> omega

theorem across {x y a b A B d}
    (f : Gen x (low d y b) a A) (g : Gen (next x a) (high d y a) b B)
    {i j u v : Nat} (p : cup A B i u) (q : cup A B j v)
    (l : i ≤ x+2*a) (r : x+2*a < j) : Order d u v := by
  have w : A i u := p.resolve_right (fun k => by
    have := (g.bound k).1.1; simp only [box,next] at this; omega)
  have z : B j v := q.resolve_left (fun k => by
    have := (f.bound k).1.2; simp only [box] at this; omega)
  have s := (f.bound w).2
  have t := (g.bound z).2
  cases d <;> simp [box,Inside,low,high,next,Order] at s t ⊢ <;> omega

theorem direction {x y a b A B d}
    (f : Gen x (low d y b) a A) (g : Gen (next x a) (high d y a) b B) :
    Dir d x y (a+b+1) (cup A B) :=
  ⟨.node d f g,fun _ _ p q => across f g p q (by omega) (by omega)⟩

theorem Gen.pos {x y n S} (h : Gen x y n S) (e : 0<n) :
    Dir true x y n S ∨ Dir false x y n S := by
  cases h with
  | dot => omega
  | node d f g =>
    cases d
    · exact .inr (direction f g)
    · exact .inl (direction f g)

theorem free_iff (d : Bool) (x y n : Nat) (S : Cells) :
    Free d x y (n+1) S ↔ Dir (!d) x y (n+1) S := by
  constructor
  · rintro ⟨g,u⟩
    rcases g.pos (by omega) with f|f <;> cases d <;> first | exact f | exact (u f.2).elim
  · rintro ⟨g,u⟩
    exact ⟨g,fun p => oppose g p u⟩

theorem first_le {d x y a b c e S}
    (p : Piece d x y a b S) (q : Piece d x y c e S) : c ≤ a := by
  obtain ⟨A,B,f,g,rfl⟩ := p
  obtain ⟨C,D,h,i,t⟩ := q
  by_cases u : c ≤ a
  · exact u
  exfalso
  apply h.2
  intro j l r s
  apply across f.1 g (i:=x) (j:=x+2*c) _ _ (by omega) (by omega)
  · rw [t]; exact .inl r
  · rw [t]; exact .inl s

theorem unique_cut {d x y a b c e S}
    (p : Piece d x y a b S) (q : Piece d x y c e S) : a=c :=
  Nat.le_antisymm (first_le q p) (first_le p q)

theorem regroup {x y i j b A B C d}
    (f : Free d x (low d (low d y b) j) i A)
    (g : Gen (next x i) (high d (low d y b) i) j B)
    (h : Gen (next x (i+j+1)) (high d y (i+j+1)) b C) :
    Piece d x y i (j+b+1) (cup (cup A B) C) := by
  rw [cup_assoc]
  refine ⟨A,cup B C,?_,?_,rfl⟩
  · rwa [show low d y (j+b+1) = low d (low d y b) j by cases d <;> simp [low,next] <;> omega]
  · apply Gen.node d
    · rwa [show low d (high d y i) b = high d (low d y b) i by cases d <;> rfl]
    · rw [show next (next x i) j=next x (i+j+1) by unfold next; omega,
          show high d (high d y i) j=high d y (i+j+1) by cases d <;> simp [high,next] <;> omega]
      exact h

theorem first_cut {d x y n S} (p : Dir d x y n S) :
    ∃ a b, n=a+b+1 ∧ Piece d x y a b S := by
  obtain ⟨t,u⟩ := p
  cases t with
  | dot x y =>
    have h := u y y ⟨rfl,rfl⟩ (by simp [pt])
    cases d <;> simp [Order] at h
  | @node x y a b A B c f g =>
    have e : c=d := by
      by_cases e : c=d
      · exact e
      have l : c=(!d) := by cases c <;> cases d <;> simp at e ⊢
      have s := (direction f g).2
      rw [l] at s
      exact (oppose (.node c f g) u s).elim
    subst c
    by_cases v : Orient d x a A
    · obtain ⟨i,j,h,w⟩ := first_cut (d:=d) (n:=a) ⟨f,v⟩
      subst a
      obtain ⟨X,Y,p,q,rfl⟩ := w
      exact ⟨i,j+b+1,by omega,regroup p q g⟩
    · exact ⟨a,b,rfl,A,B,⟨f,v⟩,g,rfl⟩
termination_by n
decreasing_by omega

theorem piece_dir {d x y a b S} (p : Piece d x y a b S) : Dir d x y (a+b+1) S := by
  obtain ⟨A,B,f,g,rfl⟩ := p
  exact direction f.1 g

theorem gen_zero (x y : Nat) (S : Cells) : Gen x y 0 S ↔ S=pt x y := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .dot _ _

theorem free_zero (d : Bool) (x y : Nat) (S : Cells) : Free d x y 0 S ↔ S=pt x y := by
  simp only [Free,gen_zero]
  refine ⟨fun h => h.1,?_⟩
  rintro rfl
  refine ⟨rfl,fun u => ?_⟩
  have h := u y y ⟨rfl,rfl⟩ (by simp [pt])
  cases d <;> simp [Order] at h
end Grid

