import Card
set_option autoImplicit false
namespace Grid

def box (x y n : Nat) : Box := ⟨x,x+2*n,y,y+2*n⟩
def next (x n : Nat) := x+2*n+2
def low (d : Bool) (y b : Nat) := if d then y else next y b
def high (d : Bool) (y a : Nat) := if d then next y a else y

/-- Separable plots, indexed by lower corner and size minus one. -/
inductive Gen : Nat → Nat → Nat → Cells → Prop where
  | dot (x y : Nat) : Gen x y 0 (pt x y)
  | node {x y a b : Nat} {A B : Cells} (d : Bool) :
      Gen x (low d y b) a A → Gen (next x a) (high d y a) b B →
      Gen x y (a+b+1) (cup A B)

theorem geom (d : Bool) (x y a b : Nat) :
    (box x (low d y b) a).Join (box (next x a) (high d y a) b) ∧
    (box x (low d y b) a).hull (box (next x a) (high d y a) b) = box x y (a+b+1) := by
  cases d <;> simp [box,Box.Join,Box.hull,low,high,next] <;> omega

theorem Gen.bound {x y n S} (g : Gen x y n S) : Sub S (box x y n).mem := by
  induction g with
  | dot x y => rintro _ _ ⟨rfl,rfl⟩; simp [box,Box.mem,Inside]
  | @node x y a b A B d _ _ i j =>
    rw [← (geom d x y a b).2]
    rintro u v (p|q)
    · exact Box.left _ _ (i p)
    · exact Box.right _ _ (j q)

theorem Gen.runs {x y n S} (g : Gen x y n S) : ∀ i, i ≤ n → ∃ j, S (x+2*i) j := by
  induction g with
  | dot x y => intro i h; exact ⟨y,by simp [pt,show i=0 by omega]⟩
  | @node x y a b A B d _ _ f g =>
    intro i h
    by_cases e : i ≤ a
    · obtain ⟨j,u⟩ := f i e
      exact ⟨j,.inl u⟩
    · obtain ⟨j,u⟩ := g (i-a-1) (by omega)
      rw [show next x a+2*(i-a-1)=x+2*i by unfold next; omega] at u
      exact ⟨j,.inr u⟩

theorem Gen.rep {x y n S} (g : Gen x y n S) :
    ∃ L : Points, L.length = n+1 ∧ cells L=S := by
  induction g with
  | dot x y =>
    refine ⟨[(x,y)],rfl,?_⟩
    funext i j; simp [cells,pt]
  | node _ _ _ l r =>
    obtain ⟨L,u,rfl⟩ := l
    obtain ⟨R,v,rfl⟩ := r
    refine ⟨L++R,by rw [List.length_append]; omega,?_⟩
    funext i j; simp [cells,cup]

theorem Gen.tree {x y n S} (g : Gen x y n S) (P : Cells) (p : Sub S P) :
    Tree P (box x y n) := by
  induction g with
  | dot x y => simpa [box] using (Tree.dot (S:=P) (x:=x) (y:=y) (p ⟨rfl,rfl⟩))
  | @node x y a b A B d _ _ i j =>
    rw [← (geom d x y a b).2]
    exact .node (i (fun _ _ h => p (.inl h))) (j (fun _ _ h => p (.inr h))) (geom d x y a b).1

theorem Tree.extract {P R} (h : Tree P R) :
    ∃ x y n S, R=box x y n ∧ Gen x y n S ∧ Sub S P := by
  induction h with
  | @dot x y u =>
    exact ⟨x,y,0,pt x y,by simp [box],.dot _ _,by rintro i j ⟨rfl,rfl⟩; exact u⟩
  | node _ _ j i k =>
    obtain ⟨x,y,a,A,rfl,f,p⟩ := i
    obtain ⟨z,w,b,B,rfl,g,q⟩ := k
    have l : Sub (cup A B) _ := fun _ _ h => Or.elim h (fun u => p u) (fun u => q u)
    obtain ⟨e,h⟩ := j
    change next x a=z at e
    subst z
    rcases h with t|t
    · change next y a=w at t
      subst w
      exact ⟨x,y,_,_,(geom true x y a b).2,Gen.node true f g,l⟩
    · change next w b=y at t
      subst y
      exact ⟨x,w,_,_,(geom false x w a b).2,Gen.node false f g,l⟩

theorem optimal_iff_gen (k : Nat) (S : Cells) :
    Optimal (frame k).mem S ↔ Gen 0 0 k S := by
  constructor
  · rintro ⟨bd,w,L,rfl,u⟩
    obtain ⟨M,e,b,c⟩ := square_attain k
    obtain ⟨π,_,z,t⟩ := (optimal_square bd (Nat.le_trans (u M b c) (by omega))).mp w
    obtain ⟨x,y,n,A,r,f,h⟩ := t.extract
    simp [frame,box] at r
    have xx : x=0 := by omega
    have yy : y=0 := by omega
    have nn : n=k := by omega
    subst x y n
    rw [z]
    suffices A = Dots k π by rwa [← this]
    funext i j
    apply propext
    refine ⟨fun a => h a,?_⟩
    rintro ⟨m,v,rfl,rfl⟩
    obtain ⟨w,q⟩ := f.runs m v
    rw [Nat.zero_add] at q
    obtain ⟨l,_,s,g⟩ := h q
    rw [show l=m by omega] at g
    rwa [← g]
  · intro g
    have d : box 0 0 k = frame k := by simp [frame,box]
    obtain ⟨L,l,r⟩ := g.rep
    refine ⟨d ▸ g.bound,?_,L,r,?_⟩
    · rw [← d]; exact (g.tree S (fun _ _ h => h)).fills
    · intro M b w; rw [l]; exact square_min b w
end Grid

