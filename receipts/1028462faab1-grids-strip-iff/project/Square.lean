import Geometry
set_option autoImplicit false
namespace Grid
open Box

/-- A direct or skew sum decomposition of a permutation plot on even coordinates.
    Each internal node has consecutive projections in both axes. -/
inductive Tree (S : Cells) : Box → Prop where
  | dot {x y} : S x y → Tree S ⟨x,x,y,y⟩
  | node {A B} : Tree S A → Tree S B → A.Join B → Tree S (A.hull B)

theorem Tree.ok {S : Cells} {A : Box} (t : Tree S A) : A.OK := by
  induction t with
  | dot => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | node _ _ _ a b => simp only [OK,hull] at *; omega

theorem Tree.fills {S : Cells} {A : Box} (t : Tree S A) : Spans S A.mem := by
  intro P h s
  induction t with
  | dot d =>
    intro i j m
    simp only [mem,Inside] at m
    obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := m
    rw [Nat.le_antisymm b a, Nat.le_antisymm e c]
    exact s d
  | node a b j p q => exact glue h a.ok b.ok j p q

def Gap (l r u v : Nat) := r + 2 ≤ u ∨ v + 2 ≤ l
def Apart (A B : Box) := Gap A.l A.r B.l B.r ∧ Gap A.b A.t B.b B.t
theorem Apart.rev {A B : Box} (h : Apart A B) : Apart B A := ⟨h.1.symm,h.2.symm⟩

theorem gap_union {l r u v x y : Nat} (a : l ≤ r) (b : u ≤ v) (c : x ≤ y)
    (j : r+2 = u ∨ v+2 = l) (p : Gap l r x y) (q : Gap u v x y) :
    Gap (min l u) (max r v) x y := by
  unfold Gap at *
  omega

theorem apart_union {A B C : Box} (a : A.OK) (b : B.OK) (c : C.OK)
    (j : A.Join B) (p : Apart A C) (q : Apart B C) : Apart (A.hull B) C :=
  ⟨gap_union a.1 b.1 c.1 (.inl j.1) p.1 q.1, gap_union a.2 b.2 c.2 j.2 p.2 q.2⟩

def Cover (L : List Box) : Cells := fun x y => ∃ A ∈ L, A.mem x y
def Split (L : List Box) := ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Apart A B
def Stuck (L : List Box) := ∀ A ∈ L, ∀ B ∈ L, ¬ A.Join B

theorem same {A B : Box} {x y u v : Nat}
    (d : A ≠ B → Apart A B) (n : ¬A.Join B) (m : ¬B.Join A)
    (p : A.mem x y) (q : B.mem u v)
    (hx : x ≤ u+2 ∧ u ≤ x+2) (hy : y ≤ v+2 ∧ v ≤ y+2) : A = B := by
  by_cases f : A = B
  · exact f
  have ds := d f
  simp only [Apart, Gap, mem, Inside, Join] at ds p q n m
  omega

theorem within {L : List Box} (d : Split L) (s : Stuck L) {x y u v i j : Nat}
    (p : Cover L x y) (q : Cover L u v)
    (hx : x ≤ u+2 ∧ u ≤ x+2) (hy : y ≤ v+2 ∧ v ≤ y+2)
    (mx : min x u ≤ i ∧ i ≤ max x u) (my : min y v ≤ j ∧ j ≤ max y v) :
    Cover L i j := by
  obtain ⟨A,a,p⟩ := p
  obtain ⟨B,b,q⟩ := q
  have e := same (d A a B b) (s A a B b) (s B b A a) p q hx hy
  subst B
  refine ⟨A,a,?_⟩
  simp only [mem, Inside] at p q ⊢
  omega

theorem stopped {L : List Box} (d : Split L) (s : Stuck L) : Closed (Cover L) := by
  constructor
  · intro i j p q; apply within d s p q <;> omega
  · intro i j p q; apply within d s p q <;> omega
  · intro i j p q; apply within d s p q <;> omega
  · intro i j p q; apply within d s p q <;> omega
  · intro i j a b e f p q
    unfold Adj at e f
    apply within d s p q <;> omega

theorem finish {L : List Box} {m : Nat} (d : Split L)
    (bd : ∀ A ∈ L, A.r ≤ m ∧ A.t ≤ m)
    (full : Sub (Box.mk 0 m 0 m).mem (Cover L)) : Box.mk 0 m 0 m ∈ L := by
  obtain ⟨A,a,p⟩ := full (x:=0) (y:=0) (by simp [mem,Inside])
  have b := bd A a
  have w : A.r = m := by
    by_cases e : A.r = m
    · exact e
    obtain ⟨B,t,h⟩ := full (x:=A.r+1) (y:=0) (by simp only [mem,Inside]; omega)
    have ne : A ≠ B := by intro f; subst B; simp [mem,Inside] at h; omega
    have g := (d A a B t ne).1
    simp only [Gap,mem,Inside] at g h p
    omega
  have v : A.t = m := by
    by_cases e : A.t = m
    · exact e
    obtain ⟨B,t,h⟩ := full (x:=0) (y:=A.t+1) (by simp only [mem,Inside]; omega)
    have ne : A ≠ B := by intro f; subst B; simp [mem,Inside] at h; omega
    have g := (d A a B t ne).2
    simp only [Gap,mem,Inside] at g h p
    omega
  suffices A = Box.mk 0 m 0 m by rwa [← this]
  cases A
  simp only [mem,Inside,Box.mk.injEq] at p w v ⊢
  omega

def Terminal (S : Cells) (m : Nat) (L : List Box) :=
  Split L ∧ Stuck L ∧ Sub S (Cover L) ∧ (∀ A ∈ L, Tree S A) ∧ (∀ A ∈ L, A.r ≤ m ∧ A.t ≤ m)

/-- Greedy merging is complete. There is no assumption on merge order. -/
theorem merge_induction {S : Cells} {m : Nat}
    (L : List Box) (d : Split L) (cover : Sub S (Cover L))
    (ok : ∀ A ∈ L, Tree S A) (bd : ∀ A ∈ L, A.r ≤ m ∧ A.t ≤ m) :
    ∃ T, Terminal S m T := by
  by_cases u : ∃ A ∈ L, ∃ B ∈ L, A.Join B
  · obtain ⟨A,a,B,b,j⟩ := u
    have ne : B ≠ A := by
      intro e
      subst B
      have g := (ok A a).ok.1
      have h := j.1
      omega
    let T := ((L.erase A).erase B).filter (fun C => C != A && C != B)
    have mt (C : Box) : C ∈ T ↔ C ∈ L ∧ C ≠ A ∧ C ≠ B := by
      simp only [T,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun ⟨r,k⟩ => ⟨List.mem_of_mem_erase (List.mem_of_mem_erase r), k⟩,
        fun ⟨r,k,l⟩ => ⟨(List.mem_erase_of_ne l).mpr ((List.mem_erase_of_ne k).mpr r), k,l⟩⟩
    have smaller : ((A.hull B)::T).length < L.length := by
      have z := List.length_filter_le (fun C => C != A && C != B) ((L.erase A).erase B)
      have e := (List.mem_erase_of_ne ne).mpr b
      have f := List.length_pos_of_mem e
      rw [List.length_erase_of_mem e, List.length_erase_of_mem a] at z
      rw [List.length_erase_of_mem a] at f
      simp only [List.length_cons,T]
      omega
    have sep (C) (h : C ∈ T) : Apart (A.hull B) C := by
      obtain ⟨r,k,l⟩ := (mt C).mp h
      exact apart_union (ok A a).ok (ok B b).ok (ok C r).ok j (d A a C r k.symm) (d B b C r l.symm)
    apply merge_induction (A.hull B::T)
    · intro C c D e f
      rcases List.mem_cons.mp c with rfl|c <;> rcases List.mem_cons.mp e with rfl|e
      · exact False.elim (f rfl)
      · exact sep _ e
      · exact (sep _ c).rev
      · exact d _ ((mt _).mp c).1 _ ((mt _).mp e).1 f
    · intro x y g
      obtain ⟨C,c,k⟩ := cover g
      by_cases f : C = A
      · subst C; exact ⟨_,List.mem_cons_self,(A.left B) k⟩
      by_cases l : C = B
      · subst C; exact ⟨_,List.mem_cons_self,(A.right B) k⟩
      exact ⟨C,List.mem_cons_of_mem _ ((mt _).mpr ⟨c,f,l⟩),k⟩
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact .node (ok A a) (ok B b) j
      · exact ok C ((mt _).mp h).1
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · have f := bd A a
        have g := bd B b
        simp only [hull]
        omega
      · exact bd C ((mt _).mp h).1
  · have s : Stuck L := fun A a B b j => u ⟨A,a,B,b,j⟩
    exact ⟨L,d,s,cover,ok,bd⟩
termination_by L.length

def Dots (k : Nat) (π : Nat → Nat) : Cells := fun x y =>
  ∃ i, i ≤ k ∧ x = 2*i ∧ y = 2*π i
def Plot (k : Nat) (π : Nat → Nat) :=
  (∀ i, i ≤ k → π i ≤ k) ∧ (∀ i j, i ≤ k → j ≤ k → π i = π j → i = j)
def frame (k : Nat) : Box := ⟨0,2*k,0,2*k⟩

theorem decompose (k : Nat) (π : Nat → Nat) (v : Plot k π) :
    ∃ T, Terminal (Dots k π) (2*k) T := by
  let f := fun i => Box.mk (2*i) (2*i) (2*π i) (2*π i)
  apply merge_induction ((List.range (k+1)).map f)
  · intro A a B b ne
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,w,rfl⟩ := List.mem_map.mp b
    have g : i ≠ j := fun e => ne (congrArg f e)
    have k1 := List.mem_range.mp u
    have k2 := List.mem_range.mp w
    have q : π i ≠ π j := fun e => g (v.2 i j (by omega) (by omega) e)
    simp only [f,Apart,Gap]
    omega
  · intro x y p
    obtain ⟨i,w,rfl,rfl⟩ := p
    exact ⟨f i, List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,by simp [f,mem,Inside]⟩
  · intro A a
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    exact .dot ⟨i,Nat.le_of_lt_succ (List.mem_range.mp u),rfl,rfl⟩
  · intro A a
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    have g := Nat.le_of_lt_succ (List.mem_range.mp u)
    have e := v.1 i g
    simp only [f]
    omega

/-- On every permutation plot, closure fills the board iff there is a
    recursive decomposition into direct and skew sums of singletons. -/
theorem square_iff (k : Nat) (π : Nat → Nat) (v : Plot k π) :
    Spans (Dots k π) (frame k).mem ↔ Tree (Dots k π) (frame k) := by
  refine ⟨fun h => ?_, fun h => h.fills⟩
  obtain ⟨L,d,s,c,o,b⟩ := decompose k π v
  exact o _ (finish d b (h _ (stopped d s) c))
#print axioms square_iff
end Grid

