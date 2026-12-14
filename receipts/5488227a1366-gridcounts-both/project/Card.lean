import Optimal
set_option autoImplicit false
namespace Grid

/-- Extensional subsets. Lists witness size only. A shorter spanning set
    anywhere on the same board rules out optimality. -/
def Optimal (R S : Cells) : Prop :=
  Sub S R ∧ Spans S R ∧ ∃ L : Points, cells L = S ∧
    ∀ M : Points, Sub (cells M) R → Spans (cells M) R → L.length ≤ M.length

def Counts (P : Cells → Prop) (n : Nat) : Prop :=
  ∃ L : List Cells, L.Nodup ∧ L.length = n ∧ ∀ S, S ∈ L ↔ P S

theorem Counts.congr {P Q : Cells → Prop} {n} (h : Counts P n)
    (e : ∀ S, P S ↔ Q S) : Counts Q n := by
  rwa [show Q = P from funext fun s => propext (e s).symm]

theorem Counts.num {P : Cells → Prop} {n m} (h : Counts P n) (e : n = m) : Counts P m := e ▸ h

theorem one (S : Cells) : Counts (fun U => U = S) 1 :=
  ⟨[S],by simp,rfl,by simp⟩

theorem zero {P : Cells → Prop} (e : ∀ S, ¬ P S) : Counts P 0 :=
  ⟨[],by simp,rfl,by simp [e]⟩

theorem Counts.plus {P Q : Cells → Prop} {n m} (p : Counts P n) (q : Counts Q m)
    (d : ∀ S, P S → Q S → False) : Counts (fun S => P S ∨ Q S) (n+m) := by
  obtain ⟨A,a,b,c⟩ := p
  obtain ⟨B,e,f,g⟩ := q
  refine ⟨A++B,List.nodup_append.mpr ⟨a,e,?_⟩,by simp [b,f],by simp [c,g]⟩
  rintro S h _ j rfl
  exact d _ ((c _).mp h) ((g _).mp j)

def Image (F : Cells → Cells) (P : Cells → Prop) (S : Cells) :=
  ∃ T, P T ∧ S = F T

theorem Counts.image {P : Cells → Prop} {n} (p : Counts P n)
    (F : Cells → Cells) (u : ∀ A B, P A → P B → F A = F B → A = B) :
    Counts (Image F P) n := by
  obtain ⟨L,h,e,m⟩ := p
  refine ⟨L.map F,?_,by simp [e],?_⟩
  · have all : ∀ x ∈ L, P x := fun x a => (m x).mp a
    clear m e
    induction L with
    | nil => simp
    | cons x L ih =>
      have d := List.nodup_cons.mp h
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih d.2 (fun z k => all z (List.mem_cons_of_mem _ k))⟩
      intro q
      obtain ⟨z,k,f⟩ := List.mem_map.mp q
      have g := u z x (all z (List.mem_cons_of_mem _ k)) (all x List.mem_cons_self) f
      exact d.1 (g ▸ k)
  · intro S
    simp [Image,m,eq_comm]

def PairImage (F : Cells → Cells → Cells) (P Q : Cells → Prop) (S : Cells) :=
  ∃ A B, P A ∧ Q B ∧ S = F A B

theorem Counts.prod {P Q : Cells → Prop} {n m} (p : Counts P n) (q : Counts Q m)
    (F : Cells → Cells → Cells)
    (u : ∀ A B C D, P A → Q B → P C → Q D → F A B = F C D → A=C ∧ B=D) :
    Counts (PairImage F P Q) (n*m) := by
  obtain ⟨L,h,rfl,w⟩ := p
  have sub : ∀ x ∈ L, P x := fun x a => (w x).mp a
  have aux (l : List Cells) (d : l.Nodup) (s : ∀ x ∈ l, P x) :
      Counts (PairImage F (fun a => a ∈ l) Q) (l.length*m) := by
    induction l with
    | nil => simp only [List.length_nil,Nat.zero_mul]; exact zero (by simp [PairImage])
    | cons x l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      have t := s x List.mem_cons_self
      have v : ∀ y ∈ l, P y := fun y k => s y (List.mem_cons_of_mem _ k)
      have i := q.image (F x) (fun B D f g e => (u _ _ _ _ t f t g e).2)
      have j := ih b v
      have c := i.plus j (by
        rintro _ ⟨B,k,rfl⟩ ⟨C,D,l',m',e⟩
        exact a ((u _ _ _ _ t k (v _ l') m' e).1.symm ▸ l'))
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply c.congr
      intro U
      constructor
      · rintro (⟨B,k,rfl⟩|⟨C,D,f,g,rfl⟩)
        · exact ⟨x,B,List.mem_cons_self,k,rfl⟩
        · exact ⟨C,D,List.mem_cons_of_mem _ f,g,rfl⟩
      · rintro ⟨C,D,f,g,rfl⟩
        rcases List.mem_cons.mp f with rfl|a
        · exact .inl ⟨D,g,rfl⟩
        · exact .inr ⟨C,D,a,g,rfl⟩
  exact (aux L h sub).congr (by simp [PairImage,w])

theorem count_sum (P : Nat → Cells → Prop) (f : Nat → Nat) (L : List Nat)
    (d : L.Nodup) (each : ∀ i ∈ L, Counts (P i) (f i))
    (dis : ∀ i ∈ L, ∀ j ∈ L, ∀ S, P i S → P j S → i=j) :
    Counts (fun S => ∃ i ∈ L, P i S) (L.map f).sum := by
  induction L with
  | nil => simp only [List.map_nil,List.sum_nil]; exact zero (by simp)
  | cons i l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp d
    have e := each i List.mem_cons_self
    have t := ih nd (fun j k => each j (List.mem_cons_of_mem _ k))
        (fun j k r a => dis j (List.mem_cons_of_mem _ k) r (List.mem_cons_of_mem _ a))
    have c := e.plus t (by
      rintro S p ⟨j,h,q⟩
      exact nm ((dis _ List.mem_cons_self _ (List.mem_cons_of_mem _ h) S p q).symm ▸ h))
    rw [List.map_cons,List.sum_cons]
    exact c.congr (by simp)

def cup (A B : Cells) : Cells := fun x y => A x y ∨ B x y
def pt (x y : Nat) : Cells := fun i j => i = x ∧ j = y
theorem cup_assoc (A B C : Cells) : cup (cup A B) C = cup A (cup B C) := by
  funext i j; simp [cup,or_assoc]

theorem cup_cut {A B C D : Cells} (k : Nat)
    (a : ∀ i j, A i j → i ≤ k) (b : ∀ i j, B i j → k < i)
    (c : ∀ i j, C i j → i ≤ k) (d : ∀ i j, D i j → k < i)
    (e : cup A B = cup C D) : A=C ∧ B=D := by
  have h (i j) : (A i j ∨ B i j) ↔ (C i j ∨ D i j) := by change cup A B i j ↔ cup C D i j; rw [e]
  constructor <;> funext i j <;> apply propext <;>
    specialize h i j <;> specialize a i j <;> specialize b i j <;>
    specialize c i j <;> specialize d i j <;> grind
end Grid

