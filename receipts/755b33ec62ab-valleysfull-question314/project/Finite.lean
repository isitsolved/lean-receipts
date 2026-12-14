import Bijection
set_option autoImplicit false
namespace MW
variable {X Y : Type}

def Counts (P : X → Prop) (n : Nat) : Prop :=
  ∃ L : List X, L.Nodup ∧ L.length = n ∧ ∀ S, S ∈ L ↔ P S

theorem Counts.congr {P Q : X → Prop} {n} (h : Counts P n)
    (e : ∀ S, P S ↔ Q S) : Counts Q n := by
  rwa [show Q = P from funext fun s => propext (e s).symm]

theorem Counts.num {P : X → Prop} {n m} (h : Counts P n) (e : n = m) : Counts P m := e ▸ h

theorem one (S : X) : Counts (fun U => U = S) 1 :=
  ⟨[S],by simp,rfl,by simp⟩

theorem zero {P : X → Prop} (e : ∀ S, ¬ P S) : Counts P 0 :=
  ⟨[],by simp,rfl,by simp [e]⟩

theorem Counts.plus {P Q : X → Prop} {n m} (p : Counts P n) (q : Counts Q m)
    (d : ∀ S, P S → Q S → False) : Counts (fun S => P S ∨ Q S) (n+m) := by
  obtain ⟨A,a,b,c⟩ := p
  obtain ⟨B,e,f,g⟩ := q
  refine ⟨A++B,List.nodup_append.mpr ⟨a,e,?_⟩,by simp [b,f],by simp [c,g]⟩
  rintro S h _ j rfl
  exact d _ ((c _).mp h) ((g _).mp j)

def Image (F : X → Y) (P : X → Prop) (S : Y) :=
  ∃ T, P T ∧ S = F T

theorem Counts.image {P : X → Prop} {n} (p : Counts P n)
    (F : X → Y) (u : ∀ A B, P A → P B → F A = F B → A = B) :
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

def PairImage (F : X → Y → X) (P : X → Prop) (Q : Y → Prop) (S : X) :=
  ∃ A B, P A ∧ Q B ∧ S = F A B

theorem Counts.prod {P : X → Prop} {Q : Y → Prop} {n m} (p : Counts P n) (q : Counts Q m)
    (F : X → Y → X)
    (u : ∀ A B C D, P A → Q B → P C → Q D → F A B = F C D → A=C ∧ B=D) :
    Counts (PairImage F P Q) (n*m) := by
  obtain ⟨L,h,rfl,w⟩ := p
  have sub : ∀ x ∈ L, P x := fun x a => (w x).mp a
  have aux (l : List X) (d : l.Nodup) (s : ∀ x ∈ l, P x) :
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

theorem count_sum (P : Nat → X → Prop) (f : Nat → Nat) (L : List Nat)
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

theorem Counts.unique {P : X → Prop} {n m} (a : Counts P n) (b : Counts P m) : n=m := by
  obtain ⟨L,h,rfl,e⟩ := a
  obtain ⟨V,g,rfl,f⟩ := b
  exact Nat.le_antisymm (h.length_le_of_subset (fun {S} t => (f S).mpr ((e S).mp t)))
    (g.length_le_of_subset (fun {S} t => (e S).mpr ((f S).mp t)))

theorem bounded (P : X → Prop) (L : List X) (sub : ∀ x, P x → x ∈ L) :
    ∃ n, Counts P n := by
  classical
  induction L generalizing P with
  | nil => exact ⟨0, zero (by simpa using sub)⟩
  | cons x L ih =>
    obtain ⟨n,c⟩ := ih (fun y => P y ∧ y≠x)
      (fun y h => (List.mem_cons.mp (sub y h.1)).resolve_left h.2)
    by_cases h : P x
    · exact ⟨_, ((one x).plus c (by simp)).congr (by intro y; grind)⟩
    exact ⟨_, c.congr (by intro y; grind)⟩

def pool (n : Nat) : Nat → List Path
 | 0 => [[]]
 | r+1 => [] :: (List.range (n+1)).flatMap fun a =>
     (List.range (n+1)).flatMap fun b => (pool n r).map ((a,b) :: ·)

theorem covered (n r h e : Nat) (p : Path) (l : p.length ≤ r)
    (w : Walk e h p) (b : h+up p ≤ n) : p ∈ pool n r := by
  induction r generalizing h p with
  | zero => simp [show p=[] by simpa using l,pool]
  | succ r ih =>
    cases p with
    | nil => simp [pool]
    | cons x p =>
      obtain ⟨a,d⟩ := x
      rw [Walk] at w
      rw [up] at b
      simp only [pool,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_map]
      exact .inr ⟨a,by omega,d,by omega,p,ih _ p (by simpa using l) w.2 (by omega),rfl⟩

theorem finite_paths (P : Path → Prop) (n : Nat) (h : ∀ p, P p → Good n p) :
    ∃ m, Counts P m := by
  apply bounded P (pool n n)
  intro p t
  obtain ⟨_,e,w⟩ := h p t
  have := bounds p
  exact covered n n 0 0 p (by omega) w (by omega)

/-- Pascal definition of binomial coefficients. -/
def bin : Nat → Nat → Nat
 | 0,0 => 1
 | 0,_+1 => 0
 | _+1,0 => 1
 | n+1,k+1 => bin n k + bin n (k+1)

def Mask (n k : Nat) (s : List Bool) := s.length=n ∧ wt s=k

theorem masks (n k : Nat) : Counts (Mask n k) (bin n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact (one []).congr (by simp [Mask,wt])
    | succ k => rw [bin]; exact zero (by intro s; simp [Mask]; grind [wt])
  | succ n ih =>
    have f (i) (b : Bool) := (ih i).image (b :: ·) (by simp)
    cases k with
    | zero =>
      rw [bin]
      apply ((f 0 false).num (show bin n 0=1 by cases n <;> rfl)).congr
      rintro (_|⟨b,s⟩)
      · simp [Image,Mask]
      cases b <;> simp [Image,Mask,wt]
    | succ k =>
      rw [bin]
      apply ((f k true).plus (f (k+1) false) (by
        rintro _ ⟨s,_,rfl⟩ ⟨t,_,e⟩; simp at e)).congr
      rintro (_|⟨b,s⟩)
      · simp [Image,Mask]
      cases b <;> simp [Image,Mask,wt,Nat.add_comm]
end MW
