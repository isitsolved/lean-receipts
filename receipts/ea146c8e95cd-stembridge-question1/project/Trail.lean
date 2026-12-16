import Circle
namespace Orbit
set_option linter.unusedVariables false
abbrev Arc := Nat → Nat → Prop
def rev (a : Arc) : Arc := fun i j => a j i
structure Linear (s : Board) (a : Arc) : Prop where
  mem : ∀ {i j}, a i j → i ∈ s ∧ j ∈ s
  out : ∀ {i j k}, a i j → a i k → j=k
  inp : ∀ {i j k}, a i k → a j k → i=j

variable {a b : Arc} {s t : Board} {x y z u v n m : Nat}
theorem Linear.flip (h : Linear s a) : Linear s (rev a) :=
  ⟨fun p => (h.mem p).symm,fun p q => h.inp p q,fun p q => h.out p q⟩
inductive Walk (a : Arc) : Nat → Nat → Nat → Prop
  | nil (x : Nat) : Walk a 0 x x
  | cons {x y z n : Nat} : a x y → Walk a n y z → Walk a (n+1) x z
def EndAt (a : Arc) (x : Nat) := ∀ y, ¬a x y
def Dist (a : Arc) (x n : Nat) := ∃ y, Walk a n x y ∧ EndAt a y
theorem Walk.add (p : Walk a n x y) (q : Walk a m y z) : Walk a (n+m) x z := by
  induction p with
  | nil => simpa
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih q)
theorem Walk.split (p : Walk a (n+m) x y) : ∃ z, Walk a n x z ∧ Walk a m z y := by
  induction n generalizing x with
  | zero => exact ⟨x,.nil x,by simpa using p⟩
  | succ n ih =>
    rw [Nat.succ_add] at p
    cases p with
    | cons h q =>
      obtain ⟨z,u,v⟩ := ih q
      exact ⟨z,.cons h u,v⟩
theorem Walk.flip (p : Walk a n x y) : Walk (rev a) n y x := by
  induction p with
  | nil => constructor
  | cons h _ ih => exact ih.add (.cons h (.nil _))
theorem Walk.unique (h : Linear s a) (p : Walk a n x y) (q : Walk a n x z) : y=z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | cons u _ ih =>
    cases q with
    | cons v w => cases h.out u v; exact ih w
theorem Dist.zero (h : EndAt a x) : Dist a x 0 := ⟨x,.nil _,h⟩
theorem Dist.cons (u : a x y) (p : Dist a y n) : Dist a x (n+1) := by
  obtain ⟨z,v,w⟩ := p; exact ⟨z,.cons u v,w⟩
theorem Dist.tail (h : Linear s a) (u : a x y) (p : Dist a x n) :
    ∃ k, n=k+1 ∧ Dist a y k := by
  obtain ⟨z,v,w⟩ := p
  cases v with
  | nil => exact False.elim (w _ u)
  | @cons _ _ _ k b t => cases h.out u b; exact ⟨k,rfl,_,t,w⟩
theorem Dist.unique (h : Linear s a) (p : Dist a x n) (q : Dist a x m) : n=m := by
  obtain ⟨z,u,w⟩ := p
  induction u generalizing m with
  | nil =>
    obtain ⟨_,v,_⟩ := q
    cases v with
    | nil => rfl
    | cons b => exact False.elim (w _ b)
  | cons b _ ih =>
    obtain ⟨k,rfl,v⟩ := q.tail h b
    rw [ih v w]
theorem Walk.extend (p : Walk a n x y) (q : Dist a y m) : Dist a x (n+m) := by
  obtain ⟨z,u,v⟩ := q; exact ⟨_,p.add u,v⟩
theorem Walk.nodup (h : Linear s a) (w : Walk a n x y)
    (u : x ∈ s) (ne : ∀ k, ¬Walk a (k+1) x x) :
    ∃ l : List Nat, l.Nodup ∧ (∀ i ∈ l, i ∈ s) ∧ l.length=n ∧
      ∀ i ∈ l, ∃ d < n, Walk a d x i := by
  induction n generalizing y with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨z,t,b⟩ := w.split (n:=n) (m:=1)
    obtain ⟨l,nd,sub,len,r⟩ := ih t
    have hz : z ∈ s := by cases b with | cons v => exact (h.mem v).1
    have fresh : z ∉ l := by
      intro c
      obtain ⟨d,hd,a'⟩ := r z c
      have de : n=(n-d-1+1)+d := by omega
      rw [de] at t
      obtain ⟨j,q,v⟩ := t.split
      cases v.flip.unique h.flip a'.flip
      exact ne _ q
    refine ⟨z::l,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [hz]; exact sub,by simp [len],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|b
    · exact ⟨n,by omega,t⟩
    · obtain ⟨d,hd,a'⟩ := r i b; exact ⟨d,by omega,a'⟩
theorem finish (h : Linear s a) (u : x ∈ s) (ne : ∀ k, ¬Walk a (k+1) x x) :
    ∃ n, Dist a x n := by
  classical
  by_cases b : ∃ n, Dist a x n
  · exact b
  have aux : ∀ n, ∃ y, Walk a n x y := by
    intro n
    induction n with
    | zero => exact ⟨_,.nil _⟩
    | succ n ih =>
      obtain ⟨y,p⟩ := ih
      have e : ¬EndAt a y := fun v => b ⟨_,y,p,v⟩
      unfold EndAt at e
      obtain ⟨z,w⟩ := Classical.not_forall.mp e
      exact ⟨_,p.add (.cons (Classical.byContradiction w) (.nil z))⟩
  obtain ⟨y,w⟩ := aux (s.l.length+1)
  obtain ⟨l,nd,sub,len,_⟩ := w.nodup h u ne
  have := nd.length_le_of_subset (l₂:=s.l) (fun {i} v => sub i v)
  omega
end Orbit
