import Matching
namespace CS
open Tree
variable {α β : Type}
theorem distinct_map {l : List α} {f : α → β} (h : l.Nodup)
    (e : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h
  exact fun {a b} ha hb ne eq => ne (e a ha b hb eq)
theorem distinct_flat {l : List α} {f : α → List β} (h : l.Nodup)
    (u : ∀ a ∈ l, (f a).Nodup)
    (e : ∀ a ∈ l, ∀ b ∈ l, ∀ y ∈ f a, y ∈ f b → a=b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨nm,w⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨u _ List.mem_cons_self,ih w
      (fun x m => u _ (by simp [m])) (fun x m y n => e x (by simp [m]) y (by simp [n])),?_⟩
    rintro y hy _ hz rfl
    obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp hz
    exact nm ((e a List.mem_cons_self b (by simp [hb]) y hy h').symm ▸ hb)

def pairs (l r : List Tree) := l.flatMap (fun x => r.map (N x))
theorem pairs_ok {l r : List Tree} (u : l.Nodup) (v : r.Nodup) : (pairs l r).Nodup := by
  apply distinct_flat u
  · intro a _; exact distinct_map v (by simp)
  · intro a _ b _ y h t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,e⟩ := List.mem_map.mp t
    cases e; rfl

def build : Nat → Nat → List Tree
 | _,0 => [E]
 | 0,_+1 => []
 | k+1,n+1 => (List.range (n+1)).flatMap fun i => pairs (build k i) (build k (n-i))
def trees (n : Nat) := build n n

theorem build_ok {k n : Nat} (h : n≤k) :
    (build k n).Nodup ∧ ∀ t, t ∈ build k n ↔ size t = n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    constructor
    · simp [build]
    · intro t; cases t <;> simp [build,size]
  | succ k ih =>
    cases n with
    | zero =>
      constructor
      · simp [build]
      · intro t; cases t <;> simp [build,size]
    | succ n =>
      rw [build]
      have key (i : Nat) (u : i ∈ List.range (n+1)) (t : Tree) :
          t ∈ pairs (build k i) (build k (n-i)) ↔
          ∃ a b, size a=i ∧ size b=n-i ∧ N a b=t := by
        have := List.mem_range.mp u
        simp only [pairs,List.mem_flatMap,List.mem_map,
          (ih (n:=i) (by omega)).2,(ih (n:=n-i) (by omega)).2]
        grind
      constructor
      · apply distinct_flat List.nodup_range
        · intro i u
          have := List.mem_range.mp u
          exact pairs_ok (ih (by omega)).1 (ih (by omega)).1
        · intro i u j v t a b
          obtain ⟨x,y,hx,_,rfl⟩ := (key i u t).mp a
          obtain ⟨z,w,hz,_,e⟩ := (key j v _).mp b
          cases e; omega
      · intro t; rw [List.mem_flatMap]; constructor
        · rintro ⟨i,u,v⟩
          obtain ⟨a,b,x,y,rfl⟩ := (key i u t).mp v
          have := List.mem_range.mp u
          rw [size]; omega
        · intro u
          cases t with
          | E => simp [size] at u
          | N a b =>
            rw [size] at u
            have p : size a ∈ List.range (n+1) := List.mem_range.mpr (by omega)
            exact ⟨_,p,(key _ p _).mpr ⟨a,b,rfl,by omega,rfl⟩⟩
theorem trees_ok (n : Nat) : (trees n).Nodup ∧ ∀ t, t ∈ trees n ↔ size t=n :=
  build_ok (Nat.le_refl n)

def perms (n : Nat) := (trees n).map forward
theorem perms_ok (n : Nat) : (perms n).Nodup ∧ ∀ w, w ∈ perms n ↔ valid 1 n w := by
  have t := trees_ok n
  constructor
  · apply distinct_map t.1
    intro a _ b _ e
    rw [← (forward_ok a).2,e,(forward_ok b).2]
  · intro w
    rw [perms,List.mem_map]
    constructor
    · rintro ⟨a,m,rfl⟩
      rw [← (t.2 _).mp m]; exact (forward_ok _).1
    · intro h
      exact ⟨_,(t.2 _).mpr (backward_ok h).1,(backward_ok h).2⟩
end CS
