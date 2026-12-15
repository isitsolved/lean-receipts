import Counts
namespace LF
def seed (m : Nat) : Six := ⟨⟨1,1,1,0⟩,m,m⟩
def move (m n : Nat) (a : Six) (i j : Nat) : Six :=
  let h := if a.h=n then m else a.h
  if j=0 then ⟨⟨a.a.k+1,a.a.x,a.a.z,a.a.t+1⟩,n-1,h⟩
  else ⟨⟨i,a.a.x+(if j=1 then 1 else 0),a.a.z+(if i<a.a.k ∨ j=i then 1 else 0),a.a.t⟩,
    a.u,if j=1 then a.h else h⟩

def record : W → score
  | m::n::s, i::j::w => move m n (record (n::s) w) i j
  | m::_, _ => seed m
  | [],_ => seed 0

def wraps (w : W) : Nat → List W
  | 0 => [[1,1]++w]
  | i+1 => ((i+2)::1::w) :: ((i+2)::(i+2)::w) ::
    (List.range i).map (fun a => (i+2)::(a+2)::w)

def grow (k : Nat) (w : W) : List W :=
  (0::0::w) :: (List.range k).flatMap (wraps w)
def histories : W → List W
  | [] => [[]]
  | [_] => [[]]
  | _::n::s => (histories (n::s)).flatMap (fun w => grow (record (n::s) w).a.k w)

theorem wraps_mem {w y : W} {i : Nat} :
    y ∈ wraps w i ↔ ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ y=(i+1)::j::w := by
  cases i with
  | zero => simp [wraps]; grind
  | succ i =>
    simp [wraps]; constructor
    · rintro (rfl|rfl|⟨a,h,rfl⟩)
      · exact ⟨1,by omega,by omega,rfl⟩
      · exact ⟨i+2,by omega,by omega,rfl⟩
      · exact ⟨a+2,by omega,by omega,rfl⟩
    · rintro ⟨j,h,u,rfl⟩
      by_cases a : j=1
      · simp [a]
      by_cases b : j=i+2
      · simp [b]
      exact Or.inr (Or.inr ⟨j-2,by omega,by simp; omega⟩)

theorem grow_mem {w y : W} {k : Nat} :
    y ∈ grow k w ↔ y=0::0::w ∨ ∃ i j, i<k ∧ 1≤j ∧ j≤i+1 ∧ y=(i+1)::j::w := by
  simp only [grow,List.mem_cons,List.mem_flatMap,List.mem_range,wraps_mem]
  grind

theorem grow_nd (w : W) (k : Nat) : (grow k w).Nodup := by
  rw [grow,List.nodup_cons]
  constructor
  · simp [wraps_mem]
  apply unique_flat List.nodup_range
  · intro i _
    cases i with
    | zero => simp [wraps]
    | succ i =>
      have nd : ((List.range i).map (fun a => (i+2)::(a+2)::w)).Nodup :=
        unique_map List.nodup_range (by simp)
      simp [wraps,nd]
  · intro i _ j _ y h u
    obtain ⟨a,_,_,rfl⟩ := wraps_mem.mp h
    obtain ⟨b,_,_,e⟩ := wraps_mem.mp u
    simp at e; omega

theorem history_ok {m : Nat} {s : W} (h : good (m::s)) :
    (histories (m::s)).Nodup ∧ ∀ w ∈ histories (m::s),
    let a := record (m::s) w
    0 < a.a.k ∧ a.a.k ≤ (m::s).length ∧ m ≤ a.u := by
  induction s generalizing m with
  | nil => simp [histories,record,seed]
  | cons n s ih =>
    obtain ⟨hm,hs⟩ := List.pairwise_cons.mp h
    have mn := hm n List.mem_cons_self
    obtain ⟨nd,b⟩ := ih hs
    rw [histories]
    constructor
    · apply unique_flat nd
      · intro w _; exact grow_nd _ _
      · intro w _ y _ a u v
        have r {w : W} {k : Nat} (h : a ∈ grow k w) : a.tail.tail=w := by
          rcases grow_mem.mp h with rfl|⟨_,_,_,_,_,rfl⟩ <;> rfl
        exact (r u).symm.trans (r v)
    · intro a t
      obtain ⟨w,hw,u⟩ := List.mem_flatMap.mp t
      have := b w hw
      simp only [List.length_cons] at this
      rcases grow_mem.mp u with rfl|⟨i,j,hi,hj,_,rfl⟩
      · simp [record,move]; omega
      · simp [record,move,show j≠0 by omega]; omega
end LF
