import Pairing
namespace CS
open Tree
-- Profiles are tested against arbitrary functions vanishing at zero.
abbrev Test := Nat → Nat
def half (i : Nat) := i/2
def leaves : Tree → Nat
 | E => 0
 | N E r => leaves r + 1
 | N (N _ _) r => leaves r
def spine : Tree → Nat
 | E => 0
 | N u v => if red (N u v) then 1 else spine u + 1
def trailing : Tree → Nat
 | E => 0
 | N E v => trailing v
 | N (N a b) v => if red v then trailing v else spine (N a b) + trailing v
def endGroup (t : Tree) := leaves t + trailing t

-- Contributions of groups terminated by a leaf, with pending weight i.
def closed (f : Test) : Tree → Nat → Nat
 | E,_ => 0
 | N E v,i => f i + closed f v 0
 | N (N a b) v,i => closed f v (i + spine (N a b))
-- The initial child of a nonroot internal vertex without leaf children
-- has already been traversed by an incoming spine.
def localGroups (f : Test) : Tree → Nat
 | E => 0
 | N u v => if red (N u v) then closed f (N u v) 0 + f (endGroup (N u v))
               else f (trailing v)
def inside (f : Test) : Tree → Nat
 | E => 0
 | N u v => localGroups f u + inside f u + inside f v
def other (f : Test) (t : Tree) := inside f t + closed f t 0
def groups (f : Test) (t : Tree) := other f t + f (endGroup t)
def st := groups half

variable {a b : Tree} (f : Test)
theorem no_leaf (h : red a = false) : leaves a = 0 ∧ ∀ i, closed f a i = 0 := by
  induction a with
  | E => simp [leaves,closed]
  | N u v _ ih =>
    cases u with
    | E => contradiction
    | N x y => simp [leaves,closed,(ih h).1,(ih h).2]
theorem leaves_link (a b : Tree) : leaves (link a b) = leaves a + leaves b + 1 := by
  induction a with
  | E => simp [link,leaves]
  | N u v _ ih => cases u <;> simp [link,leaves,ih] <;> omega
theorem trail_link (a b : Tree) : trailing (link a b) = trailing b := by
  induction a with
  | E => rfl
  | N u v _ ih => cases u <;> simp [link,trailing,ih]
theorem inside_link (a b : Tree) : inside f (link a b) = inside f a + inside f b := by
  induction a with
  | E => simp [link,inside,localGroups]
  | N u v _ ih => simp only [link,inside,ih]; omega

theorem closed_link (a b : Tree) (i : Nat) :
    closed f (link a b) i = closed f a i +
      f (trailing a + (if red a then 0 else i)) + closed f b 0 := by
  induction a generalizing i with
  | E => simp [link,closed,trailing,red]
  | N u v _ ih =>
    cases u with
    | E => simp [link,red,closed,trailing,ih]; omega
    | N x y =>
      simp only [link,red,closed,trailing,ih]
      by_cases h : red v <;> simp [h,Nat.add_comm,Nat.add_left_comm]

theorem other_link (a b : Tree) :
    other f (link a b) = other f a + f (trailing a) + other f b := by
  simp [other,inside_link,closed_link]; omega
theorem tail_add {u : Tree} (ne : u ≠ E) (h : red b = false) :
    trailing (N u b) = spine u + trailing b := by
  cases u <;> simp_all [trailing]
theorem local_red (h : red a) : localGroups f a + inside f a = groups f a := by
  cases a with
  | E => contradiction
  | N u v => simp [localGroups,h,groups,other]; omega
theorem other_plain {u : Tree} (ne : u ≠ E) (h : red b = false) :
    other f (N u b) = localGroups f u + inside f u + other f b := by
  simp [other,inside,(no_leaf f h).2,(no_leaf f ((red_N ne b).trans h)).2]
theorem end_plain {u : Tree} (ne : u ≠ E) (h : red b = false) :
    endGroup (N u b) = spine u + trailing b := by
  rw [endGroup,(no_leaf half ((red_N ne b).trans h)).1,tail_add ne h,Nat.zero_add]
theorem nest_groups (h : red a) (b : Tree) :
    endGroup (nest a b) = endGroup b + 1 ∧
    other f (nest a b) = groups f a + other f b ∧
    spine (nest a b) = leaves b + 2 ∧
    localGroups f (nest a b) = f (trailing b) := by
  induction b using (measure size).wf.induction with
  | h b ih =>
    cases t : red b with
    | false =>
      have x : spine a = 1 := by cases a; contradiction; rw [spine,if_pos h]
      have ne := red_ne h
      rw [nest_base _ t,end_plain ne t,other_plain f ne t,local_red f h,x,
        localGroups,spine,red_N ne,t]
      simp [endGroup,(no_leaf f t).1,x,Nat.add_comm]
    | true =>
      obtain ⟨hb,e⟩ := cut_last t
      have aux (l r : Tree) (hr : red r = false) (lt : size l < size b) :
          endGroup (nest a (link l r)) = endGroup (link l r) + 1 ∧
          other f (nest a (link l r)) = groups f a + other f (link l r) ∧
          spine (nest a (link l r)) = leaves (link l r) + 2 ∧
          localGroups f (nest a (link l r)) = f (trailing (link l r)) := by
        obtain ⟨_,u,v,w⟩ := ih l lt
        obtain ⟨ne,d,_⟩ := nest_ok h l
        have j : inside f (nest a l) = groups f a + other f l := by
          simpa [other,(no_leaf f d).2] using u
        rw [nest_link _ _ hr,end_plain ne hr,other_plain f ne hr,other_link,w,j,
          spine,localGroups,red_N ne,hr,leaves_link,v,trail_link]
        simp [endGroup,leaves_link,trail_link,(no_leaf f hr).1]; omega
      exact e ▸ aux _ _ hb (last_lt t)

theorem join_groups (l r : Tree) :
    endGroup (join l r) = endGroup r + 1 ∧
    other f (join l r) = groups f l + other f r := by
  cases h : red l with
  | false =>
    simp [join,h,endGroup,trail_link,leaves_link,other_link,groups,(no_leaf f h).1]; omega
  | true =>
    rw [join,if_pos h]
    exact ⟨(nest_groups f h r).1,(nest_groups f h r).2.1⟩
end CS
