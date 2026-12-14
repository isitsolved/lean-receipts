import Avoid
namespace CS
open Tree
-- Preorder reading with consecutive inorder labels starting at s.
def read (s : Nat) : Tree → Word
 | E => []
 | N a b => (s+size a)::(read s a ++ read (s+size a+1) b)
def shape : Word → Tree
 | [] => E
 | k::w => N (shape (lo k w)) (shape (hi k w))
termination_by w => w.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem read_valid (s : Nat) (t : Tree) : valid s (size t) (read s t) := by
  induction t generalizing s with
  | E => exact ⟨List.Perm.refl _,trivial⟩
  | N a b l r => exact valid_build (l _) (r _)
@[simp] theorem length_read (s : Nat) (t : Tree) : (read s t).length = size t := by
  simpa using (read_valid s t).1.length_eq
@[simp] theorem shape_read (s : Nat) (t : Tree) : shape (read s t) = t := by
  induction t generalizing s with
  | E => rw [read,shape]
  | N a b l r =>
    have u := filters (small_left (read_valid s a).1) (big_right (read_valid (s+size a+1) b).1)
    rw [read,shape,u.1,u.2,l,r]
theorem read_shape {s n : Nat} {w : Word} (h : valid s n w) :
    size (shape w) = n ∧ read s (shape w) = w := by
  induction w using shape.induct generalizing s n with
  | case1 =>
    have := h.1.length_eq
    simp [shape,size,read]; simpa using this
  | case2 k w a b =>
    obtain ⟨l,r,e,u⟩ := valid_cut h
    obtain ⟨x,y⟩ := a l
    obtain ⟨f,g⟩ := b r
    have := (interval h.1 k List.mem_cons_self).2
    rw [shape,size,read,x,f,y,show s+(k-s)=k by omega,g,e]
    exact ⟨by omega,rfl⟩

-- The two-branch construction of Lin, Liu and Yan.
def fuse : Tree → Tree → Tree
 | E,b => N E b
 | N u v,b => N (N u b) v
def splitB : Tree → Tree × Tree
 | E => (E,E)
 | N E b => (E,b)
 | N (N u b) v => (N u v,b)
theorem fuse_size (a b : Tree) : size (fuse a b) = size a + size b + 1 := by
  cases a <;> simp [size,fuse] <;> omega
theorem split_fuse (a b : Tree) : splitB (fuse a b) = (a,b) := by cases a <;> rfl
theorem fuse_split {t : Tree} (h : t ≠ E) : fuse (splitB t).1 (splitB t).2 = t := by
  cases t with
  | E => contradiction
  | N a b => cases a <;> rfl
theorem split_lt {t : Tree} (h : t ≠ E) :
    size (splitB t).1 < size t ∧ size (splitB t).2 < size t := by
  have e := fuse_size (splitB t).1 (splitB t).2
  rw [fuse_split h] at e; omega
def rot : Tree → Tree
 | E => E
 | N a b => fuse (rot a) (rot b)
def unrot (t : Tree) : Tree :=
  if _h : t=E then E else N (unrot (splitB t).1) (unrot (splitB t).2)
termination_by size t
decreasing_by all_goals first | exact (split_lt _h).1 | exact (split_lt _h).2
@[simp] theorem size_rot (t : Tree) : size (rot t) = size t := by
  induction t <;> simp [rot,size,fuse_size, *]
@[simp] theorem unrot_rot (t : Tree) : unrot (rot t) = t := by
  induction t with
  | E => rw [rot,unrot]; simp
  | N a b l r =>
    have h : fuse (rot a) (rot b) ≠ E := by cases rot a <;> simp [fuse]
    rw [rot,unrot,dif_neg h,split_fuse]; simp [l,r]
@[simp] theorem rot_unrot (t : Tree) : rot (unrot t) = t := by
  induction t using (measure size).wf.induction with
  | h t ih =>
    by_cases ne : t=E
    · subst t; rw [unrot]; simp [rot]
    rw [unrot,dif_neg ne,rot,ih _ (split_lt ne).1,ih _ (split_lt ne).2,fuse_split ne]
@[simp] theorem size_unrot (t : Tree) : size (unrot t) = size t := by
  rw [← size_rot (unrot t),rot_unrot]
def forward (t : Tree) := read 1 (unrot (toBin t))
def backward (w : Word) := toPlane (rot (shape w))
theorem forward_ok (t : Tree) :
    valid 1 (size t) (forward t) ∧ backward (forward t) = t := by
  constructor
  · simpa only [forward,size_unrot,size_bin] using read_valid 1 (unrot (toBin t))
  · simp [backward,forward]
theorem backward_ok {n : Nat} {w : Word} (h : valid 1 n w) :
    size (backward w) = n ∧ forward (backward w) = w := by
  simp only [forward,backward,size_plane,size_rot,bin_plane,unrot_rot]
  exact read_shape h
end CS
