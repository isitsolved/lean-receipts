import Forest
namespace CS
open Tree
-- Read down the first-child spine, stacking the side forests bottom first.
def peel : Tree → Tree × Tree
 | E => (E,E)
 | N u v => if red u then (u,v) else ( (peel u).1, link (peel u).2 v )

def nest (l r : Tree) : Tree :=
  if _h : red r then N (nest l (lastCut r).1) (lastCut r).2 else N l r
termination_by size r
decreasing_by exact last_lt _h

theorem nest_link (l a : Tree) {b : Tree} (h : red b = false) :
    nest l (link a b) = N (nest l a) b := by
  rw [nest, dif_pos (red_link _ _),last_link a h]
theorem nest_base (l : Tree) {b : Tree} (h : red b = false) : nest l b = N l b := by
  rw [nest,dif_neg (by simp [h])]

variable {l r t : Tree}
theorem nest_ok (hl : red l) (r : Tree) :
    nest l r ≠ E ∧ red (nest l r) = false ∧ peel (nest l r) = (l,r) ∧
    size (nest l r) = size l + size r + 1 ∧ mark (nest l r) = mark l + mark r + 1 := by
  induction r using (measure size).wf.induction with
  | h r ih =>
    cases h : red r with
    | false =>
      simp [nest_base _ h,red_N (red_ne hl),h,peel,hl,size,mark]; omega
    | true =>
      have u := cut_last h
      obtain ⟨ne,d,p,z,w⟩ := ih (lastCut r).1 (last_lt h)
      have e := congrArg size u.2
      have f := congrArg mark u.2
      rw [size_link] at e; rw [mark_link] at f
      rw [nest,dif_pos h]
      simp [red_N ne,u.1,peel,d,p,u.2,size,mark]; omega

theorem peel_ok (ne : t ≠ E) (h : red t = false) :
    red (peel t).1 ∧ nest (peel t).1 (peel t).2 = t := by
  induction t with
  | E => contradiction
  | N a b ih _ =>
    obtain ⟨u,v⟩ := plain h
    cases t : red a with
    | true => simp [peel,t,nest_base _ v]
    | false =>
      obtain ⟨f,g⟩ := ih u t
      simp [peel,t,f,nest_link _ _ v,g]

def join (l r : Tree) := if red l then nest l r else link l r
def cut (t : Tree) := if red t then firstCut t else peel t

theorem join_spec (l r : Tree) :
    join l r ≠ E ∧ red (join l r) = !(red l) ∧ cut (join l r) = (l,r) ∧
    size (join l r) = size l + size r + 1 ∧
    mark (join l r) = mark l + mark r + (if red l then 1 else 0) := by
  cases h : red l with
  | true =>
    obtain ⟨ne,d,p,x,y⟩ := nest_ok h r
    simp [join,h,ne,d,cut,p,x,y]
  | false => simp [join,h,red_ne (red_link l r),cut,first_link h]
theorem join_cut (ne : t ≠ E) : join (cut t).1 (cut t).2 = t := by
  cases h : red t with
  | true => simp [cut,h,join,(cut_first h).1,(cut_first h).2]
  | false => simp [cut,h,join,(peel_ok ne h).1,(peel_ok ne h).2]

theorem cut_lt (ne : t ≠ E) :
    size (cut t).1 < size t ∧ size (cut t).2 < size t := by
  have a := (join_spec (cut t).1 (cut t).2).2.2.2.1
  rw [join_cut ne] at a
  omega
def toBin (t : Tree) : Tree :=
  if _h : t=E then E else N (toBin (cut t).1) (toBin (cut t).2)
termination_by size t
decreasing_by all_goals first | exact (cut_lt _h).1 | exact (cut_lt _h).2

def toPlane : Tree → Tree
 | E => E
 | N a b => join (toPlane a) (toPlane b)
@[simp] theorem toBin_E : toBin E = E := by rw [toBin]; simp
@[simp] theorem toBin_join (l r : Tree) :
    toBin (join l r) = N (toBin l) (toBin r) := by
  have h := join_spec l r
  rw [toBin,dif_neg h.1,h.2.2.1]
@[simp] theorem bin_plane (t : Tree) : toBin (toPlane t) = t := by
  induction t <;> simp [toPlane, *]
@[simp] theorem plane_bin (t : Tree) : toPlane (toBin t) = t := by
  induction t using (measure size).wf.induction with
  | h t ih =>
    by_cases ne : t=E
    · simp [ne,toPlane]
    rw [toBin,dif_neg ne,toPlane,ih _ (cut_lt ne).1,ih _ (cut_lt ne).2,join_cut ne]
@[simp] theorem size_plane (t : Tree) : size (toPlane t) = size t := by
  induction t with
  | E => rfl
  | N a b u v => rw [toPlane,(join_spec _ _).2.2.2.1,u,v,size]
@[simp] theorem size_bin (t : Tree) : size (toBin t) = size t := by
  rw [← size_plane (toBin t),plane_bin]
end CS
