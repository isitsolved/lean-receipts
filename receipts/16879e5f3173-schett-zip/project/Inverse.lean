import Reading
namespace CS
open Tree
-- Read positions, in increasing order of the values.
def invFrom (s : Nat) (w : Word) :=
  (List.range' s w.length).map (fun i => w.idxOf i + 1)
def inverse (w : Word) := invFrom 1 w
def shift (i : Nat) (w : Word) := w.map (i+·)

@[simp] theorem length_inv (s : Nat) (w : Word) :
    (invFrom s w).length = w.length := by simp [invFrom]
@[simp] theorem length_shift (i : Nat) (w : Word) : (shift i w).length = w.length := by
  simp [shift]
theorem inverse_spec {n : Nat} {w : Word} (h : valid 1 n w)
    (j : Nat) (hj : j < (inverse w).length) :
    ∃ (i : Nat) (hi : i<w.length), (inverse w)[j] = i+1 ∧ w[i] = j+1 := by
  have t : j < w.length := by simpa [inverse] using hj
  have a : j+1 ∈ w := h.1.mem_iff.mpr (in_range.mpr (by
    have := h.1.length_eq; simp at this; omega))
  have b := List.idxOf_lt_length_iff.mpr a
  exact ⟨_,b,by simp [inverse,invFrom,Nat.add_comm],List.getElem_idxOf b⟩

theorem shift_pos (i : Nat) (s : Nat) (w : Word) :
    higher i (shift i (invFrom s w)) := by
  intro j u
  obtain ⟨k,v,rfl⟩ := List.mem_map.mp u
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp v
  omega

theorem inv_split (s : Nat) (a b : Tree) :
    invFrom s (read s (N a b)) =
    shift 1 (invFrom s (read s a)) ++
      1 :: shift (size a+1) (invFrom (s+size a+1) (read (s+size a+1) b)) := by
  let l := read s a
  let k := s+size a
  let r := read (k+1) b
  let pos := fun i => (k::(l++r)).idxOf i + 1
  have left : (List.range' s (size a)).map pos = shift 1 (invFrom s l) := by
    have e : l.length = size a := length_read _ _
    rw [shift,invFrom,e,List.map_map]
    apply List.map_congr_left
    intro i hi
    have t : i ∈ l := (read_valid s a).1.mem_iff.mpr hi
    have ne : i≠k := Nat.ne_of_lt (in_range.mp hi).2
    have f : (k == i) = false := by simp [beq_eq_false_iff_ne, Ne.symm ne]
    simp [pos,List.idxOf_cons,f,List.idxOf_append,t]; omega
  have right : (List.range' (k+1) (size b)).map pos =
      shift (size a+1) (invFrom (k+1) r) := by
    have e : r.length = size b := length_read _ _
    rw [shift,invFrom,e,List.map_map]
    apply List.map_congr_left
    intro i hi
    have h : k<i := (in_range.mp hi).1
    have ne : i≠k := Nat.ne_of_gt h
    have z : i ∉ l := fun u => Nat.lt_asymm h (small_left (read_valid s a).1 i u)
    have m : l.length = size a := length_read _ _
    have f : (k == i) = false := by simp [beq_eq_false_iff_ne, Ne.symm ne]
    simp [pos,List.idxOf_cons,f,List.idxOf_append,z,m]; omega
  conv => lhs; rw [invFrom,length_read,size,Nat.add_assoc,← List.range'_append_1,
    List.range'_succ,List.map_append,List.map_cons,read]
  have z : pos k = 1 := by simp [pos]
  change (List.range' s (size a)).map pos ++ pos k :: (List.range' (k+1) (size b)).map pos = _
  rw [left,z,right]
end CS
