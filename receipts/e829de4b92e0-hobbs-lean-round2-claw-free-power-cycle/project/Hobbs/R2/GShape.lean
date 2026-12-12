import Hobbs.R2.GPerm

/-! Classifying two sequential cuts relative to the old table. The new
ear is excluded from the row permutation until the very last step. -/
namespace Hobbs.MiddleGraph.Reindex
variable {T A B : Table} {k a b i j x y l d : Nat} {P Q : Row}

theorem split_at (T : Table) (hi : i < T.length) :
    ∃ L R : Table, L.length = i ∧ T = L ++ atR T i :: R := by
  refine ⟨T.take i,T.drop (i+1),by simp [Nat.min_eq_left (Nat.le_of_lt hi)],?_⟩
  rw [atR,List.getElem?_eq_getElem hi]
  have a := List.take_append_drop i T
  rw [List.drop_eq_getElem_cons hi] at a
  exact a.symm

theorem perm_cut (T : Table) (k l : Nat) (hi : i < T.length) :
    (atR T i :: cutAt T k i l).Perm (cutRow k l (atR T i) ++ T) := by
  obtain ⟨L,R,h,e⟩ := split_at T hi
  generalize atR T i = P at *
  subst i T
  rw [cut_exact,List.append_assoc]
  exact ((List.perm_append_comm_assoc L (cutRow k l P) R).cons P).trans
    (List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm))

theorem perm_both {X Y : Table} (f : (P::A).Perm (X++T)) (g : (Q::B).Perm (Y++A)) :
    (P::Q::B).Perm (X ++ Y ++ T) := by
  rw [List.append_assoc]
  exact (g.cons P).trans (List.perm_middle.symm.trans
    ((f.append_left Y).trans (List.perm_append_comm_assoc Y X T)))

theorem cut_length (T : Table) (k l : Nat) (hi : i < T.length) :
    (cutAt T k i l).length = T.length+1 := by
  have p := (perm_cut T k l hi).length_eq
  simp only [List.length_cons,List.length_append,cutRow,List.length_nil] at p
  omega

theorem cut_num (ht : Numbered T k) (hi : i < T.length) (l : Nat) :
    Numbered (cutAt T k i l) (k+1) := by
  apply num_iff.mpr
  intro R h
  have q := (perm_cut T k l hi).mem_iff.mp (List.mem_cons_of_mem _ h)
  rcases List.mem_append.mp q with a | b
  · have n : (atR T i).1 < k ∧ (atR T i).2.1 < k := ht i hi
    simp only [cutRow,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl | rfl <;> simp <;> omega
  · have := num_iff.mp ht _ b
    omega

theorem cut_before (hi : i < T.length) (hj : j < i) (k l : Nat) :
    atR (cutAt T k i l) j = atR T j := by
  have h : j < (T.take i).length := by simp; omega
  have t : j < (T.take i ++ cutRow k l (atR T i)).length := by rw [List.length_append]; omega
  change atR (T.take i ++ cutRow k l (atR T i) ++ T.drop (i+1)) j = _
  rw [atR,List.getElem?_append_left t,List.getElem?_append_left h,List.getElem?_take,
    if_pos hj]
  rfl

theorem cut_after (hi : i < T.length) (hj : i < j) (k l : Nat) :
    atR (cutAt T k i l) (j+1) = atR T j := by
  have len : (T.take i ++ cutRow k l (atR T i)).length = i+2 := by
    simp [cutRow,Nat.min_eq_left (Nat.le_of_lt hi)]
  change atR (T.take i ++ cutRow k l (atR T i) ++ T.drop (i+1)) (j+1) = _
  rw [atR,List.getElem?_append_right (by omega),len,List.getElem?_drop,
    show i+1+(j+1-(i+2)) = j by omega]
  rfl

theorem cut_two (hi : i < T.length) (k l : Nat) :
    atR (cutAt T k i l) i = ((atR T i).1,k,l) ∧
    atR (cutAt T k i l) (i+1) = (k,(atR T i).2.1,weightAt T i-l) := by
  have len : (T.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have eq : cutAt T k i l = T.take i ++ (cutRow k l (atR T i) ++ T.drop (i+1)) :=
    List.append_assoc ..
  rw [eq]
  simp only [atR,List.getElem?_append_right (show (T.take i).length ≤ i by omega),
    List.getElem?_append_right (show (T.take i).length ≤ i+1 by omega),len,Nat.sub_self,
    show i+1-i = 1 by omega]
  exact ⟨rfl,rfl⟩

def tri (a b l d : Nat) (P : Row) : Table :=
  [(P.1,a,l),(a,b,d-l),(b,P.2.1,P.2.2-d)]

def Pair (k a b : Nat) : Prop := (a = k ∧ b = k+1) ∨ (a = k+1 ∧ b = k)

theorem Pair.flip (h : Pair k a b) : Pair k b a := by unfold Pair at *; omega

inductive Shape (T B : Table) (k : Nat) : Nat → Nat → Prop
  | different {x y a b l d : Nat} (ne : x ≠ y) (pair : Pair k a b)
      (hl : 0 < l ∧ l < weightAt T x) (hd : 0 < d ∧ d < weightAt T y)
      (perm : (atR T x :: atR T y :: B).Perm
        (cutRow a l (atR T x) ++ cutRow b d (atR T y) ++ T)) : Shape T B k x y
  | together {x a b l d : Nat} (pair : Pair k a b)
      (ok : 0 < l ∧ l < d ∧ d < weightAt T x)
      (perm : (atR T x :: B).Perm (tri a b l d (atR T x) ++ T)) : Shape T B k x x

theorem Shape.swap (h : Shape T B k x y) : Shape T B k y x := by
  cases h with
  | different ne pair hl hd p =>
    refine .different (Ne.symm ne) pair.flip hd hl ?_
    rw [List.append_assoc] at p ⊢
    exact (List.Perm.swap ..).trans (p.trans (List.perm_append_comm_assoc ..))
  | together pair ok p => exact .together pair ok p

theorem shape (c : Cut T A k) (f : Cut A B (k+1)) :
    ∃ x y, x < T.length ∧ y < T.length ∧ Shape T B k x y := by
  obtain ⟨x,l,⟨hx,pl,hl⟩,rfl⟩ := c
  obtain ⟨y,d,⟨hy,pd,hd⟩,rfl⟩ := f
  let A := cutAt T k x l
  change (atR T x).2.2 > l at hl
  change (atR A y).2.2 > d at hd
  have p := perm_both (perm_cut T k l hx) (perm_cut A (k+1) d hy)
  by_cases left : y < x
  · have eq : atR A y = atR T y := cut_before hx left k l
    rw [eq] at hd p
    exact ⟨x,y,hx,by omega,.different (by omega) (.inl ⟨rfl,rfl⟩) ⟨pl,hl⟩ ⟨pd,hd⟩ p⟩
  by_cases right : x+1 < y
  · have eq : atR A y = atR T (y-1) := by
      have u := cut_after hx (show x < y-1 by omega) k l
      rwa [show y-1+1 = y by omega] at u
    rw [eq] at hd p
    rw [cut_length _ _ _ hx] at hy
    exact ⟨x,y-1,hx,by omega,.different (by omega) (.inl ⟨rfl,rfl⟩) ⟨pl,hl⟩ ⟨pd,hd⟩ p⟩
  refine ⟨x,x,hx,hx,?_⟩
  obtain ⟨first,second⟩ := cut_two hx k l
  change atR A x = _ at first
  change atR A (x+1) = _ at second
  by_cases same : y = x
  · subst y
    rw [first] at hd p
    change d < l at hd
    have q := ((List.Perm.swap ..).trans p).cons_inv
    refine .together (l := d) (d := l) (.inr ⟨rfl,rfl⟩) ⟨pd,hd,hl⟩ ?_
    exact q.trans (List.perm_middle (l₁ := [( (atR T x).1,k+1,d),(k+1,k,l-d)] )).symm
  · have ey : y = x+1 := by omega
    subst y
    rw [second] at hd p
    change d < weightAt T x-l at hd
    have q := (List.Perm.swap ..).trans p
    have r := q.trans (List.Perm.swap ..)
    refine .together (l := l) (d := l+d) (.inl ⟨rfl,rfl⟩) ⟨pl,by omega,by omega⟩ ?_
    simpa [tri,cutRow,Nat.sub_add_eq,atR,weightAt,A] using r.cons_inv

end Hobbs.MiddleGraph.Reindex
