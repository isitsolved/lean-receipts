import Hobbs.R2.TCoordinates
import Hobbs.R2.TExpand

/-! Erasing weights leaves incidence, circuits, and the combinatorics
of two ordered cuts unchanged. -/
namespace Hobbs.MiddleGraph

def erase (T : Table) : Table := T.map fun u => (u.1,u.2.1,0)
variable {T U : Table} {i j k l d e : Nat} {I X : Band}

@[simp] theorem erase_length (T : Table) : (erase T).length = T.length := by simp [erase]

@[simp] theorem erase_from (T : Table) (i : Nat) : fromAt (erase T) i = fromAt T i := by
  simp only [fromAt,erase,List.getElem?_map]
  cases T[i]? <;> rfl

@[simp] theorem erase_to (T : Table) (i : Nat) : toAt (erase T) i = toAt T i := by
  simp only [toAt,erase,List.getElem?_map]
  cases T[i]? <;> rfl

@[simp] theorem erase_meets (T : Table) (i j : Nat) : Meets (erase T) i j ↔ Meets T i j := by
  simp [Meets]

@[simp] theorem erase_usable (T : Table) (i j k : Nat) :
    usable (erase T) i j k ↔ usable T i j k := by
  unfold usable
  simp only [erase_length]
  change (_ ∧ ((fromAt (erase T) i = _ ∧ toAt (erase T) i = _) ∨
    (fromAt (erase T) i = _ ∧ toAt (erase T) i = _))) ↔ _
  simp only [erase_from,erase_to]
  rfl

@[simp] theorem erase_follows (T : Table) (k : Nat) (I X : Band) :
    follows (erase T) k I X ↔ follows T k I X := by
  induction I generalizing X with
  | nil => cases X <;> simp [follows]
  | cons i I ih => cases X <;> simp [follows,ih]

@[simp] theorem erase_circuit (T : Table) (I : Band) : Circuit (erase T) I ↔ Circuit T I := by
  simp [Circuit]

@[simp] theorem erase_cycle (T : Table) (I : Band) : Cycle (erase T) I ↔ Cycle T I := by
  simp [Cycle]

theorem erase_cut (T : Table) (k i l : Nat) :
    erase (cutAt T k i l) = cutAt (erase T) k i 0 := by
  simp only [erase,cutAt,List.map_append,List.map_take,List.map_drop,List.getElem?_map]
  cases T[i]? <;> rfl

theorem erase_expand (T : Table) (k i j l d e : Nat) :
    erase (expand T k i j l d e) = expand (erase T) k i j 0 0 0 := by
  have add (A B : Table) : erase (A ++ B) = erase A ++ erase B := List.map_append
  simp only [expand,add,erase_cut,Nat.sub_self,ite_self]
  rfl

def turn (i t : Nat) : Band :=
  if t < i then [t] else if t = i then [i,i+1] else [t+1]

def spread (i j : Nat) (I : Band) := (I.flatMap (turn i)).flatMap (turn (j+1))

theorem cut_length (T : Table) (k i l : Nat) (hi : i < T.length) :
    (cutAt T k i l).length = T.length+1 := by
  simp [cutAt,cutRow]
  omega

theorem expand_length (good : GoodExpand T k i j l d e) :
    (expand T k i j l d e).length = T.length+3 := by
  have h := good.1
  have hi : i < T.length := Nat.lt_of_le_of_lt h.1 h.2.1
  have len := cut_length T k i l hi
  have hj := h.2.1
  rw [expand,List.length_append,cut_length _ _ _ _ (by omega),len]
  simp

theorem cut_weight (hi : i < T.length) (hl : l ≤ weightAt T i)
    (k t : Nat) (ht : t < T.length) :
    massAt (cutAt T k i l) (turn i t) = weightAt T t := by
  have tr : (T.take i).length = i := by simp; omega
  have len : (T.take i ++ cutRow k l (T[i]?.getD (0,0,0))).length = i + 2 := by
    simp [tr,cutRow]
  rcases (show t < i ∨ t = i ∨ i < t by omega) with u|u|u
  · have eq : (cutAt T k i l)[t]? = T[t]? := by
      rw [cutAt,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt u]
    simp [turn,u,massAt,weightAt,eq]
  · subst t
    have eq (s : Nat) (hs : s < 2) :
        (cutAt T k i l)[i+s]? = (cutRow k l (T[i]?.getD (0,0,0)))[s]? := by
      rw [cutAt,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
        tr,Nat.add_sub_cancel_left]
    have a := eq 0 (by decide)
    rw [Nat.add_zero] at a
    simp only [turn,Nat.lt_irrefl,↓reduceIte,massAt,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,weightAt,a,eq 1 (by decide)]
    exact Nat.add_sub_of_le hl
  · have eq : (cutAt T k i l)[t+1]? = T[t]? := by
      rw [cutAt,List.getElem?_append_right (by omega),len,List.getElem?_drop,
        show i+1+(t+1-(i+2)) = t by omega]
    simp [turn,show ¬ t < i by omega,show t ≠ i by omega,massAt,weightAt,eq]


theorem turn_bounds (t q : Nat) (a : q ∈ turn i t) : q ≤ t+1 := by
  unfold turn at a
  split at a
  · simp at a; omega
  · split at a <;> simp at a <;> omega

theorem mass_sum (A : Table) (I J : Band) :
    massAt A (I ++ J) = massAt A I + massAt A J := by simp [massAt]

theorem cut_cost (k : Nat) (hi : i < T.length) (hl : l ≤ weightAt T i)
    (bounds : ∀ t ∈ I, t < T.length) :
    massAt (cutAt T k i l) (I.flatMap (turn i)) = massAt T I := by
  induction I with
  | nil => rfl
  | cons t I ih =>
    rw [List.flatMap_cons,mass_sum,cut_weight hi hl k t (bounds _ List.mem_cons_self),
      ih (fun j h => bounds _ (List.mem_cons_of_mem _ h))]
    rfl

theorem appended_cost {r : Row} (bounds : ∀ t ∈ I, t < T.length) :
    massAt (T ++ [r]) I = massAt T I := by
  unfold massAt
  congr 1
  exact List.map_congr_left (fun i h => by
    rw [weightAt,weightAt,List.getElem?_append_left (bounds i h)])

theorem right_budget (good : GoodExpand T k i j l d e) :
    (if i = j then d-l else d) ≤ weightAt (cutAt T k i l) (j+1) := by
  obtain ⟨⟨ij,js,_,ls,_,ds,_⟩,_⟩ := good
  have is' : i < T.length := by omega
  split
  · subst j
    have tr : (T.take i).length = i := by simp; omega
    have len : (T.take i ++ cutRow k l (T[i]?.getD (0,0,0))).length = i + 2 := by
      simp [tr,cutRow]
    have eq : weightAt (cutAt T k i l) (i+1) = weightAt T i - l := by
      rw [weightAt,cutAt,List.getElem?_append_left (by omega),List.getElem?_append_right
        (by omega),tr,Nat.add_sub_cancel_left]
      rfl
    omega
  · have c := cut_weight is' (Nat.le_of_lt ls) k j js
    have a : ¬j<i := by omega
    have b : j ≠ i := by omega
    simp only [turn,if_neg a,if_neg b,massAt,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at c
    omega

theorem spread_cost (good : GoodExpand T k i j l d e) (bounds : ∀ t ∈ I, t < T.length) :
    massAt (expand T k i j l d e) (spread i j I) = massAt T I := by
  have h := good.1
  have hi : i < T.length := Nat.lt_of_le_of_lt h.1 h.2.1
  have len := cut_length T k i l hi
  have hj : j+1 < (cutAt T k i l).length := by have := h.2.1; omega
  have bnd : ∀ t ∈ I.flatMap (turn i), t < (cutAt T k i l).length := by
    intro t ht
    obtain ⟨s,a,b⟩ := List.mem_flatMap.mp ht
    have := turn_bounds _ _ b
    have := bounds s a
    omega
  rw [expand,spread,appended_cost,cut_cost _ hj (right_budget good) bnd,
    cut_cost _ hi (Nat.le_of_lt h.2.2.2.1) bounds]
  intro t ht
  obtain ⟨s,a,b⟩ := List.mem_flatMap.mp ht
  have := turn_bounds _ _ b
  have := bnd s a
  rw [cut_length _ _ _ _ hj]
  omega

end Hobbs.MiddleGraph
