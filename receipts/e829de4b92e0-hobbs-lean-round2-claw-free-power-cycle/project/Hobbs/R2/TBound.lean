import Hobbs.R2.TReach
import HobbsExact.Templates

namespace Hobbs.MiddleGraph
variable {D : Pattern} {T : Table} {i j r : Nat} {I A : List Nat}

def unitCost (T : Table) (i : Nat) := (weightAt T i + 1)/2

theorem double (T : Table) (I : List Nat) : massAt T I ≤ 2*lowerAt T I := by
  induction I with
  | nil => simp [massAt,lowerAt]
  | cons i I ih =>
    simp only [massAt,lowerAt,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem units_total (fit : Fits D T) : lowerEdges T = lowerAt T (List.range D.rows.length) := by
  rw [← fit.shape,erase_length]
  unfold lowerAt lowerEdges
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i a _
    have h : i < T.length := by simpa using a
    simp [weightAt,List.getElem?_eq_getElem h]

theorem unit_pos (fit : Fits D T) (i : Nat) (lt : i < D.rows.length) : 1 ≤ unitCost T i := by
  rw [← fit.shape,erase_length] at lt
  have h := fit.positive i lt
  unfold unitCost
  omega

def targetMin (D : Pattern) (I : Band) : Nat := if I ∈ D.small then 9 else 17

def Known (D : Pattern) := ∀ c ∈ D.family, Cycle D.rows c

theorem target_ok (fit : Fits D T) (chk : Known D) (I : Band) (i : Nat)
    (idx : D.family[i]? = some I) : targetMin D I ≤ lowerAt T I := by
  have m := List.mem_of_getElem? idx
  have cyc := chk I m
  rw [← fit.shape,erase_cycle] at cyc
  have h := fit.valid I cyc
  have z := double T I
  unfold targetMin
  simp only [fit.classify I m]
  unfold admissible at h
  split <;> omega

def boundsMarks (D : Pattern) (L : Band) : Bool :=
  (List.range D.rows.length).all fun i => L.contains i || D.family.any fun c =>
    D.small.contains c && !c.contains i && c.any fun j =>
      fromAt D.rows i == fromAt D.rows j || fromAt D.rows i == toAt D.rows j ||
      toAt D.rows i == fromAt D.rows j || toAt D.rows i == toAt D.rows j

theorem marks_ok (fit : Fits D T) (chk : Known D) (L : Band) (v : boundsMarks D L = true)
    (nd : A.Nodup) (mark : ∀ i ∈ A, Eligible T i) : A.length ≤ L.length := by
  apply nd.length_le_of_subset
  intro i hi
  obtain ⟨b,_,h⟩ := mark _ hi
  have u : i < D.rows.length := by rw [← fit.shape,erase_length]; exact b
  have q := List.all_eq_true.mp v i (List.mem_range.mpr u)
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    List.contains_iff_mem,beq_iff_eq] at q
  rcases q with a|⟨c,m,⟨l,s⟩,j,mj,meet⟩
  · exact a
  · have cyc := chk c m
    have t : Meets D.rows i j := by unfold Meets; omega
    rw [← fit.shape,erase_cycle] at cyc
    rw [← fit.shape,erase_meets] at t
    have e := h c cyc ((fit.classify c m).mp l) ⟨j,mj,t⟩
    have bad := List.contains_iff_mem.mpr e
    simp_all

def Safe (D : Pattern) (r : Nat) : Prop :=
  ∀ {T A}, Fits D T → List.Nodup A → (∀ i ∈ A, Eligible T i) →
    17*r + 6*A.length + 3*r ≤ 3*(lowerEdges T+1)

end Hobbs.MiddleGraph
