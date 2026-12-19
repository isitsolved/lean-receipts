import N18.Triple.Cut

/-!
# Six cut vectors suffice

The finite cut needs only a linear objective in the three coordinates.
Fill the coordinates in order of decreasing coefficient. Two prefix
inequalities and equality of the total prove optimality.
-/
namespace N18.Triple
noncomputable section
set_option maxHeartbeats 1000000

abbrev Order := Fin 6

def seq (o : Order) : Idx → Idx :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] o

def place {α : Type} (o : Order) (x y z : α) (i : Idx) : α :=
  if i = seq o 0 then x else if i = seq o 1 then y else z

theorem distinct_seq (o : Order) :
    seq o 1 ≠ seq o 0 ∧ seq o 2 ≠ seq o 0 ∧ seq o 2 ≠ seq o 1 := by
  exact (by decide +kernel : ∀ t, seq t 1 ≠ seq t 0 ∧ seq t 2 ≠ seq t 0 ∧ seq t 2 ≠ seq t 1) o

theorem seq_total (o : Order) (v : R3) :
    mass v = v (seq o 0) + v (seq o 1) + v (seq o 2) := by
  have e : mass v = v 0 + v 1 + v 2 := by
    simp only [mass,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact (add_assoc _ _ _).symm
  rw [e]
  fin_cases o <;> simp [seq] <;> ring

theorem seq_dot (o : Order) (v t : R3) :
    v ⬝ᵥ t = v (seq o 0)*t (seq o 0) + v (seq o 1)*t (seq o 1) +
      v (seq o 2)*t (seq o 2) :=
  seq_total o (fun i => v i*t i)

theorem sorted (t : R3) :
    ∃ o, t (seq o 2) ≤ t (seq o 1) ∧ t (seq o 1) ≤ t (seq o 0) := by
  rcases le_total (t 1) (t 0) with h|h
  · rcases le_total (t 2) (t 1) with h'|h'
    · exact ⟨0,h',h⟩
    rcases le_total (t 2) (t 0) with h''|h''
    · exact ⟨1,h',h''⟩
    · exact ⟨4,h,h''⟩
  · rcases le_total (t 2) (t 0) with h'|h'
    · exact ⟨2,h',h⟩
    rcases le_total (t 2) (t 1) with h''|h''
    · exact ⟨3,h',h''⟩
    · exact ⟨5,h,h''⟩

def corner (o : Order) (a : ℝ) : R3 :=
  let x := W (seq o 0)
  let y := W (seq o 1)
  place o (min x a) (min y (max (a-x) 0)) (max (a-(x+y)) 0)

theorem fill_head {x y z X Y : ℝ} (hx : 0 ≤ x ∧ x ≤ X)
    (hy : 0 ≤ y ∧ y ≤ Y) (hz : 0 ≤ z) :
    x ≤ min X (x+y+z) ∧
    max ((x+y+z)-(X+Y)) 0 ≤ z ∧
    min X (x+y+z) + min Y (max ((x+y+z)-X) 0) + max ((x+y+z)-(X+Y)) 0 = x+y+z := by
  refine ⟨le_min hx.2 (by linarith),max_le (by linarith) hz,?_⟩
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem greedy {v : R3} (hv : Box v) (t : R3) :
    ∃ o, v ⬝ᵥ t ≤ corner o (mass v) ⬝ᵥ t := by
  obtain ⟨o,h₁,h₂⟩ := sorted t
  refine ⟨o,?_⟩
  let i := seq o 0
  let j := seq o 1
  let k := seq o 2
  let w := corner o (mass v)
  have h : v i ≤ w i ∧ w k ≤ v k ∧ w i+w j+w k = v i+v j+v k := by
    unfold w corner i j k
    simp only [place,if_true,(distinct_seq o).1,(distinct_seq o).2.1,
      (distinct_seq o).2.2,if_false,seq_total o v]
    exact fill_head (hv i) (hv j) (hv k).1
  rw [seq_dot o,seq_dot o]
  change v i*t i+v j*t j+v k*t k ≤ w i*t i+w j*t j+w k*t k
  linarith only [congrArg (· * t j) h.2.2,
    mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h₁)]

theorem supports_of_corners {v b : R3} (hv : Box v) {P : R3 → R3 → Prop}
    (h : ∀ o, P (corner o (mass v)) b) : Supports v P := by
  intro t
  obtain ⟨o,ho⟩ := greedy hv (t-b)
  exact ⟨_,b,ho,h o⟩

#print axioms supports_of_corners
end
end N18.Triple
