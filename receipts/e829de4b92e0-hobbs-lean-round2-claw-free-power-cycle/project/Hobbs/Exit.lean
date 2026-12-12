
import Hobbs.Middle

/-! Section F: a middle cycle which meets a marked cycle has exactly one
departure to the outside, with a well-defined first return. -/
open SimpleGraph
namespace Hobbs.Ring
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ}
variable {n m : ℕ} {i j o : Fin n} {a b : Fin m} {Y : Ring G n} {D : Ring G m}

def Departure (Y : Ring G n) (D : Ring G m) (i : Fin n) : Prop :=
  Y.v i ∈ D.vertices ∧ Y.v (nxt i) ∉ D.vertices

/-- First return along Y, using the bound on the degree at the departure vertex. -/
theorem Departure.first_return [Fintype V] [DecidableRel G.Adj]
    (sub : ∀ x, G.degree x ≤ 3) (e : Y.Departure D i) :
    ∃ j a b, Excursion D a b (Y.path i j) := by
  classical
  obtain ⟨⟨a, first⟩, next⟩ := e
  have prev := return_vertex sub first.symm next
  let R := Finset.univ.filter (fun s => s ≠ i ∧ Y.v s ∈ D.vertices)
  have nonempty : R.Nonempty := by
    refine ⟨prv i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, prev⟩⟩
    exact fun eq => (Y.back i).ne (congrArg Y.v eq.symm)
  obtain ⟨j, hj, min⟩ := Finset.exists_min_image R (gap i) nonempty
  obtain ⟨_, ne, b, last⟩ := Finset.mem_filter.mp hj
  have long := gap_at_least_two ne.symm (show j ≠ nxt i from
    fun eq => next ⟨b, last.trans (congrArg Y.v eq)⟩)
  refine ⟨j,a,b,?_,long,?_,?_,?_⟩
  · intro eq
    exact ne (Y.inj (last.symm.trans ((congrArg D.v eq.symm).trans first)))
  · simpa [Chain.start] using first.symm
  · simpa [Chain.finish] using last.symm
  · intro s hs hl hd
    have neq : seg i j s ≠ i := by
      intro h
      have := gap_seg i j s
      rw [h, gap_self] at this
      omega
    have le := min (seg i j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neq, hd⟩)
    rw [gap_seg] at le
    omega

theorem Excursion.before {k : Fin n} (e : Excursion D a b (Y.path i j))
    (ne : i ≠ k) (h : Y.v k ∈ D.vertices) : gap i j ≤ gap i k := by
  by_contra! lt
  let s : Fin (gap i j + 1) := ⟨gap i k, by omega⟩
  have eq : seg i j s = k := gap_injective i (by rw [gap_seg])
  apply e.away s (gap_pos ne) lt
  change Y.v (seg i j s) ∈ _
  rw [eq]
  exact h

theorem Excursion.unique_return {k : Fin n} {a' b' : Fin m}
    (e : Excursion D a b (Y.path i j))
    (f : Excursion D a' b' (Y.path i k)) : j = k := by
  have hj : Y.v j ∈ D.vertices :=
    ⟨b, by simpa [Chain.finish] using e.last.symm⟩
  have hk : Y.v k ∈ D.vertices :=
    ⟨b', by simpa [Chain.finish] using f.last.symm⟩
  have ij : i ≠ j := by
    intro h
    have := e.long
    rw [h, gap_self] at this
    omega
  have ik : i ≠ k := by
    intro h
    have := f.long
    rw [h, gap_self] at this
    omega
  exact gap_injective i (le_antisymm (e.before ik hk) (f.before ij hj))

section
variable [Fintype V] [DecidableRel G.Adj] (sub : ∀ x, G.degree x ≤ 3)
variable (hw : Weights w) (ha : Avoids G w)
include sub hw ha

theorem Departure.far (hd : D.mass w ≤ 16) (e : Y.Departure D i)
    (ne : i ≠ o) (ho : Y.v o ∈ D.vertices) : 13 ≤ Y.arc w i o := by
  obtain ⟨j,a,b,f⟩ := e.first_return sub
  have lo := (f.lower hw ha hd).1
  rw [path_cost] at lo
  have eq := Y.arc_concat w (f.before ne ho)
  omega

theorem Departure.unique (hd : D.mass w ≤ 16) (hy : Y.mass w ≤ 20)
    (e : Y.Departure D i) (f : Y.Departure D j) : i = j := by
  by_contra ne
  have := e.far sub hw ha hd ne f.1
  have := f.far sub hw ha hd (Ne.symm ne) e.1
  have := Y.arc_add w ne
  omega

theorem middle_departure (hd : D.mass w ≤ 16) (lo : 17 ≤ Y.mass w) (hy : Y.mass w ≤ 20)
    (meet : (Y.vertices ∩ D.vertices).Nonempty) :
    ∃! i, Y.Departure D i := by
  obtain ⟨_, ⟨i,rfl⟩, h⟩ := meet
  have exists_dep : ∃ t, Y.Departure D t := by
    by_contra! none
    have step : ∀ t, Y.v t ∈ D.vertices → Y.v (nxt t) ∈ D.vertices := by
      intro t ht
      by_contra g
      exact none t ⟨ht,g⟩
    have subset : Y.vertices ⊆ D.vertices := by
      rintro x ⟨s,rfl⟩
      exact cyclic_induction (fun t => Y.v t ∈ D.vertices) h step s
    have count := Nat.card_le_card_of_injective (Set.inclusion subset) (Set.inclusion_injective _)
    change Nat.card Y.vertices ≤ Nat.card D.vertices at count
    rw [vertex_count, vertex_count] at count
    have := short_cases hw ha D hd
    have := (Y.mass_bounds w hw).2
    omega
  obtain ⟨j,e⟩ := exists_dep
  exact ⟨j,e,fun _ f => f.unique sub hw ha hd hy e⟩

theorem middle_port_table (hd : D.mass w ≤ 16) (lo : 17 ≤ Y.mass w) (hy : Y.mass w ≤ 20)
    (meet : (Y.vertices ∩ D.vertices).Nonempty) :
    ∃ i j a b, Y.Departure D i ∧ Excursion D a b (Y.path i j) ∧
      let s := min (D.arc w a b) (D.arc w b a)
      let r := Y.arc w i j
      (D.mass w = 9 ∧ s = 3 ∧ r = 14) ∨
      (D.mass w = 9 ∧ s = 4 ∧ 13 ≤ r ∧ r ≤ 15) ∨
      (D.mass w = 10 ∧ s = 4 ∧ 13 ≤ r ∧ r ≤ 14) := by
  obtain ⟨i,e,_⟩ := middle_departure sub hw ha hd lo hy meet
  obtain ⟨j,a,b,f⟩ := e.first_return sub
  have ne : i ≠ j := by
    intro h
    have := f.long
    rw [h,gap_self] at this
    omega
  have := Y.arc_add w ne
  have h := f.table sub hw ha hd (by rw [path_cost]; omega)
  rw [path_cost] at h
  exact ⟨i,j,a,b,e,f,h⟩
end
end Hobbs.Ring

