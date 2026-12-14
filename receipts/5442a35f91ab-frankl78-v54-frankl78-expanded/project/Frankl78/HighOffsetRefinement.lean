import Frankl78.TwoOffsetGeometry


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- An x-free coatom contained in X makes every escaped proper row have
exactly the same exterior-to-X part. -/
theorem coatom_escaped_projection_v8 {K0 : Family α} {M X C : Finset α}
    (hU : UC (insert M K0)) (hC : C∈MaxRows K0) (hCX : C⊆X) :
    ∀ T∈K0, T\X=∅ ∨ T\X=M\X := by
  classical
  intro T hT
  by_cases hTX : T⊆X
  · left
    ext b
    simp only [Finset.mem_sdiff,Finset.not_mem_empty,iff_false]
    exact fun h=>h.2 (hTX h.1)
  · right
    have hj : C∪T=M := join_maximal_top_v8 hU hC hT (fun h=>hTX (fun b hb=>hCX (h hb)))
    ext b
    simp only [Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨hj ▸ Finset.mem_union.mpr (Or.inr h.1),h.2⟩
    · intro h
      have hh : b∈C∪T := hj.symm ▸ h.1
      rcases Finset.mem_union.mp hh with hc | ht
      · exact False.elim (h.2 (hCX hc))
      · exact ⟨ht,h.2⟩

/-- If shared guard bits agree on unassigned rows, the exterior projection
injects those rows into at most two values. -/
theorem shared_guard_bad_bound_v8 {K K0 : Family α} {V X M : Finset α} {x : α} {L : ℕ}
    (hK0 : K0⊆K) (hx : ∀ T∈K0, x∉T)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hproj : ∀ T∈K0, T\X=∅ ∨ T\X=M\X) :
    (K0.filter (fun T=>¬ OneAssigned K ((V∩X).erase x) (L+1) T)).card≤2 := by
  classical
  let Z := K0.filter (fun T=>¬ OneAssigned K ((V∩X).erase x) (L+1) T)
  have hinj : Set.InjOn (fun T : Finset α=>T\X) (↑Z : Set (Finset α)) := by
    intro T hT U hU he
    have ht := Finset.mem_filter.mp hT
    have hu := Finset.mem_filter.mp hU
    apply hdet T (hK0 ht.1) U (hK0 hu.1)
    intro b hb
    by_cases hbx : b∈X
    · by_cases h : b=x
      · subst b; simp [hx T ht.1,hx U hu.1]
      · exact one_unassigned_agree ht.2 hu.2 (Finset.mem_erase.mpr ⟨h,Finset.mem_inter.mpr ⟨hb,hbx⟩⟩)
    · have hh : b∈T\X ↔ b∈U\X := by change T \ X = U \ X at he; rw [he]
      simpa [Finset.mem_sdiff,hbx] using hh
  have hsub : Z.image (fun T=>T\X)⊆({∅,M\X}:Family α) := by
    intro U hU
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hU
    rcases hproj T (Finset.mem_filter.mp hT).1 with h | h
    · simp [h]
    · simp [h]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have h2 : ({∅,M\X}:Family α).card≤2 := by
    simpa using Finset.card_insert_le (∅ : Finset α) ({M \ X}:Family α)
  exact le_trans hc h2

/-- No coatom contained in X: every bit of X occurring in K0 is already
represented in an escaped coatom. -/
theorem escaped_coatom_covers_v8 {K0 : Family α} {X : Finset α} {b : α}
    (hC : ∀ C∈MaxRows K0, ¬ C⊆X) (hb : 0<freq K0 b) :
    ∃ T∈K0, ¬ T⊆X ∧ b∈T := by
  classical
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<(column K0 b).card from hb)
  have ht := Finset.mem_filter.mp hT
  obtain ⟨C,hCM,hTC⟩ := maximal_above_v8 ht.1
  exact ⟨C,max_mem_v8 hCM,hC C hCM,hTC ht.2⟩

/-- Arithmetic behind the one-exception pool split: both reserve bounds
are sufficient at all three target offset-two parameter pairs. -/
theorem cp_offset_two_pool_size_v8 (d s L N0 u : ℕ)
    (h : (d=6 ∧ s=6) ∨ (d=7 ∧ (s=6 ∨ s=7)))
    (hL : L+4=s) (hN : N0+2=d+s) (hu : u≤2*(L+1)) :
    L+6≤N0 ∧ L+u+1≤N0 := by
  rcases h with h | h
  · rcases h with ⟨rfl,rfl⟩; omega
  · rcases h with ⟨rfl,h⟩
    rcases h with rfl | rfl <;> omega

/-- In the δ=3, s=7, d=7 branch, e≤2 and the small-budget support bound
force exactly four zero and nine positive projected physical rows. -/
theorem cp22_two_exception_boundary_v8 (e z v : ℕ)
    (he : e≤2) (hv : v≤9) (hz : z+v=13) (hp : z≤2^e) : e=2 ∧ z=4 ∧ v=9 := by
  interval_cases e <;> norm_num at hp <;> omega

/-- Two near-full rows and seven additional positive rows under budget 3
force at least five coordinates. This uses the sum of row ranks. -/
theorem nearfull_dimension_floor_v8 (p a b c : ℕ)
    (ha : p≤a+1) (hb : p≤b+1) (hc : 7≤c) (h : a+b+c≤3*p) : 5≤p := by omega

/-- In the two-near-full-row obstruction, at most three remaining rows
can be positive on their common coordinates. The residual exterior
incidence count then forces the distinct-coatom equality case.
The q=1 support lemma and the incidence identities are separate inputs. -/
theorem nearfull_residual_counts_v8 (u v c : ℕ)
    (hu : u≤3) (hv : v≤c) (hc : c≤4) (hs : u+v=7) : u=3 ∧ v=4 ∧ c=4 := by omega

/-- Once the exterior incidence budget is exhausted by four distinct
physical singleton rows, the pair of different singleton masks cannot
have a valid join among those rows or the crown on p≥5 coordinates. -/
theorem singleton_pair_missing_join_v8 {P : Family α} {V : Finset α} {a b : α}
    (hne : a≠b) (ha : ({a}:Finset α)∈P) (hb : ({b}:Finset α)∈P)
    (hP : ∀ T∈P, T.card≤1 ∨ (T.card+1≥V.card ∧ ¬(a∈T ∧ b∈T)) ∨ (a∉T ∧ b∉T))
    (hp : 5≤V.card) : ¬ UC (P ∪ (V.powerset.filter (fun T=>V.card≤T.card+1))) := by
  classical
  intro hU
  have hJ := hU {a} (Finset.mem_union.mpr (Or.inl ha)) {b} (Finset.mem_union.mpr (Or.inl hb))
  have hj : ({a}:Finset α)∪{b} = {a,b} := by ext t; simp
  rw [hj] at hJ
  have hcard : ({a,b}:Finset α).card=2 := by simp [hne]
  rcases Finset.mem_union.mp hJ with h | h
  · rcases hP {a,b} h with h | h | h
    · omega
    · exact h.2 ⟨by simp,by simp⟩
    · exact h.1 (by simp)
  · have h := (Finset.mem_filter.mp h).2
    omega

#print axioms coatom_escaped_projection_v8
#print axioms shared_guard_bad_bound_v8
#print axioms cp22_two_exception_boundary_v8
end Frankl78
