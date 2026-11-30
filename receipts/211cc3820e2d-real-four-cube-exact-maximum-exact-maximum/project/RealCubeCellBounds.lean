import RealCubeNonintegral
import RealCubeIntegral

namespace RealCube
noncomputable section
open scoped Classical

def outsideIntegral (C : Finset Cube) (h : ℝ) (z : Fin 4 → ℝ) :=
  C.filter (fun c => integralStep h c.2 ∧ residue 4 h c.1≠z)

theorem corners_cell {S : Host} {h : ℝ} {c : Cube} (step : integralStep h c.2)
    (cov : corners c⊆S) : corners c ⊆ cell S h (residue 4 h c.1) :=
  fun _ hx => Finset.mem_filter.mpr ⟨cov hx,residue_constant 4 step hx⟩

theorem outside_integral_unique {S : Host} {C : Finset Cube} (sup : supported S C)
    (hs : S.card≤81) {h : ℝ} {z : Fin 4 → ℝ} (rich : 48≤(cell S h z).card)
    (occupied : 16≤(S.image (residue 4 h)).card) : (outsideIntegral C h z).card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc e he
  obtain ⟨cm,cs,cz⟩ := Finset.mem_filter.mp hc
  obtain ⟨em,es,ez⟩ := Finset.mem_filter.mp he
  let v := residue 4 h c.1
  let w := residue 4 h e.1
  have inc := corners_cell cs (sup c cm).2
  have ine := corners_cell es (sup e em).2
  have cc : (corners c).card=16 := vertices_card 4 (sup c cm).1 c.1
  have ec : (corners e).card=16 := vertices_card 4 (sup e em).1 e.1
  have zv : z≠v := cz.symm
  have zw : z≠w := ez.symm
  by_contra diff
  by_cases eq : v=w
  · have same : corners e⊆cell S h v := eq ▸ ine
    have cost := outside_pair_cost _ _ _ inc same
    have meet := distinct_meet (sup c cm).1 (sup e em).1 diff
    have two := cells_plus_remaining (h:=h) {z,v} occupied
    simp [zv] at two
    rw [cc,ec] at cost
    change 32 ≤ (cell S h v).card + (corners c ∩ corners e).card at cost
    omega
  · have three := cells_plus_remaining (h:=h) {z,v,w} occupied
    simp [zv,zw,eq] at three
    have cv : 16 ≤ (cell S h v).card := cc ▸ Finset.card_le_card inc
    have cw : 16 ≤ (cell S h w).card := ec ▸ Finset.card_le_card ine
    omega

theorem few_large_inside {R A : Host} {D : Finset Cube} (sup : supported R D)
    (size : R.card≤66) {h : ℝ} (hh : 0<h) (cov : expansion 4 h A ⊆ R)
    (rich : 48≤(expansion 4 h A).card) (all : ∀ c∈D,2*h<c.2) : D.card≤1 := by
  apply Finset.card_le_one.mpr
  intro c hc e he
  by_contra diff
  let U := expansion 4 h A
  let V := R \ U
  have vsize : V.card≤18 := by
    change (R \ expansion 4 h A).card≤18
    rw [Finset.card_sdiff_of_subset cov]
    omega
  by_cases eq : c.2=e.2
  · let B : Host := {c.1,e.1}
    have ne : c.1≠e.1 := fun b => diff (Prod.ext b eq)
    have bc : B.card=2 := by simp [B,ne]
    have inc : expansion 4 c.2 B ⊆ R := by
      intro p hp
      obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp hp
      rcases Finset.mem_insert.mp ha with aeq|aeq
      · exact (sup c hc).2 (aeq ▸ v)
      · have eqa := Finset.mem_singleton.mp aeq
        exact (sup e he).2 (by simpa only [eqa,eq] using v)
    have cost := outside_large_group R A B hh (all c hc) cov inc (by omega) (by omega) (by omega)
    rw [bc] at cost
    change 24≤V.card+4 at cost
    omega
  · have outside (x) (hx : x∈D) : 12≤(corners x \ U).card :=
      (large_cube_restriction hh (all x hx) A R x.1 cov (sup x hx).2 (by omega)).2
    have incl (x) (hx : x∈D) : corners x \ U ⊆ V := Finset.sdiff_subset_sdiff (sup x hx).2 (by rfl)
    have cost := outside_pair_cost V _ _ (incl c hc) (incl e he)
    have a := outside c hc; have b := outside e he
    have meet := outside_meet (U:=U) (sup c hc).1 (sup e he).1 eq
    omega

theorem few_doubles_inside {R A B : Host} {h : ℝ} (hh : 0<h) (size : R.card≤66)
    (cov : expansion 4 h A⊆R) (db : expansion 4 (2*h) B⊆R) (rich : 7≤A.card) : B.card≤1 := by
  by_contra! neg
  obtain ⟨D,dsub,dc⟩ := Finset.exists_subset_card_eq (s:=B) (n:=2) neg
  obtain ⟨E,esub,ec⟩ := Finset.exists_subset_card_eq rich
  have monotone {X Y : Host} {k : ℝ} (sub : X⊆Y) : expansion 4 k X ⊆ expansion 4 k Y := by
    intro p hp
    obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨a,sub ha,v⟩
  have pay := parity_budget R E D hh ((monotone esub).trans cov) ((monotone dsub).trans db)
    (by omega) (by omega) (by omega) (by omega)
  rw [ec,dc] at pay
  change 67≤R.card at pay
  omega

end
end RealCube
