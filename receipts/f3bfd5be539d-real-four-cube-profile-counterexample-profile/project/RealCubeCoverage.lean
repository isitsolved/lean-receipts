import RealCubeResidues
import RealCubeExpansion

namespace RealCube
noncomputable section
open scoped Classical

abbrev Host := Finset (Point 4)
def cell (S : Host) (h : ℝ) (z : Fin 4 → ℝ) : Host := S.filter (fun x => residue 4 h x = z)

theorem outside_nonintegral {h k : ℝ} (nonint : ¬integralStep h k) (a : Point 4)
    (S : Host) (z : Fin 4 → ℝ) :
    ((vertices 4 k a) ∩ cell S h z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xv,xc⟩ := Finset.mem_inter.mp hx
  obtain ⟨yv,yc⟩ := Finset.mem_inter.mp hy
  exact residue_injective 4 nonint a xv yv
    ((Finset.mem_filter.mp xc).2.trans (Finset.mem_filter.mp yc).2.symm)

def coveringAnchor (A : Host) (h : ℝ) (x : Point 4) : Point 4 :=
  if hx : ∃ a ∈ A,x ∈ vertices 4 h a then Classical.choose hx else (0,0,0,0,())

theorem covering_spec {A : Host} {h : ℝ} {x} (hx : x ∈ expansion 4 h A) :
    coveringAnchor A h x ∈ A ∧ x ∈ vertices 4 h (coveringAnchor A h x) := by
  have ex := Finset.mem_biUnion.mp hx
  simp only [coveringAnchor,dif_pos ex]
  exact Classical.choose_spec ex

/-- Each covered point of a single large-spacing coset needs sixteen distinct
vertices of its own covering cube. -/
theorem packing_in_cell {h k : ℝ} (hh : 0<h) (hk : 2*h<k) (A T : Host) (z : Fin 4 → ℝ)
    (cov : T ⊆ expansion 4 h A) (same : ∀ x∈T,residue 4 k x=z) :
    16*T.card ≤ (expansion 4 h A).card := by
  let W (x : Point 4) := vertices 4 h (coveringAnchor A h x)
  have hd : (T : Set (Point 4)).PairwiseDisjoint W := by
    intro x hx y hy ne
    exact separated_cover_disjoint hh hk ne ((same x hx).trans (same y hy).symm)
      (covering_spec (cov hx)).2 (covering_spec (cov hy)).2
  have sub : T.biUnion W ⊆ expansion 4 h A := by
    intro p hp
    obtain ⟨x,hx,mem⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨coveringAnchor A h x,(covering_spec (cov hx)).1,mem⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion hd] at bound
  have paid : ∑ x∈T,(W x).card = 16*T.card := by
    calc
      _ = ∑ _x∈T,(16:ℕ) := Finset.sum_congr rfl (fun x _ => vertices_card 4 hh _)
      _ = _ := by simp [Nat.mul_comm]
  rw [paid] at bound
  exact bound

theorem large_cube_cost {h k : ℝ} (hh : 0<h) (hk : 2*h<k) (A : Host) (a : Point 4) :
    16*((expansion 4 h A) ∩ (vertices 4 k a)).card ≤ (expansion 4 h A).card := by
  apply packing_in_cell hh hk _ _ (residue 4 k a) Finset.inter_subset_left
  intro x hx
  apply residue_constant 4 (k := k) (h := k) _ (Finset.mem_inter.mp hx).2
  exact ⟨1,by rw [div_self (by linarith : k≠0)]; simp⟩

theorem large_cube_restriction {h k : ℝ} (hh : 0<h) (hk : 2*h<k)
    (A S : Host) (a : Point 4) (uh : expansion 4 h A ⊆ S) (big : vertices 4 k a ⊆ S)
    (hs : S.card ≤ 81) :
    (expansion 4 h A).card ≤ 69 ∧ 12 ≤ (vertices 4 k a \ expansion 4 h A).card := by
  have shared := large_cube_cost hh hk A a
  have unionBound := Finset.card_le_card (Finset.union_subset uh big)
  have add := Finset.card_union_add_card_inter (expansion 4 h A) (vertices 4 k a)
  have cv : (vertices 4 k a).card=16 := vertices_card 4 (by linarith) a
  have sd := Finset.card_sdiff_add_card_inter (vertices 4 k a) (expansion 4 h A)
  rw [Finset.inter_comm (vertices 4 k a)] at sd
  omega

end
end RealCube
