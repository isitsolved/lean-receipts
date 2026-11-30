import RealCubeRich

namespace RealCube
noncomputable section
open scoped Classical

theorem distinct_meet {c e : Cube} (p : 0<c.2) (q : 0<e.2) (ne : c≠e) :
    (corners c ∩ corners e).card ≤ 8 := by
  by_cases eq : c.2=e.2
  · have bases : c.1≠e.1 := fun b => ne (Prod.ext b eq)
    simpa only [corners,← eq,weight] using weight_eight p bases
  · exact (unequal_inter_card 4 p q eq c.1 e.1).trans (by decide)

theorem five_same_cost {S : Host} {D : Finset Cube} (sup : supported S D) (dc : D.card=5)
    {k : ℝ} (hk : 0<k) (all : ∀ c∈D,c.2=k) :
    44≤(D.biUnion corners).card := by
  have g : sideGroup D k=D := Finset.filter_true_of_mem all
  have bc : (bases D k).card=5 := by rw [bases_card,g,dc]
  have eq : expansion 4 k (bases D k) ⊆ D.biUnion corners := by
    apply anchor_expansion_inside (C:=D)
    intro c hc; exact ⟨(sup c hc).1,fun x hx => Finset.mem_biUnion.mpr ⟨c,hc,hx⟩⟩
  have cost := (fixed_scale_bound 4 (by decide) hk (bases D k) (by omega)).trans (Finset.card_le_card eq)
  rw [bc] at cost
  exact cost

def noninteger (C : Finset Cube) (h : ℝ) := C.filter (fun c => ¬ integralStep h c.2)

theorem noninteger_at_most_four {S : Host} {C : Finset Cube} (sup : supported S C)
    (hs : S.card≤81) {h : ℝ} {z : Fin 4 → ℝ} (rich : 48≤(cell S h z).card) :
    (noninteger C h).card≤4 := by
  let R := cell S h z
  let V := S \ R
  have rv : R⊆S := Finset.filter_subset _ _
  have vsize : V.card≤33 := by
    change (S \ R).card≤33
    rw [Finset.card_sdiff_of_subset rv]
    change 48≤R.card at rich
    omega
  by_contra! many
  obtain ⟨D,sub,dc⟩ := Finset.exists_subset_card_eq many
  have mem (c) (hc : c∈D) : c∈C := (Finset.mem_filter.mp (sub hc)).1
  have supD : supported S D := fun c hc => sup c (mem c hc)
  have few (c) (hc : c∈D) : (corners c ∩ R).card ≤ 1 :=
    outside_nonintegral (Finset.mem_filter.mp (sub hc)).2 c.1 S z
  have outside (c) (hc : c∈D) : 15≤(corners c \ R).card := by
    have sd := Finset.card_sdiff_add_card_inter (corners c) R
    have count : (corners c).card=16 := vertices_card 4 (supD c hc).1 c.1
    have ub := few c hc
    omega
  rcases (Finset.card_pos.mp (show 0<D.card by omega)) with ⟨x,hx⟩
  by_cases uniform : ∀ y∈D,y.2=x.2
  · have cost := five_same_cost supD dc (supD x hx).1 uniform
    let W := D.biUnion corners
    have incl : W ∩ R ⊆ D.biUnion (fun c => corners c ∩ R) := by
      intro p hp
      obtain ⟨inW,inR⟩ := Finset.mem_inter.mp hp
      obtain ⟨c,hc,v⟩ := Finset.mem_biUnion.mp inW
      exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_inter.mpr ⟨v,inR⟩⟩
    have bound := (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum few))
    simp only [Finset.sum_const,nsmul_eq_mul,dc] at bound
    change (W ∩ R).card≤5 at bound
    have out : W \ R ⊆ V := by
      apply Finset.sdiff_subset_sdiff _ (by rfl)
      intro p hp
      obtain ⟨c,hc,v⟩ := Finset.mem_biUnion.mp hp
      exact (supD c hc).2 v
    have bill := Finset.card_le_card out
    have sd := Finset.card_sdiff_add_card_inter W R
    change 44≤W.card at cost
    omega
  · push_neg at uniform
    obtain ⟨y,hy,diff⟩ := uniform
    obtain ⟨w,hw⟩ : (D \ {x,y}).Nonempty := by
      apply Finset.card_pos.mp
      have bnd : ({x,y} : Finset Cube).card≤2 := Finset.card_insert_le _ _ |>.trans (by simp)
      have low := Finset.le_card_sdiff ({x,y} : Finset Cube) D
      omega
    obtain ⟨hw,ne⟩ := Finset.mem_sdiff.mp hw
    have nx : w≠x := fun e => ne (by simp [e])
    have ny : w≠y := fun e => ne (by simp [e])
    let P (c : Cube) := corners c \ R
    have ins (c) (hc : c∈D) : P c⊆V := Finset.sdiff_subset_sdiff (supD c hc).2 (by rfl)
    have agg := outside_triple_cost V _ _ _ (ins w hw) (ins x hx) (ins y hy)
    have we (c e : Cube) (hc : c∈D) (he : e∈D) (ne : c≠e) : (P c ∩ P e).card≤8 :=
      (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans
      (distinct_meet (supD c hc).1 (supD e he).1 ne)
    have cross (c e : Cube) (hc : c∈D) (he : e∈D) (ne : c.2≠e.2) : (P c ∩ P e).card≤1 :=
      outside_meet (U:=R) (supD c hc).1 (supD e he).1 ne
    have xy := cross x y hx hy diff.symm
    have sizes (c) (hc : c∈D) : 15≤(P c).card := outside c hc
    have pw := sizes w hw; have px := sizes x hx; have py := sizes y hy
    by_cases eq : w.2=x.2
    · have a := we w x hw hx nx
      have b := cross w y hw hy (by simpa [eq] using diff.symm)
      omega
    · have a := cross w x hw hx eq
      have b := we w y hw hy ny
      omega

end
end RealCube
