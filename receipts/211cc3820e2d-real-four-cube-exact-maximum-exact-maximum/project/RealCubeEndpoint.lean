import RealCubeCellBounds

namespace RealCube
noncomputable section
open scoped Classical

theorem integral_three_ways {h k : ℝ} (hh : 0<h) (hk : 0<k) (step : integralStep h k) :
    k=h ∨ k=2*h ∨ 2*h<k := by
  obtain ⟨n,hn⟩ := step
  rw [div_eq_iff hh.ne'] at hn
  have pn : 0<n := by
    have : 0<(n:ℝ) := (mul_pos_iff_of_pos_right hh).mp (hn ▸ hk)
    exact_mod_cast this
  rcases (show n=1 ∨ n=2 ∨ 2<n by omega) with e|e|e
  · left; simpa [e] using hn
  · right; left; simpa [e] using hn
  · right; right; rw [hn]; exact mul_lt_mul_of_pos_right (by exact_mod_cast e) hh

theorem nonintegral_cases {S : Host} {C : Finset Cube} (sup : supported S C) (hs : S.card≤81)
    (hc : C.card=18) {h : ℝ} (hh : 0<h) (lo : 7≤(sideGroup C h).card)
    {e : Cube} (he : e∈C) (step : ¬integralStep h e.2) : False := by
  have hi := counterexample_side_cap sup hs hc hh
  have occupied : 16≤(S.image (residue 4 h)).card := by
    have bound := Finset.card_le_card (Finset.image_subset_image (f:=residue 4 h) (sup e he).2)
    rwa [residue_vertex_count 4 (sup e he).1 step e.1] at bound
  obtain ⟨z,many⟩ := rich_cell hh (anchor_expansion_inside sup h) hs (by rwa [bases_card]) occupied
  let R := cell S h z
  let I := C.filter (fun c => integralStep h c.2 ∧ residue 4 h c.1 = z)
  let O := outsideIntegral C h z
  let N := noninteger C h
  have inner : supported R I := by
    intro c hc'
    obtain ⟨cm,step,eq⟩ := Finset.mem_filter.mp hc'
    exact ⟨(sup c cm).1,by simpa only [R,← eq] using corners_cell step (sup c cm).2⟩
  have same : integralStep h h := ⟨1,by simp [div_self hh.ne']⟩
  have basesEq : bases I h = cell (bases C h) h z := by
    ext a
    constructor
    · intro ha
      obtain ⟨c,hc',eq⟩ := Finset.mem_image.mp ha
      obtain ⟨ci,cs⟩ := Finset.mem_filter.mp hc'
      obtain ⟨cm,_,cz⟩ := Finset.mem_filter.mp ci
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨cm,cs⟩,eq⟩,eq ▸ cz⟩
    · intro ha
      obtain ⟨ac,az⟩ := Finset.mem_filter.mp ha
      obtain ⟨c,hc',eq⟩ := Finset.mem_image.mp ac
      obtain ⟨cm,cs⟩ := Finset.mem_filter.mp hc'
      refine Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨cm,?_,?_⟩,cs⟩,eq⟩
      · rwa [cs]
      · simpa only [eq] using az
  let m := (sideGroup I h).card
  have iSub : I⊆C := Finset.filter_subset _ _
  have countSub (k : ℝ) : (sideGroup I k).card≤(sideGroup C k).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ iSub)
  have lb : 6≤ m := by change 6≤(sideGroup I h).card; rw [← bases_card,basesEq];exact many
  have ub : m≤10 := (countSub h).trans hi
  have rsize : R.card≤66 := by
    have cost := cells_plus_remaining (h:=h) {z} occupied
    simp at cost; change (cell S h z).card≤66; omega
  let A := bases I h
  have ac : A.card=m := bases_card _ _
  have cov : expansion 4 h A ⊆ R := anchor_expansion_inside inner h
  obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq (s:=A) (n:=6) (by omega)
  have mono : expansion 4 h B ⊆ expansion 4 h A := by
    intro x hx
    obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨a,bs ha,v⟩
  have price48 := (fixed_scale_bound 4 (by decide) hh B (by omega)).trans (Finset.card_le_card mono)
  rw [bc] at price48
  change 48 ≤ (expansion 4 h A).card at price48
  have richR := price48.trans (Finset.card_le_card cov)
  have oc : O.card≤1 := outside_integral_unique sup hs richR occupied
  have nc : N.card≤4 := noninteger_at_most_four sup hs richR
  let G := I.filter (fun c => 2*h<c.2)
  have gs : supported R G := fun c hm => inner c (Finset.mem_filter.mp hm).1
  have gc : G.card≤1 := few_large_inside gs rsize hh cov price48 (fun _ hm => (Finset.mem_filter.mp hm).2)
  have coverage : I ⊆ (sideGroup I h ∪ sideGroup I (2*h)) ∪ G := by
    intro c ci
    obtain ⟨cm,step,_⟩ := Finset.mem_filter.mp ci
    rcases integral_three_ways hh (sup c cm).1 step with e|e|e
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ci,e⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ci,e⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ci,e⟩)
  have bound3 {X Y Z W : Finset Cube} (sub : X⊆(Y∪Z)∪W) : X.card≤Y.card+Z.card+W.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have bins : I.card ≤ m+(sideGroup I (2*h)).card+G.card := bound3 coverage
  have whole : C⊆(I ∪ O) ∪ N := by
    intro c cm
    by_cases it : integralStep h c.2
    · by_cases cz : residue 4 h c.1 = z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨cm,it,cz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨cm,it,cz⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨cm,it⟩)
  have all := bound3 whole
  by_cases many : 7≤ m
  · have db := few_doubles_inside hh rsize cov (anchor_expansion_inside inner (2*h)) (by omega : 7≤A.card)
    rw [bases_card] at db
    omega
  · have db := (countSub (2*h)).trans (bounded_doubles sup hs hh lo hi)
    omega

/-- The unrestricted upper bound for the 81-point four-cube endpoint. -/
theorem at_most_seventeen : endpoint := by
  intro S C hs sup
  by_contra! neg
  obtain ⟨D,sub,dc⟩ := Finset.exists_subset_card_eq (s:=C) (n:=18) (by omega)
  have sd : supported S D := fun c hc => sup c (sub hc)
  obtain ⟨h,hm,lo⟩ := dominant_side sd dc hs
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp hm
  have hh : 0<h := eq ▸ (sd c hc).1
  by_cases all : ∀ e∈D,integralStep h e.2
  · exact integral_cases sd hs dc hh lo all
  · push_neg at all
    obtain ⟨e,he,step⟩ := all
    exact nonintegral_cases sd hs dc hh lo he step

#print axioms at_most_seventeen
end
end RealCube
