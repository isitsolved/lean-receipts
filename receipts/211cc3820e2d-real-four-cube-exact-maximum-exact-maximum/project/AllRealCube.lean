import RealCubeSixteen
import RealCubeDominant

namespace RealCube
noncomputable section
open scoped Classical

private theorem anchor_mem (d : ℕ) (h : ℝ) (a : Point d) : a ∈ vertices d h a := by
  induction d with
  | zero => simp [vertices]
  | succ d ih => exact Finset.mem_product.mpr ⟨by simp,ih _⟩

/-- A nonintegral side forces sixteen distinct residue classes, which are
paid for in addition to the fixed-scale cost minus one. -/
theorem nonintegral_budget {S A : Host} {h k : ℝ} (hh : 0<h) (hk : 0<k)
    (step : ¬integralStep h k) (a : Point 4) (cov : expansion 4 h A ⊆ S)
    (other : vertices 4 k a ⊆ S) (many : 0<A.card) (few : A.card≤16) :
    15 + price 4 A.card ≤ S.card := by
  let Z := S.image (residue 4 h)
  let n (z : Fin 4 → ℝ) := (cell A h z).card
  have self : integralStep h h := ⟨1,by simp [div_self hh.ne']⟩
  have anchors : A ⊆ S := fun x hx => cov (Finset.mem_biUnion.mpr ⟨x,hx,anchor_mem 4 h x⟩)
  have sumN : ∑ z∈Z,n z = A.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=residue 4 h)
      (fun x hx => Finset.mem_image_of_mem _ (anchors hx))).symm
  have sumS : ∑ z∈Z,(cell S h z).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=residue 4 h)
      (fun x hx => Finset.mem_image_of_mem _ hx)).symm
  have count : 16 ≤ Z.card := by
    have sub := Finset.card_le_card (Finset.image_subset_image (f:=residue 4 h) other)
    rwa [residue_vertex_count 4 hk step a] at sub
  have localBound (z) (hz : z∈Z) : 1 + fee 2 (n z) ≤ (cell S h z).card := by
    have live : 0 < (cell S h z).card := by
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hz
      exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,eq⟩⟩
    by_cases empty : n z=0
    · simpa only [empty,fee,if_pos rfl,Nat.add_zero] using live
    have sub : expansion 4 h (cell A h z) ⊆ cell S h z := by
      intro x hx
      obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨cov (Finset.mem_biUnion.mpr ⟨b,mem,v⟩),
        (residue_constant 4 self v).trans eq⟩
    have bound := (fixed_scale_bound 4 (by decide) hh (cell A h z)
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega : A.card≤18))).trans
      (Finset.card_le_card sub)
    change price 4 (n z) ≤ _ at bound
    simp only [fee,if_neg empty]; omega
  have tot := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,sumS] at tot
  change Z.card + (∑ z∈Z,fee 2 (n z)) ≤ S.card at tot
  have merged := sum_fee Z n (by decide : 2≤8) (sumN.trans_le few)
  rw [sumN,fee,if_neg (Nat.ne_of_gt many)] at merged
  omega

private theorem price_rich : ∀ r : Fin 17, 11≤(r:ℕ) → 70 ≤ price 4 r := by decide +kernel
private theorem beta_rich : ∀ r : Fin 17, 11≤(r:ℕ) → 7 ≤ beta r := by decide +kernel

/-- Eleven cubes of side h force every cube on the host to have side h or 2h. -/
theorem two_scales_of_eleven {S : Host} {C : Finset Cube} (sup : supported S C)
    (hs : S.card≤81) {h : ℝ} (hh : 0<h) (many : 11 ≤ (sideGroup C h).card)
    {c : Cube} (hc : c∈C) : c.2=h ∨ c.2=2*h := by
  let A := bases C h
  have ha : A.card = (sideGroup C h).card := bases_card _ _
  have lo : 11 ≤ A.card := by omega
  have hi : A.card ≤ 16 := ha.trans_le (at_most_sixteen_same_side sup hs hh)
  have price70 := price_rich ⟨A.card,by omega⟩ lo
  change 70≤price 4 A.card at price70
  have cov := anchor_expansion_inside sup h
  have pos := (sup c hc).1
  have incl := (sup c hc).2
  by_cases step : integralStep h c.2
  · obtain ⟨n,hn⟩ := step
    rw [div_eq_iff hh.ne'] at hn
    have hnpos : 0<n := by
      have : 0<(n:ℝ) := (mul_pos_iff_of_pos_right hh).mp (hn ▸ pos)
      exact_mod_cast this
    have ub : c.2≤2*h := by
      by_contra! gt
      have ub := (large_cube_restriction hh gt A S c.1 cov incl hs).1
      have lb := fixed_scale_bound 4 (by decide) hh A (by omega)
      omega
    have hnle : n≤2 := by
      have : (n:ℝ)≤2 := (mul_le_mul_iff_left₀ hh).mp (hn ▸ ub)
      exact_mod_cast this
    rcases (show n=1 ∨ n=2 by omega) with e|e <;> subst n <;> simp_all
  · have cost := nonintegral_budget hh pos step c.1 cov incl (by change 0<A.card;omega) hi
    change 15 + price 4 A.card ≤ S.card at cost
    omega

/-- No side occurs more than ten times in a hypothetical eighteen-cube family. -/
theorem counterexample_side_cap {S : Host} {C : Finset Cube} (sup : supported S C)
    (hs : S.card≤81) (hc : C.card=18) {h : ℝ} (hh : 0<h) : (sideGroup C h).card≤10 := by
  by_contra! mid
  have hi := at_most_sixteen_same_side sup hs hh
  have sub : C ⊆ sideGroup C h ∪ sideGroup C (2*h) := by
    intro x hx
    rcases two_scales_of_eleven sup hs hh mid hx with e|e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,e⟩)
  have totals := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have covSub (B : Host) (bs : B ⊆ bases C (2*h)) : expansion 4 (2*h) B ⊆ S := by
    intro p hp
    obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp hp
    exact anchor_expansion_inside sup _ (Finset.mem_biUnion.mpr ⟨b,bs hb,v⟩)
  by_cases eq : (sideGroup C h).card=16
  · have bh : 2 ≤ (bases C (2*h)).card := by rw [bases_card]; omega
    obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq bh
    exact sixteen_forbids_two S (bases C h) B hh (anchor_expansion_inside sup h) (covSub B bs)
      (by rwa [bases_card]) bc hs
  · have bh : 3 ≤ (bases C (2*h)).card := by rw [bases_card]; omega
    obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq bh
    have cost := parity_budget S (bases C h) B hh (anchor_expansion_inside sup h) (covSub B bs)
      (by rw [bases_card];omega) (by rwa [bases_card]) (by omega) (by omega)
    rw [bc,bases_card] at cost
    have β := beta_rich ⟨(sideGroup C h).card,by omega⟩ mid
    change 7≤beta (sideGroup C h).card at β
    change 32+1+7*beta (sideGroup C h).card ≤ S.card at cost
    omega

/-- Every eighteen-cube counterexample has a group of seven to ten of one side,
and every side occurs at most ten times. -/
theorem counterexample_profile {S : Host} {C : Finset Cube} (sup : supported S C)
    (hs : S.card≤81) (hc : C.card=18) :
    (∃ h∈C.image Prod.snd, 7≤(sideGroup C h).card) ∧
      ∀ h>0,(sideGroup C h).card≤10 :=
  ⟨dominant_side sup hc hs,fun _ hh => counterexample_side_cap sup hs hc hh⟩

#print axioms counterexample_profile
end
end RealCube
