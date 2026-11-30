import RealCubeGeometry
import RealCubeTable

namespace RealCube
noncomputable section

theorem selected_slices_le {α : Type} [DecidableEq α] (U : Finset (ℝ × α)) (I : Finset ℝ) :
    ∑ x ∈ I, (slice U x).card ≤ U.card := by
  simp_rw [slice_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter U I Prod.fst]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Keep the lower vertex layer up to a chosen cut and the upper vertex layer
above it. At the cut we may keep both, without any collisions between layers. -/
theorem reserve_peak {d : ℕ} (A : Finset (Point (d+1))) {h : ℝ} (hh : 0 < h) (p : ℝ)
    (cost : ℝ → ℕ) (low : ∀ t ∈ levels A, cost t ≤ (expansion d h (slice A t)).card)
    (hp : p ∈ levels A) :
    (∑ t ∈ levels A, cost t) + cost p ≤ (expansion (d+1) h A).card := by
  classical
  let f (t : ℝ) := if t ≤ p then t else t+h
  have inj : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    split_ifs at he <;> linarith
  have fresh : p+h ∉ (levels A).image f := by
    intro hg
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp hg
    dsimp [f] at he
    split_ifs at he <;> linarith
  let U := expansion (d+1) h A
  let g (t : ℝ) := (slice U t).card
  have placed (t) (ht : t ∈ levels A) : cost t ≤ g (f t) := by
    dsimp only [f]
    split
    · exact (low t ht).trans (Finset.card_le_card (expansion_slice A h t).1)
    · exact (low t ht).trans (Finset.card_le_card (expansion_slice A h t).2)
  have extra : cost p ≤ g (p+h) := (low p hp).trans (Finset.card_le_card (expansion_slice A h p).2)
  have main := Finset.sum_le_sum placed
  have sumimage : ∑ t ∈ (levels A).image f,g t = ∑ t ∈ levels A, g (f t) :=
    Finset.sum_image (fun _ _ _ _ he => inj he)
  have all_layers := selected_slices_le U (insert (p+h) ((levels A).image f))
  change ∑ t ∈ insert (p+h) ((levels A).image f),g t ≤ U.card at all_layers
  rw [Finset.sum_insert fresh,sumimage] at all_layers
  change _ ≤ U.card
  omega

/-- No lattice or commensurability hypothesis is imposed on the anchors. -/
theorem fixed_scale_bound (d : ℕ) (hd : d ≤ 4) {h : ℝ} (hh : 0 < h)
    (A : Finset (Point d)) (hn : A.card ≤ 18) :
    price d A.card ≤ (expansion d h A).card := by
  classical
  induction d with
  | zero =>
    by_cases he : A = ∅
    · simp [he,price_zero (by decide : 0 ≤ 4)]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hc : A.card ≤ 1 :=
        Finset.card_le_one.mpr (fun x _ y _ => @Subsingleton.elim Unit _ x y)
      have hpos := Finset.card_pos.mpr ⟨x,hx⟩
      rw [show A.card=1 by omega]
      change 0 < _
      exact Finset.card_pos.mpr ⟨(),Finset.mem_biUnion.mpr ⟨x,hx,by simp [vertices]⟩⟩
  | succ d ih =>
    by_cases he : A = ∅
    · simp [he,price_zero hd]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let v (t : ℝ) := (slice A t).card
    let T := levels A
    have hT : T.Nonempty := ⟨a.1,Finset.mem_image_of_mem Prod.fst ha⟩
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T v hT
    have hpos : 0 < v p := Finset.card_pos.mpr (nonempty_slice hp)
    have hc (t : ℝ) : v t ≤ A.card := by
      dsimp only [v]; rw [slice_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have htotal : ∑ t ∈ T,v t = A.card := slices_total A
    have rest : (∑ t ∈ T.erase p, v t) + v p = A.card :=
      (Finset.sum_erase_add _ _ hp).trans htotal
    have splitprice := price_split (d := d) (m := v p) (n := ∑ t ∈ T.erase p,v t)
      (by omega) hpos (by omega)
    have pack := packing_sum (T.erase p) v (d := d) (m := v p) (by omega) ((hc p).trans hn)
      (fun t ht => hmax t (Finset.mem_of_mem_erase ht)) (by omega)
    have paid := reserve_peak A hh p (fun t => price d (v t))
      (fun t _ => ih (by omega) (slice A t) ((hc t).trans hn)) hp
    change (∑ t ∈ T, price d (v t)) + price d (v p) ≤ _ at paid
    have prices := Finset.sum_erase_add (s := T) (fun t => price d (v t)) hp
    change (∑ t ∈ T.erase p, price d (v t)) + price d (v p) = ∑ t ∈ T, price d (v t) at prices
    rw [rest] at splitprice
    omega

#print axioms fixed_scale_bound
end
end RealCube
