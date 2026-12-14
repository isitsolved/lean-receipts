import Frankl78.CoverEdgesV51

namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J C : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2400000

theorem source_extend (hu : UC A) {y : α} {B T : Finset α}
    (hB : B∈physicalSources A y) (hT : T∈A) (hyt : y∉T) :
    B∪T∈physicalSources A y := by
  obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp hB
  refine Finset.mem_filter.mpr ⟨hu _ ha _ hT,by simp [hb,hyt],?_⟩
  rw [← Finset.insert_union]
  exact hu _ hc _ hT

/-- A source with singleton trace generates two sources with pair traces
and one with triple trace. They use four further incidences. -/
theorem TraceCover.four (c : TraceCover A J Q C) {t : ℕ}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hpair : ∀ y∈J,5≤(physicalSources A y).card)
    (hc : C.card=4) (hj : 5≤J.card)
    (hp : 3*t<(properUnselected A J Q).card)
    (hbig : 7*t<2*(properUnselected A J Q).card+8) :
    (properUnselected A J Q).card+10≤4*t := by
  by_contra! hbad
  let P := properUnselected A J Q
  obtain ⟨y,hy,hn⟩ := pickOutsideV13 (S:=J) (P:=C) (by omega)
  obtain ⟨B,hB,x,hx,hBe⟩ := c.source_one hQ hb hu h0 hc hbad hy hn (hpair _ hy)
  obtain ⟨u,hu',v,hv',huv,⟨U,hU,hyU,hUe⟩,⟨V,hV,hyV,hVe⟩⟩ :=
    c.witness hb hu h0 hc hp hbig hy hx
  have hxu := Ne.symm (Finset.mem_erase.mp hu').1
  have hxv := Ne.symm (Finset.mem_erase.mp hv').1
  let D := B∪U
  let E := B∪V
  let W := D∪V
  have hd : D∈physicalSources A y := source_extend hu hB hU hyU
  have he : E∈physicalSources A y := source_extend hu hB hV hyV
  have hw : W∈physicalSources A y := source_extend hu hd hV hyV
  have h1 : D∩C={x,u} := by
    rw [show D=B∪U from rfl,Finset.union_inter_distrib_right,hBe,hUe]
    rfl
  have h2 : E∩C={x,v} := by
    rw [show E=B∪V from rfl,Finset.union_inter_distrib_right,hBe,hVe]
    rfl
  have h3 : W∩C={x,u,v} := by
    rw [show W=D∪V from rfl,Finset.union_inter_distrib_right,h1,hVe]
    ext i; simp [or_assoc]
  have hr1 : (D∩C).card=2 := by rw [h1];simp [hxu]
  have hr2 : (E∩C).card=2 := by rw [h2];simp [hxv]
  have hr3 : (W∩C).card=3 := by rw [h3];simp [hxu,hxv,huv]
  have hde : D≠E := by
    intro h
    have hm : u∈D∩C := by rw [h1]; simp
    rw [h,h2] at hm
    simp [Ne.symm hxu,huv] at hm
  have hdw : D≠W := by intro h;rw [h] at hr1;omega
  have hew : E≠W := by intro h;rw [h] at hr2;omega
  have hdP := c.source_proper hQ hy hn hd (by omega) (by omega)
  have heP := c.source_proper hQ hy hn he (by omega) (by omega)
  have hwP := c.source_proper hQ hy hn hw (by omega) (by omega)
  have hsub : ({D,E,W} : Family α) ⊆ many P C 2 ∩ physicalSources A y :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hdP,hr1.ge⟩,hd⟩)
      (Finset.insert_subset (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨heP,hr2.ge⟩,he⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hwP,by omega⟩,hw⟩)))
  have hK := Finset.card_le_card hsub
  rw [show ({D,E,W} : Family α).card=3 by simp [hde,hdw,hew]] at hK
  have hL : 1≤(many P C 3).card :=
    Finset.card_pos.mpr ⟨W,Finset.mem_filter.mpr ⟨hwP,hr3.ge⟩⟩
  have hh := c.edge_budget hb hu h0 hc hn
  change P.card + 6 + (many P C 2 ∩ physicalSources A y).card + (many P C 3).card ≤ 4*t at hh
  change 4*t<P.card+10 at hbad
  omega

theorem cover_bound {t : ℕ} (hQ : ∀ i∈J, Threshold A i (Q i))
    (hinj : ∀ i∈J, ∀ q∈J, Q i=Q q → i=q)
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hpair : ∀ y∈J,5≤(physicalSources A y).card) (hj : 5≤J.card) :
    let p := (properUnselected A J Q).card
    p≤3*t ∨ (p+6≤4*t ∧ (p+10≤4*t ∨ 2*p+8≤7*t)) ∨
      ∃ m, 5≤m ∧ m≤J.card ∧ p+m.choose 2+2*m.choose 3≤m*t := by
  intro p
  obtain ⟨C,c⟩ := exists_cover hQ hinj
  by_cases h : p≤3*t
  · exact Or.inl h
  right
  have hm : 4≤C.card := by
    by_contra! h'
    have h1 := Nat.mul_le_mul_right t (show C.card≤3 by omega)
    have h2 := c.sum hb
    dsimp only at h2
    unfold p at h
    omega
  by_cases hc : C.card=4
  · left
    obtain ⟨y,hy,hn⟩ := pickOutsideV13 (S:=J) (P:=C) (by omega)
    have hh := c.edge_budget hb hu h0 hc hn
    dsimp only at hh
    unfold p at *
    refine ⟨by omega,?_⟩
    by_cases he : 2*(properUnselected A J Q).card+8≤7*t
    · exact Or.inr he
    exact Or.inl (c.four hQ hb hu h0 hpair hc hj (by omega) (by omega))
  exact Or.inr ⟨C.card,by omega,Finset.card_le_card c.sub,c.large hb hu h0 (by omega)⟩

#print axioms cover_bound
end Frankl78.Low51
