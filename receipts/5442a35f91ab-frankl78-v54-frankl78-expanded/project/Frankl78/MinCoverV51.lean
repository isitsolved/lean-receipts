import Frankl78.LowWeightedV51

namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J C : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2500000

/-- On the covering coordinates, selected rows omit at most their own label.
Every proper row meets this cover, and each singleton projection occurs. -/
structure TraceCover (A : Family α) (J : Finset α) (Q : α → Finset α)
    (C : Finset α) : Prop where
  sub : C⊆J
  miss : ∀ x∈C, ∀ q∈J, x∉Q q → x=q
  hit : ∀ T∈properUnselected A J Q, (T∩C).Nonempty
  pure : C⊆singles A C

theorem exists_cover (hQ : ∀ i∈J, Threshold A i (Q i))
    (hinj : ∀ i∈J, ∀ q∈J, Q i=Q q → i=q) :
    ∃ C, TraceCover A J Q C := by
  classical
  let P := properUnselected A J Q
  let D := J.filter (fun x=>∀ q∈J, x∉Q q → x=q)
  have hD : ∀ T∈P, (T∩D).Nonempty := by
    intro T ht
    obtain ⟨hT,hne,_⟩ := Finset.mem_filter.mp ht
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image (T∩J) (fun i=>(Q i).card) hne
    obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
    refine ⟨x,Finset.mem_inter.mpr ⟨hxt,Finset.mem_filter.mpr ⟨hxj,?_⟩⟩⟩
    intro q hq hn
    have hqt : q∈T := by
      by_contra h
      exact hn ((hQ q hq).2.2 T hT h hxt)
    have hs := (hQ x hxj).2.2 _ (hQ q hq).1 hn
    exact hinj x hxj q hq (Finset.eq_of_subset_of_card_le hs
      (hmin q (Finset.mem_inter.mpr ⟨hqt,hq⟩))).symm
  let K := D.powerset.filter (fun C=>∀ T∈P,(T∩C).Nonempty)
  have hd : D∈K := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hD⟩
  obtain ⟨C,hc,hmin⟩ := exists_min_rank K ⟨D,hd⟩
  obtain ⟨hcd,hh⟩ := Finset.mem_filter.mp hc
  have hsub := Finset.mem_powerset.mp hcd
  refine ⟨C,fun _ hx=>(Finset.mem_filter.mp (hsub hx)).1,
    fun _ hx=>(Finset.mem_filter.mp (hsub hx)).2,hh,?_⟩
  intro x hx
  have hn : ¬(∀ T∈P,(T∩C.erase x).Nonempty) := by
    intro h
    exact (Nat.not_le_of_gt (Finset.card_erase_lt_of_mem hx))
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.erase_subset _ _) hsub),h⟩))
  rw [not_forall] at hn
  obtain ⟨T,hnt⟩ := hn
  have hi := Classical.not_imp.mp hnt
  obtain ⟨ht,h⟩ := hi
  have hu : ∀ i∈T∩C, i=x := by
    intro i hi
    by_contra he
    obtain ⟨hit,hic⟩ := Finset.mem_inter.mp hi
    exact h ⟨i,Finset.mem_inter.mpr ⟨hit,Finset.mem_erase.mpr ⟨he,hic⟩⟩⟩
  obtain ⟨i,hi⟩ := hh T ht
  exact Finset.mem_filter.mpr ⟨hx,Finset.mem_image.mpr ⟨T,(Finset.mem_filter.mp ht).1,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hu i hi ▸ hi,hu⟩⟩⟩

theorem TraceCover.proper (c : TraceCover A J Q C) {T : Finset α} (ht : T∈A)
    (hpos : 0<(T∩C).card) (hlt : (T∩C).card+2≤C.card) :
    T∈properUnselected A J Q := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
  refine Finset.mem_filter.mpr ⟨ht,⟨x,Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hx).1,c.sub (Finset.mem_inter.mp hx).2⟩⟩,?_,?_⟩
  · intro h
    rw [Finset.inter_eq_right.mpr (Finset.Subset.trans c.sub h)] at hlt
    omega
  intro h
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
  have hs : C.erase q ⊆ T∩C := by
    intro z hz
    obtain ⟨hn,hzc⟩ := Finset.mem_erase.mp hz
    refine Finset.mem_inter.mpr ⟨?_,hzc⟩
    rw [← he]
    exact Classical.byContradiction (fun h=>hn (c.miss z hzc q hq h))
  have h1 := Finset.card_le_card hs
  have h2 : C.card ≤ (C.erase q).card+1 := by
    by_cases h : q∈C
    · exact (Finset.card_erase_add_one h).symm.le
    · simp [Finset.erase_eq_of_not_mem h]
  omega

theorem TraceCover.realize (c : TraceCover A J Q C) (hu : UC A) (h0 : ∅∈A)
    {r : ℕ} (hpos : 0<r) (hr : r+2≤C.card) :
    C.powersetCard r ⊆ occupied (properUnselected A J Q) C := by
  intro B hB
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hB
  obtain ⟨T,ht,he⟩ := Finset.mem_image.mp (occ_pure hu h0 (Finset.Subset.trans hs c.pure))
  have h : (T∩C).card=r := by change (traceOf C T).card=r; rw [he,hc]
  exact Finset.mem_image.mpr ⟨T,c.proper ht (by omega) (by omega),he⟩

def many (P : Family α) (C : Finset α) (r : ℕ) := P.filter (fun T=>r≤(T∩C).card)

theorem TraceCover.sum (c : TraceCover A J Q C) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) :
    let P := properUnselected A J Q
    P.card + (many P C 2).card + (many P C 3).card ≤ C.card*t := by
  intro P
  have h : (∑ T∈P, (1+(if 2≤(T∩C).card then 1 else 0)+(if 3≤(T∩C).card then 1 else 0) : ℕ)) ≤
      ∑ T∈P,(T∩C).card := by
    apply Finset.sum_le_sum
    intro T ht
    have := Finset.card_pos.mpr (c.hit T ht)
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  exact h.trans (budget_sum (J:=C) (fun _ hi=>hb _ (c.sub hi)))

theorem lift_many {P : Family α} {r : ℕ} {B : Finset α}
    (h : B∈occupied P C) (hb : r≤B.card) : B∈occupied (many P C r) C := by
  obtain ⟨T,ht,he⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,?_⟩,he⟩
  change r≤(traceOf C T).card
  rwa [he]

theorem TraceCover.large (c : TraceCover A J Q C) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) (hu : UC A) (h0 : ∅∈A)
    (hc : 5≤C.card) :
    (properUnselected A J Q).card + C.card.choose 2 + 2*C.card.choose 3 ≤ C.card*t := by
  let P := properUnselected A J Q
  have h2 := c.realize hu h0 (by decide : 0<2) (by omega)
  have h3 := c.realize hu h0 (by decide : 0<3) (by omega)
  have hh : C.powersetCard 2 ∪ C.powersetCard 3 ⊆ occupied (many P C 2) C := by
    intro B hB
    rcases Finset.mem_union.mp hB with h|h
    · exact lift_many (h2 h) (by rw [(Finset.mem_powersetCard.mp h).2])
    · exact lift_many (h3 h) (by rw [(Finset.mem_powersetCard.mp h).2];decide)
  have hh' : C.powersetCard 3 ⊆ occupied (many P C 3) C :=
    fun _ h=>lift_many (h3 h) (by rw [(Finset.mem_powersetCard.mp h).2])
  have hdis : Disjoint (C.powersetCard 2) (C.powersetCard 3) := by
    apply Finset.disjoint_left.mpr
    intro T ht ht'
    have h := (Finset.mem_powersetCard.mp ht).2
    have h' := (Finset.mem_powersetCard.mp ht').2
    omega
  have h1 := (Finset.card_le_card hh).trans Finset.card_image_le
  have h2' := (Finset.card_le_card hh').trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint hdis,Finset.card_powersetCard,Finset.card_powersetCard] at h1
  rw [Finset.card_powersetCard] at h2'
  have he := c.sum hb
  dsimp only at he
  unfold P at *
  omega

end Frankl78.Low51
