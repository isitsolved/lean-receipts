import Frankl78.UpperBudget
import Frankl78.CaseCoverage


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Actual active ground, not an independently chosen number n. -/
def activeGround (F : Family α) : Finset α := F.biUnion id

theorem mem_activeGround {F : Family α} {x : α} :
    x ∈ activeGround F ↔ Active F x := by
  simp [activeGround, Active]

theorem activeGround_mono {F G : Family α}
    (h : ∀ x, Active F x → Active G x) : activeGround F ⊆ activeGround G := by
  intro x hx
  exact mem_activeGround.mpr (h x (mem_activeGround.mp hx))

theorem strict_card_ge_two {F : Family α} (hS : StrictCounterexample F) : 2 ≤ F.card := by
  obtain ⟨x,hx⟩ := hS.2.1
  have hp := freq_pos_of_active hx
  have hs := hS.2.2 x hx
  omega

/-- Replacing a minimum member by ∅ never adds any active element, or
any occurrence. The nonempty member is preserved using the strict size bound. -/
theorem normalize_empty_replacement {F : Family α} (hS : StrictCounterexample F) :
    ∃ G : Family α, StrictCounterexample G ∧ G.card = F.card ∧
      (∅ : Finset α) ∈ G ∧ (∀ x, Active G x → Active F x) := by
  classical
  by_cases he : (∅ : Finset α) ∈ F
  · exact ⟨F,hS,rfl,he,fun _ h => h⟩
  have hc := strict_card_ge_two hS
  have hn : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨R,hRF,hmin⟩ := exists_min_rank F hn
  let G := insert (∅ : Finset α) (F.erase R)
  have hminInc : ∀ T ∈ F, T ⊆ R → R ⊆ T := by
    intro T hT hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin T hT)
    rw [heq]
  have hnot : (∅ : Finset α) ∉ F.erase R := fun h => he (Finset.mem_erase.mp h).2
  have hGcard : G.card = F.card := by
    change (insert (∅ : Finset α) (F.erase R)).card = F.card
    rw [Finset.card_insert_of_not_mem hnot]
    exact Finset.card_erase_add_one hRF
  have hsub : ∀ x, Active G x → Active F x := by
    rintro x ⟨T,hT,hx⟩
    rcases Finset.mem_insert.mp hT with h | h
    · subst T; simp at hx
    · exact ⟨T,(Finset.mem_erase.mp h).2,hx⟩
  have hfreq : ∀ x, freq G x ≤ freq F x := by
    intro x
    apply Finset.card_le_card
    intro T hT
    have hh := Finset.mem_filter.mp hT
    rcases Finset.mem_insert.mp hh.1 with h | h
    · subst T; simp at hh
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h).2,hh.2⟩
  have hN : HasNonemptyMember G := by
    have hcard := Finset.card_erase_add_one hRF
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0 < (F.erase R).card by omega)
    have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => he (h ▸ (Finset.mem_erase.mp hT).2))
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,T,Finset.mem_insert.mpr (Or.inr hT),hx⟩
  refine ⟨G,⟨replace_minimal_UC hS.1 hminInc,hN,?_⟩,hGcard,by simp [G],hsub⟩
  intro x hx
  have hf := hfreq x
  have hs := hS.2.2 x (hsub x hx)
  omega

/-- Choose an actual lexicographic minimum, first by member count and then
by active-ground cardinality; normalize ∅ without losing either minimality.
The quantification is over all finite families on α, not merely a case list. -/
theorem exists_normalized_minimum (hex : ∃ F : Family α,
    StrictCounterexample F ∧ F.card ≤ 78) :
    ∃ F : Family α, CardMinimal F ∧ SupportMinimal F ∧
      (∅ : Finset α) ∈ F ∧ F.card ≤ 78 := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Family α, StrictCounterexample F ∧ F.card = n
  obtain ⟨F0,hF0,h78⟩ := hex
  have hp : ∃ n, P n := ⟨F0.card,F0,hF0,rfl⟩
  let m := Nat.find hp
  have hm78 : m ≤ 78 := le_trans (Nat.find_min' hp (show P F0.card from ⟨F0,hF0,rfl⟩)) h78
  obtain ⟨F1,hF1,hm1⟩ := Nat.find_spec hp
  let Q : ℕ → Prop := fun n => ∃ F : Family α,
    StrictCounterexample F ∧ F.card = m ∧ (activeGround F).card = n
  have hq : ∃ n, Q n := ⟨(activeGround F1).card,F1,hF1,hm1,rfl⟩
  let n := Nat.find hq
  obtain ⟨F2,hF2,hm2,hn2⟩ := Nat.find_spec hq
  obtain ⟨F,hF,hcard,he,hsub⟩ := normalize_empty_replacement hF2
  have hmF : F.card = m := hcard.trans hm2
  have hnle : (activeGround F).card ≤ n := by
    rw [show n = (activeGround F2).card from hn2.symm]
    exact Finset.card_le_card (activeGround_mono hsub)
  have hcardmin : CardMinimal F := by
    refine ⟨hF,?_⟩
    intro G hg hGS
    have hmin := Nat.find_min' hp (show P G.card from ⟨G,hGS,rfl⟩)
    change m ≤ G.card at hmin
    omega
  have hsupp : SupportMinimal F := by
    intro G hg hGcard hGsub a ha
    have hGn := Nat.find_min' hq
      (show Q (activeGround G).card from ⟨G,hg,hGcard.trans hmF,rfl⟩)
    change n ≤ (activeGround G).card at hGn
    have hGF := activeGround_mono hGsub
    have heq := Finset.eq_of_subset_of_card_le hGF (le_trans hnle hGn)
    exact mem_activeGround.mp (heq.symm ▸ mem_activeGround.mpr ha)
  exact ⟨F,hcardmin,hsupp,he,by omega⟩

/-- Exact parameterization of the odd cardinality in Lemma 2.1. -/
theorem normalized_odd_parameter {F : Family α} (hM : CardMinimal F)
    (he : (∅ : Finset α) ∈ F) (h78 : F.card ≤ 78) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 38 ∧ F.card = 2*k+1 := by
  have ho := odd_size_of_minimal_with_empty hM he
  have hn := strict_card_ge_two hM.1
  refine ⟨F.card / 2,?_⟩
  omega

/-- Choose an active coordinate of least actual frequency. -/
theorem exists_least_active {F : Family α} (hN : HasNonemptyMember F) :
    ∃ z : α, Active F z ∧ ∀ x, Active F x → freq F z ≤ freq F x := by
  classical
  let P : ℕ → Prop := fun n => ∃ x : α, Active F x ∧ freq F x = n
  obtain ⟨x,hx⟩ := hN
  have hp : ∃ n, P n := ⟨freq F x,x,hx,rfl⟩
  obtain ⟨z,hz,he⟩ := Nat.find_spec hp
  refine ⟨z,hz,?_⟩
  intro y hy
  rw [he]
  exact Nat.find_min' hp (show P (freq F y) from ⟨y,hy,rfl⟩)

/-- Exact set J of upper-common active coordinates. The cut coordinate
is excluded. No assumption about j is introduced here. -/
noncomputable def rootCommon (F : Family α) (z : α) : Finset α := by
  classical
  exact ((activeGround F).erase z).filter (fun i => ∀ T ∈ upper F z, i ∈ T)

noncomputable def rootVarying (F : Family α) (z : α) : Finset α :=
  (activeGround F).erase z \ rootCommon F z

theorem root_common_mem {F : Family α} {z i : α} :
    i ∈ rootCommon F z ↔ i ≠ z ∧ Active F i ∧ ∀ T ∈ upper F z, i ∈ T := by
  classical
  simp [rootCommon,mem_activeGround,Finset.mem_erase, and_assoc]

theorem root_dimension_identity {F : Family α} {z : α} (hz : Active F z) :
    (activeGround F).card = (rootVarying F z).card + (rootCommon F z).card + 1 := by
  classical
  have hJ : rootCommon F z ⊆ (activeGround F).erase z := by
    intro i hi
    have hh := root_common_mem.mp hi
    exact Finset.mem_erase.mpr ⟨hh.1,mem_activeGround.mpr hh.2.1⟩
  have hd := Finset.card_sdiff_add_card_eq_card hJ
  have hz' := Finset.card_erase_add_one (mem_activeGround.mpr hz)
  change (rootVarying F z).card + (rootCommon F z).card = ((activeGround F).erase z).card at hd
  omega

/-- Every active noncut coordinate occurs in H, by taking a union with a
z-bearing member; the complement of J therefore consists of varying bits. -/
theorem root_varying_is_varying {F : Family α} (hU : UC F) {z i : α}
    (hz : Active F z) (hi : i ∈ rootVarying F z) : Varies (upper F z) i := by
  classical
  have hh := Finset.mem_sdiff.mp hi
  have hi' := Finset.mem_erase.mp hh.1
  obtain ⟨B,hB,hiB⟩ := mem_activeGround.mp hi'.2
  obtain ⟨T,hT,hzT⟩ := hz
  have hBT := hU B hB T hT
  have hu : (B ∪ T).erase z ∈ upper F z := Finset.mem_image.mpr
    ⟨B ∪ T,Finset.mem_filter.mpr ⟨hBT,Finset.mem_union.mpr (Or.inr hzT)⟩,rfl⟩
  have hp : i ∈ (B ∪ T).erase z := Finset.mem_erase.mpr
    ⟨hi'.1,Finset.mem_union.mpr (Or.inl hiB)⟩
  have hn : ∃ R ∈ upper F z, i ∉ R := by
    by_contra h
    apply hh.2
    apply root_common_mem.mpr
    refine ⟨hi'.1,mem_activeGround.mp hi'.2,?_⟩
    intro R hR
    by_contra hni
    exact h ⟨R,hR,hni⟩
  exact ⟨⟨(B ∪ T).erase z,hu,hp⟩,hn⟩

/-- Root data used by all four branches of Section 14. -/
structure Root (F : Family α) where
  minimal : CardMinimal F
  supportMinimal : SupportMinimal F
  emptyMember : (∅ : Finset α) ∈ F
  k : ℕ
  kPos : 1 ≤ k
  kBound : k ≤ 38
  size : F.card = 2*k+1
  z : α
  zActive : Active F z
  zLeast : ∀ x, Active F x → freq F z ≤ freq F x

noncomputable def Root.j {F : Family α} (R : Root F) : ℕ := (rootCommon F R.z).card
noncomputable def Root.d {F : Family α} (R : Root F) : ℕ := (rootVarying F R.z).card
def Root.h {F : Family α} (R : Root F) : ℕ := (upper F R.z).card

theorem root_exists (hfail : ¬ Target78 α) : ∃ F : Family α, Nonempty (Root F) := by
  classical
  have hex : ∃ F : Family α, StrictCounterexample F ∧ F.card ≤ 78 := by
    by_contra hn
    apply hfail
    intro F hU hN hc
    apply half_of_not_strict hU hN
    intro hs
    exact hn ⟨F,hs,hc⟩
  obtain ⟨F,hM,hSupp,he,h78⟩ := exists_normalized_minimum hex
  obtain ⟨k,hk,hk38,hm⟩ := normalized_odd_parameter hM he h78
  obtain ⟨z,hz,hmin⟩ := exists_least_active hM.1.2.1
  exact ⟨F,⟨⟨hM,hSupp,he,k,hk,hk38,hm,z,hz,hmin⟩⟩⟩

theorem root_cap {F : Family α} (R : Root F) (x : α) : freq F x ≤ R.k := by
  by_cases hx : Active F x
  · have hh := R.minimal.1.2.2 x hx
    have hs := R.size
    omega
  · rw [freq_eq_zero_of_not_active hx]
    exact Nat.zero_le _

theorem root_h_bounds {F : Family α} (R : Root F) : 1 ≤ R.h ∧ R.h ≤ R.k := by
  unfold Root.h
  rw [upper_card]
  exact ⟨freq_pos_of_active R.zActive,root_cap R R.z⟩

theorem root_pairs {F : Family α} (R : Root F) (x : α) (hx : Active F x) :
    5 ≤ (lower F x ∩ upper F x).card :=
  five_physical_pairs R.minimal R.supportMinimal x hx R.k R.size

theorem root_n_identity {F : Family α} (R : Root F) :
    (activeGround F).card = R.d + R.j + 1 := root_dimension_identity R.zActive

theorem root_lower_card {F : Family α} (R : Root F) :
    (lower F R.z).card + R.h = 2*R.k+1 := by
  have hc : freq F R.z + (lower F R.z).card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => R.z ∈ A)
  have hh : R.h = freq F R.z := upper_card F R.z
  have hm := R.size
  omega

/-- There is an actual half point in the lower family, and it is varying. -/
theorem root_lower_half {F : Family α} (R : Root F) :
    ∃ b ∈ rootVarying F R.z, (lower F R.z).card ≤ 2*freq (lower F R.z) b := by
  classical
  have hsize := root_lower_card R
  have hh := root_h_bounds R
  have hm := R.size
  have hk := R.kPos
  have hA2 : 2 ≤ (lower F R.z).card := by omega
  have hAlt : (lower F R.z).card < F.card := by omega
  have hhalf := half_of_not_strict (lower_UC R.minimal.1.1 R.z)
    (nontrivial_of_card_ge_two hA2) (R.minimal.2 _ hAlt)
  obtain ⟨b,⟨B,hB,hbB⟩,hbf⟩ := hhalf
  have hB' := Finset.mem_filter.mp hB
  have hbne : b ≠ R.z := fun he => hB'.2 (he ▸ hbB)
  have hbF : Active F b := ⟨B,hB'.1,hbB⟩
  have hbnot : b ∉ rootCommon F R.z := by
    intro hbJ
    have hc := (root_common_mem.mp hbJ).2.2
    have hcol : column (upper F R.z) b = upper F R.z := by
      ext T
      simp only [column,Finset.mem_filter]
      exact ⟨And.left, fun hT => ⟨hT,hc T hT⟩⟩
    have hu : freq (upper F R.z) b = R.h := by
      unfold freq Root.h
      rw [hcol]
    have hfreq := lower_upper_freq_identity F hbne
    have hcap := root_cap R b
    omega
  exact ⟨b,Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbne,mem_activeGround.mpr hbF⟩,hbnot⟩,hbf⟩

/-- Assemble Proposition 3.2's basic frequency bound on actual cut data.
The unused family may be empty for the weaker dimensional conclusion. -/
theorem root_basic_lower_cap {F : Family α} (R : Root F) {b : α}
    (hb : b ∈ rootVarying F R.z) : freq (lower F R.z) b + R.d ≤ R.k := by
  classical
  let V := rootVarying F R.z
  let H := upper F R.z
  let A := lower F R.z
  have hU : UC H := upper_UC R.minimal.1.1 R.z
  have hvar : ∀ q ∈ V, Varies H q := fun q hq => root_varying_is_varying R.minimal.1.1 R.zActive hq
  have hhex : ∀ q : α, ∃ T : Finset α, q ∈ V → Threshold H q T := by
    intro q
    by_cases hq : q ∈ V
    · obtain ⟨T,hT⟩ := exists_threshold hU q (hvar q hq).2
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hq h)⟩
  let Q : α → Finset α := fun q => Classical.choose (hhex q)
  have hQ : ∀ q ∈ V, Threshold H q (Q q) := fun q => Classical.choose_spec (hhex q)
  have hne : ∀ q ∈ V, q ≠ R.z := fun q hq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1
  have hact : ∀ q ∈ V, Active F q := fun q hq =>
    mem_activeGround.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
  have hQinj : Set.InjOn Q (↑V : Set α) := by
    intro q hq u hu he
    by_contra hn
    exact cut_threshold_distinct R.minimal.1 R.supportMinimal (hne q hq) (hne u hu)
      (hact q hq) hn (hQ q hq) (hQ u hu) he
  obtain ⟨T,hT,_⟩ := (hvar b hb).1
  obtain ⟨M,hM,_,hMtop⟩ := exists_join_bound hU T hT H (fun _ h => h)
  have htop : ∀ q ∈ V, q ∈ M := by
    intro q hq
    obtain ⟨S,hS,hqS⟩ := (hvar q hq).1
    exact hMtop S hS hqS
  have hcap : ∀ q ∈ V, freq A q + freq H q ≤ R.k := by
    intro q hq
    rw [lower_upper_freq_identity F (hne q hq)]
    exact root_cap R q
  have h := basic_upper_frequency_budget (A := A) (H := H) (K := (∅ : Family α))
    (V := V) (R := Q) (top := M) (k := R.k) (cut_absorbs R.minimal.1.1 R.z)
    (by simp) hQ hQinj hM htop (by simp) (by simp) hcap hb
  have hzero : freq (∅ : Family α) b = 0 := by simp [freq,column]
  rw [hzero,add_zero] at h
  exact h

theorem root_basic_dimension {F : Family α} (R : Root F) : 2*R.d+1 ≤ R.h := by
  obtain ⟨b,hb,hhalf⟩ := root_lower_half R
  have hcap := root_basic_lower_cap R hb
  have hc := root_lower_card R
  omega

/-- All actual upper members lie on the active noncut ground. -/
theorem root_upper_member_ground {F : Family α} {z : α} {T : Finset α}
    (hT : T ∈ upper F z) : T ⊆ (activeGround F).erase z := by
  obtain ⟨B,hB,hBT⟩ := Finset.mem_image.mp hT
  intro x hx
  rw [← hBT] at hx
  have he := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨he.1,mem_activeGround.mpr ⟨B,(Finset.mem_filter.mp hB).1,he.2⟩⟩

/-- Restriction to the varying ground is injective on H: common bits are
fixed and all other bits absent. -/
theorem root_upper_projection_inj {F : Family α} {z : α} {T U : Finset α}
    (hT : T ∈ upper F z) (hU : U ∈ upper F z)
    (he : T ∩ rootVarying F z = U ∩ rootVarying F z) : T = U := by
  classical
  ext x
  by_cases hJ : x ∈ rootCommon F z
  · have hc := (root_common_mem.mp hJ).2.2
    exact ⟨fun _ => hc U hU,fun _ => hc T hT⟩
  · constructor
    · intro hx
      have hV : x ∈ rootVarying F z := Finset.mem_sdiff.mpr ⟨root_upper_member_ground hT hx,hJ⟩
      have h := Finset.mem_inter.mpr ⟨hx,hV⟩
      rw [he] at h
      exact (Finset.mem_inter.mp h).1
    · intro hx
      have hV : x ∈ rootVarying F z := Finset.mem_sdiff.mpr ⟨root_upper_member_ground hU hx,hJ⟩
      have h := Finset.mem_inter.mpr ⟨hx,hV⟩
      rw [← he] at h
      exact (Finset.mem_inter.mp h).1

/-- The strict upper bound in Proposition 3.2 follows from the actual
powerset projection, not an assumed upper-dimension scalar constraint. -/
theorem root_strict_power_bound {F : Family α} (R : Root F) : R.h < 2^R.d := by
  classical
  let V := rootVarying F R.z
  let H := upper F R.z
  let P := H.image (fun T => T ∩ V)
  have hPcard : P.card = H.card := by
    apply Finset.card_image_of_injOn
    intro T hT U hU he
    exact root_upper_projection_inj hT hU he
  have hPsub : P ⊆ V.powerset := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hT
    apply Finset.mem_powerset.mpr
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  have hpow := Finset.card_le_card hPsub
  rw [hPcard,Finset.card_powerset] at hpow
  change R.h ≤ 2^R.d at hpow
  by_contra hnot
  have heq : R.h = 2^R.d := by omega
  have hPfull : P = V.powerset := by
    apply Finset.eq_of_subset_of_card_le hPsub
    rw [Finset.card_powerset,hPcard]
    change 2^R.d ≤ R.h
    omega
  obtain ⟨b,hb,hAhalf⟩ := root_lower_half R
  have hHhalf : H.card ≤ 2*freq H b := by
    let N := H.filter (fun T => b ∉ T)
    have hle : N.card ≤ (column H b).card := by
      apply Finset.card_le_card_of_injOn (fun T : Finset α => insert b T)
      · intro T hT
        have hh := Finset.mem_filter.mp hT
        have htarget : (insert b T ∩ V) ∈ P := by
          rw [hPfull]
          exact Finset.mem_powerset.mpr (fun _ hx => (Finset.mem_inter.mp hx).2)
        obtain ⟨U,hU,hproj⟩ := Finset.mem_image.mp htarget
        have hu : U = insert b T := by
          ext x
          by_cases he : x = b
          · subst x
            have hmem : b ∈ insert b T ∩ V := Finset.mem_inter.mpr ⟨by simp,hb⟩
            rw [← hproj] at hmem
            simp [(Finset.mem_inter.mp hmem).1]
          by_cases hJ : x ∈ rootCommon F R.z
          · have hc := (root_common_mem.mp hJ).2.2
            simp [hc U hU,hc T hh.1]
          · have hvU : x ∈ U → x ∈ V := fun hx => Finset.mem_sdiff.mpr ⟨root_upper_member_ground hU hx,hJ⟩
            have hvT : x ∈ T → x ∈ V := fun hx => Finset.mem_sdiff.mpr ⟨root_upper_member_ground hh.1 hx,hJ⟩
            constructor
            · intro hx
              have hi : x ∈ U ∩ V := Finset.mem_inter.mpr ⟨hx,hvU hx⟩
              rw [hproj] at hi
              exact (Finset.mem_inter.mp hi).1
            · intro hx
              have ht : x ∈ T := by simpa [Finset.mem_insert,he] using hx
              have hi : x ∈ insert b T ∩ V := Finset.mem_inter.mpr ⟨hx,hvT ht⟩
              rw [← hproj] at hi
              exact (Finset.mem_inter.mp hi).1
        exact Finset.mem_filter.mpr ⟨hu ▸ hU,by simp⟩
      · intro T hT U hU he
        have ht := (Finset.mem_filter.mp hT).2
        have hu := (Finset.mem_filter.mp hU).2
        have h := congrArg (fun S : Finset α => S.erase b) he
        simpa [ht,hu] using h
    have hsum : (column H b).card + N.card = H.card :=
      Finset.card_filter_add_card_filter_not (s := H) (fun T => b ∈ T)
    unfold freq
    omega
  have hbne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
  have hf := lower_upper_freq_identity F hbne
  have hcap := root_cap R b
  have hc := root_lower_card R
  change R.h ≤ 2*freq (upper F R.z) b at hHhalf
  omega

noncomputable def Root.g {F : Family α} (R : Root F) : ℕ :=
  (fullTrace (lower F R.z) (rootCommon F R.z)).card

theorem root_g_ge_five {F : Family α} (R : Root F) : 5 ≤ R.g := by
  classical
  have hD : lower F R.z ∩ upper F R.z ⊆ fullTrace (lower F R.z) (rootCommon F R.z) := by
    intro T hT
    have hh := Finset.mem_inter.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨hh.1,?_⟩
    intro q hq
    exact (root_common_mem.mp hq).2.2 T hh.2
  exact le_trans (root_pairs R R.z R.zActive) (Finset.card_le_card hD)

/-- The exact common-coordinate slack exists for every nonempty J. -/
theorem root_common_slack {F : Family α} (R : Root F) (hj : 1 ≤ R.j) :
    ∃ t : ℕ, R.h+R.j+R.g+t = R.k+1 := by
  classical
  let J := rootCommon F R.z
  have hJ : J.Nonempty := Finset.card_pos.mp hj
  obtain ⟨i,hi⟩ := hJ
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  have hc : ∀ q ∈ J, q ≠ R.z ∧ ∀ T ∈ upper F R.z, q ∈ T := by
    intro q hq
    have hh := root_common_mem.mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hb := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hi
  change R.h+R.j+R.g+freq (properUnselected (lower F R.z) J Q) i ≤ R.k+1 at hb
  exact ⟨R.k+1-(R.h+R.j+R.g),by omega⟩

/-- The two forbidden small-member statements in Lemma 2.2. -/
theorem root_no_singleton {F : Family α} (R : Root F) (x : α) :
    ({x} : Finset α) ∉ F := by
  intro hs
  obtain ⟨y,hy,hfreq⟩ := singleton_half R.minimal.1.1 hs
  exact (Nat.not_lt_of_ge hfreq) (R.minimal.1.2.2 y hy)

theorem root_no_pair {F : Family α} (R : Root F) (x y : α) :
    ({x,y} : Finset α) ∉ F := by
  intro hs
  obtain ⟨b,hb,hfreq⟩ := pair_half R.minimal.1.1 hs
  exact (Nat.not_lt_of_ge hfreq) (R.minimal.1.2.2 b hb)

/-- Some coordinate saturates k: erasing ∅ produces a smaller family, so
its half point must have frequency at least k, and the old cap is k. -/
theorem root_saturated_frequency {F : Family α} (R : Root F) :
    ∃ x, Active F x ∧ freq F x = R.k := by
  have hc := Finset.card_erase_add_one R.emptyMember
  have hm := R.size
  have hk := R.kPos
  have hn : 2 ≤ (F.erase (∅ : Finset α)).card := by omega
  have hlt : (F.erase (∅ : Finset α)).card < F.card := by omega
  obtain ⟨x,⟨T,hT,hx⟩,hhalf⟩ := half_of_not_strict
    (erase_empty_UC R.minimal.1.1) (nontrivial_of_card_ge_two hn)
    (R.minimal.2 _ hlt)
  have hcap := root_cap R x
  rw [freq_erase_empty] at hhalf
  exact ⟨x,⟨T,(Finset.mem_erase.mp hT).2,hx⟩,by omega⟩

/-- The imported n ≤ 12 theorem is an EXPLICIT obligation, never an axiom. -/
def SmallGround12 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Family α, UC F → HasNonemptyMember F → (activeGround F).card ≤ 12 → HalfPoint F

theorem root_n_ge_13 {F : Family α} (R : Root F) (small : SmallGround12 α) :
    13 ≤ (activeGround F).card := by
  by_contra hn
  obtain ⟨x,hx,hf⟩ := small F R.minimal.1.1 R.minimal.1.2.1 (by omega)
  have hs := R.minimal.1.2.2 x hx
  omega

/-- Section 14 branch obligations. Each uses the same actual minimum F,
actual least-frequency cut, and imported ground-size consequence. -/
structure MasterObligations (α : Type*) [DecidableEq α] : Prop where
  smallGround : SmallGround12 α
  j01 : ∀ (F : Family α) (R : Root F), 13 ≤ (activeGround F).card → R.j ≤ 1 → False
  j2 : ∀ (F : Family α) (R : Root F), 13 ≤ (activeGround F).card → R.j = 2 → False
  j3 : ∀ (F : Family α) (R : Root F), 13 ≤ (activeGround F).card → R.j = 3 → False
  j4plus : ∀ (F : Family α) (R : Root F), 13 ≤ (activeGround F).card → 4 ≤ R.j → False

/-- The root assembly; this is conditional on the listed five obligations.
It must NOT be presented as an unconditional proof of Theorem 1.1. -/
theorem target78_of_master_obligations (O : MasterObligations α) : Target78 α := by
  classical
  by_contra hn
  obtain ⟨F,⟨R⟩⟩ := root_exists hn
  have h13 := root_n_ge_13 R O.smallGround
  by_cases h01 : R.j ≤ 1
  · exact O.j01 F R h13 h01
  by_cases h2 : R.j = 2
  · exact O.j2 F R h13 h2
  by_cases h3 : R.j = 3
  · exact O.j3 F R h13 h3
  exact O.j4plus F R h13 (by omega)

/-- Equivalent direct root statement, without assuming the 12-element result. -/
theorem target78_iff_no_root : Target78 α ↔ ∀ F : Family α, Root F → False := by
  constructor
  · intro h F R
    have hc : F.card ≤ 78 := by
      have h := R.size
      have hk := R.kBound
      omega
    obtain ⟨x,hx,hf⟩ := h F R.minimal.1.1 R.minimal.1.2.1 hc
    exact (Nat.not_lt_of_ge hf) (R.minimal.1.2.2 x hx)
  · intro h
    by_contra hn
    obtain ⟨F,⟨R⟩⟩ := root_exists hn
    exact h F R

#print axioms exists_normalized_minimum
#print axioms root_exists
#print axioms root_pairs
#print axioms target78_of_master_obligations
#print axioms target78_iff_no_root
end Frankl78
