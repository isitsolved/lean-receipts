import Frankl78.OffsetOne


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Frequency loss is exactly the frequency on the deleted physical rows. -/
theorem freq_sdiff_exact_v8 {A G : Family α} (hG : G ⊆ A) (b : α) :
    freq (A \ G) b + freq G b = freq A b := by
  have he : column (A \ G) b = column A b \ column G b := by
    ext T
    simp only [column, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hs : column G b ⊆ column A b := by
    intro T hT
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hG h1,h2⟩
  unfold freq
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card hs

/-- A fixed guard hits enough rows in each threatened column if it hits
all minimal-threshold threatened columns. The charge is to *actual*
extra lower occurrences, not just to upper incidence patterns. -/
theorem single_guard_minimal_contradiction {F A H : Family α}
    {V : Finset α} {R : α → Finset α} {r : α → ℕ}
    {x w : α} {M L : ℕ}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card + L = 2*M+1) (hML : L < M) (hL : 0 < L)
    (hx : freq A x = M) (hw : w ∈ V) (hgap : L ≤ r w)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hAbs : Absorbs A H) (hR : ∀ b ∈ V, Threshold H b (R b))
    (hhit : ∀ c ∈ V, r c < L →
      (∀ q ∈ V, R q ⊆ R c → R q = R c) →
      ∀ B ∈ A, x ∈ B → w ∉ B → c ∈ B) : False := by
  classical
  let C : Finset α → Prop := fun B => x ∈ B ∧ w ∉ B
  let P := A.filter C
  have hs : column A x ⊆ P ∪ column A w := by
    intro B hB
    obtain ⟨hBA,hBx⟩ := Finset.mem_filter.mp hB
    by_cases hBw : w ∈ B
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hBA,hBw⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hBA,hBx,hBw⟩))
  have hpc := Finset.card_le_card hs
  have hu := Finset.card_union_add_card_inter P (column A w)
  change (P ∪ column A w).card + (P ∩ column A w).card = P.card + freq A w at hu
  change freq A x ≤ (P ∪ column A w).card at hpc
  have hlw := hlevels w hw
  have hav : L ≤ (A.filter C).card := by
    change L ≤ P.card
    omega
  obtain ⟨G,hGA,hGU,hGc,hdel,_⟩ := safe_packet hA (guarded_operand A x w) L hav
  have hDcard : (A \ G).card = L := by
    have h := Finset.card_sdiff_add_card_eq_card hGA
    omega
  have hcap : ∀ b, freq G b ≤ M-L := by
    intro b
    have hm := freq_mono hGA b
    by_cases hb : b ∈ V
    · have hlb := hlevels b hb
      by_cases hrb : r b < L
      · obtain ⟨c,hc,hcb,hmin⟩ := exists_minimal_threshold_below V R hb
        have hf := threshold_frequency hAbs (hR b hb) (hR c hc) hcb
        have hlc := hlevels c hc
        have hrc : r c < L := by omega
        have hcol : column A b ⊆ column A c := by
          intro T hT
          have ht := Finset.mem_filter.mp hT
          exact Finset.mem_filter.mpr ⟨ht.1,threshold_transfer hAbs (hR b hb) (hR c hc) hcb T ht.1 ht.2⟩
        have hd : A \ G ⊆ column A c := by
          intro T hT
          have ht := Finset.mem_sdiff.mp hT
          have hC := hdel T ht.1 ht.2
          exact Finset.mem_filter.mpr ⟨ht.1,hhit c hc hrc hmin T ht.1 hC.1 hC.2⟩
        have hsplit : A \ G ⊆ column (A \ G) b ∪ (column A c \ column A b) := by
          intro T hT
          have ht := Finset.mem_sdiff.mp hT
          by_cases hTb : b ∈ T
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hT,hTb⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hd hT,fun hh => hTb (Finset.mem_filter.mp hh).2⟩))
        have hcount := Finset.card_le_card hsplit
        have hsum := Finset.card_union_add_card_inter (column (A \ G) b) (column A c \ column A b)
        have hdiff := Finset.card_sdiff_add_card_eq_card hcol
        have he := freq_sdiff_exact_v8 hGA b
        change (column (A \ G) b ∪ (column A c \ column A b)).card +
          (column (A \ G) b ∩ (column A c \ column A b)).card =
          freq (A \ G) b + (column A c \ column A b).card at hsum
        change (column A c \ column A b).card + freq A b = freq A c at hdiff
        rw [hDcard] at hcount
        omega
      · omega
    · exact le_trans hm (hother b hb)
  exact hF.2 G (by omega) ⟨hGU,nontrivial_of_card_ge_two (by omega),fun b hb => by have h := hcap b; omega⟩

/-- All unused rows omitting every threatened coordinate. -/
noncomputable def zeroThreatRows (K : Family α) (V : Finset α) (r : α → ℕ) (L : ℕ) : Family α := by
  classical
  exact K.filter (fun T => ∀ b ∈ V, r b < L → b ∉ T)

/-- Containment pattern against exceptional x-bearing unused rows. -/
def exceptionPattern (K : Family α) (x : α) (T : Finset α) : Family α :=
  (column K x).filter (fun X => T ⊆ X)

/-- V21 §8.3 containment-pattern argument: two distinct rows with the
same pattern yield a legal single-guard deletion packet. -/
theorem high_offset_pattern_injective {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ} {L M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card + L = 2*M+1) (hML : L < M) (hL : 0 < L)
    (hx : freq A x = M)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T = top ∨ T ∈ K ∨ ∃ b ∈ V, T = R b)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U) :
    Set.InjOn (exceptionPattern K x) (↑(zeroThreatRows K V r L) : Set (Finset α)) := by
  classical
  intro T hT U hU he
  have hT' : T∈K ∧ ∀ b∈V, r b<L → b∉T := by simpa [zeroThreatRows] using hT
  have hU' : U∈K ∧ ∀ b∈V, r b<L → b∉U := by simpa [zeroThreatRows] using hU
  by_contra hne
  have hdiff : ∃ w ∈ V, (w ∉ T ∧ w ∈ U) ∨ (w ∉ U ∧ w ∈ T) := by
    by_contra hh
    apply hne
    apply hdet T hT'.1 U hU'.1
    intro b hb
    by_cases ht : b ∈ T <;> by_cases hu : b ∈ U
    · simp [ht,hu]
    · exact False.elim (hh ⟨b,hb,Or.inr ⟨hu,ht⟩⟩)
    · exact False.elim (hh ⟨b,hb,Or.inl ⟨ht,hu⟩⟩)
    · simp [ht,hu]
  obtain ⟨w,hw,hd⟩ := hdiff
  have clash : ∀ S P : Finset α, S ∈ zeroThreatRows K V r L →
      P ∈ zeroThreatRows K V r L → exceptionPattern K x S = exceptionPattern K x P →
      w ∉ S → w ∈ P → False := by
    intro S P hS hP hep hwS hwP
    have hs : S∈K ∧ ∀ b∈V, r b<L → b∉S := by simpa [zeroThreatRows] using hS
    have hp : P∈K ∧ ∀ b∈V, r b<L → b∉P := by simpa [zeroThreatRows] using hP
    have hwg : L ≤ r w := by
      by_contra hh
      exact hp.2 w hw (by omega) hwP
    apply single_guard_minimal_contradiction hF hA hsmall hsize hML hL hx hw hwg hlevels hother hAbs hR
    intro c hc hrc hmin B hB hxB hwB
    by_contra hbC
    have hJ := hAbs B hB S (hK hs.1)
    have hcJ : c ∉ B ∪ S := by simp [hbC,hs.2 c hc hrc]
    have hwJ : w ∉ B ∪ S := by simp [hwB,hwS]
    rcases hpart (B ∪ S) hJ with ht | hk | ⟨q,hq,hqeq⟩
    · exact hcJ (ht.symm ▸ htop c hc)
    · have hm : B ∪ S ∈ exceptionPattern K x S :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk,Finset.mem_union.mpr (Or.inl hxB)⟩,
          fun b hb => Finset.mem_union.mpr (Or.inr hb)⟩
      rw [hep] at hm
      exact hwJ ((Finset.mem_filter.mp hm).2 hwP)
    · have hsub := (hR c hc).2.2 (B ∪ S) hJ hcJ
      have hqsub : R q ⊆ R c := by simpa only [← hqeq] using hsub
      have hqeq' := hmin q hq hqsub
      have hcP := (hR c hc).2.2 P (hK hp.1) (hp.2 c hc hrc)
      exact hwJ (by rw [hqeq,hqeq']; exact hcP hwP)
  rcases hd with hd | hd
  · exact clash T U hT hU he hd.1 hd.2
  · exact clash U T hU hT he.symm hd.1 hd.2

/-- The pattern count uses a power of two, not twice the exception count. -/
theorem pattern_card_bound_v8 {K : Family α} {V : Finset α} {r : α → ℕ} {L : ℕ} {x : α}
    (hinj : Set.InjOn (exceptionPattern K x) (↑(zeroThreatRows K V r L) : Set (Finset α))) :
    (zeroThreatRows K V r L).card ≤ 2 ^ freq K x := by
  classical
  let S := zeroThreatRows K V r L
  have hsub : S.image (exceptionPattern K x) ⊆ (column K x).powerset := by
    intro P hP
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hP
    apply Finset.mem_powerset.mpr
    intro X hX
    exact (Finset.mem_filter.mp hX).1
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_powerset] at hh
  exact hh

/-- A two-hit reserve protects the extra budget δ=2. -/
theorem two_reserve_budget_v8 {K P Q : Family α} {b : α} {r : ℕ}
    (hP : P ⊆ K) (hQ : Q ⊆ K \ P) (hbound : freq K b ≤ r+2)
    (hhit : min 2 (freq K b) ≤ freq P b) :
    (Q ∩ column K b).card ≤ r := by
  classical
  have hsub : Q ∩ column K b ⊆ column (K \ P) b := by
    intro T hT
    have ht := Finset.mem_inter.mp hT
    exact Finset.mem_filter.mpr ⟨hQ ht.1,(Finset.mem_filter.mp ht.2).2⟩
  have h := Finset.card_le_card hsub
  have he := freq_sdiff_exact_v8 hP b
  change (Q ∩ column K b).card ≤ freq (K \ P) b at h
  by_cases hh : freq K b ≤ 2
  · rw [min_eq_right hh] at hhit
    omega
  · rw [min_eq_left (by omega : 2 ≤ freq K b)] at hhit
    omega

/-- Explicit assignment/witness interface for arbitrary two-hit reserves.
The geometry must establish hassigned and hwitness; no assertion that a
particular pool search succeeded is made here. -/
theorem offset_two_schedule_from_reserve {F A H K P Q : Family α}
    {V : Finset α} {R : α → Finset α} {top : Finset α} {r : α → ℕ}
    {L M : ℕ} {x : α} {w : Finset α → α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card+L=2*M+1) (hML : L < M) (hx : freq A x=M)
    (hlevels : ∀ b ∈ V, freq A b+r b=M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hbound : ∀ b ∈ V, freq K b ≤ r b+2)
    (hP : P ⊆ K) (hQ : Q ⊆ K \ P) (hQc : Q.card=L)
    (hhit : ∀ b ∈ V, min 2 (freq K b) ≤ freq P b)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b)) (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T=top ∨ T∈K ∨ ∃ c∈V, T=R c)
    (hassigned : ∀ i∈Q, w i∈V ∧ (i∈column K (w i) ∨ L+2 ≤ freq K (w i)))
    (hwitness : ∀ b∈V, r b<L → ∀ i∈Q, ∀ B∈A,
      x∈B → w i∉B → b∉B → i∉column K b →
      ∃ T∈K, w i∉T ∧ b∉T ∧ B∪T∉K) : False := by
  have hres : ∀ b∈V, (Q∩column K b).card ≤ r b :=
    fun b hb => two_reserve_budget_v8 hP hQ (hbound b hb) (hhit b hb)
  have hg : ∀ i∈Q, w i∈V ∧ (r (w i)<L → i∈column K (w i)) := by
    intro i hi
    obtain ⟨hw,ha⟩ := hassigned i hi
    refine ⟨hw,?_⟩
    intro hr
    rcases ha with ha | ha
    · exact ha
    · have hh := hbound (w i) hw
      omega
  have ht := schedule_transfer_from_thresholds (δ:=2) (M:=M) hAbs hK hR htop hpart hlevels hbound hassigned hwitness
  exact schedule_contradiction hF hA hsmall hsize hML hQc hx hlevels hother hres hg ht

/-- Numerical corollaries of the support bound and the pattern bound.
The support bound v21 Lemma 8.1 is a separate proof obligation. -/
theorem cp21_offset_two_exception_count (e v z : ℕ)
    (he : e ≤ 2) (hv : v ≤ 9) (hz : z+v=12) (hp : z ≤ 2^e) : e=2 := by
  interval_cases e <;> norm_num at hp <;> omega

theorem cp22_offset_three_exception_count (e v z : ℕ)
    (he : e ≤ 3) (hv : v ≤ 9) (hz : z+v=13) (hp : z ≤ 2^e) : 2 ≤ e := by
  interval_cases e <;> norm_num at hp <;> omega

#print axioms single_guard_minimal_contradiction
#print axioms high_offset_pattern_injective
#print axioms pattern_card_bound_v8
#print axioms offset_two_schedule_from_reserve
end Frankl78
