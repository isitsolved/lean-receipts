import Frankl78.MainV50

namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2200000

def singles (A : Family α) (J : Finset α) :=
  J.filter (fun i => ({i} : Finset α) ∈ occupied A J)

def low (P : Family α) (J : Finset α) :=
  P.filter (fun T => traceRankV17 J T = 1)

def fees (P : Family α) (J : Finset α) (x : α) :=
  occupied (column P x \ column (low P J) x) J

theorem occ_insert (hu : UC A) {x : α} (hx : x∈singles A J)
    {B : Finset α} (hb : B∈occupied A J) : insert x B ∈ occupied A J := by
  obtain ⟨X,hX,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  obtain ⟨T,hT,ht⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨X∪T,hu X hX T hT,?_⟩
  rw [trace_union,he,ht]
  ext i; simp

theorem avoid {c t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : c*t < (properUnselected A J Q).card)
    (W : Finset α) (hw : W ⊆ J) (hc : W.card ≤ c) :
    ∃ D∈occupied A J, (∀ i∈W, i∉D) ∧ ∃ y∈D, y∈J := by
  let P := properUnselected A J Q
  have hh := Finset.sum_le_sum (s:=W) (fun i hi => hb i (hw hi))
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  have hs : (W.biUnion (column P)).card ≤ c*t :=
    Finset.card_biUnion_le.trans (hh.trans (Nat.mul_le_mul_right _ hc))
  have hn : ¬ P ⊆ W.biUnion (column P) := fun h => not_le.mpr hp ((Finset.card_le_card h).trans hs)
  obtain ⟨T,hT,hout⟩ := Finset.not_subset.mp hn
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hT).2.1
  refine ⟨traceOf J T,Finset.mem_image.mpr ⟨T,(proper_mem_v17 hT).1,rfl⟩,?_,
    y,hy,(Finset.mem_inter.mp hy).2⟩
  exact fun i hi hit => hout (Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_filter.mpr ⟨hT,(Finset.mem_inter.mp hit).1⟩⟩)

/-- A trace missing a singleton q can only be selected at q. A second
trace avoiding q and containing a new point excludes that possibility. -/
theorem fee (hQ : ∀ i∈J, Threshold A i (Q i))
    {B : Finset α} (hb : B∈occupied A J) {x y : α} (hx : x∈B) (hy : y∈B) (hne : x≠y)
    {q : α} (hq : q∈singles A J) (hqb : q∉B) {D : Finset α} (hd : D∈occupied A J)
    (hqd : q∉D) {w : α} (hw : w∈D) (hwb : w∉B) :
    B ∈ fees (properUnselected A J Q) J x := by
  obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨d,hda,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hqj,hs⟩ := Finset.mem_filter.mp hq
  have hqt : q∉T := fun h => hqb (Finset.mem_inter.mpr ⟨h,hqj⟩)
  have hns : T∉selected J Q := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    by_cases heq : i=q
    · subst i
      have hdd : q∉d := fun h => hqd (Finset.mem_inter.mpr ⟨h,hqj⟩)
      have hsub := (hQ q hi).2.2 d hda hdd
      rw [he] at hsub
      exact hwb (Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hw).1,(Finset.mem_inter.mp hw).2⟩)
    obtain ⟨s,hsa,hse⟩ := Finset.mem_image.mp hs
    have hqs := (Finset.mem_inter.mp (show q∈traceOf J s by rw [hse]; simp)).1
    have his : i∉s := by
      intro h
      have h' : i∈traceOf J s := Finset.mem_inter.mpr ⟨h,hi⟩
      rw [hse] at h'
      exact heq (Finset.mem_singleton.mp h')
    apply hqt
    rw [←he]
    exact (hQ i hi).2.2 s hsa his hqs
  have hP : T∈properUnselected A J Q :=
    Finset.mem_filter.mpr ⟨ht,⟨x,hx⟩,fun h => hqt (h hqj),hns⟩
  refine Finset.mem_image.mpr ⟨T, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨hP,(Finset.mem_inter.mp hx).1⟩,?_⟩,rfl⟩
  intro h
  have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hr : traceRankV17 J T = (traceOf J T).card := by
    unfold traceRankV17 traceOf
    rw [Finset.inter_comm]
    rfl
  have := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  omega

theorem fee_two (hQ : ∀ i∈J, Threshold A i (Q i))
    {B : Finset α} (hb : B∈occupied A J) {x y : α} (hx : x∈B) (hy : y∈B) (hne : x≠y)
    {U : Finset α} (hu : U ⊆ singles A J) (hm : 1<(U\B).card) :
    B ∈ fees (properUnselected A J Q) J x := by
  obtain ⟨q,hq,w,hw,hne'⟩ := Finset.one_lt_card.mp hm
  obtain ⟨hqu,hqb⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hwu,hwb⟩ := Finset.mem_sdiff.mp hw
  exact fee hQ hb hx hy hne (hu hqu) hqb (Finset.mem_filter.mp (hu hwu)).2
    (by simp [hne']) (Finset.mem_singleton_self w) hwb

theorem pay {P : Family α} {x : α} {t c : ℕ}
    (ht : freq P x≤t) (hc : c ≤ (fees P J x).card) : freq (low P J) x + c ≤ t := by
  have hs : column (low P J) x ⊆ column P x := fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have hh : (column P x \ column (low P J) x).card + freq (low P J) x = freq P x :=
    Finset.card_sdiff_add_card_eq_card hs
  have := hc.trans (show (fees P J x).card ≤ (column P x \ column (low P J) x).card
    from Finset.card_image_le)
  omega
end Frankl78.Low51
