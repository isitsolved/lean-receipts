import Frankl78.CrownZeroScalar

/-! V23: the shared-sink branch of Lemma 9.1, on actual physical members.
The cap is tracked on every coordinate, including coordinates not active in a
retained subfamily. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Exact incidence on a disjoint union of physical families. -/
theorem sink_freq_disjoint_v23 {X Y : Family α} (h : Disjoint X Y) (x : α) :
    freq (X∪Y) x = freq X x + freq Y x := by
  have hi : X∩Y=∅ := by
    ext T
    simp only [Finset.mem_inter,Finset.not_mem_empty,iff_false]
    rintro ⟨hX,hY⟩
    exact (Finset.disjoint_left.mp h) hX hY
  have hh := freq_union_inter X Y x
  rw [hi] at hh
  simpa [freq,column] using hh

/-- Two independent nonempty fibres which absorb G each have a top containing
all active G coordinates. -/
theorem sink_fibre_top_v23 {G X : Family α} (hX : UC X) (hN : X.Nonempty)
    (hAbs : Absorbs G X) : ∃ M∈X, ∀ y, Active G y → y∈M := by
  obtain ⟨T,hT⟩ := hN
  obtain ⟨M,hM,_,hmax⟩ := exists_join_bound hX T hT X (fun _ h=>h)
  refine ⟨M,hM,?_⟩
  intro y hy
  obtain ⟨B,hB,hyB⟩ := hy
  exact hmax (B∪M) (hAbs B hB M hM) (Finset.mem_union.mpr (Or.inl hyB))

theorem sink_fibre_top_hit_v23 {X : Family α} {M : Finset α} {x : α}
    (hM : M∈X) (hx : x∈M) : 1≤freq X x :=
  freq_pos_of_active ⟨M,hM,hx⟩

/-- A fibre with exactly one anchor occurrence forces every operand to
contain a G-supported point omitted by some anchor-bearing G member. -/
theorem sink_unique_top_forcing_v23 {G X : Family α} {M B T : Finset α} {x y : α}
    (hAbs : Absorbs G X) (hM : M∈X) (hxM : x∈M) (hyM : y∈M)
    (h1 : freq X x=1) (hB : B∈G) (hxB : x∈B) (hyB : y∉B) (hT : T∈X) : y∈T := by
  classical
  let J := column X x
  have hMJ : M∈J := Finset.mem_filter.mpr ⟨hM,hxM⟩
  have hBJ : B∪T∈J := Finset.mem_filter.mpr
    ⟨hAbs B hB T hT,Finset.mem_union.mpr (Or.inl hxB)⟩
  have hc : J.card=1 := h1
  obtain ⟨U,hU⟩ := Finset.card_eq_one.mp hc
  have he : B∪T=M := by
    rw [hU] at hMJ hBJ
    have h1' : M=U := Finset.mem_singleton.mp hMJ
    have h2' : B∪T=U := Finset.mem_singleton.mp hBJ
    exact h2'.trans h1'.symm
  have hy : y∈B∪T := he.symm ▸ hyM
  exact (Finset.mem_union.mp hy).resolve_left hyB

/-- Reusable two-fibre deletion lemma. Its outside-G bound and availability
are explicit; both are proved below for the shared-sink geometry. -/
theorem sink_two_fibre_packet_v23 {F G X Y : Family α} {k : ℕ}
    (hmin : CardMinimal F) (hsize : F.card=2*k+1) (hk : 10≤k)
    (hcap : ∀ y, freq F y≤k) (hX : UC X) (hY : UC Y)
    (hXN : X.Nonempty) (hYN : Y.Nonempty)
    (hGX : Absorbs G X) (hGY : Absorbs G Y)
    (hXY : Disjoint X Y) (hsub : X∪Y⊆F)
    (hwidth : 5≤(X∪Y).card ∧ (X∪Y).card≤6)
    (hS : UC (F\(X∪Y))) (hGsub : G⊆F\(X∪Y))
    (hoperand : ∀ x, OperandClass (F\(X∪Y)) (fun B=>B∈G ∧ x∈B))
    (houtside : ∀ y, ¬Active G y → freq (F\(X∪Y)) y≤k+2-(X∪Y).card)
    (havailable : ∀ x, freq (F\(X∪Y)) x=k-2 →
       (X∪Y).card-4≤freq G x) : False := by
  classical
  let D := X∪Y
  let S := F\D
  let u := D.card
  have hu : 5≤u ∧ u≤6 := hwidth
  have hs : S.card+u=F.card := Finset.card_sdiff_add_card_eq_card hsub
  have hsmall : S.card<F.card := by omega
  have hS2 : 2≤S.card := by omega
  obtain ⟨MX,hMX,hMXG⟩ := sink_fibre_top_v23 hX hXN hGX
  obtain ⟨MY,hMY,hMYG⟩ := sink_fibre_top_v23 hY hYN hGY
  have hsplit : ∀ y, freq S y+freq X y+freq Y y=freq F y := by
    intro y
    have h := freq_sdiff_exact_v8 hsub y
    rw [sink_freq_disjoint_v23 hXY y] at h
    rw [Nat.add_assoc]; exact h
  have hGcap : ∀ y, Active G y → freq S y≤k-2 := by
    intro y hy
    have h1 := sink_fibre_top_hit_v23 hMX (hMXG y hy)
    have h2 := sink_fibre_top_hit_v23 hMY (hMYG y hy)
    have h3 := hsplit y
    have h4 := hcap y
    omega
  have hScap : ∀ y, freq S y≤k-2 := by
    intro y
    by_cases hy : Active G y
    · exact hGcap y hy
    · have h := houtside y hy
      change freq S y≤k+2-u at h
      omega
  obtain ⟨x,hx,hhalf⟩ := half_of_not_strict (F:=S) hS (nontrivial_of_card_ge_two hS2)
    (hmin.2 S hsmall)
  have hxS : freq S x=k-2 := by have h := hScap x; omega
  have hxG : Active G x := by
    apply Classical.byContradiction; intro hn
    have h := houtside x hn
    change freq S x≤k+2-u at h
    omega
  have hfx := hsplit x
  have hcx := hcap x
  have hxX := sink_fibre_top_hit_v23 hMX (hMXG x hxG)
  have hxY := sink_fibre_top_hit_v23 hMY (hMYG x hxG)
  have h1X : freq X x=1 := by omega
  have h1Y : freq Y x=1 := by omega
  have hmiss : ∀ y, Active G y → (∃ B∈G, x∈B ∧ y∉B) → freq S y≤k-u := by
    intro y hy hm
    obtain ⟨B,hB,hBx,hBy⟩ := hm
    have hallX : ∀ T∈X,y∈T := fun T hT=>sink_unique_top_forcing_v23
      hGX hMX (hMXG x hxG) (hMXG y hy) h1X hB hBx hBy hT
    have hallY : ∀ T∈Y,y∈T := fun T hT=>sink_unique_top_forcing_v23
      hGY hMY (hMYG x hxG) (hMYG y hy) h1Y hB hBx hBy hT
    have hEX : column X y=X := by
      ext T; simp only [column,Finset.mem_filter]; exact ⟨And.left,fun ht=>⟨ht,hallX T ht⟩⟩
    have hEY : column Y y=Y := by
      ext T; simp only [column,Finset.mem_filter]; exact ⟨And.left,fun ht=>⟨ht,hallY T ht⟩⟩
    have h1 := hsplit y
    unfold freq at h1
    rw [hEX,hEY] at h1
    change freq S y+X.card+Y.card=freq F y at h1
    have h2 := Finset.card_union_of_disjoint hXY
    change u=X.card+Y.card at h2
    have h3 := hcap y
    omega
  let C : Finset α → Prop := fun B=>B∈G ∧ x∈B
  have he : S.filter C=column G x := by
    ext B
    simp only [C,column,Finset.mem_filter]
    constructor
    · rintro ⟨_,hB,hBx⟩; exact ⟨hB,hBx⟩
    · rintro ⟨hB,hBx⟩; exact ⟨hGsub hB,hB,hBx⟩
  have hav : u-4≤(S.filter C).card := by
    rw [he]; exact havailable x hxS
  obtain ⟨P,hPS,hPU,hPc,_,hfreq⟩ := safe_packet (F:=S) hS (hoperand x) (u-4) hav
  have hP2 : 2≤P.card := by omega
  have hPsmall : P.card<F.card := by omega
  apply hmin.2 P hPsmall
  refine ⟨hPU,nontrivial_of_card_ge_two hP2,?_⟩
  intro y hy
  have hmono := freq_mono hPS y
  by_cases hlow : freq S y≤k+2-u
  · omega
  · have hyG : Active G y := by
      apply Classical.byContradiction; intro hn
      exact hlow (houtside y hn)
    have hhits : ∀ T∈S,C T→y∈T := by
      intro T hT hC
      apply Classical.byContradiction; intro hn
      have h := hmiss y hyG ⟨T,hC.1,hC.2,hn⟩
      omega
    have h := hfreq y hhits
    have hmax := hScap y
    omega

/-- Proper implication as a relation on the active ground. -/
def ProperImpliesV23 (F : Family α) (p v : α) : Prop :=
  p≠v ∧ ∀ T∈F,p∈T→v∈T

def sink00V23 (F : Family α) (p q v : α) : Family α :=
  F.filter (fun T=>v∈T ∧ p∉T ∧ q∉T)
def sink10V23 (F : Family α) (p q : α) : Family α :=
  F.filter (fun T=>p∈T ∧ q∉T)
def sink01V23 (F : Family α) (p q : α) : Family α :=
  F.filter (fun T=>q∈T ∧ p∉T)

/-- Five v-pairs have upper endpoints in the 00 fibre. -/
theorem sink00_five_v23 {F : Family α} {p q v : α}
    (hp : ProperImpliesV23 F p v) (hq : ProperImpliesV23 F q v)
    (hpair : 5≤(physicalSources F v).card) : 5≤(sink00V23 F p q v).card := by
  apply le_trans hpair
  apply Finset.card_le_card_of_injOn (fun T : Finset α=>insert v T)
  · intro T hT
    obtain ⟨hTF,hTv,hins⟩ := Finset.mem_filter.mp hT
    apply Finset.mem_filter.mpr
    refine ⟨hins,by simp,?_,?_⟩
    · intro hm
      have hpt : p∈T := by simpa [hp.1] using hm
      exact hTv (hp.2 T hTF hpt)
    · intro hm
      have hqt : q∈T := by simpa [hq.1] using hm
      exact hTv (hq.2 T hTF hqt)
  · intro T hT U hU he
    have h1 := (Finset.mem_filter.mp hT).2.1
    have h2 := (Finset.mem_filter.mp hU).2.1
    have h := congrArg (fun B : Finset α=>B.erase v) he
    simpa [h1,h2] using h

/-- Each physical p-pair uses a unique singleton fibre member: its lower
endpoint if q is present, its upper endpoint otherwise. -/
theorem sink_singletons_five_v23 {F : Family α} {p q : α} (hpq : p≠q)
    (hpair : 5≤(physicalSources F p).card) :
    5≤(sink10V23 F p q∪sink01V23 F p q).card := by
  classical
  apply le_trans hpair
  apply Finset.card_le_card_of_injOn (fun T : Finset α=>if q∈T then T else insert p T)
  · intro T hT
    obtain ⟨hTF,hTp,hins⟩ := Finset.mem_filter.mp hT
    by_cases hq : q∈T
    · simp only [if_pos hq]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTF,hq,hTp⟩))
    · simp only [if_neg hq]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hins,by simp,by simpa [Finset.mem_insert,Ne.symm hpq] using hq⟩))
  · intro A hA B hB he
    have ha := (Finset.mem_filter.mp hA).2.1
    have hb := (Finset.mem_filter.mp hB).2.1
    have hc := congrArg (fun T : Finset α=>T.erase p) he
    by_cases hqa : q∈A <;> by_cases hqb : q∈B <;>
      simpa [hqa,hqb,ha,hb] using hc

/-- No shared sink when the frequency span is at most eight. The only
upstream nontrivial dependency is the already stated five-pair lemma. -/
theorem root_no_shared_sink_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p q v : α} (hpq : p≠q)
    (hp : Active F p) (hq : Active F q)
    (himp : ProperImpliesV23 F p v) (hjmp : ProperImpliesV23 F q v) : False := by
  classical
  let C := sink00V23 F p q v
  let X := sink10V23 F p q
  let Y := sink01V23 F p q
  let G := lower F v
  let D := X∪Y
  let S := F\D
  have hv : Active F v := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,himp.2 T hT hpT⟩
  have hv5 := root_pairs R v hv
  rw [←sources_eq_doubles] at hv5
  have hc5 : 5≤C.card := sink00_five_v23 himp hjmp hv5
  have hp5 := root_pairs R p hp
  rw [←sources_eq_doubles] at hp5
  have hu5 : 5≤D.card := sink_singletons_five_v23 hpq hp5
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hU).2.2 (Finset.mem_filter.mp hT).2.1
  have hCX : Disjoint C X := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hT).2.2.1 (Finset.mem_filter.mp hU).2.1
  have hCY : Disjoint C Y := by
    apply Finset.disjoint_left.mpr
    intro T hT hU
    exact (Finset.mem_filter.mp hT).2.2.2 (Finset.mem_filter.mp hU).2.1
  have hD : D⊆column F v := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT|hT
    · obtain ⟨hTF,ht,_⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hTF,himp.2 T hTF ht⟩
    · obtain ⟨hTF,ht,_⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hTF,hjmp.2 T hTF ht⟩
  have hsub : D⊆F := fun T hT=>(Finset.mem_filter.mp (hD hT)).1
  have hDX : column F v\column F q=C∪X := by
    ext T
    simp only [C,X,sink00V23,sink10V23,column,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨⟨hT,hvT⟩,hn⟩
      have hqT : q∉T := fun h=>hn ⟨hT,h⟩
      by_cases hpT : p∈T
      · exact Or.inr ⟨hT,hpT,hqT⟩
      · exact Or.inl ⟨hT,hvT,hpT,hqT⟩
    · rintro (⟨hT,hvT,_,hn⟩|⟨hT,hpT,hn⟩)
      · exact ⟨⟨hT,hvT⟩,fun h=>hn h.2⟩
      · exact ⟨⟨hT,himp.2 T hT hpT⟩,fun h=>hn h.2⟩
  have hDY : column F v\column F p=C∪Y := by
    ext T
    simp only [C,Y,sink00V23,sink01V23,column,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨⟨hT,hvT⟩,hn⟩
      have hpT : p∉T := fun h=>hn ⟨hT,h⟩
      by_cases hqT : q∈T
      · exact Or.inr ⟨hT,hqT,hpT⟩
      · exact Or.inl ⟨hT,hvT,hpT,hqT⟩
    · rintro (⟨hT,hvT,hn,_⟩|⟨hT,hqT,hn⟩)
      · exact ⟨⟨hT,hvT⟩,fun h=>hn h.2⟩
      · exact ⟨⟨hT,hjmp.2 T hT hqT⟩,fun h=>hn h.2⟩
  have hqsub : column F q⊆column F v := by
    intro T hT; obtain ⟨hTF,hqT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTF,hjmp.2 T hTF hqT⟩
  have hpsub : column F p⊆column F v := by
    intro T hT; obtain ⟨hTF,hpT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨hTF,himp.2 T hTF hpT⟩
  have hxgap := Finset.card_sdiff_add_card_eq_card hqsub
  have hygap := Finset.card_sdiff_add_card_eq_card hpsub
  rw [hDX,Finset.card_union_of_disjoint hCX] at hxgap
  rw [hDY,Finset.card_union_of_disjoint hCY] at hygap
  change C.card+X.card+freq F q=freq F v at hxgap
  change C.card+Y.card+freq F p=freq F v at hygap
  have hpmin := R.zLeast p hp
  have hqmin := R.zLeast q hq
  have hzh : freq F R.z=R.h := (upper_card F R.z).symm
  have hvc := root_cap R v
  have hx3 : X.card≤3 := by omega
  have hy3 : Y.card≤3 := by omega
  have hu : D.card=X.card+Y.card := Finset.card_union_of_disjoint hXY
  have hu6 : D.card≤6 := by omega
  have hXN : X.Nonempty := Finset.card_pos.mp (by omega)
  have hYN : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro T hTC hTD
    rcases Finset.mem_union.mp hTD with hTX|hTY
    · exact (Finset.disjoint_left.mp hCX) hTC hTX
    · exact (Finset.disjoint_left.mp hCY) hTC hTY
  have hCDsub : C∪D⊆column F v := by
    intro T hT
    rcases Finset.mem_union.mp hT with hTC|hTD
    · obtain ⟨hTF,hvT,_,_⟩ := Finset.mem_filter.mp hTC
      exact Finset.mem_filter.mpr ⟨hTF,hvT⟩
    · exact hD hTD
  have h10 := Finset.card_le_card hCDsub
  rw [Finset.card_union_of_disjoint hCD] at h10
  change C.card+D.card≤freq F v at h10
  have hk : 10≤R.k := by omega
  have hX : UC X := by
    intro A hA B hB
    obtain ⟨hAF,hAp,hAq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBp,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAp,hAq,hBq]⟩
  have hY : UC Y := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAp⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBp⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAq,hAp,hBp]⟩
  have hGX : Absorbs G X := by
    intro A hA B hB
    obtain ⟨hAF,hAv⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBp,hBq⟩ := Finset.mem_filter.mp hB
    have hAq : q∉A := fun h=>hAv (hjmp.2 A hAF h)
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBp,hAq,hBq]⟩
  have hGY : Absorbs G Y := by
    intro A hA B hB
    obtain ⟨hAF,hAv⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBp⟩ := Finset.mem_filter.mp hB
    have hAp : p∉A := fun h=>hAv (himp.2 A hAF h)
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBq,hAp,hBp]⟩
  have hSiff : ∀ T, T∈S ↔ T∈F ∧ (p∈T↔q∈T) := by
    intro T
    simp only [S,D,X,Y,sink10V23,sink01V23,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have hS : UC S := by
    intro A hA B hB
    obtain ⟨hAF,hAeq⟩ := (hSiff A).mp hA
    obtain ⟨hBF,hBeq⟩ := (hSiff B).mp hB
    refine (hSiff (A∪B)).mpr ⟨R.minimal.1.1 A hAF B hBF,?_⟩
    simp only [Finset.mem_union]; tauto
  have hGsub : G⊆S := by
    intro T hT
    obtain ⟨hTF,hTv⟩ := Finset.mem_filter.mp hT
    refine (hSiff T).mpr ⟨hTF,?_⟩
    have h1 : p∉T := fun h=>hTv (himp.2 T hTF h)
    have h2 : q∉T := fun h=>hTv (hjmp.2 T hTF h)
    tauto
  have hop : ∀ x, OperandClass S (fun T=>T∈G ∧ x∈T) := by
    intro x A hA B hB hab
    obtain ⟨_,hnot⟩ := Finset.mem_filter.mp hab.1
    have hAF := ((hSiff A).mp hA).1
    have hBF := ((hSiff B).mp hB).1
    have hA' : A∈G := Finset.mem_filter.mpr ⟨hAF,fun h=>hnot (Finset.mem_union.mpr (Or.inl h))⟩
    have hB' : B∈G := Finset.mem_filter.mpr ⟨hBF,fun h=>hnot (Finset.mem_union.mpr (Or.inr h))⟩
    rcases Finset.mem_union.mp hab.2 with h|h
    · exact Or.inl ⟨hA',h⟩
    · exact Or.inr ⟨hB',h⟩
  have hDv : column D v=D := by
    ext T
    simp only [column,Finset.mem_filter]
    exact ⟨And.left,fun ht=>⟨ht,(Finset.mem_filter.mp (hD ht)).2⟩⟩
  have hvcount := freq_sdiff_exact_v8 hsub v
  have hvcount' : freq S v+D.card=freq F v := by
    unfold freq at hvcount
    rw [hDv] at hvcount
    exact hvcount
  have hvS : freq S v≤R.k-D.card := by omega
  have hout : ∀ y, ¬Active G y → freq S y≤R.k+2-D.card := by
    intro y hy
    have hcol : column S y⊆column S v := by
      intro T hT
      obtain ⟨hTS,hyT⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_filter.mpr ⟨hTS,?_⟩
      apply Classical.byContradiction; intro hn
      exact hy ⟨T,Finset.mem_filter.mpr ⟨((hSiff T).mp hTS).1,hn⟩,hyT⟩
    have h := Finset.card_le_card hcol
    change freq S y≤freq S v at h
    omega
  have hav : ∀ x, freq S x=R.k-2 → D.card-4≤freq G x := by
    intro x hx
    have hcol : column S x⊆column G x∪column S v := by
      intro T hT
      obtain ⟨hTS,hxT⟩ := Finset.mem_filter.mp hT
      by_cases hvT : v∈T
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTS,hvT⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨((hSiff T).mp hTS).1,hvT⟩,hxT⟩))
    have h := Finset.card_le_card hcol
    have h' := Finset.card_union_le (column G x) (column S v)
    change freq S x≤(column G x∪column S v).card at h
    change (column G x∪column S v).card≤freq G x+freq S v at h'
    omega
  exact sink_two_fibre_packet_v23 R.minimal R.size hk (root_cap R) hX hY hXN hYN
    hGX hGY hXY hsub ⟨hu5,hu6⟩ hS hGsub hop hout hav

#print axioms root_no_shared_sink_v23
end Frankl78
