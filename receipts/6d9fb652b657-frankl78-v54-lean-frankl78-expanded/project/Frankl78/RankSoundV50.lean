import Frankl78.TopStarsV50
import Frankl78.RankSoundV49
import Frankl78.TailRankV50
import Frankl78.CrownPositiveBridgeV27

/-! The V49 greedy bound and V27 geometric reduction with the new tail floor. -/
namespace Frankl78.Rank50
open CrownDomain48 Rank49
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]
theorem sound {u : RankOneKeyV26} (h : check u = true) : Check u := by
  intro L s p q hlinks hfeas
  let W := u.n-2
  let M := L.val-u.j
  have hw : W = u.n-2 := rfl
  obtain ⟨hs,hs',hp,hq,hp',hq',hpq,_⟩ := hfeas
  unfold check at h
  have e := every_at h L.isLt
  simp only [hlinks,decide_true,Bool.not_true,Bool.false_or] at e
  have e1 := every_at e (show s.val-2 < u.n-2-2 by omega)
  rw [Nat.sub_add_cancel hs] at e1
  have e2 := every_at e1 (show p.val-1 < u.n-2-2 by omega)
  rw [Nat.sub_add_cancel hp] at e2
  have e3 := every_at e2 (show q.val-1 < min (u.n-2-2) (u.n-2+s.val-p.val) by omega)
  rw [Nat.sub_add_cancel hq] at e3
  have h1 := cap_le W M s.val q.val p.val u.a
  have h2 := cap_le W M s.val s.val p.val u.a
  have h3 := cap_le W M s.val p.val q.val u.b
  have h4 := cap_le W M s.val s.val q.val u.b
  change rankOneImaxV26 u L.val +
    (min (rankCapV26 W M s.val q.val p.val u.a) (rankCapV26 W M s.val s.val p.val u.a) +
     min (rankCapV26 W M s.val p.val q.val u.b) (rankCapV26 W M s.val s.val q.val u.b) +
     s.val) < need u ∨ topCase u L.val s.val p.val q.val = true
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e3
  rcases e3 with (e3|eh)|e3
  · left; omega
  · exact Or.inr eh
  · change rankOneImaxV26 u L.val + Rank49.upper W M s.val p.val q.val u.a u.b < need u at e3
    unfold Rank49.upper at e3
    left; omega

#print axioms sound
theorem geometry {u : RankOneKeyV26} {X T : Finset α}
    {P Q J Tail : Family α} {L I : ℕ}
    (hc : Check u) (hX : X.card=u.n-2)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hT : T⊆X)
    (hPc : P.card=u.a) (hQc : Q.card=u.b) (_hBc : Tail.card=u.B)
    (hsubP : ∀ A∈P,A⊆X) (hsubQ : ∀ A∈Q,A⊆X)
    (hrP : ∀ A∈P,1≤A.card ∧ A.card+2≤X.card)
    (hrQ : ∀ A∈Q,1≤A.card ∧ A.card+2≤X.card)
    (hrT : 2≤T.card ∧ T.card+1≤X.card)
    (hJ : CrownPairsV22 X J) (hM : J.card≤L-u.j)
    (hPQ : ∀ A∈P,∀ B∈Q,singleAllowedV26 J T (A∩B))
    (hPT : ∀ A∈P,singleAllowedV26 J T (A∩T))
    (hQT : ∀ A∈Q,singleAllowedV26 J T (A∩T))
    (htail : 3*(u.B-1)+tailExcess u.B≤crownRankSum Tail)
    (hlinks : rankOneLinksV26 u L)
    (hinc : I+4*L+rankOneDeficitV26 u≤u.n*(u.k-u.n))
    (hscore : (u.n-1)*(u.a+u.b)+u.n+crownRankSum Tail≤
      I+crownRankSum P+crownRankSum Q+T.card) : False := by
  classical
  obtain ⟨A,hA,hmaxA⟩ := exists_max_rank_v8 P hP
  obtain ⟨D,hD,hmaxD⟩ := exists_max_rank_v8 Q hQ
  let p:=A.card; let q:=D.card; let s:=T.card
  have hp := hrP A hA
  have hq := hrQ D hD
  have hcross := hPQ A hA D hD
  have hIS : (A∩D).card≤s := by
    unfold s
    rcases hcross with h|h|h
    · omega
    · have he := (hJ.1 _ h).2; omega
    · rw [h]
  have hsum := Finset.card_union_add_card_inter A D
  have hu := Finset.card_le_card (Finset.union_subset (hsubP A hA) (hsubQ D hD))
  have hpq : p+q≤X.card+s := by dsimp [p,q,s] at *; omega
  have h1 := rank_capacity_v26 (T:=T) (M:=L-u.j) (hsubQ D hD) hsubP hJ hM
    (fun V hV=>hPQ V hV D hD) hmaxA (fun V hV=>(hrP V hV).1) ⟨A,hA,rfl⟩
  have h2 := rank_capacity_v26 (T:=T) (M:=L-u.j) hT hsubP hJ hM
    hPT hmaxA (fun V hV=>(hrP V hV).1) ⟨A,hA,rfl⟩
  have h3 := rank_capacity_v26 (T:=T) (M:=L-u.j) (hsubP A hA) hsubQ hJ hM
    (fun V hV=>by rw [Finset.inter_comm]; exact hPQ A hA V hV)
    hmaxD (fun V hV=>(hrQ V hV).1) ⟨D,hD,rfl⟩
  have h4 := rank_capacity_v26 (T:=T) (M:=L-u.j) hT hsubQ hJ hM
    hQT hmaxD (fun V hV=>(hrQ V hV).1) ⟨D,hD,rfl⟩
  rw [hX,hPc] at h1 h2
  rw [hX,hQc] at h3 h4
  have hfeas : rankOneFeasibleV26 u L s p q := by
    dsimp only [s,p,q] at *
    refine ⟨hrT.1,by omega,hp.1,hq.1,by omega,by omega,by omega,h1.1,h2.1,h3.1,h4.1⟩
  have hmaxScore : crownRankSum P+crownRankSum Q+s≤rankOneUpperV26 u L s p q := by
    unfold rankOneUpperV26
    exact Nat.add_le_add_right (Nat.add_le_add (le_min h1.2 h2.2) (le_min h3.2 h4.2)) s
  have hneed : need u≤I+crownRankSum P+crownRankSum Q+s := by
    unfold need s
    omega
  have hi : I≤rankOneImaxV26 u L := by unfold rankOneImaxV26; omega
  have hL : L<u.n/2+1 := by have h:=hlinks.2.1; omega
  have hsl : s<u.n-2 := by unfold s; omega
  have hpl : p<u.n-3 := by unfold p; omega
  have hql : q<u.n-3 := by unfold q; omega
  have hcontra := hc ⟨L,hL⟩ ⟨s,hsl⟩ ⟨p,hpl⟩ ⟨q,hql⟩ hlinks hfeas
  change rankOneImaxV26 u L+rankOneUpperV26 u L s p q<need u ∨ topCase u L s p q = true at hcontra
  rcases hcontra with hbad | htop
  · omega
  simp only [topCase,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at htop
  obtain ⟨⟨⟨⟨hu0,hL0⟩,hs0⟩,hp0⟩,hq0⟩ := htop
  subst u
  change X.card=14 at hX
  change P.card=21 at hPc
  change Q.card=21 at hQc
  have hJ0 : J=∅ := Finset.card_eq_zero.mp (by omega)
  have hcr : ∀ A∈P,∀ B∈Q,(A∩B).card≤1 ∨ A∩B=T := by
    intro B hb C hc
    rcases hPQ B hb C hc with he|he|he
    · exact Or.inl he
    · simp [hJ0] at he
    · exact Or.inr he
  have hstar := top_stars_sharp_v50 hX hs0 hT hPc hQc
    (fun B hb=>⟨hsubP B hb,(hmaxA B hb).trans hp0.le⟩)
    (fun B hb=>⟨hsubQ B hb,(hmaxD B hb).trans hq0.le⟩)
    ⟨A,hA,hp0⟩ ⟨D,hD,hq0⟩ hcr
  change 708 ≤ I+crownRankSum P+crownRankSum Q+s at hneed
  rw [hL0] at hi
  change I≤352 at hi
  omega

#print axioms geometry
theorem impossible {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hone : (crownJointV25 F R.z y).card=1)
    (hcheck : Check (rootRankOneKeyV26 R y)) : False := by
  classical
  let U:=activeGround F
  let X:=crownExteriorV25 F R.z y
  let P0:=crownLeftV25 F R.z y
  let Q0:=crownRightV25 F R.z y
  let B0:=crownTailV25 F R.z y
  let P:=strippedV25 X P0
  let Q:=strippedV25 X Q0
  let J:=crownInteriorPairsV25 F R.z y
  let L:=(crownPairsActualV24 F).card
  let I:=crownRankSum (actualResidualV25 F)
  let u:=rootRankOneKeyV26 R y
  have hs := root_crown_span_v24 R hn hj hl
  have hz := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hX : X.card=u.n-2 := by
    have h1:=Finset.card_erase_add_one hz
    have h2:=Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyz,hyG⟩)
    change X.card+1=(U.erase R.z).card at h2
    change X.card=U.card-2
    dsimp only [U] at *; omega
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp hone
  have hC0 : C∈crownJointV25 F R.z y := by rw [hC]; simp
  let T:=X\C
  obtain ⟨hTsub,hTlo,hThi,hTrank⟩ := root_joint_rank_v26 R hyG hyz hC0
  obtain ⟨hPcard,hPgeom,hPrank⟩ := root_strip_star_v25 R hz hyG (Ne.symm hyz)
    (S:=P0) (fun A hA=>Finset.mem_filter.mp hA)
  have hQdata := root_strip_star_v25 R hyG hz hyz
    (S:=Q0) (fun A hA=>Finset.mem_filter.mp hA)
  rw [←crown_exterior_symm_v25 F R.z y] at hQdata
  obtain ⟨hQcard,hQgeom,hQrank⟩ := hQdata
  change P.card=P0.card at hPcard
  change Q.card=Q0.card at hQcard
  change ∀ A∈P,A⊆X ∧ 1≤A.card ∧ A.card+2≤X.card at hPgeom
  change ∀ A∈Q,A⊆X ∧ 1≤A.card ∧ A.card+2≤X.card at hQgeom
  change crownRankSum P0+crownRankSum P=(U.card-1)*P0.card at hPrank
  change crownRankSum Q0+crownRankSum Q=(U.card-1)*Q0.card at hQrank
  have H := root_crown_scalar_v25 R hn hj hl hy hy0 hhalf
  rw [hone] at H
  have hpos : 0<P0.card ∧ 0<Q0.card := by
    change CrownScalar R.k R.j U.card 1 R.h (if R.j=0 then 0 else R.g) (freq F y) P0.card Q0.card B0.card at H
    rcases H with ⟨hk,hj',hn',hh,hw,hkw,hr,hg,ha,hb,hB⟩
    omega
  have hpq : ∀ A∈P,∀ B∈Q,singleAllowedV26 J T (A∩B) := by
    intro A hA B hB
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B1,hB1,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨ha,haz,hay⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hb,hby,hbz⟩ := Finset.mem_filter.mp hB1
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hb).1 (Finset.mem_union.mpr (Or.inl haz)) (Finset.mem_union.mpr (Or.inr hby))
  have hpt : ∀ A∈P,singleAllowedV26 J T (A∩T) := by
    intro A hA
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ha,haz,hay⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hc,hcz,hcy⟩ := Finset.mem_filter.mp hC0
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_union.mpr (Or.inr hcz)) (Finset.mem_union.mpr (Or.inr hcy))
  have hqt : ∀ A∈Q,singleAllowedV26 J T (A∩T) := by
    intro A hA
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨ha,hay,haz⟩ := Finset.mem_filter.mp hA0
    obtain ⟨hc,hcz,hcy⟩ := Finset.mem_filter.mp hC0
    exact root_single_joint_cross_v26 R hs hC (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hc).1 (Finset.mem_union.mpr (Or.inr hcz)) (Finset.mem_union.mpr (Or.inr hcy))
  have hJ := root_crown_interior_pairs_v25 R hs y
  have hJcap := root_interior_cap_v25 R hs hj y
  have hL := root_crown_link_bound_v24 R hs
  have hL0 := root_zero_common_link_bound_v25 R hs
  have hsmall : R.j=0→R.k<R.h+5→L=0 := fun _ hh=>root_no_links_small_span_v25 R hh
  have hlinks : rankOneLinksV26 u L := ⟨hJcap.1,hL,hL0,hsmall⟩
  obtain ⟨hTU,hT0,hBrank⟩ := root_crown_tail_uc_v25 R hy hy0
  have htail : 3*(u.B-1)+tailExcess u.B≤crownRankSum B0 := by
    apply tail_floor R (T:=B0) _ hTU hT0 hBrank
    intro A hA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).1
  have hinc0 := root_crown_incidence_v25 R hs hj hy hy0
  have hinc : I+4*L+rankOneDeficitV26 u≤u.n*(u.k-u.n) := by
    by_cases h0 : R.j=0 <;> simpa [rankOneDeficitV26,u,rootRankOneKeyV26,h0,I,L] using hinc0
  have hsum := crown_full_partition_rank_v26 F R.z y
  rw [hC] at hsum
  simp only [crownRankSum,Finset.sum_singleton] at hsum
  change I=crownRankSum P0+crownRankSum Q0+C.card+crownRankSum B0 at hsum
  have hscore : (u.n-1)*(u.a+u.b)+u.n+crownRankSum B0≤
      I+crownRankSum P+crownRankSum Q+T.card := by
    change (U.card-1)*(P0.card+Q0.card)+U.card+crownRankSum B0≤
      I+crownRankSum P+crownRankSum Q+T.card
    rw [Nat.mul_add]
    change C.card+T.card=U.card at hTrank
    omega
  exact geometry hcheck hX
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hTsub
    hPcard hQcard rfl (fun A hA=>(hPgeom A hA).1) (fun A hA=>(hQgeom A hA).1)
    (fun A hA=>(hPgeom A hA).2) (fun A hA=>(hQgeom A hA).2)
    ⟨hTlo,hThi⟩ hJ hJcap.2 hpq hpt hqt htail hlinks hinc hscore

#print axioms impossible
end Frankl78.Rank50
