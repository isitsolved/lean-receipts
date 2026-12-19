import Frankl78.CrownPositiveRank

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators

structure RankOneKeyV26 where
  k : ℕ
  j : ℕ
  n : ℕ
  h : ℕ
  g : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  B : ℕ
  deriving DecidableEq, Repr

def rankOneDeficitV26 (u : RankOneKeyV26) : ℕ :=
  if u.j=0 then (u.k-u.h)+(u.k-u.w)
  else (u.k-5-u.h)+(u.k-u.h-u.g)+(u.k-u.w)

def rankOneImaxV26 (u : RankOneKeyV26) (L : ℕ) : ℕ :=
  u.n*(u.k-u.n)-(4*L+rankOneDeficitV26 u)

def rankOneExcessFloorV26 (B : ℕ) : ℕ := (21*B-142+35)/36

def rankOneNeedV26 (u : RankOneKeyV26) : ℕ :=
  (u.n-1)*(u.a+u.b)+u.n+3*(u.B-1)+rankOneExcessFloorV26 u.B

def rankOneLinksV26 (u : RankOneKeyV26) (L : ℕ) : Prop :=
  u.j≤L ∧ 2*L≤u.n ∧ (u.j=0→2*L+1≤u.n) ∧
    (u.j=0→u.k<u.h+5→L=0)

instance (u : RankOneKeyV26) (L : ℕ) : Decidable (rankOneLinksV26 u L) := by
  unfold rankOneLinksV26; infer_instance

/-- The four capacities use both the opposing maximum and the single joint
anchor. The permitted rank ranges retain all physical stars. -/
def rankOneFeasibleV26 (u : RankOneKeyV26) (L s p q : ℕ) : Prop :=
  let W:=u.n-2; let M:=L-u.j
  2≤s ∧ s+1≤W ∧ 1≤p ∧ 1≤q ∧ p+2≤W ∧ q+2≤W ∧ p+q≤W+s ∧
  rankFeasibleV26 W M s q p u.a ∧ rankFeasibleV26 W M s s p u.a ∧
  rankFeasibleV26 W M s p q u.b ∧ rankFeasibleV26 W M s s q u.b

instance (u : RankOneKeyV26) (L s p q : ℕ) : Decidable (rankOneFeasibleV26 u L s p q) := by
  unfold rankOneFeasibleV26; dsimp; infer_instance

def rankOneUpperV26 (u : RankOneKeyV26) (L s p q : ℕ) : ℕ :=
  let W:=u.n-2; let M:=L-u.j
  min (rankCapV26 W M s q p u.a) (rankCapV26 W M s s p u.a)+
  min (rankCapV26 W M s p q u.b) (rankCapV26 W M s s q u.b)+s

/-- A finite statement, not a Boolean flag imported from an external log.
Every individual certificate is an inhabitant of this proposition. -/
def RankOneCheckV26 (u : RankOneKeyV26) : Prop :=
  ∀ L : Fin (u.n/2+1), ∀ s : Fin (u.n-2), ∀ p q : Fin (u.n-3),
    rankOneLinksV26 u L.val → rankOneFeasibleV26 u L.val s.val p.val q.val →
    rankOneImaxV26 u L.val+rankOneUpperV26 u L.val s.val p.val q.val<rankOneNeedV26 u

instance (u : RankOneKeyV26) : Decidable (RankOneCheckV26 u) := by
  unfold RankOneCheckV26; infer_instance

variable {α : Type*} [DecidableEq α]

theorem rank_one_from_geometry_v26 {u : RankOneKeyV26} {X T : Finset α}
    {P Q J Tail : Family α} {L I : ℕ}
    (hc : RankOneCheckV26 u) (hX : X.card=u.n-2)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hT : T⊆X)
    (hPc : P.card=u.a) (hQc : Q.card=u.b) (hBc : Tail.card=u.B)
    (hsubP : ∀ A∈P,A⊆X) (hsubQ : ∀ A∈Q,A⊆X)
    (hrP : ∀ A∈P,1≤A.card ∧ A.card+2≤X.card)
    (hrQ : ∀ A∈Q,1≤A.card ∧ A.card+2≤X.card)
    (hrT : 2≤T.card ∧ T.card+1≤X.card)
    (hJ : CrownPairsV22 X J) (hM : J.card≤L-u.j)
    (hPQ : ∀ A∈P,∀ B∈Q,singleAllowedV26 J T (A∩B))
    (hPT : ∀ A∈P,singleAllowedV26 J T (A∩T))
    (hQT : ∀ A∈Q,singleAllowedV26 J T (A∩T))
    (htU : UC Tail) (ht0 : (∅ : Finset α)∈Tail)
    (htr : ∀ A∈Tail,A≠∅→3≤A.card)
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
  obtain ⟨E,hE,hlinear⟩ := crown_tail_linear_v22 htU ht0 htr
  rw [hBc] at hE hlinear
  have hfloor : rankOneExcessFloorV26 u.B≤E := by unfold rankOneExcessFloorV26; omega
  have hneed : rankOneNeedV26 u≤I+crownRankSum P+crownRankSum Q+s := by
    unfold rankOneNeedV26 s; rw [hE] at hscore; omega
  have hi : I≤rankOneImaxV26 u L := by unfold rankOneImaxV26; omega
  have hL : L<u.n/2+1 := by have h:=hlinks.2.1; omega
  have hsl : s<u.n-2 := by unfold s; omega
  have hpl : p<u.n-3 := by unfold p; omega
  have hql : q<u.n-3 := by unfold q; omega
  have hcontra := hc ⟨L,hL⟩ ⟨s,hsl⟩ ⟨p,hpl⟩ ⟨q,hql⟩ hlinks hfeas
  change rankOneImaxV26 u L+rankOneUpperV26 u L s p q<rankOneNeedV26 u at hcontra
  omega

#print axioms rank_one_from_geometry_v26
end Frankl78
