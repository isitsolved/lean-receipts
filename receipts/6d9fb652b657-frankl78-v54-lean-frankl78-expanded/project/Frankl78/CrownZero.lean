import Frankl78.CrownRank
set_option maxHeartbeats 3000000

/-! V21: actual-root ordinary zero-joint branch, v21 §§9.1 and 10.1.
The global crown obligation is refined into ordinary-positive and wide-span
cases. No external Boolean certificate or new axiom is used. -/
namespace Frankl78
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem root_small_span_j_zero {F : Family α} (R : Root F) (hs : R.k≤R.h+4) : R.j=0 := by
  classical
  by_contra h
  have hp : 0<(rootCommon F R.z).card := by change R.j>0; omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
  have hy' := root_common_mem.mp hy
  have hz := mem_activeGround.mpr R.zActive
  have himp : ∀ T∈F, R.z∈T → y∈T := by
    intro T hT hzT
    have hu : T.erase R.z∈upper F R.z := Finset.mem_image.mpr
      ⟨T,Finset.mem_filter.mpr ⟨hT,hzT⟩,rfl⟩
    exact (Finset.mem_erase.mp (hy'.2.2 _ hu)).2
  exact root_no_proper_implication_small_span R hs hz (mem_activeGround.mpr hy'.2.1)
    (Ne.symm hy'.1) himp

/-- The crown contributes exactly one y-bearing member to the z-free layer. -/
theorem ordinary_lower_half_column {F : Family α} (R : Root F) (hs : R.k≤R.h+4)
    {y : α} (hy : y∈activeGround F) (hne : y≠R.z)
    (hno : ∀ T∈ordinaryResidual F, ¬ (R.z∈T ∧ y∈T)) :
    freq (lower F R.z) y=freq (ordinaryResidual F) y+1 := by
  classical
  let U := activeGround F
  let C := ordinaryCrown U
  let G := ordinaryResidual F
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hcz : U.erase R.z∈C := Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨R.z,hz,rfl⟩))
  have hczF := root_ordinary_crown_subset R hs hcz
  have hycz : y∈U.erase R.z := Finset.mem_erase.mpr ⟨hne,hy⟩
  have he : column (lower F R.z) y=insert (U.erase R.z) (column G y) := by
    ext T
    constructor
    · intro hT
      have h1 := Finset.mem_filter.mp hT
      have h2 := Finset.mem_filter.mp h1.1
      by_cases hC : T∈C
      · rcases Finset.mem_insert.mp hC with htop|hcoat
        · exact False.elim (h2.2 (htop.symm ▸ hz))
        · obtain ⟨x,hx,hxT⟩ := Finset.mem_image.mp hcoat
          have hzx : R.z=x := by
            by_contra hn
            exact h2.2 (hxT ▸ Finset.mem_erase.mpr ⟨hn,hz⟩)
          subst x
          exact Finset.mem_insert.mpr (Or.inl hxT.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨h2.1,hC⟩,h1.2⟩))
    · intro hT
      rcases Finset.mem_insert.mp hT with ht|ht
      · subst T
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hczF,by simp⟩,hycz⟩
      · have h1 := Finset.mem_filter.mp ht
        have h2 := Finset.mem_sdiff.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2.1,
          fun hzT=>hno T h1.1 ⟨hzT,h1.2⟩⟩,h1.2⟩
  have hn : U.erase R.z∉column G y := by
    intro h
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hcz
  unfold freq
  rw [he,Finset.card_insert_of_not_mem hn]

/-- The ordinary zero-joint branch of §10.1, on the actual family.
This avoids the two-triple tail floor and its auxiliary finite enumeration. -/
theorem root_ordinary_zero_joint_impossible {F : Family α} (R : Root F)
    (hn13 : 13≤(activeGround F).card) (hlarge : 2*R.d+8≤R.h)
    (hs : R.k≤R.h+4) {y : α} (hy : y∈rootVarying F R.z)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hno : ∀ T∈ordinaryResidual F, ¬ (R.z∈T ∧ y∈T)) : False := by
  classical
  let U := activeGround F
  let G := ordinaryResidual F
  let z := R.z
  let n := U.card
  let P := column G z
  let Q := column G y
  let T := G.filter (fun A=>z∉A ∧ y∉A)
  let a := P.card
  let b := Q.card
  let B := T.card
  let w := freq F y
  have hzU : z∈U := mem_activeGround.mpr R.zActive
  have hyU : y∈U := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz : y≠z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hj0 := root_small_span_j_zero R hs
  have hdim := root_n_identity R
  change 13≤n at hn13
  change n=R.d+R.j+1 at hdim
  have hfreqz : a+n=R.h := by
    have h := ordinary_residual_freq R hs hzU
    rw [←upper_card F z] at h
    exact h
  have hfreqy : b+n=w := ordinary_residual_freq R hs hyU
  have hwmin : R.h≤w := by
    unfold Root.h w
    rw [upper_card]
    exact R.zLeast y (mem_activeGround.mp hyU)
  have hwcap : w≤R.k := root_cap R y
  have hpartition : G=P∪Q∪T := by
    ext A
    simp only [P,Q,T,column,Finset.mem_filter,Finset.mem_union]
    tauto
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have hp := Finset.mem_filter.mp hA
    have hq := Finset.mem_filter.mp hB
    exact hno A hp.1 ⟨hp.2,hq.2⟩
  have hPQT : Disjoint (P∪Q) T := by
    apply Finset.disjoint_left.mpr
    intro A hA hT
    have ht := Finset.mem_filter.mp hT
    rcases Finset.mem_union.mp hA with hp|hq
    · exact ht.2.1 (Finset.mem_filter.mp hp).2
    · exact ht.2.2 (Finset.mem_filter.mp hq).2
  have hcount : G.card=a+b+B := by
    rw [hpartition,Finset.card_union_of_disjoint hPQT,Finset.card_union_of_disjoint hPQ]
  have hGcard := ordinary_residual_count R hs
  change G.card+n+1=F.card at hGcard
  have hsize := R.size
  have hAcard := root_lower_card R
  have hlower := ordinary_lower_half_column R hs hyU hyz hno
  change freq (lower F R.z) y=b+1 at hlower
  have hscalar : CrownScalar R.k 0 n 0 R.h 0 w a b B := by
    refine ⟨R.kBound,by decide,hn13,?_,hwmin,hwcap,?_,?_,?_,?_,?_⟩
    · omega
    · omega
    · simp
    · omega
    · omega
    · omega
  have hp : P.Nonempty := Finset.card_pos.mp (show 0<a by omega)
  have hq : Q.Nonempty := Finset.card_pos.mp (show 0<b by omega)
  have hsub : ∀ A∈G,A⊆U := fun A hA=>crown_member_ground (Finset.mem_sdiff.mp hA).1
  have hsubP : ∀ A∈P,A⊆U := fun A hA=>hsub A (Finset.mem_filter.mp hA).1
  have hsubQ : ∀ A∈Q,A⊆U := fun A hA=>hsub A (Finset.mem_filter.mp hA).1
  have hrankP : ∀ A∈P,3≤A.card := by
    intro A hA
    have hp := Finset.mem_filter.mp hA
    apply root_nonempty_rank_three R (Finset.mem_sdiff.mp hp.1).1
    intro he; rw [he] at hp; simpa using hp.2
  have hrankQ : ∀ A∈Q,3≤A.card := by
    intro A hA
    have hq := Finset.mem_filter.mp hA
    apply root_nonempty_rank_three R (Finset.mem_sdiff.mp hq.1).1
    intro he; rw [he] at hq; simpa using hq.2
  have hcross : ∀ A∈P, ∀ D∈Q, n≤(A∪D).card+1 := by
    intro A hA D hD
    have hp := Finset.mem_filter.mp hA
    have hq := Finset.mem_filter.mp hD
    have hu := R.minimal.1.1 A (Finset.mem_sdiff.mp hp.1).1 D (Finset.mem_sdiff.mp hq.1).1
    have hC : A∪D∈ordinaryCrown U := by
      apply Classical.byContradiction; intro hn
      exact hno _ (Finset.mem_sdiff.mpr ⟨hu,hn⟩)
        ⟨Finset.mem_union.mpr (Or.inl hp.2),Finset.mem_union.mpr (Or.inr hq.2)⟩
    rcases Finset.mem_insert.mp hC with htop|hcoat
    · rw [htop]; change U.card≤U.card+1; omega
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hcoat
      rw [←he]
      exact le_of_eq (Finset.card_erase_add_one hx).symm
  have hfloor := ordinary_star_rank_floor hp hq hsubP hsubQ hrankP hrankQ hcross
    (show a≤b by omega) (show n+1≤b by omega)
  have h0G : (∅ : Finset α)∈G := by
    refine Finset.mem_sdiff.mpr ⟨R.emptyMember,?_⟩
    intro hC
    rcases Finset.mem_insert.mp hC with he|he
    · have hh := congrArg Finset.card he
      change (∅ : Finset α).card=U.card at hh
      rw [Finset.card_empty] at hh
      change 0=n at hh
      omega
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
      have hc := Finset.card_erase_add_one hx
      rw [he] at hc
      rw [Finset.card_empty] at hc
      change 1=n at hc
      omega
  have h0T : (∅ : Finset α)∈T := Finset.mem_filter.mpr ⟨h0G,by simp⟩
  have htail : 3*(B-1)≤crownRankSum T := by
    have htail3 : ∀ A∈T.erase (∅ : Finset α),3≤A.card := by
      intro A hA
      have ha := Finset.mem_erase.mp hA
      exact root_nonempty_rank_three R
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha.2).1).1 ha.1
    have hc := Finset.card_erase_add_one h0T
    have hs := crown_rank_sum_ge htail3
    have he : crownRankSum (T.erase (∅ : Finset α))=crownRankSum T := by
      unfold crownRankSum
      simpa using (Finset.sum_erase_add T (f:=fun A : Finset α=>A.card) h0T)
    rw [he] at hs
    change (T.erase (∅ : Finset α)).card+1=B at hc
    have hcard : (T.erase (∅ : Finset α)).card=B-1 := by omega
    rwa [hcard] at hs
  have hI : crownRankSum G=crownRankSum P+crownRankSum Q+crownRankSum T := by
    unfold crownRankSum
    rw [hpartition,Finset.sum_union hPQT,Finset.sum_union hPQ]
  have hcap := ordinary_residual_incidence_cap R hs hyU hyz
  change crownRankSum G+(R.k-R.h)+(R.k-w)≤n*(R.k-n) at hcap
  change (n-3)*a+3*b≤crownRankSum P+crownRankSum Q at hfloor
  exact ordinary_zero_rank_contradiction hscalar hs hcap (by omega)

/-- No joint-free ordinary crown survives, even when the anchor is any
actual lower half point (no max-threshold tie-breaking is needed). -/
theorem root_ordinary_requires_joint {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hlarge : 2*R.d+8≤R.h)
    (hs : R.k≤R.h+4) :
    ∃ y∈rootVarying F R.z, (lower F R.z).card≤2*freq (lower F R.z) y ∧
      ∃ T∈ordinaryResidual F,R.z∈T ∧ y∈T := by
  classical
  obtain ⟨y,hy,hhalf⟩ := root_lower_half R
  refine ⟨y,hy,hhalf,?_⟩
  by_contra h
  exact root_ordinary_zero_joint_impossible R hn hlarge hs hy hhalf
    (fun T hT hboth=>h ⟨T,hT,hboth⟩)

/-- The original crown branch is now split into two narrower obligations.
The other four terminal branches and SmallGround12 are still explicit. -/
structure CrownResidualV21 (α : Type*) [DecidableEq α] : Prop where
  positive : ∀ (F : Family α) (R : Root F),
    13≤(activeGround F).card → 2*R.d+8≤R.h → R.k≤R.h+4 → R.j=0 →
    ∀ y∈rootVarying F R.z, (lower F R.z).card≤2*freq (lower F R.z) y →
    (∃ T∈ordinaryResidual F,R.z∈T ∧ y∈T) → False
  wide : ∀ (F : Family α) (R : Root F),
    13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h → R.h+5≤R.k → False

theorem crown_from_residual_v21 (O : CrownResidualV21 α) (F : Family α) (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) : False := by
  by_cases hs : R.k≤R.h+4
  · obtain ⟨y,hy,hhalf,hjoint⟩ := root_ordinary_requires_joint R hn hl hs
    exact O.positive F R hn hl hs (root_small_span_j_zero R hs) y hy hhalf hjoint
  · exact O.wide F R hn hj hl (by omega)

structure OtherTerminalsV21 (α : Type*) [DecidableEq α] : Prop where
  two : ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=2 → TwoCommonScalar R.k R.d R.h R.g t → ActualSlack R t → False
  three : ∀ (F : Family α) (R : Root F) (t : ℕ),
    R.j=3 → ThreeCommonScalar R.k R.d R.h R.g t → 2≤t → False
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ),
    MiddleCommonScalar R.k R.j R.d R.h R.g t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ),
    HighCommonScalar R.k R.j R.d R.h R.g t → False

#print axioms root_ordinary_zero_joint_impossible
#print axioms root_ordinary_requires_joint
#print axioms crown_from_residual_v21
end Frankl78
