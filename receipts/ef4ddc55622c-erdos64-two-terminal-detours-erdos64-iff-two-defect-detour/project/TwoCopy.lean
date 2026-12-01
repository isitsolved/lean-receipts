import TwoSideTests

open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

universe u
variable {V W Z : Type u} [Finite V] [Finite W]

private abbrev Bit : Type u := ULift.{u} Bool
private abbrev first : Bit.{u} := ⟨false⟩
private abbrev last : Bit.{u} := ⟨true⟩
private abbrev edgeGraph : SimpleGraph Bit.{u} := ⊤

private theorem bit_deg (v : Bit.{u}) : valence edgeGraph v = 1 := by
  rw [valence_eq_degree]
  simp [Bit,Fintype.card_ulift]

private theorem bit_path (p : edgeGraph.Walk first.{u} last) (simple : p.IsPath) : p.length=1 := by
  have upper := simple.length_lt
  have n : Fintype.card Bit.{u} = 2 := by simp [Bit]
  have low : p.length ≠ 0 := fun h => (by decide : first.{u} ≠ last) (eq_of_length_eq_zero h)
  omega

private theorem bit_absent : ¬ hasPowerCycle edgeGraph.{u} := by
  rintro ⟨k,v,p,hk,hp,len⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h q =>
    have simple := ((cons_isCycle_iff _ _).mp hp).1
    have upper := simple.length_lt
    have n : Fintype.card Bit.{u} = 2 := by simp [Bit]
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simp only [length_cons] at len
    omega

abbrev LeafGraph (B : SimpleGraph W) (b : W) := wedge edgeGraph B first b
abbrev leafVertex {b : W} : WedgeVertex Bit b := Sum.inl last
abbrev leafEnd {b : W} (y : ExceptRoot b) : WedgeVertex Bit b := Sum.inr y

theorem leaf_side (B : SimpleGraph W) {b y : W} (right : TerminalSide B b y) (db : 2 ≤ valence B b) :
    TerminalSide (LeafGraph B b) leafVertex (leafEnd ⟨y,right.distinct⟩) ∧
    1 ≤ valence (LeafGraph B b) leafVertex := by
  let yi : ExceptRoot b := ⟨y,right.distinct⟩
  let L := wedge edgeGraph B first b
  let leaf : WedgeVertex Bit b := Sum.inl last
  let endV : WedgeVertex Bit b := Sum.inr yi
  have leaf1 : 1 ≤ valence L leaf := (bit_deg last).symm.le.trans (wedge_left_degree edgeGraph B first b last)
  have dy := wedge_right_degree edgeGraph B first b yi
  have newSide : TerminalSide L leaf endV := by
    refine ⟨Sum.inr_ne_inl,right.target.trans dy,?_,?_⟩
    · rintro (v|v) vl ve
      · have eq : v=first := by
          rcases v with ⟨(_|_)⟩
          · rfl
          · exact (vl rfl).elim
        subst v
        have cap := wedge_root_degree edgeGraph B first b
        have tiny := bit_deg first.{u}
        change 3 ≤ valence (wedge edgeGraph B first b) (Sum.inl first)
        omega
      · exact (right.others v.val v.property (fun e => ve (congrArg Sum.inr (Subtype.ext e)))).trans
          (wedge_right_degree edgeGraph B first b v)
    · intro yes
      exact (wedge_cycle_from_side edgeGraph B first b yes).elim bit_absent right.noCycle
  exact ⟨newSide,leaf1⟩

theorem leaf_order (b : W) : Nat.card (WedgeVertex Bit.{u} b) = Nat.card W + 1 := by
  have space := wedge_order (V:=Bit.{u}) b
  have card : Nat.card Bit.{u} = 2 := by simp [Bit,Nat.card_eq_fintype_card]
  omega

omit [Finite W] in
theorem leaf_path (B : SimpleGraph W) {b : W} (y : ExceptRoot b)
    (q : (LeafGraph B b).Walk leafVertex (leafEnd y)) (hq : q.IsPath) :
    ∃ r : B.Walk b y.val, r.IsPath ∧ r.length+1=q.length := by
  obtain ⟨e,r,he,hr,paths⟩ := wedge_terminal_split edgeGraph B first b last y q hq
  have one := bit_path e he
  exact ⟨r,hr,by omega⟩

/-- Joining both pairs of corresponding terminals by edges forces the
sum of two terminal path lengths plus two to be a power of two. -/
theorem two_join_sum (A : SimpleGraph V) (B : SimpleGraph W) (G : SimpleGraph Z)
    {a x : V} {b y : W} (left : TerminalSide A a x) (right : TerminalSide B b y)
    (da : 2 ≤ valence A a) (db : 2 ≤ valence B b)
    (small : Nat.card V + Nat.card W < Nat.card Z) (minimal : smaller_graphs_have_cycle G) :
    ∃ k ≥ 2, ∃ (l : A.Walk a x) (r : B.Walk b y), l.IsPath ∧ r.IsPath ∧ l.length+r.length+2=2^k := by
  let yi : ExceptRoot b := ⟨y,right.distinct⟩
  let L := LeafGraph B b
  obtain ⟨newSide,leaf1⟩ := leaf_side B right db
  change 1 ≤ valence L leafVertex at leaf1
  have space := leaf_order b
  have sz : Nat.card V + Nat.card (WedgeVertex Bit b) ≤ Nat.card Z := by omega
  obtain ⟨k,hk,p,q,hp,hq,len⟩ := one_join_sum A L G left newSide (by omega) sz minimal
  obtain ⟨r,hr,paths⟩ := leaf_path B yi q hq
  exact ⟨k,hk,p,r,hp,hr,by omega⟩

/-- The three offsets hold for two independent sides, even if they are
nonisomorphic or have different sets of terminal path lengths. -/
theorem mixed_sum_tests (A : SimpleGraph V) (B : SimpleGraph W) (G : SimpleGraph Z)
    {a x : V} {b y : W} (left : TerminalSide A a x) (right : TerminalSide B b y)
    (da : 2 ≤ valence A a) (db : 2 ≤ valence B b)
    (small : Nat.card V + Nat.card W < Nat.card Z) (minimal : smaller_graphs_have_cycle G) :
    ∀ d ≤ 2, ∃ i ∈ lengths A a x, ∃ j ∈ lengths B b y, ∃ k ≥ 2, i+j+d = 2^k := by
  intro d hd
  have spec : ∃ k ≥ 2, ∃ (p : A.Walk a x) (q : B.Walk b y), p.IsPath ∧ q.IsPath ∧ p.length+q.length+d = 2^k := by
    interval_cases d
    · simpa using zero_join_sum A B G left right (by omega) small.le minimal
    · exact one_join_sum A B G left right (by omega) small.le minimal
    · exact two_join_sum A B G left right da db small minimal
  obtain ⟨k,hk,p,q,hp,hq,len⟩ := spec
  exact ⟨p.length,⟨p,hp,rfl⟩,q.length,⟨q,hq,rfl⟩,k,hk,len⟩

/-- The original two-copy sum test of iis:2611.00573, specialized to a
balanced cut side from Ducoffe and Dumitru's structure theorem. -/
theorem cut_side_sum_tests (A : SimpleGraph V) (G : SimpleGraph Z) (f : A ↪g G) {a x : V}
    (ne : x ≠ a) (da : 2 ≤ valence A a) (dx : 2 ≤ valence A x)
    (rest : ∀ v, v ≠ a → v ≠ x → 3 ≤ valence A v) (balanced : Nat.card Z = 2*Nat.card V+1)
    (absent : ¬ hasPowerCycle G) (minimal : smaller_graphs_have_cycle G) : sumTests (lengths A a x) := by
  have side : TerminalSide A a x := ⟨ne,dx,rest,absent_below f absent⟩
  exact mixed_sum_tests A A G side side da da (by omega) minimal

end TerminalCycles
