import BridgePaths
open SimpleGraph SimpleGraph.Walk
open scoped Sym2
namespace TerminalCycles.RootedBlock
universe u
variable {V W : Type u}

private theorem other_neighbor [Finite V] {B : SimpleGraph V} {s t : V} (e : B.Adj s t)
    (ds : 2 ≤ valence B s) : ∃ v, B.Adj s v ∧ v ≠ t := by
  classical
  letI := Fintype.ofFinite (B.neighborSet s)
  have size : 1 < Fintype.card (B.neighborSet s) := by simpa [valence,Nat.card_eq_fintype_card] using ds
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card size (⟨t,e⟩ : B.neighborSet s)
  exact ⟨v.val,v.property,fun eq => hv (Subtype.ext eq)⟩

/-- Adjacent terminals with disjoint neighborhoods leave just one possible
defect after identification, at the hub itself. -/
theorem adjacent_dyadic [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W)
    {s t : V} (edge : B.Adj s t) (ds : 2 ≤ valence B s) (dt : 2 ≤ valence B t)
    (disj : ∀ v, B.Adj v s → B.Adj v t → False)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence B v)
    (half : 2 * Nat.card V ≤ Nat.card W+1)
    (absent : ¬ hasPowerCycle B) (minimal : smaller_graphs_have_cycle G) :
    ∃ k ≥ 2, ∃ p : B.Walk s t, p.IsPath ∧ p.length=2^k := by
  classical
  obtain ⟨a,sa,at'⟩ := other_neighbor edge ds
  obtain ⟨b,tb,bs⟩ := other_neighbor edge.symm dt
  let a' : Interior s t := ⟨a,sa.ne.symm,at'⟩
  let b' : Interior s t := ⟨b,bs,tb.ne.symm⟩
  let A : (identify B s t).neighborSet none := ⟨some a',Or.inl sa⟩
  let C : (identify B s t).neighborSet none := ⟨some b',Or.inr tb⟩
  have diff : A ≠ C := by
    intro same
    have e : a'=b' := Option.some.inj (congrArg Subtype.val same)
    have h : a=b := congrArg Subtype.val e
    exact disj b (h ▸ sa.symm) tb.symm
  letI := Fintype.ofFinite ((identify B s t).neighborSet none)
  have bound : 2 ≤ valence (identify B s t) none := by
    simpa [valence,Nat.card_eq_fintype_card] using Fintype.one_lt_card_iff.mpr ⟨A,C,diff⟩
  have card := identified_strictly_smaller edge.ne
  apply identification_forces_dyadic_path B s t edge.ne absent
  apply one_defect (identify B s t) G none bound _ (by omega) minimal
  rintro (_|v) h
  · exact (h rfl).elim
  · apply (ordinary v.val v.property.1 v.property.2).trans (same_degree_lower B v _)
    exact fun q => disj _ q.1 q.2

private theorem terminal_neighborhood (B : SimpleGraph V) {s t : V} (ne : s ≠ t) (i : Bool)
    {v : Bool × V} (h : (bridge B s).Adj v (i,t)) : (twins B).Adj v (i,t) := by
  rcases h with old | new
  · exact old
  · have eq : s(v,(i,t)) = link s := new.1
    rcases Sym2.eq_iff.mp eq with ⟨_,h⟩|⟨_,h⟩ <;> exact (ne (congrArg Prod.snd h).symm).elim

/-- The matching-edge construction already proves offsets one and two. -/
theorem positive_offsets [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W)
    {s t : V} (ne : s ≠ t) (ds : 2 ≤ valence B s) (dt : 2 ≤ valence B t)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence B v) (small : 2*Nat.card V < Nat.card W)
    (absent : ¬ hasPowerCycle B) (minimal : smaller_graphs_have_cycle G) :
    ∀ d ∈ ({1,2}:Set ℕ), ∃ a ∈ lengths B s t, ∃ b ∈ lengths B s t, ∃ k ≥ 2, a+b+d=2^k := by
  classical
  let K := bridge B s
  let l := leftCopy t
  let r := rightCopy t
  have sub : twins B ≤ K := le_sup_left
  have bound (z : Bool × V) : valence B z.2 ≤ valence K z := (twins_valence B z).trans (valence_mono sub z)
  have dl : 2 ≤ valence K l := dt.trans (bound l)
  have dr : 2 ≤ valence K r := dt.trans (bound r)
  have ne' : l ≠ r := fun e => Bool.false_ne_true (congrArg Prod.fst e)
  have missing : ¬ K.Adj l r := fun h => Bool.false_ne_true (terminal_neighborhood B ne true h).1
  have disj : ∀ v, K.Adj v l → K.Adj v r → False := by
    intro v h j
    exact Bool.false_ne_true ((terminal_neighborhood B ne false h).1.symm.trans (terminal_neighborhood B ne true j).1)
  have rest : ∀ v, v ≠ l → v ≠ r → 3 ≤ valence K v := by
    rintro ⟨i,v⟩ nl nr
    have vt : v ≠ t := by
      rintro rfl
      cases i
      · exact nl rfl
      · exact nr rfl
    by_cases vs : v=s
    · subst v
      have ea : K.Adj (leftCopy s) (rightCopy s) := Or.inr ⟨rfl,fun e => Bool.false_ne_true (congrArg Prod.fst e)⟩
      cases i
      · have d := gain sub _ _ (no_link B s) ea
        have lo := ds.trans (twins_valence B (leftCopy s))
        change 3 ≤ valence K (leftCopy s); omega
      · have d := gain sub _ _ (fun h => no_link B s h.symm) ea.symm
        have lo := ds.trans (twins_valence B (rightCopy s))
        change 3 ≤ valence K (rightCopy s); omega
    · exact (ordinary v vs vt).trans (bound (i,v))
  have smallK : Nat.card (Bool × V) < Nat.card W := by simpa [Nat.card_prod] using small
  have no := bridge_absent B s absent
  intro d hd
  rcases (show d=1 ∨ d=2 from hd) with rfl|rfl
  · have yes := minimal _ (identify K l r) ((identified_size l r).trans_lt smallK)
      (identified_minimum K l r missing disj dl dr rest)
    obtain ⟨k,hk,p,hp,len⟩ := identification_forces_dyadic_path K l r ne' no yes
    obtain ⟨a,ha,b,hb,size⟩ := crossing_lengths B s t p hp
    exact ⟨a,ha,b,hb,k,hk,by omega⟩
  · letI : Nonempty V := ⟨s⟩
    have yes := minimal _ (completeEdge K l r) smallK (completed_minimum K l r ne' missing dl dr rest)
    have gone : ¬ hasPowerCycle ((completeEdge K l r).deleteEdges {s(l,r)}) := by rwa [delete_completed K l r missing]
    obtain ⟨k,hk,routes⟩ := critical_edge_forces_path _ l r yes gone
    rw [delete_completed K l r missing] at routes
    obtain ⟨p,hp,len⟩ := routes
    obtain ⟨a,ha,b,hb,size⟩ := crossing_lengths B s t p hp
    exact ⟨a,ha,b,hb,k,hk,by omega⟩

/-- The full two-copy sum test of iis:2611.00573, now with no assumed sum tests. -/
theorem cut_sum_tests [Finite V] [Finite W] (B : SimpleGraph V) (G : SimpleGraph W)
    {s t : V} (ne : s ≠ t) (ds : 2 ≤ valence B s) (dt : 2 ≤ valence B t)
    (disj : ∀ v, B.Adj v s → B.Adj v t → False)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence B v) (small : 2*Nat.card V < Nat.card W)
    (absent : ¬ hasPowerCycle B) (minimal : smaller_graphs_have_cycle G) : sumTests (lengths B s t) := by
  intro d hd
  by_cases zero : d=0
  · subst d
    have dyadic : ∃ k ≥ 2, ∃ p : B.Walk s t, p.IsPath ∧ p.length=2^k := by
      by_cases edge : B.Adj s t
      · exact adjacent_dyadic B G edge ds dt disj ordinary (by omega) absent minimal
      · exact (two_terminal_lengths B G ne edge ds dt ordinary (by omega) (by omega) absent minimal).1
    obtain ⟨k,hk,p,hp,len⟩ := dyadic
    refine ⟨p.length,⟨p,hp,rfl⟩,p.length,⟨p,hp,rfl⟩,k+1,by omega,?_⟩
    rw [pow_succ]; omega
  · exact positive_offsets B G ne ds dt ordinary small absent minimal d (by change d=1 ∨ d=2; omega)

#print axioms adjacent_dyadic
#print axioms positive_offsets
#print axioms cut_sum_tests
end TerminalCycles.RootedBlock
