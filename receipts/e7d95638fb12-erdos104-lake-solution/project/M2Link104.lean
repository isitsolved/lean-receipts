import M2Budget104
import ChordDiscard104
import ChordBudgetArithmetic104

/-!
# Ordered physical records: chord-polynomial front end

Source adapter only. PolyBound is an input, not the conclusion of
actual_discard. That theorem gives exactly the retained-link part and
the squared exceptional-set estimate below.
-/
namespace Erdos104.M2
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open scoped Classical
noncomputable section

def PolyBound : Prop :=
  ∀ d D : ℕ, 0 < D → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset Point104, P.card = n →
    ∀ H : P→P→P→Prop, ∀ J : Realization ℂ H,
    T4.QE.Table J slice n → ∀ G : T4.QE.ChordLink.PolyD ℂ d,
    ∀ e : Finset (Row P), e ⊆ Sweep.records H →
    (∀ t∈e, G.f (dist2 (J.p t.1) (J.q t.2.1),dist2 (J.p t.1) (J.r t.2.2)) = 0) →
      D*e.card ≤ 2*n^2

/-- 'A0.chord' and 'Chords.dist2' both reduce to the same split product. -/
theorem single_from_link (price : PolyBound) : SingleBound := by
  intro d D hD
  obtain ⟨N,b⟩ := price d D hD
  refine ⟨N,?_⟩
  intro n hn P cp H J tb f planeF nz e sub eq
  exact b n hn P cp H J tb ⟨f,planeF,nz⟩ e sub eq

/-- This uses only Table plus the common finite label set; no preliminary
diameter, row-wise goodness, disjoint-role or injective-embedding hypothesis. -/
theorem genuine_discard {d n : ℕ} (G : T4.QE.ChordLink.PolyD ℂ d)
    {P : Finset Point104} (cp : P.card = n)
    {H : P→P→P→Prop} {J : Realization ℂ H} (tb : T4.QE.Table J slice n)
    (e : Finset (Row P)) (sub : e ⊆ Sweep.records H)
    (eqG : ∀ t∈e, G.f (dist2 (J.p t.1) (J.q t.2.1),dist2 (J.p t.1) (J.r t.2.2)) = 0) :
    ∃ kept : Finset (Row P), kept ⊆ e ∧
      (∀ t∈kept, T4.QE.ChordLink.rel G (J.p t.1) (J.q t.2.1) (J.r t.2.2)) ∧
      (e \ kept).card^2 ≤ 27*(d+1)^2*n^3 := by
  classical
  have h (t : Row P) (ht : t∈e) : H t.1 t.2.1 t.2.2 :=
    (Finset.mem_filter.mp (sub ht)).2
  have card : (Finset.univ : Finset ↥P).card ≤ n := by
    exact Nat.le_of_eq ((Finset.card_univ.trans (Fintype.card_coe P)).trans cp)
  obtain ⟨pj,qj,rj⟩ := tb.sep.inj
  refine T4.QE.ChordLink.actual_discard G Finset.univ Finset.univ Finset.univ
    J.p J.q J.r pj qj rj e (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2)
    ?_ ?_ ?_ ?_ eqG n card card card
  · rintro ⟨x,y,z⟩ ha ⟨u,v,w⟩ hb hab
    change (x,y) = (u,v) at hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
    exact Prod.ext rfl (Prod.ext rfl (tb.lat.z (h _ ha) (h _ hb)))
  · rintro ⟨x,y,z⟩ ha ⟨u,v,w⟩ hb hab
    change (x,z) = (u,w) at hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
    exact Prod.ext rfl (Prod.ext (tb.lat.y (h _ ha) (h _ hb)) rfl)
  · rintro ⟨x,y,z⟩ ha ⟨u,v,w⟩ hb hab
    change (y,z) = (v,w) at hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
    exact Prod.ext (tb.lat.x (h _ ha) (h _ hb)) rfl
  · intro t ht
    exact ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,
      J.c t.1 t.2.1 t.2.2,J.tri t.1 t.2.1 t.2.2 (h t ht)⟩

/-- Remaining kept-link incidence input. In particular the threshold is
uniform in G of degree ≤ d and chosen before the table. -/
def RetainedBound : Prop :=
  ∀ d D : ℕ, 0 < D → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset Point104, P.card = n →
    ∀ H : P→P→P→Prop, ∀ J : Realization ℂ H,
    T4.QE.Table J slice n → ∀ G : T4.QE.ChordLink.PolyD ℂ d,
    ∀ e : Finset (Row P), e ⊆ Sweep.records H →
    (∀ t∈e, T4.QE.ChordLink.rel G (J.p t.1) (J.q t.2.1) (J.r t.2.2)) →
      D*e.card ≤ n^2

theorem poly_of_retained (price : RetainedBound) : PolyBound := by
  intro d D hD
  obtain ⟨N,b⟩ := price d D hD
  refine ⟨max N (D*D*(27*(d+1)^2)),?_⟩
  intro n hn P cp H J tb G e sub eq
  obtain ⟨kept,inc,rel,loss⟩ := genuine_discard G cp tb e sub eq
  have fit := b n (le_trans (Nat.le_max_left _ _) hn) P cp H J tb G kept
    (Finset.Subset.trans inc sub) rel
  exact Erdos104M0.ChordBudgetArithmetic.combine
    (le_trans (Nat.le_max_right _ _) hn) loss fit
    ((Finset.card_sdiff_add_card_eq_card inc).symm.trans (Nat.add_comm _ _))

theorem single_of_retained (price : RetainedBound) : SingleBound :=
  single_from_link (poly_of_retained price)

end
end Erdos104.M2
