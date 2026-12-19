import D2Volume104
import D2Signed104

/-! The D0 normalization uses the same records as both D2 tests, via
the identical three seats. There is no completion of the sparse table. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}



abbrev Roll (X Y Z : Type) := (_:X) × (Y×Z)

def actual (H : X→Y→Z→Prop) : Finset (Roll X Y Z) :=
  univ.sigma (fun x => FourEdge.edges H x univ univ)

theorem actual_size (H : X→Y→Z→Prop) :
    ((actual H).card:ℝ) = records univ univ univ H := by
  rw [actual,card_sigma,records]
  simp only [Nat.cast_sum]

theorem actual_mem {r : Roll X Y Z} (hr : r∈actual H) :
    H r.1 r.2.1 r.2.2 := (mem_filter.mp (mem_sigma.mp hr).2).2

theorem actual_count (P : X→Y→Z→Prop) :
    records univ univ univ (fun x y z=>H x y z ∧ P x y z) =
      ∑ r∈actual H, if P r.1 r.2.1 r.2.2 then (1:ℝ) else 0 := by
  rw [actual,sum_sigma]
  unfold records
  apply sum_congr rfl
  intro x _
  unfold FourEdge.edges
  rw [←sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext a
  simp

variable (b : Panel sl U O l γ τ M g p)

def discAt (r : Roll X Y Z) : b.base.K :=
  Triad.disc (b.base.p (l.q r.2.1)) (b.base.p (l.r r.2.2))

def book : Finset (Spot b.base.K) :=
  (receipts b.base ∪ b.base.places) ∪ (actual H).biUnion (fun r =>
      receipt (discAt b r) ∪ receipt (discAt b r - 4))

theorem book_pos : b.base.places ⊆ book b :=
  (show b.base.places ⊆ receipts b.base ∪ b.base.places from subset_union_right).trans
    subset_union_left

theorem book_fee : receipts b.base ⊆ book b :=
  (show receipts b.base ⊆ receipts b.base ∪ b.base.places from subset_union_left).trans
    subset_union_left

theorem four_off (sep : Separate l) {r : Roll X Y Z} (hr : r∈actual H) :
    discAt b r ≠ 0 ∧ discAt b r-4 ≠ 0 := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨f,g⟩ := b.base.separate (l.vertQ y) (l.vertR z) (sep.qr y z)
  refine ⟨mul_ne_zero f g,sub_ne_zero.mpr ?_⟩
  intro e
  apply b.off x y z (actual_mem hr)
  rw [←b.ground.q,←b.ground.r]
  change (b.base.v (b.base.p (l.q y)).1-b.base.v (b.base.p (l.r z)).1) *
    (b.base.v (b.base.p (l.q y)).2-b.base.v (b.base.p (l.r z)).2)=4
  simp only [←map_sub,←map_mul]
  exact (congrArg b.base.v e).trans (map_ofNat b.base.v 4)

variable {b} {S : Finset (Spot b.base.K)}

theorem book_values (sep : Separate l) (inc : book b ⊆ S)
    (r : Roll X Y Z) (hr : r∈actual H) :
    discAt b r ≠ 0 ∧ discAt b r-4 ≠ 0 ∧
    outside S (meters b.base.K) (discAt b r) ∧
    outside S (meters b.base.K) (discAt b r-4) := by
  obtain ⟨n,k⟩ := four_off b sep hr
  have f : receipt (discAt b r) ∪ receipt (discAt b r-4) ⊆ S :=
    fun _ h => inc (mem_union_right _ (mem_biUnion.mpr ⟨r,hr,h⟩))
  exact ⟨n,k,receipt_out n ((subset_union_left).trans f),
    receipt_out k ((subset_union_right).trans f)⟩

theorem disc_charge (sep : Separate l) (inc : book b ⊆ S)
    (r : Roll X Y Z) (hr : r∈actual H) :
    positive S (meters b.base.K) (discAt b r) ≤ 4*budget b.base := by
  have f := priced b.base l ((book_fee b).trans inc)
  have a := f.second r.2.1
  have d := f.third r.2.2
  change cap S _ _ (b.base.f 0 (l.q r.2.1) 0) at a
  change cap S _ _ (b.base.f 0 (l.r r.2.2) 0) at d
  rw [b.base.raw.vert 0 _ (l.vertQ r.2.1)] at a
  rw [b.base.raw.vert 0 _ (l.vertR r.2.2)] at d
  exact (paidPositive (Link.complete b.base.K S) (four_off b sep hr).1
    ((a.left.sub d.left).mul (a.right.sub d.right))).trans
      (by linarith only [charge b.base])

variable (b)

def principalMass (S : Finset (Spot b.base.K)) :=
  volumes S (meters b.base.K) (actual H) (discAt b)

def room (S : Finset (Spot b.base.K)) :=
  (∑ x∈univ, ∑ a∈FourEdge.edges H x univ univ,
    ∑ j∈S, max (((ordAt j).ord (Triad.disc (b.base.p (l.q a.1)) (b.base.p (l.r a.2)))):ℝ) 0) /
    (2*(A.card:ℝ))

theorem room_eq (sep : Separate l) (full : Complete l) (S : Finset (Spot b.base.K)) :
    room b S = principalMass b S := by
  unfold room principalMass volumes
  rw [actual_size,count_eq sep full,actual,sum_sigma]
  rfl

theorem density_eq (j : Spot b.base.K) (t : ℝ) :
    density b j t =
    rate (actual H) (meters b.base.K) (fun r => discAt b r-4) 1 j t := by
  unfold density proportion nearFour rate slab
  rw [actual_count,actual_size,one_mul]
  rfl

def shifted (a : ℝ) (j : Spot b.base.K) (t : ℝ) :=
  rate (actual H) (meters b.base.K) (discAt b) a j t

theorem principal_cap (sep : Separate l) (inc : book b ⊆ S) :
    principalMass b S ≤ (2*base γ)*b.base.S := by
  exact (volumes_le (ok b.base).le (disc_charge sep inc)).trans_eq (by unfold budget;ring)

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.disc_charge
#print axioms Erdos104C4.Bridge.room_eq
#print axioms Erdos104C4.Bridge.density_eq
