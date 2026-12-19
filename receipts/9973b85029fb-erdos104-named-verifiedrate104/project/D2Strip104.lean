import D2Joint104
import SignedFlag104

/-! G3: the full signed mask supplies a common row estimate, also
when the first and second closest anchors at a place are different. -/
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


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster

open CapVal101
namespace Strip

variable {k h : ℕ} [DecidableEq α]
    {d : Erdos104.Anchor.Frame V A s U O k h γ}
    {S : Finset (Spot d.K)} {lo hi : Spot d.K → ℤ}
    (w : Erdos104.Anchor.Frame.Window d S lo hi)
    (cut : d.Site → Bool) (key : d.Site → Erdos104.Anchor.Frame.Name V)


abbrev Xname (_w : Erdos104.Anchor.Frame.Window d S lo hi) :=
  axisA S lo hi d.m (toFamily (functionPlaces d.K)) (Prod.fst ∘ d.p)

abbrev Yname (_w : Erdos104.Anchor.Frame.Window d S lo hi) :=
  axisB S lo hi d.m (toFamily (functionPlaces d.K)) (Prod.snd ∘ d.p)

def flag (_w : Erdos104.Anchor.Frame.Window d S lo hi)
    (key : d.Site → Erdos104.Anchor.Frame.Name V)
    (t : ↥(cells S lo hi)) (i : α) : ℝ :=
  if i∈V then d.flag key t i else 1

def take (_w : Erdos104.Anchor.Frame.Window d S lo hi)
    (cut : d.Site → Bool) (t : ↥(cells S lo hi)) := cut t.val

omit [DecidableEq α] in
theorem names (t : ↥(cells S lo hi)) {i : α} (iV:i∈V) (j : α) :
    (Xname w t i = Xname w t j ↔ d.left t (.inl i) = d.left t (.inl j)) ∧
    (Yname w t i = Yname w t j ↔ d.right t (.inl i) = d.right t (.inl j)) := by
  unfold Erdos104.Anchor.Frame.left Erdos104.Anchor.Frame.right
  rw [Erdos104.Anchor.Frame.color_eq _ iV, Erdos104.Anchor.Frame.color_eq _ iV]
  unfold Xname Yname axisA axisB placeName
  constructor <;> rw [valName_eq,valName_eq] <;> rfl

theorem flags : Flags (Xname w) (Yname w) (flag w key) := by
  constructor
  · intro t i
    by_cases h : i∈V
    · rw [flag,if_pos h]
      exact (d.real_flag key t i).elim Or.inr (fun a => .inl a.ge)
    exact .inl (le_of_eq (if_neg h).symm)
  intro t i j ei ej
  have iV : i∈V := by by_contra n; simp [flag,n] at ei
  have jV : j∈V := by by_contra n; simp [flag,n] at ej
  rw [flag,if_pos iV] at ei
  rw [flag,if_pos jV] at ej
  rw [(names w t iV j).1,(names w t iV j).2]
  exact d.common key t ei ej

theorem match_pair (t : ↥(cells S lo hi)) {i : α} (iV:i∈V) (j : α) :
    matchScore (Xname w) (Yname w) t i j = d.pair t i j := by
  simp only [matchScore,(names w t iV j).1,(names w t iV j).2]
  unfold Erdos104.Anchor.Frame.pair Erdos104.Anchor.Frame.major
    Erdos104.Anchor.Frame.minorLabel D3.edge D3.bit
  split <;> split_ifs <;> ring

def span (_w : Erdos104.Anchor.Frame.Window d S lo hi) (cut : d.Site→Bool) :=
  ∑ t∈cells S lo hi,D3.bit (cut t=true)

def debt (_w : Erdos104.Anchor.Frame.Window d S lo hi)
    (cut : d.Site→Bool) (key : d.Site→Erdos104.Anchor.Frame.Name V) :=
  ∑ ij∈(V ×ˢ V).filter (fun r=>r.1≠r.2),
    ∑ t∈cells S lo hi,D3.bit (cut t=false)*
      (d.pair t ij.1 ij.2+d.flag key t ij.1+d.flag key t ij.2)

omit [DecidableEq α] in
theorem span_eq :
    (∑t,kept (take w cut) 1 t) = span w cut := by
  unfold span
  rw [←sum_coe_sort (cells S lo hi)]
  apply sum_congr rfl
  intro t _
  by_cases h : cut t.val = true <;> simp [kept, take, D3.bit, h]

theorem debt_eq :
    (∑ ij ∈ (V ×ˢ V).filter (fun r=>r.1≠r.2),
      omission (skipped (take w cut) 1) (Xname w) (Yname w) (flag w key) ij) =
      debt w cut key := by
  apply sum_congr rfl
  intro ij he
  obtain ⟨iV,jV⟩ := mem_product.mp (mem_filter.mp he).1
  unfold omission
  rw [←sum_coe_sort (cells S lo hi)]
  apply sum_congr rfl
  intro t _
  simp only [match_pair w t iV,flag,if_pos iV,if_pos jV,skipped,take,D3.bit]
  rcases Bool.eq_false_or_eq_true (cut t.val) with h|h <;> simp [h]

def pairDebt (e : Y→α) :=
  pairFee e (skipped (take w cut) 1) (Xname w) (Yname w) (flag w key)

omit [Fintype Y] in
theorem nn (e : Y→α) (i j : Y) : 0≤pairDebt w cut key e i j :=
  (flags w key).fee_nn e (fun _ => by unfold skipped;split <;> norm_num) _ _

theorem bill (e : Y→α) (inj : Function.Injective e) (mem : ∀ i,e i∈V) :
    (∑ i, ∑ j, pairDebt w cut key e i j) ≤ debt w cut key :=
  ((flags w key).offdiag e inj V mem (wR:=skipped (take w cut) 1)
    (fun _ => by unfold skipped;split <;> norm_num)).trans_eq (debt_eq w cut key)

omit [Fintype Y] in
theorem row (D : Type) [Fintype D] (e : Y→α)
    (inj : Function.Injective e) (mem : ∀ i,e i∈V) :
    RowBound D S (meters d.K) (fun i => d.p (e i)) 1
      (span w cut) (pairDebt w cut key e) := by
  intro i a b ha hb u v
  let x := fun p => (ordAt p).ord (d.dx (e i) (e (a (u p))))
  let y := fun p => (ordAt p).ord (d.dy (e i) (e (b (v p))))
  have fx (j) := (d.separate (mem i) (mem (a j)) (inj.ne (ha j))).1
  have fy (j) := (d.separate (mem i) (mem (b j)) (inj.ne (hb j))).2
  have m := mixed_identity S lo hi d.m (toFamily (functionPlaces d.K))
    (Prod.fst ∘ d.p) (Prod.snd ∘ d.p) (e i)
    (fun p => e (a (u p))) (fun p => e (b (v p))) x y
    (fun p _ => family_at_nonzero _ p (fx _)) (fun p _ => family_at_nonzero _ p (fy _))
    (fun p hp => (w.first _ (mem i) _ (mem (a (u p))) p hp).1)
    (fun p hp => (w.second _ (mem i) _ (mem (b (v p))) p hp).1)
    (fun p hp => (w.first _ (mem i) _ (mem (a (u p))) p hp).2)
    (fun p hp => (w.second _ (mem i) _ (mem (b (v p))) p hp).2) 1
  have h := m.le.trans ((flags w key).mixed_sum (take w cut) zero_le_one
    (e i) (e ∘ a) (e ∘ b) (fun t=>u t.val.1) (fun t=>v t.val.1))
  rw [span_eq] at h
  simp only [pairDebt,pairFee,if_neg (ha _),if_neg (hb _)]
  refine le_trans ?_ h
  apply sum_le_sum
  intro p _
  change 1 * (((ordAt p).ord
    (d.dx (e i) (e (a (u p))) * d.dy (e i) (e (b (v p))))):ℝ) ≤ _
  rw [(ordAt p).prod _ _ (fx _) (fy _)]

end Strip
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Strip.row
#print axioms Erdos104C4.Bridge.Strip.bill
