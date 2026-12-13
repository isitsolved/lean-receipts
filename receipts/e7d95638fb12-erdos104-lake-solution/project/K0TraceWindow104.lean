import K0TracePitch104
import K0Mark104
import K45Windows104

/-! Unelaborated draft. Local charges live in one window. Their Q supports
are disjoint across all depths, including arbitrarily close depths.
All masses are inner masses; complements are used only on Good sets. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable (U : Ultrafilter ℕ) (n : ℕ → Trace a)

abbrev Key := WindowKey (K n)
abbrev win := Window U (v n) (m n) (h n) (Z n) (Y n) (Z n) (Y n)
abbrev demand (k : Key n) := Sandwich.mass U (σ n) (win U n k)
abbrev x0 := compose (Z n) (J n)
abbrev y0 := compose (Y n) (J n)
abbrev bx (s : ℝ) (x : Space (K n)) := insideClass U (v n) (m n) (h n) s x (x0 n)
abbrev by0 (s : ℝ) (y : Space (K n)) := insideClass U (v n) (-m n) (h n) (-s) y (y0 n)
abbrev closedX (s : ℝ) (x : Space (K n)) :=
  fiber (label U (v n) (m n) (h n) .closed s (x0 n)) (ball U (v n) (m n) (h n) .closed s x)

structure Fee (k : Key n) (q : Space (W n)) : Prop where
  here : states U (v n) (m n) (h n) (Z n) (Y n) k.1 q = k.2
  x : 0 < Sandwich.mass U (μ n) (insideClass U (v n) (m n) (h n) k.1 (Sandwich.lift (Z n) q) (Z n))
  y : 0 < Sandwich.mass U (μ n) (insideClass U (v n) (-m n) (h n) (-k.1) (Sandwich.lift (Y n) q) (Y n))
  fee : Cheap U (prob n) (v n) (m n) (h n) k.1 (Sandwich.lift (Z n) q) (Sandwich.lift (Y n) q) (x0 n) (y0 n)
  dual : Cheap U (prob n) (v n) (-m n) (h n) (-k.1) (Sandwich.lift (Y n) q) (Sandwich.lift (Z n) q) (y0 n) (x0 n)

def Same (k : Key n) (e : Space (T n)) : Prop :=
  ∃ x y : Space (K n),
    Sandwich.lift (F n) e ∈ patch U (v n) (m n) (h n) k.1 a.t x y (Z n) (Y n) ∧
    Sandwich.lift (G n) e ∈ patch U (v n) (m n) (h n) k.1 a.t x y (Z n) (Y n)

variable {U n} {k l : Key n} {q : Space (W n)}

theorem positive (U : Ultrafilter ℕ) (n : ℕ → Trace a) :
    ∀ᶠ i in U.toFilter, 0 < h n i := Eventually.of_forall fun i => (n i).pos

theorem Fee.balance (b : Fee U n k q) (free : U.toFilter ≤ atTop) (z : Four U n) :
    Sandwich.mass U (prob n) (bx U n k.1 (Sandwich.lift (Z n) q)) =
    Sandwich.mass U (prob n) (by0 U n k.1 (Sandwich.lift (Y n) q)) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have e := z.forward.exchange z.axes free (positive U n) (le_refl (0:ℝ)) b.fee b.dual
    z.reverse.checkX z.both.checkX z.reverse.xy
  simp only [add_zero] at e
  unfold bx by0 x0 y0 insideClass
  rw [z.reverse.aligns,z.both.aligns]
  exact e b.x b.y

theorem Fee.strict (b : Fee U n k q) (free : U.toFilter ≤ atTop) :
    Sandwich.mass U (prob n) (by0 U n k.1 (Sandwich.lift (Y n) q)) <
    Sandwich.mass U (prob n) (closedX U n k.1 (Sandwich.lift (Z n) q)) := by
  let : ∀ i, Nonempty (T n i) := rows n
  have hC : Sandwich.Good U (prob n) (closedX U n k.1 (Sandwich.lift (Z n) q)) :=
    good_fiber free (positive U n) _
  have u := b.dual
  unfold Cheap outlying at u
  simp only [neg_neg] at u
  change Sandwich.mass U (prob n) (by0 U n k.1 (Sandwich.lift (Y n) q)) +
    Sandwich.mass U (prob n) (closedX U n k.1 (Sandwich.lift (Z n) q))ᶜ < 1 at u
  rw [hC.complement] at u
  linarith only [u]

theorem Fee.not_before (b : Fee U n k q) (d : Fee U n l q)
    (free : U.toFilter ≤ atTop) (z : Four U n) : ¬ k.1 < l.1 := by
  intro earlier
  have pos := positive U n
  have left : by0 U n k.1 (Sandwich.lift (Y n) q) ⊆ by0 U n l.1 (Sandwich.lift (Y n) q) :=
    fun _ x => (inside_class pos).mpr (((inside_class pos).mp x).lower (neg_le_neg earlier.le))
  have right : closedX U n l.1 (Sandwich.lift (Z n) q) ⊆ bx U n k.1 (Sandwich.lift (Z n) q) := by
    intro i hi
    have a : ClosedCut U (v n) (m n) (h n) l.1 (Sandwich.lift (x0 n) i-Sandwich.lift (Z n) q) :=
      (ball_eq (d:=.closed) pos _ _).mp hi
    exact (inside_class pos).mpr (a.above earlier)
  have u := lt_of_le_of_lt (Sandwich.mono U (prob n) left) (d.strict free)
  exact (not_lt_of_ge (b.balance free z).le) (u.trans_le (Sandwich.mono U (prob n) right))

theorem Fee.unique (b : Fee U n k q) (d : Fee U n l q)
    (free : U.toFilter ≤ atTop) (z : Four U n) : k=l := by
  have e := le_antisymm (le_of_not_gt (d.not_before b free z)) (le_of_not_gt (b.not_before d free z))
  rcases k with ⟨s,I⟩
  rcases l with ⟨t,J'⟩
  change s=t at e
  subst t
  exact congrArg (Sigma.mk s) (b.here.symm.trans d.here)

theorem Same.pays {e : Space (T n)} (w : Same U n k e) :
    Sandwich.lift (Sandwich.paired (F n) (G n)) e ∈ event U (small n) := by
  obtain ⟨x,y,i,j⟩ := w
  obtain ⟨s,hs,u⟩ := same_patch_near (positive U n) i j
  change ∀ᶠ r in U.toFilter, small n r (paired (F n) (G n) r (e r))
  filter_upwards [positive U n,u] with r hr pr
  have b : 2*(a.t*h n r) ≤ (0 : ℕ → ℝ) r + s*h n r := by
    rw [Pi.zero_apply,zero_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs.le hr.le
  exact inside_mono b pr

/-- This is a bounded, single-window accounting obligation. No global
separation, estimate on the number of depths, or asymptotic gap is in it. -/
structure LocalBill (U : Ultrafilter ℕ) (n : ℕ → Trace a) (k : Key n) where
  charged : Set (Space (W n))
  paid : Set (Space (T n))
  gc : Sandwich.Good U (μ n) charged
  gp : Sandwich.Good U (prob n) paid
  fees : ∀ q ∈ charged, Fee U n k q
  charges : ∀ e ∈ paid, Sandwich.lift (F n) e ∈ charged
  same : ∀ e ∈ paid, Same U n k e
  u : ℝ
  valid : K45.Valid (Sandwich.mass U (μ n) charged) (Sandwich.mass U (prob n) paid) (demand U n k) u

theorem bill_of_cells
    {A B : Finset (Set (Space (K n)))} {S : Finset (CellKey (K n) × CellKey (K n))}
    {α β : Set (Space (K n)) → ℝ} {Q R : CellKey (K n) → ℝ}
    {D : CellKey (K n) × CellKey (K n) → ℝ}
    (p : Set (Space (W n))) (e : Set (Space (T n)))
    (pg : Sandwich.Good U (μ n) p) (eg : Sandwich.Good U (prob n) e)
    (pf : ∀ q ∈ p, Fee U n k q)
    (ef : ∀ j ∈ e, Sandwich.lift (F n) j ∈ p)
    (es : ∀ j ∈ e, Same U n k j)
    (cells : K45.Cells A B α β Q R)
    (pairs : K45.Pairs S (fun z => (z.1.1,z.2.1)) (fun z => (z.1.2,z.2.2)) A B α Q D)
    (qsum : (∑ z ∈ A ×ˢ B, Q z) = Sandwich.mass U (μ n) p)
    (rsum : (∑ z ∈ A ×ˢ B, R z) = Sandwich.mass U (prob n) e)
    (dsum : (∑ z ∈ S, D z) = demand U n k) :
    Nonempty (LocalBill U n k) := by
  obtain ⟨u,_,h⟩ := K45.window cells pairs
  rw [qsum,rsum,dsum] at h
  exact ⟨⟨p,e,pg,eg,pf,ef,es,u,h⟩⟩


end
end Erdos104C4.Bridge.Dial.Final

