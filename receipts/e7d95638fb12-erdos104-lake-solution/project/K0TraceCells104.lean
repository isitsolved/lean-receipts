import K0TraceEligible104

/-! Unelaborated. Actual Q charge and same-cell payment sets,
the complete K45.Cells identities, and the unconditional per-pair rate. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable (U : Ultrafilter ℕ) (n : ℕ → Trace a) (k : Key n)

abbrev cell (i : State n) := fiber (state U n k) i
abbrev shared (i : State n) :=
  Sandwich.records (F n) (G n) (cell U n k i) (cell U n k i)
abbrev qwt (i : State n) := Sandwich.mass U (μ n) (cell U n k i)
abbrev swt (i : State n) := Sandwich.mass U (prob n) (shared U n k i)
abbrev portion (j : Pair n) := win U n k ∩ inBox U n k j.1 j.2
abbrev price (j : Pair n) := Sandwich.mass U (σ n) (portion U n k j)

variable {U n k}
variable (l : Names U n k)

def Names.charged := pieces (cell U n k) (l.A ×ˢ l.B)
def Names.paid := pieces (shared U n k) (l.A ×ˢ l.B)

theorem Names.xpos {i : Name1 n} (hi : i ∈ l.A) : 0 < ax U n k i := by
  obtain ⟨q,b,rfl⟩ := (l.left _).mp hi
  exact b.left

theorem Names.ypos {j : Name1 n} (hj : j ∈ l.B) : 0 < ay U n k j := by
  obtain ⟨q,b,rfl⟩ := (l.right _).mp hj
  exact b.right

theorem Names.charges (free : U.toFilter ≤ atTop) :
    Sandwich.Good U (μ n) l.charged ∧
    (∑ i ∈ l.A ×ˢ l.B, qwt U n k i) = Sandwich.mass U (μ n) l.charged := by
  let : ∀ i, Nonempty (W n i) := labels n
  have g : ∀ i, Sandwich.Good U (μ n) (cell U n k i) := fine_good free (positive U n)
  obtain ⟨b,e⟩ := disjoint_sum g (fiber_disjoint _) (l.A ×ˢ l.B)
  exact ⟨b,e.symm⟩

theorem Names.payments (z : Four U n) (free : U.toFilter ≤ atTop) :
    Sandwich.Good U (prob n) l.paid ∧
    (∑ i ∈ l.A ×ˢ l.B, swt U n k i) = Sandwich.mass U (prob n) l.paid := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have g : ∀ i, Sandwich.Good U (prob n) (shared U n k i) :=
    fun i => records_good z.forward.pf z.forward.pg
      (fine_good free pos i) (fine_good free pos i)
  have d : ∀ i j, i ≠ j → Disjoint (shared U n k i) (shared U n k j) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ u w => ne (Eq.trans (Eq.symm u.1) w.1)
  obtain ⟨b,e⟩ := disjoint_sum g d (l.A ×ˢ l.B)
  exact ⟨b,e.symm⟩

theorem Names.fee : ∀ q ∈ l.charged, Fee U n k q := by
  rintro q ⟨i,hi,x⟩
  exact (l.all (s:=q) hi x).fee

theorem Names.projects : ∀ e ∈ l.paid, Sandwich.lift (F n) e ∈ l.charged := by
  rintro e ⟨i,hi,x⟩
  exact ⟨i,hi,x.1⟩

theorem Names.same : ∀ e ∈ l.paid, Same U n k e := by
  rintro e ⟨i,_,x⟩
  let q := Sandwich.lift (F n) e
  have b : state U n k q = i := x.1
  have w : Sandwich.lift (G n) e ∈ cell U n k i := x.2
  have u : q ∈ cell U n k i := x.1
  rw [← b] at w u
  unfold cell state at w u
  rw [fiber_patch] at w u
  exact ⟨Sandwich.lift (Z n) q,Sandwich.lift (Y n) q,u,w⟩

theorem Names.cell_rates (z : Four U n) (free : U.toFilter ≤ atTop) :
    K45.Cells l.A l.B (ax U n k) (ay U n k) (qwt U n k) (swt U n k) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have gx : ∀ i, Sandwich.Good U (μ n) (fiber (nameX U n k) i) := good_fiber free pos
  have gy : ∀ i, Sandwich.Good U (μ n) (fiber (nameY U n k) i) := good_fiber free pos
  have mul (i : State n) : qwt U n k i = ax U n k i.1 * ay U n k i.2 :=
    fine_product z.reverse.xy free pos i
  have both (i : State n) (hi : i ∈ l.A ×ˢ l.B) :
      swt U n k i = qwt U n k i * ax U n k i.1 ∧
      swt U n k i = qwt U n k i * ay U n k i.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    have p : 0 < qwt U n k i :=
      (mul_pos (l.xpos hx) (l.ypos hy)).trans_eq (mul i).symm
    obtain ⟨q,hq⟩ := Sandwich.Good.witness p
    have b := l.all (s:=q) hi hq
    change state U n k q = i at hq
    subst i
    have eq : ax U n k (state U n k q).1 = ay U n k (state U n k q).2 :=
      b.equal b free z
    rw [← eq, and_self]
    unfold swt qwt shared cell state
    rw [fiber_patch]
    exact z.forward.pay free pos a.lower.le b.first z.reverse.checkX
  exact ⟨l.a0,l.b0,fun _ hi => l.xpos hi,fun _ hj => l.ypos hj,
    (disjoint_sum gx (fiber_disjoint _) l.A).2.symm.trans_le (Sandwich.cap _ _ _),
    (disjoint_sum gy (fiber_disjoint _) l.B).2.symm.trans_le (Sandwich.cap _ _ _),
    fun i _ j _ => mul (i,j),
    fun i hi j hj => (both (i,j) (mem_product.mpr ⟨hi,hj⟩)).1,
    fun i hi j hj => (both (i,j) (mem_product.mpr ⟨hi,hj⟩)).2⟩

theorem demand_price (z : Four U n) (free : U.toFilter ≤ atTop)
    {i j : State n} (g : acting U n k i j) :
    price U n k (i,j) ≤ qwt U n k i * ax U n k j.1 := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  obtain ⟨⟨q,_,hq⟩,⟨r,_,hr⟩⟩ := eligible z free g
  subst i j
  have ag : Sandwich.Good U (μ n) (cell U n k (state U n k q)) := fine_good free pos _
  have bg : Sandwich.Good U (ν n) (cell U n k (state U n k r)) := fine_good free pos _
  have e := records_transfer z.dom (cap_pos n) z.paired ag bg
  refine le_trans (Sandwich.mono U (σ n) ?_) (e.ge.trans ?_)
  · exact Set.inter_subset_right
  unfold qwt cell state
  rw [fiber_patch,fiber_patch]
  exact z.forward.price (a:=k.1) (t:=a.t)
    (x:=Sandwich.lift (Z n) q) (y:=Sandwich.lift (Y n) q) (u:=Sandwich.lift (Z n) r) (w:=Sandwich.lift (Y n) r)
    free pos z.reverse.checkX

end
end Erdos104C4.Bridge.Dial.Final

