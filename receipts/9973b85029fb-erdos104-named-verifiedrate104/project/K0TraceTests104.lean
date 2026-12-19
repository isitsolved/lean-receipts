import K0TraceLaw104

/-! Unelaborated draft. Every limit statement has one free ultrafilter.
No test conditions on the diameter event itself are assumed. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}


variable {n : ℕ → Trace a} {U : Ultrafilter ℕ}

abbrev tol (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem via_errors (free : U.toFilter ≤ atTop) {f : ℕ → ℝ}
    (test : ∀ k, ∀ᶠ i in atTop, |f i| ≤ 2*tol k) :
    Tendsto f U.toFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have e : 2 * tol k < ε := by
    rw [tol,←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1)]
    have b := (div_lt_iff₀ ep).mp hk
    linarith
  exact ((test k).filter_mono free).mono fun i h => by
    rw [Real.dist_eq,sub_zero]
    exact h.trans_lt e

theorem drift {I : Type} [Fintype I] {p : Law I} {R S : (I → Prop) → Prop}
    {B D : I → Prop} {d η : ℝ}
    (u : classCost p R B d η) (v : classCost p S D d η)
    (x : R (fun _ => True)) (y : S (fun _ => True)) :
    |p.mass B - p.mass D| ≤ 2*η := by
  have h := abs_le.mp (u.full x)
  have k := abs_le.mp (v.full y)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem drift_event {I : Type} [Fintype I] {p : Law I} {R : (I → Prop) → Prop}
    {B E : I → Prop} {d η : ℝ}
    (u : classCost p R B d η) (x : R (fun _ => True)) (y : R E) :
    |p.mass (fun j => B j ∧ E j) - p.mass B * p.mass E| ≤ 2*η := by
  rw [show (fun j => B j ∧ E j) = (fun j => E j ∧ B j) from
    funext fun j => propext (and_comm)]
  exact u.center x E y

abbrev side (n : ℕ → Trace a) (d : Bool) (i : ℕ) : W n i → K n i := coord (n i) d
abbrev offset (n : ℕ → Trace a) (d : Bool) (i : ℕ) :=
  shift (n i).b d (n i).x

theorem allP (b : Trace a) : firstTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => True,fun _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩⟩
theorem allQ (b : Trace a) : secondTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => Iff.rfl⟩
theorem allR (b : Trace a) : thirdTest b.r (fun _ => True) :=
  ⟨fun _ => True,fun _ => Iff.rfl⟩

theorem columns (g : Reached n) (d : Bool) (q : ℚ) (nq : q ≠ 0) (k : ℕ) :
    ∀ᶠ i in atTop, Dial.Good (n i).b (n i).r (n i).D d (n i).x (q*h n i) (tol k) := by
  filter_upwards [g.check q q nq nq k] with i hi
  cases d
  · exact hi.first
  exact hi.second

structure Axis (U : Ultrafilter ℕ) (n : ℕ → Trace a)
    (o : ℕ → ℝ) (z : ∀ i, W n i → K n i) : Prop where
  qr : Agrees U (μ n) (ν n) (v n) o (h n) z z
  pr : Agrees U (prob n) (ν n) (v n) o (h n) (compose z (J n)) z
  pq : Agrees U (prob n) (μ n) (v n) o (h n) (compose z (J n)) z
  p : Against U (prob n) (μ n) (ν n) (F n) (G n) (v n) o (h n) (compose z (J n))
  q : Versus U (prob n) (ν n) (G n) (v n) o (h n) (compose z (F n))
  r : Versus U (prob n) (μ n) (F n) (v n) o (h n) (compose z (G n))

theorem axes (g : Reached n) (free : U.toFilter ≤ atTop) (d : Bool) :
    Axis U n (offset n d) (side n d) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos : ∀ᶠ i in U.toFilter, 0 < h n i := Eventually.of_forall fun i => (n i).pos
  have pf := projection U (F n)
  have pg := projection U (G n)
  constructor
  · apply Agrees.of_rational free pos
    intro b q nq
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,_,u,w⟩ := hi (b i)
    simp only [μ,ν,endpoint,pushed_mass]
    exact drift u w (allQ _) (allR _)
  · apply Agrees.of_rational free pos
    intro b q nq
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,u,_,w⟩ := hi (b i)
    simp only [ν,endpoint,pushed_mass]
    exact drift u w (allP _) (allR _)
  · apply Agrees.of_rational free pos
    intro b q nq
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,u,w,_⟩ := hi (b i)
    simp only [μ,endpoint,pushed_mass]
    exact drift u w (allP _) (allQ _)
  · apply Against.of_rational free pos pf pg
    intro b q nq B D
    unfold vanishing
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,u,_,_⟩ := hi (b i)
    exact drift_event u (allP (n i))
      ⟨fun y => B i ⟨(n i).l.q y,(n i).l.vertQ y⟩,
       fun z => D i ⟨(n i).l.r z,(n i).l.vertR z⟩,fun _ => Iff.rfl⟩
  · apply Against.one (F:=G n) (μ:=ν n)
    apply Against.of_rational free pos pg pg
    intro b q nq B D
    unfold vanishing
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,_,u,_⟩ := hi (b i)
    exact drift_event u (allQ (n i))
      ⟨fun z => B i ⟨(n i).l.r z,(n i).l.vertR z⟩ ∧
                 D i ⟨(n i).l.r z,(n i).l.vertR z⟩,fun _ => Iff.rfl⟩
  · apply Against.one (F:=F n) (μ:=μ n)
    apply Against.of_rational free pos pf pf
    intro b q nq B D
    unfold vanishing
    apply via_errors free
    intro k
    filter_upwards [columns g d q nq k] with i hi
    obtain ⟨_,_,_,u⟩ := hi (b i)
    exact drift_event u (allR (n i))
      ⟨fun y => B i ⟨(n i).l.q y,(n i).l.vertQ y⟩ ∧
                 D i ⟨(n i).l.q y,(n i).l.vertQ y⟩,fun _ => Iff.rfl⟩

theorem disks (g : Reached n) (free : U.toFilter ≤ atTop)
    (f : ∀ i, T n i → W n i) (which : f = F n ∨ f = G n) :
    TwoDisks U (endpoint n f) (v n) (m n) (-m n) (h n) (Z n) (Y n) := by
  intro b d q r nq nr
  unfold vanishing
  apply via_errors free
  intro k
  filter_upwards [g.check q r nq nr k] with i hi
  have ok : ¬Sampling.atypical (prob n i) (v n i)
      (fun e => Z n i (f i e)) (fun e => Y n i (f i e))
      ((q:ℝ)*h n i + m n i) ((r:ℝ)*h n i + -m n i) (tol k) := by
    rcases which with rfl|rfl
    · exact hi.q
    exact hi.u
  have notBad := mt (pushed_test (prob n i) (f i) (v n i) (Z n i) (Y n i)
    ((q:ℝ)*h n i + m n i) ((r:ℝ)*h n i + -m n i) (tol k)).mp ok
  rw [add_comm ((q:ℝ)*h n i),add_comm ((r:ℝ)*h n i)] at notBad
  refine le_trans ?_ (show tol k ≤ 2*tol k from by unfold tol; linarith [show 0 < 1/((k:ℝ)+1) by positivity])
  exact le_of_not_gt fun contra => notBad ⟨b i,d i,contra⟩

theorem swap_disks {law : ∀ i, Law (W n i)}
    (g : TwoDisks U law (v n) (m n) (-m n) (h n) (Z n) (Y n)) :
    TwoDisks U law (v n) (-m n) (m n) (h n) (Y n) (Z n) := by
  intro b d q r nq nr
  have e := g d b r q nr nq
  unfold vanishing at *
  apply e.congr'
  refine Eventually.of_forall fun i => ?_
  exact congrArg₂ (fun a b : ℝ => a - b)
    (congrArg (law i).mass (funext (fun _ => propext and_comm))) (mul_comm _ _)


end
end Erdos104C4.Bridge.Dial.Final

