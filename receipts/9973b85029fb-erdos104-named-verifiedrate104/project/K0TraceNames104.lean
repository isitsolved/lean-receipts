import K0TraceWindow104

/-! Unelaborated. Eligible names are projections of honest witnesses
in a single closed window. No union of externally indexed sets is used. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable (U : Ultrafilter ℕ) (n : ℕ → Trace a) (k : Key n)

abbrev Name1 := Set (Space (K n))
abbrev State := CellKey (K n)
abbrev Pair := State n × State n
abbrev state := Sandwich.fine U (v n) (m n) (h n) k.1 a.t (Z n) (Y n)
abbrev zone := states U (v n) (m n) (h n) (Z n) (Y n) k.1
abbrev nameX := label U (v n) (m n) (h n) .strict (k.1+a.t) (Z n)
abbrev nameY := label U (v n) (-m n) (h n) .strict (-k.1+a.t) (Y n)
abbrev ax (i : Name1 n) := Sandwich.mass U (μ n) (fiber (nameX U n k) i)
abbrev ay (j : Name1 n) := Sandwich.mass U (μ n) (fiber (nameY U n k) j)
abbrev firstFee (q r : Space (W n)) :=
  Cheap U (prob n) (v n) (m n) (h n) k.1 (Sandwich.lift (Z n) q) (Sandwich.lift (Y n) r) (x0 n) (y0 n)
abbrev nextFee (q r : Space (W n)) :=
  Cheap U (prob n) (v n) (-m n) (h n) (-k.1) (Sandwich.lift (Y n) r) (Sandwich.lift (Z n) q) (y0 n) (x0 n)

structure Approved (q : Space (W n)) : Prop where
  here : zone U n k q = k.2
  first : firstFee U n k q q
  second : nextFee U n k q q
  left : 0 < ax U n k (nameX U n k q)
  right : 0 < ay U n k (nameY U n k q)

def xs : Set (Name1 n) := fun i => ∃ q, Approved U n k q ∧ nameX U n k q = i
def ys : Set (Name1 n) := fun j => ∃ q, Approved U n k q ∧ nameY U n k q = j

variable {U n k} {q r s : Space (W n)}

/-- Equality of fine disks identifies the strict and closed coarse disks,
not just the infinitesimally smaller limit cuts. -/
theorem coarse_names {o : ℕ → ℝ} {d : ℝ} {x y : Space (K n)}
    (e : ball U (v n) o (h n) .strict (d+a.t) x =
         ball U (v n) o (h n) .strict (d+a.t) y) :
    ball U (v n) o (h n) .strict d x = ball U (v n) o (h n) .strict d y ∧
    ball U (v n) o (h n) .closed d x = ball U (v n) o (h n) .closed d y := by
  have p := positive U n
  have g : High U (v n) o (h n) (d+a.t) (x-y) := (ball_eq (d:=.strict) p _ _).mp e
  have j := g.lower (le_add_of_nonneg_right a.lower.le)
  exact ⟨(ball_eq (d:=.strict) p _ _).mpr j,(ball_eq (d:=.closed) p _ _).mpr (j.closed p)⟩

theorem Approved.cross (b : Approved U n k q) (d : Approved U n k r) :
    firstFee U n k q r ∧ nextFee U n k q r := by
  have e := b.here.trans d.here.symm
  have i := congrArg Prod.fst e
  have j := congrArg Prod.snd e
  simp only [zone,states,label] at i j
  constructor
  · have c := b.first
    unfold firstFee Cheap outlying at c ⊢
    erw [← j]
    exact c
  have c := d.second
  unfold nextFee Cheap outlying at c ⊢
  simp only [neg_neg] at c ⊢
  rw [i]
  exact c

theorem Approved.mix (b : Approved U n k q) (d : Approved U n k r)
    (i : nameX U n k s = nameX U n k q) (j : nameY U n k s = nameY U n k r) :
    Approved U n k s := by
  have fi := coarse_names (n:=n) (U:=U) (o:=m n) (d:=k.1)
      (x:=Sandwich.lift (Z n) s) (y:=Sandwich.lift (Z n) q) i
  have fj := coarse_names (n:=n) (U:=U) (o:=-m n) (d:=-k.1)
      (x:=Sandwich.lift (Y n) s) (y:=Sandwich.lift (Y n) r) j
  obtain ⟨cx,cy⟩ := b.cross d
  refine ⟨Prod.ext (fi.2.trans (congrArg Prod.fst b.here))
      (fj.2.trans (congrArg Prod.snd d.here)),?_,?_,i.symm ▸ b.left,j.symm ▸ d.right⟩
  · unfold firstFee Cheap insideClass outlying at cx ⊢
    rw [fi.1,fj.2]
    exact cx
  unfold nextFee Cheap insideClass outlying at cy ⊢
  simp only [neg_neg] at cy ⊢
  rw [fj.1,fi.2]
  exact cy

theorem Approved.fee (b : Approved U n k q) : Fee U n k q := by
  have p := positive U n
  refine ⟨b.here,b.left.trans_le (Sandwich.mono U (μ n) ?_),
    b.right.trans_le (Sandwich.mono U (μ n) ?_),b.first,b.second⟩
  · intro i hi
    have j : i ∈ insideClass U (v n) (m n) (h n) (k.1+a.t) (Sandwich.lift (Z n) q) (Z n) := hi
    exact (inside_class p).mpr (((inside_class p).mp j).lower (le_add_of_nonneg_right a.lower.le))
  intro i hi
  have j : i ∈ insideClass U (v n) (-m n) (h n) (-k.1+a.t) (Sandwich.lift (Y n) q) (Y n) := hi
  exact (inside_class p).mpr (((inside_class p).mp j).lower (le_add_of_nonneg_right a.lower.le))

theorem Approved.equal (b : Approved U n k q) (d : Approved U n k r)
    (free : U.toFilter ≤ atTop) (z : Four U n) :
    ax U n k (nameX U n k q) = ay U n k (nameY U n k r) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  obtain ⟨cx,cy⟩ := b.cross d
  exact z.forward.exchange z.axes free (positive U n) a.lower.le cx cy
    z.reverse.checkX z.both.checkX z.reverse.xy b.left d.right

structure Names (U : Ultrafilter ℕ) (n : ℕ → Trace a) (k : Key n) where
  A : Finset (Name1 n)
  B : Finset (Name1 n)
  left : ∀ i, i ∈ A ↔ i ∈ xs U n k
  right : ∀ j, j ∈ B ↔ j ∈ ys U n k
  a0 : A.Nonempty
  b0 : B.Nonempty

theorem names (free : U.toFilter ≤ atTop) (z : Four U n) (b : Approved U n k q) :
    Nonempty (Names U n k) := by
  let : ∀ i, Nonempty (W n i) := labels n
  have p := positive U n
  have gx : ∀ i, Sandwich.Good U (μ n) (fiber (nameX U n k) i) := good_fiber free p
  have gy : ∀ j, Sandwich.Good U (μ n) (fiber (nameY U n k) j) := good_fiber free p
  have xF : (xs U n k).Finite := by
    apply (large_finite gx (fiber_disjoint _) (half_pos b.right)).subset
    rintro i ⟨r,d,rfl⟩
    exact (half_lt_self b.right).trans_eq (d.equal b free z).symm
  have yF : (ys U n k).Finite := by
    apply (large_finite gy (fiber_disjoint _) (half_pos b.left)).subset
    rintro j ⟨r,d,rfl⟩
    exact (half_lt_self b.left).trans_eq (b.equal d free z)
  exact ⟨⟨xF.toFinset,yF.toFinset,fun _ => xF.mem_toFinset,fun _ => yF.mem_toFinset,
    ⟨_,xF.mem_toFinset.mpr ⟨q,b,rfl⟩⟩,⟨_,yF.mem_toFinset.mpr ⟨q,b,rfl⟩⟩⟩⟩

theorem Names.all {i : State n} (l : Names U n k) (hi : i ∈ l.A ×ˢ l.B)
    (h : state U n k s = i) : Approved U n k s := by
  obtain ⟨u,v⟩ := mem_product.mp hi
  obtain ⟨q,b,w⟩ := (l.left _).mp u
  obtain ⟨r,d,f⟩ := (l.right _).mp v
  exact b.mix d ((congrArg Prod.fst h).trans w.symm) ((congrArg Prod.snd h).trans f.symm)

end
end Erdos104C4.Bridge.Dial.Final

