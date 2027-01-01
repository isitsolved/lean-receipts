import PlanarTreewidth.Part19

/-!
# Guesses and path comparisons
-/

set_option linter.unusedSectionVars false

-- Planar.MachineThresholdPrice
section
/-!
# Computing a guessed pivot threshold
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I : X → Type}
    (e : Domain x I) {ord fac : ∀ i, List (I i)} {n : X → ℕ} {z : ∀ i, Guess (I i)}

theorem guessCode_inj (i : X) : Function.Injective (e.guessCode i) := by
  rintro ⟨p,j,t⟩ ⟨q,k,u⟩ h
  obtain ⟨hp,h⟩ := pair_injective h
  obtain ⟨hj,ht⟩ := pair_injective h
  have ep : p = q := wide_injective hp
  have ej : j = k := e.inj i hj
  have et : t = u := (List.cons.inj ht).1
  rw [ep,ej,et]

theorem guess_iff :
    Can x (fun i => e.guessCode i (z i)) ↔
      Can x (fun i => wide (z i).primary) ∧ Can x (fun i => e.code i (z i).mark) ∧
        Can x (fun i => [(z i).positive]) := by
  unfold guessCode
  exact ⟨fun h => ⟨h.fst,h.snd.fst,h.snd.snd⟩,fun h => h.1.pair (h.2.1.pair h.2.2)⟩

theorem guessThreshold [∀ i, DecidableEq (I i)]
    (ho : Can x (fun i => pack (e.code i) (ord i)))
    (hz : Can x (fun i => e.guessCode i (z i))) :
    Can x (fun i => refCode ((z i).threshold (ord i))) := by
  obtain ⟨hp,hm,ht⟩ := e.guess_iff.mp hz
  have he := e.eq (fun u : Entry ord => u.arg) (a := Entry.val)
    (b := fun u => (z u.arg).mark) (Can.item x e.code ord) (hm.inEntry e.code ord)
  have hc := (ht.decides (P := fun i => (z i).positive = true) (fun _ => Iff.rfl)).ite
    (Can.const x (wide 1)) (Can.const x (wide (-1)))
  have hh : Can (entryWord x e.code ord)
      (fun u => wide (pulse (z u.arg).mark (z u.arg).positive u.val)) := by
    apply (he.ite (hc.inEntry e.code ord) (Can.const _ (wide 0))).congr
    intro u
    by_cases h : u.val = (z u.arg).mark <;> simp [h,pulse,apply_ite wide]
  exact hp.pair (ho.place (digit := fun i => pulse (z i).mark (z i).positive) 16 hh)

end Planar.Stack.Domain
end

-- Planar.MachineSlitStep
section
/-!
# Exact weighted step prices on the slit model
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {S T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {E : ∀ i, Finset (I i)} {ρ : ∀ i, I i → Bool}
    {b : ∀ i, Boundary (I i) (V i)} {z : ∀ i, Guess (I i)} {v : ∀ i, V i}

set_option maxHeartbeats 600000 in
theorem slitPrice (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (hr : Can x (fun i => h.labels.bitTable i (ρ i)))
    (hs : Can x (fun i => h.sites.subsetCode i (S i))) (ht : Can x (fun i => h.sites.subsetCode i (T i)))
    (v : ∀ i, V i) :
    Can x (fun i => refCode (((slit (m i).d (b i) (E i) (ρ i) (v i)).model
      (m i).w (m i).permit).step (S i) (T i))) := by
  let e := h.labels
  let d := h.sites.pull Sigma.fst e.outer
  obtain ⟨_,ho,hj,hk⟩ := (h.sites.boundary_iff e).mp hb
  have hh := e.bitTable_iff.mp hr
  let f := fun i j =>
    (slitAtom ((m i).d j) (decide (j ∈ E i)) (b i j).2 (ρ i j)).charge (S i) (T i) • (m i).w j
  have hc : Uniform x e.code (fun i j => refCode (f i j)) :=
    d.slitCharge (D := fun u => (m u.1).d u.2) (skip := fun u => u.2 ∈ E u.1)
    (s := fun u => (b u.1 u.2).2) (t := fun u => ρ u.1 u.2)
    (S := fun u => S u.1) (T := fun u => T u.1) (w := fun u => (m u.1).w u.2)
    h.support (e.has he) ho hj hk hh (e.lift hs) (e.lift ht) h.weights
  apply (e.refSum (f := f) hc).congr
  intro i
  rw [slit_step]
  apply congrArg refCode
  unfold Local.total
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ E i <;> simp only [f,slit,hj,decide_true,decide_false]

end Planar.Stack.LocalAccess
end

-- Planar.MachineMovementCode
section
/-!
# Reconstructing the step list from its ordered movements
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Stack.Bound
variable {X : Type} {x : X → Word} {V : X → Type} (d : Domain x V)
    [∀ i, DecidableEq (V i)] {L : ∀ i, Finset (V i)} {l : ∀ i, List (Finset (V i))}
    {p : ∀ i, List (Step (V i))}

noncomputable def traceCode (i : X) := prodCode (d.subsetCode i) (pack (d.stepCode i))

theorem readMovements (hl : Can x (fun i => d.subsetCode i (L i)))
    (hs : Can x (fun i => pack (d.subsetCode i) (l i))) :
    Can x (fun i => d.traceCode i (Movement.read (L i) (l i))) := by
  let r := fun i t => Movement.read (L i) ((l i).take t)
  let s := fun i t => d.traceCode i (r i t)
  have he : Can x (fun i => s i (Stack.count l i)) := by
    refine Can.scanList l d.subsetCode s hs (hl.pair (Can.const _ [])) ?_ ?_
    · let J := Tick (Stack.count l)
      let a := fun u : J => u.arg
      let src := fun u : J => pair (x u.arg)
        (pair (d.subsetCode u.arg (atTick l u)) (s u.arg u.time))
      have hc := Can.refl src
      unfold src at hc
      let b := d.pull a hc.fst
      have hp := hc.snd.snd
      unfold s traceCode prodCode at hp
      have hu := b.union (S := fun u : J => (r u.arg u.time).1) (T := atTick l) hp.fst hc.snd.fst
      have ht := hp.snd.append ((hp.fst.pair hu).pair (Can.const _ []))
      apply (hu.pair ht).congr
      intro u
      simp only [s,traceCode,prodCode,r,List.take_succ_eq_append_getElem u.valid,
        Movement.read_snoc,Pack.append,Pack.cons,Pack.nil,stepCode,atTick]
      rfl
    · obtain ⟨p,hp⟩ := d.listed.length
      obtain ⟨q,hq⟩ := hs.count_le
      refine ⟨2 * p + q * (2 * (2 * p + p + 1) + 1) + 1,?_⟩
      intro i t ht
      have hset (A : Finset (V i)) : (d.subsetCode i A).length ≤ p (x i).length :=
        (d.table_le i _).trans (hp i)
      have hd (e : Step (V i)) : (d.stepCode i e).length ≤
          2 * p (x i).length + p (x i).length + 1 := by
        simp only [stepCode,prodCode,length_pair]
        exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hset _)) (hset _))
      have hb := Pack.upper (d.stepCode i) (r i t).2 _ (fun e _ => hd e)
      have hn : (r i t).2.length ≤ q (x i).length := by
        rw [show r i t = Movement.read (L i) ((l i).take t) from rfl,Movement.read_length,List.length_take]
        exact (min_le_left _ _).trans (ht.trans (hq i))
      simp only [s,traceCode,prodCode,length_pair,eval_add,eval_mul,eval_num]
      exact Nat.succ_le_succ (Nat.add_le_add (Nat.mul_le_mul_left _ (hset _))
        (hb.trans (Nat.mul_le_mul_right _ hn)))
  simpa only [s,r,Stack.count,List.take_length] using he

theorem movementList (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Can x (fun i => pack (d.subsetCode i) ((p i).map (fun e => e.2 \ e.1))) := by
  apply hp.mapList d.subsetCode (fun _ e => e.2 \ e.1)
  let b := d.pull (fun u : Entry p => u.arg) (Can.outer x d.stepCode p)
  have he := Can.item x d.stepCode p
  unfold stepCode prodCode at he
  exact b.diff (S := fun u : Entry p => u.val.2) (T := fun u : Entry p => u.val.1) he.snd he.fst

end Planar.Stack.Domain
end

-- Planar.MachineMovementTest
section
/-!
# Verifying and selecting transcribed orders

The checker accepts a passage only on the actual permission predicate,
the cap of the current query, and a strict saving at the end.
-/

namespace Planar.Stack
open Planar.Sweep
variable {X Y K : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [LinearOrder K]
    {d : Domain x V} {M : ∀ i, Model (V i) K} {cap : X → K → Prop}
    {L N : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {l : ∀ i, List (Finset (V i))} {B : ∀ i, List (List (Finset (V i)))}

structure SweepTest (d : Domain x V) (M : ∀ i, Model (V i) K) (cap : X → K → Prop) : Prop where
  permit : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (D : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => d.subsetCode (arg j) (D j)) →
    Decides y (fun j => (M (arg j)).permit (D j))
  afford : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (S T : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => d.subsetCode (arg j) (S j)) →
    Can y (fun j => d.subsetCode (arg j) (T j)) →
    Decides y (fun j => cap (arg j) ((M (arg j)).step (S j) (T j)))
  cheaper : ∀ {Y : Type} {y : Y → Word} (arg : Y → X) (S T : ∀ j, Finset (V (arg j))),
    Can y (fun j => x (arg j)) → Can y (fun j => d.subsetCode (arg j) (S j)) →
    Can y (fun j => d.subsetCode (arg j) (T j)) →
    Decides y (fun j => (M (arg j)).price (S j) < (M (arg j)).price (T j))

namespace SweepTest
variable (h : SweepTest d M cap)
include h

omit [∀ i, DecidableEq (V i)] in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    SweepTest (d.pull arg hx) (fun j => M (arg j)) (cap ∘ arg) where
  permit := by
    intro Z z f D hy
    exact h.permit (arg ∘ f) D (hy.trans (hx.reindex f))
  afford := by
    intro Z z f S T hy
    exact h.afford (arg ∘ f) S T (hy.trans (hx.reindex f))
  cheaper := by
    intro Z z f S T hy
    exact h.cheaper (arg ∘ f) S T (hy.trans (hx.reindex f))

theorem legal (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Decides x (fun i => ∀ e ∈ p i, Movement.legal (M i) e) := by
  let a := fun u : Entry p => u.arg
  let S := fun u : Entry p => u.val.1
  let T := fun u : Entry p => u.val.2
  have hx := Can.outer x d.stepCode p
  let b := d.pull a hx
  have he := Can.item x d.stepCode p
  unfold Domain.stepCode prodCode at he
  have hs := b.subset (S := S) (T := T) he.fst he.snd
  have hn := (b.subset (S := T) (T := S) he.snd he.fst).neg
  have hd := b.diff (S := T) (T := S) he.snd he.fst
  have ht := h.permit a (fun u => T u \ S u) hx hd
  exact Decides.forall_mem hp (fun i => Movement.legal (M i)) ((hs.and hn).and ht)

omit [∀ i, DecidableEq (V i)] in
theorem under (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Decides x (fun i => (M i).Under (cap i) (p i)) := by
  have he := Can.item x d.stepCode p
  unfold Domain.stepCode prodCode at he
  have ht := h.afford (fun u : Entry p => u.arg) (fun u => u.val.1) (fun u => u.val.2)
    (Can.outer x d.stepCode p) he.fst he.snd
  exact Decides.forall_mem hp (fun i e => cap i ((M i).key e)) ht

theorem success (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hm : Can x (fun i => pack (d.subsetCode i) (l i))) :
    Decides x (fun i => Movement.Success (M i) (cap i) (L i) (N i) (l i)) := by
  have hr := d.readMovements hl hm
  unfold Domain.traceCode prodCode at hr
  have hs := d.subset hr.fst hn
  have hp := (h.legal hr.snd).congr (fun _ => (Movement.read_iff ..).symm)
  have hc := h.cheaper id (fun i => (Movement.read (L i) (l i)).1) L (Can.refl x) hr.fst hl
  exact hs.and (hp.and ((h.under hr.snd).and hc))

theorem trial (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i))) (B : ∀ i, List (List (Finset (V i)))) :
    Decides (entryWord x d.orderCode B) (fun u =>
      Movement.Success (M u.arg) (cap u.arg) (L u.arg) (N u.arg) u.val) := by
  let e := h.pull (fun u : Entry B => u.arg) (Can.outer x d.orderCode B)
  exact e.success (L := fun u : Entry B => L u.arg) (N := fun u : Entry B => N u.arg)
    (l := Entry.val) (hl.inEntry d.orderCode B) (hn.inEntry d.orderCode B)
    (Can.item x d.orderCode B)

theorem gain (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hb : Can x (fun i => d.prefixCode i (B i)))
    (complete : ∀ i, Movement.Complete (M i) (cap i) (L i) (N i) (B i)) :
    Decides x (fun i => (M i).Gain (cap i) (L i) (N i)) := by
  unfold Domain.prefixCode at hb
  exact (Decides.exists_mem hb (fun i => Movement.Success (M i) (cap i) (L i) (N i))
    (h.trial hl hn B)).congr (fun i => (Movement.gain_iff (complete i)).symm)

theorem trace (hl : Can x (fun i => d.subsetCode i (L i)))
    (hn : Can x (fun i => d.subsetCode i (N i)))
    (hb : Can x (fun i => d.prefixCode i (B i)))
    (complete : ∀ i, Movement.Complete (M i) (cap i) (L i) (N i) (B i))
    (yes : ∀ i, (M i).Gain (cap i) (L i) (N i)) :
    Produces x d.traceCode (fun i r => r.1 ⊆ N i ∧ (M i).Passage (L i) r.1 r.2 ∧
      (M i).Under (cap i) r.2 ∧ (M i).price r.1 < (M i).price (L i)) := by
  unfold Domain.prefixCode at hb
  obtain ⟨l,ok,hm⟩ := hb.chooseEntry (fun i => Movement.Success (M i) (cap i) (L i) (N i))
    (h.trial hl hn B) (fun i => (Movement.gain_iff (complete i)).mp (yes i))
  exact ⟨fun i => Movement.read (L i) (l i),d.readMovements hl hm,fun i => (ok i).2⟩

end SweepTest
end Planar.Stack
end

-- Planar.MachinePassageCheck
section
/-!
# Testing an arbitrary proposed passage

Strip each step to its movement, read these from the stated starting
mask, and compare the entire list including both endpoints. A successful
comparison leaves just the local legality checks.
-/

namespace Planar.Stack
open Planar.Sweep
variable {X K : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [LinearOrder K]
    {d : Domain x V} {M : ∀ i, Model (V i) K} {cap : X → K → Prop}
    {L T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}

omit [∀ i, DecidableEq (V i)] in
theorem Domain.traceCode_inj (v : Domain x V) (i : X) : Function.Injective (v.traceCode i) :=
  prodCode_injective (v.subsetCode_injective i) (Pack.injective
    (prodCode_injective (v.subsetCode_injective i) (v.subsetCode_injective i)))

theorem SweepTest.passage (h : SweepTest d M cap)
    (hl : Can x (fun i => d.subsetCode i (L i)))
    (ht : Can x (fun i => d.subsetCode i (T i)))
    (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Decides x (fun i => (M i).Passage (L i) (T i) (p i)) := by
  let f := fun i => (p i).map (fun e => e.2 \ e.1)
  have he := Decides.eq (repr := d.traceCode) (a := fun i => Movement.read (L i) (f i))
    (b := fun i => (T i,p i)) d.traceCode_inj
    (d.readMovements hl (d.movementList hp)) (ht.pair hp)
  apply (he.and (h.legal hp)).congr
  intro i
  constructor
  · rintro ⟨eq,hg⟩
    have hh := Movement.read_iff (M i) (L i) (f i)
    rw [eq] at hh
    exact hh.mpr hg
  · intro hm
    exact ⟨Movement.read_moves hm,fun _ ha => ⟨(hm.mem ha).2.1,(hm.mem ha).2.2.2⟩⟩

end Planar.Stack
end

-- Planar.MachineSlitGain
section
/-!
# Testing a proposed rival against a guessed threshold

All arithmetic is exact on both coordinates. The seed can be
arbitrary since the credit in the slit model is zero.
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {S T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {E : ∀ i, Finset (I i)} {ρ : ∀ i, I i → Bool}
    {b : ∀ i, Boundary (I i) (V i)} {z : ∀ i, Guess (I i)} {v : ∀ i, V i}

theorem slitCheck (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (hr : Can x (fun i => h.labels.bitTable i (ρ i)))
    (v : ∀ i, V i) :
    SweepTest h.sites
      (fun i => (slit (m i).d (b i) (E i) (ρ i) (v i)).model (m i).w (m i).permit)
      (fun i => (· < (z i).threshold (m i).ord)) := by
  refine ⟨?_,?_,?_⟩
  · intro Y y arg D hx hd
    exact (h.pull arg hx).permitted (S := D) hd
  · intro Y y arg S T hx hs ht
    have hu := (h.pull arg hx).slitPrice (b := fun j => b (arg j)) (E := fun j => E (arg j))
      (ρ := fun j => ρ (arg j)) (S := S) (T := T) (hx.trans (hb.reindex arg))
      (hx.trans (he.reindex arg)) (hx.trans (hr.reindex arg)) hs ht (fun j => v (arg j))
    exact hu.refLt (hx.trans ((h.labels.guessThreshold h.ordinary hz).reindex arg))
  · intro Y y arg S T hx hs ht
    have hh := fun (D : ∀ j, Finset (V (arg j))) (hd : Can y (fun j => h.sites.subsetCode (arg j) (D j))) =>
      (h.pull arg hx).slitPrice (b := fun j => b (arg j)) (E := fun j => E (arg j))
        (ρ := fun j => ρ (arg j)) (S := D) (T := D) (hx.trans (hb.reindex arg))
        (hx.trans (he.reindex arg)) (hx.trans (hr.reindex arg)) hd hd (fun j => v (arg j))
    exact (hh S hs).refLt (hh T ht)

theorem slitGain (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (hr : Can x (fun i => h.labels.bitTable i (ρ i)))
    (v : ∀ i, V i)
    (ht : Can x (fun i => h.sites.subsetCode i (T i)))
    (hp : Can x (fun i => pack (h.sites.stepCode i) (p i))) :
    Decides x (fun i => SlitGain (m i).d (m i).w (m i).permit (m i).ord
      (z i) (b i) (E i) (ρ i) (v i) (T i) (p i)) := by
  have hh := h.slitCheck hz hb he hr v
  have hm := h.support.call id (fun i => (z i).mark) (Can.refl x) (h.labels.guess_iff.mp hz).2.1
  have hd := h.sites.disjoint (S := fun i => (m i).d (z i).mark) hm ht
  have ha := hh.passage h.sites.emptySet ht hp
  have hc := (h.slitPrice hb he hr ht ht v).refLt (b := fun _ => 0) (Can.const _ (refCode 0))
  exact hd.and (ha.and ((hh.under hp).and hc))

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalOrientation
section
/-!
# Canonical orientations in the rival gain test

The first step touching the support determines its negative slot.
A simultaneous first touch is resolved in favor of the second slot.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand
open scoped Classical
variable {α β ι : Type} [DecidableEq α] {M : Model α β}
    {E D X : Finset α} {s : Slots α} {p : List (Step α)}

def trial [Fintype α] (D : Finset α) (l : List (Finset α)) (rev : Bool) :=
  project (· ∩ D) (if rev then revPass (path l) else path l)

noncomputable def orientBit (E N : Finset α) (p : List (Step α)) :=
  decide (∃ e ∈ p, Disjoint E e.1 ∧ ¬ Disjoint N e.2)

noncomputable def orient (d : ι → Finset α) (b : Boundary ι α)
    (p : List (Step α)) (i : ι) :=
  orientBit (d i) (((b i).2.getD (∅,∅)).2) p

lemma first_touch (hp : M.Passage X D p) (hx : Disjoint E X) (ht : ¬ Disjoint E D) :
    ∃ e ∈ p, Disjoint E e.1 ∧ ¬ Disjoint E e.2 := by
  induction hp with
  | nil => exact (ht hx).elim
  | @cons S T U p _ _ _ ih =>
    by_cases h : Disjoint E T
    · obtain ⟨e,he,h₁,h₂⟩ := ih h ht
      exact ⟨e,List.mem_cons_of_mem _ he,h₁,h₂⟩
    · exact ⟨(S,T),List.mem_cons_self,hx,h⟩

lemma orient_first (hp : M.Passage ∅ D p) (h : s.Valid E) (skip : Bool) :
    First E D s skip (orientBit E ((s.getD (∅,∅)).2) p) p := by
  rintro A B rfl he ht
  cases s with
  | none => contradiction
  | some z =>
    obtain ⟨U,V⟩ := z
    have hu := (h U V rfl).2.1
    simp only [slitAtom,Option.getD_some,Bool.false_eq_true,if_false] at he
    split at he
    · rename_i h₂
      obtain ⟨rfl,rfl⟩ := Atom.slots.inj he
      exact of_decide_eq_true h₂
    · rename_i h₂
      obtain ⟨rfl,rfl⟩ := Atom.slots.inj he
      obtain ⟨e,hm,hl,hr⟩ := first_touch hp (disjoint_empty_right _) ht
      refine ⟨e,hm,hl,fun hh => h₂ ?_⟩
      exact decide_eq_true ⟨e,hm,hl,fun hf => hr (hu ▸ disjoint_union_left.mpr ⟨hh,hf⟩)⟩

lemma oriented [DecidableEq ι] {d : ι → Finset α} {b : Boundary ι α}
    (hp : M.Passage ∅ D p) (h : ∀ i, Slots.Valid (b i).2 (d i)) (breaks : Finset ι) :
    Oriented d b breaks (orient d b p) D p :=
  fun i => orient_first hp (h i) _

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialCan
section
/-!
# Computing a projected test and its negative slots
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local Planar.Sweep.Local.Test
open scoped Classical
variable {X : Type} {x : X → Word} {I V : X → Type}
    {m : ∀ i, Input (I i) (V i)} {p : ∀ i, List (Step (V i))}

namespace Domain
variable (d : Domain x V)

theorem trialCan [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {D : ∀ i, Finset (V i)} {l : ∀ i, List (Finset (V i))} {rev : X → Bool}
    (hd : Can x (fun i => d.subsetCode i (D i))) (hl : Can x (fun i => d.orderCode i (l i)))
    (hr : Can x (fun i => [rev i])) :
    Can x (fun i => pack (d.stepCode i) (trial (D i) (l i) (rev i))) := by
  have he := d.readMovements d.emptySet hl
  unfold traceCode prodCode at he
  have hp : Can x (fun i => pack (d.stepCode i) (path (l i))) := he.snd
  apply d.meetPass _ hd
  refine (hr.ite (d.reversePass hp) hp).congr ?_
  intro i
  split <;> rfl

theorem orientBitCan {E N : ∀ i, Finset (V i)}
    (he : Can x (fun i => d.subsetCode i (E i))) (hn : Can x (fun i => d.subsetCode i (N i)))
    (hp : Can x (fun i => pack (d.stepCode i) (p i))) :
    Can x (fun i => [orientBit (E i) (N i) (p i)]) := by
  refine (Decides.exists_mem hp (fun i e => Disjoint (E i) e.1 ∧ ¬ Disjoint (N i) e.2)
    ?_).bit (fun _ => decide_eq_true_iff)
  let a := fun e : Entry p => e.arg
  have hx := Can.outer x d.stepCode p
  let z := d.pull a hx
  have h := Can.item x d.stepCode p
  unfold stepCode prodCode at h
  have h₁ := z.disjoint (S := fun e : Entry p => E e.arg) (T := fun e : Entry p => e.val.1)
    (hx.trans (he.reindex a)) h.fst
  have h₂ := z.disjoint (S := fun e : Entry p => N e.arg) (T := fun e : Entry p => e.val.2)
    (hx.trans (hn.reindex a)) h.snd
  exact h₁.and h₂.neg

end Domain

theorem LocalAccess.orientCan (h : LocalAccess x m) {b : ∀ i, Boundary (I i) (V i)}
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (hp : Can x (fun i => pack (h.sites.stepCode i) (p i))) :
    Can x (fun i => h.labels.bitTable i (orient (m i).d (b i) (p i))) := by
  have hn := ((h.sites.boundary_iff h.labels).mp hb).2.2.2
  apply h.labels.bitTable_iff.mpr
  apply Uniform.of_call
  intro Y y arg j hx hj
  exact (h.sites.pull arg hx).orientBitCan (h.support.call arg j hx hj)
    (hn.call arg j hx hj) (hx.trans (hp.reindex arg))

end Planar.Stack
end

-- Planar.MachineSlitTrial
section
/-!
# Slit rejection by the projected movements of one source

The geometry supplies a list of components. For each of them we
test the projected order in both directions. The orientation table
is recomputed from the projected order before comparing prices.
-/

namespace Planar.Sweep.Local.Input
open Test
variable {I V : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]

def SlitTrial (m : Input I V) (z : Guess I) (b : Boundary I V) (E : Finset I)
    (v : V) (l : List (Finset V)) (D : Finset V) (rev : Bool) :=
  SlitGain m.d m.w m.permit m.ord z b E (orient m.d b (trial D l rev)) v D (trial D l rev)

def Rejects (m : Input I V) (z : Guess I) (b : Boundary I V) (E : Finset I)
    (v : V) (l : List (Finset V)) (L : List (Finset V)) :=
  ∃ D ∈ L, ∃ rev, m.SlitTrial z b E v l D rev

end Planar.Sweep.Local.Input

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {S T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {E : ∀ i, Finset (I i)} {ρ : ∀ i, I i → Bool}
    {b : ∀ i, Boundary (I i) (V i)} {z : ∀ i, Guess (I i)} {v : ∀ i, V i}

variable [∀ i, Fintype (V i)] {D : ∀ i, Finset (V i)}
    {l L : ∀ i, List (Finset (V i))} {rev : X → Bool}

theorem orientBits
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (hp : Can x (fun i => pack (h.sites.stepCode i) (p i))) :
    Can x (fun i => h.labels.bitTable i (Test.orient (m i).d (b i) (p i))) := by
  apply (h.orientCan hb hp).congr
  intro i
  exact congrArg (fun de => h.labels.bitTable i (@Test.orient (V i) (I i) de (m i).d (b i) (p i)))
    (Subsingleton.elim (fun a b : V i => Classical.propDecidable (a = b)) inferInstance)

theorem slitOriented (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (ht : Can x (fun i => h.sites.subsetCode i (T i)))
    (hp : Can x (fun i => pack (h.sites.stepCode i) (p i))) :
    Decides x (fun i => SlitGain (m i).d (m i).w (m i).permit (m i).ord
      (z i) (b i) (E i) (Test.orient (m i).d (b i) (p i)) (v i) (T i) (p i)) :=
  h.slitGain hz hb he (h.orientBits hb hp) v ht hp

theorem slitTrial (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (hl : Can x (fun i => h.sites.orderCode i (l i)))
    (hd : Can x (fun i => h.sites.subsetCode i (D i))) (hr : Can x (fun i => [rev i])) :
    Decides x (fun i => (m i).SlitTrial (z i) (b i) (E i) (v i) (l i) (D i) (rev i)) := by
  exact h.slitOriented (p := fun i => Test.trial (D i) (l i) (rev i))
    hz hb he v hd (h.sites.trialCan hd hl hr)

theorem slitEither (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (hl : Can x (fun i => h.sites.orderCode i (l i)))
    (hd : Can x (fun i => h.sites.subsetCode i (D i))) :
    Decides x (fun i => ∃ rev, (m i).SlitTrial (z i) (b i) (E i) (v i) (l i) (D i) rev) := by
  have hh (t : Bool) := h.slitTrial (rev := fun _ => t) hz hb he v hl hd (Can.const x [t])
  apply ((hh false).or (hh true)).congr
  intro i
  constructor
  · exact fun f => Or.elim f (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  · rintro ⟨t,h⟩
    cases t
    · exact .inl h
    · exact .inr h

theorem slitRejects (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (hl : Can x (fun i => h.sites.orderCode i (l i)))
    (hd : Can x (fun i => h.sites.orderCode i (L i))) :
    Decides x (fun i => (m i).Rejects (z i) (b i) (E i) (v i) (l i) (L i)) := by
  let a := fun u : Entry L => u.arg
  let f := h.sites.subsetCode
  unfold Domain.orderCode at hd
  apply Decides.exists_mem hd (fun i D => ∃ rev,
    (m i).SlitTrial (z i) (b i) (E i) (v i) (l i) D rev)
  exact (h.pull a (Can.outer x f L)).slitEither (z := fun u => z u.arg) (b := fun u => b u.arg)
    (E := fun u => E u.arg) (l := fun u => l u.arg) (D := Entry.val)
    (hz.inEntry f L) (hb.inEntry f L) (he.inEntry f L) (fun u => v u.arg)
    (hl.inEntry f L) (Can.item x f L)

end Planar.Stack.LocalAccess
end

-- Planar.MachineSlitPass
section
/-!
# Testing one boundary against all supplied sources

The component selector is a parameter. Safety applies to arbitrary
sources and arbitrary selected subsets. Geometry is needed only for
proving that enough spurious boundaries are excluded.
-/

namespace Planar.Sweep.Local.Input
open Demand Incidence
variable {I V : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]

def Passes (m : Input I V) (z : Guess I) (b : Boundary I V) (E : Finset I)
    (v : V) (T : List (Proposal V I)) (components : Filter.Source V I → List (Finset V)) :=
  ∀ a ∈ T, ¬m.Rejects z b E v a.1.active (components a.1)

theorem Valid.passes {m : Input I V} (h : m.Valid)
    {z : Guess I} {c : Colors V} {q : Refined} {D : Finset V} {E : Finset I}
    {fac : List I} {n : ℕ} (hw : m.w = weights m.ord fac n)
    (he : ∀ i ∈ E, c.omega (m.d i) ∨ c.tri (m.d i))
    (hb : SlitBarriers c m.physical (Held.model m.demands m.edges m.permit c.U c.O) q D)
    (hg : z.Exact m.ord fac n q)
    (v : V) (T : List (Proposal V I)) (components : Filter.Source V I → List (Finset V)) :
    m.Passes z (c.boundary m.d) E v T components := by
  rintro a _ ⟨X,_,rev,hp⟩
  have ex := h.expansion
  rw [hw] at ex
  unfold SlitTrial at hp
  rw [hw] at hp
  exact slit_protected ex he h.laws.hered hb hg hp

end Planar.Sweep.Local.Input

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {S T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {E : ∀ i, Finset (I i)} {ρ : ∀ i, I i → Bool}
    {b : ∀ i, Boundary (I i) (V i)} {z : ∀ i, Guess (I i)} {v : ∀ i, V i}

variable [∀ i, Fintype (V i)] {A : ∀ i, List (Proposal (V i) (I i))}
    {components : ∀ i, Sweep.Filter.Source (V i) (I i) → List (Finset (V i))}

theorem slitPasses (hz : Can x (fun i => h.labels.guessCode i (z i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (ha : Can x (fun i => pack (h.sites.proposalCode h.labels i) (A i)))
    (hc : Uniform x (h.sites.sourceCode h.labels)
      (fun i s => h.sites.orderCode i (components i s))) :
    Decides x (fun i => (m i).Passes (z i) (b i) (E i) (v i) (A i) (components i)) := by
  let f := h.sites.proposalCode h.labels
  let arg := fun u : Entry A => u.arg
  have hx := Can.outer x f A
  have hs := Can.item x f A
  unfold f Domain.proposalCode prodCode at hs
  have hj := hc.call arg (fun u => u.val.1) hx hs.fst
  let a := h.pull arg hx
  have hl := ((a.sites.source_iff a.labels (a := fun u => u.val.1)).mp hs.fst).2.2.2.1
  apply Decides.forall_mem ha (fun i u =>
    ¬ (m i).Rejects (z i) (b i) (E i) (v i) u.1.active (components i u.1))
  exact (a.slitRejects (z := fun u => z u.arg) (b := fun u => b u.arg) (E := fun u => E u.arg)
    (l := fun u => u.val.1.active) (L := fun u => components u.arg u.val.1)
    (hz.inEntry f A) (hb.inEntry f A) (he.inEntry f A) (fun u => v u.arg) hl hj).neg

end Planar.Stack.LocalAccess
end

-- Planar.MachineSlitGuesses
section
/-!
# Trying all pivot guesses against a common list of sources
-/

namespace Planar.Sweep.Local.Input
open Demand Incidence
variable {I V : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]

def Accepted (m : Input I V) (fac : List I) (n : ℕ) (b : Boundary I V) (E : Finset I)
    (v : V) (T : List (Proposal V I)) (components : Filter.Source V I → List (Finset V)) :=
  ∃ z : Guess I, z.Valid m.ord fac n ∧ m.Passes z b E v T components

theorem Valid.accepted {m : Input I V} (h : m.Valid)
    {z : Guess I} {c : Colors V} {q : Refined} {D : Finset V} {E : Finset I}
    {fac : List I} {n : ℕ} (hw : m.w = weights m.ord fac n)
    (he : ∀ i ∈ E, c.omega (m.d i) ∨ c.tri (m.d i))
    (hb : SlitBarriers c m.physical (Held.model m.demands m.edges m.permit c.U c.O) q D)
    (hg : z.Exact m.ord fac n q)
    (v : V) (T : List (Proposal V I)) (components : Filter.Source V I → List (Finset V)) :
    m.Accepted fac n (c.boundary m.d) E v T components :=
  ⟨z,hg.valid,h.passes hw he hb hg v T components⟩

end Planar.Sweep.Local.Input

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {S T : ∀ i, Finset (V i)} {p : ∀ i, List (Step (V i))}
    {E : ∀ i, Finset (I i)} {ρ : ∀ i, I i → Bool}
    {b : ∀ i, Boundary (I i) (V i)} {z : ∀ i, Guess (I i)} {v : ∀ i, V i}

variable [∀ i, Fintype (V i)] {A : ∀ i, List (Proposal (V i) (I i))}
    {components : ∀ i, Sweep.Filter.Source (V i) (I i) → List (Finset (V i))}
    {fac : ∀ i, List (I i)} {n : X → ℕ}

theorem slitAccepted (hg : Can x (fun i =>
      pack (h.labels.guessCode i) (Guess.list (m i).ord (fac i) (n i))))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (he : Can x (fun i => h.labels.subsetCode i (E i)))
    (v : ∀ i, V i)
    (ha : Can x (fun i => pack (h.sites.proposalCode h.labels i) (A i)))
    (hc : Uniform x (h.sites.sourceCode h.labels)
      (fun i s => h.sites.orderCode i (components i s))) :
    Decides x (fun i => (m i).Accepted (fac i) (n i) (b i) (E i) (v i) (A i) (components i)) := by
  let f := h.labels.guessCode
  let ts := fun i => Guess.list (m i).ord (fac i) (n i)
  let a := fun u : Entry ts => u.arg
  have hx := Can.outer x f ts
  have ht := (h.pull a hx).slitPasses (z := Entry.val) (b := fun u => b u.arg)
    (E := fun u => E u.arg) (A := fun u => A u.arg) (components := fun u => components u.arg)
    (Can.item x f ts) (hb.inEntry f ts) (he.inEntry f ts) (fun u => v u.arg)
    (ha.inEntry f ts) (hc.pull a hx)
  apply (Decides.exists_mem hg
    (fun i z => (m i).Passes z (b i) (E i) (v i) (A i) (components i)) ht).congr
  intro i
  simp only [Guess.mem_list,Input.Accepted]

end Planar.Stack.LocalAccess
end

-- Planar.SweepColorBounds
section
/-!
# Component bounds for the true coloring

The auxiliary terminal is a visited gap. Its two shores are exactly
the active set L and its complement. The center J is the starting
gap of that same child, even for an empty auxiliary passage.
-/

namespace Planar.Sweep

open Finset Demand Local Model

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A B D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}

structure Local.ColorBounds (es : Edges V) (C : Colors V) : Prop where
  old : (components es C.U).card ≤ oldBudget + 1
  middle : (components es C.J).card ≤ startBudget
  far : (components es C.O).card ≤ oldBudget + 1
  live : (components es C.L).card ≤ oldBudget
  fixed : (components es C.Lᶜ).card ≤ 6

theorem Active.gap_counts (h : Active es ds masks c fs K P L N β)
    (a : Conditions es ds masks c l K P)
    (hp : Table.Trace (chronology es ds masks c Pᶜ l s) ((· < β) ∘ unsigned) L N L S p) :
    (components es S).card ≤ oldBudget ∧ (components es Sᶜ).card ≤ 6 := by
  obtain ⟨_,_,_,_,hc,ha,hb,hr⟩ := hp
  by_cases hn : N ⊆ L
  · have hs := hb.subset.antisymm (hr.subset.trans (hc.rest.passage.subset.trans hn))
    have he := h.ready.branch.subset.antisymm hn
    rw [← hs]
    refine ⟨h.history.count.trans (by unfold oldBudget; omega),?_⟩
    rw [he]
    exact (h.ready.fixed_count a.small a.pin).trans (by decide)
  · have hh := a.rough h.ready hc ⟨h.ready.branch.subset,hn⟩ ((hb.finish.prepend ha).append hr)
    exact ⟨h.history.old hb.subset hh.old,hh.future⟩

theorem Active.color_bounds
    (h : Active es ds masks c fs K P (child O U) (child O X)
      (childCap es ds masks c P U O e))
    (a : Conditions es ds masks c l K P)
    (hu : (components es U).card ≤ oldBudget + 1)
    (ho : (components es O).card ≤ oldBudget + 1)
    (hp : Portion es ds (Permitted es ds masks c Pᶜ) l t U O X e S p)
    (hw : W ⊆ U) (hd : Disjoint U O) (ht : T ⊆ O) (he : S = child O W) :
    ColorBounds es (readColors hw hd ht) := by
  obtain ⟨hl,hf⟩ := h.gap_counts a (s := t) hp.trace
  constructor
  · rwa [readColors_U]
  · exact h.history.count
  · rwa [readColors_O]
  · rwa [readColors_L,← he]
  · rwa [readColors_L,← he]

end Planar.Sweep
end

-- Planar.SweepColorFaces
section
/-!
# Break faces of the true coloring

Each break is either tricolor or meets the old side and has more
than two changes between L and its complement. A dart of Ω crosses
this binary interface and does not go between J and O.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}

def triBudget := 2 * (oldBudget + 1) + startBudget
def liveBudget := oldBudget + 6
def breakBudget := 6 * triBudget + 4 * liveBudget
def switchBudget := 2 * breakBudget + 4 * liveBudget
def omegaBudget := liveBudget + breakBudget

namespace Colors

noncomputable def switches (C : Colors V) (ρ : Perm D) (v : D → V)
    (q : Quotient (orb ρ)) :=
  Interface.changes ρ q (fun d => v d ∈ C.L)

noncomputable def breaks (C : Colors V) (ρ : Perm D) (v : D → V) :
    Finset (Quotient (orb ρ)) := by
  classical
  exact univ.filter (fun q => C.tri (rim v q) ∨
    ¬ Disjoint (rim v q) C.U ∧ 3 ≤ (C.switches ρ v q).card)

theorem mem_switches :
    d ∈ C.switches ρ v q ↔ Quotient.mk _ d = q ∧ ¬ (v d ∈ C.L ↔ v (ρ d) ∈ C.L) :=
  Interface.mem_changes

theorem mem_breaks :
    q ∈ C.breaks ρ v ↔ C.tri (rim v q) ∨
      ¬ Disjoint (rim v q) C.U ∧ 3 ≤ (C.switches ρ v q).card := by
  classical
  simp [breaks]

theorem tri_break (h : C.tri (rim v q)) : q ∈ C.breaks ρ v := mem_breaks.mpr (.inl h)

theorem break_old (h : q ∈ C.breaks ρ v) : ¬ Disjoint (rim v q) C.U :=
  (mem_breaks.mp h).elim And.left And.left

theorem regular (h : q ∉ C.breaks ρ v) (hu : ¬ Disjoint (rim v q) C.U) :
    (C.switches ρ v q).card ≤ 2 :=
  Nat.le_of_not_gt (fun hn => h (mem_breaks.mpr (.inr ⟨hu,hn⟩)))

def omegaEdges (C : Colors V) (τ : Perm D) (v : D → V) : Set D :=
  {d | C.omega {v d,v (τ d)}}

omit [Fintype D] in
theorem omegaStable (C : Colors V) (hi : Function.Involutive τ) (v : D → V) :
    Interface.Stable τ (C.omegaEdges τ v) := by
  intro d
  change C.omega {v (τ d),v (τ (τ d))} ↔ C.omega {v d,v (τ d)}
  rw [hi,pair_comm]

noncomputable def omegaFlip (C : Colors V) (hi : Function.Involutive τ) (v : D → V) :=
  keep hi (C.omegaStable hi v)

end Colors

structure BreakBounds (C : Colors V) (σ : Perm D) (hi : Function.Involutive τ)
    (v : D → V) : Prop where
  count : (C.breaks (σ * τ) v).card ≤ breakBudget
  switches : (∑ q ∈ C.breaks (σ * τ) v, (C.switches (σ * τ) v q).card) ≤ switchBudget
  networks : (Interface.networks (σ * τ) (C.omegaFlip hi v)).card ≤ omegaBudget
  regular : ∀ q ∈ active (σ * τ) (C.omegaFlip hi v), q ∉ C.breaks (σ * τ) v →
    degree (σ * τ) (C.omegaFlip hi v) q = 2

end Planar.Sweep.Local
end

-- Planar.SweepColorShade
section
/-!
# The tricolor partition

An orbit meeting U, J and O sees three distinct labels. The
ordinary components of the labels are bounded by the counts in
the true proposal.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}

namespace Colors

def shade (C : Colors V) (x : V) : Option Bool :=
  if x ∈ C.U then some true else if x ∈ C.J then some false else none

theorem shade_old {x : V} : C.shade x = some true ↔ x ∈ C.U := by
  by_cases hx : x ∈ C.U <;> simp [shade,hx]

theorem shade_middle {x : V} : C.shade x = some false ↔ x ∈ C.J := by
  by_cases hx : x ∈ C.U
  · simp [shade,hx,disjoint_left.mp C.uj hx]
  · simp [shade,hx]

theorem shade_far {x : V} : C.shade x = none ↔ x ∈ C.O := by
  by_cases hx : x ∈ C.O
  · simp [shade,hx,disjoint_right.mp C.uo hx,disjoint_right.mp C.jo hx]
  · have hh : x ∈ C.U ∪ C.J := (mem_union.mp (C.cover x)).resolve_right hx
    rcases mem_union.mp hh with hu | hj
    · simp [shade,hx,hu]
    · simp [shade,hx,hj,show x ∉ C.U from disjoint_right.mp C.uj hj]

variable [Fintype V]

theorem shade_components (C : Colors V) (es : Edges V) :
    pieces es C.shade =
      components es C.U ∪ components es C.J ∪ components es C.O := by
  have hu : cell C.shade (some true) = C.U := by ext x; rw [mem_cell,shade_old]
  have hj : cell C.shade (some false) = C.J := by ext x; rw [mem_cell,shade_middle]
  have ho : cell C.shade none = C.O := by ext x; rw [mem_cell,shade_far]

  ext X
  simp only [mem_pieces,mem_union,mem_components]
  constructor
  · rintro ⟨a,ha⟩
    cases a with
    | none => exact .inr (by rwa [ho] at ha)
    | some a =>
      cases a with
      | false => exact .inl (.inr (by rwa [hj] at ha))
      | true => exact .inl (.inl (by rwa [hu] at ha))
  · rintro ((h|h)|h)
    · exact ⟨some true,by rwa [hu]⟩
    · exact ⟨some false,by rwa [hj]⟩
    · exact ⟨none,by rwa [ho]⟩

end Colors

variable [Fintype V]

theorem ColorBounds.tri (h : ColorBounds es C) :
    (pieces es C.shade).card ≤ triBudget := by
  rw [Colors.shade_components]
  refine (card_union_le ..).trans ?_
  have h₁ := (card_union_le ..).trans (Nat.add_le_add h.old h.middle)
  exact (Nat.add_le_add h₁ h.far).trans (by unfold triBudget; omega)

theorem ColorBounds.binary (h : ColorBounds es C) :
    (components es C.L).card + (components es C.Lᶜ).card ≤ liveBudget :=
  Nat.add_le_add h.live h.fixed

end Planar.Sweep.Local
end

-- Planar.SweepColorTri
section
/-!
# Every tricolor face branches

For each shade, follow its occurrences to an outgoing switch.
Those three darts are distinct, including on a nonsimple face.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}

namespace Colors

theorem leaving (hs : Split (rim v q) X) :
    ∃ d, Quotient.mk _ d = q ∧ v d ∈ X ∧ v (ρ d) ∉ X := by
  classical
  by_contra hn
  let W := univ.filter (fun d => Quotient.mk (orb ρ) d = q ∧ v d ∈ X)
  have he (d : D) : d ∈ W ↔ Quotient.mk _ d = q ∧ v d ∈ X := by simp [W]
  have hi : W.image ρ = W := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ ρ.injective).ge
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨hq,hx⟩ := (he a).mp ha
    exact (he _).mpr ⟨(Quotient.sound (orb_apply ρ a)).trans hq,
      not_not.mp fun hm => hn ⟨a,hq,hx,hm⟩⟩
  have hh (d : D) : (ρ d ∈ W) = (d ∈ W) := by
    apply propext
    constructor
    · intro hd
      rw [← hi] at hd
      obtain ⟨a,ha,he⟩ := mem_image.mp hd
      exact ρ.injective he ▸ ha
    · intro hd
      rw [← hi]
      exact mem_image_of_mem _ hd
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hs
  obtain ⟨a,ha,rfl⟩ := mem_rim.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_rim.mp hy
  have hb' := (orb_const hh a b (Quotient.exact (ha.trans hb.symm))).mp
    ((he a).mpr ⟨ha,hx'⟩)
  exact hy' ((he b).mp hb').2

theorem tri_all (ht : C.tri S) (a : Option Bool) :
    ∃ x ∈ S, C.shade x = a := by
  cases a with
  | none => simpa only [shade_far] using not_disjoint_iff.mp ht.2.2
  | some a =>
    cases a with
    | false => simpa only [shade_middle] using not_disjoint_iff.mp ht.2.1
    | true => simpa only [shade_old] using not_disjoint_iff.mp ht.1

variable [Fintype V]

theorem tri_exit (ht : C.tri (rim v q)) (a : Option Bool) :
    ∃ d, Quotient.mk _ d = q ∧ C.shade (v d) = a ∧ C.shade (v (ρ d)) ≠ a := by
  obtain ⟨x,hx,hx'⟩ := tri_all ht a
  obtain ⟨b,hb⟩ : ∃ b : Option Bool, b ≠ a := exists_ne a
  obtain ⟨y,hy,hy'⟩ := tri_all ht b
  have hs : Split (rim v q) (cell C.shade a) :=
    ⟨⟨x,hx,mem_cell.mpr hx'⟩,y,hy,fun hh => hb (hy'.symm.trans (mem_cell.mp hh))⟩
  simpa only [mem_cell] using leaving hs

end Colors

variable [Fintype V]

theorem ColorBounds.tri_degree (h : RotationMap es σ τ v)
    {q : Quotient (orb (σ * τ))} (ht : C.tri (rim v q)) :
    3 ≤ degree (σ * τ) (dual h.inv (C.shade ∘ v)) q := by
  classical
  choose d hd he hf using Colors.tri_exit ht
  let A := corners (σ * τ) (dual h.inv (C.shade ∘ v)) q
  have ha (a : Option Bool) : d a ∈ A := by
    refine mem_corners.mpr ⟨?_,hd a⟩
    rw [moved_dual,Function.comp_apply,Function.comp_apply,← h.next,he]
    exact (hf a).symm
  let f (a : Option Bool) : A := ⟨d a,ha a⟩
  have hi : Function.Injective f := by
    intro a b hab
    have hh : d a = d b := congrArg Subtype.val hab
    exact (he a).symm.trans ((congrArg (C.shade ∘ v) hh).trans (he b))
  have hk := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at hk
  rw [Fintype.card_option,Fintype.card_bool] at hk
  exact hk

end Planar.Sweep.Local
end

-- Planar.SweepColorRare
section
/-!
# Branch contributions on arbitrary families of faces

Large degrees are charged to the global branch sum. The remaining
faces have degree at most two each.
-/

namespace Planar.Sweep.Interface

open Finset Equiv Rotation

variable {D : Type} [Fintype D]
  {σ τ ρ : Perm D} {q : Quotient (orb σ)} {s t : Set D}

theorem mem_branches (hd : 3 ≤ degree σ τ q) : q ∈ branches σ τ := by
  obtain ⟨d,h⟩ := card_pos.mp ((by decide : 0 < 3).trans_le hd)
  obtain ⟨hm,hq⟩ := mem_corners.mp h
  exact mem_filter.mpr ⟨mem_active.mpr ⟨d,hm,hq⟩,hd⟩

theorem branches_count (σ τ : Perm D) :
    (branches σ τ).card ≤ branchDegree σ τ := by
  have hh (q) (hq : q ∈ branches σ τ) : 1 ≤ degree σ τ q :=
    (by decide : 1 ≤ 3).trans (mem_filter.mp hq).2
  simpa only [branchDegree,sum_const_nat (fun _ _ => rfl),mul_one] using sum_le_sum hh

theorem degrees_bound (σ τ : Perm D) (A : Finset (Quotient (orb σ))) :
    (∑ q ∈ A, degree σ τ q) ≤ 2 * A.card + branchDegree σ τ := by
  classical
  have hh (q) (_ : q ∈ A) : degree σ τ q ≤
      2 + if q ∈ branches σ τ then degree σ τ q else 0 := by
    split
    · omega
    · rename_i hn
      have h := mt mem_branches hn
      omega
  have hi := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter,sum_const_nat (fun _ _ => rfl),mul_comm] at hi
  refine hi.trans (Nat.add_le_add_left ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => Nat.zero_le _)

end Planar.Sweep.Interface
end

-- Planar.SweepColorOmega
section
/-!
# The dual edges of Ω

An active face meets the old side. Away from the tricolor faces,
each switch on an active face is an edge of Ω. The argument works
with repeated sites and with fixed points of the edge involution.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}

namespace Colors

omit [Fintype D] in
theorem omega_subset (C : Colors V) (τ : Perm D) (v : D → V) :
    C.omegaEdges τ v ⊆ crossing τ ((· ∈ C.L) ∘ v) := by
  intro d hd
  have hh : C.omega {v d,v (τ d)} := hd
  have he := (split_pair ..).mp ((omega_split hh.2.2).mp hh)
  exact fun h => he (Iff.of_eq h)

theorem moved_omega (C : Colors V) (hi : Function.Involutive τ) (v : D → V) (d : D) :
    d ∈ moved (C.omegaFlip hi v) ↔ C.omega {v d,v (τ d)} := by
  rw [omegaFlip,moved_keep,mem_moved]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro he
  exact C.omega_subset τ v h (congrArg (fun a => v a ∈ C.L) he.symm)

end Colors

namespace ColorBounds

variable (h : RotationMap es σ τ v)
include h

theorem on_face {q : Quotient (orb (σ * τ))}
    (hd : Quotient.mk _ d = q) : ({v d,v (τ d)} : Finset V) ⊆ rim v q := by
  obtain ⟨ha,hb⟩ := rim_pair (v := v) hd
  rw [h.next] at hb
  exact insert_subset ha (singleton_subset_iff.mpr hb)

theorem active_old {q : Quotient (orb (σ * τ))}
    (ha : q ∈ active (σ * τ) (C.omegaFlip h.inv v)) :
    ¬ Disjoint (rim v q) C.U := by
  obtain ⟨d,hd,hq⟩ := mem_active.mp ha
  have hu := C.omega_U ((C.moved_omega h.inv v d).mp hd)
  exact fun hn => hu (hn.mono_left (on_face h hq))

theorem slots_binary (C : Colors V) (q : Quotient (orb (σ * τ))) :
    corners (σ * τ) (h.exits C.L) q = C.switches (σ * τ) v q := by
  ext d
  rw [mem_corners,RotationMap.exits,moved_dual,Colors.mem_switches,h.next,and_comm,
    Function.comp_apply,Function.comp_apply,ne_eq,eq_iff_iff]

theorem slots_subset (C : Colors V) (q : Quotient (orb (σ * τ))) :
    corners (σ * τ) (C.omegaFlip h.inv v) q ⊆ C.switches (σ * τ) v q := by
  intro d hd
  rw [← slots_binary h]
  obtain ⟨hd,hq⟩ := mem_corners.mp hd
  apply mem_corners.mpr
  rw [RotationMap.exits,moved_dual]
  exact ⟨C.omega_subset τ v ((C.moved_omega h.inv v d).mp hd),hq⟩

theorem slots_eq {q : Quotient (orb (σ * τ))}
    (ha : q ∈ active (σ * τ) (C.omegaFlip h.inv v))
    (ht : ¬ C.tri (rim v q)) :
    corners (σ * τ) (C.omegaFlip h.inv v) q = C.switches (σ * τ) v q := by
  refine Subset.antisymm (slots_subset h C q) ?_
  intro d hd
  obtain ⟨hq,he⟩ := Colors.mem_switches.mp hd
  apply mem_corners.mpr
  refine ⟨(C.moved_omega h.inv v d).mpr ?_,hq⟩
  have hh : Disjoint (rim v q) C.J ∨ Disjoint (rim v q) C.O :=
    or_iff_not_imp_left.mpr fun hn => not_not.mp fun hm => ht ⟨active_old h ha,hn,hm⟩
  have hs := on_face h hq
  rw [Colors.omega_split (hh.imp (fun hg => hg.mono_left hs) (fun hg => hg.mono_left hs)),
    split_pair,← h.next]
  exact he

end ColorBounds

end Planar.Sweep.Local
end

-- Planar.SweepColorMarked
section
/-!
# Number of breaks and switches on breaks

Charge every tricolor face to a branch of the three-part interface.
A remaining break is charged to a branch of the binary interface.
The binary branch sum controls the total degree at all breaks.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}

namespace ColorBounds

variable [Fintype V] [Nonempty V] (b : ColorBounds es C)
    (h : RotationMap es σ τ v) (hc : Connects es)
include b h hc

theorem tri_branches :
    branchDegree (σ * τ) (dual h.inv (C.shade ∘ v)) ≤ 6 * triBudget := by
  have hh := (h.partition hc C.shade).2.2.2
  exact hh.trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans b.tri))

theorem live_branches :
    branchDegree (σ * τ) (h.exits C.L) ≤ 4 * liveBudget := by
  have hh := (h.binary hc C.L).2.2.2.2
  exact hh.trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans b.binary))

theorem break_count :
    (C.breaks (σ * τ) v).card ≤ breakBudget := by
  classical
  have ht := (branches_count ..).trans (b.tri_branches h hc)
  have hl := (branches_count ..).trans (b.live_branches h hc)
  refine (card_le_card ?_).trans ((card_union_le ..).trans (Nat.add_le_add ht hl))
  intro q hq
  rcases Colors.mem_breaks.mp hq with hq | hq
  · exact mem_union_left _ (mem_branches (tri_degree h hq))
  · apply mem_union_right
    apply mem_branches
    rw [degree,slots_binary]
    exact hq.2

theorem break_switches :
    (∑ q ∈ C.breaks (σ * τ) v, (C.switches (σ * τ) v q).card) ≤ switchBudget := by
  have he (q : Quotient (orb (σ * τ))) :
      (C.switches (σ * τ) v q).card = degree (σ * τ) (h.exits C.L) q := by
    rw [degree,slots_binary]
  simp only [he]
  exact (degrees_bound ..).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (b.break_count h hc)) (b.live_branches h hc))

omit b hc [Fintype V] [Nonempty V] in
theorem regular_degree :
    ∀ q ∈ active (σ * τ) (C.omegaFlip h.inv v), q ∉ C.breaks (σ * τ) v →
      degree (σ * τ) (C.omegaFlip h.inv v) q = 2 := by
  intro q ha hn
  have hu := active_old h ha
  have hs := slots_eq h ha (mt Colors.tri_break hn)
  have he : degree (σ * τ) (C.omegaFlip h.inv v) q = (C.switches (σ * τ) v q).card :=
    congrArg _ hs
  rw [he]
  refine le_antisymm (Colors.regular hn hu) ?_
  obtain ⟨d,hd,hq⟩ := mem_active.mp ha
  have hh := slots_subset h C q (mem_corners.mpr ⟨hd,hq⟩)
  have hp := card_pos.mpr (show (C.switches (σ * τ) v q).Nonempty from ⟨d,hh⟩)
  obtain ⟨n,hk⟩ := even_changes (σ * τ) q (fun d => v d ∈ C.L)
  unfold Colors.switches at hp ⊢
  omega

end ColorBounds

end Planar.Sweep.Local
end

-- Planar.SweepColorNetwork
section
/-!
# Components after omitting interface edges

The cycle rank can only decrease under restriction. A connected
piece not containing a marked face still contributes a full cycle
when every unmarked active face has degree at least two.
-/

namespace Planar.Sweep.Interface

open Finset Equiv Rotation

variable {D : Type} [Fintype D]
  {σ τ ρ : Perm D} {q : Quotient (orb σ)} {s t : Set D}

theorem keep_comps (σ : Perm D) (hi : Function.Involutive τ)
    (hs : Stable τ s) (ht : Stable τ t) (hst : s ⊆ t) :
    comps σ (keep hi ht) ≤ comps σ (keep hi hs) := by
  refine card_quot_le_of_le (closure_orbit_le ?_)
  rintro g (rfl|rfl) d
  · exact orb_in_conn _ _ _ _ (orb_apply g d)
  · by_cases hd : d ∈ s
    · have he := edge_in_conn σ (keep hi ht) d
      rw [keep_eq hi hs hd]
      rwa [keep_eq hi ht (hst hd)] at he
    · rw [keep_ne hi hs hd]

theorem network_bound (hf : Flat σ τ) (hi : Function.Involutive τ)
    (hs : Stable τ s) (A : Finset (Quotient (orb (σ * τ))))
    (hd : ∀ q ∈ active (σ * τ) (keep hi hs), q ∉ A → 2 ≤ degree (σ * τ) (keep hi hs) q) :
    (networks (σ * τ) (keep hi hs)).card ≤ comps σ (keep hi hs.compl) + A.card := by
  classical
  let T := active (σ * τ) (keep hi hs)
  have he : T.card ≤ (T \ A).card + A.card := by
    have hh := card_sdiff_add_card_inter T A
    have hm := card_le_card (inter_subset_right (s₁ := T) (s₂ := A))
    omega
  have hh (q) (hq : q ∈ T \ A) : 2 ≤ degree (σ * τ) (keep hi hs) q :=
    hd _ (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
  have hk := sum_le_sum hh
  rw [sum_const_nat (fun _ _ => rfl)] at hk
  have hu := hk.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
  rw [show T = active (σ * τ) (keep hi hs) from rfl,degree_sum] at hu
  have hr := rank hf hi hs
  dsimp only at hr
  unfold T at he
  omega

end Planar.Sweep.Interface
end

-- Planar.SweepColorBreaks
section
/-!
# Bounded exceptional faces and components of Ω

Deleting the J,O edges can interrupt a regular contour only at
tricolor faces. The binary cycle rank together with the exceptional
face count therefore bounds the number of connected dual pieces.
-/

namespace Planar.Sweep.Local

open Finset Demand Equiv Rotation Interface

variable {V D : Type} [DecidableEq V] [Fintype D]
  {es : Edges V} {σ τ ρ : Perm D} {v : D → V} {C : Colors V}
  {q : Quotient (orb ρ)} {d : D} {X Y S : Finset V}
variable [Fintype V]

theorem ColorBounds.omega_primal (b : ColorBounds es C) (h : RotationMap es σ τ v) :
    comps σ (keep h.inv (C.omegaStable h.inv v).compl) ≤ liveBudget := by
  have hh := keep_comps σ h.inv (crossing_stable h.inv ((· ∈ C.L) ∘ v)).compl
    (C.omegaStable h.inv v).compl (Set.compl_subset_compl.mpr (C.omega_subset τ v))
  exact hh.trans ((h.cell_count (· ∈ C.L)).trans_le
    ((binary_count es C.L).trans_le b.binary))

variable [Nonempty V]

theorem ColorBounds.breaks (b : ColorBounds es C) (h : RotationMap es σ τ v)
    (hc : Connects es) : BreakBounds C σ h.inv v := by
  have hr := ColorBounds.regular_degree (C := C) h
  have hn := Interface.network_bound h.flat h.inv (C.omegaStable h.inv v) (C.breaks (σ * τ) v)
    (fun q ha ht => (hr q ha ht).ge)
  exact ⟨b.break_count h hc,b.break_switches h hc,
    hn.trans (Nat.add_le_add (b.omega_primal h) (b.break_count h hc)),hr⟩

end Planar.Sweep.Local
end

-- Planar.FilterActual
section
/-!
# Identifying the actual marked shape and its breaks
-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {c : Colors α} {E : Finset α}

noncomputable def actual (c : Colors α) (τ : Perm D) (v : D → α) : Shape α D :=
  ⟨c.L,c.omegaEdges τ v⟩

abbrev shapeCost := switchBudget + omegaBudget

variable (hm : RotationMap es σ τ v)
include hm

theorem actual_setup (h : BreakBounds c σ hm.inv v) :
    (actual c τ v).coherent (σ * τ) τ v (c.breaks (σ * τ) v) shapeCost := by
  refine ⟨hm.inv,c.omegaStable hm.inv v,fun d => ?_,c.omega_subset τ v,?_,?_,?_⟩
  · rw [hm.next]
  · have hh (q : Face (σ * τ)) :
        degree (σ * τ) (c.omegaFlip hm.inv v) q ≤ (c.switches (σ * τ) v q).card :=
      card_le_card (ColorBounds.slots_subset hm c q)
    exact (sum_le_sum (fun q _ => hh q)).trans (h.switches.trans (Nat.le_add_right ..))
  · exact h.networks.trans (Nat.le_add_left ..)
  · intro q ha hn
    exact ⟨ColorBounds.slots_eq hm ha (mt Colors.tri_break hn),h.regular q ha hn⟩

theorem actual_old (hl : (actual c τ v).live (σ * τ) q) : ¬ Disjoint (rim v q) c.U := by
  obtain ⟨d,hd,hq⟩ := hl
  exact fun hn => c.omega_U hd (hn.mono_left (ColorBounds.on_face hm hq))

theorem regular_mark (ht : ¬ c.tri (rim v q)) :
    (actual c τ v).live (σ * τ) q ↔ c.omega (rim v q) := by
  have hh (hu : ¬ Disjoint (rim v q) c.U) : Disjoint (rim v q) c.J ∨ Disjoint (rim v q) c.O :=
    or_iff_not_imp_left.mpr fun hj => not_not.mp fun ho => ht ⟨hu,hj,ho⟩
  constructor
  · intro hl
    have hu := actual_old hm hl
    obtain ⟨d,hd,hq⟩ := hl
    have hω : c.omega {v d,v (τ d)} := hd
    have hs := ColorBounds.on_face hm hq
    exact ⟨fun h => hω.1 (h.mono_left hs),fun h => hω.2.1 (h.mono_left hs),hh hu⟩
  intro hw
  have h := hh (c.omega_U hw)
  have hc := rim_changes ((Colors.omega_split h).mp hw)
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hc)
  obtain ⟨hq,he⟩ := Interface.mem_changes.mp hd
  refine ⟨d,?_,hq⟩
  have hs := ColorBounds.on_face hm hq
  change c.omega {v d,v (τ d)}
  rw [Colors.omega_split (h.imp (fun hg => hg.mono_left hs) (fun hg => hg.mono_left hs)),
    split_pair,← hm.next]
  exact he

end Planar.Sweep.Filter
end

-- Planar.SweepPathsOpen
section
/-!
# Opening the marked networks

One choice of an incident face per connected marked network suffices
to open all the remaining closed contours. The choice need only meet
each network, so any other successful guess works too.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Setup.moved_iff (s : Setup φ τ L M E k) :
    d ∈ moved (keep s.inv s.stable) ↔ d ∈ M := by
  rw [moved_keep,mem_moved]
  exact ⟨And.right,fun h => ⟨fun he => s.cross h (congrArg L he.symm),h⟩⟩

theorem Setup.active_at (s : Setup φ τ L M E k) (h : d ∈ M) :
    face φ d ∈ active φ (keep s.inv s.stable) :=
  mem_active.mpr ⟨d,s.moved_iff.mpr h,rfl⟩

theorem Setup.open_faces (s : Setup φ τ L M E k) : ∃ B, Opened s B := by
  let β := keep s.inv s.stable
  let N := networks φ β
  have hh (n : N) : ∃ d ∈ moved β, Quotient.mk (conn φ β) d = n.val :=
    mem_networks.mp n.property
  choose f hf he using hh
  let A := univ.image (fun n : N => face φ (f n))
  have hs : (E ∪ A) \ E ⊆ A :=
    fun d hd => (mem_union.mp (mem_sdiff.mp hd).1).resolve_left (mem_sdiff.mp hd).2
  refine ⟨E ∪ A,subset_union_left,?_,?_,?_⟩
  · have hc : A.card ≤ N.card := by
      exact card_image_le.trans (by simp)
    exact (card_le_card hs).trans (hc.trans s.small)
  · intro q hq
    obtain ⟨n,_,rfl⟩ := mem_image.mp (hs hq)
    exact mem_active.mpr ⟨_,hf n,rfl⟩
  intro d hd
  let n : N := ⟨Quotient.mk _ d,mem_networks.mpr ⟨d,s.moved_iff.mpr hd,rfl⟩⟩
  exact ⟨f n,Quotient.exact (he n).symm,mem_union_right _
    (mem_image.mpr ⟨n,mem_univ _,rfl⟩)⟩

theorem Opened.regular (h : Opened s B) (ha : q ∈ active φ (keep s.inv s.stable))
    (hn : q ∉ B) :
    corners φ (keep s.inv s.stable) q = Interface.changes φ q L ∧ degree φ (keep s.inv s.stable) q = 2 :=
  s.regular q ha (fun hq => hn (h.old hq))

theorem Opened.bound (h : Opened s B) :
    ∑ q ∈ B, degree φ (keep s.inv s.stable) q ≤ 3 * k := by
  rw [← sum_sdiff h.old,sum_const_nat (s := B \ E) (m := 2)
    (fun q hq => (s.regular q (h.added hq) (mem_sdiff.mp hq).2).2)]
  have := s.bound
  have := h.count
  omega

end Planar.Sweep.Paths
end

-- Planar.SweepPathsPair
section
/-!
# The oriented pair on a regular face

The two changes of a binary label around a face have opposite
orientations. This holds for permutations with repeated vertex visits.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

omit [Fintype D] in
theorem face_turn (φ : Perm D) (d : D) : face φ (φ d) = face φ d :=
  Quotient.sound (orb_apply φ d)

theorem two_changes (h : (Interface.changes φ q L).card = 2) :
    ∃ a b, ¬ L a ∧ L b ∧ Interface.changes φ q L = {a,b} := by
  let X := univ.filter (fun d => face φ d = q ∧ L d)
  let Y := univ.filter (fun d => φ d ∈ X)
  have he : Y.image φ = X := by
    ext x
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hd).2
    · intro h
      obtain ⟨d,rfl⟩ := φ.surjective x
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hh : Interface.changes φ q L = (Y \ X) ∪ (X \ Y) := by
    ext d
    rw [mem_changes]
    change face φ d = q ∧ _ ↔ _
    simp only [mem_union,mem_sdiff,Y,X,mem_filter,mem_univ,true_and,face_turn]
    by_cases h : face φ d = q <;>
      by_cases h₁ : L d <;> by_cases h₂ : L (φ d) <;> simp [h,h₁,h₂]
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ φ.injective] at hc
  have hd : Disjoint (Y \ X) (X \ Y) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [hh,card_union_of_disjoint hd] at h
  have h₁ := card_sdiff_add_card_inter X Y
  have h₂ := card_sdiff_add_card_inter Y X
  rw [inter_comm] at h₂
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (Y \ X).card = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (X \ Y).card = 1 by omega)
  have ha' := mem_sdiff.mp (show a ∈ Y \ X by rw [ha]; exact mem_singleton_self _)
  have hb' := mem_sdiff.mp (show b ∈ X \ Y by rw [hb]; exact mem_singleton_self _)
  have hq := (mem_filter.mp (mem_filter.mp ha'.1).2).2.1
  rw [face_turn] at hq
  exact ⟨a,b,fun hl => ha'.2 (mem_filter.mpr ⟨mem_univ _,hq,hl⟩),
    (mem_filter.mp hb'.1).2.2,by rw [hh,ha,hb,singleton_union]⟩

omit [Fintype D] in
theorem Letter.old (h : Letter L M a) : ¬ L a := h.2

theorem Setup.flips (s : Setup φ τ L M E k) (hm : d ∈ M) : L (τ d) ↔ ¬ L d := by
  have hn := s.cross hm
  exact ⟨fun h hd => hn (propext (iff_of_true hd h)),fun h => not_not.mp
    fun hd => hn (propext (iff_of_false h hd))⟩

theorem Setup.back (s : Setup φ τ L M E k) (h : Letter L M a) :
    τ a ∈ M ∧ L (τ a) :=
  ⟨(s.stable _).mpr h.1,(s.flips h.1).mpr h.2⟩

theorem Setup.front (s : Setup φ τ L M E k) (hm : a ∈ M) (h : L a) :
    Letter L M (τ a) :=
  ⟨(s.stable _).mpr hm,fun hn => (s.flips hm).mp hn h⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsUnique
section
/-!
# Uniqueness of the predecessor and the successor

At a regular marked face there is a single letter starting at it and
a single letter ending at it, even if the two are initially allowed
to be the same.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.pair (h : Opened s B) (ha : q ∈ active φ (keep s.inv s.stable))
    (hn : q ∉ B) :
    ∃ x a, Letter L M x ∧ Letter L M a ∧ face φ x = q ∧ face φ (τ a) = q ∧
      corners φ (keep s.inv s.stable) q = {x,τ a} := by
  obtain ⟨he,hc⟩ := h.regular ha hn
  rw [degree,he] at hc
  obtain ⟨x,b,hx,hb,hh⟩ := two_changes hc
  have hx' := mem_corners.mp (show x ∈ corners φ (keep s.inv s.stable) q by rw [he,hh]; simp)
  have hb' := mem_corners.mp (show b ∈ corners φ (keep s.inv s.stable) q by rw [he,hh]; simp)
  refine ⟨x,τ b,⟨s.moved_iff.mp hx'.1,hx⟩,s.front (s.moved_iff.mp hb'.1) hb,hx'.2,?_,?_⟩
  · rw [s.inv]
    exact hb'.2
  rw [s.inv,he,hh]

theorem Opened.regular_unique (h : Opened s B)
    (hx : x ∈ M) (hy : y ∈ M) (hl : L x ↔ L y)
    (he : face φ x = face φ y) (hn : face φ x ∉ B) : x = y := by
  obtain ⟨a,b,ha,hb,_,_,hp⟩ := h.pair (s.active_at hx) hn
  have h₁ : x ∈ corners φ (keep s.inv s.stable) (face φ x) :=
    mem_corners.mpr ⟨s.moved_iff.mpr hx,rfl⟩
  have h₂ : y ∈ corners φ (keep s.inv s.stable) (face φ x) :=
    mem_corners.mpr ⟨s.moved_iff.mpr hy,he.symm⟩
  rw [hp,mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
  · rfl
  · exact (ha.2 (hl.mpr (s.back hb).2)).elim
  · exact (ha.2 (hl.mp (s.back hb).2)).elim
  rfl

theorem Opened.start_unique (h : Opened s B) (hx : Letter L M x) (hy : Letter L M y)
    (he : face φ x = face φ y) (hn : face φ x ∉ B) : x = y :=
  h.regular_unique hx.1 hy.1 (iff_of_false hx.2 hy.2) he hn

theorem Opened.end_unique (h : Opened s B) (ha : Letter L M a) (hb : Letter L M b)
    (he : face φ (τ a) = face φ (τ b)) (hn : face φ (τ a) ∉ B) : a = b :=
  τ.injective (h.regular_unique (s.back ha).1 (s.back hb).1
    (iff_of_true (s.back ha).2 (s.back hb).2) he hn)

theorem Opened.predecessor (h : Opened s B) (hx : Letter L M x) (hn : face φ x ∉ B) :
    ∃ a, Letter L M a ∧ face φ (τ a) = face φ x := by
  obtain ⟨_,a,_,ha,_,he,_⟩ := h.pair (s.active_at hx.1) hn
  exact ⟨a,ha,he⟩

theorem Opened.successor (h : Opened s B) (ha : Letter L M a) (hn : face φ (τ a) ∉ B) :
    ∃ x, Letter L M x ∧ face φ x = face φ (τ a) := by
  obtain ⟨x,_,hx,_,he,_,_⟩ := h.pair (s.active_at (s.back ha).1) hn
  exact ⟨x,hx,he⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsClosed
section
/-!
# An uncovered set would be a union of closed networks

Following predecessors on a finite set of uncovered letters gives an
injection from that set to itself. It is then also possible to follow
successors. No marked edge can take us out of the uncovered faces.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

structure Closed (φ τ : Perm D) (L : D → Prop) (M : Set D)
    (B : Finset (Face φ)) (R : D → Prop) : Prop where
  letter : ∀ ⦃x⦄, R x → Letter L M x
  internal : ∀ ⦃x⦄, R x → face φ x ∉ B
  prev : ∀ ⦃a x⦄, Letter L M a → R x → face φ x = face φ (τ a) → R a

def touched (φ : Perm D) (R : D → Prop) (d : D) :=
  ∃ x, R x ∧ face φ d = face φ x

variable [Fintype D] {s : Setup φ τ L M E k} {R : D → Prop}

theorem Closed.forward (c : Closed φ τ L M B R) (h : Opened s B) (ha : R a) :
    ∃ x, R x ∧ face φ (τ a) = face φ x := by
  let A := {x // R x}
  have hh (x : A) : ∃ a : A, face φ (τ a.val) = face φ x.val := by
    obtain ⟨a,ha,he⟩ := h.predecessor (c.letter x.property) (c.internal x.property)
    exact ⟨⟨a,c.prev ha x.property he.symm⟩,he⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro x y he
    have hh := (hf x).symm.trans ((congrArg (fun a : A => face φ (τ a.val)) he).trans (hf y))
    exact Subtype.ext (h.start_unique (c.letter x.property) (c.letter y.property)
      hh (c.internal x.property))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi (⟨a,ha⟩ : A)
  refine ⟨x.val,x.property,?_⟩
  have he := hf x
  rw [hx] at he
  exact he

theorem Closed.along (c : Closed φ τ L M B R) (h : Opened s B) (ha : Letter L M a) :
    touched φ R (τ a) ↔ touched φ R a := by
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨a,c.prev ha hx he.symm,rfl⟩
  rintro ⟨x,hx,he⟩
  have hh := h.start_unique (c.letter hx) ha he.symm (c.internal hx)
  subst x
  exact c.forward h hx

theorem Closed.edge (c : Closed φ τ L M B R) (h : Opened s B) (d : D) :
    touched φ R (keep s.inv s.stable d) = touched φ R d := by
  by_cases hm : d ∈ M
  · rw [keep_eq _ _ hm]
    by_cases hl : L d
    · have he := c.along h (s.front hm hl)
      rw [s.inv] at he
      exact propext he.symm
    exact propext (c.along h ⟨hm,hl⟩)
  rw [keep_ne _ _ hm]

theorem Closed.empty (c : Closed φ τ L M B R) (h : Opened s B) : ¬ R d := by
  intro hd
  have hh : ∀ a b, conn φ (keep s.inv s.stable) a b → touched φ R a = touched φ R b := by
    refine closure_orbit_le (t := Setoid.ker (touched φ R)) ?_
    intro g hg x
    rcases hg with he|he
    · rw [he]
      change touched φ R (φ x) = touched φ R x
      unfold touched
      rw [face_turn]
    rw [show g = keep s.inv s.stable from he]
    exact c.edge h x
  obtain ⟨a,he,ha⟩ := h.hits d (c.letter hd).1
  obtain ⟨x,hx,hq⟩ := (hh _ _ he).mp (show touched φ R d from ⟨d,hd,rfl⟩)
  exact c.internal hx (hq ▸ ha)

end Planar.Sweep.Paths
end

-- Planar.SweepPathsWalk
section
/-!
# Initial segments of directed words

The initialSegment formulation of adjacency is the same one used when
comparing words in two different colorings.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

theorem snoc_eq (h : u ++ [x] = v ++ [y]) : u = v ∧ x = y := by
  have he : x = y := by simpa using congrArg List.getLast? h
  subst y
  exact ⟨List.append_cancel_right h,rfl⟩

theorem snoc_split (h : u <+: v ++ [x]) : u <+: v ∨ u = v ++ [x] := by
  obtain ⟨w,hw⟩ := h
  induction w using List.reverseRecOn with
  | nil => exact .inr (by simpa using hw)
  | append_singleton w y =>
    rw [← List.append_assoc] at hw
    exact .inl ⟨w,(snoc_eq hw).1⟩

theorem Walk.take (h : Walk φ τ L M B w) (hp : u <+: w) : Walk φ τ L M B u :=
  ⟨fun _ h' => h.letters (hp.subset h'),fun _ h' => h.first (h'.trans hp),
    fun _ _ _ h' => h.next (h'.trans hp)⟩

theorem Walk.init (h : Walk φ τ L M B (p ++ [x])) : Walk φ τ L M B p :=
  h.take (List.prefix_append ..)

theorem Walk.end_letter (h : Walk φ τ L M B (p ++ [x])) : Letter L M x :=
  h.letters (List.mem_append_right _ (List.mem_singleton_self _))

theorem Walk.start (ha : Letter L M a) (he : face φ a ∈ B) :
    Walk φ τ L M B [a] := by
  refine ⟨fun d hd => (List.mem_singleton.mp hd).symm ▸ ha,?_,?_⟩
  · intro x hx
    have hh := hx.subset (List.mem_singleton_self x)
    exact (List.mem_singleton.mp hh).symm ▸ he
  intro p b x hx
  have hh := hx.length_le
  simp at hh

theorem Walk.extend (h : Walk φ τ L M B (p ++ [a])) (hx : Letter L M x)
    (he : face φ x = face φ (τ a)) (hn : face φ x ∉ B) :
    Walk φ τ L M B ((p ++ [a]) ++ [x]) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact h.letters hd
    exact (List.mem_singleton.mp hd).symm ▸ hx
  · intro y hy
    rcases snoc_split hy with hy|hy
    · exact h.first hy
    have hh := congrArg List.length hy
    simp at hh
  intro r b y hy
  rcases snoc_split hy with hy|hy
  · exact h.next hy
  obtain ⟨hh,rfl⟩ := snoc_eq hy
  obtain ⟨_,rfl⟩ := snoc_eq hh
  exact ⟨Quotient.exact he,hn⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsSimple
section
/-!
# Prefix uniqueness and simplicity

Reversing the chain from any letter gives its unique preceding walk
up to the first break. Repetition in a walk would give two different
prefixes ending in the repeated letter.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

theorem mem_prefix (h : x ∈ w) : ∃ p, p ++ [x] <+: w := by
  obtain ⟨p,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨p,r,by simp⟩

theorem Walk.step (h : Walk φ τ L M B ((p ++ [a]) ++ [x])) :
    face φ x = face φ (τ a) ∧ face φ x ∉ B := by
  have hh := h.next (List.prefix_refl _)
  exact ⟨Quotient.sound hh.1,hh.2⟩

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.same_prefix (h : Opened s B) (hp : Walk φ τ L M B (p ++ [x]))
    (hr : Walk φ τ L M B (r ++ [x])) : p = r := by
  induction p using List.reverseRecOn generalizing r x with
  | nil =>
    induction r using List.reverseRecOn with
    | nil => rfl
    | append_singleton r b =>
      exact (hr.step.2 (hp.first (List.prefix_refl _))).elim
  | append_singleton p a ih =>
    induction r using List.reverseRecOn with
    | nil => exact (hp.step.2 (hr.first (List.prefix_refl _))).elim
    | append_singleton r b =>
      have he := h.end_unique hp.init.end_letter hr.init.end_letter
        (hp.step.1.symm.trans hr.step.1) (fun hn => hp.step.2 (hp.step.1.symm ▸ hn))
      subst b
      rw [ih hp.init hr.init]

theorem Opened.simple (h : Opened s B) (hw : Walk φ τ L M B w) : w.Nodup := by
  induction w using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton p a ih =>
    refine List.nodup_append.mpr ⟨ih hw.init,by simp,?_⟩
    intro x hx y hy he
    subst y
    have hh := List.mem_singleton.mp hy
    subst x
    obtain ⟨r,hr⟩ := mem_prefix hx
    have he := h.same_prefix (hw.init.take hr) hw
    subst r
    have hk := hr.length_le
    simp at hk

end Planar.Sweep.Paths
end

-- Planar.SweepPathsCover
section
/-!
# Coverage from all sources

A complete word containing the predecessor also contains its unique
successor. Any omitted letters would therefore be a backward closed
set with no sources.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.continues (h : Opened s B) (hw : Word φ τ L M B w)
    (ha : a ∈ w) (hx : Letter L M x) (he : face φ x = face φ (τ a))
    (hn : face φ x ∉ B) : x ∈ w := by
  obtain ⟨p,hp⟩ := mem_prefix ha
  obtain ⟨r,hr⟩ := hp
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    exact (hn (he.symm ▸ hw.last hr.symm)).elim
  | cons y r =>
    have hh : (p ++ [a]) ++ [y] <+: w := ⟨r,by simpa using hr⟩
    have ht := hw.toWalk.take hh
    have he' := h.start_unique hx ht.end_letter (he.trans ht.step.1.symm) hn
    subst x
    exact hh.subset (List.mem_append_right _ (List.mem_singleton_self _))

theorem Opened.covers (h : Opened s B) {ws : List (List D)}
    (hw : ∀ w ∈ ws, Word φ τ L M B w)
    (he : ∀ a, Letter L M a → face φ a ∈ B → a ∈ ws.flatten) (d : D) :
    d ∈ ws.flatten ↔ Letter L M d := by
  constructor
  · intro hd
    obtain ⟨w,hm,hd⟩ := List.mem_flatten.mp hd
    exact (hw w hm).letters hd
  intro hd
  let R := fun x => Letter L M x ∧ x ∉ ws.flatten
  have hn : ∀ ⦃x⦄, R x → face φ x ∉ B := fun x hx hb => hx.2 (he x hx.1 hb)
  have hc : Closed φ τ L M B R := by
    refine ⟨fun _ h => h.1,hn,?_⟩
    intro a x ha hx hh
    refine ⟨ha,fun hm => hx.2 ?_⟩
    obtain ⟨w,hm,h'⟩ := List.mem_flatten.mp hm
    exact List.mem_flatten.mpr ⟨w,hm,h.continues (hw w hm) h' hx.1 hh (hn hx)⟩
  exact not_not.mp fun hm => hc.empty h (d := d) ⟨hd,hm⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsMax
section
/-!
# Growing a word to the next break

There are at most as many letters on a walk as there are darts. Thus
successive extensions must eventually arrive at a break.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.length_le (h : Opened s B) (hw : Walk φ τ L M B w) :
    w.length ≤ Fintype.card D := by
  rw [← List.toFinset_card_of_nodup (h.simple hw)]
  exact card_le_univ _

theorem Opened.grow (h : Opened s B) (hp : Walk φ τ L M B (p ++ [a])) :
    ∃ w, Word φ τ L M B w ∧ p ++ [a] <+: w := by
  induction hn₀ : Fintype.card D - p.length using Nat.strong_induction_on generalizing p a with
  | _ n ih =>
    by_cases ha : face φ (τ a) ∈ B
    · refine ⟨_,⟨hp,by simp,?_,h.simple hp⟩,List.prefix_refl _⟩
      intro r b he
      rw [← (snoc_eq he).2]
      exact ha
    obtain ⟨x,hx,he⟩ := h.successor hp.end_letter ha
    have hh := hp.extend hx he (fun hn => ha (he ▸ hn))
    have hc := h.length_le hp
    simp only [List.length_append,List.length_cons,List.length_nil] at hc
    have hn : Fintype.card D - (p ++ [a]).length < n := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨w,hw,ht⟩ := ih _ hn hh rfl
    exact ⟨w,hw,(List.prefix_append ..).trans ht⟩

theorem Opened.from_source (h : Opened s B) (ha : Letter L M a) (he : face φ a ∈ B) :
    ∃ w, Word φ τ L M B w ∧ [a] <+: w :=
  h.grow (p := []) (Walk.start ha he)

omit [Fintype D] in
theorem initial_letter (ha : [a] <+: w) (hb : [b] <+: w) : a = b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact (List.cons.inj hv).1.symm

theorem Opened.disjoint (h : Opened s B) (hu : Walk φ τ L M B u) (hv : Walk φ τ L M B v)
    (ha : [a] <+: u) (hb : [b] <+: v) (hne : a ≠ b) : List.Disjoint u v := by
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp⟩ := mem_prefix hx
  obtain ⟨r,hr⟩ := mem_prefix hy
  have he := h.same_prefix (hu.take hp) (hv.take hr)
  subst r
  have hh (w : List D) (a : D) (ha : [a] <+: w) (hp : p ++ [x] <+: w) :
      [a] <+: p ++ [x] := by
    rcases List.prefix_or_prefix_of_prefix ha hp with h|h
    · exact h
    obtain ⟨r,he⟩ := h
    have hk := congrArg List.length he
    simp at hk
    have hr : r = [] := by simpa using (show r.length = 0 by omega)
    rw [hr,List.append_nil] at he
    rw [he]
  exact hne (initial_letter (hh u a ha hp) (hh v b hb hr))

end Planar.Sweep.Paths
end

-- Planar.SweepPathsFamily
section
/-!
# The word family for any accepted break set

The words are indexed by the outgoing marked darts at the breaks.
Their concatenation contains each marked letter exactly once.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

noncomputable def sources (φ : Perm D) (L : D → Prop)
    (M : Set D) (B : Finset (Face φ)) :=
  univ.filter (fun a => Letter L M a ∧ face φ a ∈ B)

theorem mem_sources : a ∈ sources φ L M B ↔ Letter L M a ∧ face φ a ∈ B := by
  simp [sources]

theorem Opened.sources_bound (h : Opened s B) : (sources φ L M B).card ≤ 3 * k := by
  refine le_trans ?_ h.bound
  rw [card_eq_sum_card_fiberwise (s := sources φ L M B) (t := B)
    (f := face φ) (fun d hd => (mem_sources.mp hd).2)]
  apply sum_le_sum
  intro q _
  apply card_le_card
  intro d hd
  obtain ⟨hd,hq⟩ := mem_filter.mp hd
  exact mem_corners.mpr ⟨s.moved_iff.mpr (mem_sources.mp hd).1.1,hq⟩

theorem Opened.family (h : Opened s B) : ∃ ws, Family φ τ L M B k ws := by
  let A := sources φ L M B
  have hh (a : A) : ∃ w, Word φ τ L M B w ∧ [a.val] <+: w :=
    h.from_source (mem_sources.mp a.property).1 (mem_sources.mp a.property).2
  choose f hf ho using hh
  let l := (univ : Finset A).toList
  have hw : ∀ w ∈ l.map f, Word φ τ L M B w := by
    intro w hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact hf a
  refine ⟨l.map f,hw,h.covers hw ?_,?_,?_⟩
  · intro a ha he
    let x : A := ⟨a,mem_sources.mpr ⟨ha,he⟩⟩
    exact List.mem_flatten.mpr ⟨f x,List.mem_map.mpr ⟨x,by simp [l],rfl⟩,
      (ho x).subset (List.mem_singleton_self _)⟩
  · rw [← List.flatMap_def]
    refine List.nodup_flatMap.mpr ⟨fun a _ => (hf a).simple,?_⟩
    apply (nodup_toList _).imp
    intro a b hab
    exact h.disjoint (hf a).toWalk (hf b).toWalk (ho a) (ho b)
      (fun he => hab (Subtype.ext he))
  simpa [l,A] using h.sources_bound

theorem Setup.decompose (s : Setup φ τ L M E k) :
    ∃ B, Opened s B ∧ ∃ ws, Family φ τ L M B k ws := by
  obtain ⟨B,h⟩ := s.open_faces
  exact ⟨B,h,h.family⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsTravel
section
/-!
# Regular visits along the words

All corners of a regular visited face use the original binary label.
Labels at unvisited faces can be chosen independently.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.transitions (h : Opened s B) (ha : Letter L M a) (hx : Letter L M x)
    (he : face φ x = face φ (τ a)) (hn : face φ x ∉ B) :
    Interface.changes φ (face φ x) L = {x,τ a} := by
  obtain ⟨y,b,hy,hb,hy',hb',hp⟩ := h.pair (s.active_at hx.1) hn
  have he₁ := h.start_unique hx hy hy'.symm hn
  have he₂ := h.end_unique ha hb (he.symm.trans hb'.symm) (fun hh => hn (he.symm ▸ hh))
  subst y b
  rw [← (h.regular (s.active_at hx.1) hn).1,hp]

theorem Opened.visit (h : Opened s B) (ha : Letter L M a) (hx : Letter L M x)
    (he : face φ x = face φ (τ a)) (hn : face φ x ∉ B)
    {P : D → Prop} (hp : ∀ z, orb φ z x → (P z ↔ L z)) : Words.Visit φ τ P a x := by
  have h₀ : orb φ (τ a) x := Quotient.exact he.symm
  have h₁ := (hp x ((orb _).refl _))
  have h₂ := (hp (φ x) (orb_apply φ _)).trans (s.turn _)
  have h₃ := hp _ h₀
  have h₄ := (hp _ ((orb _).trans (orb_apply φ _) h₀)).trans (s.turn _)
  rw [s.inv] at h₄
  refine ⟨Quotient.exact he,fun h => hx.2 (h₁.mp h),h₂.mpr (s.back hx).2,
    h₃.mpr (s.back ha).2,fun h => ha.2 (h₄.mp h),?_⟩
  intro z hz hzx hza
  rw [hp z hz,hp _ ((orb _).trans (orb_apply φ z) hz)]
  by_contra hl
  have hh : z ∈ Interface.changes φ (face φ x) L := mem_changes.mpr ⟨Quotient.sound hz,hl⟩
  rw [h.transitions ha hx he hn,mem_insert,mem_singleton] at hh
  exact hh.elim hzx hza

theorem Walk.travel (hw : Walk φ τ L M B w) (h : Opened s B)
    {P : D → Prop} (hp : ∀ x ∈ M, face φ x ∉ B → ∀ z, orb φ z x → (P z ↔ L z)) :
    Words.Travel φ τ P w := by
  intro p a x hh
  have ht := hw.take hh
  exact h.visit ht.init.end_letter ht.end_letter ht.step.1 ht.step.2
    (hp x ht.end_letter.1 ht.step.2)

def Setup.live (s : Setup φ τ L M E k) (B : Finset (Face φ)) (d : D) : Prop :=
  face φ d ∈ active φ (keep s.inv s.stable) ∧ face φ d ∉ B ∧ L d

theorem Walk.travel_live (hw : Walk φ τ L M B w) (h : Opened s B) :
    Words.Travel φ τ (s.live B) w := by
  apply hw.travel h
  intro x hx hn z hz
  have he : face φ z = face φ x := Quotient.sound hz
  rw [Setup.live,he]
  exact ⟨fun h => h.2.2,fun hl => ⟨s.active_at hx,hn,hl⟩⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsVisits
section
/-!
# Internal face visits

The enlarged set of breaks still satisfies the same local setup, with
three times the original budget. Each remaining active face is visited.
Any later visit to the same face would use the same exit.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Opened.enlarged (h : Opened s B) : Setup φ τ L M B (3*k) :=
  ⟨s.inv,s.stable,s.turn,s.cross,h.bound,s.small.trans (by omega),fun _ => h.regular⟩

theorem Opened.card_le (h : Opened s B) : B.card ≤ E.card + k := by
  have hc := card_sdiff_add_card_eq_card h.old
  have := h.count
  omega

theorem Opened.opens (h : Opened s B) : Opened h.enlarged B := by
  refine ⟨Subset.rfl,by simp,?_,h.hits⟩
  rw [sdiff_self]
  exact empty_subset _

theorem Walk.new_face (hw : Walk φ τ L M B w) (h : Opened s B)
    (hp : (p ++ [a]) ++ [x] <+: w) (hd : d ∈ p ++ [a]) : ¬ orb φ d x := by
  intro ho
  have ht := hw.take hp
  have he := h.start_unique ht.end_letter (ht.init.letters hd)
    (Quotient.sound ((orb _).symm ho)) ht.step.2
  exact (List.nodup_append.mp (h.simple ht)).2.2 d hd x (List.mem_singleton_self _) he.symm

theorem Opened.visit_unique (h : Opened s B) (hu : Walk φ τ L M B u)
    (hv : Walk φ τ L M B v) (hp : (p ++ [a]) ++ [x] <+: u)
    (hr : (r ++ [b]) ++ [y] <+: v) (he : orb φ x y) :
    p = r ∧ a = b ∧ x = y := by
  have ht := hu.take hp
  have hk := hv.take hr
  have hxy := h.start_unique ht.end_letter hk.end_letter (Quotient.sound he) ht.step.2
  subst y
  have hh := snoc_eq (h.same_prefix ht hk)
  exact ⟨hh.1,hh.2,rfl⟩

variable {ws : List (List D)}

omit [Fintype D] in
theorem Family.visit (f : Family φ τ L M B k ws) (hx : Letter L M x) (hn : face φ x ∉ B) :
    ∃ w ∈ ws, ∃ p a, (p ++ [a]) ++ [x] <+: w := by
  obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp ((f.covers x).mpr hx)
  obtain ⟨p,hp⟩ := mem_prefix hm
  induction p using List.reverseRecOn with
  | nil => exact (hn ((f.words w hw).first hp)).elim
  | append_singleton p a => exact ⟨w,hw,p,a,hp⟩

theorem Family.visits (f : Family φ τ L M B k ws) (h : Opened s B)
    (ha : q ∈ active φ (keep s.inv s.stable)) (hn : q ∉ B) :
    ∃ w ∈ ws, ∃ p a x, (p ++ [a]) ++ [x] <+: w ∧ face φ x = q := by
  obtain ⟨x,_,hx,_,he,_⟩ := h.pair ha hn
  obtain ⟨w,hw,p,a,hp⟩ := f.visit hx (fun h => hn (he ▸ h))
  exact ⟨w,hw,p,a,x,hp,he⟩

end Planar.Sweep.Paths
end

-- Planar.SweepPathsReach
section
/-!
# Testing whether the breaks open every network

Slots are adjacent along the face walk in either direction, and
across a marked edge. Connectivity of this relation agrees with the
component equivalence of the restricted dual permutation.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}
open Relation

def link (φ τ : Perm D) (M : Set D) (a b : D) :=
  φ a = b ∨ φ b = a ∨ a ∈ M ∧ τ a = b

theorem conn_iff (φ : Perm D) (hi : Function.Involutive τ) (hs : Stable τ M) (a b : D) :
    conn φ (keep hi hs) a b ↔ ReflTransGen (link φ τ M) a b := by
  constructor
  · intro h
    let P := ReflTransGen (link φ τ M) a
    have hh : ∀ a b, conn φ (keep hi hs) a b → P a = P b := by
      refine closure_orbit_le (t := Setoid.ker P) ?_
      intro g hg x
      change P (g x) = P x
      rcases hg with he|he
      · rw [he]
        exact propext ⟨fun h => h.tail (.inr (.inl rfl)),fun h => h.tail (.inl rfl)⟩
      rw [show g = keep hi hs from he]
      by_cases hm : x ∈ M
      · rw [keep_eq hi hs hm]
        exact propext ⟨fun h => h.tail (.inr (.inr ⟨(hs x).mpr hm,hi x⟩)),
          fun h => h.tail (.inr (.inr ⟨hm,rfl⟩))⟩
      rw [keep_ne hi hs hm]
    exact (hh a b h).mp ReflTransGen.refl
  intro h
  induction h with
  | refl => exact (conn _ _).refl _
  | @tail x y _ hh ih =>
    apply (conn _ _).trans ih
    rcases hh with he|he|⟨hm,he⟩
    · subst y
      exact (conn _ _).symm (vert_in_conn _ _ _)
    · subst x
      exact vert_in_conn _ _ _
    subst y
    rw [← keep_eq hi hs hm]
    exact (conn _ _).symm (edge_in_conn _ _ _)

theorem hits_iff (φ : Perm D) (hi : Function.Involutive τ) (hs : Stable τ M)
    (B : Finset (Face φ)) :
    Hits φ hi hs B ↔
      ∀ d ∈ M, ∃ a, ReflTransGen (link φ τ M) d a ∧ face φ a ∈ B := by
  simp only [Hits,conn_iff]

end Planar.Sweep.Paths
end

-- Planar.SweepPathsCertificate
section
/-!
# An observable certificate for arbitrary guesses

A candidate may fail the regularity conditions before any words have
been constructed. It suffices to check cardinalities and transitions
on slots, together with reachability. If the check succeeds the number
of marked networks is bounded by the number of marked break slots.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}
open Relation

variable [Fintype D]

noncomputable def boundary (φ : Perm D) (M : Set D) (B : Finset (Face φ)) :=
  univ.filter (fun d => d ∈ M ∧ face φ d ∈ B)

noncomputable def marked (φ : Perm D) (M : Set D) (q : Face φ) :=
  univ.filter (fun d => d ∈ M ∧ face φ d = q)

theorem mem_boundary : d ∈ boundary φ M B ↔ d ∈ M ∧ face φ d ∈ B := by
  simp [boundary]

theorem mem_marked : d ∈ marked φ M q ↔ d ∈ M ∧ face φ d = q := by
  simp [marked]

def Certified (φ τ : Perm D) (L : D → Prop) (M : Set D) (B : Finset (Face φ)) (k : ℕ) :=
  (boundary φ M B).card ≤ k ∧
  (∀ d ∈ M, face φ d ∉ B →
    marked φ M (face φ d) = Interface.changes φ (face φ d) L ∧ (marked φ M (face φ d)).card = 2) ∧
  (∀ d ∈ M, ∃ a, ReflTransGen (link φ τ M) d a ∧ face φ a ∈ B)

theorem marked_eq (hi : Function.Involutive τ) (hs : Stable τ M) (hc : M ⊆ crossing τ L)
    (φ : Perm D) (q : Face φ) :
    marked φ M q = corners φ (keep hi hs) q := by
  ext d
  rw [mem_marked,mem_corners,moved_keep,mem_moved]
  exact ⟨fun h => ⟨⟨fun he => hc h.1 (congrArg L he.symm),h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩

theorem boundary_card (hi : Function.Involutive τ) (hs : Stable τ M) (hc : M ⊆ crossing τ L)
    (φ : Perm D) (B : Finset (Face φ)) :
    (boundary φ M B).card = ∑ q ∈ B, degree φ (keep hi hs) q := by
  rw [card_eq_sum_card_fiberwise (s := boundary φ M B) (t := B)
    (f := face φ) (fun d hd => (mem_boundary.mp hd).2)]
  apply sum_congr rfl
  intro q hq
  rw [degree,← marked_eq hi hs hc]
  apply congrArg Finset.card
  ext d
  rw [mem_filter,mem_boundary,mem_marked]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩

theorem Opened.certified {s : Setup φ τ L M E k} (h : Opened s B) :
    Certified φ τ L M B (3*k) := by
  refine ⟨(boundary_card s.inv s.stable s.cross _ _).trans_le h.bound,?_,
    (hits_iff _ _ _ _).mp h.hits⟩
  intro d hd hn
  rw [marked_eq s.inv s.stable s.cross]
  exact h.regular (s.active_at hd) hn

end Planar.Sweep.Paths
end

-- Planar.SweepPathsSufficient
section
/-!
# Sufficiency of the network certificate

A marked component reaching a break contains a marked incidence at
that break, even if the particular slot reached there is unmarked.
Thus the certificate controls all original numerical hypotheses.
-/

namespace Planar.Sweep.Paths
open Finset Rotation Interface Equiv
open scoped Classical

variable {D : Type} {φ τ : Perm D} {L : D → Prop} {M : Set D}
  {E B : Finset (Face φ)} {k : ℕ} {a b d x y z : D} {q : Face φ}
  {u v w p r : List D}

variable [Fintype D] {s : Setup φ τ L M E k}

theorem Hits.networks (hi : Function.Involutive τ) (hs : Stable τ M) (h : Hits φ hi hs B) :
    (Interface.networks φ (keep hi hs)).card ≤ (boundary φ M B).card := by
  let β := keep hi hs
  have hh : Interface.networks φ β ⊆ (boundary φ M B).image (Quotient.mk (conn φ β)) := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_networks.mp hn
    obtain ⟨a,ha,hb⟩ := h d ((moved_keep hi hs d).mp hd).2
    have he : Interface.project φ β (face φ d) = Interface.project φ β (face φ a) := Quotient.sound ha
    have hu : face φ d ∈ active φ β := mem_active.mpr ⟨d,hd,rfl⟩
    have hv : face φ a ∈ active φ β := by
      by_contra hn
      exact hn (isolated hn he ▸ hu)
    obtain ⟨x,hx,hx'⟩ := mem_active.mp hv
    change face φ x = face φ a at hx'
    refine mem_image.mpr ⟨x,mem_boundary.mpr
      ⟨((moved_keep hi hs x).mp hx).2,hx'.symm ▸ hb⟩,?_⟩
    exact (congrArg (Interface.project φ β) hx').trans he.symm
  exact (card_le_card hh).trans card_image_le

theorem Certified.setup (h : Certified φ τ L M B k)
    (hi : Function.Involutive τ) (hs : Stable τ M)
    (ht : ∀ d, L (φ d) ↔ L (τ d)) (hc : M ⊆ crossing τ L) : Setup φ τ L M B k := by
  have hh := (hits_iff φ hi hs B).mpr h.2.2
  refine ⟨hi,hs,ht,hc,(boundary_card hi hs hc φ B).symm.trans_le h.1,
    (hh.networks hi hs).trans h.1,?_⟩
  intro q ha hn
  obtain ⟨d,hd,rfl⟩ := mem_active.mp ha
  have hw := h.2.1 d ((moved_keep hi hs d).mp hd).2 hn
  rw [marked_eq hi hs hc] at hw
  exact hw

theorem Certified.opened (h : Certified φ τ L M B k)
    (hi : Function.Involutive τ) (hs : Stable τ M)
    (ht : ∀ d, L (φ d) ↔ L (τ d)) (hc : M ⊆ crossing τ L) :
    Opened (h.setup hi hs ht hc) B := by
  exact ⟨Subset.rfl,by simp,by simp,(hits_iff φ hi hs B).mpr h.2.2⟩

end Planar.Sweep.Paths
end

-- Planar.FilterFormat
section
/-!
# A checkable description of a proposed boundary

The support of an ordinary edge determines the mark. On a
nontricolor charged face every switch of a live rim is marked,
including on the breaks. Breaks only skip demands on their rims.

-/

namespace Planar.Sweep.Filter
open Finset Demand Equiv Rotation Interface Paths Local Local.Test
open scoped Classical

variable {α D : Type} [DecidableEq α] {φ σ τ : Perm D} {v : D → α} {es : Edges α}
  {X Y Z K J A C : Finset α} {x y z : α} {d e : D} {a : Local.Test.Stage α}
  {k n : ℕ}

variable [Fintype D] {r t : Shape α D} {B : Finset (Face (σ * τ))} {q : Face (σ * τ)}

variable {ι : Type} {S T : Source α ι} {p : ι → Finset α} {i : ι}
    {b : Local.Boundary ι α} {c : Colors α}

structure Supports (σ τ : Perm D) (v : D → α) (p : ι → Finset α) : Prop where
  edge : ∀ d, ∃ i, p i = {v d,v (τ d)}
  all : ∀ i, (∃ d, p i = {v d,v (τ d)}) ∨ ∃ q : Face (σ * τ), p i = rim v q

noncomputable def Source.shape (S : Source α ι) (τ : Perm D) (v : D → α) (p : ι → Finset α) :
    Shape α D :=
  ⟨S.R ∪ S.J, {d | ∃ i, p i = {v d,v (τ d)} ∧ (S.boundary i).2 ≠ none}⟩

lemma Source.stable (S : Source α ι) (hi : Function.Involutive τ) (v : D → α)
    (p : ι → Finset α) : Stable τ (S.shape τ v p).marks := by
  intro d
  simp only [shape,Set.mem_setOf_eq,hi d,pair_comm (v (τ d)) (v d)]

noncomputable def skipped [Fintype ι] (φ : Perm D) (v : D → α)
    (p : ι → Finset α) (B : Finset (Face φ)) :=
  univ.filter (fun i => ∃ q ∈ B, p i = rim v q)

lemma mem_skipped [Fintype ι] : i ∈ skipped (σ * τ) v p B ↔ ∃ q ∈ B, p i = rim v q := by
  simp [skipped]

structure Format (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (B : Finset (Face (σ * τ))) (t : Shape α D) (b : Local.Boundary ι α) : Prop where
  same : ∀ i j, p i = p j → (b i).1 = (b j).1
  edge : ∀ i d, p i = {v d,v (τ d)} → b i = (false,t.edgeSlots τ v d)
  tri : ∀ i q, p i = rim v q → (b i).1 = true → q ∈ B ∧ (b i).2 = none
  binary : ∀ i (q : Face (σ * τ)), p i = rim v q → (b i).1 = false →
    (b i).2 = t.slots (σ * τ) v q
  exact_marks : ∀ i (q : Face (σ * τ)), p i = rim v q → (b i).1 = false →
    t.live (σ * τ) q → ∀ d, face (σ * τ) d = q →
      ¬ (v d ∈ t.L ↔ v ((σ * τ) d) ∈ t.L) → d ∈ t.marks

def SoundShape (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (B : Finset (Face (σ * τ))) (k : ℕ) (S : Source α ι) :=
  let t := S.shape τ v p
  t.marks ⊆ crossing τ (fun d => v d ∈ t.L) ∧
  Certified (σ * τ) τ (fun d => v d ∈ t.L) t.marks B k ∧
  Format σ τ v p B t S.boundary

theorem SoundShape.setup (h : SoundShape σ τ v p B k S) (hm : RotationMap es σ τ v) :
    (S.shape τ v p).coherent (σ * τ) τ v B k :=
  h.2.1.setup hm.inv (S.stable hm.inv v p) (fun d => by rw [hm.next]) h.1

theorem SoundShape.hits (h : SoundShape σ τ v p B k S) (hm : RotationMap es σ τ v) :
    Paths.Hits (σ * τ) (h.setup hm).inv (h.setup hm).stable B :=
  (hits_iff _ _ _ _).mpr h.2.1.2.2

end Planar.Sweep.Filter
end
