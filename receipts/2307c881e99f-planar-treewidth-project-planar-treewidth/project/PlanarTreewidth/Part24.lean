import PlanarTreewidth.Part23

/-!
# Computing a rotation
-/

set_option linter.unusedSectionVars false

-- Planar.PinShort
section
/-!
# Listing bounded samples over a variable polynomial domain

The length bound is fixed outside the input family. Even very large
fixed bounds are handled symbolically by induction.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

namespace Domain
variable (v : Domain x V)

theorem shortLists (k : ℕ) :
    ∃ L : ∀ i, List (List (V i)), Can x (fun i => pack (pack (v.code i)) (L i)) ∧
      ∀ i l, l ∈ L i ↔ l.length ≤ k := by
  induction k with
  | zero =>
    refine ⟨fun _ => [[]],Can.const x (pair [] []),?_⟩
    intro i l
    simp
  | succ k ih =>
    obtain ⟨L,hL,hk⟩ := ih
    let A := fun i => v.rows i ×ˢ L i
    let f := fun i (p : V i × List (V i)) => p.1 :: p.2
    refine ⟨fun i => [] :: (A i).map (f i),?_,?_⟩
    · have hp := v.listed.product hL
      have hm := hp.mapList (fun i => pack (v.code i)) f
        (Can.item x (fun i => prodCode (v.code i) (pack (v.code i))) A)
      exact (Can.const x []).pair hm
    intro i l
    cases l with
    | nil => simp
    | cons a l =>
      simp [A,f,v.covers,hk]

variable [∀ i, DecidableEq (V i)]
theorem forgetOrder {l : ∀ i, List (V i)}
    (hl : Can x (fun i => pack (v.code i) (l i))) :
    Can x (fun i => v.subsetCode i (l i).toFinset) := by
  have hm := Decides.mem (repr := fun u : Σ i, V i => v.code u.1)
    (a := Sigma.snd) (l := fun u => l u.1) (fun u => v.inj _) v.var (v.lift hl)
  exact v.collectSet _ (hm.congr (fun _ => List.mem_toFinset.symm))

theorem shortSets (k : ℕ) :
    ∃ L : ∀ i, List (Finset (V i)), Can x (fun i => pack (v.subsetCode i) (L i)) ∧
      ∀ i S, S ∈ L i ↔ S.card ≤ k := by
  obtain ⟨L,hL,hk⟩ := v.shortLists k
  refine ⟨fun i => (L i).map List.toFinset,?_,?_⟩
  · have hu : Uniform x (fun i => pack (v.code i)) (fun i l => v.subsetCode i l.toFinset) := by
      apply Uniform.of_call
      intro Y y arg l hx hl
      exact (v.pull arg hx).forgetOrder (l := l) hl
    exact hu.map (b := v.subsetCode) (f := fun _ => List.toFinset) hL
  intro i S
  rw [List.mem_map]
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact (List.toFinset_card_le l).trans ((hk i l).mp hl)
  intro h
  exact ⟨S.toList,(hk _ _).mpr (by simpa using h),S.toList_toFinset⟩

end Domain
end Planar.Stack
end

-- Planar.MachineFilterScreen
section
/-!
# Screening proposals with all bounded openings and guesses
-/

namespace Planar.Stack.FilterAccess
open Equiv Rotation Sweep Sweep.Paths
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {D V : X → Type}
    {σ τ : ∀ i, Perm (D i)} {v : ∀ i, D i → V i}
    [∀ i, DecidableEq (D i)] [∀ i, Fintype (D i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (h : FilterAccess x σ τ v)
    {r t : ∀ i, Sweep.Filter.Shape (V i) (D i)} {B : ∀ i, Finset (Face (σ i * τ i))}
    {a b d e j : ∀ i, D i} {p q : ∀ i, Face (σ i * τ i)}
    {A : ∀ i, Finset (V i)}

open Sweep.Filter Sweep.Local Sweep.Words
variable {I : X → Type} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (u : LocalAccess x m)
    {s : ∀ i, Source (V i) (I i)} {w : ∀ i, Boundary (I i) (V i)}
    {E : ∀ i, Finset (I i)} {z : ∀ i, Guess (I i)} {l : ∀ i, List (Finset (V i))}
variable {s' : ∀ i, Source (V i) (I i)} {L : ∀ i, List (Proposal (V i) (I i))}
    {fac : ∀ i, List (I i)} {n : X → ℕ}
variable (hsame : h.sites = u.sites) (hc : h.Checks u)
    (hg : Can x (fun i => pack (u.labels.guessCode i)
      (Guess.list (m i).ord (fac i) (n i))))
include hsame hc hg

set_option maxHeartbeats 600000 in
theorem guessPass (hb : Can x (fun i => h.faces.subsetCode i (B i)))
    (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (seed : ∀ i, V i)
    (hl : Can x (fun i => pack (u.sites.proposalCode u.labels i) (L i))) :
    Decides x (fun i => ∃ z : Guess (I i), z.Valid (m i).ord (fac i) (n i) ∧
      Pass (σ i) (τ i) (v i) (m i) (seed i)
        (h.tests (m := m) i) (L i) (s i) (B i) z) := by
  let f := u.labels.guessCode
  let gs := fun i => Guess.list (m i).ord (fac i) (n i)
  let a := fun e : Entry gs => e.arg
  have hx := Can.outer x f gs
  have ht := (h.pull a hx).pass (u.pull a hx)
    (congrArg (fun d => Domain.pull d a hx) hsame) (Uniform₂.pull hc a hx)
    (B := fun e => B e.arg) (z := Entry.val) (s := fun e => s e.arg)
    (hb.inEntry f gs) (Can.item x f gs) (hs.inEntry f gs)
    (fun e => seed e.arg) (hl.inEntry f gs)
  apply (Decides.exists_mem hg (fun i z => Pass (σ i) (τ i) (v i) (m i) (seed i)
    (h.tests (m := m) i) (L i) (s i) (B i) z) ht).congr
  intro i
  simp only [Guess.mem_list]

set_option maxHeartbeats 600000 in
theorem survivesCan (hs : Can x (fun i => u.sites.sourceCode u.labels i (s i)))
    (seed : ∀ i, V i)
    (hl : Can x (fun i => pack (u.sites.proposalCode u.labels i) (L i))) :
    Decides x (fun i => Survives (σ i) (τ i) (v i) (m i) (seed i)
      (h.tests (m := m) i) (fac i) (n i) (L i) (s i)) := by
  obtain ⟨O,ho,hok⟩ := h.faces.shortSets cutBudget
  let f := h.faces.subsetCode
  let a := fun e : Entry O => e.arg
  have hx := Can.outer x f O
  have ht := (h.pull a hx).guessPass (u.pull a hx)
    (congrArg (fun d => Domain.pull d a hx) hsame) (Uniform₂.pull hc a hx)
    (fac := fun e => fac e.arg) (n := fun e => n e.arg) (hg.inEntry f O)
    (B := Entry.val) (s := fun e => s e.arg) (Can.item x f O) (hs.inEntry f O)
    (fun e => seed e.arg) (hl.inEntry f O)
  apply (Decides.exists_mem ho (fun i B => ∃ z : Guess (I i),
    z.Valid (m i).ord (fac i) (n i) ∧ Pass (σ i) (τ i) (v i) (m i) (seed i)
      (h.tests (m := m) i) (L i) (s i) B z) ht).congr
  intro i
  simp only [hok,Survives]

set_option maxHeartbeats 600000 in
theorem screenCan (seed : ∀ i, V i)
    (hl : Can x (fun i => pack (u.sites.proposalCode u.labels i) (L i))) :
    Can x (fun i => pack (u.sites.proposalCode u.labels i)
      (screen (σ i) (τ i) (v i) (m i) (seed i)
        (h.tests (m := m) i) (fac i) (n i) (L i))) := by
  let f := u.sites.proposalCode u.labels
  let a := fun e : Entry L => e.arg
  have hx := Can.outer x f L
  have hp := Can.item x f L
  unfold f Domain.proposalCode prodCode at hp
  have ht := (h.pull a hx).survivesCan (u.pull a hx)
    (congrArg (fun d => Domain.pull d a hx) hsame) (Uniform₂.pull hc a hx)
    (fac := fun e => fac e.arg) (n := fun e => n e.arg) (hg.inEntry f L)
    (s := fun e => e.val.1) hp.fst (fun e => seed e.arg) (hl.inEntry f L)
  exact hl.filterList (fun i p => decide (Survives (σ i) (τ i) (v i) (m i)
    (seed i) (h.tests (m := m) i) (fac i) (n i) (L i) p.1)) ht.decide

end Planar.Stack.FilterAccess
end

-- Planar.MachineIntegrateProgram
section
/-!
# Compiling the integration procedure
-/

namespace Planar.Stack.Integrate
open Tree.Radial
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V E : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    {A : ∀ i, Arcs (E i) (V i)} {d : Domain x V} {e : Domain x E}
    {S : ∀ i, Finset (V i)} {T : ∀ i, Finset (E i)}
    {r : ∀ i, V i} {c : ∀ i, E i → ℤ}

theorem canExtend (a : ArcAccess e d A)
    (hs : Can x (fun i => d.subsetCode i (S i))) (ht : Can x (fun i => e.subsetCode i (T i)))
    (hr : Can x (fun i => d.code i (r i))) :
    ArcAccess (e.sum d) d (fun i => extend (A i) (S i) (T i) (r i)) := by
  let G := fun i => extend (A i) (S i) (T i) (r i)
  have hl := a.tail.call Sigma.fst Sigma.snd e.outer e.var
  have hh := a.head.call Sigma.fst Sigma.snd e.outer e.var
  constructor
  · exact e.sumCases d (fun i b => d.code i ((G i).tail b)) hl d.var
  apply e.sumCases d (fun i b => d.code i ((G i).head b))
  · apply ((e.has ht).ite hh hl).congr
    intro u
    by_cases h : u.2 ∈ T u.1 <;> simp [G,extend,h]
  · apply ((d.has hs).ite d.var (d.lift hr)).congr
    intro u
    by_cases h : u.2 ∈ S u.1 <;> simp [G,extend,h]

omit [∀ i, DecidableEq (V i)] in
theorem canPad (d : Domain x V) (ht : Can x (fun i => e.subsetCode i (T i)))
    (hc : Uniform x e.code (fun i a => zcode (c i a))) :
    Uniform x (e.sum d).code (fun i a => zcode (pad (T i) (c i) a)) := by
  apply e.sumCases d (fun i a => zcode (pad (T i) (c i) a))
  · have hh := hc.call Sigma.fst Sigma.snd e.outer e.var
    apply ((e.has ht).ite hh (Can.const _ (zcode 0))).congr
    intro u
    by_cases h : u.2 ∈ T u.1 <;> simp [pad,h]
  · exact Can.const _ (zcode 0)

variable [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]

theorem recover (a : ArcAccess e d A)
    (hs : Can x (fun i => d.subsetCode i (S i))) (ht : Can x (fun i => e.subsetCode i (T i)))
    (hc : Uniform x e.code (fun i a => zcode (c i a)))
    (ne : ∀ i, (S i).Nonempty) (part : ∀ i, Part (A i) (S i) (T i)) :
    Produces x d.potentialCode (fun i => Realizes (A i) (S i) (T i) (c i)) := by
  obtain ⟨r,hr,hv⟩ := d.pick (fun i a => a ∈ S i) (d.has hs) ne
  obtain ⟨w,hw,hg⟩ := (canExtend a hs ht hv).references
    (fun i => (part i).connected (hr i)) hv
  let z := fun i v => if v ∈ S i then Arcs.pair (pad (T i) (c i)) (w i v) else 0
  refine ⟨z,?_,fun i => (part i).realizes (hr i) (hg i)⟩
  let f := (e.sum d).pull Sigma.fst d.outer
  have h₀ := canPad d ht hc
  have h₁ := h₀.call (fun u : Σ j : Σ i, V i, E j.1 ⊕ V j.1 => u.1.1) Sigma.snd
    (f.lift d.outer) f.var
  have h₂ := hw.call (fun u : Σ j : Σ i, V i, E j.1 ⊕ V j.1 => u.1.1)
    (fun u => u.1.2) Sigma.snd (f.lift d.outer) (f.lift d.var) f.var
  have hp := f.pairing (f := fun u => pad (T u.1) (c u.1)) (g := fun u => w u.1 u.2) h₁ h₂
  apply d.storePotential
  apply ((d.has hs).ite hp (Can.const _ (zcode 0))).congr
  intro u
  by_cases h : u.2 ∈ S u.1 <;> simp [z,h]

end Planar.Stack.Integrate
end

-- Planar.TreeOddSites
section
/-!
# Parity supports and prices

Subtracting any two of three flows with common terminals gives a
circulation. Its integer potential can be normalized to an arbitrary
value at the root. The parity support changes only on traversed edges.
-/

namespace Planar.Tree.Radial.Stroke

open Arcs SimpleGraph

variable {V E α ρ : Type*} [Fintype E] {A : Arcs E α} {B : Arcs E ρ}
    {a b c : E → ℤ} {p q : α → ℤ} {x y : ρ} {r : ℤ}

omit [Fintype E] in
lemma sub_potential (hp : A.gradient p = a - c) (hq : A.gradient q = b - c) :
    A.gradient (p - q) = a - b := by
  funext e
  have he := congrFun hp e
  have hf := congrFun hq e
  simp only [gradient, Pi.sub_apply] at he hf ⊢
  omega

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma potential [Fintype ρ] (h : A.Dual B) (ha : B.Flow a x y) (hb : B.Flow b x y)
    (root : α) (r : ℤ) :
    ∃ p, A.gradient p = a - b ∧ p root = r := by
  let _ : Nonempty α := ⟨root⟩
  let _ : Nonempty ρ := ⟨x⟩
  obtain ⟨p,hp⟩ := h.potential (ha.sub_closed hb)
  refine ⟨fun i => p i - p root + r, ?_, by simp⟩
  rw [← hp]
  funext e
  simp only [gradient]
  omega

def oddSites (p : α → ℤ) : Finset α :=
  Finset.univ.filter (fun v => p v % 2 = 1)

omit [DecidableEq α] in
@[simp] lemma mem_oddSites {v : α} : v ∈ oddSites p ↔ p v % 2 = 1 := by simp [oddSites]

lemma oddSites_sub (p q : α → ℤ) : oddSites (p - q) ⊆ oddSites p ∪ oddSites q := by
  intro v hv
  simp only [mem_oddSites, Pi.sub_apply, Finset.mem_union] at hv ⊢
  omega

omit [Fintype E] in
lemma cut_zero (hp : A.gradient p = a - b) {e : E} (ha : a e = 0) (hb : b e = 0) :
    A.cut (oddSites p) e = 0 := by
  have he := congrFun hp e
  rw [Pi.sub_apply, ha, hb, sub_zero, gradient, sub_eq_zero] at he
  rw [cut_zero_iff, mem_oddSites, mem_oddSites, he]

lemma size_oddSites (hp : A.gradient p = a - b) :
    size (A.cut (oddSites p)) ≤ size a + size b := by
  unfold size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := fun ha hb => cut_zero hp (e := e) ha hb
  have hh : (A.cut (oddSites p) e).natAbs ≤ 1 := by
    simp only [cut, gradient, bit]
    split <;> split <;> decide
  omega

lemma mixed_oddSites (hp : A.gradient p = a - c) (hq : A.gradient q = b - c) :
    A.mixed (oddSites p) (oddSites q) (oddSites (p - q)) ≤ size a + size b + size c := by
  unfold size mixed
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hx := fun ha hc => cut_zero hp (e := e) ha hc
  have hy := fun hb hc => cut_zero hq (e := e) hb hc
  have hz := fun ha hb => cut_zero (sub_potential hp hq) (e := e) ha hb
  split <;> omega

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Incidence G α}
    {M : Medial I} {K : ℕ}

lemma low_oddSites (h : Contacts M A) (hp : A.gradient p = a - b)
    (hk : size a + size b ≤ 2 * lowLimit K) : M.Low K (oddSites p) := by
  have hh := (size_oddSites hp).trans hk
  rw [h.order] at hh
  unfold Medial.Low
  omega

lemma stars_oddSites (h : Contacts M A) (hp : A.gradient p = a - c)
    (hq : A.gradient q = b - c) (hk : size a + size b + size c ≤ 2 * K + 1) :
    (I.boundary (oddSites p) ∪ I.boundary (oddSites q) ∪ I.boundary (oddSites (p - q))).card
      ≤ K := by
  have hs := (h.stars _ _ _).trans ((mixed_oddSites hp hq).trans hk)
  omega

end Planar.Tree.Radial.Stroke
end

-- Planar.MachineMeasurements
section
/-!
# Recovering an incidence representative with full protection

Only endpoint information, face discrepancies, and two connected
protected systems are used. Polynomially many offsets replace the
preliminary minimization used to economize on guesses.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {V E F R : Type} {A : Arcs E V} {B : Arcs E R}
    {star : F → Finset V} {rim : F → Finset E}
    {v : E ⊕ F → V → ℤ} {c : E → ℤ} {δ : F → E → ℤ}
    {z : V → ℤ} {f : F → V → ℤ}
variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype R]
    {P Q : Finset V} {T U : Finset E} {a b : R} {h k : V → ℤ}

structure Measured (A : Arcs E V) (B : Arcs E R) (rim : F → Finset E)
    (T U : Finset E) (a b : R) (δ : F → E → ℤ) (v : E ⊕ F → V → ℤ) : Prop where
  route : B.Flow (flow A v) a b
  range : ∀ e, -1 ≤ flow A v e ∧ flow A v e ≤ 1
  first : ∀ e ∈ T, flow A v e = 0
  second : ∀ e ∈ U, flow A v e = 0
  labels : Discrepancy A rim v δ

theorem Measured.recover {M N : ℕ} (hm : Measured A B rim T U a b δ v)
    (dual : A.Dual B) (hc : B.Flow c a b)
    (hf : ∀ j, Realizes A (star j) (rim j) (c + δ j) (f j))
    (np : P.Nonempty) (nq : Q.Nonempty)
    (hp : Realizes A P T c h) (hq : Realizes A Q U c k)
    (hh : ∀ y, (h y).natAbs ≤ M) (hk : ∀ y, (k y).natAbs ≤ N)
    (x : V) :
    ∃ m, valid (limit c V + M + N) m ∧
      Representative (support (ends A) star) (P ∪ Q ∪ {x})
        (vector A c f - lift (offset P Q x h k m)) v := by
  obtain ⟨r,hr⟩ := id np
  obtain ⟨z,hz,h₀⟩ := Stroke.potential dual hc hm.route r 0
  have he := hp.2 z (by
    intro e ht
    rw [hz,Pi.sub_apply,hm.first e ht,sub_zero])
  have hg := hq.2 z (by
    intro e ht
    rw [hz,Pi.sub_apply,hm.second e ht,sub_zero])
  obtain ⟨m,hv,hm'⟩ := offset_exists np nq (bound dual.left h₀ hz hm.range) hh hk he hg x
  exact ⟨m,hv,(vector_eq hz hm.labels hf).correct hm'⟩

end Planar.Stack.Integrate
end

-- Planar.MachineSurvey
section
/-!
# Uniform access to the data for integrating a routed flow
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep.Incidence Sweep.Incidence.Indexed
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V E F R : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (R i)]
    {A : ∀ i, Arcs (E i) (V i)} {B : ∀ i, Arcs (E i) (R i)}
    {star : ∀ i, F i → Finset (V i)} {rim : ∀ i, F i → Finset (E i)}
    {a b : ∀ i, R i} {c : ∀ i, E i → ℤ}
    {δ : ∀ i, F i → E i → ℤ} {f : ∀ i, F i → V i → ℤ}

structure Survey (x : X → Word) (A : ∀ i, Arcs (E i) (V i)) (B : ∀ i, Arcs (E i) (R i))
    (star : ∀ i, F i → Finset (V i)) (rim : ∀ i, F i → Finset (E i)) where
  sites : Domain x V
  darts : Domain x E
  charges : Domain x F
  radial : Domain x R
  primal : ArcAccess darts sites A
  dual : ArcAccess darts radial B
  stars : Uniform x charges.code (fun i j => sites.subsetCode i (star i j))
  rims : Uniform x charges.code (fun i j => darts.subsetCode i (rim i j))
  pairing : ∀ i, (A i).Dual (B i)
  ne : ∀ i j, (star i j).Nonempty
  part : ∀ i j, Part (A i) (star i j) (rim i j)

namespace Survey
variable (s : Survey x A B star rim)

def pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    Survey y (fun j => A (arg j)) (fun j => B (arg j))
      (fun j => star (arg j)) (fun j => rim (arg j)) where
  sites := s.sites.pull arg hx
  darts := s.darts.pull arg hx
  charges := s.charges.pull arg hx
  radial := s.radial.pull arg hx
  primal := s.primal.pull arg hx
  dual := s.dual.pull arg hx
  stars := s.stars.pull arg hx
  rims := s.rims.pull arg hx
  pairing := fun j => s.pairing (arg j)
  ne := fun j => s.ne (arg j)
  part := fun j => s.part (arg j)

def indices := s.darts.sum s.charges

omit [∀ i, DecidableEq (V i)] in
theorem route (ha : Can x (fun i => s.radial.code i (a i)))
    (hb : Can x (fun i => s.radial.code i (b i))) :
    ∃ c : ∀ i, E i → ℤ, Uniform x s.darts.code (fun i e => zcode (c i e)) ∧
      ∀ i, (B i).Flow (c i) (a i) (b i) := by
  obtain ⟨l,hl,hr⟩ := s.dual.route (fun i => (s.pairing i).right) hb ha
  refine ⟨fun i => Arcs.traceFlow (l i),?_,hr⟩
  apply Uniform.of_call
  intro Y y arg v hx hv
  exact Domain.traceValue (e := s.darts.pull arg hx) (l := fun j => l (arg j)) (z := v)
    (hx.trans (hl.reindex arg)) hv

omit [∀ i, DecidableEq (R i)] in
theorem integrate (hc : Uniform x s.darts.code (fun i e => zcode (c i e)))
    (hd : Uniform₂ x s.charges.code s.darts.code (fun i j e => zcode (δ i j e))) :
    ∃ f : ∀ i, F i → V i → ℤ,
      Uniform x s.charges.code (fun i j => s.sites.potentialCode i (f i j)) ∧
      ∀ i j, Realizes (A i) (star i j) (rim i j) (c i + δ i j) (f i j) := by
  apply Uniform.build s.charges.code s.sites.potentialCode
  intro Y y arg j hx hj
  let r := s.pull arg hx
  refine recover r.primal (S := fun t => star (arg t) (j t)) (T := fun t => rim (arg t) (j t))
    (c := fun t => c (arg t) + δ (arg t) (j t)) (s.stars.call arg j hx hj)
    (s.rims.call arg j hx hj) ?_ (fun _ => s.ne _ _) (fun _ => s.part _ _)
  apply Uniform.of_call
  intro Z z g e hy he
  have ha := hy.trans (hx.reindex g)
  exact (hc.call (arg ∘ g) e ha he).zadd
    (hd.call (arg ∘ g) (fun u => j (g u)) e ha (hy.trans (hj.reindex g)) he)

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachineParts
section
/-!
# Connected supports for integration

Two protected cases use the ordinary graph restricted to a set of
eligible arcs. Facial integration uses the cyclic order of one star.
-/

namespace Planar.Stack.Integrate
open Tree.Radial Sweep Finset
variable {V E F : Type} [DecidableEq V] {S : Finset V} {T : Finset E}

def restrict (A : Arcs E V) (S : Finset V) (T : Finset E) :=
  T.filter (fun a => A.tail a ∈ S ∧ A.head a ∈ S)

theorem restricted (A : Arcs E V) {l : List E} (hp : ∀ a ∈ l, a ∈ T)
    (h : Spans (l.map (ends A)) S) : Part A S (restrict A S T) := by
  refine ⟨fun _ ha => (mem_filter.mp ha).2,?_⟩
  intro u hu x hx y hy
  by_contra hn
  let X := S.filter (fun a => u a = u x)
  obtain ⟨e,he,hs,hh⟩ := h.split_edge
    (X := X) ⟨⟨x,hx,mem_filter.mpr ⟨hx,rfl⟩⟩,y,hy,fun h => hn (mem_filter.mp h).2.symm⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have ht : A.tail a ∈ S := hs (mem_insert_self ..)
  have he : A.head a ∈ S := hs (mem_insert_of_mem (mem_singleton_self _))
  have hv := hu a (mem_filter.mpr ⟨hp a ha,ht,he⟩)
  exact (Demand.split_pair ..).mp hh (by simp [X,ends,ht,he,hv])

variable [Fintype E] [DecidableEq F]

theorem starPart (r : Rims V E F) (v : F) :
    Part (⟨r.site,fun a => r.site (r.rotate a)⟩ : Arcs E V) (r.star v) (r.darts v) := by
  constructor
  · intro a ha
    rw [← r.mem_darts.mp ha]
    exact ⟨r.here a,r.next_here a⟩
  intro u hu x hx y hy
  obtain ⟨a,ha,rfl⟩ := r.mem_star.mp hx
  obtain ⟨b,hb,rfl⟩ := r.mem_star.mp hy
  let p := fun d => r.vertex d = v ∧ u (r.site d) = u (r.site a)
  have he (d : E) : p (r.rotate d) ↔ p d := by
    unfold p
    rw [r.preserves]
    apply and_congr_right
    intro hd
    exact iff_of_eq (congrArg (· = u (r.site a)) (hu d (r.mem_darts.mpr hd)).symm)
  exact ((r.cyclic p he a b (ha.trans hb.symm)).mp ⟨ha,rfl⟩).2.symm

end Planar.Stack.Integrate
end

-- Planar.MachineIndexedInput
section
/-!
# Effective incidence minimization on indexed edges and stars
-/

namespace Planar.Stack.BoxInput
open Planar.Sweep.Incidence.Indexed
variable {X : Type} {x : X → Word} {V E F : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (d : Domain x V) (e : Domain x E) (f : Domain x F)
    {t : X → ℕ} {edge : ∀ i, E i → V i × V i} {star : ∀ i, F i → Finset (V i)}

noncomputable def indexed
    (ho : Uniform x e.code (fun i a => Cut.Hyper.edgeCode d i (edge i a)))
    (hs : Uniform x f.code (fun i a => d.subsetCode i (star i a)))
    (ht : Can x (fun i => unary (t i))) (pos : ∀ i, 1 ≤ t i)
    (hc : ∀ i, Demand.Connects ((e.rows i).map (edge i))) :
    BoxInput x (fun i => Sweep.Incidence.Indexed.support (edge i) (star i)) (fun i => ord (e.rows i))
      (fun i => fac (f.rows i)) t where
  sites := d
  labels := e.sum f
  support := by
    apply e.sumCases f (fun i a => d.subsetCode i (Sweep.Incidence.Indexed.support (edge i) (star i) a))
    · have h := ho.call Sigma.fst Sigma.snd e.outer e.var
      unfold Cut.Hyper.edgeCode prodCode at h
      let p := d.pull Sigma.fst e.outer
      exact p.insert (a := fun u : Σ i, E i => (edge u.1 u.2).1) h.fst
        (p.singleton (a := fun u : Σ i, E i => (edge u.1 u.2).2) h.snd)
    · exact hs
  ordinary := e.listed.mapList (B := fun i => E i ⊕ F i) (e.sum f).code
    (fun _ => Sum.inl) ((Can.item x e.code e.rows).cons true)
  facial := f.listed.mapList (B := fun i => E i ⊕ F i) (e.sum f).code
    (fun _ => Sum.inr) ((Can.item x f.code f.rows).cons false)
  weight := ht
  positive := pos
  edge := fun i => Sum.elim (edge i) (fun _ => (Classical.arbitrary _,Classical.arbitrary _))
  paired := by
    intro i a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    rfl
  connects := by
    intro i
    rw [ord,List.map_map]
    exact hc i

end Planar.Stack.BoxInput
end

-- Planar.Turn
section
/-!
# Ordered triples of neighbours

We use a total domain of quadruples, including invalid ones, so the
machine only needs products of vertex enumerations. Positivity means
that the three neighbours appear in their displayed cyclic order.
-/

namespace Planar.Rotation
open Equiv

abbrev Turn (V : Type) := V × V × V × V

namespace Turn

variable {V : Type} {G : SimpleGraph V} {x y : Turn V} {v a p q : V}

def Valid (G : SimpleGraph V) (x : Turn V) : Prop :=
  G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2.1 ∧ G.Adj x.1 x.2.2.2 ∧
  x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2 ∧ x.2.2.1 ≠ x.2.2.2

def spin (x : Turn V) : Turn V := (x.1,x.2.2.1,x.2.2.2,x.2.1)

def flip (x : Turn V) : Turn V := (x.1,x.2.1,x.2.2.2,x.2.2.1)

theorem Valid.spin (h : Valid G x) : Valid G (Turn.spin x) := by
  obtain ⟨e,f,g,u,w,z⟩ := h
  exact ⟨f,g,e,z,u.symm,w.symm⟩

theorem Valid.flip (h : Valid G x) : Valid G (Turn.flip x) := by
  obtain ⟨e,f,g,u,w,z⟩ := h
  exact ⟨e,g,f,w,u,z.symm⟩

variable [DecidableEq G.Dart] {σ : Perm G.Dart}

def Pos (σ : Perm G.Dart) (x : Turn V) : Prop :=
  ∃ h : Valid G x, Before σ h.1 h.2.1 h.2.2.1

theorem Pos.valid (h : Pos σ x) : Valid G x := h.choose

theorem pos_iff (h : Valid G x) : Pos σ x ↔ Before σ h.1 h.2.1 h.2.2.1 :=
  ⟨fun ⟨_,he⟩ => he,fun he => ⟨h,he⟩⟩

omit [DecidableEq G.Dart] in
theorem dart_ne (e : G.Adj v a) (f : G.Adj v p) (h : a ≠ p) :
    dart e ≠ dart f :=
  fun he => h (congrArg (fun t : G.Dart => t.toProd.2) he)

variable [Fintype G.Dart]

theorem pos_flip (hσ : Plane σ) (h : Valid G x) : Pos σ (flip x) ↔ ¬ Pos σ x := by
  rw [pos_iff h.flip,pos_iff h]
  obtain ⟨e,f,g,u,w,z⟩ := h
  exact sector_exchange (dart_ne e g w) (dart_ne e f u) (dart_ne g f z.symm)
    ((hσ.order _ _).mpr rfl) ((hσ.order _ _).mpr rfl)

theorem pos_spin (hσ : Plane σ) (h : Valid G x) : Pos σ (spin x) ↔ Pos σ x := by
  rw [pos_iff h.spin,pos_iff h]
  obtain ⟨e,f,g,u,w,z⟩ := h
  have hh : Sector σ (dart f) (dart e) (dart g) ↔ ¬ Sector σ (dart e) (dart f) (dart g) :=
    sector_flip (dart_ne f e u.symm) ((hσ.order _ _).mpr rfl) ((hσ.order _ _).mpr rfl)
  exact hh.trans (sector_exchange (dart_ne e f u) (dart_ne e g w) (dart_ne f g z)
    ((hσ.order _ _).mpr rfl) ((hσ.order _ _).mpr rfl)).symm

theorem pos_back (hσ : Plane σ) (h : Valid G x) : Pos σ⁻¹ x ↔ ¬ Pos σ x := by
  rw [pos_iff h,pos_iff h]
  obtain ⟨e,f,g,u,w,z⟩ := h
  exact (sector_back (dart_ne f e u.symm) (dart_ne f g z)).trans
    (sector_flip (dart_ne g e w.symm) ((hσ.order _ _).mpr rfl) ((hσ.order _ _).mpr rfl))

theorem orient (hσ : Plane σ) (h : Valid G x) :
    ∃ π : Perm G.Dart, Plane π ∧ Pos π x := by
  by_cases hx : Pos σ x
  · exact ⟨σ,hσ,hx⟩
  exact ⟨σ⁻¹,hσ.back,(pos_back hσ h).mpr hx⟩

end Turn
end Planar.Rotation
end

-- Planar.TurnGraph
section
/-!
# Synchronizing all vertex orders by a single reachability computation

A comparison at the end of an edge is transferred to a fixed unordered
pair at its other end. The transfer preserves truth by reversing the
order of the pair. Thus any two true comparisons with the same first
edge have exactly the same image. We also allow cyclic shifts.
-/

namespace Planar.Rotation.Turn
open Equiv Relation

variable {V : Type} {G : SimpleGraph V} {f : Turn V → Turn V}
    {x y : Turn V} {v a p q : V}

def Rich (G : SimpleGraph V) : Prop :=
  ∀ v a p, ∃ q, G.Adj v q ∧ q ≠ a ∧ q ≠ p

def Move (G : SimpleGraph V) (f : Turn V → Turn V) (x y : Turn V) : Prop :=
  Valid G x ∧ (y = spin x ∨ y = f x)

def Step (G : SimpleGraph V) (f : Turn V → Turn V) (x y : Turn V) : Prop :=
  Move G f x y ∨ Move G f y x

abbrev Related (G : SimpleGraph V) (f : Turn V → Turn V) :=
  ReflTransGen (Step G f)

theorem Related.symm (h : Related G f x y) : Related G f y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (Or.symm e)

theorem shift (f : Turn V → Turn V) (hx : Valid G x) : Related G f x (spin x) :=
  .single (.inl ⟨hx,.inl rfl⟩)

theorem across (f : Turn V → Turn V) (hx : Valid G x) : Related G f x (f x) :=
  .single (.inl ⟨hx,.inr rfl⟩)

variable [DecidableEq G.Dart] [Fintype G.Dart] {σ : Perm G.Dart}

structure Transfer (σ : Perm G.Dart) (f : Turn V → Turn V) : Prop where
  center : ∀ x, Valid G x → (f x).1 = x.2.1
  sign : ∀ x, Valid G x → (Pos σ (f x) ↔ Pos σ x)
  pair : ∀ x y, Valid G x → Valid G y → x.1 = y.1 → x.2.1 = y.2.1 →
    f x = f y ∨ f x = flip (f y)

theorem Transfer.move (h : Transfer σ f) (hσ : Plane σ) (hm : Move G f x y) :
    Pos σ x ↔ Pos σ y := by
  rcases hm with ⟨hx,rfl|rfl⟩
  · exact (pos_spin hσ hx).symm
  · exact (h.sign _ hx).symm

theorem Transfer.sound (h : Transfer σ f) (hσ : Plane σ) (hx : Pos σ x)
    (hr : Related G f x y) : Pos σ y := by
  induction hr with
  | refl => exact hx
  | tail _ e ih =>
    rcases e with e|e
    · exact (h.move hσ e).mp ih
    · exact (h.move hσ e).mpr ih

theorem Transfer.same (h : Transfer σ f) (hσ : Plane σ) (hx : Pos σ x) (hy : Pos σ y)
    (hv : x.1 = y.1) (ha : x.2.1 = y.2.1) : Related G f x y := by
  have he : f x = f y := by
    rcases h.pair x y hx.valid hy.valid hv ha with he|he
    · exact he
    have hu := (h.sign _ hx.valid).mpr hx
    have hw := (h.sign _ hy.valid).mpr hy
    rw [he] at hu
    exact ((pos_flip hσ hw.valid).mp hu hw).elim
  have hh := across f hx.valid
  rw [he] at hh
  exact hh.trans (Related.symm (across f hy.valid))

theorem choose_order (hσ : Plane σ) (hv : Valid G (v,a,p,q)) :
    Pos σ (v,a,p,q) ∨ Pos σ (v,a,q,p) := by
  by_cases hh : Pos σ (v,a,p,q)
  · exact .inl hh
  exact .inr ((pos_flip hσ hv).mpr hh)

theorem at_edge (hσ : Plane σ) (hr : Rich G) (he : G.Adj v a) :
    ∃ p q, Pos σ (v,a,p,q) := by
  obtain ⟨p,hp,hp',_⟩ := hr v a a
  obtain ⟨q,hq,hq',hq''⟩ := hr v a p
  rcases choose_order hσ (v := v) (a := a) (p := p) (q := q)
    ⟨he,hp,hq,hp'.symm,hq'.symm,hq''.symm⟩ with h|h
  · exact ⟨p,q,h⟩
  · exact ⟨q,p,h⟩

theorem Transfer.local_order (h : Transfer σ f) (hσ : Plane σ) (hr : Rich G)
    (hx : Pos σ x) (hy : Pos σ y) (hv : x.1 = y.1) : Related G f x y := by
  by_cases ha : x.2.1 = y.2.1
  · exact h.same hσ hx hy hv ha
  obtain ⟨q,hq,hqa,hqb⟩ := hr x.1 x.2.1 y.2.1
  let z : Turn V := (x.1,x.2.1,y.2.1,q)
  have he : G.Adj x.1 y.2.1 := hv.symm ▸ hy.valid.1
  have hz : Valid G z := ⟨hx.valid.1,he,hq,ha,hqa.symm,hqb.symm⟩
  by_cases hh : Pos σ z
  · have hs := (pos_spin hσ hz).mpr hh
    exact (h.same hσ hx hh rfl rfl).trans
      ((shift f hz).trans (h.same hσ hs hy hv rfl))
  · have hs := (pos_flip hσ hz).mpr hh
    have hu := (pos_spin hσ hs.valid).mpr hs
    have hw := (pos_spin hσ hu.valid).mpr hu
    exact (h.same hσ hx hs rfl rfl).trans ((shift f hs.valid).trans
      ((shift f hu.valid).trans (h.same hσ hw hy hv rfl)))

theorem Transfer.complete (h : Transfer σ f) (hσ : Plane σ) (hr : Rich G)
    (hc : G.Preconnected) (hx : Pos σ x) (hy : Pos σ y) : Related G f x y := by
  let P (v : V) := ∃ z, Pos σ z ∧ z.1 = v ∧ Related G f x z
  have step (u v : V) (he : G.Adj u v) (hu : P u) : P v := by
    obtain ⟨z,hz,hz',hh⟩ := hu
    obtain ⟨p,q,hp⟩ := at_edge hσ hr he
    exact ⟨_,(h.sign _ hp.valid).mpr hp,h.center _ hp.valid,
      hh.trans ((h.local_order hσ hr hz hp hz').trans (across f hp.valid))⟩
  have h₀ : P x.1 := ⟨x,hx,rfl,.refl⟩
  have hh : P x.1 = P y.1 := reachable_rel (Setoid.ker P)
    (fun u v he => propext ⟨step u v he,step v u he.symm⟩) (hc x.1 y.1)
  obtain ⟨z,hz,hz',hz''⟩ := hh.mp h₀
  exact hz''.trans (h.local_order hσ hr hz hy hz')

theorem Transfer.reachable_iff (h : Transfer σ f) (hσ : Plane σ) (hr : Rich G)
    (hc : G.Preconnected) (hx : Pos σ x) (y : Turn V) :
    Related G f x y ↔ Pos σ y :=
  ⟨h.sound hσ hx,h.complete hσ hr hc hx⟩

end Planar.Rotation.Turn
end

-- Planar.Minor
section
/-!
# A minor-closed form of the plane drawing promise

All recursive calls may retain the invariant that the current graph is a
minor of a finite plane grid. This treats isolated vertices in the same
way as the other vertices and makes no demand on the algorithm to find
the original drawing.
-/

namespace Planar.Drawing
open Set Rotation

variable {U V W : Type} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}

theorem IsMinor.refl (G : SimpleGraph U) : IsMinor G G := by
  refine ⟨fun u => {u},?_,?_,?_⟩
  · intro u
    apply connected_of_stable _ ⟨⟨u,rfl⟩⟩
    rintro p _ ⟨a,(rfl : a = u)⟩ ⟨b,hb⟩
    change b = a at hb
    subst b
    rfl
  · intro u v huv
    exact disjoint_singleton.mpr huv
  · exact fun u v huv => ⟨u,rfl,v,rfl,huv⟩

theorem IsMinor.trans (h : IsMinor G H) (h' : IsMinor H K) : IsMinor G K := by
  obtain ⟨f,hf,hs,he⟩ := h
  obtain ⟨g,hg,ht,hd⟩ := h'
  let r (a : U) := {z | ∃ b ∈ f a, z ∈ g b}
  have bridge (a : U) (x : V) (hx : x ∈ f a) :
      ∀ p q : g x, (K.induce (r a)).Reachable
        ⟨p.val,x,hx,p.property⟩ ⟨q.val,x,hx,q.property⟩ := by
    let i (p : g x) : r a := ⟨p.val,x,hx,p.property⟩
    exact fun p q => reachable_rel
      (Setoid.comap i (K.induce (r a)).reachableSetoid)
      (G := K.induce (g x)) (fun _ _ h => SimpleGraph.Adj.reachable h)
      ((hg x).preconnected p q)
  refine ⟨r,?_,?_,?_⟩
  · intro a
    let L := K.induce (r a)
    let w (x : f a) : g x := Classical.choice (hg x).nonempty
    let j (x : f a) : r a := ⟨(w x).val,x,x.property,(w x).property⟩
    let b := Classical.choice (hf a).nonempty
    have hc (x y : f a) (h : (H.induce (f a)).Adj x y) : L.Reachable (j x) (j y) := by
      obtain ⟨p,hp,q,hq,hpq⟩ := hd _ _ h
      have hh : L.Adj ⟨p,x,x.property,hp⟩ ⟨q,y,y.property,hq⟩ := hpq
      exact (bridge a x x.property (w x) ⟨p,hp⟩).trans
        (hh.reachable.trans (bridge a y y.property ⟨q,hq⟩ (w y)))
    have hh : ∀ x y, L.Reachable (j x) (j y) :=
      fun x y => reachable_rel (Setoid.comap j L.reachableSetoid) hc
        ((hf a).preconnected x y)
    have : Nonempty (r a) := ⟨j b⟩
    refine ⟨?_⟩
    rintro ⟨p,x,hx,hp⟩ ⟨q,y,hy,hq⟩
    exact (bridge a x hx ⟨p,hp⟩ (w ⟨x,hx⟩)).trans
      ((hh ⟨x,hx⟩ ⟨y,hy⟩).trans (bridge a y hy (w ⟨y,hy⟩) ⟨q,hq⟩))
  · intro a b hab
    apply disjoint_left.mpr
    rintro z ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    have hxy : x ≠ y := fun eq => disjoint_left.mp (hs a b hab) (eq ▸ hx) hy
    exact disjoint_left.mp (ht x y hxy) hp hq
  · intro a b hab
    obtain ⟨x,hx,y,hy,hxy⟩ := he a b hab
    obtain ⟨p,hp,q,hq,hpq⟩ := hd x y hxy
    exact ⟨p,⟨x,hx,hp⟩,q,⟨y,hy,hq⟩,hpq⟩

def Gridded (G : SimpleGraph U) : Prop :=
  ∃ lo hi : Node, lo.1 < hi.1 ∧ lo.2 < hi.2 ∧ IsMinor G (lattice.induce (box lo hi))

theorem Gridded.minor (h : Gridded H) (hm : IsMinor G H) : Gridded G := by
  obtain ⟨l,u,hx,hy,h'⟩ := h
  exact ⟨l,u,hx,hy,hm.trans h'⟩

theorem Gridded.plane [LinearOrder U] [Fintype G.Dart] (h : Gridded G) :
    ∃ σ : Equiv.Perm G.Dart, Plane σ := by
  obtain ⟨l,u,hx,hy,hm⟩ := h
  obtain ⟨ρ,β,b,h⟩ := (Rect.box_presentation hx.le hy.le).minor hm
  exact h.plane

theorem gridded_of_drawing {n : ℕ} {G : SimpleGraph (Fin n)}
    (hp : OMA.S_b2_tcs_0771.IsPlanar G) : Gridded G :=
  finite_grid_minor hp

end Planar.Drawing
end

-- Planar.Forbidden
section
/-!
# The complete bipartite graph on two triples is excluded

We work with branch sets, so this also excludes subgraphs obtained by
subdividing its edges. The obstruction will prevent two paths inserting
a new neighbour from separating old neighbours on both cycle arcs.
-/

namespace Planar.Drawing
open Rotation

abbrev Six := Bool × Fin 3

def crossGraph : SimpleGraph Six where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem bool_opposite {x y : Bool} (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> first | rfl | exact (h rfl).elim

def crossDart (a : Six) (i : Fin 3) : crossGraph.Dart :=
  ⟨(a,(!a.1,i)), by change a.1 ≠ !a.1; cases a.1 <;> decide⟩

def crossDarts : crossGraph.Dart ≃ Six × Fin 3 where
  toFun d := (d.toProd.1,d.toProd.2.2)
  invFun x := crossDart x.1 x.2
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext (bool_opposite d.adj) rfl))
  right_inv _ := rfl

theorem cross_other : HasOther crossGraph := by
  intro a
  let i : Fin 3 := if a.toProd.2.2 = 0 then 1 else 0
  have hn : a.toProd.2.2 ≠ i := by
    dsimp [i]
    split <;> omega
  exact ⟨_,(crossDart a.toProd.1 i).adj,fun e => hn (congrArg Prod.snd e)⟩

theorem cross_no_triangle : NoTriangle crossGraph := by
  intro a b c hab hbc hca
  have h₁ := bool_opposite hab
  have h₂ := bool_opposite hbc
  apply hca
  rw [← h₂,← h₁,Bool.not_not]

theorem cross_not_gridded : ¬ Gridded crossGraph := by
  classical
  intro h
  have : Nonempty crossGraph.Dart := ⟨crossDart (false,0) 0⟩
  let : LinearOrder Six := LinearOrder.lift' (Fintype.equivFin Six) (Fintype.equivFin Six).injective
  obtain ⟨σ,hσ⟩ := h.plane
  have he := hσ.triangle_free cross_other cross_no_triangle
  rw [Fintype.card_congr crossDarts] at he
  simp [Six] at he

theorem Gridded.no_cross {V : Type} {G : SimpleGraph V} (h : Gridded G) :
    ¬IsMinor crossGraph G := fun hm => cross_not_gridded (h.minor hm)

end Planar.Drawing
end

-- Planar.Gate
section
/-!
# Components with one exit

Inside the graph left after removing the ends of an edge, a component
after removing a further vertex has just that vertex as a possible exit.
These sets can be removed while keeping the rest connected.
-/

namespace Planar.Drawing
open Set

variable {V : Type} {G : SimpleGraph V} {U X Y : Set V} {a b : V}

def Joined (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ p : V → Prop, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (p x ↔ p y)) →
    ∀ x ∈ U, ∀ y ∈ U, p x ↔ p y

theorem joined_iff : Joined G U ↔ (G.induce U).Preconnected := by
  constructor
  · intro h x y
    let H := G.induce U
    let p (u : V) := ∃ hu : u ∈ U, H.Reachable x ⟨u,hu⟩
    have hh : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → (p a ↔ p b) := by
      intro a ha b hb hab
      have he : H.Adj ⟨a,ha⟩ ⟨b,hb⟩ := hab
      exact ⟨fun ⟨_,r⟩ => ⟨hb,r.trans he.reachable⟩,fun ⟨_,r⟩ => ⟨ha,r.trans he.symm.reachable⟩⟩
    obtain ⟨_,hr⟩ := (h p hh x x.property y y.property).mp ⟨x.property,.refl _⟩
    exact hr
  · intro h p hp x hx y hy
    let r : Setoid U := Setoid.ker fun a => p a.val
    have hh : ∀ u v, (G.induce U).Adj u v → r u v :=
      fun u v huv => propext (hp _ u.property _ v.property huv)
    exact iff_of_eq (Rotation.reachable_rel r hh (h ⟨x,hx⟩ ⟨y,hy⟩))

theorem Joined.conn (h : Joined G U) (hne : U.Nonempty) : (G.induce U).Connected := by
  obtain ⟨x,hx⟩ := hne
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  exact ⟨joined_iff.mp h⟩

theorem Joined.exit (h : Joined G U) (hx : X ⊆ U) (hx' : X.Nonempty)
    {z : V} (hz : z ∈ U) (hz' : z ∉ X) :
    ∃ x ∈ X, ∃ y ∈ U, y ∉ X ∧ G.Adj x y := by
  by_contra hn
  have hs (x : V) (_ : x ∈ U) (y : V) (hy : y ∈ U) (he : G.Adj x y)
      (hm : x ∈ X) : y ∈ X := by
    by_contra ho
    exact hn ⟨x,hm,y,hy,ho,he⟩
  obtain ⟨x,h₁⟩ := hx'
  exact hz' ((h (· ∈ X) (fun u hu v hv e => ⟨hs u hu v hv e,hs v hv u hu e.symm⟩)
    x (hx h₁) z hz).mp h₁)

structure Gate (G : SimpleGraph V) (U X : Set V) (z : V) : Prop where
  sub : X ⊆ U
  inside : z ∈ U
  outside : z ∉ X
  ne : X.Nonempty
  joined : Joined G X
  only : ∀ x ∈ X, ∀ y ∈ U, y ∉ X → G.Adj x y → y = z

theorem Gate.edge (g : Gate G U X a) (h : Joined G U) : ∃ x ∈ X, G.Adj x a := by
  obtain ⟨x,hx,y,hy,ho,he⟩ := h.exit g.sub g.ne g.inside g.outside
  exact ⟨x,hx,g.only x hx y hy ho he ▸ he⟩

theorem Gate.avoid (g : Gate G U X a) (h : Joined G Y) (hs : Y ⊆ U)
    (ho : a ∉ Y) {y : V} (hy : y ∈ Y) (hy' : y ∉ X) :
    Disjoint X Y := by
  have hi (x : V) (_ : x ∈ Y) (z : V) (hz : z ∈ Y) (he : G.Adj x z) (hx : x ∈ X) :
      z ∈ X := by
    by_contra hc
    exact ho (g.only x hx z (hs hz) hc he ▸ hz)
  exact disjoint_left.mpr fun x hx hx' => hy' ((h (· ∈ X)
    (fun u hu v hv he => ⟨hi u hu v hv he,hi v hv u hu he.symm⟩) x hx' y hy).mp hx)

theorem Gate.trim (g : Gate G U X a) (h : Joined G Y) (hs : Y ⊆ U) :
    Joined G (Y \ X) := by
  classical
  intro p hp x hx y hy
  let q (u : V) := if u ∈ X then p a else p u
  have hi (u : V) (_ : u ∈ Y) (v : V) (hv : v ∈ Y) (he : G.Adj u v) (hu : u ∈ X) :
      q u ↔ q v := by
    by_cases h : v ∈ X
    · simp [q,hu,h]
    have := g.only u hu v (hs hv) h he
    simp [q,hu,this]
  have hc : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → (q u ↔ q v) := by
    intro u hu v hv he
    by_cases h : u ∈ X
    · exact hi u hu v hv he h
    by_cases h' : v ∈ X
    · exact (hi v hv u hu he.symm h').symm
    simpa [q,h,h'] using hp u ⟨hu,h⟩ v ⟨hv,h'⟩ he
  simpa [q,hx.2,hy.2] using h q hc x hx.1 y hy.1

theorem Gate.separate (g : Gate G U X a) (f : Gate G U Y b) (h : Joined G U)
    {x y w : V} (hx : x ∈ X) (hx' : x ∉ Y) (hy : y ∈ Y) (hy' : y ∉ X)
    (hw : w ∈ U) (hw₁ : w ∉ X) (hw₂ : w ∉ Y) :
    Disjoint X Y ∧ a ∉ Y := by
  have hs : X ∪ Y ⊆ U := union_subset g.sub f.sub
  obtain ⟨p,hp,q,hq,hn,he⟩ := h.exit hs ⟨x,.inl hx⟩ hw (not_or.mpr ⟨hw₁,hw₂⟩)
  have hand : a ∉ Y ∨ b ∉ X := by
    rcases hp with hp|hp
    · exact .inl fun hh => hn (.inr ((g.only p hp q hq (fun t => hn (.inl t)) he).symm ▸ hh))
    · exact .inr fun hh => hn (.inl ((f.only p hp q hq (fun t => hn (.inr t)) he).symm ▸ hh))
  rcases hand with hg|hf
  · exact ⟨g.avoid f.joined f.sub hg hy hy',hg⟩
  have hd := (f.avoid g.joined g.sub hf hx hx').symm
  obtain ⟨u,hu,hu'⟩ := g.edge h
  exact ⟨hd,fun ha => hf (f.only a ha u (g.sub hu)
    (disjoint_left.mp hd hu) hu'.symm ▸ hu)⟩

end Planar.Drawing
end

-- Planar.GateCross
section
/-!
# Three private representatives would give a forbidden minor

After deleting the ends of an edge va in a triconnected graph, take
an inclusion-minimal subset of the remaining neighbours of a meeting
each component after a further single deletion. Distinct representatives
have private components. Three of these components, their complement
and v,a would form the six branches of a complete bipartite minor.
-/

namespace Planar.Drawing
open Set

variable {V : Type} {G : SimpleGraph V} {U X : Set V} {a v z : V}

def Touch (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

theorem Touch.flip {Y : Set V} (h : Touch G X Y) : Touch G Y X :=
  let ⟨x,hx,y,hy,he⟩ := h
  ⟨y,hy,x,hx,he.symm⟩

theorem cross_minor {s t : Fin 3 → Set V}
    (hs : ∀ i, (G.induce (s i)).Connected) (ht : ∀ i, (G.induce (t i)).Connected)
    (ds : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (dt : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (dst : ∀ i j, Disjoint (s i) (t j))
    (adj : ∀ i j, Touch G (s i) (t j)) : IsMinor crossGraph G := by
  let f : Six → Set V
    | (false,i) => s i
    | (true,i) => t i
  refine ⟨f,?_,?_,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact hs i
    · exact ht i
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c
    · exact ds i j (fun e => h (by rw [e]))
    · exact dst i j
    · exact (dst j i).symm
    · exact dt i j (fun e => h (by rw [e]))
  · rintro ⟨b,i⟩ ⟨c,j⟩ h
    cases b <;> cases c
    · exact (h rfl).elim
    · exact adj i j
    · exact (adj j i).flip
    · exact (h rfl).elim

def Except (v a : V) : Set V := {x | x ≠ v ∧ x ≠ a}

/-- Deletion of any pair leaves the remaining vertices connected. -/
def Resilient (G : SimpleGraph V) : Prop := ∀ v a, Joined G (Except v a)

theorem Gate.hub (g : Gate G (Except v a) X z) (h : Resilient G)
    (hne : v ≠ a) : ∃ x ∈ X, G.Adj a x := by
  have hs : X ⊆ Except v z := fun x hx =>
    ⟨(g.sub hx).1,fun e => g.outside (e ▸ hx)⟩
  have ha : a ∈ Except v z := ⟨hne.symm,g.inside.2.symm⟩
  obtain ⟨u,hu,w,hw,ho,he⟩ := (h v z).exit hs g.ne ha (fun e => (g.sub e).2 rfl)
  have heq : w = a := by
    by_contra hn
    exact hw.2 (g.only _ hu _ ⟨hw.1,hn⟩ ho he)
  exact ⟨u,hu,heq ▸ he.symm⟩

theorem Gate.hub' (g : Gate G (Except v a) X z) (h : Resilient G)
    (hne : v ≠ a) : ∃ x ∈ X, G.Adj v x := by
  have he : Except v a = Except a v := Set.ext fun _ => and_comm
  rw [he] at g
  exact g.hub h hne.symm

theorem one_connected (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine Joined.conn (U := {x}) ?_ ⟨x,rfl⟩
  rintro p _ a (ha : a = x) b (hb : b = x)
  rw [ha,hb]

theorem three_minor (h : Resilient G) (hne : v ≠ a)
    {s : Fin 3 → Set V} {d : Fin 3 → V} (hs : ∀ i, Gate G (Except v a) (s i) (d i))
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (ho : ∀ i j, d i ∉ s j) : IsMinor crossGraph G := by
  let R := ((Except v a \ s 0) \ s 1) \ s 2
  have hr : R ⊆ Except v a := fun _ hx => hx.1.1.1
  have hr' (i : Fin 3) : d i ∈ R := ⟨⟨⟨(hs i).inside,ho i 0⟩,ho i 1⟩,ho i 2⟩
  have hc : Joined G R := (hs 2).trim ((hs 1).trim ((hs 0).trim (h v a) subset_rfl)
    (fun _ hx => hx.1)) (fun _ hx => hx.1.1)
  have hf (i : Fin 3) : Disjoint (s i) R := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact h₂.1.1.2 h₁
    · exact h₂.1.2 h₁
    · exact h₂.2 h₁
  let t (j : Fin 3) : Set V := if j = 0 then {v} else if j = 1 then {a} else R
  have hv : Disjoint {v} R := disjoint_singleton_left.mpr (fun e => (hr e).1 rfl)
  have ha : Disjoint {a} R := disjoint_singleton_left.mpr (fun e => (hr e).2 rfl)
  have he : Disjoint ({v} : Set V) {a} := disjoint_singleton.mpr hne
  refine cross_minor (s := s) (t := t) (fun i => (hs i).joined.conn (hs i).ne) ?_ hd ?_ ?_ ?_
  · intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact one_connected _ v
    · exact one_connected _ a
    · exact hc.conn ⟨d 0,hr' 0⟩
  · intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
        first | exact (hij rfl).elim | exact he | exact he.symm | exact hv | exact hv.symm |
          exact ha | exact ha.symm
  · intro i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact disjoint_singleton_right.mpr (fun e => ((hs i).sub e).1 rfl)
    · exact disjoint_singleton_right.mpr (fun e => ((hs i).sub e).2 rfl)
    · exact hf i
  · intro i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · obtain ⟨x,hx,he⟩ := (hs i).hub' h hne
      exact ⟨x,hx,v,rfl,he.symm⟩
    · obtain ⟨x,hx,he⟩ := (hs i).hub h hne
      exact ⟨x,hx,a,rfl,he.symm⟩
    · obtain ⟨x,hx,he⟩ := (hs i).edge (h v a)
      exact ⟨x,hx,d i,hr' i,he⟩

end Planar.Drawing
end

-- Planar.GatePick
section
/-!
# A fixed pair of terminal neighbours

The two neighbours can be chosen independently of the two sources.
The proof gives a test by single-vertex deletions, with no reference
to a drawing or to the unknown rotation of the input graph.
-/

namespace Planar.Drawing
open Set

variable {V : Type} {G : SimpleGraph V} {U X W : Set V} {v a z p : V}

theorem component_gate (hz : z ∈ U) (hw : ∀ x, x ∈ W ↔ x ∈ U ∧ x ≠ z)
    (hp : p ∈ W) :
    ∃ Y, Gate G U Y z ∧ ∀ x ∈ Y, ∃ hx : x ∈ W,
      (G.induce W).Reachable ⟨p,hp⟩ ⟨x,hx⟩ := by
  let H := G.induce W
  let Y : Set V := {x | ∃ hx : x ∈ W, H.Reachable ⟨p,hp⟩ ⟨x,hx⟩}
  have hy : p ∈ Y := ⟨hp,.refl _⟩
  have hs : Y ⊆ W := fun x hx => hx.choose
  have hc (x : V) (hx : x ∈ Y) (y : V) (hy : y ∈ W) (he : G.Adj x y) : y ∈ Y := by
    obtain ⟨hx',hr⟩ := hx
    have hh : H.Adj ⟨x,hx'⟩ ⟨y,hy⟩ := he
    exact ⟨hy,hr.trans hh.reachable⟩
  refine ⟨Y,⟨fun x hx => ((hw x).mp (hs hx)).1,hz,
    fun h => ((hw z).mp (hs h)).2 rfl,⟨p,hy⟩,?_,?_⟩,fun _ h => h⟩
  · intro q hq x hx y hyy
    let r : Setoid W := Setoid.ker fun t => t.val ∈ Y → q t.val
    have hr : ∀ u v, H.Adj u v → r u v := by
      intro u v e
      exact propext ⟨fun h hv => (hq _ (hc _ hv _ u.property e.symm) _ hv e).mp
        (h (hc _ hv _ u.property e.symm)),fun h hu => (hq _ hu _ (hc _ hu _ v.property e) e).mpr
          (h (hc _ hu _ v.property e))⟩
    have hn (t : V) (ht : t ∈ Y) : q p ↔ q t := by
      obtain ⟨ht',he⟩ := ht
      have hh : (p ∈ Y → q p) = (t ∈ Y → q t) := Rotation.reachable_rel r hr he
      simp only [hy,show t ∈ Y from ⟨ht',he⟩,true_implies] at hh
      exact iff_of_eq hh
    exact (hn x hx).symm.trans (hn y hyy)
  · intro x hx y hyy hn e
    by_contra h
    exact hn (hc x hx y ((hw y).mpr ⟨hyy,h⟩) e)

def Hits (G : SimpleGraph V) (U : Set V) (T : Finset V) : Prop :=
  ∀ Y z, Gate G U Y z → ∃ t ∈ T, t ∈ Y

theorem two_hitters (h : Resilient G) (hg : Gridded G) (hne : v ≠ a)
    {T : Finset V} (hs : ∀ t ∈ T, t ∈ Except v a) (ht : Hits G (Except v a) T)
    (hm : ∀ T' : Finset V, T' ⊆ T → Hits G (Except v a) T' → T.card ≤ T'.card) :
    ¬ ∃ f : Fin 3 → V, Function.Injective f ∧ ∀ i, f i ∈ T := by
  classical
  rintro ⟨f,hf,hf'⟩
  have hw (i : Fin 3) : ∃ Y z, Gate G (Except v a) Y z ∧ f i ∈ Y ∧
      ∀ j, j ≠ i → f j ∉ Y := by
    have hn : ¬ Hits G (Except v a) (T.erase (f i)) :=
      fun hx => (Finset.card_erase_lt_of_mem (hf' i)).not_ge
        (hm _ (Finset.erase_subset _ _) hx)
    unfold Hits at hn
    push Not at hn
    obtain ⟨Y,z,hy,hz⟩ := hn
    obtain ⟨t,t₁,t₂⟩ := ht Y z hy
    have he : t = f i := by
      by_contra he
      exact hz t (Finset.mem_erase.mpr ⟨he,t₁⟩) t₂
    exact ⟨Y,z,hy,he ▸ t₂,fun j hj => hz _ (Finset.mem_erase.mpr
      ⟨fun e => hj (hf e),hf' j⟩)⟩
  choose s d hd hi ho using hw
  have hh (i j : Fin 3) (hij : i ≠ j) : Disjoint (s i) (s j) ∧ d i ∉ s j := by
    obtain ⟨k,hk,hk'⟩ := (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
    exact (hd i).separate (hd j) (h v a) (hi i) (ho j i hij) (hi j)
      (ho i j hij.symm) (hs _ (hf' k)) (ho i k hk) (ho j k hk')
  apply hg.no_cross
  refine three_minor h hne hd (fun i j e => (hh i j e).1) ?_
  intro i j
  by_cases e : i = j
  · subst j
    exact (hd i).outside
  exact (hh i j e).2

theorem Hits.other {T : Finset V} (ht : Hits G U (T := T)) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hne : y ≠ x) : ∃ t ∈ T, t ≠ x := by
  obtain ⟨Y,hY,_⟩ := component_gate (G := G) (W := {u | u ∈ U ∧ u ≠ x}) hx
    (fun _ => Iff.rfl) (p := y) ⟨hy,hne⟩
  obtain ⟨t,ht,hy⟩ := ht Y x hY
  exact ⟨t,ht,fun e => hY.outside (e ▸ hy)⟩

/-- Two fixed neighbours of a suffice as terminals for all comparisons at v. -/
theorem Resilient.terminals [Fintype V] [DecidableEq V] (h : Resilient G)
    (hg : Gridded G) (hne : v ≠ a) {p q : V}
    (hp : p ∈ Except v a) (hq : q ∈ Except v a) (hpq : p ≠ q) :
    ∃ b c, G.Adj a b ∧ G.Adj a c ∧ b ∈ Except v a ∧ c ∈ Except v a ∧ b ≠ c ∧
      Hits G (Except v a) {b,c} := by
  classical
  let U := Except v a
  let A := Finset.univ.filter fun x => x ∈ U ∧ G.Adj a x
  have ha : Hits G U A := by
    intro Y z hz
    obtain ⟨x,hx,he⟩ := hz.hub h hne
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.sub hx,he⟩,hx⟩
  have hn : ∃ n : ℕ, ∃ T : Finset V, T ⊆ A ∧ Hits G U T ∧ T.card = n :=
    ⟨_,A,Finset.Subset.refl _,ha,rfl⟩
  obtain ⟨T,ht,hh,he⟩ := Nat.find_spec hn
  have hs (t : V) (ht' : t ∈ T) := (Finset.mem_filter.mp (ht ht')).2
  have hm := two_hitters h hg hne (fun t ht' => (hs t ht').1) hh (by
    intro T' h₁ h₂
    rw [he]
    exact Nat.find_min' hn ⟨T',Finset.Subset.trans h₁ ht,h₂,rfl⟩)
  obtain ⟨b,hb,_⟩ := hh.other hp hq hpq.symm
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ U, w ≠ b := by
    by_cases e : p = b
    · exact ⟨q,hq,e ▸ hpq.symm⟩
    exact ⟨p,hp,e⟩
  obtain ⟨c,hc,hne'⟩ := hh.other (hs b hb).1 hw hw'
  refine ⟨b,c,(hs b hb).2,(hs c hc).2,(hs b hb).1,(hs c hc).1,hne'.symm,?_⟩
  intro Y z hz
  obtain ⟨x,hx,hy⟩ := hh Y z hz
  refine ⟨x,?_,hy⟩
  by_contra hn
  have hxb : x ≠ b := fun e => hn (e.symm ▸ Finset.mem_insert_self _ _)
  have hxc : x ≠ c := fun e => hn (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let f (i : Fin 3) := if i = 0 then x else if i = 1 then c else b
  apply hm
  refine ⟨f,?_,?_⟩
  · intro i j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
      simp [f,hxb,hxb.symm,hxc,hxc.symm,hne',hne'.symm]
  · intro i
    dsimp [f]
    split
    · exact hx
    split
    · exact hc
    exact hb

end Planar.Drawing
end

-- Planar.GatePair
section
/-!
# Choosing terminals by reachability tests alone
-/

namespace Planar.Drawing
open Stack.Menger Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {U T : Finset V}
    {v a p q : V}

/-- Every component after a single deletion has a surviving terminal. -/
def ReachesPair (G : SimpleGraph V) (U T : Finset V) : Prop :=
  ∀ z ∈ U, ∀ s, ∀ hs : s ∈ U.erase z, ∃ t ∈ T, ∃ ht : t ∈ U.erase z,
    (G.induce (U.erase z : Set V)).Reachable ⟨s,hs⟩ ⟨t,ht⟩

theorem Hits.reaches (h : Hits G (U : Set V) T) : ReachesPair G U T := by
  intro z hz s hs
  obtain ⟨Y,hy,h'⟩ := component_gate (G := G) (U := (U : Set V)) (W := (U.erase z : Set V))
    hz (fun _ => mem_erase.trans and_comm) (p := s) hs
  obtain ⟨t,ht,ht'⟩ := h Y z hy
  exact ⟨t,ht,h' t ht'⟩

theorem ReachesPair.avoids (h : ReachesPair G U T) (hp : p ∈ U) (hq : q ∈ U)
    (hne : p ≠ q) : Avoids G U {p,q} T := by
  intro z hz
  obtain ⟨s,h₁,h₂⟩ : ∃ s ∈ ({p,q} : Finset V), s ∈ U.erase z := by
    by_cases e : p = z
    · exact ⟨q,mem_insert_of_mem (mem_singleton_self _),mem_erase.mpr ⟨e ▸ hne.symm,hq⟩⟩
    exact ⟨p,mem_insert_self _ _,mem_erase.mpr ⟨e,hp⟩⟩
  obtain ⟨t,ht,ht',he⟩ := h z hz s h₂
  exact ⟨s,h₁,t,ht,h₂,ht',he⟩

variable [Fintype V]

def rest (v a : V) : Finset V := (univ.erase v).erase a

theorem rest_spec (v a : V) : (rest v a : Set V) = Except v a := by
  ext x
  simp [rest,Except]

theorem Resilient.choose_pair (h : Resilient G) (hg : Gridded G) (hne : v ≠ a)
    (hp : p ∈ rest v a) (hq : q ∈ rest v a) (hpq : p ≠ q) :
    ∃ b c, G.Adj a b ∧ G.Adj a c ∧ b ∈ rest v a ∧ c ∈ rest v a ∧ b ≠ c ∧
      ReachesPair G (rest v a) {b,c} := by
  have he (x : V) : x ∈ rest v a ↔ x ∈ Except v a := Set.ext_iff.mp (rest_spec v a) x
  obtain ⟨b,c,hb,hc,hu,hw,hn,ht⟩ := h.terminals hg hne
    ((he _).mp hp) ((he _).mp hq) hpq
  rw [← rest_spec] at ht
  exact ⟨b,c,hb,hc,(he _).mpr hu,(he _).mpr hw,hn,ht.reaches⟩

end Planar.Drawing
end

-- Planar.PathOrder
section
/-!
# Disjoint paths certify a comparison of the two rotations
-/

namespace Planar.Rotation
open Equiv Drawing Stack.Menger Finset

variable {V : Type} {G : SimpleGraph V} {v a p q b c : V} {l r : List V}

theorem series_of_list (h : l.IsChain G.Adj) (hn : l.Nodup) (v : V)
    (hl : 0 < l.length) : PathSeq G (fun i => l.getD i v) (l.length-1) := by
  constructor
  · intro i hi
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact List.isChain_iff_getElem.mp h i (by omega)
  · intro i j hi hj he
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at he
    exact hn.getElem_inj_iff.mp he

theorem series_extend (h : l.IsChain G.Adj) (hn : l.Nodup)
    (hu : ∀ t ∈ l, t ∈ Except v a) (hv : v ≠ a)
    (hs : l.head? = some p) (ht : l.getLast? = some b)
    (hp : G.Adj v p) (hb : G.Adj a b) :
    ∃ (x : ℕ → V) (n : ℕ), 2 ≤ n ∧ PathSeq G x n ∧
      x 0 = v ∧ x n = a ∧ x 1 = p ∧ x (n-1) = b ∧
      ∀ i, 0 < i → i < n → x i ∈ l := by
  let L := v :: (l ++ [a])
  have hl : 0 < l.length := List.length_pos_of_mem (List.mem_of_mem_head? hs)
  have hc : L.IsChain G.Adj := by
    refine List.IsChain.cons (h.append (by simp) ?_) ?_
    · intro t h₁ u h₂
      simp only [ht,Option.mem_def,List.head?_cons,Option.some.injEq] at h₁ h₂
      subst t
      subst u
      exact hb.symm
    · obtain ⟨ys,hy⟩ := List.head?_eq_some_iff.mp hs
      simp [hy,hp]
  have hnd : L.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hn,by simp,?_⟩⟩
    · intro e
      rcases List.mem_append.mp e with e|e
      · exact (hu v e).1 rfl
      · exact hv (List.mem_singleton.mp e)
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hu x hx).2
  have he : L.length-1 = l.length+1 := by simp [L]
  have he' : PathSeq G (fun i => L.getD i v) (l.length+1) :=
    he ▸ series_of_list hc hnd v (by simp [L])
  refine ⟨_,l.length+1,by omega,he',rfl,?_,?_,?_,?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [L])]
    simp [L]
  · obtain ⟨ys,hy⟩ := List.head?_eq_some_iff.mp hs
    simp [L,hy,List.getD]
  · obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp ht
    rw [List.getD_eq_getElem _ _ (by simp [L])]
    simp [L,hy]
  · intro i hi hin
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [List.getD_eq_getElem _ _ (by simp [L]; omega)]
    simp only [L,List.getElem_cons_succ,List.getElem_append_left (show j < l.length by omega)]
    exact List.getElem_mem _

variable [Fintype G.Dart] [DecidableEq G.Dart] {σ : Perm G.Dart}

/-- The two paths exclude the ends of the edge, and their matching
determines the comparison at one end given the order at the other. -/
theorem Plane.comparison (hσ : Plane σ) (e : G.Adj v a)
    (hp : G.Adj v p) (hq : G.Adj v q) (hb : G.Adj a b) (hc : G.Adj a c)
    (hl : l.IsChain G.Adj) (hr : r.IsChain G.Adj) (hln : l.Nodup) (hrn : r.Nodup)
    (hlu : ∀ t ∈ l, t ∈ Except v a) (hru : ∀ t ∈ r, t ∈ Except v a)
    (hls : l.head? = some p) (hlt : l.getLast? = some b)
    (hrs : r.head? = some q) (hrt : r.getLast? = some c)
    (hd : l.Disjoint r) :
    Before σ e hp hq ↔ ¬ Before σ e.symm hb hc := by
  obtain ⟨x,n,hn,hx,hx₀,hx₁,hxq,hxc,hxi⟩ :=
    series_extend hr hrn hru e.ne hrs hrt hq hc
  obtain ⟨y,m,hm,hy,hy₀,hy₁,hyp,hyb,hyi⟩ :=
    series_extend hl hln hlu e.ne hls hlt hp hb
  have ha (i : ℕ) (hi : 0 < i) (him : i < m) (j : ℕ) (hj : j ≤ n) : y i ≠ x j := by
    have hu := hyi i hi him
    by_cases hj₀ : j = 0
    · rw [hj₀,hx₀]
      exact (hlu _ hu).1
    by_cases hj₁ : j = n
    · rw [hj₁,hx₁]
      exact (hlu _ hu).2
    exact fun he => List.disjoint_left.mp hd hu (he.symm ▸ hxi j (by omega) (by omega))
  have ee : G.Adj (x 0) (x n) := by rw [hx₀,hx₁]; exact e
  have hh := hσ.theta hx hy hn hm ee (hy₀.trans hx₀.symm) (hy₁.trans hx₁.symm) ha
  have he : dart ee = dart e := SimpleGraph.Dart.ext _ _ (Prod.ext hx₀ hx₁)
  have he' : dart ee.symm = dart e.symm := SimpleGraph.Dart.ext _ _ (Prod.ext hx₁ hx₀)
  have heq : dart (hx.step 0 (by omega)) = dart hq :=
    SimpleGraph.Dart.ext _ _ (Prod.ext hx₀ hxq)
  have hep : dart (hy.step 0 (by omega)) = dart hp :=
    SimpleGraph.Dart.ext _ _ (Prod.ext hy₀ hyp)
  have hec : dart (hx.prev n (by omega) le_rfl) = dart hc :=
    SimpleGraph.Dart.ext _ _ (Prod.ext hx₁ hxc)
  have heb : dart (hy.prev m (by omega) le_rfl) = dart hb :=
    SimpleGraph.Dart.ext _ _ (Prod.ext hy₁ hyb)
  rw [he,he',heq,hep,hec,heb] at hh
  exact hh

end Planar.Rotation
end

-- Planar.TurnPath
section
/-!
# Transferring a comparison by two disjoint paths

There is no need to process the internal order of the computed paths.
Membership of a source and a terminal in the first of the paths
determines the matching, even when a path has length zero.
-/

namespace Planar.Rotation.Turn
open Equiv Drawing Finset Stack.Menger

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {v a p q b c : V}
    {l r : List V} {U T S : Finset V}

theorem two_members {x y : V} (hx : x ∈ ({p,q} : Finset V))
    (hy : y ∈ ({p,q} : Finset V)) (h : x ≠ y) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | exact (h rfl).elim | simp

theorem endpoints (h : Pair G U {p,q} {b,c} l r) :
    ((l.head? = some p ∧ r.head? = some q) ∨
      (l.head? = some q ∧ r.head? = some p)) ∧
    ((l.getLast? = some b ∧ r.getLast? = some c) ∨
      (l.getLast? = some c ∧ r.getLast? = some b)) := by
  obtain ⟨x,hx,hx'⟩ := h.left.start
  obtain ⟨y,hy,hy'⟩ := h.right.start
  obtain ⟨s,hs,hs'⟩ := h.left.finish
  obtain ⟨t,ht,ht'⟩ := h.right.finish
  have hxy : x ≠ y := fun e => List.disjoint_left.mp h.disjoint (List.mem_of_mem_head? hx')
    (e.symm ▸ List.mem_of_mem_head? hy')
  have hst : s ≠ t := fun e => List.disjoint_left.mp h.disjoint (List.mem_of_mem_getLast? hs')
    (e.symm ▸ List.mem_of_mem_getLast? ht')
  rw [hx',hy',hs',ht']
  simp only [Option.some.injEq]
  exact ⟨two_members hx hy hxy,two_members hs ht hst⟩

def dest (v a p b c : V) (l : List V) : Turn V :=
  if p ∈ l ↔ b ∈ l then (a,v,c,b) else (a,v,b,c)

variable [Fintype V] [DecidableEq G.Dart] [Fintype G.Dart] {σ : Perm G.Dart}

omit [DecidableEq G.Dart] [Fintype G.Dart] in
theorem valid_dest (hv : Valid G (v,a,p,q)) (hb : G.Adj a b) (hc : G.Adj a c)
    (hu : b ∈ rest v a) (hw : c ∈ rest v a) (hn : b ≠ c) :
    Valid G (a,v,b,c) := by
  have hh (t : V) (ht : t ∈ rest v a) : t ∈ Except v a := by
    rw [← rest_spec]
    exact ht
  exact ⟨hv.1.symm,hb,hc,(hh b hu).1.symm,(hh c hw).1.symm,hn⟩

theorem sign_of_pair (hσ : Plane σ) (hv : Valid G (v,a,p,q)) (ha : Valid G (a,v,b,c))
    (h : Pair G (rest v a) S T l r)
    (hls : l.head? = some p) (hrs : r.head? = some q)
    (hlt : l.getLast? = some b) (hrt : r.getLast? = some c) :
    Pos σ (a,v,c,b) ↔ Pos σ (v,a,p,q) := by
  have hh (t : V) (ht : t ∈ rest v a) : t ∈ Except v a := by
    rw [← rest_spec]
    exact ht
  refine (pos_flip hσ ha).trans ?_
  rw [pos_iff ha,pos_iff hv]
  exact (hσ.comparison hv.1 hv.2.1 hv.2.2.1 ha.2.1 ha.2.2.1 h.left.chain h.right.chain
    h.left.nodup h.right.nodup (fun t ht => hh t (h.left.inside t ht))
    (fun t ht => hh t (h.right.inside t ht)) hls hlt hrs hrt h.disjoint).symm

theorem dest_sign (hσ : Plane σ) (hv : Valid G (v,a,p,q)) (ha : Valid G (a,v,b,c))
    (h : Pair G (rest v a) {p,q} {b,c} l r) :
    Pos σ (dest v a p b c l) ↔ Pos σ (v,a,p,q) := by
  have hr : Pair G (rest v a) {p,q} {b,c} r l := ⟨h.right,h.left,h.disjoint.symm⟩
  have hn := List.disjoint_left.mp h.disjoint.symm
  unfold dest
  rcases endpoints h with ⟨⟨hs,ht⟩|⟨hs,ht⟩,⟨hu,hw⟩|⟨hu,hw⟩⟩
  · rw [if_pos (iff_of_true (List.mem_of_mem_head? hs) (List.mem_of_mem_getLast? hu))]
    exact sign_of_pair hσ hv ha h hs ht hu hw
  · rw [if_neg (fun e => hn (List.mem_of_mem_getLast? hw) (e.mp (List.mem_of_mem_head? hs)))]
    exact sign_of_pair hσ hv ha.flip h hs ht hu hw
  · rw [if_neg (fun e => hn (List.mem_of_mem_head? ht) (e.mpr (List.mem_of_mem_getLast? hu)))]
    exact sign_of_pair hσ hv ha.flip hr ht hs hw hu
  · rw [if_pos (iff_of_false (hn (List.mem_of_mem_head? ht)) (hn (List.mem_of_mem_getLast? hw)))]
    exact sign_of_pair hσ hv ha hr ht hs hw hu

end Planar.Rotation.Turn
end

-- Planar.TurnRich
section
namespace Planar.Rotation.Turn
open Equiv Drawing Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v a p q : V}

theorem fresh (hn : 4 ≤ Fintype.card V) (x y z : V) :
    ∃ t, t ≠ x ∧ t ≠ y ∧ t ≠ z := by
  by_contra! h
  have hh : (univ : Finset V) ⊆ {x,y,z} := by
    intro t _
    simp only [mem_insert,mem_singleton]
    by_cases h₁ : t = x
    · exact .inl h₁
    by_cases h₂ : t = y
    · exact .inr (.inl h₂)
    exact .inr (.inr (h t h₁ h₂))
  have he := card_le_card hh
  rw [card_univ] at he
  have h₁ := card_insert_le x ({y,z} : Finset V)
  have h₂ := card_insert_le y ({z} : Finset V)
  rw [card_singleton] at h₂
  omega

theorem rich (hg : Resilient G) (hn : 4 ≤ Fintype.card V) : Rich G := by
  intro v a p
  obtain ⟨w,hw,_,_⟩ := fresh hn v a p
  let d (x : V) := if x = v then w else x
  have hd (x : V) : v ≠ d x := by
    dsimp [d]
    split <;> grind
  have ht (x q : V) (h : q ≠ v) (h' : q ≠ d x) : q ≠ x := by
    dsimp [d] at h'
    split at h' <;> grind
  obtain ⟨t,tv,ta,tp⟩ := fresh hn v (d a) (d p)
  have hh : ({v} : Set V) ⊆ Except (d a) (d p) := by
    rintro x (rfl : x = v)
    exact ⟨hd _,hd _⟩
  obtain ⟨x,hx,y,hy,hy',he⟩ := (hg (d a) (d p)).exit hh ⟨v,rfl⟩ (z := t) ⟨ta,tp⟩ tv
  exact ⟨y,(Set.mem_singleton_iff.mp hx) ▸ he,ht a y hy' hy.1,ht p y hy' hy.2⟩

theorem connected (hg : Resilient G) (hn : 4 ≤ Fintype.card V) : G.Preconnected := by
  intro a b
  obtain ⟨w,hwa,hwb,_⟩ := fresh hn a b a
  let U := Except w w
  have ha : a ∈ U := ⟨hwa.symm,hwa.symm⟩
  have hb : b ∈ U := ⟨hwb.symm,hwb.symm⟩
  exact ((hg w w) (G.Reachable a) (fun u _ v _ e =>
    ⟨fun h => h.trans e.reachable,fun h => h.trans e.symm.reachable⟩) a ha b hb).mp (.refl _)

omit [DecidableEq V] in
theorem exists_valid (h : Rich G) (hn : 4 ≤ Fintype.card V) :
    ∃ x, Valid G x := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨a,ha,_,_⟩ := h v v v
  obtain ⟨p,hp,hp',_⟩ := h v a a
  obtain ⟨q,hq,hq',hq''⟩ := h v a p
  exact ⟨(v,a,p,q),ha,hp,hq,hp'.symm,hq'.symm,hq''.symm⟩

def Terminals (G : SimpleGraph V) (v a : V) (t : V × V) : Prop :=
  G.Adj a t.1 ∧ G.Adj a t.2 ∧ t.1 ∈ rest v a ∧ t.2 ∈ rest v a ∧ t.1 ≠ t.2 ∧
    ReachesPair G (rest v a) {t.1,t.2}

theorem mem_rest (h : G.Adj v p) (e : a ≠ p) : p ∈ rest v a :=
  mem_erase.mpr ⟨e.symm,mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩⟩

theorem terminals (h : Resilient G) (hg : Gridded G) (hr : Rich G) (e : G.Adj v a) :
    ∃ t, Terminals G v a t := by
  obtain ⟨p,hp,hp',_⟩ := hr v a a
  obtain ⟨q,hq,hq',hq''⟩ := hr v a p
  obtain ⟨b,c,hb,hc,hu,hw,hn,ht⟩ := h.choose_pair hg e.ne
    (mem_rest hp hp'.symm) (mem_rest hq hq'.symm) hq''.symm
  exact ⟨(b,c),hb,hc,hu,hw,hn,ht⟩

end Planar.Rotation.Turn
end

-- Planar.TurnTransfer
section
namespace Planar.Rotation.Turn
open Equiv Drawing Stack.Menger Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {f : Turn V → Turn V} {t : V → V → V × V}

def TransferBy (G : SimpleGraph V) (x : Turn V) (t : V × V) (y : Turn V) : Prop :=
  ∃ l r, Pair G (rest x.1 x.2.1) {x.2.2.1,x.2.2.2} {t.1,t.2} l r ∧
    y = dest x.1 x.2.1 x.2.2.1 t.1 t.2 l

theorem matching (x y : Turn V) (z : V × V) (hx : x.1 = y.1) (ha : x.2.1 = y.2.1)
    {w w' : Turn V} (hu : TransferBy G x z w) (hv : TransferBy G y z w') :
    w = w' ∨ w = flip w' := by
  obtain ⟨l,_,_,rfl⟩ := hu
  obtain ⟨r,_,_,rfl⟩ := hv
  unfold dest
  rw [hx,ha]
  split <;> split <;> first | exact .inl rfl | exact .inr rfl

theorem transfer [DecidableEq G.Dart] [Fintype G.Dart] {σ : Perm G.Dart} (hσ : Plane σ)
    (ht : ∀ v a, G.Adj v a → Terminals G v a (t v a))
    (hf : ∀ x, Valid G x → TransferBy G x (t x.1 x.2.1) (f x)) :
    Transfer σ f := by
  constructor
  · intro x hx
    obtain ⟨_,_,_,he⟩ := hf x hx
    rw [he]
    unfold dest
    split <;> rfl
  · rintro ⟨v,a,p,q⟩ hx
    obtain ⟨l,r,h,he⟩ := hf _ hx
    obtain ⟨hb,hc,h₁,h₂,hn,_⟩ := ht v a hx.1
    rw [he]
    exact dest_sign hσ hx (valid_dest hx hb hc h₁ h₂ hn) h
  · intro x y hx hy he he'
    have hw := hf x hx
    rw [he,he'] at hw
    exact matching _ _ _ he he' hw (hf y hy)

theorem avoids {x : Turn V} {b : V × V} (h : Valid G x)
    (hb : Terminals G x.1 x.2.1 b) :
    (rest x.1 x.2.1).Nonempty ∧ Avoids G (rest x.1 x.2.1) {x.2.2.1,x.2.2.2} {b.1,b.2} := by
  obtain ⟨_,hp,hq,hn,hm,hu⟩ := h
  have hh := mem_rest hp hn
  exact ⟨⟨_,hh⟩,hb.2.2.2.2.2.avoids hh (mem_rest hq hm) hu⟩

end Planar.Rotation.Turn
end

-- Planar.MachineTravel
section
/-!
# Routes with a prescribed set of available vertices

A route need not be simple. Taking its last departure from the first
vertex exhibits a feasible neighbor after deleting that vertex. This
makes it possible to construct a simple path using only component tests.
-/

namespace Planar.Stack
open Planar.Tree Relation OMA.S_b2_tcs_0771
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {U : Finset V} {a b c : V}

structure Travel (G : SimpleGraph V) (U : Finset V) (a b : V) : Prop where
  start : a ∈ U
  steps : ReflTransGen (fun v w => G.Adj v w ∧ w ∈ U) a b

namespace Travel

theorem refl (h : a ∈ U) : Travel G U a a := ⟨h, .refl⟩

theorem step (h : Travel G U a b) (he : G.Adj b c) (hc : c ∈ U) :
    Travel G U a c := ⟨h.start, h.steps.tail ⟨he,hc⟩⟩

theorem finish (h : Travel G U a b) : b ∈ U := by
  obtain ⟨ha, hr⟩ := h
  induction hr with
  | refl => exact ha
  | tail _ he _ => exact he.2

theorem next [DecidableEq V] (h : Travel G U a b) (hne : a ≠ b) :
    ∃ c, G.Adj a c ∧ Travel G (U.erase a) c b := by
  obtain ⟨_, hr⟩ := h
  induction hr with
  | refl => exact (hne rfl).elim
  | @tail c d hr he ih =>
    have hd := Finset.mem_erase.mpr ⟨hne.symm,he.2⟩
    by_cases hac : a = c
    · subst c
      exact ⟨d, he.1, .refl hd⟩
    obtain ⟨w, hw, ht⟩ := ih hac
    exact ⟨w, hw, ht.step he.1 hd⟩

theorem of_induce {W : Finset V} (hs : W ⊆ U) (ha : a ∈ W) (hb : b ∈ W)
    (h : (G.induce (W : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    Travel G U a b := by
  have hr := ((G.induce _).reachable_iff_reflTransGen _ _).mp h
  suffices hh : ∀ v : ↥W,
      ReflTransGen (G.induce (W : Set V)).Adj ⟨a,ha⟩ v → Travel G U a v.val from hh _ hr
  intro v hv
  induction hv with
  | refl => exact .refl (hs ha)
  | @tail _ c _ he ih => exact ih.step he (hs c.property)

theorem iff_component [DecidableEq V] [DecidableRel G.Adj] :
    Travel G U a b ↔ a ∈ U ∧ b ∈ componentFrom G U a := by
  constructor
  · rintro ⟨ha, hr⟩
    refine ⟨ha, ?_⟩
    induction hr with
    | refl => exact mem_componentFrom G ha
    | tail _ he ih => exact (componentFrom_spec G ha).closed _ ih _ he.2 he.1
  · rintro ⟨ha,hb⟩
    have hc := componentFrom_spec G ha
    exact of_induce hc.subset (mem_componentFrom G ha) hb (hc.connected _ _)

end Travel

variable {X : Type} {x : X → Word} {n : X → ℕ} {S : ∀ i, Finset (Fin (n i))}
    {s t : ∀ i, Fin (n i)}

theorem Can.travel (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hU : Can x (fun i => setCode (S i))) (hs : Can x (fun i => vertexCode (s i)))
    (ht : Can x (fun i => vertexCode (t i))) :
    Decides x (fun i => Travel (G i) (S i) (s i) (t i)) :=
  ((hU.memSet hs).and ((Can.component G hg hU hs).memSet ht)).congr
    (fun _ => Travel.iff_component.symm)

theorem Can.eraseSet (hn : Can x (fun i => unary (n i)))
    (hU : Can x (fun i => setCode (S i))) (hs : Can x (fun i => vertexCode (s i))) :
    Can x (fun i => setCode ((S i).erase (s i))) := by
  apply (hn.diff hU (hn.singleton hs)).congr
  intro i
  simp [Finset.sdiff_singleton_eq_erase]

end Planar.Stack
end

-- Planar.MachineMengerProject
section
/-!
# Projecting disjoint routes to disjoint allowed sets

A route in the split graph determines a set of usable vertices by its
bridge labels. Its projection yields a route in that set, with no
assumption about the order in which the flow algorithm chose the labels.
-/

namespace Planar.Stack.Menger
open Cut Relation
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {U S T : Finset V}

def Via (G : SimpleGraph V) (W S T : Finset V) : Prop :=
  ∃ s ∈ S, ∃ t ∈ T, Travel G W s t

noncomputable def used (U : Finset V) (f : Label V → Prop) :=
  U.filter (fun v => f (bridge v))

theorem used_subset (f : Label V → Prop) : used U f ⊆ U := Finset.filter_subset _ _

private def Arrive (G : SimpleGraph V) (W S : Finset V) (v : V) :=
  ∃ s ∈ S, Travel G W s v

private def Progress (G : SimpleGraph V) (W S T : Finset V) : Node V → Prop
  | (false, none) => True
  | (false, some v) => v ∈ S ∨ ∃ u, Arrive G W S u ∧ G.Adj u v
  | (true, some v) => Arrive G W S v
  | (true, none) => Via G W S T

private theorem advance {f : Label V → Prop} {e : Label V}
    (h : Enabled G U S T e) (hf : f e) (p : Progress G (used U f) S T e.1) :
    Progress G (used U f) S T e.2 := by
  rcases h with ⟨a, _, hs, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a,b,_,_,he,rfl⟩ | ⟨a,_,ht,rfl⟩
  · exact Or.inl hs
  · have hw : a ∈ used U f := Finset.mem_filter.mpr ⟨ha,hf⟩
    change a ∈ S ∨ ∃ u, Arrive G (used U f) S u ∧ G.Adj u a at p
    rcases p with hs | ⟨u, ⟨s,hs,hr⟩, he⟩
    · exact ⟨a,hs,.refl hw⟩
    · exact ⟨s,hs,hr.step he hw⟩
  · exact Or.inr ⟨a,p,he⟩
  · obtain ⟨s, hs, hr⟩ := (show Arrive G (used U f) S a from p)
    exact ⟨s,hs,a,ht,hr⟩

theorem project {f : Label V → Prop} (h : (net G U S T).Supports f) :
    Via G (used U f) S T := by
  have move (v : Node V) (hr : ReflTransGen
      (Arc Prod.fst Prod.snd ((net G U S T).narrow f).active) source v) :
      Progress G (used U f) S T v := by
    induction hr with
    | refl => exact True.intro
    | tail _ he ih =>
      obtain ⟨a, ⟨ha,hf⟩, rfl,rfl⟩ := he
      exact advance ha hf ih
  exact move sink h

theorem projected_pair [DecidableEq V] (h : Avoids G U S T) (hu : U.Nonempty)
    (l : List (Label V)) (full : ∀ a, a ∈ l) :
    Via G (used U ((net G U S T).first l)) S T ∧
    Via G (used U ((net G U S T).second l)) S T ∧
    Disjoint (used U ((net G U S T).first l)) (used U ((net G U S T).second l)) := by
  obtain ⟨ha,hb⟩ := (net G U S T).two l full (low h hu l full)
  exact ⟨project ha, project hb, Finset.disjoint_left.mpr fun _ hx hy =>
    (net G U S T).disjoint l _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2⟩

end Planar.Stack.Menger
end

-- Planar.MachineMengerSets
section
/-!
# Computing disjoint vertex domains for the two paths

Only the bridge labels of the two flows are needed to define the
allowed sets. The paths inside those sets can be extracted independently.
-/

namespace Planar.Stack.Menger
open Cut OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ}
    {U S T : ∀ i, Finset (Fin (n i))}

theorem labels_code (hn : Can x (fun i => unary (n i))) (i : X) (e : Label (Fin (n i))) :
    (labels hn).code i e = labelCode e := rfl

private theorem collectBridges (E : Domain x (fun i => Label (Fin (n i))))
    (hn : Can x (fun i => unary (n i))) (hu : Can x (fun i => setCode (U i)))
    (f : ∀ i, Label (Fin (n i)) → Prop) (hf : Can x (fun i => E.table i (f i)))
    (hb : Can (bindV x n) (fun u => E.code u.1 (bridge u.2))) :
    Can x (fun i => setCode (used (U i) (f i))) := by
  apply hn.collect
  have ha := E.lookup (arg := fun u : VertexCtx n => u.1) (p := fun u => f u.1)
    (a := fun u => bridge u.2) (hf.liftV n) hb
  exact (((hu.liftV n).memSet (Can.varV x n)).and ha).congr (by intro u; simp [used])

theorem can_used (hn : Can x (fun i => unary (n i))) (hu : Can x (fun i => setCode (U i)))
    (f : ∀ i, Label (Fin (n i)) → Prop)
    (hf : Can x (fun i => (labels hn).table i (f i))) :
    Can x (fun i => setCode (used (U i) (f i))) := by
  apply collectBridges (labels hn) hn hu f hf
  have hb : Can (bindV x n) (fun u => labelCode (bridge u.2)) :=
    can_bridge (n := fun u : VertexCtx n => n u.1) (a := Sigma.snd) (Can.varV x n)
  exact hb.congr (fun u => (labels_code hn _ _).symm)

theorem disjointSets (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => setCode (U i))) (hs : Can x (fun i => setCode (S i)))
    (ht : Can x (fun i => setCode (T i)))
    (ne : ∀ i, (U i).Nonempty) (avoid : ∀ i, Avoids (G i) (U i) (S i) (T i)) :
    ∃ L R : ∀ i, Finset (Fin (n i)),
      Can x (fun i => setCode (L i)) ∧ Can x (fun i => setCode (R i)) ∧
        ∀ i, L i ⊆ U i ∧ R i ⊆ U i ∧ Via (G i) (L i) (S i) (T i) ∧
          Via (G i) (R i) (S i) (T i) ∧ Disjoint (L i) (R i) := by
  have hn := Can.order G hg
  have h := effective G hg hn hu hs ht
  let l := (labels hn).rows
  let N := fun i => net (G i) (U i) (S i) (T i)
  let f := fun i => (N i).first (l i)
  let g := fun i => (N i).second (l i)
  refine ⟨fun i => used (U i) (f i), fun i => used (U i) (g i),
    can_used hn hu f h.first, can_used hn hu g h.second, ?_⟩
  intro i
  exact ⟨used_subset _, used_subset _,
    projected_pair (avoid i) (ne i) (l i) ((labels hn).covers i)⟩

end Planar.Stack.Menger
end

-- Planar.MachineBudget
section
/-!
# Bounding the total number of recursive calls

A potential which decreases on each child and is subadditive under
splits suffices. For example, on graphs of order at least three, splitting
at a separating pair preserves the sum of the orders minus two. The
budget twice the potential minus one pays for every internal node too.
-/

namespace Planar.Stack
variable {P : Type}

def Desc (kids : P → List P) : P → P → Prop :=
  Relation.ReflTransGen (fun p a => a ∈ kids p)

def Budget (kids : P → List P) (rank : P → ℕ) : Prop :=
  ∀ p, ((kids p).map rank).sum < rank p

namespace Budget
variable {kids : P → List P} {rank : P → ℕ}

theorem member_le (rank : P → ℕ) {l : List P} {a : P} (ha : a ∈ l) :
    rank a ≤ (l.map rank).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ha) (Nat.le_add_left _ _)

theorem decrease (h : Budget kids rank) {p a : P} (ha : a ∈ kids p) :
    rank a < rank p := lt_of_le_of_lt (member_le rank ha) (h p)

theorem nonincrease (h : Budget kids rank) {p a : P} (ha : Desc kids p a) :
    rank a ≤ rank p := by
  induction ha with
  | refl => exact le_rfl
  | tail _ he ih => exact Nat.le_trans (Nat.le_of_lt (h.decrease he)) ih

theorem of_potential (pos : ∀ p, 0 < rank p)
    (strict : ∀ p, ∀ a ∈ kids p, rank a < rank p)
    (total : ∀ p, ((kids p).map rank).sum ≤ rank p) :
    Budget kids (fun p => 2 * rank p - 1) := by
  have he (l : List P) :
      (l.map (fun p => 2 * rank p - 1)).sum + l.length = 2 * (l.map rank).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons]
      have := pos a
      omega
  intro p
  change ((kids p).map (fun a => 2 * rank a - 1)).sum < 2 * rank p - 1
  have hp := pos p
  have h := he (kids p)
  by_cases hk : 2 ≤ (kids p).length
  · have := total p
    omega
  cases hkid : kids p with
  | nil => simp only [List.map_nil, List.sum_nil]; omega
  | cons a l =>
    have ha := strict p a (by simp [hkid])
    rw [hkid, List.length_cons] at hk
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- Zero, one and two child calls on successive smaller graphs. A
nontrivial separation duplicates at most two vertices. -/
theorem binary {order : P → ℕ}
    (branches : ∀ p, kids p = [] ∨
      (∃ a, kids p = [a] ∧ 3 < order p ∧ order a < order p) ∨
      (∃ a b, kids p = [a, b] ∧ 4 ≤ order p ∧ 2 ≤ order a ∧ 2 ≤ order b ∧
        order a < order p ∧ order b < order p ∧
        order a + order b ≤ order p + 2)) :
    Budget kids (fun p => 2 * max 1 (order p - 2) - 1) := by
  apply of_potential (rank := fun p => max 1 (order p - 2)) (fun p => by omega)
  · intro p a ha
    rcases branches p with h | ⟨b, h, h₁, h₂⟩ | ⟨b, c, h, h₁, h₂, h₃, h₄, h₅, h₆⟩
    · simp [h] at ha
    · simp [h] at ha
      subst a
      omega
    · simp [h] at ha
      rcases ha with rfl | rfl <;> omega
  · intro p
    rcases branches p with h | ⟨b, h, h₁, h₂⟩ | ⟨b, c, h, h₁, h₂, h₃, h₄, h₅, h₆⟩ <;>
      simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

end Budget
end Planar.Stack
end

-- Planar.MachineJourney
section
/-!
# Bounded runs of polynomial-time steps

A step has a label used only by the correctness proof. At run time the
machine sees the source word and transforms it into the target word.
The first bit distinguishes a running state from a final state. A bound on
the growth of one step and a bound on the number of steps yield a single
polynomial-time device. The number of steps need not itself be computed.
-/

namespace Planar.Stack
variable {X E : Type}

inductive Journey (a b : E → Word) (growth : ℕ) : Word → Word → ℕ → Prop
  | stop (w) : Journey a b growth w w 0
  | step (e : E) {v n} : (b e).length ≤ (a e).length + growth →
      Journey a b growth (b e) v n → Journey a b growth (a e) v (n+1)

namespace Journey
variable {a b : E → Word} {u v w : Word} {g k n : ℕ}

theorem trans (h : Journey a b g u v n) (h' : Journey a b g v w k) :
    Journey a b g u w (n+k) := by
  induction h with
  | stop => simpa using h'
  | step e hg _ ih =>
    rw [Nat.succ_add]
    exact .step e hg (ih h')

theorem states (h : Journey a b g u v n) :
    ∃ s : ℕ → Word, s 0 = u ∧ s n = v ∧
      (∀ t < n, ∃ e, s t = a e ∧ s (t+1) = b e) ∧
      ∀ t ≤ n, (s t).length ≤ u.length + t * g := by
  induction h with
  | stop w => exact ⟨fun _ => w, rfl, rfl, by simp, fun t _ => Nat.le_add_right _ _⟩
  | @step e v n hg _ ih =>
    obtain ⟨s, hs, hv, he, hl⟩ := ih
    let r : ℕ → Word := fun t => match t with
      | 0 => a e
      | t+1 => s t
    refine ⟨r, rfl, hv, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact ⟨e, rfl, hs⟩
      | succ t => exact he t (Nat.lt_of_succ_lt_succ ht)
    · intro t ht
      cases t with
      | zero => exact Nat.le_add_right _ _
      | succ t =>
        change (s t).length ≤ _
        have := hl t (Nat.le_of_succ_le_succ ht)
        rw [Nat.succ_mul]
        omega

end Journey

namespace Can
open Planar.Stack.Bound
variable {x y u v : X → Word} {a b : E → Word}

theorem changeInput (h : Can x y) (hu : ∀ i, u i = x i) : Can u y := by
  rwa [funext hu]

theorem journey (step : Can a b) (start : Can x u) (finish : Can v y)
    (live : ∀ e, (a e).head? = some true) (done : ∀ i, (v i).head? = some false)
    (p q : Bound) (runs : ∀ i, ∃ n ≤ p (x i).length,
      Journey a b (q (x i).length) (u i) (v i) n) :
    Can x y := by
  choose n hn hr using runs
  choose s h₀ hf he hl using fun i => (hr i).states
  refine loop s n (start.congr (fun i => (h₀ i).symm)) ?_ ⟨p, hn⟩ ?_
  · let test : Option Bool → Bool := fun o => o.getD false
    have test_iff (r : Round n) :
        test (s r.arg r.time).head? = true ↔ r.time < n r.arg := by
      by_cases ht : r.time < n r.arg
      · obtain ⟨e, hs, _⟩ := he _ _ ht
        rw [hs, live]
        exact iff_of_true rfl ht
      · rw [Nat.le_antisymm r.valid (Nat.le_of_not_gt ht), hf, done]
        simp [test]
    apply byHead test
    · let active := {r : Round n // test (s r.arg r.time).head? = true}
      have ht (r : active) := (test_iff _).mp r.property
      choose f ha hb using fun r : active => he _ _ (ht r)
      apply ((step.reindex f).changeInput ha).cons true |>.congr
      intro r
      rw [if_pos (ht r), hb r]
    · let inactive := {r : Round n // test (s r.arg r.time).head? = false}
      have h (r : inactive) : ¬r.val.time < n r.val.arg :=
        fun ht => Bool.noConfusion (r.property.symm.trans ((test_iff _).mpr ht))
      refine (((finish.reindex (fun r : inactive => r.val.arg)).cons false).changeInput ?_).congr ?_
      · intro r
        rw [Nat.le_antisymm r.val.valid (Nat.le_of_not_gt (h r)), hf]
      · intro r
        rw [if_neg (h r)]
  · obtain ⟨l, h⟩ := start.length
    exact ⟨l + p * q, fun i t ht =>
      (hl i t ht).trans (Nat.add_le_add (h i) (Nat.mul_le_mul_right _ (ht.trans (hn i))))⟩

end Can
end Planar.Stack
end

-- Planar.MachineVisit
section
/-!
# Entry and exit steps for bottom-up recursion

The evaluation stack contains pending calls and return markers. A second
stack contains completed answers. A call pushes its return marker, then
the child calls in reverse order. A return replaces exactly the answers
of the children by the answer of the parent. There is no assumption that
the child answers uniquely determine the problem.
-/

namespace Planar.Stack
variable {P : Type}

structure Visit (P : Type) where
  leave : Bool
  arg : P
  todo : Word
  results : Word

namespace Visit
variable (x y : P → Word) (kids : P → List P)

def calls (l : List P) := pack (fun p => false :: x p) l.reverse

def saved (v : Visit P) : Word :=
  if v.leave then pack y (kids v.arg) ++ v.results else v.results

def source (v : Visit P) :=
  pair (pair (v.leave :: x v.arg) v.todo) (saved y kids v)

def dest (v : Visit P) :=
  if v.leave then pair v.todo (pair (y v.arg) v.results)
  else pair (calls x (kids v.arg) ++ pair (true :: x v.arg) v.todo) v.results

theorem calls_can (expand : Can x (fun p => pack x (kids p))) :
    Can x (fun p => calls x (kids p)) := by
  let l := fun p => (kids p).reverse
  have item := (Can.item x (fun _ => x) l).cons false
  have h := expand.reverseList.mapList (B := fun _ => P) (fun _ p => false :: x p)
    (fun _ => id) item
  exact h.congr (by intro p; rw [List.map_id]; rfl)

theorem step (expand : Can x (fun p => pack x (kids p)))
    (combine : Can (fun p => pair (x p) (pack y (kids p))) y) :
    Can (source x y kids) (dest x y kids) := by
  have h := Can.refl (fun v : Visit P =>
    pair (pair (v.leave :: x v.arg) v.todo) (saved y kids v))
  have test : Can (source x y kids) (fun v => [v.leave]) :=
    h.fst.fst.test (fun b => b.getD false)
  have input := h.fst.fst.tail
  have todo := h.fst.snd
  apply test.branch
  · let args := {v : Visit P // v.leave = true}
    let p := fun v : args => v.val.arg
    have arg := input.reindex (fun v : args => v.val)
    have stack : Can (fun v : args => source x y kids v.val)
        (fun v => pack y (kids (p v)) ++ v.val.results) := by
      apply (h.snd.reindex Subtype.val).congr
      intro v
      rw [saved, if_pos v.property]
    have cut := stack.splitPrefix (arg.trans (expand.listLength.reindex p))
    have ans := (arg.pair cut.fst).trans (combine.reindex p)
    apply ((todo.reindex Subtype.val).pair (ans.pair cut.snd)).congr
    intro v
    rw [dest, if_pos v.property]
  · let args := {v : Visit P // v.leave = false}
    let p := fun v : args => v.val.arg
    have arg := input.reindex (fun v : args => v.val)
    have sub := arg.trans ((calls_can x kids expand).reindex p)
    have rest := (arg.cons true).pair (todo.reindex Subtype.val)
    apply ((sub.append rest).pair (h.snd.reindex Subtype.val)).congr
    intro v
    simp only [dest, saved, v.property, Bool.false_eq_true, if_false]
    rfl

theorem growth (v : Visit P) :
    (dest x y kids v).length ≤ (source x y kids v).length +
      (2 * (calls x (kids v.arg)).length + 2 * (y v.arg).length + 1) := by
  cases h : v.leave <;>
    simp only [source, saved, dest, h, Bool.false_eq_true, if_false, if_true,
      length_pair, List.length_append, List.length_cons] <;> omega

end Visit
end Planar.Stack
end

-- Planar.MachineRecursive
section
/-!
# Polynomial-time bottom-up recursion

The children of a problem are computable before solving the problem. A
uniform combining procedure sees the parent's input and the complete list
of child answers. Three polynomial bounds control the total work, namely
the number of calls, the size of each subproblem and the size of each
answer. A caller may use any internal representation, including full tree
decompositions for the intermediate answers.
-/

namespace Planar.Stack
variable {P X : Type}

namespace Visit
variable (x y : P → Word) (kids : P → List P) (rank : P → ℕ) (g : ℕ)

abbrev Run := Journey (source x y kids) (dest x y kids) g

def Correct (p : P) : Prop :=
  ∀ todo done, ∃ n ≤ 2 * rank p,
    Run x y kids g (pair (pair (false :: x p) todo) done)
      (pair todo (pair (y p) done)) n

theorem sweep (l : List P) (ih : ∀ a ∈ l, Correct x y kids rank g a) (todo done : Word) :
    ∃ n ≤ 2 * (l.map rank).sum,
      Run x y kids g (pair (calls x l ++ todo) done) (pair todo (pack y l ++ done)) n := by
  induction l generalizing todo done with
  | nil => exact ⟨0, le_rfl, .stop _⟩
  | cons p l hl =>
    obtain ⟨k, hk, hr⟩ := hl (fun a h => ih a (List.mem_cons_of_mem _ h))
      (pair (false :: x p) todo) done
    obtain ⟨n, hn, hs⟩ := ih p List.mem_cons_self todo (pack y l ++ done)
    refine ⟨k+n, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      omega
    · simp only [calls, List.reverse_cons, Pack.append, Pack.cons, Pack.nil,
        List.append_assoc, pair_append, List.nil_append]
      exact hr.trans hs

theorem correct (budget : Budget kids rank) (root : P)
    (cost : ∀ v : Visit P, Desc kids root v.arg →
      (dest x y kids v).length ≤ (source x y kids v).length + g) :
    Correct x y kids rank g root := by
  suffices h : ∀ p, Desc kids root p → Correct x y kids rank g p from h root .refl
  intro p
  induction p using WellFounded.induction (measure rank).wf with
  | h p ih =>
    intro hp todo done
    have hc (a : P) (ha : a ∈ kids p) :=
      ih a (budget.decrease ha) (Relation.ReflTransGen.tail hp ha)
    obtain ⟨n, hn, hr⟩ := sweep x y kids rank g (kids p) hc (pair (true :: x p) todo) done
    let enter : Visit P := ⟨false, p, todo, done⟩
    let leave : Visit P := ⟨true, p, todo, done⟩
    have hs : Run x y kids g (source x y kids leave) (dest x y kids leave) 1 :=
      .step leave (cost leave hp) (.stop _)
    exact ⟨n+1+1, by have := budget p; omega, .step enter (cost enter hp) (hr.trans hs)⟩

end Visit

namespace Can
open Planar.Stack.Bound
variable {u : X → Word} {x y : P → Word}

theorem subtree (root : X → P) (kids : P → List P) (rank : P → ℕ)
    (input : Can u (fun i => x (root i)))
    (expand : Can x (fun p => pack x (kids p)))
    (combine : Can (fun p => Stack.pair (x p) (pack y (kids p))) y)
    (budget : Budget kids rank)
    (time : ∃ t : Bound, ∀ i, rank (root i) ≤ t (u i).length)
    (space : ∃ q : Bound, ∀ i a, Desc kids (root i) a →
      (x a).length + (y a).length ≤ q (u i).length) :
    Can u (fun i => y (root i)) := by
  obtain ⟨t, ht⟩ := time
  obtain ⟨q, hq⟩ := space
  obtain ⟨p, hp⟩ := (Visit.calls_can x kids expand).length
  let g := 2 * p.comp q + 2 * q + 1
  have cost (i : X) (v : Visit P) (ha : Desc kids (root i) v.arg) :
      (Visit.dest x y kids v).length ≤ (Visit.source x y kids v).length + g (u i).length := by
    have h := hq i _ ha
    have hl := (hp v.arg).trans (p.mono ((Nat.le_add_right _ _).trans h))
    apply (Visit.growth x y kids v).trans
    simp only [g, eval_add, eval_num, eval_mul, eval_comp]
    omega
  have finish := refl (fun i => Stack.pair [] (Stack.pair (y (root i)) []))
  refine journey (Visit.step x y kids expand combine)
    (((input.cons false).pair (const _ [])).pair (const _ [])) finish.snd.fst
    (fun _ => rfl) (fun _ => rfl) (2 * t) g ?_
  intro i
  obtain ⟨n, hn, hr⟩ := Visit.correct x y kids rank _ budget (root i) (cost i) [] []
  exact ⟨n, hn.trans (Nat.mul_le_mul_left 2 (ht i)), hr⟩

theorem recursive (kids : P → List P) (rank : P → ℕ)
    (expand : Can x (fun p => pack x (kids p)))
    (combine : Can (fun p => Stack.pair (x p) (pack y (kids p))) y)
    (budget : Budget kids rank)
    (time : ∃ t : Bound, ∀ p, rank p ≤ t (x p).length)
    (space : ∃ q : Bound, ∀ p a, Desc kids p a →
      (x a).length + (y a).length ≤ q (x p).length) : Can x y :=
  subtree id kids rank (refl x) expand combine budget time space

end Can
end Planar.Stack
end

-- Planar.MachineRecurse
section
/-!
# Recursive answers with proof-carrying output types

The routine for a parent can assume any valid child answers. We construct
a coherent family of answers by well-founded recursion and simulate that
particular family using the verified stack traversal. The validity proofs
are erased from all words.
-/

namespace Planar.Stack
variable {P X : Type} {A : P → Type} {kids : P → List P}

/-- The input of a local combining routine. The list order is fixed by
the splitting routine, even when two child problems coincide. -/
structure Returns (kids : P → List P) (A : P → Type) where
  node : P
  answer : ∀ a ∈ kids node, A a

namespace Returns

def bundle (out : ∀ p, A p → Word) (r : Returns kids A) :=
  pack (fun u => out u.val (r.answer u.val u.property)) (kids r.node).attach

def word (x : P → Word) (out : ∀ p, A p → Word) (r : Returns kids A) :=
  pair (x r.node) (bundle out r)

theorem outer (x : P → Word) (out : ∀ p, A p → Word) :
    Can (word (kids := kids) x out) (fun r => x r.node) :=
  (Can.refl (fun r : Returns kids A => pair (x r.node) (bundle out r))).fst

theorem answers (x : P → Word) (out : ∀ p, A p → Word) :
    Can (word (kids := kids) x out) (fun r => bundle out r) :=
  (Can.refl (fun r : Returns kids A => pair (x r.node) (bundle out r))).snd

def mkAll (kids : P → List P) (a : ∀ p, A p) (p : P) : Returns kids A :=
  ⟨p, fun q _ => a q⟩

theorem bundle_all (out : ∀ p, A p → Word) (a : ∀ p, A p) (p : P) :
    bundle out (mkAll kids a p) = pack (fun q => out q (a q)) (kids p) := by
  let f := fun q => out q (a q)
  have he := Pack.map f Subtype.val (kids p).attach
  rw [List.attach_map_subtype_val] at he
  exact he.symm

theorem one (out : ∀ p, A p → Word) (r : Returns kids A) {a : P}
    (h : kids r.node = [a]) :
    bundle out r = pair (out a (r.answer a (by simp [h]))) [] := by
  suffices hh : ∀ (l : List P) (f : ∀ q ∈ l, A q) (hl : l = [a]),
      pack (fun u => out u.val (f u.val u.property)) l.attach =
        pair (out a (f a (by simp [hl]))) [] from hh _ r.answer h
  rintro l f rfl
  rfl

theorem two (out : ∀ p, A p → Word) (r : Returns kids A) {a b : P}
    (h : kids r.node = [a,b]) :
    bundle out r = pair (out a (r.answer a (by simp [h])))
      (pair (out b (r.answer b (by simp [h]))) []) := by
  suffices hh : ∀ (l : List P) (f : ∀ q ∈ l, A q) (hl : l = [a,b]),
      pack (fun u => out u.val (f u.val u.property)) l.attach =
        pair (out a (f a (by simp [hl]))) (pair (out b (f b (by simp [hl]))) [])
      from hh _ r.answer h
  rintro l f rfl
  rfl

end Returns

theorem Budget.answers (rank : P → ℕ) (h : Budget kids rank)
    (combine : ∀ r : Returns kids A, A r.node) :
    ∃ a : ∀ p, A p, ∀ p, a p = combine (Returns.mkAll kids a p) := by
  let wf := (measure rank).wf
  let body := fun p (rec : ∀ q, (measure rank).rel q p → A q) =>
    combine ⟨p, fun q hq => rec q (h.decrease hq)⟩
  let a := wf.fix (C := A) body
  exact ⟨a, fun p => WellFounded.fix_eq wf body p⟩

namespace Can
variable {x : P → Word} {u : X → Word}

theorem recurseWith (root : X → P) (kids : P → List P) (rank : P → ℕ)
    (out : ∀ p, A p → Word)
    (input : Can u (fun i => x (root i)))
    (expand : Can x (fun p => pack x (kids p)))
    (combine : ∃ f : ∀ r : Returns kids A, A r.node,
      Can (Returns.word x out) (fun r => out r.node (f r)))
    (budget : Budget kids rank)
    (time : ∃ t : Bound, ∀ i, rank (root i) ≤ t (u i).length)
    (space : ∃ q : Bound, ∀ i p, Desc kids (root i) p →
      ∀ a, (x p).length + (out p a).length ≤ q (u i).length) :
    ∃ a : ∀ p, A p, Can u (fun i => out (root i) (a (root i))) := by
  obtain ⟨f, hf⟩ := combine
  obtain ⟨a, ha⟩ := budget.answers rank f
  obtain ⟨q, hq⟩ := space
  refine ⟨a, subtree root kids rank input expand ?_ budget time
    ⟨q, fun i p hp => hq i p hp (a p)⟩⟩
  have hc := hf.reindex (Returns.mkAll kids a)
  refine (hc.changeInput ?_).congr ?_
  · intro p
    rw [Returns.word, Returns.bundle_all]
    rfl
  · intro p
    exact congrArg (out p) (ha p).symm

end Can
end Planar.Stack
end

-- Planar.MachineRouting
section
/-!
# A simple path by repeated feasible-neighbor selection

At each nonterminal stage select a neighbor still connected to the target
after deletion of the current vertex. Each return adds one vertex to the
path. This gives a list with no repetitions even if there are many cycles.
-/

namespace Planar.Stack
open Menger OMA.S_b2_tcs_0771
open scoped Classical

structure Routing where
  n : ℕ
  graph : SimpleGraph (Fin n)
  pool : Finset (Fin n)
  start : Fin n
  finish : Fin n
  ok : Travel graph pool start finish

namespace Routing

abbrev Output (p : Routing) := {l : List (Fin p.n) //
  Path p.graph p.pool {p.start} {p.finish} l}

noncomputable def word (p : Routing) := pair (encode p.graph)
  (pair (setCode p.pool) (pair (vertexCode p.start) (vertexCode p.finish)))

def out (p : Routing) (l : Output p) := pack vertexCode l.val

theorem data : Can word (fun p => pair (encode p.graph)
    (pair (setCode p.pool) (pair (vertexCode p.start) (vertexCode p.finish)))) := Can.refl _

theorem same : Decides word (fun p => p.start = p.finish) :=
  data.snd.snd.fst.eqV data.snd.snd.snd

abbrev Active := {p : Routing // p.start ≠ p.finish}

def Candidate (p : Active) (v : Fin p.val.n) : Prop :=
  p.val.graph.Adj p.val.start v ∧
  Travel p.val.graph (p.val.pool.erase p.val.start) v p.val.finish

abbrev Pick := ∀ p : Active, {v // Candidate p v}

theorem choose : ∃ f : Pick, Can (fun p : Active => p.val.word)
    (fun p => vertexCode (f p).val) := by
  let src := fun p : Active => p.val.word
  let n := fun p : Active => p.val.n
  let l := fun p => List.finRange (n p)
  let code := fun p => @vertexCode (n p)
  let g := fun p : Active => p.val.graph
  have h := data.reindex (fun p : Active => p.val)
  have hn := Can.order (n := n) g h.fst
  have hg := h.fst.inEntry code l
  have hs := h.snd.snd.fst
  have ht := h.snd.snd.snd
  have hu := hn.eraseSet h.snd.fst hs
  have hv := Can.item src code l
  let m := fun e : Entry l => n e.arg
  have ha := Can.adj (n := m) (fun e => g e.arg) hg (hs.inEntry code l) hv
  have hr := Can.travel (n := m) (fun e => g e.arg) hg (hu.inEntry code l) hv (ht.inEntry code l)
  have ok (p : Active) : ∃ v ∈ l p, Candidate p v := by
    obtain ⟨v,hv⟩ := p.val.ok.next p.property
    exact ⟨v,List.mem_finRange _,hv⟩
  obtain ⟨f, hf, hc⟩ := hn.vertices.chooseEntry Candidate (ha.and hr) ok
  exact ⟨fun p => ⟨f p, (hf p).2⟩, hc⟩

def child (f : Pick) (p : Active) : Routing where
  n := p.val.n
  graph := p.val.graph
  pool := p.val.pool.erase p.val.start
  start := (f p).val
  finish := p.val.finish
  ok := (f p).property.2

def kids (f : Pick) (p : Routing) : List Routing :=
  if h : p.start = p.finish then [] else [child f ⟨p,h⟩]

theorem child_word (f : Pick) (hf : Can (fun p : Active => p.val.word)
    (fun p => vertexCode (f p).val)) :
    Can (fun p : Active => p.val.word) (fun p => (child f p).word) := by
  have h := data.reindex (fun p : Active => p.val)
  have hn := Can.order (n := fun p : Active => p.val.n) (fun p => p.val.graph) h.fst
  exact h.fst.pair ((hn.eraseSet h.snd.fst h.snd.snd.fst).pair (hf.pair h.snd.snd.snd))

theorem expand (f : Pick) (hf : Can (fun p : Active => p.val.word)
    (fun p => vertexCode (f p).val)) :
    Can word (fun p => pack word (kids f p)) := by
  apply same.decide.branch
  · apply (Can.const _ []).congr
    intro p
    rw [kids, dif_pos (of_decide_eq_true p.property)]
    rfl
  · let arg := fun u : {p : Routing // decide (p.start = p.finish) = false} =>
      (⟨u.val, of_decide_eq_false u.property⟩ : Active)
    apply (((child_word f hf).reindex arg).pair (Can.const _ [])).congr
    intro p
    rw [kids, dif_neg (of_decide_eq_false p.property)]
    rfl

theorem budget (f : Pick) : Budget (kids f) (fun p => p.pool.card) := by
  intro p
  have hs := p.ok.start
  unfold kids
  split
  · exact Finset.card_pos.mpr ⟨_,hs⟩
  · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Finset.card_erase_lt_of_mem hs

def singleton (p : Routing) (h : p.start = p.finish) : Output p := by
  refine ⟨[p.start], ⟨_, Finset.mem_singleton_self _, rfl⟩,
    ⟨_, Finset.mem_singleton_self _, ?_⟩, ?_, .singleton _, by simp⟩
  · simp [h]
  · intro v hv
    rw [List.mem_singleton.mp hv]
    exact p.ok.start

private theorem prepend_ok (f : Pick) (p : Active) (l : List (Fin p.val.n))
    (h : Path p.val.graph (p.val.pool.erase p.val.start) {(f p).val} {p.val.finish} l) :
    Path p.val.graph p.val.pool {p.val.start} {p.val.finish} (p.val.start :: l) := by
  have he : l.head? = some (f p).val := by simpa using h.start
  refine ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨v,hv,hl⟩ := h.finish
    refine ⟨v,hv,?_⟩
    cases e : l with
    | nil => simp [e] at he
    | cons b r => simpa [e] using hl
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact p.val.ok.start
    · exact (Finset.mem_erase.mp (h.inside _ hv)).2
  · apply h.chain.cons
    intro v hv
    rw [he, Option.mem_some_iff] at hv
    exact hv ▸ (f p).property.1
  · exact List.nodup_cons.mpr ⟨fun hn => (Finset.mem_erase.mp (h.inside _ hn)).1 rfl, h.nodup⟩

def prepend (f : Pick) (p : Active) (l : Output (child f p)) : Output p.val :=
  ⟨p.val.start :: l.val, prepend_ok f p l.val l.property⟩

end Routing
end Planar.Stack
end

-- Planar.MachineRoutingProgram
section
/-!
# Compiling the simple path search
-/

namespace Planar.Stack
open Menger OMA.S_b2_tcs_0771
open scoped Classical

namespace Routing
open Planar.Stack.Bound

abbrev Context (f : Pick) := Returns (kids f) Output

def answer (f : Pick) (r : Context f) : Output r.node :=
  if h : r.node.start = r.node.finish then singleton _ h
  else prepend f ⟨r.node,h⟩ (r.answer _ (by rw [kids, dif_neg h]; exact List.mem_cons_self))

theorem combine (f : Pick) :
    Can (Returns.word (kids := kids f) word out) (fun r => out r.node (answer f r)) := by
  have hx := Returns.outer (kids := kids f) word out
  have hs := hx.trans (data.snd.snd.fst.reindex Returns.node)
  have he := (same.reindex Returns.node).after hx
  apply he.decide.branch
  · apply ((hs.reindex Subtype.val).pair (Can.const _ [])).congr
    intro u
    rw [answer, dif_pos (of_decide_eq_true u.property)]
    rfl
  · let args := {r : Context f // decide (r.node.start = r.node.finish) = false}
    let act := fun u : args => (⟨u.val.node, of_decide_eq_false u.property⟩ : Active)
    let c := fun u => child f (act u)
    have h₀ (u : args) : kids f u.val.node = [c u] := dif_neg (of_decide_eq_false u.property)
    let ans := fun u : args => u.val.answer (c u) (by simp [h₀ u])
    have hr : Can (fun u : args => Returns.word word out u.val)
        (fun u => pair (out (c u) (ans u)) []) := by
      apply ((Returns.answers word out).reindex Subtype.val).congr
      intro u
      exact Returns.one out _ (h₀ u)
    apply ((hs.reindex Subtype.val).pair hr.fst).congr
    intro u
    rw [answer, dif_neg (of_decide_eq_false u.property)]
    rfl

theorem lower (p : Routing) : p.n ≤ p.word.length := by
  have h : p.n + 1 ≤ (encode p.graph).length := (Input.length_bounds _).1
  rw [word, length_pair]
  omega

def limit : Bound :=
  2 * ((size + 1) * (size + 1)) + 3 * (size * (2 * size + 1)) + 3 * size + 3

theorem upper (p : Routing) (l : Output p) :
    p.word.length + (p.out l).length ≤ limit p.n := by
  have hl : l.val.length ≤ p.n := by
    have hh := Finset.card_le_univ l.val.toFinset
    rwa [List.toFinset_card_of_nodup l.property.nodup, Fintype.card_fin] at hh
  have hp := Pack.upper vertexCode l.val p.n (fun a _ => by
    rw [vertexCode, length_unary]
    exact a.isLt.le)
  have h : (p.out l).length ≤ p.n * (2 * p.n + 1) :=
    hp.trans (Nat.mul_le_mul_right _ hl)
  have hg := (Input.length_bounds p.graph).2
  rw [pow_two] at hg
  have hs := setCode_length_bound p.pool
  have h₁ := p.start.isLt
  have h₂ := p.finish.isLt
  simp only [word, length_pair, vertexCode, length_unary, limit, eval_add, eval_num,
    eval_mul, eval_size]
  omega

theorem solve : ∃ f : ∀ p : Routing, Output p, Can word (fun p => out p (f p)) := by
  obtain ⟨f, hf⟩ := choose
  apply Can.recurseWith id (kids f) (fun p => p.pool.card) out (Can.refl word)
    (expand f hf) ⟨answer f, combine f⟩ (budget f)
  · refine ⟨size, fun p => ?_⟩
    exact (show p.pool.card ≤ p.n by simpa using Finset.card_le_univ p.pool).trans (lower p)
  · refine ⟨limit, ?_⟩
    intro p q h l
    change Desc (kids f) p q at h
    have he : q.n = p.n := by
      clear l
      induction h with
      | refl => rfl
      | @tail a b _ hb ih =>
        change b ∈ kids f a at hb
        unfold kids at hb
        split at hb
        · simp at hb
        · rw [List.mem_singleton] at hb
          subst b
          exact ih
    exact (upper q l).trans (limit.mono (he ▸ lower p))

end Routing

variable {X : Type} {x : X → Word} {n : X → ℕ} {S : ∀ i, Finset (Fin (n i))}
    {s t : ∀ i, Fin (n i)}

theorem Can.simplePath (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hU : Can x (fun i => setCode (S i))) (hs : Can x (fun i => vertexCode (s i)))
    (ht : Can x (fun i => vertexCode (t i))) (h : ∀ i, Travel (G i) (S i) (s i) (t i)) :
    ∃ l : ∀ i, List (Fin (n i)), Can x (fun i => pack vertexCode (l i)) ∧
      ∀ i, Path (G i) (S i) {s i} {t i} (l i) := by
  let p := fun i => (⟨n i,G i,S i,s i,t i,h i⟩ : Routing)
  obtain ⟨f, hf⟩ := Routing.solve
  exact ⟨fun i => (f (p i)).val, (hg.pair (hU.pair (hs.pair ht))).trans (hf.reindex p),
    fun i => (f (p i)).property⟩

end Planar.Stack
end

-- Planar.MachineMengerExtract
section
/-!
# Polynomial-time two-path extraction

Choose feasible endpoints independently in the two disjoint domains,
then construct simple paths by deleting the first vertex recursively.
Both the paths and the graph operations use vertex labels of the original
instance, including when a path has length zero.
-/

namespace Planar.Stack.Menger
open OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n : X → ℕ}
    {U S T : ∀ i, Finset (Fin (n i))}

theorem extractOne (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i))) (hu : Can x (fun i => setCode (U i)))
    (hs : Can x (fun i => setCode (S i))) (ht : Can x (fun i => setCode (T i)))
    (h : ∀ i, Via (G i) (U i) (S i) (T i)) :
    ∃ l : ∀ i, List (Fin (n i)), Can x (fun i => pack vertexCode (l i)) ∧
      ∀ i, Path (G i) (U i) (S i) (T i) (l i) := by
  let d := Domain.fin (Can.order G hg)
  let e := d.product d
  let p := fun i (a : Fin (n i) × Fin (n i)) =>
    a.1 ∈ S i ∧ a.2 ∈ T i ∧ Travel (G i) (U i) a.1 a.2
  have ok (i : X) : ∃ a ∈ e.rows i, p i a := by
    obtain ⟨s,hs,t,ht,hr⟩ := h i
    exact ⟨(s,t),e.covers _ _,hs,ht,hr⟩
  have hp : Can (entryWord x e.code e.rows)
      (fun a => pair (vertexCode a.val.1) (vertexCode a.val.2)) := Can.item _ _ _
  have hr := Can.travel (n := fun a : Entry e.rows => n a.arg)
    (fun a => G a.arg) (hg.inEntry e.code e.rows) (hu.inEntry e.code e.rows) hp.fst hp.snd
  have test := ((hs.inEntry e.code e.rows).memSet hp.fst).and
    (((ht.inEntry e.code e.rows).memSet hp.snd).and hr)
  obtain ⟨a, ha, hc⟩ := e.listed.chooseEntry p test ok
  have h₀ : Can x (fun i => pair (vertexCode (a i).1) (vertexCode (a i).2)) := hc
  obtain ⟨l,hl,path⟩ := Can.simplePath G hg hu h₀.fst h₀.snd (fun i => (ha i).2.2.2)
  refine ⟨l,hl,fun i => ?_⟩
  have h₁ := path i
  exact ⟨⟨_,(ha i).2.1,by simpa using h₁.start⟩,
    ⟨_,(ha i).2.2.1,by simpa using h₁.finish⟩, h₁.inside,h₁.chain,h₁.nodup⟩

theorem extract : Extraction := by
  intro X x n G U S T hg hu hs ht hne avoid
  obtain ⟨L,R,hl,hr,ok⟩ := disjointSets G hg hu hs ht hne avoid
  obtain ⟨l,hl',pl⟩ := extractOne G hg hl hs ht (fun i => (ok i).2.2.1)
  obtain ⟨r,hr',pr⟩ := extractOne G hg hr hs ht (fun i => (ok i).2.2.2.1)
  refine ⟨l,r,hl',hr',fun i => ?_⟩
  obtain ⟨sl,sr,_,_,hd⟩ := ok i
  have a := pl i
  have b := pr i
  exact ⟨⟨a.start,a.finish,fun v hv => sl (a.inside v hv),a.chain,a.nodup⟩,
    ⟨b.start,b.finish,fun v hv => sr (b.inside v hv),b.chain,b.nodup⟩,
    fun _ hv hv' => Finset.disjoint_left.mp hd (a.inside _ hv) (b.inside _ hv')⟩

end Planar.Stack.Menger
end

-- Planar.EmbedTest
section
/-!
# Testing a pair of prospective terminals on the stack machine
-/

namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771

theorem travel_induce {V : Type} {G : SimpleGraph V} {U : Finset V} {s t : V}
    (h : Travel G U s t) (hs : s ∈ U) :
    ∃ ht : t ∈ U, (G.induce (U : Set V)).Reachable ⟨s,hs⟩ ⟨t,ht⟩ := by
  obtain ⟨_,h⟩ := h
  induction h with
  | refl => exact ⟨hs,.refl _⟩
  | @tail x y _ e ih =>
    obtain ⟨hx,hh⟩ := ih
    have he : (G.induce (U : Set V)).Adj ⟨x,hx⟩ ⟨y,e.2⟩ := e.1
    exact ⟨e.2,hh.trans he.reachable⟩

theorem reaches_iff {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {b c : V} :
    ReachesPair G U {b,c} ↔ ∀ z ∈ U, ∀ s ∈ U.erase z,
      Travel G (U.erase z) s b ∨ Travel G (U.erase z) s c := by
  constructor
  · intro h z hz s hs
    obtain ⟨t,ht,ht',he⟩ := h z hz s hs
    have hh := Travel.of_induce (Finset.Subset.refl _) hs ht' he
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact .inl hh
    · exact .inr hh
  · intro h z hz s hs
    rcases h z hz s hs with hb|hc
    · exact ⟨b,mem_insert_self _ _,travel_induce hb hs⟩
    · exact ⟨c,mem_insert_of_mem (mem_singleton_self _),travel_induce hc hs⟩

variable {X : Type} {x : X → Word} {n : X → ℕ} {U : ∀ i, Finset (Fin (n i))}
    {v a b c : ∀ i, Fin (n i)}

theorem reaches (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => setCode (U i))) (hb : Can x (fun i => vertexCode (b i)))
    (hc : Can x (fun i => vertexCode (c i))) :
    Decides x (fun i => ReachesPair (G i) (U i) {b i,c i}) := by
  have hn := (Can.graphParts G hg).fst
  let m := fun e : VertexCtx n => n e.1
  let H := fun e : VertexCtx m => G e.1.1
  have hz := Can.varV x n
  have hs := Can.varV (bindV x n) m
  have hw := (hn.liftV n).eraseSet (hu.liftV n) hz
  have g := (hg.liftV n).liftV m
  have h₁ := Can.travel (n := fun e : VertexCtx m => n e.1.1) H g (hw.liftV m) hs ((hb.liftV n).liftV m)
  have h₂ := Can.travel (n := fun e : VertexCtx m => n e.1.1) H g (hw.liftV m) hs ((hc.liftV n).liftV m)
  have test := (hn.liftV n).allV (fun e s => s ∈ (U e.1).erase e.2 →
    Travel (G e.1) ((U e.1).erase e.2) s (b e.1) ∨ Travel (G e.1) ((U e.1).erase e.2) s (c e.1))
    (((hw.liftV m).memSet hs).imp (h₁.or h₂))
  exact (hn.allV (fun i z => z ∈ U i → ∀ s ∈ (U i).erase z,
    Travel (G i) ((U i).erase z) s (b i) ∨ Travel (G i) ((U i).erase z) s (c i))
    (((hu.liftV n).memSet hz).imp test)).congr (fun _ => reaches_iff.symm)

theorem rest_code (hn : Can x (fun i => unary (n i))) (hv : Can x (fun i => vertexCode (v i)))
    (ha : Can x (fun i => vertexCode (a i))) :
    Can x (fun i => setCode (rest (v i) (a i))) :=
  hn.eraseSet (hn.eraseSet hn.univSet hv) ha

theorem terminals_test (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hv : Can x (fun i => vertexCode (v i))) (ha : Can x (fun i => vertexCode (a i)))
    (hb : Can x (fun i => vertexCode (b i))) (hc : Can x (fun i => vertexCode (c i))) :
    Decides x (fun i => Terminals (G i) (v i) (a i) (b i,c i)) := by
  have hn := (Can.graphParts G hg).fst
  have hu := rest_code hn hv ha
  exact (Can.adj G hg ha hb).and ((Can.adj G hg ha hc).and
    ((hu.memSet hb).and ((hu.memSet hc).and ((hb.eqV hc).neg.and (reaches G hg hu hb hc)))))

end Planar.Stack.Embedding
end

-- Planar.EmbedChoice
section
namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771

variable {X : Type} {x : X → Word} {n : X → ℕ} {v a : ∀ i, Fin (n i)}

def edgeCode {m : ℕ} (e : Fin m × Fin m) : Word :=
  pair (vertexCode e.1) (vertexCode e.2)

theorem select {A : X → Type} (d : Domain x A) (p : ∀ i, A i → Prop)
    (test : Decides d.bind (fun e => p e.1 e.2)) (ok : ∀ i, ∃ a, p i a) :
    ∃ a : ∀ i, A i, (∀ i, p i (a i)) ∧ Can x (fun i => d.code i (a i)) := by
  have ht := test.reindex fun e : Entry d.rows => (⟨e.arg, e.val⟩ : Σ i, A i)
  obtain ⟨a, ha, hc⟩ := d.listed.chooseEntry p ht
    (by intro i; obtain ⟨a,h⟩ := ok i; exact ⟨a,d.covers _ _,h⟩)
  exact ⟨a, fun i => (ha i).2, hc⟩

theorem pick_terminals (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hv : Can x (fun i => vertexCode (v i))) (ha : Can x (fun i => vertexCode (a i)))
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) (hr : ∀ i, Rich (G i)) :
    ∃ t : ∀ i, Fin (n i) × Fin (n i),
      (∀ i, (G i).Adj (v i) (a i) → Terminals (G i) (v i) (a i) (t i)) ∧
      Can x (fun i => edgeCode (t i)) := by
  let d := Domain.fin (Can.graphParts G hg).fst
  let e := d.product d
  let C := Σ i, Fin (n i) × Fin (n i)
  have hc : Can e.bind (fun u => pair (vertexCode u.2.1) (vertexCode u.2.2)) := e.var
  have hh := terminals_test (n := fun u : C => n u.1) (fun u => G u.1)
    (e.lift hg) (e.lift hv) (e.lift ha) (b := fun u => u.2.1) (c := fun u => u.2.2)
    hc.fst hc.snd
  have he := ((Can.adj G hg hv ha).reindex (fun u : C => u.1)).after e.outer
  apply select e (fun i t => (G i).Adj (v i) (a i) → Terminals (G i) (v i) (a i) t) (he.imp hh)
  intro i
  by_cases hi : (G i).Adj (v i) (a i)
  · obtain ⟨t,ht⟩ := terminals (h i) (hp i) (hr i) hi
    exact ⟨t,fun _ => ht⟩
  exact ⟨(v i,a i),fun h => (hi h).elim⟩

abbrev EdgeCtx (n : X → ℕ) := Σ i, Fin (n i) × Fin (n i)

def edgeWord (x : X → Word) (n : X → ℕ) (u : EdgeCtx n) : Word :=
  pair (x u.1) (edgeCode u.2)

theorem all_terminals (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) (hr : ∀ i, Rich (G i)) :
    ∃ t : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) × Fin (n i),
      (∀ i v a, (G i).Adj v a → Terminals (G i) v a (t i v a)) ∧
      Can (edgeWord x n) (fun u => edgeCode (t u.1 u.2.1 u.2.2)) := by
  let d := Domain.fin (Can.graphParts G hg).fst
  let e := d.product d
  have hc : Can e.bind (fun u => pair (vertexCode u.2.1) (vertexCode u.2.2)) := e.var
  obtain ⟨t,ht,ht'⟩ := pick_terminals (n := fun u : EdgeCtx n => n u.1) (fun u => G u.1)
    (e.lift hg) (v := fun u => u.2.1) (a := fun u => u.2.2) hc.fst hc.snd
    (fun u => h u.1) (fun u => hp u.1) (fun u => hr u.1)
  exact ⟨fun i v a => t ⟨i,v,a⟩,fun i v a => ht ⟨i,v,a⟩,ht'⟩

end Planar.Stack.Embedding
end

-- Planar.EmbedRoute
section
/-!
# Computing a transfer by flow
-/

namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771

def turnCode {m : ℕ} (u : Turn (Fin m)) : Word :=
  pair (vertexCode u.1) (pair (vertexCode u.2.1) (edgeCode u.2.2))

abbrev TurnCtx {X : Type} (n : X → ℕ) := Σ i, Turn (Fin (n i))

def turnWord {X : Type} (x : X → Word) (n : X → ℕ) (u : TurnCtx n) : Word :=
  pair (x u.1) (turnCode u.2)

variable {X : Type} {x : X → Word} {n : X → ℕ} {u : ∀ i, Turn (Fin (n i))}
    {t : ∀ i, Fin (n i) × Fin (n i)}

def domain (hn : Can x (fun i => unary (n i))) : Domain x (fun i => Turn (Fin (n i))) :=
  let d := Domain.fin hn
  d.product (d.product (d.product d))

theorem turnCode_injective {m : ℕ} : Function.Injective (@turnCode m) :=
  prodCode_injective vertexCode_injective (prodCode_injective vertexCode_injective
    (prodCode_injective vertexCode_injective vertexCode_injective))

theorem test_valid (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => turnCode (u i))) : Decides x (fun i => Valid (G i) (u i)) := by
  have hv : Can x (fun i => vertexCode (u i).1) := hu.fst
  have ha : Can x (fun i => vertexCode (u i).2.1) := hu.snd.fst
  have hb : Can x (fun i => vertexCode (u i).2.2.1) := hu.snd.snd.fst
  have hc : Can x (fun i => vertexCode (u i).2.2.2) := hu.snd.snd.snd
  exact (Can.adj G hg hv ha).and ((Can.adj G hg hv hb).and ((Can.adj G hg hv hc).and
    ((ha.eqV hb).neg.and ((ha.eqV hc).neg.and (hb.eqV hc).neg))))

theorem pick_turn (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hr : ∀ i, Rich (G i)) (hn : ∀ i, 4 ≤ n i) :
    ∃ u : ∀ i, Turn (Fin (n i)), (∀ i, Valid (G i) (u i)) ∧ Can x (fun i => turnCode (u i)) := by
  let d := domain (Can.graphParts G hg).fst
  apply select d (fun i u => Valid (G i) u)
  · exact test_valid (n := fun u : TurnCtx n => n u.1) (fun u => G u.1) (d.lift hg)
      (u := Sigma.snd) d.var
  · exact fun i => exists_valid (hr i) (by rw [Fintype.card_fin]; exact hn i)

theorem route (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => turnCode (u i))) (ht : Can x (fun i => edgeCode (t i)))
    (h : ∀ i, Valid (G i) (u i))
    (h' : ∀ i, Terminals (G i) (u i).1 (u i).2.1 (t i)) :
    ∃ y : ∀ i, Turn (Fin (n i)), (∀ i, TransferBy (G i) (u i) (t i) (y i)) ∧
      Can x (fun i => turnCode (y i)) := by
  have hn := (Can.graphParts G hg).fst
  have hv : Can x (fun i => vertexCode (u i).1) := hu.fst
  have ha : Can x (fun i => vertexCode (u i).2.1) := hu.snd.fst
  have hp : Can x (fun i => vertexCode (u i).2.2.1) := hu.snd.snd.fst
  have hq : Can x (fun i => vertexCode (u i).2.2.2) := hu.snd.snd.snd
  have hb : Can x (fun i => vertexCode (t i).1) := ht.fst
  have hc : Can x (fun i => vertexCode (t i).2) := ht.snd
  have hs := hn.insert hp (hn.singleton hq)
  have he := hn.insert hb (hn.singleton hc)
  obtain ⟨l,r,hl,_,hpair⟩ := Menger.extract G hg (rest_code hn hv ha) hs he
    (fun i => (avoids (h i) (h' i)).1) (fun i => (avoids (h i) (h' i)).2)
  have h₁ := Decides.mem (repr := fun i => @vertexCode (n i)) (fun _ => vertexCode_injective)
    (a := fun i => (u i).2.2.1) hp hl
  have h₂ := Decides.mem (repr := fun i => @vertexCode (n i)) (fun _ => vertexCode_injective)
    (a := fun i => (t i).1) hb hl
  refine ⟨fun i => dest (u i).1 (u i).2.1 (u i).2.2.1 (t i).1 (t i).2 (l i),
    fun i => ⟨_,_,hpair i,rfl⟩,?_⟩
  apply ((h₁.iff h₂).ite (ha.pair (hv.pair (hc.pair hb))) (ha.pair (hv.pair ht))).congr
  intro i
  dsimp only [dest]
  split <;> rfl

end Planar.Stack.Embedding
end

-- Planar.EmbedClosure
section
namespace Planar.Stack.Embedding
open scoped Classical
open Drawing Rotation Rotation.Turn Finset OMA.S_b2_tcs_0771 Equiv

variable {X : Type} {x : X → Word} {n : X → ℕ}
    {u : ∀ i, Turn (Fin (n i))}

theorem compute_transfer (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i)))
    (h : ∀ i, Resilient (G i)) (hp : ∀ i, Gridded (G i)) (hr : ∀ i, Rich (G i))
    (hu : Can x (fun i => turnCode (u i))) (hv : ∀ i, Valid (G i) (u i)) :
    ∃ f : ∀ i, Turn (Fin (n i)) → Turn (Fin (n i)),
      (∀ i, ∀ σ : Perm (G i).Dart, Plane σ → Transfer σ (f i)) ∧
      Can (turnWord x n) (fun e => turnCode (f e.1 e.2)) := by
  obtain ⟨t,ht,ht'⟩ := all_terminals G hg h hp hr
  let d := domain (Can.graphParts G hg).fst
  let m := fun e : TurnCtx n => n e.1
  let H := fun e : TurnCtx n => G e.1
  have hc : Can d.bind (fun e => turnCode e.2) := d.var
  have ha := test_valid (n := m) H (d.lift hg) (u := Sigma.snd) hc
  let w (e : TurnCtx n) := if Valid (H e) e.2 then e.2 else u e.1
  have hw (e : TurnCtx n) : Valid (H e) (w e) := by
    unfold w
    split
    · assumption
    · exact hv e.1
  have hw' : Can d.bind (fun e => turnCode (w e)) := by
    apply (ha.ite hc (d.lift hu)).congr
    intro e
    dsimp only [w]
    split <;> rfl
  let j (e : TurnCtx n) : EdgeCtx n := ⟨e.1,(w e).1,(w e).2.1⟩
  have hj : Can d.bind (fun e => edgeWord x n (j e)) :=
    d.outer.pair (hw'.fst.pair hw'.snd.fst)
  let t' := fun e : TurnCtx n => t e.1 (w e).1 (w e).2.1
  have he : Can d.bind (fun e => edgeCode (t' e)) := hj.trans (ht'.reindex j)
  obtain ⟨y,hy,hy'⟩ := route (n := m) H (d.lift hg) (u := w) (t := t') hw' he hw
    (fun e => ht e.1 _ _ (hw e).1)
  refine ⟨fun i a => y ⟨i,a⟩,?_,hy'⟩
  intro i σ hσ
  apply transfer hσ (ht i)
  intro z hz
  have hh := hy ⟨i,z⟩
  simpa only [H,w,t',if_pos hz] using hh

theorem code_spin (hu : Can x (fun i => turnCode (u i))) :
    Can x (fun i => turnCode (spin (u i))) :=
  hu.fst.pair (hu.snd.snd.fst.pair (hu.snd.snd.snd.pair hu.snd.fst))

variable {f : ∀ i, Turn (Fin (n i)) → Turn (Fin (n i))} {v : ∀ i, Turn (Fin (n i))}

theorem test_move (G : ∀ i, SimpleGraph (Fin (n i))) (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => turnCode (u i))) (hv : Can x (fun i => turnCode (v i)))
    (hw : Can x (fun i => turnCode (f i (u i)))) :
    Decides x (fun i => Move (G i) (f i) (u i) (v i)) := by
  have he {t : ∀ i, Turn (Fin (n i))} (ht : Can x (fun i => turnCode (t i))) :
      Decides x (fun i => v i = t i) :=
    (hv.eq ht).decides (by intro i; simp [turnCode_injective.eq_iff])
  exact (test_valid G hg hu).and ((he (code_spin hu)).or (he hw))

theorem compute_closure (G : ∀ i, SimpleGraph (Fin (n i)))
    (hg : Can x (fun i => encode (G i)))
    (hu : Can x (fun i => turnCode (u i)))
    (hf : Can (turnWord x n) (fun e => turnCode (f e.1 e.2))) :
    Can x (fun i => (domain (Can.graphParts G hg).fst).table i (Related (G i) (f i) (u i))) := by
  let d := domain (Can.graphParts G hg).fst
  let e := d.product d
  let C := Σ i, Turn (Fin (n i)) × Turn (Fin (n i))
  have hc : Can e.bind (fun a => pair (turnCode a.2.1) (turnCode a.2.2)) := e.var
  have h₁ := (e.outer.pair hc.fst).trans (hf.reindex (fun a : C => ⟨a.1,a.2.1⟩))
  have h₂ := (e.outer.pair hc.snd).trans (hf.reindex (fun a : C => ⟨a.1,a.2.2⟩))
  let m := fun a : C => n a.1
  let H := fun a : C => G a.1
  let F := fun a : C => f a.1
  let s := fun a : C => a.2.1
  let t := fun a : C => a.2.2
  have p := test_move (n := m) H (e.lift hg) (f := F) (u := s) (v := t) hc.fst hc.snd h₁
  have q := test_move (n := m) H (e.lift hg) (f := F) (u := t) (v := s) hc.snd hc.fst h₂
  exact d.reach (fun i => Step (G i) (f i)) u hu (p.or q)

end Planar.Stack.Embedding
end

-- Planar.TurnNext
section
namespace Planar.Rotation.Turn
open Equiv

variable {V : Type} {G : SimpleGraph V} {σ : Perm G.Dart} {v a p : V}

/-- The next edge is determined by the order of triples. -/
def Next (σ : Perm G.Dart) (v a p : V) : Prop :=
  ∃ (e : G.Adj v a) (f : G.Adj v p), σ (dart e) = dart f

variable [Fintype G.Dart]

theorem next_exists (hσ : Plane σ) (e : G.Adj v a) : ∃ p, Next σ v a p := by
  let d := σ (dart e)
  have he : d.toProd.1 = v := (hσ.order _ _).mp (orb_apply σ (dart e))
  have hf : G.Adj v d.toProd.2 := he ▸ d.adj
  exact ⟨_,e,hf,SimpleGraph.Dart.ext _ _ (Prod.ext he rfl)⟩

omit [Fintype G.Dart] in
theorem next_unique {p q : V} (hp : Next σ v a p) (hq : Next σ v a q) : p = q := by
  obtain ⟨e,f,h⟩ := hp
  obtain ⟨_,g,h'⟩ := hq
  exact congrArg (fun t : G.Dart => t.toProd.2) (h.symm.trans h')

variable [DecidableEq G.Dart]

theorem next_iff (hσ : Plane σ) (hr : Rich G) :
    Next σ v a p ↔ G.Adj v a ∧ G.Adj v p ∧ a ≠ p ∧
      ∀ q, Valid G (v,a,p,q) → Pos σ (v,a,p,q) := by
  have hm : HasOther G := by
    intro d
    obtain ⟨w,hw,hn,_⟩ := hr d.toProd.1 d.toProd.2 d.toProd.2
    exact ⟨w,hw,hn.symm⟩
  have ne {x : V} (e : G.Adj v a) (f : G.Adj v x)
      (h : σ (dart e) = dart f) : a ≠ x := by
    intro he
    subst x
    exact hσ.turn_ne hm _ h
  constructor
  · rintro ⟨e,f,h⟩
    refine ⟨e,f,ne e f h,?_⟩
    intro q hq
    apply (pos_iff hq).mpr
    change Sector σ (dart e) _ (dart f)
    rw [← h]
    exact sector_left _ _ _
  · rintro ⟨e,f,h,hp⟩
    obtain ⟨q,hq⟩ := next_exists hσ e
    by_cases hn : p = q
    · exact hn.symm ▸ hq
    obtain ⟨_,g,he⟩ := hq
    have hu : Valid G (v,a,p,q) := ⟨e,f,g,h,ne e g he,hn⟩
    have hv : Pos σ (flip (v,a,p,q)) := by
      apply (pos_iff hu.flip).mpr
      change Sector σ (dart e) _ (dart g)
      rw [← he]
      exact sector_left _ _ _
    exact ((pos_flip hσ hu).mp hv (hp _ hu)).elim

end Planar.Rotation.Turn
end
