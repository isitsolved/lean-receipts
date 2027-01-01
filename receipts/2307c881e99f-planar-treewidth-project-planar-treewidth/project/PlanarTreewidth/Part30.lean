import PlanarTreewidth.Part29

/-!
# Constructing proposals
-/

set_option linter.unusedSectionVars false

-- Planar.SweepShortCut
section
/-!
# Boundary and component budgets for tracked movements

The boundary of a movement is charged on its step. The physical
invariant bounds the whole step even after changing orientation.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}

namespace Short

def contactBudget : ℕ := 2 * oldBudget + 2 * interiorBudget + 3

omit [Fintype ι] in
theorem move_cut (es : Edges V) (X Y : Finset V) :
    cutSize es (Y \ X) ≤ cost (ordinary es 1) X Y := by
  refine cost_le _ (fun D => ?_)
  rw [fee_state,sdiff_eq_inter_compl]
  apply bit_mono
  intro h
  rcases h.inter with hy | hx
  · exact .inr hy
  · exact .inl ((split_compl ..).mp hx)

end Short

omit [Fintype ι] in
theorem Stage.cut (h : Stage es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hg : HasMove p G) :
    cutSize es G ≤ 4 * ((K : ℤ) + 1) := by
  obtain ⟨_,b,t,_,hc,_⟩ := h.trace
  obtain ⟨e,he,rfl⟩ := (hg.right b).left t
  have hr := make_refines ds es (Permitted es ds masks c Pᶜ) l s
  have hl := make_laws ds es (Permitted.hereditary es ds masks c Pᶜ) l s
  have hs := hr.separates (h.ready.separates a.marking.connected a.nonempty)
  have ht := hc.chain.fits hc.rest.passage.subset hl hs hr
    (hc.chain.passage.lower_gap he) (hc.chain.passage.upper_gap he)
  obtain ⟨_,hxy,_,hperm⟩ := (hr.passage.mp hc.chain.passage).mem he
  have hk := ((hr.under hc.chain.passage).mp hc.chain.under) e he
  exact (move_cut ..).trans
    (h.ready.branch.uniform.step ht ⟨hxy.1,fun _ => ⟨hperm,hk⟩⟩).1

omit [Fintype ι] in
theorem Track.cut (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hg : HasMove p G) :
    cutSize es G ≤ 4 * ((K : ℤ) + 1) := by
  rcases h with h | h
  · exact h.cut a hg
  · exact h.cut a hg.reverse

end Planar.Sweep
end

-- Planar.SweepShortCells
section
/-!
# Three-part component bounds at the last movement

Only a previous shore, the bounded interior, and the other shore
are needed in the third part of either last-movement contact.
-/

namespace Planar.Sweep

open Finset Demand Incidence Short

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s : Bool}
  {P L N U Y H G S T W O X Z A B : Finset V} {p q r u v : List (Step V)}
  {β : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  [Fintype ι] {d : ι → Finset V} {w : ι → Refined}
omit [Fintype ι]

theorem Short.cells_le {i j k : ℕ}
    (hx : (components es X).card ≤ i) (hy : (components es Y).card ≤ j)
    (hz : (components es Z).card ≤ k) (he : (X ∪ Y)ᶜ = Z)
    (hn : i + j + k ≤ n) : (Short.cells es X Y).card ≤ n := by
  unfold Short.cells
  rw [he]
  exact (card_union_le ..).trans ((Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add hx hy)) hz).trans hn)

theorem CentralCut.future_cells (h : CentralCut es ds U H G) :
    (Short.cells es G (H ∪ G)ᶜ).card ≤ contactBudget := by
  have hh : (components es H).card ≤ oldBudget + interiorBudget := by
    have hh := (component_count_union es U (H \ U)).trans
      (Nat.add_le_add h.shores.bounds.1 h.count)
    rwa [union_sdiff_of_subset h.start] at hh
  refine Short.cells_le (connected_count h.group) h.shores.bounds.2 hh ?_
    (by unfold contactBudget; omega)
  ext x
  by_cases hx : x ∈ H
  · simp [hx,disjoint_left.mp h.disjoint hx]
  · simp [hx]

theorem CentralCut.hidden_cells (h : CentralCut es ds U H G) :
    (Short.cells es G U).card ≤ contactBudget := by
  have hh := (component_count_union es (H \ U) (H ∪ G)ᶜ).trans
    (Nat.add_le_add h.count h.shores.bounds.2)
  refine Short.cells_le (connected_count h.group) h.shores.bounds.1 hh ?_
    (by unfold contactBudget; omega)
  ext x
  by_cases hx : x ∈ H
  · simp [hx,disjoint_left.mp h.disjoint hx]
  · have hu : x ∉ U := fun hu => hx (h.start hu)
    simp [hx,hu]

theorem Track.short_group (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P) (hg : HasMove p G)
    (hd : Disjoint G T) (hc : (Short.cells es G T).card ≤ contactBudget) :
    Short.Group contactBudget K es ds masks c P G T := by
  have hm := h.group a hg
  exact ⟨hd,disjoint_left.mpr (fun _ hx => mem_compl.mp (hm.free hx)),h.cut a hg,hc,hm⟩

theorem Track.hidden_group (h : Track es ds masks c l fs K P s β L N U Y p)
    (a : Conditions es ds masks c l K P)
    (hd : (chronology es ds masks c Pᶜ l s).Departure U Y p)
    (hl : (H,Y) ∈ p) : Short.Group contactBudget K es ds masks c P (Y \ H) U := by
  obtain ⟨_,rfl,_⟩ := hd.passage.last_split hl
  have hc := h.center a hd
  exact h.short_group a ⟨_,hl,rfl⟩ (hc.disjoint.mono_left hc.start).symm hc.hidden_cells

end Planar.Sweep
end

-- Planar.SweepColorCells
section
/-!
# Three-part cell bounds for all proposal exits

The center and either shore determine the third color completely.
The same numerical budget as for the ordinary contacts suffices.
-/

namespace Planar.Sweep.Local

open Finset Demand Model Short

variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
    {C : Colors V}

namespace Colors

theorem far_compl (C : Colors V) : (C.U ∪ C.J)ᶜ = C.O := by
  ext x
  exact mem_compl.trans ⟨fun h => (mem_union.mp (C.cover x)).resolve_left h,
    fun h => disjoint_right.mp C.ujo h⟩

theorem old_compl (C : Colors V) : (C.O ∪ C.J)ᶜ = C.U := by
  ext x
  rw [mem_compl]
  constructor
  · intro hn
    obtain ⟨ho,hj⟩ := notMem_union.mp hn
    exact (mem_union.mp ((mem_union.mp (C.cover x)).resolve_right ho)).resolve_right hj
  · intro h
    exact notMem_union.mpr ⟨disjoint_left.mp C.uo h,disjoint_left.mp C.uj h⟩

theorem middle_compl (C : Colors V) : (C.U ∪ C.O)ᶜ = C.J := by
  ext x
  rw [mem_compl]
  constructor
  · intro hn
    obtain ⟨hu,ho⟩ := notMem_union.mp hn
    exact (mem_union.mp ((mem_union.mp (C.cover x)).resolve_right ho)).resolve_left hu
  · intro h
    exact notMem_union.mpr ⟨disjoint_right.mp C.uj h,disjoint_left.mp C.jo h⟩

theorem live_compl (C : Colors V) : C.Lᶜ = C.P ∪ C.O := by
  ext x
  rw [mem_compl,mem_union]
  exact ⟨fun hn => (C.sides x).imp_right (fun h => h.resolve_left hn),
    fun h => h.elim (fun h => disjoint_left.mp C.pl h) (fun h => disjoint_right.mp C.lo h)⟩

end Colors

theorem ColorBounds.exit_old (h : ColorBounds es C) :
    (cells es C.U C.J).card ≤ contactBudget :=
  cells_le h.old h.middle h.far C.far_compl (by unfold contactBudget startBudget; omega)

theorem ColorBounds.exit_far (h : ColorBounds es C) :
    (cells es C.O C.J).card ≤ contactBudget :=
  cells_le h.far h.middle h.old C.old_compl (by unfold contactBudget startBudget; omega)

theorem ColorBounds.exit_both (h : ColorBounds es C) :
    (cells es C.U C.O).card ≤ contactBudget :=
  cells_le h.old h.far h.middle C.middle_compl (by unfold contactBudget startBudget; omega)

end Planar.Sweep.Local
end

-- Planar.MachineTransition
section
/-!
# The three-contact transition

An ordered pair of old prefixes gives the middle of a crossing. Remove
those sites and recover its first movement from three external contacts:
old sites, the last movement, and future sites.
-/

namespace Planar.Sweep.Table
open Planar.Demand Planar.Tree.Medial Finset
variable {V K : Type} [DecidableEq V] [Fintype V] {es : Edges V}
    {S X Y Z T : Finset V} {s : V} {p q r : List (Step V)} {M : Model V K}
    {B : Entries V} {C : Contacts V} {vs : List V}

omit [Fintype V] in
theorem join_movements (h : M.Passage S T p) :
    joinMasks (movements p) = T \ S := by
  induction h with
  | nil => simp [movements,joinMasks]
  | @cons S X T p hx _ ht ih =>
    change (X \ S) ∪ joinMasks (movements p) = _
    rw [ih,union_comm,sdiff_union_sdiff_cancel ht.subset hx.1]

omit [Fintype V] in
theorem join_reverse (l : Order V) : joinMasks l.reverse = joinMasks l := by
  ext x
  simp [mem_joinMasks]

noncomputable def lead (es : Edges V) (l r : Order V) (F G H : Finset (V × V)) (s : V) :=
  recover es (F ∪ G ∪ H) (joinMasks l ∪ joinMasks r)ᶜ s :: (l.reverse ++ r)

noncomputable def transitions (es : Edges V) (B : Entries V) (C : Contacts V) (vs : List V) :
    Entries V :=
  [] :: ((B ×ˢ B) ×ˢ ((C ×ˢ (C ×ˢ C)) ×ˢ vs)).map fun z =>
    lead es z.1.1 z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2

theorem mem_transitions {l r : Order V} {F G H : Finset (V × V)}
    (es : Edges V) (hl : l ∈ B) (hr : r ∈ B) (hf : F ∈ C) (hg : G ∈ C) (hh : H ∈ C)
    (hs : s ∈ vs) : lead es l r F G H s ∈ transitions es B C vs := by
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨((l,r),(F,G,H),s),List.mem_product.mpr ⟨List.mem_product.mpr ⟨hl,hr⟩,
    List.mem_product.mpr ⟨List.mem_product.mpr ⟨hf,List.mem_product.mpr ⟨hg,hh⟩⟩,hs⟩⟩,rfl⟩

theorem lead_eq (hq : M.Passage X Y q) (hr : M.Passage Y Z r)
    (ht : Z ⊆ T) (hd : Spans es (X \ S)) (hs : s ∈ X \ S) :
    lead es (movements q).reverse (movements r)
      (pairs es (X \ S) S) (pairs es (X \ S) (T \ Z)) (pairs es (X \ S) Tᶜ) s =
    (X \ S) :: (movements q ++ movements r) := by
  have hz : X ⊆ Z := hq.subset.trans hr.subset
  have ha : X \ S ⊆ (Z \ X)ᶜ := fun _ h =>
    mem_compl.mpr (fun hn => (mem_sdiff.mp hn).2 (mem_sdiff.mp h).1)
  have he : (Z \ X)ᶜ \ (X \ S) ⊆ S ∪ (T \ Z) ∪ Tᶜ := by
    intro x h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    by_cases hT : x ∈ T
    · apply mem_union_left
      by_cases hZ : x ∈ Z
      · have hX : x ∈ X := by
          by_contra hn
          exact mem_compl.mp h₁ (mem_sdiff.mpr ⟨hZ,hn⟩)
        exact mem_union_left _ (by by_contra hn; exact h₂ (mem_sdiff.mpr ⟨hX,hn⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hT,hZ⟩)
    · exact mem_union_right _ (mem_compl.mpr hT)
  have hh : Disjoint (X \ S) (S ∪ (T \ Z) ∪ Tᶜ) := by
    apply disjoint_left.mpr
    intro x h hx
    obtain ⟨hX,hS⟩ := mem_sdiff.mp h
    rcases mem_union.mp hx with h|h
    · exact (mem_union.mp h).elim hS (fun h => (mem_sdiff.mp h).2 (hz hX))
    · exact mem_compl.mp h (ht (hz hX))
  rw [lead,join_reverse,join_movements hq,join_movements hr,union_comm (Y \ X),
    sdiff_union_sdiff_cancel hr.subset hq.subset,recover_three hd hs ha he hh,List.reverse_reverse]

theorem transition_member (hv : ∀ s, s ∈ vs)
    (hx : S ⊂ X) (hq : M.Passage X Y q) (hr : M.Passage Y Z r)
    (ht : Z ⊆ T) (hd : Spans es (X \ S))
    (hl : (movements q).reverse ∈ B) (hb : movements r ∈ B)
    (hf : pairs es (X \ S) S ∈ C) (hg : pairs es (X \ S) (T \ Z) ∈ C)
    (hh : pairs es (X \ S) Tᶜ ∈ C) :
    (X \ S) :: (movements q ++ movements r) ∈ transitions es B C vs := by
  obtain ⟨s,hs⟩ := sdiff_nonempty.mpr hx.2
  rw [← lead_eq hq hr ht hd hs]
  exact mem_transitions _ hl hb hf hg hh (hv s)

end Planar.Sweep.Table
end

-- Planar.SweepProposal
section
/-!
# Semantic contract for the unfiltered proposals

The center comes from a transition, possibly extended by one
recovered group and reversed. The two auxiliary runs are read
from the table using the appropriate exit marks. The opposite
run contributes its terminal movement separately.
-/

namespace Planar.Sweep.Table

open Finset Demand Local Model Short Tree.Medial

variable {V ι : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
  {masks : Finset V → Prop} {c : ℤ} {l : List V} {s t : Bool}
  {P L N U Y H G S T W O X Z A D : Finset V} {p q r u v : List (Step V)}
  {β θ : Refined} {K n : ℕ} {fs : List (Finset V)} {e : Step V}
  {B : Entries V} {C : Contacts V} {d : ι → Finset V} {w : ι → Refined}
  {perm : Finset V → Prop} {co : Colors V} {I J : Order V}

def assemble (left middle right : Order V) (b : Boundary ι V) : Proposal V ι :=
  (⟨joinMasks left,joinMasks middle,joinMasks right.dropLast,
    left.reverse ++ middle ++ right.dropLast,b⟩,right.getLast?.getD ∅)

def Listing (es : Edges V) (B : Entries V) (C : Contacts V)
    (M : Model V Signed) (cap : Signed → Prop) (L N : Finset V) : Prop :=
  ∀ S T p, Trace M cap L N S T p → M.LeastGain S N T p →
    proper p ∈ B ∧ ∀ H, (H,T) ∈ p → pairs es (T \ H) Tᶜ ∈ C

structure Auxiliary (es : Edges V) (ds : Charges V) (perm : Finset V → Prop) (P : Finset V)
    (l : List V) (B : Entries V) (C : Contacts V) (t : Bool)
    (U O X : Finset V) (e : Step V) (S : Finset V) (p : List (Step V)) : Prop where
  disjoint : Disjoint U O
  start : child O U ⊆ S
  bound : S ⊆ child O X
  cells : (Short.cells es U (child O U)).card ≤ contactBudget
  recover : Recovered es ds perm P l t U O X e S p
  listed : Listing es B C (make ds es perm l t) (auxTest (refined ds es perm) U O e)
    (child O U) (child O X)

def Enlarged (es : Edges V) (l : List V) (B : Entries V) (C : Contacts V) (J : Order V) : Prop :=
  ∃ I ∈ transitions es B C l, ∃ E ∈ C, ∃ F ∈ C, ∃ x ∈ l,
    let G := recover es (E ∪ F) (joinMasks I)ᶜ x
    J = I ++ [G] ∨ J = (I ++ [G]).reverse

structure Supplies (es : Edges V) (ds : Charges V) (perm : Finset V → Prop) (P : Finset V)
    (l : List V) (d : ι → Finset V) (B : Entries V) (C : Contacts V)
    (T : List (Proposal V ι)) : Prop where
  held : ∀ (co : Colors V) I X S e s u,
    I ∈ transitions es B C l → joinMasks I = co.J →
    joinMasks (movements u) = co.R →
    Auxiliary es ds perm P l B C (!s) co.U co.O X e S u →
    assemble (movements u) I [] (co.boundary d) ∈ T
  full : ∀ (co : Colors V) J X Y S W e s u v,
    Enlarged es l B C J → joinMasks J = co.J →
    joinMasks (movements u) = co.R →
    Auxiliary es ds perm P l B C (!s) co.U co.O X e S u →
    Auxiliary es ds perm P l B C s co.O co.U Y (revStep e) W v →
    assemble (movements u) J (movements v) (co.boundary d) ∈ T

end Planar.Sweep.Table
end

-- Planar.MachineAuxiliary
section
/-!
# Reading a recovered auxiliary sequence in the enlarged interval

Each true first gain is among the table records. Its minimality is
known also in the enlargement, so the signed scan will select it.
Every required stopping point occurs among the prefixes of this scan.
-/

namespace Planar.Sweep.Table
open Demand Stack Finset Model
variable {V I : Type} [DecidableEq V] [Fintype V] {es : Edges V} {ds : Charges V}
    {B : Entries V} {C : Contacts V} {P L N A X Y U O J S Z : Finset V}
    {s : Bool} {perm : Finset V → Prop} {d : I → Finset V} {l : List V}
    {cap : Signed → Prop} {p : List (Step V)} {e : Step V}

theorem Listing.readable (h : Listing es B C (make ds es perm l s) cap L N)
    (hp : ∀ ⦃D F⦄, D ⊆ F → perm F → perm D)
    (hl : ∀ a, a ∈ l) (hd : ∀ d ∈ ds, Spans es d.1)
    (hr : Recovery (make ds es perm l s) cap L N A X Y p) :
    Stack.Auxiliary.Readable (make ds es perm l s) A
      (fun S => readings es S A B C l) X Y p := by
  induction hr with
  | nil => exact .nil _
  | @cons S T W p q ht hn ha _ ih =>
    obtain ⟨hb,hc⟩ := h _ _ _ ht hn
    have hh := last_contact (C := C) ha hp hl hd (by
      intro r H he
      apply hc
      rw [he]
      exact List.mem_append_right _ List.mem_cons_self)
    exact .cons ha (read_all (start := fun z => z = p) hl (by rintro _ rfl; exact hh) B p rfl hb) ih

noncomputable def attempts (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (l : List V) (s : Bool) (J N : Finset V) (B : Entries V) (C : Contacts V) :=
  Local.cuts (Stack.Auxiliary.run (make ds es perm l s) N
    (fun S => readings es S N B C l) (Fintype.card V) J).2

theorem Auxiliary.mem_attempts [Finite I] (h : Auxiliary es ds perm P l B C s U O X e S p)
    (hj : J = child O U) (hz : Short.Exposes d J O Z)
    (hd : ∀ D, Billed es ds D → ∃ j, D = d j)
    (hp : ∀ ⦃D F⦄, D ⊆ F → perm F → perm D)
    (hl : ∀ a, a ∈ l) (hsp : ∀ d ∈ ds, Spans es d.1) :
    p ∈ attempts es ds perm l s J (Pᶜ \ Z) B C := by
  classical
  let _ := Fintype.ofFinite I
  subst J
  have ho : Disjoint O (child O U) := disjoint_compl_right.mono_left subset_union_right
  have hu : U = (O ∪ child O U)ᶜ := by
    ext a
    have := fun ha : a ∈ U => disjoint_left.mp h.disjoint ha
    simp only [child,mem_compl,mem_union]
    tauto
  have hr := h.recover Z hz.subset (hz.independent ho hd hu)
  have he := h.listed.readable hp hl hsp hr
  exact Local.mem_cuts.mpr (he.prefix_full (make_keys _ _ _ hl s _ _))

end Planar.Sweep.Table
end

-- Planar.MachineOptions
section
/-!
# Both signs and all stopping points of an auxiliary scan
-/

namespace Planar.Sweep.Table
open Demand Stack Finset Model Local Short Tree.Medial
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Finite I]
    {es : Edges V} {ds : Charges V} {B : Entries V} {C : Contacts V}
    {P L N A X Y U O J S Z : Finset V}
    {s : Bool} {perm : Finset V → Prop} {d : I → Finset V} {l : List V}
    {p : List (Step V)} {e : Step V} {c : Colors V} {m : Order V}

noncomputable def options (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (l : List V) (J N : Finset V) (B : Entries V) (C : Contacts V) :=
  [] :: ((attempts es ds perm l true J N B C ++ attempts es ds perm l false J N B C).map movements)

theorem Auxiliary.moves (h : Auxiliary es ds perm P l B C s U O X e S p)
    (hj : J = child O U) (hz : Exposes d J O Z)
    (hd : ∀ D, Billed es ds D → ∃ j, D = d j)
    (hp : ∀ ⦃D F⦄, D ⊆ F → perm F → perm D)
    (hl : ∀ a, a ∈ l) (hsp : ∀ d ∈ ds, Spans es d.1) :
    movements p ∈ options es ds perm l J (Pᶜ \ Z) B C := by
  have hh := h.mem_attempts hj hz hd hp hl hsp
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  cases s
  · exact List.mem_append_right _ hh
  · exact List.mem_append_left _ hh

end Planar.Sweep.Table

namespace Planar.Stack.MarkedInput
open Planar.Demand Planar.Sweep Planar.Sweep.Table
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}
    {J : ∀ i, Finset (V i)} (m : MarkedInput x es ds masks c)
    {B₀ : ∀ i, Entries (V i)} {C : ∀ i, Contacts (V i)}

theorem canOptions (ha : Can x (fun i => m.sites.subsetCode i (A i)))
    (hj : Can x (fun i => m.sites.subsetCode i (J i)))
    (hn : Can x (fun i => m.sites.subsetCode i (N i)))
    (hb : Can x (fun i => m.sites.prefixCode i (B₀ i)))
    (hc : Can x (fun i => pack (m.sites.contactCode i) (C i))) :
    Can x (fun i => m.sites.prefixCode i (options (es i) (ds i)
      (Permitted (es i) (ds i) (masks i) (c i) (A i)) (m.sites.rows i)
      (J i) (N i) (B₀ i) (C i))) := by
  let d := m.sites
  let f := fun i s => attempts (es i) (ds i) (Permitted (es i) (ds i) (masks i) (c i) (A i))
    (d.rows i) s (J i) (N i) (B₀ i) (C i)
  have hh (s : Bool) : Can x (fun i => pack (pack (d.stepCode i)) (f i s)) :=
    m.stoppingPoints (s := fun _ => s) ha d.listed (Can.const _ [s]) hj hn hb hc
  let ts := fun i => f i true ++ f i false
  let g := fun i => pack (d.stepCode i)
  have ht : Can x (fun i => pack (g i) (ts i)) :=
    ((hh true).append (hh false)).congr (by intro i; exact (Pack.append ..).symm)
  let a := d.pull (fun u : Entry ts => u.arg) (Can.outer x g ts)
  have hs := a.movementList (p := fun u : Entry ts => u.val) (Can.item x g ts)
  exact (Can.const x []).pair (ht.mapList d.orderCode (fun _ => movements) hs)

end Planar.Stack.MarkedInput
end

-- Planar.MachineAssemble
section
/-!
# Assembling a proposal from three movement orders
-/

namespace Planar.Stack.Can
variable {X : Type} {x : X → Word} {V : X → Type}
    {f : ∀ i, V i → Word} {l : ∀ i, List (V i)} {z : ∀ i, V i}

theorem dropLastList (h : Can x (fun i => pack (f i) (l i))) :
    Can x (fun i => pack (f i) (l i).dropLast) := by
  apply (h.takeList (n := fun i => (l i).length - 1)
    (h.listLength.unary_sub (b := fun _ => 1) (Can.const _ [true])) (fun _ => Nat.sub_le ..)).congr
  intro i
  rw [List.dropLast_eq_take]

theorem lastD (h : Can x (fun i => pack (f i) (l i))) (hz : Can x (fun i => f i (z i))) :
    Can x (fun i => f i ((l i).getLast?.getD (z i))) := by
  have hh : Can x (fun i => pack (f i) ((l i).reverse ++ [z i])) := by
    apply (h.reverseList.append (hz.pair (Can.const _ []))).congr
    intro i
    simp only [Pack.append,Pack.cons,Pack.nil]
  apply (hh.firstD z (by simp)).congr
  intro i
  rw [List.headD_eq_head?_getD,List.head?_append,List.head?_reverse]
  cases (l i).getLast? <;> rfl

end Planar.Stack.Can

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Table
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V I : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    (v : Domain x V) (e : Domain x I)
    {d : ∀ i, I i → Finset (V i)} {a b : ∀ i, Finset (V i)}
    {l m r : ∀ i, Order (V i)}

theorem assemble (hl : Can x (fun i => v.orderCode i (l i)))
    (hm : Can x (fun i => v.orderCode i (m i)))
    (hr : Can x (fun i => v.orderCode i (r i)))
    {b : ∀ i, Local.Boundary (I i) (V i)}
    (hb : Can x (fun i => v.boundaryCode e i (b i))) :
    Can x (fun i => v.proposalCode e i (Table.assemble (l i) (m i) (r i) (b i))) := by
  unfold orderCode at hl hm hr
  have hs := hr.dropLastList
  have ht := hr.lastD (z := fun _ => ∅) v.emptySet
  have hu : Can x (fun i => v.orderCode i ((l i).reverse ++ m i ++ (r i).dropLast)) := by
    apply ((hl.reverseList.append hm).append hs).congr
    intro i
    simp only [orderCode,Pack.append]
  exact ((v.joinMasks hl).pair ((v.joinMasks hm).pair ((v.joinMasks hs).pair (hu.pair hb)))).pair ht

end Planar.Stack.Domain
end

-- Planar.MachineTransitionProgram
section
/-!
# Generating every three-contact trial

Each movement, pair of movements and contact is held as a polynomial
domain word. The first movement is obtained by graph reachability
with the selected contacts deleted.
-/

namespace Planar.Stack.Domain
open Planar.Demand Planar.Sweep
variable {X : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] (d : Domain x V)
    {es : ∀ i, Edges (V i)} {F G H : ∀ i, Finset (V i × V i)}
    {A L N : ∀ i, Finset (V i)} {s : ∀ i, V i}
    {B : ∀ i, Table.Entries (V i)} {C : ∀ i, Table.Contacts (V i)}
    {l r : ∀ i, Table.Order (V i)}

theorem lead (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hl : Can x (fun i => d.orderCode i (l i)))
    (hr : Can x (fun i => d.orderCode i (r i)))
    (hf : Can x (fun i => d.contactCode i (F i)))
    (hg : Can x (fun i => d.contactCode i (G i)))
    (hh : Can x (fun i => d.contactCode i (H i))) (hs : Can x (fun i => d.code i (s i))) :
    Can x (fun i => d.orderCode i (Table.lead (es i) (l i) (r i) (F i) (G i) (H i) (s i))) := by
  unfold orderCode at hl hr
  unfold contactCode at hf hg hh
  have ha := d.compl (d.union (d.joinMasks hl) (d.joinMasks hr))
  let p := d.product d
  have hu := p.union (p.union hf hg) hh
  have hc := d.recover he hu ha hs
  apply (hc.pair (hl.reverseList.append hr)).congr
  intro i
  simp only [orderCode,Table.lead,Pack.cons,Pack.append]

set_option maxHeartbeats 600000 in
theorem transitions (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hb : Can x (fun i => d.prefixCode i (B i)))
    (hc : Can x (fun i => pack (d.contactCode i) (C i))) :
    Can x (fun i => d.prefixCode i (Table.transitions (es i) (B i) (C i) (d.rows i))) := by
  let ts := fun i => (B i ×ˢ B i) ×ˢ ((C i ×ˢ (C i ×ˢ C i)) ×ˢ d.rows i)
  let f := fun i => prodCode (prodCode (d.orderCode i) (d.orderCode i))
    (prodCode (prodCode (d.contactCode i) (prodCode (d.contactCode i) (d.contactCode i))) (d.code i))
  have ht : Can x (fun i => pack (f i) (ts i)) := by
    unfold prefixCode at hb
    exact (hb.product hb).product ((hc.product (hc.product hc)).product d.listed)
  let b := d.pull (fun u : Entry ts => u.arg) (Can.outer x f ts)
  have hz := Can.item x f ts
  unfold f prodCode at hz
  have hu := b.lead (es := fun u : Entry ts => es u.arg) (l := fun u : Entry ts => u.val.1.1)
    (r := fun u : Entry ts => u.val.1.2) (F := fun u : Entry ts => u.val.2.1.1)
    (G := fun u : Entry ts => u.val.2.1.2.1) (H := fun u : Entry ts => u.val.2.1.2.2)
    (s := fun u : Entry ts => u.val.2.2) (he.inEntry f ts) hz.fst.fst hz.fst.snd
      hz.snd.fst.fst hz.snd.fst.snd.fst hz.snd.fst.snd.snd hz.snd.snd
  have hp := ht.mapList d.orderCode (fun i z =>
    Table.lead (es i) z.1.1 z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2) hu
  exact (Can.const x []).pair hp

end Planar.Stack.Domain
end

-- Planar.MachineCenters
section
/-!
# Candidate centers for the two auxiliary scans

In addition to unchanged transitions we try recovering one more
movement from two contacts. Both directions of the enlarged center
are available.
-/

namespace Planar.Sweep.Table
open Demand Tree.Medial
variable {V : Type} [DecidableEq V] [Fintype V] {es : Edges V}
    {B : Entries V} {C : Contacts V} {l : List V} {J : Order V}

noncomputable def extendOrder (es : Edges V) (q : Order V × (Finset (V × V) × Finset (V × V)) × V) :=
  q.1 ++ [recover es (q.2.1.1 ∪ q.2.1.2) (joinMasks q.1)ᶜ q.2.2]

noncomputable def centers (es : Edges V) (B : Entries V) (C : Contacts V) (l : List V) :=
  let t := transitions es B C l
  t ++ (t ×ˢ ((C ×ˢ C) ×ˢ l)).flatMap fun q => [extendOrder es q,(extendOrder es q).reverse]

theorem center (h : J ∈ transitions es B C l) : J ∈ centers es B C l :=
  List.mem_append_left _ h

theorem Enlarged.center (h : Enlarged es l B C J) : J ∈ centers es B C l := by
  obtain ⟨I,hi,E,he,F,hf,x,hx,h⟩ := h
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨(I,(E,F),x),List.mem_product.mpr ⟨hi,List.mem_product.mpr
    ⟨List.mem_product.mpr ⟨he,hf⟩,hx⟩⟩,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact h

end Planar.Sweep.Table

namespace Planar.Stack.Domain
open Planar.Demand Planar.Sweep
variable {X : Type} {x : X → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] (d : Domain x V)
    {es : ∀ i, Edges (V i)} {B : ∀ i, Table.Entries (V i)} {C : ∀ i, Table.Contacts (V i)}

theorem centers (he : Can x (fun i => pack (Cut.Hyper.edgeCode d i) (es i)))
    (hb : Can x (fun i => d.prefixCode i (B i)))
    (hc : Can x (fun i => pack (d.contactCode i) (C i))) :
    Can x (fun i => d.prefixCode i (Table.centers (es i) (B i) (C i) (d.rows i))) := by
  let t := fun i => Table.transitions (es i) (B i) (C i) (d.rows i)
  let ts := fun i => t i ×ˢ ((C i ×ˢ C i) ×ˢ d.rows i)
  let f := fun i => prodCode (d.orderCode i)
    (prodCode (prodCode (d.contactCode i) (d.contactCode i)) (d.code i))
  have ht := d.transitions he hb hc
  unfold prefixCode at ht
  have hs : Can x (fun i => pack (f i) (ts i)) := ht.product ((hc.product hc).product d.listed)
  have hz := Can.item x f ts
  unfold f prodCode orderCode contactCode at hz
  let b := d.pull (fun u : Entry ts => u.arg) (Can.outer x f ts)
  have hj := b.joinMasks (ps := fun u : Entry ts => u.val.1) hz.fst
  have hu := (b.product b).union (S := fun u : Entry ts => u.val.2.1.1)
    (T := fun u : Entry ts => u.val.2.1.2) hz.snd.fst.fst hz.snd.fst.snd
  have hg := b.recover (es := fun u : Entry ts => es u.arg) (s := fun u : Entry ts => u.val.2.2)
    (he.inEntry f ts) hu (b.compl hj) hz.snd.snd
  have hj' : Can (entryWord x f ts) (fun u =>
      pack (d.subsetCode u.arg) (Table.extendOrder (es u.arg) u.val)) := by
    apply (hz.fst.append (hg.pair (Can.const _ []))).congr
    intro u
    simp only [Table.extendOrder, Pack.append, Pack.cons, Pack.nil]
    rfl
  have hp := hs.flatMapList d.orderCode (fun i q =>
    [Table.extendOrder (es i) q,(Table.extendOrder (es i) q).reverse])
    (hj'.pair (hj'.reverseList.pair (Can.const _ [])))
  exact (ht.append hp).congr (by intro i; exact (Pack.append ..).symm)

end Planar.Stack.Domain
end

-- Planar.MachineRaw
section
/-!
# Unfiltered proposals at one center

We try both enlarged intervals given each ordered pair of guessed
exterior masks. The second list may be omitted in a held proposal.
The visible boundary and the first auxiliary run then determine all
fields of the source.
-/

namespace Planar.Sweep.Table
open Demand Stack Finset Model Local Short Tree.Medial
open scoped Classical
variable {V I : Type} [DecidableEq V] [Fintype V] [Finite I]
    {es : Edges V} {ds : Charges V} {B : Entries V} {C : Contacts V}
    {P L N A X Y U O J S Z : Finset V}
    {s : Bool} {perm : Finset V → Prop} {d : I → Finset V} {l : List V}
    {p : List (Step V)} {e : Step V} {c : Colors V} {m : Order V}

noncomputable def proposed (d : I → Finset V) (m : Order V)
    (a b : Finset V) (q : Order V × Order V) : Proposal V I :=
  assemble q.1 m q.2 (reveal d (joinMasks q.1) (joinMasks m) a b)

noncomputable def raw (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (P : Finset V) (l : List V) (d : I → Finset V) (B : Entries V) (C : Contacts V)
    (m : Order V) (a b : Finset V) :=
  let f := fun Z => options es ds perm l (joinMasks m) (Pᶜ \ Z) B C
  (f b ×ˢ f a).map (proposed d m a b)

noncomputable def candidates (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (P : Finset V) (l : List V) (d : I → Finset V) (B : Entries V) (C : Contacts V)
    (m : Order V) (g : Order V) :=
  (g ×ˢ g).flatMap fun t => raw es ds perm P l d B C m t.1 t.2

theorem color_center (c : Colors V) : child c.O c.U = c.J := by
  ext a
  have hc : a ∈ c.U ∪ c.J ∪ c.O := c.cover a
  have hj : a ∈ c.U → a ∉ c.J := fun h => disjoint_left.mp c.uj h
  have ho : a ∈ c.O → a ∉ c.J := fun h => disjoint_right.mp c.jo h
  simp only [child,mem_compl,mem_union] at hc ⊢
  tauto

theorem color_flip (es : Edges V) (c : Colors V) : cells es c.O c.J = cells es c.U c.J := by
  have hu : (c.O ∪ c.J)ᶜ = c.U := by
    ext a
    have hc : a ∈ c.U ∪ c.J ∪ c.O := c.cover a
    have hj : a ∈ c.U → a ∉ c.J := fun h => disjoint_left.mp c.uj h
    have ho : a ∈ c.U → a ∉ c.O := fun h => disjoint_left.mp c.uo h
    simp only [mem_compl,mem_union] at hc ⊢
    tauto
  have ho : (c.U ∪ c.J)ᶜ = c.O := by
    ext a
    have hc : a ∈ (c.U ∪ c.J) ∪ c.O := c.cover a
    have hh : a ∈ (c.U ∪ c.J) → a ∉ c.O := fun h => disjoint_left.mp c.ujo h
    rw [mem_union] at hc
    rw [mem_compl]
    tauto
  rw [cells,cells,hu,ho]
  ac_rfl

def Includes (es : Edges V) (ds : Charges V) (perm : Finset V → Prop)
    (P : Finset V) (l : List V) (d : I → Finset V) (B : Entries V) (C : Contacts V)
    (m : Order V) (T : List (Proposal V I)) : Prop :=
  ∀ (c : Colors V) X S e s u v, joinMasks m = c.J → joinMasks (movements u) = c.R →
    Auxiliary es ds perm P l B C (!s) c.U c.O X e S u →
    (v = [] ∨ ∃ Y W, Auxiliary es ds perm P l B C s c.O c.U Y (revStep e) W v) →
    assemble (movements u) m (movements v) (c.boundary d) ∈ T

theorem includes_candidates {g : Order V}
    (hg : ∀ X, Disjoint X (joinMasks m) → (cells es X (joinMasks m)).card ≤ contactBudget →
      ∃ Z ∈ g, Exposes d (joinMasks m) X Z)
    (hd : ∀ D, Billed es ds D → ∃ j, D = d j)
    (hp : ∀ ⦃D F⦄, D ⊆ F → perm F → perm D)
    (hl : ∀ a, a ∈ l) (hsp : ∀ d ∈ ds, Spans es d.1) :
    Includes es ds perm P l d B C m (candidates es ds perm P l d B C m g) := by
  let _ := Fintype.ofFinite I
  intro c X S e s u v hj hu h h'
  rw [hj] at hg
  have hc := h.cells
  rw [color_center] at hc
  obtain ⟨a,ha,ha'⟩ := hg c.U c.uj hc
  obtain ⟨b,hb,hb'⟩ := hg c.O c.jo.symm (by rw [color_flip]; exact hc)
  apply List.mem_flatMap.mpr
  refine ⟨(a,b),List.mem_product.mpr ⟨ha,hb⟩,List.mem_map.mpr
    ⟨(movements u,movements v),List.mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
  · rw [hj]
    exact h.moves (color_center c).symm hb' hd hp hl hsp
  · rw [hj]
    rcases h' with rfl|⟨Y,W,h'⟩
    · exact List.mem_cons_self
    · have he : child c.U c.O = c.J := by
        rw [← color_center c,child,child,union_comm]
      exact h'.moves he.symm ha' hd hp hl hsp
  · simp only [proposed,hj,hu,reveal_eq ha' hb']

end Planar.Sweep.Table
end

-- Planar.MachineRawProgram
section
/-!
# Enumerating paired auxiliary scans and computing their proposals
-/

namespace Planar.Stack.Domain
open Planar.Sweep Planar.Sweep.Table
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V I : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    (v : Domain x V) (e : Domain x I)
    {d : ∀ i, I i → Finset (V i)} {a b : ∀ i, Finset (V i)}
    {l m r : ∀ i, Order (V i)}

theorem canProposed (hd : Uniform x e.code (fun i j => v.subsetCode i (d i j)))
    (hm : Can x (fun i => v.orderCode i (m i)))
    (ha : Can x (fun i => v.subsetCode i (a i))) (hb : Can x (fun i => v.subsetCode i (b i))) :
    Uniform x (fun i => prodCode (v.orderCode i) (v.orderCode i))
      (fun i q => v.proposalCode e i (proposed (d i) (m i) (a i) (b i) q)) := by
  apply Uniform.of_call
  intro Y y arg q hx hq
  let w := v.pull arg hx
  let f := e.pull arg hx
  unfold prodCode at hq
  have hm' := hx.trans (hm.reindex arg)
  have hl := w.joinMasks (ps := fun j => (q j).1) hq.fst
  have hj := w.joinMasks (ps := fun j => m (arg j)) hm'
  have he := w.canReveal f (d := fun j => d (arg j)) (A := fun j => a (arg j))
    (B := fun j => b (arg j)) (hd.pull arg hx) hl hj
    (hx.trans (ha.reindex arg)) (hx.trans (hb.reindex arg))
  exact w.assemble f (l := fun j => (q j).1) (r := fun j => (q j).2) (m := fun j => m (arg j))
    hq.fst hm' hq.snd he

end Planar.Stack.Domain

namespace Planar.Stack.MarkedInput
open Planar.Demand Planar.Sweep Planar.Sweep.Table
variable {X Y : Type} {x : X → Word} {y : Y → Word} {V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    {es : ∀ i, Edges (V i)} {ds : ∀ i, Charges (V i)}
    {masks : ∀ i, Finset (V i) → Prop} {c q : X → ℤ}
    {L N A B D S T : ∀ i, Finset (V i)}
    {J : ∀ i, Finset (V i)} (m : MarkedInput x es ds masks c)
    {B₀ : ∀ i, Entries (V i)} {C : ∀ i, Contacts (V i)}
    {I : X → Type} [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] (e : Domain x I)
    {d : ∀ i, I i → Finset (V i)} {a b P : ∀ i, Finset (V i)}
    {t g : ∀ i, Order (V i)}
open Tree.Medial

theorem canRaw (hd : Uniform x e.code (fun i j => m.sites.subsetCode i (d i j)))
    (hp : Can x (fun i => m.sites.subsetCode i (P i)))
    (hb : Can x (fun i => m.sites.prefixCode i (B₀ i)))
    (hc : Can x (fun i => pack (m.sites.contactCode i) (C i)))
    (ht : Can x (fun i => m.sites.orderCode i (t i)))
    (hu : Can x (fun i => m.sites.subsetCode i (a i)))
    (hv : Can x (fun i => m.sites.subsetCode i (b i))) :
    Can x (fun i => pack (m.sites.proposalCode e i) (raw (es i) (ds i)
      (Permitted (es i) (ds i) (masks i) (c i) (P i)ᶜ)
      (P i) (m.sites.rows i) (d i) (B₀ i) (C i) (t i) (a i) (b i))) := by
  have ha := m.sites.compl hp
  have hj := m.sites.joinMasks (ps := t) ht
  have hl := m.canOptions ha hj (m.sites.diff ha hv) hb hc
  have hr := m.canOptions ha hj (m.sites.diff ha hu) hb hc
  unfold Domain.prefixCode at hl hr
  exact (m.sites.canProposed e hd ht hu hv).map (b := m.sites.proposalCode e)
    (f := fun i => proposed (d i) (t i) (a i) (b i)) (hl.product hr)

theorem canCandidates (hd : Uniform x e.code (fun i j => m.sites.subsetCode i (d i j)))
    (hp : Can x (fun i => m.sites.subsetCode i (P i)))
    (hb : Can x (fun i => m.sites.prefixCode i (B₀ i)))
    (hc : Can x (fun i => pack (m.sites.contactCode i) (C i)))
    (ht : Can x (fun i => m.sites.orderCode i (t i)))
    (hg : Can x (fun i => m.sites.orderCode i (g i))) :
    Can x (fun i => pack (m.sites.proposalCode e i) (candidates (es i) (ds i)
      (Permitted (es i) (ds i) (masks i) (c i) (P i)ᶜ)
      (P i) (m.sites.rows i) (d i) (B₀ i) (C i) (t i) (g i))) := by
  let ts := fun i => g i ×ˢ g i
  let f := fun i => prodCode (m.sites.subsetCode i) (m.sites.subsetCode i)
  unfold Domain.orderCode at hg
  have hh : Can x (fun i => pack (f i) (ts i)) := hg.product hg
  apply hh.flatMapList (m.sites.proposalCode e) (fun i q => raw (es i) (ds i)
    (Permitted (es i) (ds i) (masks i) (c i) (P i)ᶜ)
      (P i) (m.sites.rows i) (d i) (B₀ i) (C i) (t i) q.1 q.2)
  let arg := fun u : Entry ts => u.arg
  have hx := Can.outer x f ts
  have hz := Can.item x f ts
  unfold f prodCode at hz
  exact (m.pull arg hx).canRaw (e.pull arg hx) (d := fun u => d u.arg)
    (P := fun u => P u.arg) (B₀ := fun u => B₀ u.arg) (C := fun u => C u.arg)
    (t := fun u => t u.arg) (a := fun u => u.val.1) (b := fun u => u.val.2)
    (hd.pull arg hx) (hp.inEntry f ts) (hb.inEntry f ts) (hc.inEntry f ts)
      (ht.inEntry f ts) hz.fst hz.snd

end Planar.Stack.MarkedInput
end

-- Planar.MachinePlaneRaw
section
/-!
# Unfiltered proposals with plane labels
-/

namespace Planar.Stack.PlaneCase
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open PlaneAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (p : PlaneCase x G K W)

theorem billed (i : X) (D : Finset (Edge (G i)))
    (h : Sweep.Billed (p.data.edges i) (p.data.charges i) D) :
    ∃ j, D = p.supports i j := by
  rcases h with ⟨d,hd,rfl⟩|⟨a,ha,rfl⟩
  · rcases List.mem_append.mp hd with he|hf
    · obtain ⟨e,he',rfl⟩ := List.mem_map.mp he
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp he'
      exact ⟨.inl a,rfl⟩
    · obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hf
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf'
      exact ⟨.inr v,rfl⟩
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨.inl e,rfl⟩

end Planar.Stack.PlaneCase

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep Sweep.Table Sweep.Short
variable {B : ∀ i, Entries (Edge (G i))} {C : ∀ i, Contacts (Edge (G i))}
    {t : ∀ i, Order (Edge (G i))}

set_option maxHeartbeats 600000 in
theorem proposalsAt (hb : Can x (fun i => u.a.sites.prefixCode i (B i)))
    (hc : Can x (fun i => pack (u.a.sites.contactCode i) (C i)))
    (ht : Can x (fun i => u.a.sites.orderCode i (t i))) :
    Produces x (fun i => pack (u.localAccess.sites.proposalCode u.localAccess.labels i))
      (fun i T => Includes (u.plane.data.edges i) (u.plane.data.charges i) (u.localInput i).permit
        (u.shore i) (u.a.sites.rows i) (u.plane.supports i) (B i) (C i) (t i) T) := by
  have hj := u.a.sites.joinMasks (ps := t) ht
  obtain ⟨g,hg,h⟩ := u.exitChoices hj contactBudget
  have hd : Uniform x u.plane.box.labels.code (fun i j => u.a.sites.subsetCode i (u.plane.supports i j)) := by
    rw [u.sites]
    exact u.plane.box.support
  have he := u.input.canCandidates u.plane.box.labels (d := u.plane.supports) (P := u.shore)
    (B₀ := B) (C := C) (t := t) (g := g) hd u.lower hb hc ht hg
  refine ⟨_,?_,fun i => includes_candidates (h i) (u.plane.billed i)
    (Permitted.hereditary ..) (u.a.sites.covers i) (u.plane.pricing i).spans⟩
  have hs : u.localAccess.sites = u.a.sites := u.sites.symm
  rw [hs]
  exact he

end Planar.Stack.PlaneCall
end

-- Planar.MachineProposals
section
/-!
# The polynomial list of unfiltered proposals

The table and contact list can be arbitrary. The semantic hypotheses
for a true proposal guarantee inclusion through the two signed scans.
No promise about spurious entries is required at this stage.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep Sweep.Table Sweep.Short
variable {B : ∀ i, Entries (Edge (G i))} {C : ∀ i, Contacts (Edge (G i))}
    {t : ∀ i, Order (Edge (G i))}

set_option maxHeartbeats 600000 in
theorem proposals (hb : Can x (fun i => u.a.sites.prefixCode i (B i)))
    (hc : Can x (fun i => pack (u.a.sites.contactCode i) (C i))) :
    Produces x (fun i => pack (u.localAccess.sites.proposalCode u.localAccess.labels i))
      (fun i T => Supplies (u.plane.data.edges i) (u.plane.data.charges i) (u.localInput i).permit
        (u.shore i) (u.a.sites.rows i) (u.plane.supports i) (B i) (C i) T) := by
  let d := u.a.sites
  let ts := fun i => centers (u.plane.data.edges i) (B i) (C i) (d.rows i)
  let f := u.localAccess.sites.proposalCode u.localAccess.labels
  have ht := d.centers (es := u.plane.data.edges) u.input.edges hb hc
  have he := Uniform.build (x := x) d.orderCode (fun i => pack (f i))
    (fun i t => Includes (u.plane.data.edges i) (u.plane.data.charges i) (u.localInput i).permit
      (u.shore i) (d.rows i) (u.plane.supports i) (B i) (C i) t)
  obtain ⟨g,hg,h⟩ := he (by
    intro Y y arg t hx hm
    exact (u.pull arg hx).proposalsAt (B := fun j => B (arg j)) (C := fun j => C (arg j))
      (t := t) (hx.trans (hb.reindex arg)) (hx.trans (hc.reindex arg)) hm)
  unfold Domain.prefixCode at ht
  have hw := ht.flatMapList f g (hg.call (fun q : Entry ts => q.arg) Entry.val
    (Can.outer x d.orderCode ts) (Can.item x d.orderCode ts))
  refine ⟨_,hw,fun i => ⟨?_,?_⟩⟩
  · intro c t X S e s p h₁ h₂ h₃ h₄
    exact List.mem_flatMap.mpr ⟨t,center h₁,h i t c X S e s p [] h₂ h₃ h₄ (.inl rfl)⟩
  · intro c t X Y S W e s p q h₁ h₂ h₃ h₄ h₅
    exact List.mem_flatMap.mpr ⟨t,h₁.center,h i t c X S e s p q h₂ h₃ h₄ (.inr ⟨Y,W,h₅⟩)⟩

end Planar.Stack.PlaneCall
end

-- Planar.TreeLocalRecover
section
/-!
# Recovering the proper crossing within a winning order

The source already contains all movements before the terminal one.
For a full crossing the proposal supplies that terminal directly.
For a held crossing it suffices to obtain a common kit and the private
ordinary contact. The distinguished movement is then computed.
-/

namespace Planar.Sweep.Local.Input
open Finset Demand
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    {m : Input ι α} {c : Colors α} {s : Bool}
    {B W S E P : Finset α} {peak : Step α} {r p : List (Step α)}
    {masks : Finset α → Prop} {z Λ : ℤ} {K : ℕ}
    {Q : List (Kit ι α)} {Z : List (Finset ι)} {T : List (Proposal α ι)}
    {a : Proposal α ι}

theorem Valid.recovered_full (hm : m.Valid)
    (h : m.FullSource c s B W S E peak r)
    (ha : a ∈ T) (hb : a.1.boundary = c.boundary m.d)
    (hr : a.1.active ++ [a.2] = moves r) (hw : Table.proper p ∈ windows (moves r)) :
    m.Recovered Q Z T p := by
  have hn : ¬ E ⊆ c.P := by
    intro he
    have hh := h.complete.departure.saving
    rw [Subset.antisymm he h.complete.departure.passage.subset] at hh
    exact lt_irrefl _ hh
  obtain ⟨v,_,_⟩ := not_subset.mp hn
  have hh := submit_full (Q := Q) (Z := Z) ha (hm.listed v) s
  change (fullClass a.1.boundary s v,a.1.active ++ [a.2]) ∈ m.submit Q Z T at hh
  rw [hr] at hh
  exact .inr ⟨_,_,hh,h.retain hm rfl hb,hw⟩

def KitsFor (m : Input ι α) (Q : List (Kit ι α)) (c : Colors α) (Λ : ℤ) :=
  ∀ v ∈ c.G, ∃ q ∈ Q, ∃ A, q.Fits c m.d A m.corner ∧ q.seed = v ∧
    ∃ (n : ℕ) (R : Fin n → ι → Prop) (J : Fin n → Finset α),
      Corrections c m.d m.w m.ord v R J ∧ A = joined J univ ∧
      ∀ i, cutSize m.edges (J i) ≤ Λ

def ContactsFor (m : Input ι α) (Z : List (Finset ι)) (c : Colors α) :=
  ∃ D ∈ Z, ∀ i ∈ m.ord, i ∈ D ↔ c.contact (m.d i)

theorem Valid.recovered_held (hm : m.Valid)
    (hw : HeldWitness m.edges m.demands m.permit P B c peak)
    (hp : m.available = Pᶜ)
    (hc : Complete false m.demands m.edges m.permit m.sites s c.U c.O c.P c.afterLast S peak
      (r ++ [(c.beforeLast,c.afterLast)]))
    (hB : B ⊆ S) (hf : c.L ∪ c.G ⊆ m.available)
    (he : m.permit = Permitted m.edges m.demands masks z m.available)
    (hj : Joining m.edges m.demands masks z K) (ho : OrderRule m.edges m.demands z Λ)
    (hK : 5 * Λ ≤ 4 * (K : ℤ) + 3) (hl : cutSize m.edges c.G ≤ 2 * Λ)
    (hQ : m.KitsFor Q c Λ) (hZ : m.ContactsFor Z c)
    (ha : a ∈ T) (hb : a.1.Fits c m.d)
    (hr : a.1.active = moves r) (ht : Table.proper p ∈ windows (moves r)) :
    m.Recovered Q Z T p := by
  have hg : c.G.Nonempty := by
    have hh := (hc.departure.passage.mem
      (List.mem_append_right r List.mem_cons_self)).2.1
    by_contra hn
    rw [Colors.afterLast,not_nonempty_iff_eq_empty.mp hn,union_empty] at hh
    exact hh.2 (Subset.refl _)
  obtain ⟨v,hv,hp'⟩ := protected_seed hm.listed hg
  obtain ⟨q,hq,A,hfit,hs,n,R,J,hd,rfl,hsmall⟩ := hQ v hv
  subst v
  obtain ⟨D,hD,htest⟩ := hZ
  obtain ⟨hg',hlen⟩ := hm.group_eq (a := a) hb.center hw.connected hfit
    (mem_sdiff.mpr ⟨hv,hd.avoids _⟩) (fun i hi _ => htest i hi)
  have hh := submit_held (m := m) ha hq hD s
  rw [heldOffer,hr,hg'] at hh
  let b := m.heldClass a.1.boundary s q (m.lengthGuess a q D)
  refine .inr ⟨b,c.heldMoves (joined J univ) r,hh,?_,?_⟩
  · have hfree : c.lastSites (joined J univ) ⊆ m.available :=
      (union_subset_union (Subset.refl _) sdiff_subset).trans hf
    exact hm.retain_held hw hp hc hB hfree hd hv
      (hp' _ (hd.subset _) (hd.avoids _)) he hj ho hK hl hsmall
      (hfit.correct hb.data _) hlen rfl
  · obtain ⟨t,hu,hu'⟩ := List.mem_flatMap.mp ht
    obtain ⟨w,hw'⟩ := mem_cuts.mp hu
    exact List.mem_flatMap.mpr ⟨t,mem_cuts.mpr ⟨w ++ [c.G \ joined J univ],by
      rw [← List.append_assoc,hw']; rfl⟩,hu'⟩

end Planar.Sweep.Local.Input
end

-- Planar.TreeLocalDataRead
section
/-!
# Reading the fields of a proposed class
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    {b : ∀ i, HeldData (I i) (V i)} {k : ∀ i, Class (I i) (V i)}

structure DataRead (d : Domain x V) (e : Domain x I)
    (b : ∀ i, HeldData (I i) (V i)) : Prop where
  three : Uniform x e.code (fun i j => [(b i).three j])
  boundary : Uniform x e.code (fun i j => [(b i).onBoundary j])
  high : Uniform x e.code (fun i j => d.subsetCode i ((b i).high j))
  low : Uniform x e.code (fun i j => d.subsetCode i ((b i).low j))
  flag : Uniform x e.code (fun i j => [(b i).flag j])
  last : Uniform x e.code (fun i j => [(b i).last j])
  bit : Uniform x e.code (fun i j => [(b i).bit j])
  marks : Uniform x e.code (fun i j => d.subsetCode i ((b i).marks j))
  seed : Can x (fun i => d.code i (b i).seed)
  visible : Can x (fun i => wide (b i).visible)

namespace Domain
variable (d : Domain x V) (e : Domain x I)

theorem data_read (h : Can x (fun i => d.dataCode e i (b i))) : DataRead d e b := by
  unfold dataCode at h
  obtain ⟨ht,ho,hp,hq⟩ := (d.boundary_iff e).mp h.fst
  exact ⟨ht,ho,hp,hq,e.bitTable_iff.mp h.snd.fst,e.bitTable_iff.mp h.snd.snd.fst,
    e.bitTable_iff.mp h.snd.snd.snd.fst,(d.maskTable_iff e).mp h.snd.snd.snd.snd.fst,
    h.snd.snd.snd.snd.snd.fst,h.snd.snd.snd.snd.snd.snd⟩

theorem class_read (h : Can x (fun i => d.classCode e i (k i))) :
    Can x (fun i => [(k i).sign]) ∧ Can x (fun i => [(k i).full]) ∧
      DataRead d e (fun i => (k i).data) := by
  unfold classCode at h
  exact ⟨h.fst,h.snd.fst,d.data_read e h.snd.snd⟩

end Domain

theorem DataRead.pull {d : Domain x V} {e : Domain x I} (h : DataRead d e b)
    (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    DataRead (d.pull arg hx) (e.pull arg hx) (fun j => b (arg j)) :=
  ⟨h.three.pull arg hx,h.boundary.pull arg hx,h.high.pull arg hx,h.low.pull arg hx,
    h.flag.pull arg hx,h.last.pull arg hx,h.bit.pull arg hx,h.marks.pull arg hx,
    hx.trans (h.seed.reindex arg),hx.trans (h.visible.reindex arg)⟩

theorem Can.trueBit {b : X → Bool} (h : Can x (fun i => [b i])) :
    Decides x (fun i => b i = true) := h.decides fun _ => Iff.rfl

theorem Can.falseBit {b : X → Bool} (h : Can x (fun i => [b i])) :
    Decides x (fun i => b i = false) := h.trueBit.neg.congr (by intro i; simp)

end Planar.Stack
end

-- Planar.TreeLocalTerms
section
/-!
# Evaluating an indexed term and its normalized correction
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] {m : ∀ i, Input (I i) (V i)}
    (h : LocalAccess x m) {b : ∀ i, HeldData (I i) (V i)}
    {s : X → Bool} {j : ∀ i, I i} {S T : ∀ i, Finset (V i)}

theorem term (hb : DataRead h.sites h.labels b)
    (hf : Can x (fun i => [s i])) (hj : Can x (fun i => h.labels.code i (j i)))
    (hs : Can x (fun i => h.sites.subsetCode i (S i)))
    (ht : Can x (fun i => h.sites.subsetCode i (T i))) :
    Can x (fun i => refCode (((b i).terms (s i) (m i).d (j i)).charge (S i) (T i) •
      (m i).w (j i))) := by
  let d := h.sites
  let f := fun i (a : Atom (V i)) => refCode (a.charge (S i) (T i) • (m i).w (j i))
  have hw := h.weights.call id j (Can.refl _) hj
  have hd := h.support.call id j (Can.refl _) hj
  have hh := hb.high.call id j (Can.refl _) hj
  have hl := hb.low.call id j (Can.refl _) hj
  have hm := hb.marks.call id j (Can.refl _) hj
  have ho := hb.boundary.call id j (Can.refl _) hj
  have h₃ := hb.three.call id j (Can.refl _) hj
  have ha := hb.last.call id j (Can.refl _) hj
  have hg := hb.flag.call id j (Can.refl _) hj
  have hv := (hf.trueBit.or ha.falseBit).congr
    (Q := fun i => (s i || !(b i).last (j i)) = true) (by intro i; simp)
  have hc := d.replaced hb.seed hm hd
  unfold HeldData.terms
  refine ho.trueBit.chooseCode f ?_ (h₃.trueBit.chooseCode f ?_
    (hf.trueBit.chooseCode f ?_ (hg.trueBit.chooseCode f ?_ ?_)))
  · exact d.slotCharge (hf.trueBit.chooseCode d.subsetCode hh d.emptySet) hl hs ht hw
  · exact d.slotCharge d.emptySet
      (hv.chooseCode d.subsetCode d.emptySet (d.singleton hb.seed)) hs ht hw
  · exact d.mixedCharge hd hs ht hw
  · exact d.slotCharge d.emptySet d.emptySet hs ht hw
  · exact d.mixedCharge hc hs ht hw

theorem creditTerm (hb : DataRead h.sites h.labels b)
    (hj : Can x (fun i => h.labels.code i (j i))) :
    Can x (fun i => refCode (Incidence.osc ((m i).d (j i)) ((b i).labels (j i)) •
      (m i).w (j i))) := by
  have hw := h.weights.call id j (Can.refl _) hj
  have hd := h.support.call id j (Can.refl _) hj
  have hm := hb.marks.call id j (Can.refl _) hj
  simp only [HeldData.labels,Incidence.osc_ind,fee_state]
  exact (h.sites.splitBits hd hm).refBit hw

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalChannel
section
/-!
# Compiling the parity propagation
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] {m : ∀ i, Input (I i) (V i)}
    (h : LocalAccess x m) {J : ∀ i, Finset (V i)}
    {u v : ∀ i, V i × Bool} {z : ∀ i, Finset (I i)} {f : ∀ i, I i → Finset (V i)}

theorem channel (hj : Can x (fun i => h.sites.subsetCode i (J i)))
    (hf : Uniform x h.labels.code (fun i j => h.sites.subsetCode i (f i j)))
    (hz : Can x (fun i => h.labels.subsetCode i (z i)))
    (hu : Can x (fun i => (h.sites.product (Domain.bool x)).code i (u i)))
    (hv : Can x (fun i => (h.sites.product (Domain.bool x)).code i (v i))) :
    Decides x (fun i => Channel (m i).d (m i).ord (J i) (f i)
      (fun j => decide (j ∈ z i)) (u i) (v i)) := by
  let l := fun i => (m i).ord
  let e := h.labels.code
  let arg := fun a : Entry l => a.arg
  have hx := Can.outer x e l
  have hk := Can.item x e l
  let d := h.sites.pull arg hx
  have hd : Can (entryWord x e l) (fun a => d.subsetCode a ((m a.arg).d a.val)) :=
    h.support.call arg Entry.val hx hk
  have hm : Can (entryWord x e l) (fun a => d.subsetCode a (f a.arg a.val)) :=
    hf.call arg Entry.val hx hk
  unfold Domain.product Domain.bool prodCode at hu hv
  have ha := h.sites.member (a := fun i => (u i).1) hj hu.fst
  have hb := h.sites.member (a := fun i => (v i).1) hj hv.fst
  have hp := h.sites.insert (a := fun i => (u i).1) hu.fst
    (h.sites.singleton (a := fun i => (v i).1) hv.fst)
  have he := d.eqSet (T := fun a : Entry l => {(u a.arg).1,(v a.arg).1}) hd (hp.inEntry e l)
  have hc : Decides x (fun i => (u i).2 = (v i).2) :=
    Decides.eq (Domain.bool x).inj hu.snd hv.snd
  have ho := h.labels.memberOf arg (S := fun a => z a.arg) (a := Entry.val)
    (hz.inEntry e l) hk
  have hr := ((hc.reindex arg).after hx).iff
    ((d.splitBits hd hm).iff (ho.congr (Q := fun a => decide (a.val ∈ z a.arg) = true)
      (by intro a; simp)))
  exact ha.neg.and (hb.neg.and (Decides.exists_mem h.ordinary
    (fun i k => (m i).d k = {(u i).1,(v i).1} ∧
      ((u i).2 = (v i).2 ↔ (Split ((m i).d k) (f i k) ↔ decide (k ∈ z i) = true))) (he.and hr)))

theorem integration [∀ i, Fintype (V i)] {seed : ∀ i, V i}
    (hj : Can x (fun i => h.sites.subsetCode i (J i)))
    (hf : Uniform x h.labels.code (fun i j => h.sites.subsetCode i (f i j)))
    (hz : Can x (fun i => h.labels.subsetCode i (z i)))
    (hv : Can x (fun i => h.sites.code i (seed i))) :
    Can x (fun i => h.sites.subsetCode i (integrate (m i).d (m i).ord (J i) (f i)
      (fun j => decide (j ∈ z i)) (seed i))) := by
  let d := h.sites
  let g := d.product (Domain.bool x)
  let e := g.product g
  let r := fun i => Channel (m i).d (m i).ord (J i) (f i) (fun j => decide (j ∈ z i))
  have he : Can e.bind (fun a => pair (g.code a.1 a.2.1) (g.code a.1 a.2.2)) := e.var
  have hc : Decides e.bind (fun a => r a.1 a.2.1 a.2.2) := by
    exact (h.pull Sigma.fst e.outer).channel
      (J := fun a => J a.1) (z := fun a => z a.1)
      (u := fun a => a.2.1) (v := fun a => a.2.2)
      (e.lift hj) (hf.pull Sigma.fst e.outer) (e.lift hz) he.fst he.snd
  have hr := g.reach r (fun i => (seed i,true)) (hv.pair (Can.const _ [true])) hc
  have hp := g.lookup (arg := Sigma.fst) (a := fun a : Σ i, V i => (a.2,true))
    (p := fun a => Relation.ReflTransGen (r a.1) (seed a.1,true))
    (d.lift hr) (d.var.pair (Can.const _ [true]))
  exact d.collectSet _ (hp.congr (by intro a; simp [integrate,r]))

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalLengthCan
section
/-!
# Testing the ordinary length of a distinguished movement

The oscillation of two superposed bit masks is computed by the same
extremal slots used for the incidence minimization.
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local Planar.Sweep.Incidence Planar.Demand
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] {m : ∀ i, Input (I i) (V i)}
    {D S T : ∀ i, Finset (V i)}

namespace Domain
variable (d : Domain x V)

theorem indicator (hs : Can x (fun i => d.subsetCode i (S i))) :
    Uniform x d.code (fun i v => zcode (ind (S i) v)) := by
  apply ((d.has hs).ite (Can.const _ (zcode 1)) (Can.const _ (zcode 0))).congr
  intro u
  by_cases h : u.2 ∈ S u.1 <;> simp [h,ind,Demand.bit]

theorem oscPair [∀ i, Fintype (V i)] (hd : Can x (fun i => d.subsetCode i (D i)))
    (hs : Can x (fun i => d.subsetCode i (S i)))
    (ht : Can x (fun i => d.subsetCode i (T i))) :
    Can x (fun i => wide (osc (D i) (ind (S i) + ind (T i)))) := by
  have hh := Cut.Hyper.Box.canHigh d hd (d.indicator hs)
  have hl := Cut.Hyper.Box.canLow d hd (d.indicator hs)
  have ha := d.ex (fun i a => a ∈ high (D i) (ind (S i)) ∧ a ∈ T i)
    ((d.has hh).and (d.has ht))
  have hb := d.ex (fun i a => a ∈ low (D i) (ind (S i)) ∧ a ∉ T i)
    ((d.has hl).and (d.has ht).neg)
  have hn : Decides x (fun i => (D i).Nonempty) := d.ex (fun i a => a ∈ D i) (d.has hd)
  have hc := (d.splitBits hd hs).wideBit
  apply ((hc.wideAdd (ha.wideBit.wideAdd hb.wideBit)).wideSub hn.wideBit).congr
  intro i
  have he := osc_increment (D i) (ind (S i)) (T i)
  rw [osc_ind,fee_state] at he
  exact congrArg wide (sub_eq_of_eq_add he.symm)

end Domain

theorem LocalAccess.trialLength [∀ i, Fintype (V i)] (h : LocalAccess x m)
    {f : ∀ i, I i → Finset (V i)} (hf : Uniform x h.labels.code
      (fun i j => h.sites.subsetCode i (f i j)))
    (hs : Can x (fun i => h.sites.subsetCode i (S i))) :
    Can x (fun i => wide (Colors.trialLength (m i).d (m i).ord
      (fun j => ind (f i j)) (S i))) := by
  let l := fun i => (m i).ord
  let e := h.labels.code
  let arg := fun u : Entry l => u.arg
  have hx := Can.outer x e l
  have hj := Can.item x e l
  apply h.ordinary.wideSum (digit := fun i j =>
    osc ((m i).d j) (ind (f i j) + ind (S i)))
  exact (h.sites.pull arg hx).oscPair
    (D := fun u : Entry l => (m u.arg).d u.val) (S := fun u : Entry l => f u.arg u.val)
    (T := fun u : Entry l => S u.arg) (h.support.call arg Entry.val hx hj)
    (hf.call arg Entry.val hx hj) (hs.inEntry e l)

end Planar.Stack
end

-- Planar.TreeLocalKitCan
section
/-!
# Compiling the common corrections and private last movement
-/

namespace Planar.Stack
open Planar.Sweep Planar.Sweep.Local
variable {X : Type} {x : X → Word} {I V : X → Type}
    {m : ∀ i, Input (I i) (V i)} {q : ∀ i, Kit (I i) (V i)}

theorem Domain.kit_iff (d : Domain x V) (e : Domain x I) :
    Can x (fun i => d.kitCode e i (q i)) ↔
      Can x (fun i => d.code i (q i).seed) ∧ Can x (fun i => e.subsetCode i (q i).flag) ∧
      Can x (fun i => e.subsetCode i (q i).last) ∧ Can x (fun i => e.subsetCode i (q i).bit) ∧
      Can x (fun i => d.matrixCode e i (q i).matrix) := by
  unfold kitCode
  constructor
  · intro h
    exact ⟨h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd.fst,h.snd.snd.snd.snd⟩
  · rintro ⟨hv,hf,hl,hb,hm⟩
    exact hv.pair (hf.pair (hl.pair (hb.pair hm)))

namespace LocalAccess
variable [∀ i, DecidableEq (V i)] (h : LocalAccess x m)

theorem normalize {a : ∀ i, I i → V i → ℤ}
    (ha : Can x (fun i => h.sites.matrixCode h.labels i (a i))) :
    Uniform x h.labels.code (fun i j => h.sites.subsetCode i (markTable (m i).d (a i) j)) := by
  have hm := h.sites.matrixAt h.labels ha
  apply Uniform.of_call
  intro Y y arg j hx hj
  let d := h.sites.pull arg hx
  have hd := h.support.call arg j hx hj
  have hf : Uniform y d.code (fun u v => zcode (a (arg u) (j u) v)) :=
    Uniform.of_call fun r v hy hv => hm.call (arg ∘ r) (fun u => j (r u)) v
      (hy.trans (hx.reindex r)) (hy.trans (hj.reindex r)) hv
  exact d.diff (S := fun u => (m (arg u)).d (j u)) hd (Cut.Hyper.Box.canLow d hd hf)

variable [∀ i, DecidableEq (I i)] {z : ∀ i, Finset (I i)}
    {p : ∀ i, Proposal (V i) (I i)} {b : ∀ i, Boundary (I i) (V i)}
    {n : X → ℤ}

theorem kitData (hq : Can x (fun i => h.sites.kitCode h.labels i (q i)))
    (hb : Can x (fun i => h.sites.boundaryCode h.labels i (b i)))
    (hn : Can x (fun i => wide (n i))) :
    Can x (fun i => h.sites.dataCode h.labels i ((q i).data (m i).d (b i) (n i))) := by
  obtain ⟨hv,hf,hl,ht,ha⟩ := (h.sites.kit_iff h.labels).mp hq
  have hm := (h.sites.maskTable_iff h.labels).mpr (h.normalize ha)
  exact hb.pair ((h.labels.bitMember hf).pair ((h.labels.bitMember hl).pair
    ((h.labels.bitMember ht).pair (hm.pair (hv.pair hn)))))

variable [∀ i, Fintype (V i)]

theorem group (hp : Can x (fun i => h.sites.proposalCode h.labels i (p i)))
    (hq : Can x (fun i => h.sites.kitCode h.labels i (q i)))
    (hz : Can x (fun i => h.labels.subsetCode i (z i))) :
    Can x (fun i => h.sites.subsetCode i ((m i).group (p i) (q i) (z i))) := by
  unfold Domain.proposalCode prodCode at hp
  obtain ⟨_,hj,_,_,_⟩ := (h.sites.source_iff h.labels).mp hp.fst
  obtain ⟨hv,_,_,_,ha⟩ := (h.sites.kit_iff h.labels).mp hq
  exact h.integration hj (h.normalize ha) hz hv

theorem heldOffer (hp : Can x (fun i => h.sites.proposalCode h.labels i (p i)))
    (hq : Can x (fun i => h.sites.kitCode h.labels i (q i)))
    (hz : Can x (fun i => h.labels.subsetCode i (z i))) (s : Bool) :
    Can x (fun i => h.sites.candidateCode h.labels i ((m i).heldOffer (p i) s (q i) (z i))) := by
  have hc := h.group hp hq hz
  obtain ⟨_,_,_,_,ha⟩ := (h.sites.kit_iff h.labels).mp hq
  unfold Domain.proposalCode prodCode at hp
  obtain ⟨_,_,_,hl,hb⟩ := (h.sites.source_iff h.labels).mp hp.fst
  have hn := h.trialLength (h.normalize ha) hc
  have hd := h.kitData hq hb hn
  have hk := (Can.const x [s]).pair ((Can.const x [false]).pair hd)
  have he : Can x (fun i => pack (h.sites.subsetCode i)
      [(m i).group (p i) (q i) (z i)]) := hc.pair (Can.const _ [])
  unfold Domain.orderCode at hl
  exact hk.pair (hl.packAppend he)

end LocalAccess
end Planar.Stack
end

-- Planar.TreeLocalPrepare
section
/-!
# Compiling both signs and both kinds of proposal
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local
variable {X : Type} {x : X → Word} {I V : X → Type}
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {p : ∀ i, Proposal (V i) (I i)} {v : ∀ i, V i}

theorem fullOffer (hp : Can x (fun i => h.sites.proposalCode h.labels i (p i)))
    (hv : Can x (fun i => h.sites.code i (v i))) (s : Bool) :
    Can x (fun i => h.sites.candidateCode h.labels i (Local.fullOffer (p i) s (v i))) := by
  unfold Domain.proposalCode prodCode at hp
  obtain ⟨_,_,_,hl,hb⟩ := (h.sites.source_iff h.labels).mp hp.fst
  have he : Can x (fun i => pack (h.sites.subsetCode i) [(p i).2]) := hp.snd.pair (Can.const _ [])
  have hn : Can x (fun i => h.labels.bitTable i (fun _ => false)) :=
    h.labels.bitTable_iff.mpr (Can.const _ [false])
  have hm : Can x (fun i => h.sites.maskTable h.labels i (fun _ => ∅)) :=
    (h.sites.maskTable_iff h.labels).mpr (h.labels.lift h.sites.emptySet)
  have hd := hb.pair (hn.pair (hn.pair (hn.pair (hm.pair (hv.pair (Can.const x (wide 0)))))))
  have hk := (Can.const x [s]).pair ((Can.const x [true]).pair hd)
  unfold Domain.orderCode at hl
  exact hk.pair (hl.packAppend he)

variable [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (I i)]
    {q : ∀ i, Kit (I i) (V i)} {Q : ∀ i, List (Kit (I i) (V i))}
    {Z : ∀ i, List (Finset (I i))} {T : ∀ i, List (Proposal (V i) (I i))}

theorem variants (hp : Can x (fun i => h.sites.proposalCode h.labels i (p i)))
    (hq : Can x (fun i => h.sites.kitCode h.labels i (q i)))
    (hz : Can x (fun i => pack (h.labels.subsetCode i) (Z i))) (s : Bool) :
    Can x (fun i => pack (h.sites.candidateCode h.labels i)
      ((Z i).map fun z => (m i).heldOffer (p i) s (q i) z)) := by
  let e := h.labels.subsetCode
  let g := h.pull (fun u : Entry Z => u.arg) (Can.outer x e Z)
  apply hz.mapList (h.sites.candidateCode h.labels) (fun i z => (m i).heldOffer (p i) s (q i) z)
  exact g.heldOffer (p := fun u : Entry Z => p u.arg) (q := fun u : Entry Z => q u.arg) (z := Entry.val)
    (hp.inEntry e Z) (hq.inEntry e Z) (Can.item x e Z) s

theorem prepare (hp : Can x (fun i => h.sites.proposalCode h.labels i (p i)))
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i)))
    (hz : Can x (fun i => pack (h.labels.subsetCode i) (Z i))) (s : Bool) :
    Can x (fun i => pack (h.sites.candidateCode h.labels i)
      ((m i).prepare (p i) (Q i) (Z i) s)) := by
  let l := fun i => (m i).sites
  let e := h.sites.kitCode h.labels
  let g := h.pull (fun u : Entry l => u.arg) (Can.outer x h.sites.code l)
  have hh := g.fullOffer (p := fun u : Entry l => p u.arg) (v := Entry.val)
    (hp.inEntry h.sites.code l) (Can.item x h.sites.code l) s
  have ha := h.listing.mapList (h.sites.candidateCode h.labels)
    (fun i => Local.fullOffer (p i) s) hh
  let u := h.pull (fun a : Entry Q => a.arg) (Can.outer x e Q)
  have hb := u.variants (p := fun a : Entry Q => p a.arg) (q := Entry.val)
    (Z := fun a : Entry Q => Z a.arg) (hp.inEntry e Q) (Can.item x e Q) (hz.inEntry e Q) s
  exact ha.packAppend (hq.flatMapList (h.sites.candidateCode h.labels) (fun i q =>
    (Z i).map fun z => (m i).heldOffer (p i) s q z) hb)

theorem submit (ht : Can x (fun i => pack (h.sites.proposalCode h.labels i) (T i)))
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i)))
    (hz : Can x (fun i => pack (h.labels.subsetCode i) (Z i))) :
    Can x (fun i => pack (h.sites.candidateCode h.labels i)
      ((m i).submit (Q i) (Z i) (T i))) := by
  let e := h.sites.proposalCode h.labels
  let g := h.pull (fun u : Entry T => u.arg) (Can.outer x e T)
  have hs := g.prepare (p := Entry.val) (Q := fun u : Entry T => Q u.arg)
    (Z := fun u : Entry T => Z u.arg) (Can.item x e T) (hq.inEntry e T) (hz.inEntry e T)
  exact ht.flatMapList (h.sites.candidateCode h.labels)
    (fun i a => (m i).prepare a (Q i) (Z i) false ++ (m i).prepare a (Q i) (Z i) true)
    ((hs false).packAppend (hs true))

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalFilter
section
/-!
# Computing the table of retained local orders

The individual offers, including all the losing ones, may depend on
the previous table. Only the class bound enters the output size.
-/

namespace Planar.Stack.OfferAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
open scoped Classical

variable {X : Type} {x : X → Word} {V K : X → Type}
    [∀ i, DecidableEq (V i)]
    {M : ∀ i, K i → Model (V i) Signed} (a : OfferAccess x M)
    {l : ∀ i, List (Finset (V i))} {u v : ∀ i, Offer (K i) (V i)}
    {o : ∀ i, List (Offer (K i) (V i))}

theorem orderPath (h : Can x (fun i => a.sites.orderCode i (l i))) :
    Can x (fun i => pack (a.sites.stepCode i) (path (l i))) := by
  have ht := a.sites.readMovements a.sites.emptySet h
  unfold Domain.traceCode prodCode at ht
  exact ht.snd

theorem cleanOffer (h : Can x (fun i => a.code i (u i))) :
    Can x (fun i => a.code i (clean (u i))) := by
  unfold code prodCode at h
  exact h.fst.pair (a.sites.movementList (a.orderPath h.snd))

theorem beats (hu : Can x (fun i => a.code i (u i)))
    (hv : Can x (fun i => a.code i (v i))) :
    Decides x (fun i => Beats (M i) (u i) (v i)) := by
  unfold code prodCode at hu hv
  exact (Decides.eq a.inj hu.fst hv.fst).and
    (a.better hu.fst (a.orderPath hu.snd) (a.orderPath hv.snd))

theorem minimal (ho : Can x (fun i => pack (a.code i) (o i)))
    (hu : Can x (fun i => a.code i (u i))) :
    Decides x (fun i => Minimal (M i) (o i) (u i)) := by
  let d := a.pull (fun z : Entry o => z.arg) (Can.outer x a.code o)
  refine Decides.forall_mem ho (fun i v => ¬ Beats (M i) v (u i)) ?_
  exact (d.beats (u := Entry.val) (v := fun z : Entry o => u z.arg)
    (Can.item x a.code o) (hu.inEntry a.code o)).neg

theorem winning (ho : Can x (fun i => pack (a.code i) (o i))) :
    Can x (fun i => pack (a.code i) (best (M i) (o i))) := by
  let d := a.pull (fun z : Entry o => z.arg) (Can.outer x a.code o)
  have ht := d.minimal (o := fun z : Entry o => o z.arg) (u := Entry.val)
    (ho.inEntry a.code o) (Can.item x a.code o)
  exact ho.filterList (fun i u => decide (Minimal (M i) (o i) u)) ht.decide

variable [∀ i, DecidableEq (K i)]

theorem compressed (ho : Can x (fun i => pack (a.code i) (o i))) :
    Can x (fun i => pack (a.code i) (champions (M i) (o i))) := by
  let b := fun i => best (M i) (o i)
  let d := a.pull (fun z : Entry b => z.arg) (Can.outer x a.code b)
  have ht := d.cleanOffer (u := Entry.val) (Can.item x a.code b)
  exact ((a.winning ho).mapList a.code (fun _ => clean) ht).dedup a.codeInj

theorem retained (ho : Can x (fun i => pack (a.code i) (o i))) :
    Can x (fun i => a.sites.prefixCode i (table (M i) (o i))) := by
  let b := fun i => champions (M i) (o i)
  have ht := Can.item x a.code b
  unfold code prodCode at ht
  have hh := (a.compressed ho).flatMapList a.sites.orderCode (fun _ u => windows u.2)
    (Can.windows (f := fun z : Entry b => a.sites.subsetCode z.arg)
      (l := fun z : Entry b => z.val.2) ht.snd)
  have hl : Can x (fun i => pack (a.sites.orderCode i) ([] :: (b i).flatMap
      (fun u => windows u.2))) := (Can.const _ []).pair hh
  exact hl.dedup (fun i => Pack.injective (a.sites.subsetCode_injective i))

end Planar.Stack.OfferAccess
end

-- Planar.TreeLocalStep
section
/-!
# Compiling the local model comparison
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (I i)] {m : ∀ i, Input (I i) (V i)}
    (h : LocalAccess x m) {b : ∀ i, HeldData (I i) (V i)}
    {s : X → Bool} {k : ∀ i, Class (I i) (V i)}
    {S T : ∀ i, Finset (V i)}

theorem beforeCredit (hb : DataRead h.sites h.labels b)
    (hf : Can x (fun i => [s i])) (hs : Can x (fun i => h.sites.subsetCode i (S i)))
    (ht : Can x (fun i => h.sites.subsetCode i (T i))) :
    Can x (fun i => refCode (Local.total (m i).w (fun j =>
      ((b i).terms (s i) (m i).d j).charge (S i) (T i)))) := by
  apply h.labels.refSum
  apply Uniform.of_call
  intro Y y arg j hx hj
  exact (h.pull arg hx).term (hb.pull arg hx)
    (hx.trans (hf.reindex arg)) hj (hx.trans (hs.reindex arg)) (hx.trans (ht.reindex arg))

theorem credit (hb : DataRead h.sites h.labels b) :
    Can x (fun i => refCode (Incidence.phi (m i).d (m i).w (b i).labels)) := by
  apply h.labels.refSum
  apply Uniform.of_call
  intro Y y arg j hx hj
  exact (h.pull arg hx).creditTerm (hb.pull arg hx) hj

theorem step (hk : Can x (fun i => h.sites.classCode h.labels i (k i)))
    (hs : Can x (fun i => h.sites.subsetCode i (S i)))
    (ht : Can x (fun i => h.sites.subsetCode i (T i))) :
    Can x (fun i => refCode (((k i).model (m i).d (m i).w (m i).permit).step (S i) (T i))) := by
  obtain ⟨_,hf,hb⟩ := h.sites.class_read h.labels hk
  have ha := h.beforeCredit hb hf hs ht
  have hz := Can.const x (refCode 0)
  have hc := hf.trueBit.chooseCode (fun _ => refCode) hz (h.credit hb)
  have hd := (h.sites.member hs hb.seed).chooseCode (fun _ => refCode) hc hz
  simp only [Class.model,Price.step]
  exact ha.refSub hd

theorem signedStep (hk : Can x (fun i => h.sites.classCode h.labels i (k i)))
    (hs : Can x (fun i => h.sites.subsetCode i (S i)))
    (ht : Can x (fun i => h.sites.subsetCode i (T i))) :
    Can x (fun i => signCode (((m i).model (k i)).step (S i) (T i))) := by
  have hf := (h.sites.class_read h.labels hk).1
  exact (h.step hk hs ht).pair (Cut.Hyper.wideSites h.sites h.listing hs ht hf)

noncomputable def offers : OfferAccess x (fun i => (m i).model) where
  sites := h.sites
  cls := h.sites.classCode h.labels
  inj := h.sites.classCode_inj h.labels
  price := by
    intro Y y arg k S T hx hk hs ht
    exact (h.pull arg hx).signedStep (k := k) (S := S) (T := T) hk hs ht

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalFinalCan
section
/-!
# Checking the required final bits
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand
variable {X : Type} {x : X → Word} {I V : X → Type}
    {m : ∀ i, Input (I i) (V i)}
    (h : LocalAccess x m) {b : ∀ i, HeldData (I i) (V i)}
    {j : ∀ i, I i} {W : ∀ i, Finset (V i)}

theorem checkAnchor (hb : DataRead h.sites h.labels b)
    (hj : Can x (fun i => h.labels.code i (j i)))
    (hw : Can x (fun i => h.sites.subsetCode i (W i))) :
    Decides x (fun i => (b i).anchor (m i).corner (W i) (j i)) := by
  have ha := hb.boundary.call id j (Can.refl _) hj
  have hl := hb.low.call id j (Can.refl _) hj
  have hc := h.corner.call id j (Can.refl _) hj
  have ht := hb.bit.call id j (Can.refl _) hj
  have hu := ha.trueBit.imp (h.sites.subset hl hw)
  have hv := ha.falseBit.imp ((h.sites.member hw hc).iff ht.trueBit)
  apply (hu.and hv).congr
  intro i
  cases hh : (b i).onBoundary (j i) <;> simp [HeldData.anchor,hh]

theorem checkChanges (hb : DataRead h.sites h.labels b)
    (hj : Can x (fun i => h.labels.code i (j i)))
    (hw : Can x (fun i => h.sites.subsetCode i (W i))) :
    Decides x (fun i => ∀ k ∈ (m i).ord, (m i).d k ⊆ (m i).d (j i) →
      (b i).changes (m i).d (W i) k) := by
  let l := fun i => (m i).ord
  let e := h.labels.code
  let arg := fun u : Entry l => u.arg
  have hx := Can.outer x e l
  have hk := Can.item x e l
  let d := h.sites.pull arg hx
  have hd : Can (entryWord x e l) (fun u => d.subsetCode u ((m u.arg).d u.val)) :=
    h.support.call arg Entry.val hx hk
  have hm : Can (entryWord x e l) (fun u => d.subsetCode u ((b u.arg).marks u.val)) :=
    hb.marks.call arg Entry.val hx hk
  have ha := hb.boundary.call arg Entry.val hx hk
  have hs := d.subset (T := fun u : Entry l => (m u.arg).d (j u.arg)) hd
    ((h.support.call id j (Can.refl _) hj).inEntry e l)
  have ht := d.splitBits (S := fun u : Entry l => W u.arg) hd (hw.inEntry e l)
  exact Decides.forall_mem h.ordinary (fun i k => (m i).d k ⊆ (m i).d (j i) →
    (b i).changes (m i).d (W i) k)
    (hs.imp (ht.iff (ha.trueBit.iff (d.splitBits hd hm)).neg))

theorem checkFinal (hb : DataRead h.sites h.labels b)
    (hw : Can x (fun i => h.sites.subsetCode i (W i))) :
    Decides x (fun i => (b i).Final (m i).d (m i).ord (m i).corner (W i)) := by
  let e := h.labels
  let g := h.pull Sigma.fst e.outer
  have hc := hb.pull Sigma.fst e.outer
  have ha := hb.boundary.call Sigma.fst Sigma.snd e.outer e.var
  have h₃ := hb.three.call Sigma.fst Sigma.snd e.outer e.var
  have hf := hb.flag.call Sigma.fst Sigma.snd e.outer e.var
  have hl := hb.last.call Sigma.fst Sigma.snd e.outer e.var
  have hm := hb.marks.call Sigma.fst Sigma.snd e.outer e.var
  have hs := ha.trueBit.or (h₃.trueBit.or hf.trueBit)
  have ht := hf.falseBit.and (ha.trueBit.or (h₃.trueBit.and hl.trueBit))
  have hd := g.sites.disjoint (S := fun u : Σ i, I i => (b u.1).marks u.2)
    (T := fun u : Σ i, I i => W u.1) hm (e.lift hw)
  have hu := g.checkAnchor (j := Sigma.snd) (W := fun u => W u.1) hc e.var (e.lift hw)
  have he := g.checkChanges (j := Sigma.snd) (W := fun u => W u.1) hc e.var (e.lift hw)
  have h₁ := e.all (fun i j => ¬ (b i).special j → Disjoint ((b i).marks j) (W i))
    (hs.neg.imp hd)
  have h₂ := e.all (fun i j => (b i).test j → (b i).anchor (m i).corner (W i) j)
    (ht.imp hu)
  have h₄ := e.all (fun i j => (b i).test j → ∀ k ∈ (m i).ord,
    (m i).d k ⊆ (m i).d j → (b i).changes (m i).d (W i) k) (ht.imp he)
  exact (h₁.and (h₂.and h₄)).congr (fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.unmarked,h.anchored,h.edges⟩⟩)

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalAdmit
section
/-!
# Verifying the local offer including the terminal and seed tests
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local Planar.Demand Movement Finset
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {k : ∀ i, Class (I i) (V i)} {W : ∀ i, Finset (V i)}
    {t : ∀ i, List (Step (V i))} {l : ∀ i, List (Finset (V i))}

omit [∀ i, Fintype (I i)] in
theorem checkHeld (hb : DataRead h.sites h.labels (fun i => (k i).data))
    (hw : Can x (fun i => h.sites.subsetCode i (W i)))
    (ht : Can x (fun i => pack (h.sites.stepCode i) (t i))) :
    Decides x (fun i => (k i).heldTests (m i).d (m i).ord (m i).corner (W i) (t i)) := by
  let e := h.sites.stepCode
  let arg := fun u : Entry t => u.arg
  have hx := Can.outer x e t
  have he := Can.item x e t
  unfold e Domain.stepCode prodCode at he
  let g := h.pull arg hx
  have hc := hb.pull arg hx
  have hl := g.sites.member (S := fun u : Entry t => u.val.1) he.fst hc.seed
  have hr := g.sites.member (S := fun u : Entry t => u.val.2) he.snd hc.seed
  have hd := g.sites.diff (S := fun u : Entry t => u.val.2)
    (T := fun u : Entry t => u.val.1) he.snd he.fst
  have hn := g.trialLength hc.marks hd
  refine (h.sites.member hw hb.seed).and ((h.checkFinal hb hw).and ?_)
  exact Decides.forall_mem ht (fun i a => (k i).data.seed ∉ a.1 ∧
    ((k i).data.seed ∈ a.2 → Colors.trialLength (m i).d (m i).ord
      (k i).data.labels (a.2 \ a.1) = (k i).data.visible))
    (hl.neg.and (hr.imp (hn.wideEq hc.visible)))

omit [∀ i, Fintype (V i)] in
theorem checkPath (k : ∀ i, Class (I i) (V i)) (l : ∀ i, List (Finset (V i)))
    (ht : Can x (fun i => pack (h.sites.stepCode i) (path (l i)))) :
    Decides x (fun i => ((k i).model (m i).d (m i).w (m i).permit).Passage ∅
      (read ∅ (l i)).1 (path (l i))) := by
  let t := fun i => path (l i)
  let e := h.sites.stepCode
  let arg := fun u : Entry t => u.arg
  have hx := Can.outer x e t
  have he := Can.item x e t
  unfold e Domain.stepCode prodCode at he
  let g := h.pull arg hx
  have hl : Can (entryWord x e t) (fun u => g.sites.subsetCode u u.val.1) := he.fst
  have hr : Can (entryWord x e t) (fun u => g.sites.subsetCode u u.val.2) := he.snd
  have hs := (g.sites.subset hl hr).and (g.sites.subset hr hl).neg
  have hp := g.permitted (g.sites.diff hr hl)
  let M := fun i => (k i).model (m i).d (m i).w (m i).permit
  have hu := Decides.forall_mem ht (fun i a => Movement.legal (M i) a) (hs.and hp)
  exact hu.congr (fun i => (Movement.read_iff (M i) ∅ (l i)).symm)

theorem checkAdmit (hk : Can x (fun i => h.sites.classCode h.labels i (k i)))
    (hl : Can x (fun i => h.sites.orderCode i (l i))) :
    Decides x (fun i => (k i).Admit (m i).d (m i).w (m i).permit (m i).available
      (m i).ord (m i).corner (l i)) := by
  obtain ⟨_,hf,hb⟩ := h.sites.class_read h.labels hk
  have hr := h.sites.readMovements h.sites.emptySet hl
  unfold Domain.traceCode prodCode at hr
  have ht : Can x (fun i => pack (h.sites.stepCode i) (path (l i))) := hr.snd
  have hs := h.sites.subset hr.fst h.available
  have hp := h.checkPath k l ht
  have hn := (h.step hk hr.fst hr.fst).refLt (Can.const _ (refCode 0))
  have hg := hf.falseBit.imp (h.checkHeld (k := k) hb hr.fst ht)
  exact (hs.and (hp.and (hn.and hg))).congr (fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.sites,h.path_ok,h.negative,h.final⟩⟩)

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalCompute
section
/-!
# Uniform implementation of a full class filtering round
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local
open scoped Classical
variable {X : Type} {x : X → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, Fintype (I i)]
    {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {o : ∀ i, List (CandidateOffer (I i) (V i))}

theorem eligible (ho : Can x (fun i => pack (h.sites.candidateCode h.labels i) (o i))) :
    Can x (fun i => pack (h.sites.candidateCode h.labels i) ((m i).eligible (o i))) := by
  let e := h.sites.candidateCode h.labels
  let g := h.pull (fun u : Entry o => u.arg) (Can.outer x e o)
  have he := Can.item x e o
  unfold e Domain.candidateCode prodCode at he
  have ha := g.checkAdmit (k := fun u : Entry o => u.val.1) (l := fun u : Entry o => u.val.2)
    he.fst he.snd
  exact ho.filterList (fun i u => decide ((m i).accepts u)) ha.decide

variable [∀ i, DecidableEq (I i)] {Q : ∀ i, List (Kit (I i) (V i))}
    {Z : ∀ i, List (Finset (I i))} {T : ∀ i, List (Proposal (V i) (I i))}

theorem compute (ht : Can x (fun i => pack (h.sites.proposalCode h.labels i) (T i)))
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i)))
    (hz : Can x (fun i => pack (h.labels.subsetCode i) (Z i))) :
    Can x (fun i => h.sites.prefixCode i ((m i).compute (Q i) (Z i) (T i))) :=
  h.offers.retained (o := fun i => (m i).eligible ((m i).submit (Q i) (Z i) (T i)))
    (h.eligible (h.submit ht hq hz))

omit [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (V i)] in
theorem size {k : X → ℕ} (hk : Can x (fun i => unary (k i)))
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i))) :
    Can x (fun i => unary ((m i).size (Q i) (k i))) := by
  have two := Can.const x (unary 2)
  have hc := (h.ordinary.listLength.unary_mul two).plus 1
  have ha := hk.unary_mul ((h.listing.listLength.unary_add (hq.listLength.unary_mul hc)).unary_mul two)
  have hs := h.sites.count.plus 1
  exact (ha.unary_mul (hs.unary_mul (two.unary_mul hs))).plus 1

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalControl
section
/-!
# Round interface for the crossing-table driver

The common guesses are computed once. A later round need only supply
its list of screened proposals and the corresponding recovery proof.
-/

namespace Planar.Stack.LocalAccess
open Planar.Sweep Planar.Sweep.Local
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {I V : X → Type}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {m : ∀ i, Input (I i) (V i)} (h : LocalAccess x m)
    {Q : ∀ i, List (Kit (I i) (V i))} {Z : ∀ i, List (Finset (I i))}
    {k : X → ℕ} {asks : ∀ i, Table.Requests (V i)}

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (V i)] in
theorem size_bound (hk : ∃ p : Bound, ∀ i, k i ≤ p (x i).length)
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i))) :
    ∃ p : Bound, ∀ i, (m i).size (Q i) (k i) ≤ p (x i).length := by
  obtain ⟨p,hp⟩ := hk
  obtain ⟨r,hr⟩ := (h.size (Can.timer p x) hq).unary_bound
  refine ⟨r,fun i => le_trans ?_ (hr i)⟩
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hp i)))

theorem round (hm : ∀ i, (m i).Valid)
    (hq : Can x (fun i => pack (h.sites.kitCode h.labels i) (Q i)))
    (hz : Can x (fun i => pack (h.labels.subsetCode i) (Z i)))
    (arg : Y → X) (B : ∀ j, Table.Entries (V (arg j)))
    (hx : Can y (fun j => x (arg j)))
    {T : ∀ j, List (Proposal (V (arg j)) (I (arg j)))}
    (ht : Can y (fun j => pack (h.sites.proposalCode h.labels (arg j)) (T j)))
    (hs : ∀ j, Input.Screened (T j) (k (arg j)))
    (hr : ∀ j n t p, asks (arg j) n t p → Table.Before (asks (arg j)) n t (B j) →
      (m (arg j)).Recovered (Q (arg j)) (Z (arg j)) (T j) p) :
    Produces y (fun j => h.sites.prefixCode (arg j))
      (fun j => Table.Round ((m (arg j)).size (Q (arg j)) (k (arg j)))
        (asks (arg j)) (B j)) :=
  ⟨_,(h.pull arg hx).compute (Q := fun j => Q (arg j)) (Z := fun j => Z (arg j)) (T := T)
    ht (hx.trans (hq.reindex arg)) (hx.trans (hz.reindex arg)),
    fun j => (hm (arg j)).round (hs j) (hr j)⟩

end Planar.Stack.LocalAccess
end

-- Planar.TreeLocalSupplied
section
/-!
# Common lists needed by the semantic crossing driver
-/

namespace Planar.Sweep.Local.Input

open Short
variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι]

structure Supplied (m : Input ι α) (Q : List (Kit ι α)) (Z : List (Finset ι))
    (r K : ℕ) (masks : Finset α → Prop) (z Λ : ℤ) (P : Finset α) : Prop where
  kits : ∀ c : Colors α, (cells m.edges c.U c.J).card ≤ r →
    Group r K m.edges m.demands masks z P c.G c.U → m.KitsFor Q c Λ
  privateList : ∀ c : Colors α, Exact r K m.edges m.demands m.d m.w masks z P c.G c.T →
    m.ContactsFor Z c

end Planar.Sweep.Local.Input
end

-- Planar.MachineResidual
section
/-!
# Unassigned pure demands

A pure charged face has a transition of the target mask on its rim.
Hence disjoint trails receive disjoint sets of demands even when the
trails share endpoints. Every ordinary pure demand is assigned.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}
variable {L : List (Finset E)}

theorem pure_edge (h : Disjoint X Y) (hp : Pure X Y {P.tail a,P.head a}) :
    a ∈ contact P X Y := by
  obtain ⟨_,⟨u,hu⟩,v,hv⟩ := hp
  obtain ⟨hu,hx⟩ := mem_inter.mp hu
  obtain ⟨hv,hy⟩ := mem_inter.mp hv
  rw [mem_contact h]
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact False.elim (disjoint_left.mp h hx hy)
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hy,hx⟩
  · exact False.elim (disjoint_left.mp h hx hy)

theorem pure_cross (h : Disjoint X Y) (hp : Part P (star j) (rim j))
    (hh : Pure X Y (star j)) : (P.border Y ∩ rim j).Nonempty := by
  by_contra hn
  have he : Level (star j) (Arcs.bit Y) := by
    apply hp.even
    intro e he
    have hh := out_border.mp (show e ∉ P.border Y from fun hb => hn ⟨e,mem_inter.mpr ⟨hb,he⟩⟩)
    simp [Arcs.bit,hh]
  obtain ⟨_,⟨u,hu⟩,v,hv⟩ := hh
  obtain ⟨hu,hx⟩ := mem_inter.mp hu
  obtain ⟨hv,hy⟩ := mem_inter.mp hv
  have hm := he u hu v hv
  simp [Arcs.bit,hy,disjoint_left.mp h hx] at hm

theorem assigned_disjoint (h : Disjoint X Y) (hp : ∀ j, Part P (star j) (rim j))
    (hd : Disjoint S T) :
    Disjoint (assigned P X Y S star rim) (assigned P X Y T star rim) := by
  apply disjoint_left.mpr
  rintro (a|j) hs ht
  · exact disjoint_left.mp hd (mem_edge.mp hs) (mem_edge.mp ht)
  · obtain ⟨hh,h₁⟩ := mem_face.mp hs
    obtain ⟨a,ha⟩ := pure_cross h (hp j) hh
    exact disjoint_left.mp hd (h₁ ha) ((mem_face.mp ht).2 ha)

noncomputable def remaining (P : Arcs E V) (X Y : Finset V)
    (star : I → Finset V) (rim : I → Finset E) (L : List (Finset E)) : Finset (E ⊕ I) :=
  univ.filter (fun i => Pure X Y (support (ends P) star i) ∧
    ∀ T ∈ L, i ∉ assigned P X Y T star rim)

theorem mem_remaining {i : E ⊕ I} :
    i ∈ remaining P X Y star rim L ↔ Pure X Y (support (ends P) star i) ∧
      ∀ T ∈ L, i ∉ assigned P X Y T star rim := by simp [remaining]

theorem remaining_flow (h : Disjoint X Y) (hl : Tree.Medial.joinMasks L = contact P X Y) :
    flow P (labels Y (remaining P X Y star rim L)) = 0 := by
  funext a
  have he : Sum.inl a ∉ remaining P X Y star rim L := by
    intro hh
    obtain ⟨hu,hn⟩ := mem_remaining.mp hh
    obtain ⟨T,ht,ha⟩ := Tree.Medial.mem_joinMasks.mp (hl.symm ▸ pure_edge h hu)
    exact hn T ht (mem_edge.mpr ha)
  rw [flow,labels,if_neg he]
  simp [gradient]

noncomputable def leftover (P : Arcs E V) (X Y : Finset V)
    (star : I → Finset V) (rim : I → Finset E) (owner : E → I) (L : List (Finset E))
    (a : E) := if Sum.inr (owner a) ∈ remaining P X Y star rim L then P.cut Y a else 0

theorem leftover_range (P : Arcs E V) (X Y : Finset V)
    (star : I → Finset V) (rim : I → Finset E) (owner : E → I) (L : List (Finset E))
    (a : E) : -1 ≤ leftover P X Y star rim owner L a ∧ leftover P X Y star rim owner L a ≤ 1 := by
  have hh := P.cut_abs Y a
  unfold leftover
  split_ifs at * <;> omega

theorem remaining_discrepancy (h : Disjoint X Y) (hr : Rims P D star rim owner)
    (hl : Tree.Medial.joinMasks L = contact P X Y) :
    Discrepancy P rim (labels Y (remaining P X Y star rim L))
      (fun _ => leftover P X Y star rim owner L) := by
  intro j a ha
  dsimp only
  rw [remaining_flow h hl,Pi.zero_apply,zero_add,leftover,(hr.charged j a).mp ha,labels]
  split
  · rfl
  · simp [gradient]

end Planar.Sweep.Short
end

-- Planar.MachineHidden
section
/-!
# The hidden demands as a disjoint partition
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}
variable {L : List (Finset E)}
open Local

theorem pure_hidden {c : Colors V} {S : Finset V} :
    Pure c.G c.U S ↔ c.hidden S := by
  constructor
  · rintro ⟨hs,⟨a,ha⟩,b,hb⟩
    obtain ⟨ha,hg⟩ := mem_inter.mp ha
    obtain ⟨hb,hu⟩ := mem_inter.mp hb
    have hj : Disjoint c.G c.J := (disjoint_union_right.mp c.jo).1.symm
    exact ⟨fun h => disjoint_left.mp h hb hu,
      (disjoint_union_left.mpr ⟨hj,c.uj⟩).mono_left hs,
      fun h => disjoint_left.mp h ha hg,(disjoint_union_left.mpr ⟨c.gt,c.ut⟩).mono_left hs⟩
  intro h
  obtain ⟨a,ha,hg⟩ := not_disjoint_iff.mp h.2.2.1
  obtain ⟨b,hb,hu⟩ := not_disjoint_iff.mp h.1
  exact ⟨by rw [union_comm]; exact Colors.hidden_cover h,
    ⟨a,mem_inter.mpr ⟨ha,hg⟩⟩,⟨b,mem_inter.mpr ⟨hb,hu⟩⟩⟩

theorem exclusive (h : Disjoint X Y) (hp : ∀ j, Part P (star j) (rim j))
    (hl : L.Pairwise Disjoint) (k l : Fin L.length) (i : E ⊕ I)
    (hk : i ∈ assigned P X Y (L.get k) star rim)
    (hm : i ∈ assigned P X Y (L.get l) star rim) : k = l := by
  by_contra hn
  have hd : Disjoint (L.get k) (L.get l) := by
    rcases lt_or_gt_of_ne hn with hh|hh
    · exact List.pairwise_iff_get.mp hl k l hh
    · exact (List.pairwise_iff_get.mp hl l k hh).symm
  exact disjoint_left.mp (assigned_disjoint h hp hd) hk hm

theorem remaining_iff (c : Colors V) (i : E ⊕ I) :
    i ∈ remaining P c.G c.U star rim L ↔
      c.hidden (support (ends P) star i) ∧
        ∀ k, i ∉ assigned P c.G c.U (L.get k) star rim := by
  rw [mem_remaining,pure_hidden]
  refine and_congr_right (fun _ => ⟨fun h k => h _ (List.get_mem _ _),?_⟩)
  intro h T ht
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ht
  exact h k

end Planar.Sweep.Short
end

-- Planar.MachineDisplaced
section
/-!
# Summing short-path answers up to demand constants
-/

namespace Planar.Sweep.Local
open Finset Demand Incidence
open scoped Classical
variable {α ι κ : Type} [DecidableEq α] [Fintype ι] [Fintype κ]
    {U : Finset α} {v : α} {d : ι → Finset α} {w : ι → Refined}
    {R : κ → ι → Prop} {A : κ → Finset α}
    {c : Colors α} {ord : List ι}

theorem Corrections.unsplit (h : Corrections c d w ord v R A)
    {p : ι → Prop} (hp : ∀ i, p i ↔ c.hidden (d i) ∧ ∀ k, ¬ R k i) :
    labels c.U p + ∑ k, labels c.U (R k) = c.alpha d := by
  rw [alpha_labels]
  funext i
  rw [Pi.add_apply,Finset.sum_apply]
  by_cases hh : ∃ k, R k i
  · obtain ⟨k,hk⟩ := hh
    have hn : ¬ p i := fun hi => (hp i).mp hi |>.2 k hk
    rw [sum_eq_single k]
    · simp [labels,hn,hk,h.active k i hk]
    · intro l _ hl
      have hh : ¬ R l i := fun hi => hl (h.exclusive l k i hi hk)
      simp [labels,hh]
    · simp
  push Not at hh
  have he : p i ↔ c.hidden (d i) := (hp i).trans (and_iff_left hh)
  simp [labels,hh,he]

theorem Corrections.sum_shift [Fintype α] [DecidableEq κ]
    (h : Corrections c d w ord v R A) (hw : ∀ i, 0 ≤ w i) (hd : Detects d w) :
    ∑ k, (lift (ind (A k)) : ι → α → ℤ) = lift (ind (joined A univ)) := by
  funext i x
  rw [Finset.sum_apply,Finset.sum_apply]
  by_cases hx : x ∈ joined A univ
  · obtain ⟨k,_,hk⟩ := mem_joined.mp hx
    rw [sum_eq_single k]
    · simp [lift,ind,bit,hk,hx]
    · intro l _ hl
      have hh := disjoint_right.mp (h.disjoint hw hd l k hl) hk
      simp [lift,ind,bit,hh]
    · simp
  have hh (k : κ) : x ∉ A k := fun he => hx (mem_joined.mpr ⟨k,mem_univ _,he⟩)
  simp [lift,ind,bit,hh,hx]

theorem Corrections.sum_equiv [Fintype α] [DecidableEq κ]
    (h : Corrections c d w ord v R A) (hw : ∀ i, 0 ≤ w i) (hd : Detects d w)
    {p : ι → Prop} (hp : ∀ i, p i ↔ c.hidden (d i) ∧ ∀ k, ¬ R k i)
    {a : ι → α → ℤ} {b : κ → ι → α → ℤ}
    (ha : Equivalent d a (labels c.U p))
    (hb : ∀ k, Equivalent d (b k) (labels c.U (R k) + lift (ind (A k)))) :
    Equivalent d (a + ∑ k, b k) (c.alpha d + lift (ind (joined A univ))) := by
  rw [← h.unsplit hp,← h.sum_shift hw hd,add_assoc,← sum_add_distrib]
  intro i x hx y hy
  have hh := ha i x hx y hy
  have he := sum_congr (s₁ := univ) rfl (fun k _ => hb k i x hx y hy)
  simp only [Pi.add_apply,Finset.sum_apply,sum_sub_distrib] at he ⊢
  omega

end Planar.Sweep.Local
end

-- Planar.MachinePlaneCorrection
section
/-!
# The seed-protected corrections of a hidden contact
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess
open Sweep.Short Finset
variable {i : X} {A H : Finset (Edge (G i))} {T : Finset (G i).Dart} {r m : ℕ}
variable {L : List (Finset (G i).Dart)} {c : Sweep.Local.Colors (Edge (G i))}
    {v : Edge (G i)} {l : List (Labels (G := G) i)}

noncomputable def assignedAt (i : X) (c : Sweep.Local.Colors (Edge (G i)))
    (L : List (Finset (G i).Dart)) (k : Fin L.length) (j : PlaneCase.DemandIndex (G := G) i) :=
  j ∈ u.pieceLabels i c.G c.U (L.get k)

variable {u : PlaneCall x G K W}

theorem correct_chunk (hl : u.HasRecords i r l) (v : Edge (G i))
    (h : u.ShortGroup i r A H) (ht : u.Chunk i r A H T) :
    ∃ (z : Labels (G := G) i) (J : Finset (Edge (G i))), z ∈ l ∧ J ⊆ A ∧ v ∉ J ∧
      Sweep.cutSize (u.plane.data.edges i) J ≤ lowLimit (K i) ∧
      (∃ P, Sweep.Incidence.Minimum (u.plane.supports i) (u.plane.costs i)
        (Sweep.Local.labels H (fun j => j ∈ u.pieceLabels i A H T)) P (Sweep.Incidence.ind J)) ∧
      Sweep.Incidence.Equivalent (u.plane.supports i) z
        (Sweep.Local.labels H (fun j => j ∈ u.pieceLabels i A H T) +
          Sweep.Incidence.lift (Sweep.Incidence.ind J)) ∧
      Sweep.Incidence.length (u.plane.ordinals i) (u.plane.supports i) z ≤
        Sweep.Incidence.length (u.plane.ordinals i) (u.plane.supports i)
          (Sweep.Local.labels H (fun j => j ∈ u.pieceLabels i A H T)) := by
  obtain ⟨s,t,g,hε⟩ := ht.ends
  obtain ⟨Q,hQ,z,hz,he⟩ := u.recorded hl v h.free h.disjoint ht.subset ht.short g hε
  have hc := confined (u := u) h.minimal
    (P := u.shore i ∪ Q ∪ {v}) (subset_union_left.trans subset_union_left)
    (subset_union_right.trans subset_union_left) hQ
  obtain ⟨J,hJ,hv,hmin,he',hh,hsize⟩ := Sweep.Incidence.Answer.confined
    (L := u.pieceLabels i A H T) (T := H) he (u.plane.priced i)
    ⟨v,mem_union_right _ (mem_singleton_self v)⟩
    h.disjoint (u.piece_pure h.disjoint ht.subset) hc (u.piece_cost ht.subset ht.short)
  refine ⟨z,J,hz,hJ,fun hm => disjoint_left.mp hv hm (mem_union_right _ (mem_singleton_self v)),
    ?_,⟨_,hmin⟩,he',hh⟩
  have hc' := u.piece_cost ht.subset ht.short
  rw [Sweep.Incidence.labels_vector] at hsize
  unfold Sweep.Short.labels at hc'
  unfold lowLimit
  omega

theorem correct_all (hl : u.HasRecords i r l) (v : Edge (G i))
    (h : u.ShortGroup i r c.G c.U) (ht : ∀ T ∈ L, u.Chunk i r c.G c.U T)
    (hp : L.Pairwise Disjoint) :
    ∃ (z : Fin L.length → Labels (G := G) i) (J : Fin L.length → Finset (Edge (G i))),
      (∀ k, z k ∈ l) ∧ (∀ k, Sweep.cutSize (u.plane.data.edges i) (J k) ≤ lowLimit (K i)) ∧
      Sweep.Local.Corrections c (u.plane.supports i) (u.plane.costs i)
        (u.plane.ordinals i) v (u.assignedAt i c L) J ∧
      ∀ k, Sweep.Incidence.Equivalent (u.plane.supports i) (z k)
        (Sweep.Local.labels c.U (u.assignedAt i c L k) + Sweep.Incidence.lift (Sweep.Incidence.ind (J k))) := by
  choose z J hz hJ hv hsize hmin he hh using fun k : Fin L.length =>
    correct_chunk hl v h (ht (L.get k) (List.get_mem _ _))
  refine ⟨z,J,hz,hsize,⟨?_,?_,hJ,hv,hmin,?_⟩,he⟩
  · intro k j hj
    exact pure_hidden.mp (u.piece_pure h.disjoint (ht _ (List.get_mem L k)).subset j hj)
  · exact exclusive h.disjoint (u.plane.survey.part i) hp
  · intro k
    exact ((he k).length_eq (u.plane.ordinals i)).symm.le.trans (hh k)

end Planar.Stack.PlaneCall
end

-- Planar.MachineResidualBound
section
/-!
# The cost of the unassigned pure face labels

Every nonzero change of a residual label is the negative of a
nonzero discrepancy on the unique trail carrying that dart.
-/

namespace Planar.Sweep.Short
open Finset Tree.Radial Tree.Radial.Arcs
variable {V E R : Type} [DecidableEq V] [DecidableEq E] [DecidableEq R]
    [Fintype V] [Fintype E] [Fintype R]
    {P : Arcs E V} {D : Arcs E R} {X Y : Finset V}
    {c : E → ℤ} {F H S T : Finset E} {r b : ℕ} {a : E} {x y : R}

open Stack.Integrate Incidence Incidence.Indexed
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {star : I → Finset V} {rim : I → Finset E}
    {owner : E → I} {j : I} {z : R}
variable {L : List (Finset E)}

theorem leftover_supported (h : Disjoint X Y) (hr : Rims P D star rim owner)
    (hl : Tree.Medial.joinMasks L = contact P X Y)
    (ha : leftover P X Y star rim owner L a ≠ 0) :
    ∃ T ∈ L, residue P X Y T star rim owner a ≠ 0 := by
  let j := owner a
  have hh : Sum.inr j ∈ remaining P X Y star rim L := by
    by_contra hn
    exact ha (if_neg hn)
  have hc : P.cut Y a ≠ 0 := by
    rwa [leftover,if_pos hh] at ha
  have hm := (hr.charged j a).mpr rfl
  obtain ⟨hl',hn⟩ := mem_remaining.mp hh
  have ht := (hr.part j).inside a hm
  have he : a ∈ contact P X Y := by
    have hu := mem_union.mp (hl'.1 ht.1)
    have hv := mem_union.mp (hl'.1 ht.2)
    have hx : ¬ (P.tail a ∈ Y ↔ P.head a ∈ Y) :=
      mem_border.mp (by_contra (fun he => hc (cut_zero he)))
    rw [mem_contact h]
    tauto
  obtain ⟨T,ht,he⟩ := Tree.Medial.mem_joinMasks.mp (hl.symm ▸ he)
  refine ⟨T,ht,?_⟩
  have hu := mt mem_face.mpr (hn T ht)
  rw [residue,if_neg hu,flux,if_pos he]
  exact neg_ne_zero.mpr hc

def nonzero (w : E → ℤ) := univ.filter (fun a => w a ≠ 0)

theorem sparse_residue (g : Trail D (P.cut Y) T x y)
    (hd : regular D) (hs : T ⊆ contact P X Y) (hxy : Disjoint X Y)
    (hr : Rims P D star rim owner) {k : ℕ}
    (hk : (∑ z, extras D (boundary P X Y) z) + 4 ≤ k) :
    (nonzero (residue P X Y T star rim owner)).card ≤ k := by
  apply le_trans _ ((stops_bound D (boundary P X Y) x y).trans hk)
  exact card_le_card (fun _ ha => g.at_stop hd hs hxy hr (mem_filter.mp ha).2)

theorem leftover_bound (h : Disjoint X Y) (hr : Rims P D star rim owner)
    (hl : Tree.Medial.joinMasks L = contact P X Y)
    (hk : ∀ T ∈ L, (nonzero (residue P X Y T star rim owner)).card ≤ r) :
    (nonzero (leftover P X Y star rim owner L)).card ≤ L.length * r := by
  let f := fun T => nonzero (residue P X Y T star rim owner)
  have hs : nonzero (leftover P X Y star rim owner L) ⊆ L.toFinset.biUnion f := by
    intro a ha
    obtain ⟨T,ht,he⟩ := leftover_supported h hr hl (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨T,List.mem_toFinset.mpr ht,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  apply (card_le_card hs).trans
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (s := L.toFinset) (g := fun _ => r)
    (fun T ht => hk T (List.mem_toFinset.mp ht)))
  simpa using Nat.mul_le_mul_right r L.toFinset_card_le

theorem leftover_small {seed extra : V} {k : ℕ}
    (hk : (nonzero (leftover P X Y star rim owner L)).card ≤ k) :
    (observe x y seed extra (leftover P X Y star rim owner L)).Small k := by
  have hh (i : ℤ) (hi : i ≠ 0) :
      (univ.filter (fun a => leftover P X Y star rim owner L a = i)).card ≤ k :=
    by
      apply le_trans _ hk
      apply card_le_card
      intro a ha
      apply mem_filter.mpr
      exact ⟨mem_univ _,fun ha' => hi ((mem_filter.mp ha).2.symm.trans ha')⟩
  exact ⟨hh 1 (by decide),hh (-1) (by decide)⟩

theorem leftover_eq {seed extra : V} :
    (observe x y seed extra (leftover P X Y star rim owner L)).discrepancy =
      fun _ : I => leftover P X Y star rim owner L := by
  funext j a
  let w := leftover P X Y star rim owner L a
  have hw : -1 ≤ w ∧ w ≤ 1 := leftover_range _ _ _ _ _ _ _ _
  simp only [Record.discrepancy,observe,mem_filter,mem_univ,true_and,Demand.bit]
  change (if w = 1 then 1 else 0) - (if w = -1 then 1 else 0) = w
  split_ifs <;> omega

end Planar.Sweep.Short
end

-- Planar.MachineResidueList
section
/-!
# Listing the uncorrected residual labels

Their ordinary values vanish and their facial differences are supported
at a bounded set of darts. They require a single integration on each
charged face and no minimization.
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

namespace Survey
variable (s : Survey x A B star rim)
open scoped Classical

def Completes (i : X) (q : Record (E i) (R i) (V i)) (w : E i ⊕ F i → V i → ℤ) :=
  ∀ v, flow (A i) v = 0 → Discrepancy (A i) (rim i) v q.discrepancy →
    Equivalent (support (ends (A i)) (star i)) w v

theorem residual {q : ∀ i, Record (E i) (R i) (V i)}
    (hq : Can x (fun i => s.recordCode i (q i))) :
    Produces x s.matrixCode (fun i => Completes (A := A) (rim := rim) (star := star) i (q i)) := by
  have hc : Uniform x s.darts.code (fun _ _ => zcode 0) := Can.const _ _
  obtain ⟨f,hf,ok⟩ := s.integrate (c := fun _ => 0) (δ := fun i => (q i).discrepancy) hc
    (s.discrepancy (q := q) hq)
  refine ⟨_,s.canVector (c := fun _ => 0) hc hf,?_⟩
  intro i v hv hd
  have hh : (A i).gradient 0 = 0 - flow (A i) v := by
    funext a
    simp [hv,Arcs.gradient]
  have he := vector_eq (star := star i) hh hd (ok i)
  have hz : (lift (0 : V i → ℤ) : E i ⊕ F i → V i → ℤ) = 0 := rfl
  rwa [hz,add_zero] at he

theorem residuals (k : ℕ) :
    Produces x (fun i => pack (s.matrixCode i)) (fun i l =>
      ∀ q : Record (E i) (R i) (V i), q.Small k →
        ∃ w ∈ l, Completes (A := A) (rim := rim) (star := star) i q w) := by
  obtain ⟨l,hl,ok⟩ := s.records k
  have hh : ∃ f : ∀ i, Record (E i) (R i) (V i) → E i ⊕ F i → V i → ℤ,
      Uniform x s.recordCode (fun i q => s.matrixCode i (f i q)) ∧
        ∀ i q, Completes (A := A) (rim := rim) (star := star) i q (f i q) := by
    apply Uniform.build s.recordCode s.matrixCode
      (Completes (A := A) (rim := rim) (star := star))
    intro Y y arg q hx hq
    exact (s.pull arg hx).residual (q := q) hq
  obtain ⟨f,hf,he⟩ := hh
  refine ⟨_,hf.map (b := s.matrixCode) (f := f) hl,?_⟩
  intro i q hq
  exact ⟨f i q,List.mem_map.mpr ⟨q,ok i q hq,rfl⟩,he i q⟩

end Survey
end Planar.Stack.Integrate
end

-- Planar.MachinePlaneResidue
section
/-!
# Listing the uncorrected part of every hidden contact
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Tree.Radial Integrate PlaneAccess
open Sweep.Short Finset
variable {i : X} {A H : Finset (Edge (G i))} {T : Finset (G i).Dart} {r m : ℕ}
variable {L : List (Finset (G i).Dart)} {c : Sweep.Local.Colors (Edge (G i))}
    {v : Edge (G i)} {l : List (Labels (G := G) i)}

noncomputable def rest (i : X) (A H : Finset (Edge (G i))) (L : List (Finset (G i).Dart)) :=
  remaining (ordinary (u.plane.rotation i)) A H
    (Incidence.ofEdges (G i) (u.plane.neighbor i)).star (u.plane.charged i) L

def Tails (i : X) (r : ℕ) (l : List (Labels (G := G) i)) :=
  ∀ q : u.Probe i, q.Small (pieces r 21 * errors r) →
    ∃ z ∈ l, ∀ w : Labels (G := G) i, flow (ordinary (u.plane.rotation i)) w = 0 →
      Discrepancy (ordinary (u.plane.rotation i)) (u.plane.charged i) w q.discrepancy →
      Sweep.Incidence.Equivalent (u.plane.supports i) z w

theorem tails (r : ℕ) :
    Produces x (fun i => pack (u.labelCode i)) (fun i => u.Tails i r) := by
  obtain ⟨l,hl,ok⟩ := u.plane.survey.residuals (pieces r 21 * errors r)
  refine ⟨l,hl,?_⟩
  intro i q hq
  rw [u.supports_eq]
  exact ok i q hq

variable {u : PlaneCall x G K W}

theorem tail_recovered (hl : u.Tails i r l) (h : u.ShortGroup i r A H)
    (hk : L.length ≤ pieces r 21) (ht : ∀ T ∈ L, u.Chunk i r A H T)
    (he : joinMasks L = contact (ordinary (u.plane.rotation i)) A H) :
    ∃ z ∈ l, Sweep.Incidence.Equivalent (u.plane.supports i) z (labels H (u.rest i A H L)) := by
  have hr := u.charged_rims i
  have hh := leftover_bound (r := errors r) h.disjoint hr he (by
    intro T hT
    obtain ⟨s,t,g,hε⟩ := (ht T hT).ends
    exact sparse_residue g (u.radial_regular i) (ht T hT).subset h.disjoint hr hε)
  obtain ⟨s⟩ := u.plane.vertices_nonempty i
  obtain ⟨a⟩ := u.plane.sites_nonempty i
  have hm := leftover_small (x := s) (y := s) (seed := a) (extra := a)
    (hh.trans (Nat.mul_le_mul_right _ hk))
  obtain ⟨z,hz,hz'⟩ := hl _ hm
  refine ⟨z,hz,hz' _ ?_ ?_⟩
  · exact remaining_flow h.disjoint he
  · rw [leftover_eq]
    exact remaining_discrepancy h.disjoint hr he

end Planar.Stack.PlaneCall
end

-- Planar.MachineMatrixSums
section
/-!
# Bounded sums of label matrices
-/

namespace Planar.Stack.Domain

variable {X Y : Type} {x : X → Word} {y : Y → Word} {V A : X → Type}
    (d : Domain x V) (e : Domain x A)
    {v w : ∀ i, A i → V i → ℤ}
    {l p : ∀ i, List (A i → V i → ℤ)}

theorem addMatrix (hv : Can x (fun i => d.matrixCode e i (v i)))
    (hw : Can x (fun i => d.matrixCode e i (w i))) :
    Can x (fun i => d.matrixCode e i (v i + w i)) := by
  apply d.matrix e
  apply Uniform₂.of_call
  intro Y y arg j a hx hj ha
  exact ((d.matrixAt e hv).call arg j a hx hj ha).zadd
    ((d.matrixAt e hw).call arg j a hx hj ha)

theorem sums (hp : Can x (fun i => pack (d.matrixCode e i) (p i)))
    (hl : Can x (fun i => pack (d.matrixCode e i) (l i))) (k : ℕ) :
    ∃ B : ∀ i, List (A i → V i → ℤ), Can x (fun i => pack (d.matrixCode e i) (B i)) ∧
      ∀ i a, a ∈ p i → ∀ n ≤ k, ∀ z : Fin n → A i → V i → ℤ,
        (∀ j, z j ∈ l i) → a + ∑ j, z j ∈ B i := by
  induction k with
  | zero =>
    refine ⟨p,hp,?_⟩
    intro i a ha n hn z _
    have hh := Nat.eq_zero_of_le_zero hn
    subst n
    simpa using ha
  | succ k ih =>
    obtain ⟨B,hB,ok⟩ := ih
    let f := d.matrixCode e
    let src := fun i => B i ×ˢ l i
    let g := fun i (z : (A i → V i → ℤ) × (A i → V i → ℤ)) => z.1 + z.2
    have hh : Uniform x (fun i => prodCode (f i) (f i)) (fun i z => f i (g i z)) := by
      apply Uniform.of_call
      intro Y y arg z hx hz
      unfold prodCode at hz
      exact (d.pull arg hx).addMatrix (e.pull arg hx)
        (v := fun j => (z j).1) (w := fun j => (z j).2) hz.fst hz.snd
    have he := hh.map (b := f) (f := g) (hB.product hl)
    refine ⟨fun i => p i ++ (src i).map (g i),?_,?_⟩
    · exact (hp.append he).congr (fun _ => (Pack.append _ _ _).symm)
    intro i a ha n hn z hz
    cases n with
    | zero => simpa using List.mem_append_left ((src i).map (g i)) ha
    | succ n =>
      apply List.mem_append_right
      have ht := ok i a ha n (Nat.succ_le_succ_iff.mp hn) (fun j => z j.succ)
        (fun _ => hz _)
      refine List.mem_map.mpr ⟨(_,z 0),List.mem_product.mpr ⟨ht,hz 0⟩,?_⟩
      simp only [g,Fin.sum_univ_succ]
      rw [add_assoc,add_comm _ (z 0)]

end Planar.Stack.Domain
end
