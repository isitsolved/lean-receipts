import PlanarTreewidth.Part31

/-!
# Pin candidates and the table round
-/

set_option linter.unusedSectionVars false

-- Planar.MachinePlaneScreen
section
/-!
# Filtering the physical list of indexed proposals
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

set_option maxHeartbeats 600000 in
theorem checks_of_involutive (hsame : h.sites = u.sites)
    (hi : ∀ i, Function.Involutive (τ i)) : h.Checks u := by
  apply Uniform₂.of_call
  intro Y y arg B S hx hb hs
  have ht := (h.pull arg hx).soundShape (u.pull arg hx)
    (congrArg (fun d => Domain.pull d arg hx) hsame) (s := S) (B := B) hs hb
    (fun j => hi (arg j)) (k := fun _ => cutBudget) (Can.const y _)
  exact ht.decide

end Planar.Stack.FilterAccess

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep.Medial Sweep.Filter
variable {A : ∀ i, Candidates (G := G) i}

set_option maxHeartbeats 800000 in
theorem screen (ha : Can x (fun i =>
    pack (u.localAccess.sites.proposalCode u.localAccess.labels i) (A i))) :
    ∃ (F : ∀ i, Tests (around (Rotation.reverse (G i)) * turn (u.plane.rotation i))
          (Edge (G i)) (PlaneCase.DemandIndex (G := G) i)) (seed : ∀ i, Edge (G i)),
      Can x (fun i => pack (u.localAccess.sites.proposalCode u.localAccess.labels i)
        (Sweep.Filter.screen (around (Rotation.reverse (G i))) (turn (u.plane.rotation i))
          (fun p => site p.1) (u.localInput i) (seed i) (F i)
          (PlaneCase.originals (G := G) i) (scaleAt K n i) (A i))) ∧
      ∀ i, Supplies (around (Rotation.reverse (G i))) (turn (u.plane.rotation i))
        (fun p => site p.1) (u.localInput i).d (F i) := by
  let seed := fun i => Classical.choice (u.plane.sites_nonempty i)
  have hc := u.filterAccess.checks_of_involutive u.localAccess rfl (fun i => turn_inv _)
  exact ⟨u.filterAccess.tests (m := u.localInput), seed,
    u.filterAccess.screenCan u.localAccess rfl hc
      (fac := PlaneCase.originals (G := G)) (n := scaleAt K n) u.guesses seed ha,
    u.filterAccess.supplies (m := u.localInput)⟩

end Planar.Stack.PlaneCall
end

-- Planar.TreeLocalTrialSafe
section
/-!
# A common price pivot and slit barriers for either read
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

def Stage.Safe (a : Stage α) (m : Input ι α) (fac : List ι) (n : ℕ)
    (peak : Refined) (D : Finset α) :=
  let q := peak - (a.model m.demands m.edges m.permit).price a.c.P
  (∃ z, Guess.Exact z m.ord fac n q) ∧
  SlitBarriers a.c m.physical (Held.model m.demands m.edges m.permit a.c.U a.c.O) q D

theorem Stage.safe_read (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (hc : Conditions m.edges m.demands masks c m.sites K P)
    (hr : ReadSide m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      P m.sites s L N U O X e)
    (hb : ReadBase (marked m.edges m.demands masks c Pᶜ) β L N X Y D θ)
    (hy : Y ⊆ O) (hk : (marked m.edges m.demands masks c Pᶜ).key e < β)
    (hcall : Active m.edges m.demands masks c fs K P (child O U) (child O X)
      (childCap m.edges m.demands masks c P U O e))
    (hu : Run m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites (!s) U O X e S p r)
    (ht : θ ≤ (marked m.edges m.demands masks c Pᶜ).adjusted U O S)
    (ha : A ⊆ U) (hs : S = child O A) (hf : T ⊆ O)
    (he : a.c = readColors ha hr.disjoint hf) :
    a.Safe m fac n (m.physical.key e) D := by
  have ex := hm.expansion
  rw [hw] at ex
  have hz := actual_pivot ex hr hc.marking.charges hcall.ready.cheap (hr.position hu.portion)
  have hh := slit_barriers hr hb hy hk hu ht ha hs hf
  unfold Safe model Input.physical
  rw [hp,he,read_price a.full _ _ _ ha hr.disjoint hf hs]
  exact ⟨hz,hh⟩

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalAssembled
section
/-!
# An assembled source respects the order of its three portions
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table
variable {α ι : Type} [DecidableEq α] {M : Model α Refined}
    {a : Stage α} {P H R S : Finset α} {r : List (Step α)}
    {I J Q : Order α} {b : Boundary ι α} {peak : Refined}

theorem ordered_split (hp : M.Passage P H r)
    (hm : movements r = I ++ J) (hr : R ⊆ joinMasks I) (hs : S ⊆ joinMasks J) :
    Ordered r R S := by
  let p := r.take I.length
  let q := r.drop I.length
  have he : r = p ++ q := (List.take_append_drop ..).symm
  have hx : movements p = I := by
    simpa [p,movements] using congrArg (List.take I.length) hm
  have hy : movements q = J := by
    simpa [q,movements] using congrArg (List.drop I.length) hm
  rw [he] at hp ⊢
  obtain ⟨X,h₁,h₂⟩ := hp.split
  rw [← hx,join_movements h₁] at hr
  rw [← hy,join_movements h₂] at hs
  intro e hm' hh
  rcases List.mem_append.mp hm' with hm'|hm'
  · exact (hh (disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (hs h)).2 ((h₁.mem hm').2.2.1 h'))).elim
  · exact (hr.trans sdiff_subset).trans (h₂.mem hm').1

theorem ordered_assemble (hp : M.Passage P H r)
    (hm : (assemble I J Q b).1.active = movements r) :
    Ordered r (assemble I J Q b).1.R (assemble I J Q b).1.S := by
  apply ordered_split (I := I.reverse ++ J) (J := Q.dropLast) hp hm.symm _ Subset.rfl
  change joinMasks I ⊆ joinMasks (I.reverse ++ J)
  rw [← join_reverse I]
  intro x hx
  obtain ⟨X,hX,hh⟩ := mem_joinMasks.mp hx
  exact mem_joinMasks.mpr ⟨_,List.mem_append_left _ hX,hh⟩

lemma Stage.active_diff (a : Stage α) : a.H \ a.c.P = a.A := by
  rw [H,union_sdiff_distrib,sdiff_self,bot_eq_empty,empty_union,sdiff_eq_self_of_disjoint a.pa.symm]

theorem Stage.Base.free (hb : a.Base M peak r)
    (hf : ∀ X, M.permit X → X ⊆ P) : a.A ⊆ P := by
  rw [← a.active_diff,← join_movements hb.passage]
  intro x hx
  obtain ⟨X,hX,hh⟩ := mem_joinMasks.mp hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hX
  exact hf _ (hb.passage.mem he).2.2.2 hh

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialVerify
section
/-!
# Verifying one assembled proposal
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

theorem Stage.verify
    (hm : m.Valid) (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (hc : Conditions m.edges m.demands masks c m.sites K P)
    (hfit : (assemble I M Q b).1.Fits a.c m.d)
    (hout : (assemble I M Q b).1.S = a.S)
    (hcol : ColorBounds m.edges a.c)
    (hgroup : MinimalGroup m.edges m.demands masks c Pᶜ a.B)
    (hcount : (components m.edges a.terminal).card ≤ terminalBudget)
    (hcomp : Complete a.full m.demands m.edges (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s a.c.U a.c.O a.c.P a.Z N e (r ++ [(a.H,a.Z)]))
    (hmv : (assemble I M Q b).1.active = movements r)
    (hs : a.Safe m fac n (m.physical.key e) D) :
    ∃ z, Verified m fac n (assemble I M Q b).1 a z := by
  obtain ⟨⟨z,hz⟩,hb⟩ := hs
  rw [← hp] at hcomp
  have hr : (a.model m.demands m.edges m.permit).Passage a.c.P a.H r := by
    obtain ⟨_,hr,ht⟩ := hcomp.departure.passage.split
    cases ht
    exact hr
  have ho := ordered_assemble hr hmv
  rw [hfit.left,hout] at ho
  have ha := a.base hcomp hm.laws.hered ho
  have hf : a.A ⊆ Pᶜ := by
    apply ha.free
    intro X hh
    change m.permit X at hh
    rw [hp] at hh
    exact hh.free
  exact ⟨z,hfit,hout,hcol,connected_count hgroup.spans,hcount,
    Stage.packed_of_conditions hc hgroup hf,m.physical.key e,r,D,hmv,ha,hz,hb⟩

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialHeld
section
/-!
# Stage data for the true held read
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

def heldStage (co : Colors α) : Stage α where
  c := co
  full := false
  S := ∅
  B := co.G
  F := co.T
  sb := disjoint_empty_left _
  sf := disjoint_empty_left _
  bf := co.gt
  far := by rw [empty_union]; rfl
  held := fun _ => rfl

omit [Fintype α] in
lemma held_H (co : Colors α) : (heldStage co).H = co.beforeLast := by
  change co.P ∪ (co.L ∪ ∅) = co.P ∪ co.L
  rw [union_empty]

omit [Fintype α] in
lemma held_Z (co : Colors α) : (heldStage co).Z = co.afterLast := by
  rw [Stage.Z,held_H]
  rfl

theorem verify_held
    (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (h : TrackedCrossing m.edges m.demands masks c m.sites fs K P s β L N U H Y p q r e)
    (ht : TrackedRead m.edges m.demands masks c m.sites fs K P s β L N U H Y X Z D e θ)
    (hr : HeldRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s U Hᶜ Yᶜ X e θ S u)
    (ha : A ⊆ U) (hs : S = child Hᶜ A) :
    let co := readColors ha ht.held.disjoint (compl_subset_compl.mpr h.upper)
    let src := (assemble (movements u) (proper q) [] (co.boundary m.d)).1
    ∃ z, Verified m fac n src (heldStage co) z := by
  intro co src
  let a := heldStage co
  obtain ⟨p',q',he,hcent⟩ := h.central
  have hd := h.departure
  rw [he] at hd
  obtain ⟨A',_,ha',hs',hcomp⟩ := hcent.held hd ht.held hr
  have heq : A' = A := child_unique ha' ha ht.held.disjoint (hs'.symm.trans hs)
  subst A'
  let π := extended Hᶜ U u p' e q' []
  have hms : movements π = (movements u).reverse ++ proper q ++ [Y \ H] := by
    have hh := moves_short (p := p') (q := q') ht.held.shore hr
    rw [← he] at hh
    rw [List.append_assoc,h.proper_plus_group]
    exact hh
  obtain ⟨w,hw',hm'⟩ := Table.snoc hcomp.departure.passage h.upper hms
  have hu : a.c.U = U := readColors_U ha ht.held.disjoint (compl_subset_compl.mpr h.upper)
  have ho : a.c.O = Hᶜ := readColors_O ha ht.held.disjoint (compl_subset_compl.mpr h.upper)
  have hg : a.B = Y \ H := rev_movement H Y
  have hpre : a.H = H := (held_H co).trans ((read_before ha ht.held.disjoint
    (compl_subset_compl.mpr h.upper)).trans
    (compl_compl _))
  have hpost : a.Z = Y := (held_Z co).trans ((read_after ha ht.held.disjoint
    (compl_subset_compl.mpr h.upper)).trans
    (compl_compl _))
  have hc : Complete a.full m.demands m.edges (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s a.c.U a.c.O a.c.P a.Z N e (w ++ [(a.H,a.Z)]) := by
    rw [hu,ho,hpost,hpre,← hw']
    exact hcomp
  obtain ⟨_,hr'⟩ := hr.first
  have hc' : a.Safe m fac n (m.physical.key e) D :=
    Stage.safe_read hm hw hp h.conditions ht.held ht.pair.base
      (ht.pair.right.shore.trans (compl_subset_compl.mpr h.upper)) ht.pair.peak
      ht.held_call hr' hr.covered ha hs (compl_subset_compl.mpr h.upper) rfl
  have hfit : src.Fits a.c m.d := by
    refine ⟨Table.left_join hr'.portion ht.held.disjoint ha hs,?_,empty_subset _,rfl⟩
    change joinMasks (proper q) = child Hᶜ U
    rw [h.proper_join,child,compl_union,compl_compl,sdiff_eq_inter_compl,inter_comm]
  have hmv : src.active = movements w := by
    change (movements u).reverse ++ proper q ++ [] = _
    rw [hm',List.append_nil]
  have hgroup : MinimalGroup m.edges m.demands masks c Pᶜ a.B := by
    rw [hg]
    exact h.track.group h.conditions ⟨_,h.last,rfl⟩
  have hcount : (components m.edges a.terminal).card ≤ terminalBudget :=
    h.side_counts.2.1.trans (Nat.add_le_add_left (by decide : 1 ≤ 6) _)
  exact Stage.verify hm hp h.conditions hfit rfl (h.colors_held ht hr ha hs)
    hgroup hcount hc hmv hc'

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialLast
section
/-!
# The final movement of a full read

The active sites on the opposite side are exactly those moved before
its last step. That step is also the last movement of the assembled
order. Its group inherits minimality from the traced child reference.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

def fullStage (co : Colors α) (S B F : Finset α) (hf : F ⊆ co.O)
    (hu : S ∪ B = co.O \ F) (hd : Disjoint S B) : Stage α where
  c := co
  full := true
  S := S
  B := B
  F := F
  sb := hd
  sf := (show Disjoint (co.O \ F) F from disjoint_sdiff_self_left).mono_left
    (subset_union_left.trans (subset_of_eq hu))
  bf := (show Disjoint (co.O \ F) F from disjoint_sdiff_self_left).mono_left
    (subset_union_right.trans (subset_of_eq hu))
  far := by rw [hu,sdiff_union_of_subset hf]
  held := by simp

lemma Stage.end_eq (a : Stage α) : a.Z = a.Fᶜ := by
  rw [← a.z_compl,compl_compl]

omit [Fintype α] in
lemma Stage.last_eq (a : Stage α) : a.Z \ a.H = a.B := by
  rw [Stage.Z,union_sdiff_distrib,sdiff_self,bot_eq_empty,empty_union,
    sdiff_eq_self_of_disjoint a.hb.symm]

lemma last_group {es : Edges α} {ds : Charges α} {l : List α}
    (hc : Conditions es ds masks c l K P)
    (hcall : Active es ds masks c fs K P (child U O) (child U X)
      (childCap es ds masks c P O U (revStep e)))
    (hr : Portion es ds (Permitted es ds masks c Pᶜ) l s O U X (revStep e) W v)
    (hm : HasMove v B) : MinimalGroup es ds masks c Pᶜ B := by
  have hh : Sweep.Stage es ds masks c l fs K P s (childCap es ds masks c P O U (revStep e))
      (child U O) (child U X) (child U O) W v := ⟨hcall.ready,hcall.history,hr.trace⟩
  exact hh.group hc hm

lemma terminal_count {es : Edges α} {ds : Charges α} {l : List α}
    (hc : Conditions es ds masks c l K P)
    (hcall : Active es ds masks c fs K P (child U O) (child U X)
      (childCap es ds masks c P O U (revStep e)))
    (hr : Portion es ds (Permitted es ds masks c Pᶜ) l s O U X (revStep e) W v)
    (hw : W = child U F) : (components es (U ∪ F)).card ≤ terminalBudget := by
  have hh := (hcall.gap_counts hc (s := s) hr.trace).2
  rw [hw,child,compl_compl,union_comm] at hh
  exact hh.trans (Nat.le_add_left ..)

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialOpposite
section
/-!
# Splitting the opposite read at its last step
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

omit [Fintype α] in
lemma split_opposite {R : Type} {G : Model α R} (co : Colors α)
    (hv : G.Passage S W v) (hne : v ≠ []) (hf : F ⊆ co.O)
    (hu : joinMasks (movements v) = co.O \ F) :
    ∃ a : Stage α, a.c = co ∧ a.full = true ∧ a.S = joinMasks (movements v).dropLast ∧
      a.B = (movements v).getLast?.getD ∅ ∧ a.F = F ∧ HasMove v a.B := by
  obtain ⟨X,hx⟩ := hv.last (List.length_pos_iff.mpr hne)
  have hl := (hv.mem hx).2.1.1
  obtain ⟨w,rfl,hw⟩ := hv.last_split hx
  have he : X \ S ∪ (W \ X) = co.O \ F := by
    rw [union_comm,sdiff_union_sdiff_cancel hl hw.subset,← join_movements hv]
    exact hu
  let a := fullStage co (X \ S) (W \ X) F hf he
    (disjoint_sdiff_self_right.mono_left sdiff_subset)
  refine ⟨a,rfl,rfl,?_,?_,rfl,⟨_,hx,rfl⟩⟩
  · rw [movements_append]
    change X \ S = joinMasks (movements w ++ [W \ X]).dropLast
    simp [join_movements hw]
  · simp [movements,a,fullStage]

omit [Fintype α] [DecidableEq ι] [Fintype ι] in
lemma split_extended {R : Type} {G : Model α R}
    (hv : v ≠ []) (hp : G.Passage a.c.P a.Z p)
    (hu : movements p = I.reverse ++ M ++ movements v)
    (hb : a.B = (movements v).getLast?.getD ∅) :
    ∃ r, p = r ++ [(a.H,a.Z)] ∧ (assemble I M (movements v) b).1.active = movements r := by
  let src := assemble I M (movements v) b
  have hh : src.2 = a.B := hb.symm
  have hm : movements p = src.1.active ++ [a.Z \ a.H] := by
    rw [hu,a.last_eq,← hh]
    exact (Table.full_finish I M b hv).symm
  obtain ⟨r,hr,hq⟩ := Table.snoc hp subset_union_left hm
  exact ⟨r,hr,hq.symm⟩

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialFull
section
/-!
# Verifying the true proposal for a full read

The same construction applies to the reversed crossing after exchanging
the two auxiliary calls.
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

theorem verify_both
    (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (hc : Conditions m.edges m.demands masks c m.sites K P)
    (h : Central m.demands m.edges (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s L N U Y e p q)
    (ho : O = Yᶜ)
    (hh : ReadPair m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      P m.sites s L N U O X Z e β D θ)
    (hr : FullRead m.edges m.demands (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s U O X Z e θ S W u v)
    (h₁ : Active m.edges m.demands masks c fs K P (child O U) (child O X)
      (childCap m.edges m.demands masks c P U O e))
    (h₂ : Active m.edges m.demands masks c fs K P (child U O) (child U Z)
      (childCap m.edges m.demands masks c P O U (revStep e)))
    (ha : A ⊆ U) (hs : S = child O A)
    (hcol : ColorBounds m.edges (readColors ha hh.disjoint Subset.rfl)) :
    let co := readColors ha hh.disjoint Subset.rfl
    let src := (assemble (movements u) (movements (p ++ e :: q)) (movements v)
      (co.boundary m.d)).1
    ∃ a z, Verified m fac n src a z := by
  subst O
  intro co src
  obtain ⟨A',F,_,ha',hs',_,hf,hf',hcomp⟩ := h.full hh hr
  have heq : A' = A := child_unique ha' ha hh.disjoint (hs'.symm.trans hs)
  subst A'
  have hu : co.U = U := readColors_U ha hh.disjoint (Subset.refl Yᶜ)
  have ho : co.O = Yᶜ := readColors_O ha hh.disjoint (Subset.refl Yᶜ)
  have hreplace : joinMasks (movements v) = co.O \ F := by
    rw [ho]
    exact Table.left_join hr.opposite hh.disjoint.symm hf hf'
  obtain ⟨a,ha₀,hfull,hS,hB,hF,hmove⟩ := split_opposite co hr.opposite.chain.passage hr.nonempty
    (ho.symm ▸ hf) hreplace
  have hgroup : MinimalGroup m.edges m.demands masks c Pᶜ a.B :=
    last_group hc h₂ hr.opposite hmove
  have hcount : (components m.edges a.terminal).card ≤ terminalBudget := by
    rw [Stage.terminal,hfull,if_pos rfl,ha₀,hu,hF]
    exact terminal_count hc h₂ hr.opposite hf'
  obtain ⟨_,hr'⟩ := hr.first
  have hc' : a.Safe m fac n (m.physical.key e) D :=
    Stage.safe_read hm hw hp hc hh.left hh.base hh.right.shore hh.peak h₁ hr'
      hr.covered ha hs (Subset.refl Yᶜ) ha₀
  let π := extended Yᶜ U u p e q v
  have hcomp' : Complete a.full m.demands m.edges (Permitted m.edges m.demands masks c Pᶜ)
      m.sites s a.c.U a.c.O a.c.P a.Z Zᶜ e π := by
    rw [hfull,ha₀,hu,ho,a.end_eq,hF]
    exact hcomp
  have hms : movements π = (movements u).reverse ++ movements (p ++ e :: q) ++ movements v :=
    moves_full hh.left.shore hh.right.shore hr
  obtain ⟨w,hw',hm'⟩ := split_extended (a := a) (b := co.boundary m.d)
    hr.nonempty hcomp'.departure.passage hms hB
  rw [hw'] at hcomp'
  have hfit : src.Fits a.c m.d := by
    rw [ha₀]
    refine ⟨Table.left_join hr'.portion hh.disjoint ha hs,?_,?_,rfl⟩
    · change joinMasks (movements (p ++ e :: q)) = child Yᶜ U
      rw [join_movements h.passage,child,compl_union,compl_compl,sdiff_eq_inter_compl,inter_comm]
    · change joinMasks (movements v).dropLast ⊆ Yᶜ
      rw [← hS,← ho,← ha₀]
      exact a.S_far
  refine ⟨a,?_⟩
  exact Stage.verify hm hp hc hfit hS.symm (ha₀.symm ▸ hcol) hgroup hcount hcomp' hm' hc'

end Planar.Sweep.Local.Test
end

-- Planar.TreeLocalTrialKeep
section
/-!
# Keeping the three true proposals after screening
-/

namespace Planar.Sweep.Local.Test

open Finset Demand Model Tree.Medial Table Incidence
variable {α ι : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    {a : Stage α} {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {s : Bool} {β θ : Refined} {e : Step α}
    {P L N U O X S D W J Z A B T Y H F : Finset α}
    {p q r u v : List (Step α)} {I M Q : Order α} {b : Boundary ι α}

variable {rows : Entries α} {raw kept : List (Proposal α ι)}

theorem keep
    (hm : m.Valid) (hw : m.w = weights m.ord fac n)
    (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (hk : Kept m.edges m.demands masks c m.sites fs K P m.d rows raw)
    (hs : ∀ x ∈ raw, (∃ a z, Verified m fac n x.1 a z) → x ∈ kept) :
    Kept m.edges m.demands masks c m.sites fs K P m.d rows kept := by
  constructor
  · intro s β L N U H Y p q r e X Z D θ S u A h ht hb hr hx ha he
    apply hs _ (hk.held h ht hb hr hx ha he)
    exact ⟨_,verify_held hm hw hp h ht hr ha he⟩
  · intro s β L N U H Y p q r e X Z D θ S W u v A h ht hb hrel hr hx ha he
    apply hs _ (hk.full h ht hb hrel hr hx ha he)
    obtain ⟨p',q',hq,hcent⟩ := h.central
    rw [hq]
    exact verify_both hm hw hp h.conditions hcent rfl ht.pair hr ht.left_call ht.right_call
      ha he (h.colors_full ht hr ha he)
  · intro s β L N U H Y p q r e X Z D θ S W u v A h ht hb hrel hr hz ha he
    apply hs _ (hk.reverse h ht hb hrel hr hz ha he)
    obtain ⟨p',q',hq,hcent⟩ := h.central
    have hh : movements (revPass q' ++ revStep e :: revPass p') = (movements q).reverse := by
      rw [← movements_reverse,hq,revPass_append,revPass_cons,List.append_assoc]
      rfl
    rw [← hh]
    exact verify_both hm hw hp h.conditions hcent.reverse (compl_compl U).symm ht.pair.reverse
      hr ht.right_call (by rw [revStep_revStep]; exact ht.left_call) ha he
      (h.colors_reverse ht hr ha he)

end Planar.Sweep.Local.Test
end

-- Planar.FilterRetain
section
/-!
# Every verified proposal survives screening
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

variable [Fintype α] [Fintype ι] [DecidableEq ι] {m : Local.Input ι α}
    {fac : List ι} {z₀ : Guess ι} {u : α} {L : List (Finset α)}
    {A₀ : List (Proposal α ι)}

variable {F : Tests (σ * τ) α ι}

lemma passes_challenge (hv : Verified m fac n S a z₀) (hm : RotationMap m.edges σ τ v)
    (hs : Supports σ τ v m.d) (hi : m.Valid) (hw : m.w = Incidence.weights m.ord fac n)
    (ho : OpenOn σ τ v a.c B) (hf : Supplies σ τ v m.d F) :
    Challenges σ τ v m u F B z₀ S T := by
  intro ht hr hn
  have he := hv.fits.shape hs
  have hh : Comparable (σ * τ) τ v B cutBudget (S.shape τ v m.d) (T.shape τ v m.d) :=
    ⟨(ho.sound hm hs hv.fits).setup hm,ht.setup hm,hr⟩
  have hl := hf B S T
  unfold FewClashes
  rw [he] at hh hl ⊢
  rw [hv.sites] at hl
  exact compared hv hm hs hi hw ho ht.2.2 hh hn hl

theorem survives (hv : Verified m fac n S a z₀) (hm : RotationMap m.edges σ τ v)
    (hs : Supports σ τ v m.d) (hi : m.Valid) (hw : m.w = Incidence.weights m.ord fac n)
    (hc : Connects m.edges) (hf : Supplies σ τ v m.d F) (u : α) (A : List (Proposal α ι)) :
    Survives σ τ v m u F fac n A S := by
  letI : Nonempty α := ⟨u⟩
  obtain ⟨B,hB⟩ := opening hm (hv.colors.breaks hm hc)
  exact ⟨B,hB.count,z₀,hv.valid,hB.sound hm hs hv.fits,
    hv.passes hi hw hB.skip u A (fun T => F B T S),
    fun _ _ => passes_challenge hv hm hs hi hw hB hf⟩

theorem survives_mem {y : Proposal α ι}
    (hy : y ∈ A₀) (hv : Verified m fac n y.1 a z₀) (hm : RotationMap m.edges σ τ v)
    (hs : Supports σ τ v m.d) (hi : m.Valid) (hw : m.w = Incidence.weights m.ord fac n)
    (hc : Connects m.edges) (hf : Supplies σ τ v m.d F) (u : α) :
    y ∈ screen σ τ v m u F fac n A₀ :=
  List.mem_filter.mpr ⟨hy,decide_eq_true (survives hv hm hs hi hw hc hf u A₀)⟩

end Planar.Sweep.Filter
end

-- Planar.TreeLocalTrialScreen
section
/-!
# Preservation of all required entries by the proposal screen

The screen may change the proposal list and discard entries, including
duplicates. For every true held or released comparison it retains the
proposal containing precisely the required source and movements.
-/

namespace Planar.Sweep.Table.Kept

open Finset Demand Incidence Local Equiv Paths Interface Sweep.Filter
variable {α ι D : Type} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι]
    [Fintype D] {σ τ : Perm D} {v : D → α} {F : Tests (σ * τ) α ι}
    {m : Input ι α} {fac : List ι} {n K : ℕ} {fs : List (Finset α)}
    {masks : Finset α → Prop} {c : ℤ} {P : Finset α}
    {rows : Entries α} {raw : List (Proposal α ι)}

theorem screen_kept (hk : Kept m.edges m.demands masks c m.sites fs K P m.d rows raw)
    (hi : m.Valid) (hw : m.w = weights m.ord fac n)
    (hp : m.permit = Permitted m.edges m.demands masks c Pᶜ)
    (hm : RotationMap m.edges σ τ v) (hs : Supports σ τ v m.d)
    (hc : Connects m.edges) (hf : Sweep.Filter.Supplies σ τ v m.d F) (seed : α) :
    Kept m.edges m.demands masks c m.sites fs K P m.d rows
      (screen σ τ v m seed F fac n raw) := by
  apply Test.keep hi hw hp hk
  rintro y hy ⟨_,_,hv⟩
  exact survives_mem hy hv hm hs hi hw hc hf seed

end Planar.Sweep.Table.Kept
end

-- Planar.TreeLocalDrawn
section
/-!
# Relating the indexed supports to the actual medial drawing

The positive copy of an original dart encounters its ordinary demand
directly. The negative copy encounters the demand of its predecessor.
Each original vertex support is a charged facial rim.
-/

namespace Planar.Stack.PlaneCall
open Equiv Finset Sweep Sweep.Medial OMA.S_b2_tcs_0771
open scoped Classical
variable {X : Type} {x : X → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)

theorem support_dart (i : X) (p : (G i).Dart × Bool) :
    ∃ j ∈ (u.localInput i).ord,
      (u.localInput i).d j = {site p.1,site ((turn (u.plane.rotation i) p).1)} := by
  have ht (a : (G i).Dart) :
      (Sum.inl a : PlaneCase.DemandIndex (G := G) i) ∈ (u.localInput i).ord :=
    List.mem_map.mpr ⟨a,(PlaneAccess.darts G u.plane.graph).covers i _,rfl⟩
  rcases p with ⟨a,_|_⟩
  · let σ := u.plane.rotation i
    refine ⟨_,ht (σ⁻¹ a),?_⟩
    change {site (σ⁻¹ a),site (σ (σ⁻¹ a))} = {site a,site (σ⁻¹ a)}
    rw [show σ (σ⁻¹ a) = a from σ.right_inv a,pair_comm]
  · exact ⟨_,ht a,rfl⟩

theorem support_star (i : X) (v : Fin (n i)) :
    ∃ q : Paths.Face (around (Rotation.reverse (G i)) * turn (u.plane.rotation i)),
      (u.localInput i).d (.inr v) = Interface.rim (fun p => site p.1) q := by
  obtain ⟨q,hq⟩ := star_rim (u.plane.plane i) (u.plane.neighbor i) v
  exact ⟨q,((interface_rim q).trans
    (hq.trans (star_eq (u.plane.plane i) (u.plane.neighbor i) v))).symm⟩

theorem drawn (i : X) :
    Sweep.Filter.Supports (around (Rotation.reverse (G i)))
      (turn (u.plane.rotation i)) (fun p => site p.1) (u.localInput i).d := by
  constructor
  · intro p
    obtain ⟨j,_,hj⟩ := u.support_dart i p
    exact ⟨j,hj⟩
  · rintro (a|v)
    · exact .inl ⟨(a,true),rfl⟩
    · exact .inr (u.support_star i v)

end Planar.Stack.PlaneCall
end

-- Planar.FilterGroups
section
/-!
# Counting retained boundaries by grouping the witnesses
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

variable [Fintype α] [Fintype ι] [DecidableEq ι] {m : Local.Input ι α}
    {fac : List ι} {z₀ : Guess ι} {u : α} {L : List (Finset α)}
    {A₀ : List (Proposal α ι)}

variable {F : Tests (σ * τ) α ι}

def Bounded (σ τ : Perm D) (v : D → α) (p : ι → Finset α) (l : ℕ) :=
  ∀ {I : Type} (A : Finset I) (S : I → Source α ι) (B : Finset (Face (σ * τ))),
    B.card ≤ cutBudget →
    (∀ i ∈ A, SoundShape σ τ v p B cutBudget (S i)) →
    (∀ i ∈ A, ∀ j ∈ A, FewClashes σ τ v p B (S i) (S j)) →
    (∀ i ∈ A, ∀ j ∈ A, (S i).boundary = (S j).boundary → i = j) → A.card ≤ l

variable {l : ℕ} {I : Type} [Fintype I] {Y : I → Proposal α ι}
    {O : I → Finset (Face (σ * τ))} {Z₀ : I → Guess ι}

noncomputable def key (σ τ : Perm D) (v : D → α) (p : ι → Finset α)
    (Y : I → Proposal α ι) (O : I → Finset (Face (σ * τ))) (Z₀ : I → Guess ι) (j : I) :=
  (O j, ((Y j).1.shape τ v p).exceptional (σ * τ) (O j), Z₀ j)

theorem count_group (h : Bounded σ τ v m.d l)
    (hy : ∀ i, Y i ∈ A₀) (hin : ∀ i j, (Y i).1.boundary = (Y j).1.boundary → i = j)
    (hp : ∀ i, Pass σ τ v m u F A₀ (Y i).1 (O i) (Z₀ i)) (hb : B.card ≤ cutBudget)
    (M : Finset D) (z : Guess ι) :
    (univ.filter (fun i => key σ τ v m.d Y O Z₀ i = (B,M,z))).card ≤ l := by
  let A := univ.filter (fun i => key σ τ v m.d Y O Z₀ i = (B,M,z))
  have hh (i : I) (hi : i ∈ A) :
      Pass σ τ v m u F A₀ (Y i).1 B z ∧ ((Y i).1.shape τ v m.d).exceptional (σ * τ) B = M := by
    obtain ⟨he,hf⟩ := Prod.mk.inj (mem_filter.mp hi).2
    obtain ⟨hm,hz⟩ := Prod.mk.inj hf
    rw [← he,← hz]
    exact ⟨hp i,hm⟩
  apply h A (fun i => (Y i).1) B hb (fun i hi => (hh i hi).1.check)
  · intro i hi j hj
    exact (hh i hi).1.few (hh j hj).1 (hy i) (hy j) ((hh i hi).2.trans (hh j hj).2.symm)
  exact fun i _ j _ => hin i j

theorem count_all (hm : RotationMap m.edges σ τ v) (h : Bounded σ τ v m.d l)
    (hy : ∀ i, Y i ∈ A₀) (hin : ∀ i j, (Y i).1.boundary = (Y j).1.boundary → i = j)
    (hb : ∀ i, (O i).card ≤ cutBudget) (hz : ∀ i, (Z₀ i).Valid m.ord fac n)
    (hp : ∀ i, Pass σ τ v m u F A₀ (Y i).1 (O i) (Z₀ i))
    {bs : List (Finset (Face (σ * τ)))} {ms : List (Finset D)}
    (hb' : ∀ B, B ∈ bs ↔ B.card ≤ cutBudget) (hm' : ∀ M, M ∈ ms ↔ M.card ≤ cutBudget) :
    Fintype.card I ≤ bs.length * (ms.length * (Guess.list m.ord fac n).length) * l := by
  let gs := Guess.list m.ord fac n
  let T := bs.toFinset ×ˢ (ms.toFinset ×ˢ gs.toFinset)
  let f := key σ τ v m.d Y O Z₀
  have hf (i : I) (_ : i ∈ univ) : f i ∈ T := by
    apply mem_product.mpr
    refine ⟨List.mem_toFinset.mpr ((hb' _).mpr (hb i)),mem_product.mpr ⟨?_,?_⟩⟩
    · exact List.mem_toFinset.mpr ((hm' _).mpr ((hp i).check.setup hm).exceptional_count)
    exact List.mem_toFinset.mpr (Guess.mem_list.mpr (hz i))
  have ht (x) (hx : x ∈ T) : (univ.filter (fun i => f i = x)).card ≤ l := by
    rcases x with ⟨B,M,z⟩
    exact count_group h hy hin hp ((hb' _).mp (List.mem_toFinset.mp (mem_product.mp hx).1)) M z
  rw [← card_univ,card_eq_sum_card_fiberwise hf]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  unfold T
  rw [card_product,card_product]
  exact Nat.mul_le_mul (List.toFinset_card_le _) (Nat.mul_le_mul (List.toFinset_card_le _)
    (List.toFinset_card_le _))

end Planar.Sweep.Filter
end

-- Planar.FilterScreened
section
/-!
# A uniform bound on the number of retained boundaries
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

variable [Fintype α] [Fintype ι] [DecidableEq ι] {m : Local.Input ι α}
    {fac : List ι} {z₀ : Guess ι} {u : α} {L : List (Finset α)}
    {A₀ : List (Proposal α ι)}

variable {F : Tests (σ * τ) α ι}

def screenLimit (l nb nm ng : ℕ) := nb * (nm * ng) * l

theorem screened (hm : RotationMap m.edges σ τ v) {l : ℕ} (h : Bounded σ τ v m.d l)
    {bs : List (Finset (Face (σ * τ)))} {ms : List (Finset D)}
    (hb : ∀ B, B ∈ bs ↔ B.card ≤ cutBudget) (he : ∀ M, M ∈ ms ↔ M.card ≤ cutBudget)
    (u : α) (F : Tests (σ * τ) α ι) (fac : List ι) (n : ℕ) (A : List (Proposal α ι)) :
    Local.Input.Screened (screen σ τ v m u F fac n A)
      (screenLimit l bs.length ms.length (Guess.list m.ord fac n).length) := by
  let R := screen σ τ v m u F fac n A
  let W := (R.map (fun y => y.1.boundary)).toFinset
  have choose_rep (i : W) : ∃ y ∈ R, y.1.boundary = i.val :=
    List.mem_map.mp (List.mem_toFinset.mp i.property)
  choose Y hy hv using choose_rep
  have ht (i : W) : Y i ∈ A ∧ Survives σ τ v m u F fac n A (Y i).1 :=
    (List.mem_filter.mp (hy i)).imp_right of_decide_eq_true
  have hin (i j : W) (h : (Y i).1.boundary = (Y j).1.boundary) : i = j :=
    Subtype.ext ((hv i).symm.trans (h.trans (hv j)))
  have hs (i : W) := (ht i).2
  unfold Survives at hs
  choose O ho Z hz hp using hs
  have hh := count_all hm h (fun i => (ht i).1) hin ho hz hp hb he
  rw [Fintype.card_coe] at hh
  exact ⟨W.toList,(length_toList ..).trans_le hh,
    fun y hy => mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))⟩

end Planar.Sweep.Filter
end

-- Planar.MachinePlaneBound
section
/-!
# Lifting the family count to a polynomial screen

The bound depends only on the original plane input. It applies to
each later round, regardless of the incoming table or the number of
repetitions of a proposal in the current raw list.
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep.Medial Sweep.Filter
variable {A : ∀ i, Candidates (G := G) i}
variable {l : X → ℕ}

set_option maxHeartbeats 800000 in
theorem screens_of_bounded (hl : Can x (fun i => unary (l i)))
    (hh : ∀ i, Sweep.Filter.Bounded (around (Rotation.reverse (G i)))
      (turn (u.plane.rotation i)) (fun p => site p.1) (u.localInput i).d (l i)) :
    ∃ k : X → ℕ, (∃ p : Bound, ∀ i, k i ≤ p (x i).length) ∧ u.Screens k := by
  obtain ⟨bs,hb,hb'⟩ := u.filterAccess.faces.shortSets cutBudget
  obtain ⟨ms,hm,hm'⟩ := u.filterAccess.darts.shortSets cutBudget
  let k := fun i => screenLimit (l i) (bs i).length (ms i).length
    (Sweep.Local.Guess.list (u.localInput i).ord
      (PlaneCase.originals (G := G) i) (scaleAt K n i)).length
  have hk : Can x (fun i => unary (k i)) :=
    (hb.listLength.unary_mul (hm.listLength.unary_mul u.guesses.listLength)).unary_mul hl
  refine ⟨k,hk.unary_bound,?_⟩
  intro Y y arg B T hx _ ht hchosen
  obtain ⟨F,seed,hz,hf⟩ := (u.pull arg hx).screen (A := T) ht
  refine ⟨_,hz,?_⟩
  intro j
  let i := arg j
  refine ⟨?_,?_⟩
  · exact screened (m := u.localInput i) (u.rotationMap i) (hh i)
      (bs := bs i) (ms := ms i) (hb' i) (hm' i)
      (seed j) (F j) (PlaneCase.originals (G := G) i) (scaleAt K n i) (T j)
  exact Sweep.Table.Kept.screen_kept (m := u.localInput i)
    (fac := PlaneCase.originals (G := G) i) (n := scaleAt K n i)
    (hchosen j) (u.validInput i) rfl rfl (u.rotationMap i)
    (u.drawn i) (u.connected i) (hf j) (seed j)

end Planar.Stack.PlaneCall
end

-- Planar.MachineScreening
section
/-!
# Plane slit tests on all threshold guesses
-/

namespace Planar.Stack.PlaneCall
open Planar.Tree Tree.Medial OMA.S_b2_tcs_0771 MedialAccess
open scoped Classical
variable {X Y : Type} {x : X → Word} {y : Y → Word} {n K : X → ℕ}
    {G : ∀ i, SimpleGraph (Fin (n i))}
    {W : ∀ i, Finset (Fin (n i))}
variable (u : PlaneCall x G K W)
open Sweep Local
variable {b : ∀ i, Boundary (PlaneCase.DemandIndex (G := G) i) (Edge (G i))}
    {E : ∀ i, Finset (PlaneCase.DemandIndex (G := G) i)}
    {A : ∀ i, Candidates (G := G) i}
    {components : ∀ i, Sweep.Filter.Source (Edge (G i)) (PlaneCase.DemandIndex (G := G) i) →
      List (Finset (Edge (G i)))}

theorem slitAccepted (hb : Can x (fun i => u.localAccess.sites.boundaryCode u.localAccess.labels i (b i)))
    (he : Can x (fun i => u.localAccess.labels.subsetCode i (E i)))
    (v : ∀ i, Edge (G i))
    (ha : Can x (fun i => pack (u.localAccess.sites.proposalCode u.localAccess.labels i) (A i)))
    (hc : Uniform x (u.localAccess.sites.sourceCode u.localAccess.labels)
      (fun i s => u.localAccess.sites.orderCode i (components i s))) :
    Decides x (fun i => (u.localInput i).Accepted
      (PlaneCase.originals (G := G) i) (scaleAt K n i)
      (b i) (E i) (v i) (A i) (components i)) :=
  u.localAccess.slitAccepted (fac := PlaneCase.originals (G := G))
    (n := scaleAt K n) (components := components) u.guesses hb he v ha hc

end Planar.Stack.PlaneCall
end

-- Planar.PacketPrefix
section
/-!
# Finding a balanced initialSegment despite nonmonotone load

We use the first initialSegment reaching the threshold. Only the size of
a single upward jump matters. Duplicated components do no harm.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

variable {ps : List (Finset α)}

omit [Fintype α] in
lemma Whole.all_masks (h : ∀ X ∈ ps, Whole atom X) :
    Whole atom (joinMasks ps) := by
  induction ps with
  | nil => exact fun X _ => .inr (by simp [joinMasks])
  | cons X l ih =>
    exact (h _ List.mem_cons_self).union (ih fun _ hm => h _ (List.mem_cons_of_mem _ hm))

omit [Fintype α] in
lemma union_last (ps : List (Finset α)) (X : Finset α) :
    joinMasks (ps ++ [X]) = joinMasks ps ∪ X := by
  induction ps with
  | nil => simp [joinMasks]
  | cons Y l ih => simp only [List.cons_append,joinMasks,ih,union_assoc]

lemma load_union_bound (M : Medial I) (R : I.Representatives) (W : Finset V)
    (F X Y : Finset α) :
    load M R W (F ∩ (X ∪ Y)) ≤ load M R W (F ∩ X) + load M R W (F ∩ Y) := by
  unfold load
  rw [inter_union_distrib_left]
  have ho := M.order_union_le (F ∩ X) (F ∩ Y)
  have he := R.mass_add_sdiff W
    (show F ∩ Y ⊆ F ∩ X ∪ F ∩ Y from subset_union_right)
  have hs : (F ∩ X ∪ F ∩ Y) \ (F ∩ Y) ⊆ F ∩ X :=
    fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
  have hh := R.mass_mono W hs
  omega

def options (l : List (Finset α)) :=
  l ++ (List.finRange (l.length+1)).map fun i => joinMasks (l.take i.val)

omit [Fintype α] in
lemma options_whole (h : ∀ X ∈ ps, Whole atom X) :
    ∀ X ∈ options ps, Whole atom X := by
  intro X hx
  rcases List.mem_append.mp hx with hx|hx
  · exact h X hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Whole.all_masks fun _ hm => h _ (List.mem_of_mem_take hm)

theorem useful_prefix (h : F ⊆ joinMasks ps)
    (hs : 40*b < load M R W F) (hb : 0 < b)
    (hh : ∀ X ∈ ps, load M R W (F ∩ X) + 10*b ≤ load M R W F) :
    ∃ S ∈ options ps, 11*b ≤ load M R W (F ∩ S) ∧
      load M R W (F ∩ S) + 10*b ≤ load M R W F := by
  classical
  by_cases he : ∃ X ∈ ps, 11*b ≤ load M R W (F ∩ X)
  · obtain ⟨X,hx,hX⟩ := he
    exact ⟨X,List.mem_append_left _ hx,hX,hh X hx⟩
  let f := fun t => load M R W (F ∩ joinMasks (ps.take t))
  have hend : 11*b ≤ f ps.length := by
    unfold f
    rw [List.take_length,inter_eq_left.mpr h]
    omega
  have hex : ∃ t, 11*b ≤ f t := ⟨_,hend⟩
  have hpos := Nat.find_spec hex
  have hle := Nat.find_min' hex hend
  obtain ⟨i,hi⟩ : ∃ i, Nat.find hex = i+1 := by
    cases ht : Nat.find hex with
    | zero =>
      rw [ht] at hpos
      simp [f,joinMasks,load,M.empty] at hpos
      omega
    | succ i => exact ⟨i,rfl⟩
  have hprev : ¬11*b ≤ f i := Nat.find_min hex (by omega)
  rw [hi] at hpos hle
  have hi' : i < ps.length := hle
  have hj : ¬11*b ≤ load M R W (F ∩ ps[i]) := fun hh =>
    he ⟨_,List.getElem_mem hi',hh⟩
  have hjump : f (i+1) ≤ f i + load M R W (F ∩ ps[i]) := by
    unfold f
    rw [List.take_succ_eq_append_getElem hi',union_last]
    exact load_union_bound _ _ _ _ _ _
  let k : Fin (ps.length+1) := ⟨i+1,by omega⟩
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩),
    hpos,show f (i+1)+10*b ≤ _ from by omega⟩

end Planar.Tree.Medial.Packet
end

-- Planar.RadialShortPath
section
/-!
# Recovering the part of a path charged to one band

A path in a band tree may use the lower tree for free. Its charged
part is covered by two short paths in the global forest. Each can
be recovered from its endpoints by testing single edge deletions.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [DecidableEq E] {C L O J : Finset E} {r b : ℕ}

def ShortPath (A : Arcs E X) (F : Finset E) (r : ℕ) (S : Finset E) : Prop :=
  S ⊆ F ∧ S.card ≤ r ∧ ∃ x y, A.Stroke S x y

omit [DecidableEq E] in
lemma ShortPath.empty (A : Arcs E X) (F : Finset E) (r : ℕ) (x : X) :
    A.ShortPath F r ∅ :=
  ⟨empty_subset _,by simp,x,x,(LoopSet.empty _).stroke x⟩

omit [DecidableEq E] in
lemma ShortPath.mono (h : A.ShortPath F r S) (hf : F ⊆ H) : A.ShortPath H r S :=
  ⟨h.1.trans hf,h.2⟩

open scoped Classical in
noncomputable def forced (A : Arcs E X) (F : Finset E) (x y : X) :=
  F.filter fun e => ¬ A.Linked (F.erase e) x y

lemma EdgeForest.forced (h : A.EdgeForest F) (hs : S ⊆ F) (ht : A.Stroke S x y) :
    A.forced F x y = S := by
  classical
  ext e
  rw [Arcs.forced,mem_filter]
  constructor
  · intro he
    by_contra hn
    exact he.2 (ht.linked.mono (fun f hf => mem_erase.mpr ⟨by rintro rfl; exact hn hf,hs hf⟩))
  intro he
  refine ⟨hs he,fun hl => ?_⟩
  obtain ⟨T,ht',hg⟩ := hl.stroke
  have heq := h.unique hs (ht'.trans (erase_subset _ _)) ht hg
  exact notMem_erase _ _ (ht' (by rw [← heq]; exact he))

variable [DecidableEq X]

lemma BandTree.supply (h : A.BandTree F L C V U W r z) (ht : A.Active (F ∪ L) x) :
    ∃ S T, A.ShortPath F r S ∧ T ⊆ F ∪ L ∧ A.Stroke T x z ∧ T ∩ C ⊆ S := by
  obtain ⟨e,he,hx⟩ := ht
  rcases mem_union.mp he with he|he
  · obtain ⟨y,hy,S,hs,hh,hc⟩ := h.near _ (h.upper.active ⟨e,he,hx⟩)
    obtain ⟨T,ht,ht'⟩ := (h.link y (h.roots hy)).stroke
    refine ⟨S,_,⟨hs,hc,_,_,hh⟩,toggle_sub.trans (union_subset_union hs ht),hh.join ht',?_⟩
    intro f hf
    obtain ⟨hf,hc⟩ := mem_inter.mp hf
    exact (mem_union.mp (toggle_sub hf)).resolve_right
      (fun he => disjoint_left.mp h.free (ht he) hc)
  obtain ⟨T,ht,ht'⟩ := (h.link _ (h.lower.active ⟨e,he,hx⟩)).stroke
  exact ⟨∅,T,ShortPath.empty _ _ _ x,ht.trans subset_union_right,ht',
    (disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left ht h.free)).subset⟩

lemma BandTree.two (h : A.BandTree F L C V U W r z) (hs : S ⊆ F ∪ L)
    (ht : A.Stroke S x y) :
    ∃ P Q, A.ShortPath F r P ∧ A.ShortPath F r Q ∧ S ∩ C ⊆ P ∪ Q := by
  by_cases hn : x = y
  · subst y
    rw [h.tree _ hs ht.loopSet]
    exact ⟨∅,∅,ShortPath.empty _ _ _ x,ShortPath.empty _ _ _ x,by simp⟩
  have act {a b : X} (ht : A.Stroke S a b) (h' : a ≠ b) : A.Active (F ∪ L) a := by
    obtain ⟨⟨e,d⟩,he,hx⟩ := ht.ends h'
    refine ⟨e,hs he,?_⟩
    cases d
    · exact .inr hx
    exact .inl hx
  obtain ⟨P,S₁,hp,h₁,h₁',h₁c⟩ := h.supply (act ht hn)
  obtain ⟨Q,S₂,hq,h₂,h₂',h₂c⟩ := h.supply (act ht.symm (Ne.symm hn))
  rw [h.tree.unique hs (toggle_sub.trans (union_subset h₁ h₂)) ht (h₁'.join h₂'.symm)]
  refine ⟨P,Q,hp,hq,?_⟩
  intro e he
  obtain ⟨he,hc⟩ := mem_inter.mp he
  rcases mem_union.mp (toggle_sub he) with h|h
  · exact mem_union_left _ (h₁c (mem_inter.mpr ⟨h,hc⟩))
  exact mem_union_right _ (h₂c (mem_inter.mpr ⟨h,hc⟩))

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialCutCover
section
/-!
# Small descriptions of all cuts used by the hierarchy

Each such cut, restricted to unpinned sites, lies in the border of
one packet together with at most two short paths. This description
need not specify which entire components are on each side.
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
variable {w : Y} [DecidableEq Y]

def CutCover (A : Arcs E X) (B : Arcs E Y) (F : Finset E) (r : ℕ) (U V : Finset X) :=
  ∃ Q S T, A.Atom Fᶜ U Q ∧ B.ShortPath F r S ∧ B.ShortPath F r T ∧
    A.border V ∩ A.internalEdges univ U ⊆ A.border Q ∪ (S ∪ T)

omit [DecidableEq Y] in
lemma CutCover.leaf (h : A.Atom Fᶜ U Q) (B : Arcs E Y) (r : ℕ) [Nonempty Y] :
    A.CutCover B F r U Q :=
  ⟨Q,∅,∅,h,ShortPath.empty _ _ _ (Classical.arbitrary _),
    ShortPath.empty _ _ _ (Classical.arbitrary _),inter_subset_left.trans subset_union_left⟩

omit [DecidableEq Y] in
lemma CutCover.zero (h : A.tax U V = 0) (B : Arcs E Y) (F : Finset E) (r : ℕ)
    [Nonempty Y] : A.CutCover B F r U V :=
  ⟨∅,∅,∅,.inl rfl,ShortPath.empty _ _ _ (Classical.arbitrary _),
    ShortPath.empty _ _ _ (Classical.arbitrary _),by rw [card_eq_zero.mp h]; exact empty_subset _⟩

omit [Fintype X] [DecidableEq Y] in
lemma Isolated.paid (h : A.Isolated U V) (hs : V ⊆ U) (W : Finset X) :
    A.border (W ∩ V) ∩ A.internalEdges univ U = A.border W ∩ A.internalEdges univ V := by
  ext e
  rw [mem_paid,mem_paid,mem_inter,mem_inter]
  have ht : A.tail e ∈ V → A.tail e ∈ U := fun ht => hs ht
  have hh : A.head e ∈ V → A.head e ∈ U := fun hh => hs hh
  have hi := h e
  tauto

variable [Fintype Y]

lemma Panel.cover (h : A.Panel B Fᶜ U V r (J ∪ L) H a)
    (ht : B.BandTree J L (A.internalEdges univ V) M N D r a)
    (hj : J ⊆ F) (hd : A.Dual B) (hn : A.Narrow B (J ∪ L)ᶜ Hᶜ W) :
    A.CutCover B F r U (W ∩ V) := by
  obtain ⟨x,S,u,v,hp,hs,ha⟩ := hn
  have hh : toggle (A.border W) S ⊆ J ∪ L := by
    intro e he
    by_contra hn
    exact mem_toggle.mp he (ha e (mem_compl.mpr hn))
  obtain ⟨S₁,S₂,h₁,h₂,hc⟩ := ht.two hh (((hd.even W).stroke u).join hs)
  refine ⟨_,S₁,S₂,h.leaf x,h₁.mono hj,h₂.mono hj,?_⟩
  rw [h.isolated.paid h.sub]
  intro e he
  obtain ⟨he,hm⟩ := mem_inter.mp he
  by_cases hx : e ∈ S
  · have hb := mem_inter.mpr ⟨hp hx,hm⟩
    rw [← h.isolated.paid h.sub] at hb
    exact mem_union_left _ (mem_inter.mp hb).1
  exact mem_union_right _ (hc (mem_inter.mpr ⟨mem_toggle.mpr (fun hh => hx (hh.mp he)),hm⟩))

variable [Nonempty X] [Nonempty Y]

theorem Panel.assemble_cuts (h : A.Panel B Fᶜ U V r (J ∪ L) H a)
    (ht : B.BandTree J L (A.internalEdges univ V) M N D r a)
    (hj : J ⊆ F) (hd : A.Dual B) (done : Finset X → Prop)
    (leaf : ∀ Q, A.Atom Fᶜ U Q → done Q)
    (split : ∀ P Q, done P → done Q → Disjoint P Q →
      A.CutCover B F r U (P ∪ Q) → done (P ∪ Q)) :
    done V := by
  let works (W : Finset X) := done (W ∩ V)
  have he : A.Assembly B (J ∪ L)ᶜ Hᶜ works := by
    refine ⟨hd.skeleton h.tree h.part h.spans,?_,fun x => leaf _ (h.leaf x),?_⟩
    · simpa [works] using leaf ∅ (.inl rfl)
    intro P Q hp hq he hn
    have hc := h.cover ht hj hd hn
    unfold works
    rw [union_inter_distrib_right] at hc ⊢
    exact split _ _ hp hq (Disjoint.mono inter_subset_left inter_subset_left he) hc
  simpa [works] using he.all hd

end Planar.Tree.Radial.Arcs
end

-- Planar.RadialCovered
section
/-!
# Identifying cuts from the sampled scaffold
-/

namespace Planar.Tree.Radial.Arcs
open Finset

variable {E X Y : Type*} {A : Arcs E X} {B : Arcs E Y}
    {x y z : X} {e : E} {S T F H : Finset E} {U V W : Finset X}

variable [Fintype E] [DecidableEq X] {L O J : Finset E} {f : E}
variable [Fintype X] {P Z Q R : Finset X} [DecidableEq E]
variable {m r : ℕ} {a : Y}
variable {l : X → ℕ} {j : ℕ}
variable {k : Y → ℕ} {D I M N : Finset Y}
variable {w : Y} [DecidableEq Y]
variable [Fintype Y] [Nonempty X] [Nonempty Y]

theorem PassTest.assemble_cuts (t : A.PassTest B H F k f U) (h : B.Scaffold H F M N k r w)
    (hz : A.Unpinned Hᶜ Z U) (hd : A.Dual B) (hl : A.Local B) (hw : B.Incident w f)
    (done : Finset X → Prop)
    (leaf : ∀ Q, A.Atom Fᶜ U Q → done Q)
    (split : ∀ P Q, done P → done Q → Disjoint P Q →
      A.CutCover B F r U (P ∪ Q) → done (P ∪ Q)) :
    done U := by
  obtain ⟨l,hg⟩ := t.grade h hz hd hl
  refine combine A U l hg.isolated done (leaf _ (.inl rfl)) ?_
    (fun P Q hp hq he ht => split P Q hp hq he (CutCover.zero ht _ _ _))
  intro j
  obtain ⟨D,L,ht⟩ := h.base j
  have hh : B.EndsIn (A.outline Fᶜ U (strip U l j)) (level M k j) := by
    intro e he
    obtain ⟨Q,hq,hs,hb⟩ := mem_outline.mp he
    obtain ⟨x,hx⟩ := hq.ne
    obtain ⟨ha,hb'⟩ := hg.inBand hq hx (hs hx) e hb
    obtain ⟨h₁,h₂⟩ := h.nodes _ (hz.support h.sub hq hb)
    exact ⟨mem_filter.mpr ⟨h₁,ha⟩,mem_filter.mpr ⟨h₂,hb'⟩⟩
  have hs : B.bandEdges F k j ⊆ F := filter_subset _ _
  have prior (e : E) (he : e ∈ L) := hg.lower hl hw t.root (ht.prior _ he)
  have hc : Disjoint L (A.internalEdges univ (strip U l j)) :=
    disjoint_left.mpr fun e he hi => prior _ he (mem_inside.mp hi).2.1
  have hb : B.BandTree (B.bandEdges F k j) L (A.internalEdges univ (strip U l j))
      (level M k j) (level N k j) D r w := by
    refine ⟨h.rooted.restrict (filter_subset _ _) hs,ht.tree,h.flat.inside (h.nodes.sub h.sub) j,
      ht.lower,ht.meet,ht.roots,?_,ht.link,hc⟩
    intro a ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    exact h.flat.keep (h.near _ ha) hk
  have hf : Disjoint (B.bandEdges F k j) Fᶜ :=
    disjoint_left.mpr fun _ he hf => mem_compl.mp hf (hs he)
  exact (hg.panel hb hh hf prior).assemble_cuts hb hs hd done leaf split

omit [DecidableEq Y] [Fintype Y] [Nonempty X] [Nonempty Y] in
lemma CutCover.size (h : A.CutCover B F r U V)
    (hm : ∀ Q, A.Residue Fᶜ U Q → (A.border Q).card ≤ m) :
    A.tax U V ≤ m + 2*r := by
  obtain ⟨Q,S,T,hq,hs,ht,hc⟩ := h
  have hb : (A.border Q).card ≤ m := by
    rcases hq with rfl|hq
    · rw [A.border_empty,card_empty]
      exact Nat.zero_le _
    exact hm Q hq
  have he := (card_union_le S T).trans (Nat.add_le_add hs.2.1 ht.2.1)
  rw [two_mul]
  exact ((card_le_card hc).trans (card_union_le _ _)).trans (Nat.add_le_add hb he)

end Planar.Tree.Radial.Arcs
end

-- Planar.PacketFramework
section
/-!
# A separator covered by a packet border and two forest paths

The hierarchy is used only as an existence proof. We record the
costly edges of a useful cut. Membership of all remaining components
can be chosen again by the machine.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

open Radial.Arcs

structure Framework (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (L : Arcs E α) (N : Arcs E D) (J : Finset E) (T : Finset α) (r m b : ℕ) : Prop where
  region : Region M R K W T (L.Atom Jᶜ T) b
  order : ∀ X, (L.border X).card = 2*M.order X
  tree : N.EdgeForest J
  room : m+2*r ≤ b
  small : ∀ Q, L.Residue Jᶜ T Q → (L.border Q).card ≤ m
  build : ∀ done : Finset α → Prop,
    (∀ Q, L.Atom Jᶜ T Q → done Q) →
    (∀ P Q, done P → done Q → Disjoint P Q →
      L.CutCover N J r T (P ∪ Q) → done (P ∪ Q)) → done T

theorem Framework.descend [Nonempty D] (h : Framework M R K W L N J T r m b) (hF : F ⊆ T)
    (hl : 0 < load M R W F) :
    ∃ Z, Whole (L.Atom Jᶜ T) Z ∧ L.CutCover N J r T Z ∧
      load M R W F ≤ 3 * load M R W (F ∩ Z) ∧
      (3 * load M R W (F ∩ Z) ≤ 2 * load M R W F ∨ L.Atom Jᶜ T Z) := by
  let hit := ∃ Z, Whole (L.Atom Jᶜ T) Z ∧ L.CutCover N J r T Z ∧
      load M R W F ≤ 3 * load M R W (F ∩ Z) ∧
      (3 * load M R W (F ∩ Z) ≤ 2 * load M R W F ∨ L.Atom Jᶜ T Z)
  let done := fun Z => Whole (L.Atom Jᶜ T) Z ∧ L.CutCover N J r T Z ∧
    (2 * load M R W F < 3 * load M R W (F ∩ Z) → hit)
  have hd : done T := by
    apply h.build
    · intro Z hZ
      have hw : Whole (L.Atom Jᶜ T) Z := fun _ => hZ.whole
      have hc := CutCover.leaf hZ N r
      exact ⟨hw,hc,fun a => ⟨Z,hw,hc,by omega,.inr hZ⟩⟩
    intro X Y hx hy hd hc
    refine ⟨hx.1.union hy.1,hc,?_⟩
    intro hh
    by_cases hl₁ : 2 * load M R W F < 3 * load M R W (F ∩ X)
    · exact hx.2.2 hl₁
    by_cases hl₂ : 2 * load M R W F < 3 * load M R W (F ∩ Y)
    · exact hy.2.2 hl₂
    have hj := load_join M R W F hd
    by_cases hx' : load M R W F ≤ 3 * load M R W (F ∩ X)
    · exact ⟨X,hx.1,hx.2.1,hx',.inl (le_of_not_gt hl₁)⟩
    exact ⟨Y,hy.1,hy.2.1,by omega,.inl (le_of_not_gt hl₂)⟩
  apply hd.2.2
  rw [inter_eq_left.mpr hF]
  omega

variable [Fintype D] [DecidableEq D] [Nonempty E] [Nonempty D] [Nonempty α]
    {t : Arcs.Trial E α D} {p : Arcs.Pick E D} [DecidableEq V]

theorem construct (hd : L.Dual N) (hl : L.Local N) (hp : N.Picks p)
    (hc : ∀ X, (L.border X).card = 2*M.order X)
    (hk : 6000 ≤ K) (hw : W.card ≤ K+1)
    (ht : t.Valid N L p (height K) R.site W) :
    Framework M R K W L N (t.forest N p (height K)) (t.free N L (height K))
      (3 * height K) (2 * (2 * (3 * height K) + 1)) (budget (height K)) := by
  obtain ⟨l,h⟩ := Arcs.Trial.panels hd hl hp (height_pos hk) ht
  have hr := region_of_panels (R := R) h hd hc (b := budget (height K))
    (by unfold budget; omega) (by unfold budget; omega) (budget_le hk) hw ht.2.2
  have hs := Arcs.Trial.scaffold hd.right hp (height_pos hk) ht
  exact ⟨hr,hc,hs.rooted.forest,by unfold budget; omega,h.small,
    ht.2.1.assemble_cuts hs (t.marks_free N L _) hd hl (Arcs.Incident.tail _ _)⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PacketWhole
section
/-!
# Splitting the free graph without breaking a packet

An edge set C is a permitted separator if it lies in the global
forest and contains every internal edge crossing the chosen cut.
It may also contain edges which do not cross.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

open Radial.Arcs

theorem whole_iff :
    Whole (L.Atom Cᶜ T) S ↔ L.border S ∩ L.internalEdges univ T ⊆ C := by
  constructor
  · intro h e he
    obtain ⟨hb,ht,hh⟩ := mem_paid.mp he
    by_contra hn
    have hc := Residue.atSite L Cᶜ ht
    let Q := L.piece (L.internalEdges Cᶜ T) (L.tail e)
    have ht' : L.tail e ∈ Q := mem_own _ _ _
    have hh' : L.head e ∈ Q := (hc.move (mem_compl.mpr hn) ht hh).mp ht'
    apply hb
    rcases h Q (.inr hc) with hs|hs
    · exact iff_of_true (hs ht') (hs hh')
    exact iff_of_false (disjoint_left.mp hs ht') (disjoint_left.mp hs hh')
  intro h Q hq
  rcases hq with rfl|⟨x,hx,rfl⟩
  · exact .inl (empty_subset _)
  have he (e) (he : e ∈ L.internalEdges Cᶜ T) : L.tail e ∈ S ↔ L.head e ∈ S := by
    obtain ⟨he,ht⟩ := mem_inside.mp he
    by_contra hn
    exact mem_compl.mp he (h (mem_paid.mpr ⟨hn,ht⟩))
  by_cases hs : x ∈ S
  · exact .inl (piece_inside he hs)
  exact .inr (disjoint_left.mpr fun _ ht hy => hs (((mem_piece.mp ht) (· ∈ S) he).mpr hy))

theorem Whole.enlarge (h : Whole (L.Atom Cᶜ T) S) (hj : C ⊆ J) :
    Whole (L.Atom Jᶜ T) S :=
  whole_iff.mpr ((whole_iff.mp h).trans hj)

theorem Whole.thin (h : Whole (L.Atom Cᶜ T) S) (hc : C.card ≤ b)
    (ho : ∀ X, (L.border X).card = 2*M.order X) :
    Thin M b T S :=
  thin_of_tax ho ((card_le_card (whole_iff.mp h)).trans hc)

def separator (L : Arcs E α) (J : Finset E) (Q : Finset α) (H C : Finset E) :=
  J ∩ (L.border Q ∪ (H ∪ C))

theorem Framework.extract (h : Framework M R K W L N J T r m b)
    (hw : Whole (L.Atom Jᶜ T) S) (hc : L.CutCover N J r T S) :
    ∃ Q H C, L.Atom Jᶜ T Q ∧ N.ShortPath J r H ∧ N.ShortPath J r C ∧
      (separator L J Q H C).card ≤ b ∧ Whole (L.Atom (separator L J Q H C)ᶜ T) S := by
  obtain ⟨Q,H,C,hQ,hH,hC,hc⟩ := hc
  refine ⟨Q,H,C,hQ,hH,hC,?_,whole_iff.mpr (subset_inter (whole_iff.mp hw) hc)⟩
  have hq : (L.border Q).card ≤ m := by
    rcases hQ with rfl|hQ
    · simp [L.border_empty]
    exact h.small _ hQ
  have he := (card_union_le H C).trans (Nat.add_le_add hH.2.1 hC.2.1)
  have hw := h.room
  exact ((card_le_card inter_subset_right).trans (card_union_le _ _)).trans
    ((Nat.add_le_add hq he).trans (by omega))

end Planar.Tree.Medial.Packet
end

-- Planar.PacketChunks
section
/-!
# Listing components and paths using only vertex domains
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

open Radial.Arcs
variable {xs : List α} {ys : List D}

noncomputable def chunks (L : Arcs E α) (C : Finset E) (T : Finset α) (xs : List α) :=
  ∅ :: (xs.filter fun x => x ∈ T).map (L.piece (L.internalEdges Cᶜ T))

lemma mem_chunks (hx : ∀ x, x ∈ xs) :
    Q ∈ chunks L C T xs ↔ L.Atom Cᶜ T Q := by
  simp only [chunks,List.mem_cons,List.mem_map,List.mem_filter,hx,true_and,
    decide_eq_true_eq,Atom,Residue]
  exact or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => eq_comm)

lemma chunk_union (L : Arcs E α) (C : Finset E) (T : Finset α)
    (hx : ∀ x, x ∈ xs) : T ⊆ joinMasks (chunks L C T xs) := by
  intro x h
  exact mem_joinMasks.mpr ⟨_,(mem_chunks hx).mpr (.inr (Residue.atSite L Cᶜ h)),mem_own _ _ _⟩

noncomputable def routes (N : Arcs E D) (J : Finset E) (ys : List D) :=
  (ys ×ˢ ys).map fun v => N.forced J v.1 v.2

omit [Fintype E] in
lemma route_mem (hy : ∀ y, y ∈ ys) (ht : N.EdgeForest J)
    (h : N.ShortPath J r H) : H ∈ routes N J ys := by
  obtain ⟨hs,_,a,b,ha⟩ := h
  exact List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨hy _,hy _⟩,ht.forced hs ha⟩

noncomputable def covers (L : Arcs E α) (N : Arcs E D) (J : Finset E)
    (T : Finset α) (xs : List α) (ys : List D) :=
  let p := routes N J ys
  (chunks L J T xs ×ˢ (p ×ˢ p)).map fun a => separator L J a.1 a.2.1 a.2.2

theorem Framework.cover (h : Framework M R K W L N J T r m b)
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hw : Whole (L.Atom Jᶜ T) S) (hc : L.CutCover N J r T S) :
    ∃ C ∈ covers L N J T xs ys, C ⊆ J ∧ C.card ≤ b ∧ Whole (L.Atom Cᶜ T) S := by
  obtain ⟨Q,H,C,hQ,hH,hC,hb,hs⟩ := h.extract hw hc
  refine ⟨_,List.mem_map.mpr ⟨(Q,H,C),List.mem_product.mpr ⟨(mem_chunks hx).mpr hQ,
    List.mem_product.mpr ⟨route_mem hy h.tree hH,route_mem hy h.tree hC⟩⟩,rfl⟩,
    inter_subset_left,hb,hs⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PacketUseful
section
/-!
# A polynomial list contains a useful split in every large call

If the target cut divides the load evenly, each component left
after deleting the guessed cover lies on one side. Even a component
whose own boundary is expensive has load at most that of its side
plus the separator budget.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

open Radial.Arcs
variable {xs : List α} {ys : List D}

noncomputable def candidates (L : Arcs E α) (N : Arcs E D) (J : Finset E)
    (T : Finset α) (xs : List α) (ys : List D) :=
  chunks L J T xs ++
    (covers L N J T xs ys).flatMap fun C => options (chunks L C T xs)

structure Useful (M : Medial I) (R : I.Representatives) (W : Finset V)
    (atom : Finset α → Prop) (b : ℕ) (F S : Finset α) : Prop where
  whole : Whole atom S
  thin : Thin M b F S
  left : load M R W (F ∩ S) + 10*b ≤ load M R W F ∨ atom S
  right : load M R W (F \ S) + 10*b ≤ load M R W F

theorem chunk_estimate (ho : ∀ X, (L.border X).card = 2*M.order X)
    (hf : F ⊆ T) (hz : Whole (L.Atom Cᶜ T) S) (hc : C.card ≤ b)
    (he : 40*b < load M R W F)
    (hl : load M R W F ≤ 3 * load M R W (F ∩ S))
    (hr : 3 * load M R W (F ∩ S) ≤ 2 * load M R W F)
    (hq : L.Atom Cᶜ T Q) : load M R W (F ∩ Q) + 10*b ≤ load M R W F := by
  have hw : Whole (L.Atom Cᶜ T) Q := fun _ => hq.whole
  have ht := hw.thin hc ho
  have hs := load_parts R W ((hz.thin hc ho).restrict hf)
  rcases hz Q hq with h|h
  · have hb := load_parts R W (ht.restrict (inter_subset_left.trans hf : F ∩ S ⊆ T))
    rw [inter_assoc,inter_eq_right.mpr h] at hb
    omega
  have hb := load_parts R W (ht.restrict (sdiff_subset.trans hf : F \ S ⊆ T))
  have eq : (F \ S) ∩ Q = F ∩ Q := by
    ext x
    have hh : x ∈ Q → x ∉ S := fun hx => disjoint_left.mp h hx
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at hb
  omega

theorem Framework.useful [Nonempty D] (h : Framework M R K W L N J T r m b)
    (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hf : F ⊆ T) (he : 40*b < load M R W F) :
    ∃ S ∈ candidates L N J T xs ys, Useful M R W (L.Atom Jᶜ T) b F S := by
  obtain ⟨Z,hz,hd,hl,hr⟩ := h.descend hf (by omega)
  rcases hr with hr|hr
  · obtain ⟨C,hm,hc,hb,hw⟩ := h.cover hx hy hz hd
    have hh : ∀ X, L.Atom Cᶜ T X → load M R W (F ∩ X) + 10*b ≤ load M R W F :=
      fun X => chunk_estimate h.order hf hw hb he hl hr
    obtain ⟨S,hs,h₁,h₂⟩ := useful_prefix (hf.trans (chunk_union L C T hx)) he h.region.pos
      (fun X hX => hh X ((mem_chunks hx).mp hX))
    have hg : Whole (L.Atom Cᶜ T) S :=
      options_whole (fun _ hX _ => ((mem_chunks hx).mp hX).whole) _ hs
    have ht := (hg.thin hb h.order).restrict hf
    have := load_parts R W ht
    exact ⟨S,List.mem_append_right _ (List.mem_flatMap.mpr ⟨C,hm,hs⟩),
      hg.enlarge hc,ht,.inl h₂,by omega⟩
  have ht := (thin_of_tax h.order ((hd.size h.small).trans h.room)).restrict hf
  have := load_parts R W ht
  exact ⟨Z,List.mem_append_left _ ((mem_chunks hx).mpr hr),hz,ht,.inr hr,by omega⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PinChunks
section
/-!
# Listing packet masks and all forest paths
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}

open Planar.Tree.Medial.Packet
open scoped Classical
variable [∀ i, DecidableEq (E i)]

theorem Domain.eraseOne (e : Domain x E) (hf : Can x (fun i => e.subsetCode i (F i)))
    (hs : Can x (fun i => e.code i (s i))) :
    Can x (fun i => e.subsetCode i ((F i).erase (s i))) := by
  apply (e.diff hf (e.singleton hs)).congr
  intro i
  congr 1
  ext
  simp [and_comm]

namespace ArcAccess
theorem forced (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i)))
    (ha : Can x (fun i => v.code i (a i))) (hb : Can x (fun i => v.code i (b i))) :
    Can x (fun i => e.subsetCode i ((A i).forced (F i) (a i) (b i))) := by
  let d := e.pull Sigma.fst e.outer
  have hc := d.eraseOne (F := fun u : Σ i, E i => F u.1) (s := Sigma.snd) (e.lift hf) e.var
  have hh := (g.pull Sigma.fst e.outer).linked_test hc (e.lift ha) (e.lift hb)
  exact e.collectSet _ (((e.has hf).and hh.neg).congr (by intro i; rw [Arcs.forced,Finset.mem_filter]))

theorem paths (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) :
    Can x (fun i => pack (e.subsetCode i) (routes (A i) (F i) (v.rows i))) := by
  refine Uniform.map (f := fun i z => (A i).forced (F i) z.1 z.2)
    (b := e.subsetCode) ?_ (v.listed.product v.listed)
  apply Uniform.of_call
  intro Y y arg u hx hu
  unfold prodCode at hu
  exact (g.pull arg hx).forced (F := fun j => F (arg j))
    (a := fun j => (u j).1) (b := fun j => (u j).2) (hx.trans (hf.reindex arg)) hu.fst hu.snd

variable [∀ i, Fintype (E i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem chunks_code (g : ArcAccess e v A) (hf : Can x (fun i => e.subsetCode i (F i)))
    (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => pack (v.subsetCode i) (chunks (A i) (F i) (U i) (v.rows i))) := by
  have hl := v.listed.filterList (fun i a => Decidable.decide (a ∈ U i))
    (((v.has hu).reindex (fun u : Entry v.rows => ⟨u.arg,u.val⟩)).decide)
  apply v.emptySet.pair
  refine Uniform.map (f := fun i => (A i).piece ((A i).internalEdges (F i)ᶜ (U i)))
    (b := v.subsetCode) ?_ hl
  exact (g.pull Sigma.fst v.outer).piece_code (v.lift (g.internal_code (e.compl hf) hu)) v.var

end ArcAccess

theorem Domain.prefixMasks (v : Domain x V) [∀ i, DecidableEq (V i)]
    {ps : ∀ i, List (Finset (V i))}
    (hp : Can x (fun i => pack (v.subsetCode i) (ps i))) :
    Can x (fun i => pack (v.subsetCode i) (options (ps i))) := by
  let d := Domain.fin (hp.listLength.plus 1)
  have hc := (d.lift hp).takeList (n := fun j => j.2.val) d.var (fun j => Nat.lt_succ_iff.mp j.2.isLt)
  have hh := (v.pull Sigma.fst d.outer).joinMasks hc
  have hm := Uniform.map (b := v.subsetCode)
    (f := fun i (j : Fin ((ps i).length+1)) => Tree.Medial.joinMasks ((ps i).take j.val))
    hh d.listed
  exact (hp.append hm).congr (fun _ => (Pack.append _ _ _).symm)

end Planar.Stack
end

-- Planar.PacketReserve
section
/-!
# Which unfinished steps we may split or complete

A reserve is local to a single step and is used only in the proof.
A machine deciding whether to split only needs the load and the list
of packets.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

def Inside (atom : Finset α → Prop) (F : Finset α) := ∃ Q, atom Q ∧ F ⊆ Q

def Finish (M : Medial I) (R : I.Representatives) (W : Finset V)
    (atom : Finset α → Prop) (b : ℕ) (F : Finset α) :=
  load M R W F ≤ 40*b ∨ Inside atom F

def Reserve (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (atom : Finset α → Prop) (b : ℕ) (T U P F : Finset α) :=
  Task atom T U P F ∧ ∃ d : ℕ, 2 * M.order P + d ≤ 2*K+1 ∧
    2 * M.order (P ∪ F) + d ≤ 2*K+1 ∧ 2*b ≤ d ∧
    (load M R W F + 400*b ≤ 10*d ∨ Inside atom F)

theorem Region.initial (r : Region M R K W T atom b) (hp : M.Low K P)
    (hu : M.Low K (P ∪ U)) (ht : U \ P ⊆ T) :
    Reserve M R K W atom b T U P (U \ P) := by
  let F := U \ P
  have he : P ∪ F = P ∪ U := by
    ext x
    simp only [F,mem_union,mem_sdiff]
    tauto
  have hh : Task atom T U P F := by
    refine ⟨subset_inter ht sdiff_subset,
      Finset.disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hy).2 hx),?_⟩
    intro Q _ _
    rw [he]
    exact inter_subset_left.trans subset_union_right
  have hf : M.order F ≤ M.order (P ∪ U) + M.order P := by
    have eq : F = (P ∪ U) \ P := by
      ext x
      simp only [F,mem_sdiff,mem_union]
      tauto
    rw [eq]
    exact difference _ _ _
  have := R.mass_le W F
  have := r.size
  have := r.width
  have := r.pos
  unfold Low lowLimit at hp hu
  refine ⟨hh,2*K+1 - 2*lowLimit K,?_,?_,?_,.inl ?_⟩
  · unfold lowLimit; omega
  · change 2*M.order (P ∪ F) + _ ≤ _
    rw [he]
    unfold lowLimit
    omega
  · unfold lowLimit; omega
  · change load M R W F + _ ≤ _
    unfold load lowLimit
    omega

variable [DecidableEq V]

noncomputable abbrev goalModel (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (T U : Finset α) :=
  M.progressModel K (fun D => M.Low K D ∧ M.order D + R.mass W D ≤ K) (T ∩ U)

def Legal (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (T U P Z : Finset α) :=
  (goalModel M R K W T U).permit (Z \ P) ∧ (goalModel M R K W T U).step P Z

theorem legal_step (h : Task atom T U P F) (hf : F ⊆ A) (hs : A ⊆ T ∩ U)
    (hl : M.Low K A) (hm : M.order A + R.mass W A ≤ K)
    (hb : M.order P + M.order F + M.order (P ∪ F) ≤ 2*K+1) :
    Legal M R K W T U P (P ∪ F) := by
  refine ⟨⟨A,?_,hs,hl,hm⟩,affordable h.free hb⟩
  intro x hx
  exact hf ((mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)

theorem Region.legal_packet (r : Region M R K W T atom b) (h : Task atom T U P F)
    (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z)
    (hq : atom Q) (hf : F ⊆ Q) (hp : 2*M.order P + 2*b ≤ 2*K+1) :
    F.Nonempty → Legal M R K W T U P (P ∪ F) := by
  rintro ⟨x,hx⟩
  have hn : ¬ Disjoint F Q := fun hn => disjoint_left.mp hn hx (hf hx)
  obtain ⟨hs,ho,hw⟩ := r.atoms Q hq
  have h₀ : F ⊆ U ∩ Q := subset_inter (h.sub.trans inter_subset_right) hf
  have h₁ : U ∩ Q ⊆ T ∩ U := subset_inter (inter_subset_right.trans hs) inter_subset_left
  have h₂ : M.order (U ∩ Q) ≤ b := by
    have := minimum_addition hm Q hs
    have := M.submod U Q
    omega
  have h₃ := R.mass_mono W (show U ∩ Q ⊆ Q from inter_subset_right)
  have he : P ∪ (U ∩ Q) = P ∪ F :=
    Subset.antisymm (union_subset subset_union_left (h.finishes Q hq hn))
      (union_subset_union (Finset.Subset.refl _) h₀)
  have h₄ : (U ∩ Q) \ (P ∩ (U ∩ Q)) = F := by
    ext x
    have hx : x ∈ F → x ∈ U ∩ Q := fun e => h₀ e
    have hy : x ∈ U ∩ Q → x ∈ P ∨ x ∈ F := fun e => mem_union.mp (h.finishes Q hq hn e)
    have hz : x ∈ F → x ∉ P := fun e => disjoint_left.mp h.free.symm e
    simp only [mem_sdiff,mem_inter] at *
    tauto
  have hd := difference M (U ∩ Q) (P ∩ (U ∩ Q))
  rw [h₄] at hd
  have hc := M.submod P (U ∩ Q)
  rw [he] at hc
  have := r.size
  have := r.pos
  have := r.width
  exact legal_step h h₀ h₁ (by unfold Medial.Low lowLimit; omega) (by omega) (by omega)

theorem Reserve.complete (h : Reserve M R K W atom b T U P F)
    (r : Region M R K W T atom b) (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z)
    (he : F.Nonempty) (hf : Finish M R W atom b F) :
    Legal M R K W T U P (P ∪ F) := by
  obtain ⟨ht,d,hp,hz,hd,hl⟩ := h
  by_cases hi : Inside atom F
  · obtain ⟨Q,hq,hs⟩ := hi
    exact r.legal_packet ht hm hq hs (by omega) he
  have hc := hl.resolve_right hi
  have hw := hf.resolve_right hi
  have := r.width
  unfold load at hc hw
  exact legal_step ht (Finset.Subset.refl _) ht.sub (by unfold Medial.Low lowLimit; omega)
    (by omega) (by omega)

end Planar.Tree.Medial.Packet
end

-- Planar.PinSplit
section
/-!
# Tests on an encoded packet region
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}

structure SplitAccess (a : MedialAccess x M R K W) (e : Domain x E) (d : Domain x D)
    (A : ∀ i, Arcs (E i) (V i)) (B : ∀ i, Arcs (E i) (D i))
    (F : ∀ i, Finset (E i)) (T : ∀ i, Finset (V i)) (b : X → ℕ) : Prop where
  ordinary : ArcAccess e a.inc.sites A
  radial : ArcAccess e d B
  forest : Can x (fun i => e.subsetCode i (F i))
  sites : Can x (fun i => a.inc.sites.subsetCode i (T i))
  budget : Can x (fun i => unary (b i))
  valid : ∀ i, ∃ r m, Framework (M i) (R i) (K i) (W i)
    (A i) (B i) (F i) (T i) r m (b i)

theorem MedialAccess.load_code (a : MedialAccess x M R K W)
    (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Can x (fun i => unary (load (M i) (R i) (W i) (U i))) :=
  (a.order hu).unary_add (a.mass hu)

namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c in
theorem pull (arg : Y → X) (hx : Can y (fun j => x (arg j))) :
    SplitAccess (a.pull arg hx) (e.pull arg hx) (d.pull arg hx)
      (fun j => A (arg j)) (fun j => B (arg j)) (fun j => F (arg j))
      (fun j => T (arg j)) (fun j => b (arg j)) where
  ordinary := c.ordinary.pull arg hx
  radial := c.radial.pull arg hx
  forest := hx.trans (c.forest.reindex arg)
  sites := hx.trans (c.sites.reindex arg)
  budget := hx.trans (c.budget.reindex arg)
  valid := fun j => c.valid (arg j)

include c

theorem region (i : X) :
    Region (M i) (R i) (K i) (W i) (T i) ((A i).Atom (F i)ᶜ (T i)) (b i) := by
  obtain ⟨_,_,h⟩ := c.valid i
  exact h.region

theorem atom_test (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Decides x (fun i => (A i).Atom (F i)ᶜ (T i) (U i)) := by
  let v := a.inc.sites
  exact (Decides.mem (repr := v.subsetCode) (a := U)
    v.subsetCode_injective hu (c.ordinary.chunks_code c.forest c.sites)).congr
      (fun i => mem_chunks (v.covers i))

theorem inside_test (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Decides x (fun i => Inside ((A i).Atom (F i)ᶜ (T i)) (U i)) := by
  let v := a.inc.sites
  let l := fun i => chunks (A i) (F i) (T i) (v.rows i)
  have hc := (v.pull (fun u : Entry l => u.arg) (Can.outer x v.subsetCode l)).subset
    (S := fun u : Entry l => U u.arg) (T := fun u : Entry l => u.val)
    (hu.inEntry v.subsetCode l) (Can.item x v.subsetCode l)
  exact (Decides.exists_mem (c.ordinary.chunks_code c.forest c.sites)
    (fun i Z => U i ⊆ Z) hc).congr
    (fun i => exists_congr fun _ => and_congr_left' (mem_chunks (v.covers i)))

theorem finish_test (hu : Can x (fun i => a.inc.sites.subsetCode i (U i))) :
    Decides x (fun i => Finish (M i) (R i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i) (U i)) :=
  ((a.load_code hu).testLe (c.budget.scale 40)).or (c.inside_test hu)

end SplitAccess

end Planar.Stack
end

-- Planar.PacketDivide
section
/-!
# Splitting a deferred step

The two new steps inherit independent reserves. Strict progress in
each child follows from the numerical drop or a terminal packet.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

def middle (M : Medial I) (P F S : Finset α) :=
  if M.order (P ∪ (F ∩ S)) ≤ M.order (P ∪ (F \ S))
  then P ∪ (F ∩ S) else P ∪ (F \ S)

theorem Useful.proper (h : Useful M R W atom b F S) (hp : 0 < b)
    (hn : ¬ Finish M R W atom b F) :
    (F ∩ S).Nonempty ∧ (F \ S).Nonempty := by
  constructor
  · by_contra ht
    have hh := split F S
    rw [not_nonempty_iff_eq_empty.mp ht,empty_union] at hh
    have := h.right
    rw [hh] at this
    omega
  by_contra ht
  have hh := split F S
  rw [not_nonempty_iff_eq_empty.mp ht,union_empty] at hh
  rcases h.left with he|he
  · rw [hh] at he
    omega
  exact hn (.inr ⟨S,he,inter_eq_left.mp hh⟩)

theorem Reserve.divide (h : Reserve M R K W atom b T U P F)
    (hr : M.Realizes es) (hp : 0 < b)
    (hn : ¬ Finish M R W atom b F) (hu : Useful M R W atom b F S) :
    ∃ X Y : Finset α, X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y = F ∧ middle M P F S = P ∪ X ∧
      Reserve M R K W atom b T U P X ∧ Reserve M R K W atom b T U (P ∪ X) Y := by
  obtain ⟨ht,d,h₀,h₁,_,hl⟩ := h
  have hh := hl.resolve_right (fun hi => hn (.inr hi))
  have hl := hu.left
  have hq := hu.right
  have hs := hu.whole
  have he := split F S
  have hd := apart F S
  have hb (P' : Finset α) (hp' : P ⊆ P') (hd : Disjoint P' (F ∩ S))
      (ha : 2*M.order P' + (d-b) ≤ 2*K+1)
      (hz : 2*M.order (P' ∪ (F ∩ S)) + (d-b) ≤ 2*K+1) :
      Reserve M R K W atom b T U P' (F ∩ S) := by
    refine ⟨ht.inter hs hp' hd,d-b,ha,hz,by omega,?_⟩
    rcases hl with h|h
    · exact .inl (by omega)
    exact .inr ⟨S,h,inter_subset_right⟩
  have hc (P' : Finset α) (hp' : P ⊆ P') (hd : Disjoint P' (F \ S))
      (ha : 2*M.order P' + (d-b) ≤ 2*K+1)
      (hz : 2*M.order (P' ∪ (F \ S)) + (d-b) ≤ 2*K+1) :
      Reserve M R K W atom b T U P' (F \ S) :=
    ⟨ht.diff hs hp' hd,d-b,ha,hz,by omega,.inl (by omega)⟩
  have d₁ : Disjoint P (F ∩ S) := Disjoint.mono_right inter_subset_left ht.free
  have d₂ : Disjoint P (F \ S) := Disjoint.mono_right sdiff_subset ht.free
  have ⟨hx,hy⟩ := hu.proper hp hn
  have := cheaper hr ht.free hu.thin
  unfold middle
  split
  · exact ⟨_,_,hx,hy,he,rfl,hb P (Finset.Subset.refl _) d₁ (by omega) (by omega),
      hc (P ∪ (F ∩ S)) subset_union_left (Finset.disjoint_union_left.mpr ⟨d₂,hd⟩)
        (by omega) (by rw [union_assoc,he]; omega)⟩
  · have eq := (union_comm _ _).trans he
    exact ⟨_,_,hy,hx,eq,rfl,hc P (Finset.Subset.refl _) d₂ (by omega) (by omega),
      hb (P ∪ (F \ S)) subset_union_left (Finset.disjoint_union_left.mpr ⟨d₁,hd.symm⟩)
        (by omega) (by rw [union_assoc,eq]; omega)⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PinUseful
section
/-!
# Deciding whether a split is useful
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}
namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c

theorem whole_test (hs : Can x (fun i => a.inc.sites.subsetCode i (S i))) :
    Decides x (fun i => Whole ((A i).Atom (F i)ᶜ (T i)) (S i)) := by
  have hh := c.ordinary.internal_code e.univSet c.sites
  exact (e.subset (e.inter (c.ordinary.border_code hs) hh) c.forest).congr
    (fun _ => whole_iff.symm)

theorem useful_test (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (hs : Can x (fun i => a.inc.sites.subsetCode i (S i))) :
    Decides x (fun i => Useful (M i) (R i) (W i)
      ((A i).Atom (F i)ᶜ (T i)) (b i) (Z i) (S i)) := by
  let v := a.inc.sites
  have h₁ := v.inter hz hs
  have h₂ := v.diff hz hs
  have ht := ((a.order h₁).unary_add (a.order h₂)).testLe ((a.order hz).unary_add c.budget)
  have hl := (((a.load_code h₁).unary_add (c.budget.scale 10)).testLe
    (a.load_code hz)).or (c.atom_test hs)
  have hr := ((a.load_code h₂).unary_add (c.budget.scale 10)).testLe (a.load_code hz)
  apply ((c.whole_test hs).and (ht.and (hl.and hr))).congr
  intro i
  exact ⟨fun ⟨h₁,h₂,h₃,h₄⟩ => ⟨h₁,h₂,h₃,h₄⟩,fun h => ⟨h.whole,h.thin,h.left,h.right⟩⟩

end SplitAccess

theorem MedialAccess.middle_code (a : MedialAccess x M R K W)
    (hp : Can x (fun i => a.inc.sites.subsetCode i (P i)))
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (hs : Can x (fun i => a.inc.sites.subsetCode i (S i))) :
    Can x (fun i => a.inc.sites.subsetCode i (middle (M i) (P i) (Z i) (S i))) := by
  let v := a.inc.sites
  have hl := v.union hp (v.inter hz hs)
  have hr := v.union hp (v.diff hz hs)
  apply (((a.order hl).testLe (a.order hr)).ite hl hr).congr
  intro i
  unfold middle
  split <;> rfl

end Planar.Stack
end

-- Planar.PinCandidates
section
/-!
# Computing the complete list of candidate cuts
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
    {a b : ∀ i, V i} {s : ∀ i, E i}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}

open Planar.Tree.Medial.Packet
variable [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

namespace ArcAccess
omit [∀ i, Fintype (V i)] in
theorem separate_code (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i))) :
    Uniform x (fun i => prodCode (v.subsetCode i) (prodCode (e.subsetCode i) (e.subsetCode i)))
      (fun i z => e.subsetCode i (separator (A i) (F i) z.1 z.2.1 z.2.2)) := by
  apply Uniform.of_call
  intro Y y arg u hx hv
  unfold prodCode at hv
  let t := e.pull arg hx
  have hb := (g.pull arg hx).border_code (U := fun j => (u j).1) hv.fst
  have hq := t.union (S := fun j => (u j).2.1) (T := fun j => (u j).2.2) hv.snd.fst hv.snd.snd
  exact t.inter (S := fun j => F (arg j)) (hx.trans (hf.reindex arg)) (t.union hb hq)

omit [∀ i, Fintype (V i)] in
theorem separate_lists (g : ArcAccess e v A)
    (hf : Can x (fun i => e.subsetCode i (F i)))
    {qs : ∀ i, List (Finset (V i))} {ps : ∀ i, List (Finset (E i))}
    (hc : Can x (fun i => pack (v.subsetCode i) (qs i)))
    (hp : Can x (fun i => pack (e.subsetCode i) (ps i))) :
    Can x (fun i => pack (e.subsetCode i)
      ((qs i ×ˢ (ps i ×ˢ ps i)).map fun z => separator (A i) (F i) z.1 z.2.1 z.2.2)) :=
  Uniform.map (x := x)
    (A := fun i => Finset (V i) × Finset (E i) × Finset (E i))
    (B := fun i => Finset (E i))
    (a := fun i => prodCode (v.subsetCode i) (prodCode (e.subsetCode i) (e.subsetCode i)))
    (b := e.subsetCode) (l := fun i => qs i ×ˢ (ps i ×ˢ ps i))
    (f := fun i z => separator (A i) (F i) z.1 z.2.1 z.2.2)
    (g.separate_code hf) (hc.product (hp.product hp))

set_option maxHeartbeats 170000 in
theorem cover_list (g : ArcAccess e v A) (b : ArcAccess e d B)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => pack (e.subsetCode i)
      (covers (A i) (B i) (F i) (U i) (v.rows i) (d.rows i))) := by
  have h := g.separate_lists hf (g.chunks_code hf hu) (b.paths hf)
  apply h.congr
  intro i
  rw [covers]

set_option maxHeartbeats 650000 in
theorem candidates_code (g : ArcAccess e v A) (b : ArcAccess e d B)
    (hf : Can x (fun i => e.subsetCode i (F i))) (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => pack (v.subsetCode i)
      (candidates (A i) (B i) (F i) (U i) (v.rows i) (d.rows i))) := by
  let L := fun i => covers (A i) (B i) (F i) (U i) (v.rows i) (d.rows i)
  let f := fun u : Entry L => u.arg
  have hx := Can.outer x e.subsetCode L
  have hc := (g.pull f hx).chunks_code (F := fun u : Entry L => u.val) (U := fun u : Entry L => U u.arg)
    (Can.item x e.subsetCode L) (hu.inEntry e.subsetCode L)
  have hh := (v.pull f hx).prefixMasks hc
  have hl := (g.cover_list b hf hu).flatMapList v.subsetCode
    (fun i C => options (chunks (A i) C (U i) (v.rows i))) hh
  exact ((g.chunks_code hf hu).append hl).congr (fun _ => (Pack.append _ _ _).symm)

end ArcAccess

end Planar.Stack
end

-- Planar.PinSelect
section
/-!
# Selecting a useful split on demand
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}
namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c

theorem select_cut [∀ i, Nonempty (D i)]
    (hz : Can x (fun i => a.inc.sites.subsetCode i (Z i)))
    (hs : ∀ i, Z i ⊆ T i)
    (hl : ∀ i, 40*b i < load (M i) (R i) (W i) (Z i)) :
    Produces x a.inc.sites.subsetCode (fun i S =>
      Useful (M i) (R i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i) (Z i) S) := by
  let v := a.inc.sites
  let l := fun i => candidates (A i) (B i) (F i) (T i) (v.rows i) (d.rows i)
  let f := fun u : Entry l => u.arg
  have hc := (c.pull f (Can.outer x v.subsetCode l)).useful_test
    (Z := fun u : Entry l => Z (f u)) (S := fun u : Entry l => u.val)
    (hz.inEntry v.subsetCode l) (Can.item x v.subsetCode l)
  have he (i) : ∃ S ∈ l i,
      Useful (M i) (R i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i) (Z i) S := by
    obtain ⟨_,_,h⟩ := c.valid i
    exact h.useful (v.covers i) (d.covers i) (hs i) (hl i)
  obtain ⟨s,hw,hg⟩ := (c.ordinary.candidates_code c.radial c.forest c.sites).chooseEntry
    (fun i => Useful (M i) (R i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i) (Z i)) hc he
  exact ⟨s,hg,fun i => (hw i).2⟩

end SplitAccess

end Planar.Stack
end

-- Planar.PacketStage
section
/-!
# A sequence of steps with decreasing bounds on unfinished movements

Each parallel pass replaces a deferred edge by two steps. The list
always has length at most the number of sites.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

structure Ready (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (atom : Finset α → Prop) (b : ℕ) (T U : Finset α) (k : ℕ) (P Q : Finset α) : Prop where
  room : Reserve M R K W atom b T U P (Q \ P)
  bound : Finish M R W atom b (Q \ P) ∨ (Q \ P).card ≤ k

def silent (α : Type*) : Model α Prop := ⟨fun _ => True,fun _ _ => True⟩

structure Stage (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset V)
    (atom : Finset α → Prop) (b : ℕ) (T U : Finset α) (k : ℕ)
    (P Q : Finset α) (p : List (Step α)) : Prop where
  chain : (silent α).Passage P Q p
  works : ∀ e ∈ p, Ready M R K W atom b T U k e.1 e.2

variable {k j : ℕ} {p q : List (Step α)}

theorem Stage.single (ht : P ⊂ Q) (hc : Ready M R K W atom b T U k P Q) :
    Stage M R K W atom b T U k P Q [(P,Q)] := by
  refine ⟨.single ht trivial,?_⟩
  intro e he
  rw [List.mem_singleton.mp he]
  exact hc

theorem Stage.append (hp : Stage M R K W atom b T U k P X p)
    (hq : Stage M R K W atom b T U k X Q q) :
    Stage M R K W atom b T U k P Q (p ++ q) :=
  ⟨hp.chain.append hq.chain,fun e he =>
    (List.mem_append.mp he).elim (hp.works e) (hq.works e)⟩

theorem Stage.replace (h : Stage M R K W atom b T U k P Q p)
    {f : Step α → List (Step α)}
    (hf : ∀ e ∈ p, Stage M R K W atom b T U j e.1 e.2 (f e)) :
    Stage M R K W atom b T U j P Q (p.flatMap f) := by
  have hp := h.chain
  clear h
  induction hp with
  | nil => exact ⟨.nil _,by simp⟩
  | cons _ _ _ ih =>
    rw [List.flatMap_cons]
    exact (hf _ List.mem_cons_self).append (ih (fun e he => hf _ (List.mem_cons_of_mem _ he)))

def initialList (P U : Finset α) : List (Step α) :=
  if U ⊆ P then [] else [(P,P ∪ U)]

theorem Region.start (r : Region M R K W T atom b) (hp : M.Low K P)
    (hu : M.Low K (P ∪ U)) (ht : U \ P ⊆ T) :
    Stage M R K W atom b T U (Fintype.card α) P (P ∪ U) (initialList P U) := by
  unfold initialList
  split
  next h =>
    rw [union_eq_left.mpr h]
    exact ⟨.nil _,by simp⟩
  next h =>
    refine Stage.single ⟨subset_union_left,fun hh => h (subset_union_right.trans hh)⟩
      ⟨?_,.inr (card_le_univ _)⟩
    have he : (P ∪ U) \ P = U \ P := by
      ext
      simp only [mem_sdiff,mem_union]
      tauto
    rw [he]
    exact r.initial hp hu ht

omit [Fintype V] [Fintype α] in
lemma add_part (h : Disjoint P F) (hn : F.Nonempty) :
    P ⊂ P ∪ F ∧ (P ∪ F) \ P = F := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨⟨subset_union_left,fun hh =>
    disjoint_left.mp h (hh (mem_union_right _ hx)) hx⟩,?_⟩
  ext y
  have hh : y ∈ F → y ∉ P := fun e => disjoint_left.mp h.symm e
  simp only [mem_sdiff,mem_union]
  tauto

omit [Fintype V] [Fintype α] in
lemma join_gap (h : P ⊆ Q) : P ∪ (Q \ P) = Q := by
  ext x
  have hh : x ∈ P → x ∈ Q := fun e => h e
  simp only [mem_sdiff,mem_union]
  tauto

theorem Stage.complete [DecidableEq V] (h : Stage M R K W atom b T U 0 P Q p)
    (r : Region M R K W T atom b) (hm : ∀ Z, AgreesOff T U Z → M.order U ≤ M.order Z) :
    (goalModel M R K W T U).Passage P Q p ∧ (goalModel M R K W T U).Under id p := by
  rcases h with ⟨hp,hq⟩
  induction hp with
  | nil => exact ⟨.nil _,Model.under_nil⟩
  | @cons A B C l ht _ _ ih =>
    have hn : (B \ A).Nonempty := sdiff_nonempty.mpr ht.2
    have hr : Ready M R K W atom b T U 0 A B := hq _ List.mem_cons_self
    have hh := hr.room.complete r hm hn
      (hr.bound.resolve_right (Nat.not_le.mpr (card_pos.mpr hn)))
    rw [join_gap ht.1] at hh
    have ⟨hc,hu⟩ := ih (fun e he => hq e (List.mem_cons_of_mem _ he))
    exact ⟨.cons ht hh.1 hc,Model.under_cons.mpr ⟨hh.2,hu⟩⟩

end Planar.Tree.Medial.Packet
end

-- Planar.PacketRefine
section
/-!
# Refining one step of the list

Each new movement omits one or more sites of the old one. The bound
counts remaining rounds and takes the value zero after saturation.
-/

namespace Planar.Tree.Medial.Packet
open Finset Sweep

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {I : Incidence G α} {M : Medial I}
    {X Y S T A B F P Q U : Finset α} {K b : ℕ} {es : Demand.Edges α}
    {R : I.Representatives} {W : Finset V} {atom : Finset α → Prop}

open Radial

variable {E D : Type*} [Fintype E] [DecidableEq E] {L : Arcs E α} {N : Arcs E D}
    {J H C : Finset E} {r m : ℕ} {l : α → ℕ}

variable {k : ℕ}

theorem Ready.stay (h : Ready M R K W atom b T U k P Q) (ht : P ⊂ Q)
    (hf : Finish M R W atom b (Q \ P)) :
    Stage M R K W atom b T U (k-1) P Q [(P,Q)] :=
  Stage.single ht ⟨h.room,.inl hf⟩

omit [Fintype V] [Fintype α] in
lemma card_strict (he : X ∪ Y = F) (h : Disjoint X Y) (hx : X.Nonempty)
    (hy : Y.Nonempty) (hf : F.card ≤ k) :
    X.card ≤ k-1 ∧ Y.card ≤ k-1 := by
  have ha := card_pos.mpr hx
  have hb := card_pos.mpr hy
  rw [← he,card_union_of_disjoint h] at hf
  omega

theorem Ready.advance (h : Ready M R K W atom b T U k P Q) (ht : P ⊂ Q)
    (hr : M.Realizes es) (hp : 0 < b)
    (hn : ¬ Finish M R W atom b (Q \ P)) (hu : Useful M R W atom b (Q \ P) S) :
    let C := middle M P (Q \ P) S
    Stage M R K W atom b T U (k-1) P Q [(P,C),(C,Q)] := by
  obtain ⟨X,Y,hx,hy,he,hm,h₁,h₂⟩ := h.room.divide hr hp hn hu
  have hd := (disjoint_union_left.mp h₂.1.free).2
  obtain ⟨h₃,h₄⟩ := card_strict he hd hx hy (h.bound.resolve_left hn)
  have heq : P ∪ X ∪ Y = Q := by rw [union_assoc,he,join_gap ht.1]
  obtain ⟨hq,hf⟩ := add_part h₁.1.free hx
  obtain ⟨hz,hg⟩ := add_part h₂.1.free hy
  rw [heq] at hz hg
  have hl : Ready M R K W atom b T U (k-1) P (P ∪ X) := by
    constructor <;> rw [hf]
    · exact h₁
    · exact .inr h₃
  have hw : Ready M R K W atom b T U (k-1) (P ∪ X) Q := by
    constructor <;> rw [hg]
    · exact h₂
    · exact .inr h₄
  dsimp only
  rw [hm]
  exact (Stage.single hq hl).append (Stage.single hz hw)

end Planar.Tree.Medial.Packet
end

-- Planar.PinAdvance
section
/-!
# Refining each pending movement in polynomial time
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}
namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c

theorem advance [∀ i, Nonempty (D i)]
    (hp : Can x (fun i => a.inc.sites.subsetCode i (P i)))
    (hq : Can x (fun i => a.inc.sites.subsetCode i (Q i)))
    (ht : ∀ i, P i ⊂ Q i)
    (hr : ∀ i, Ready (M i) (R i) (K i) (W i)
      ((A i).Atom (F i)ᶜ (T i)) (b i) (T i) (U i) (k i) (P i) (Q i)) :
    Produces x (fun i => pack (a.inc.sites.stepCode i)) (fun i =>
      Stage (M i) (R i) (K i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i)
        (T i) (U i) (k i - 1) (P i) (Q i)) := by
  let v := a.inc.sites
  let Z := fun i => Q i \ P i
  let test := fun i => Finish (M i) (R i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i) (Z i)
  have hz := v.diff hq hp
  apply Produces.branch (test := test) (c.finish_test hz)
  · exact ⟨fun u => [(P u,Q u)],
      (((hp.pair hq).pair (Can.const x [])).reindex Subtype.val),
      fun u => (hr u).stay (ht u) u.property⟩
  let f := fun u : {i // ¬ test i} => u.val
  obtain ⟨S,hs,hh⟩ := (c.pull f (Can.refl _)).select_cut (Z := fun u => Z (f u))
    (hz.reindex f) (fun u => (hr (f u)).room.1.sub.trans Finset.inter_subset_left)
    (fun u => lt_of_not_ge (fun hl => u.property (.inl hl)))
  have hm := (a.pull f (Can.refl _)).middle_code
    (P := fun u => P (f u)) (Z := fun u => Z (f u)) (S := S)
    (hp.reindex f) (hz.reindex f) hs
  let C := fun u => middle (M (f u)) (P (f u)) (Z (f u)) (S u)
  exact ⟨fun u => [(P (f u),C u),(C u,Q (f u))],
    ((hp.reindex f).pair hm).pair ((hm.pair (hq.reindex f)).pair (Can.const _ [])),
    fun u => (hr (f u)).advance (ht (f u)) (a.real (f u)) (c.region (f u)).pos
      u.property (hh u)⟩

end SplitAccess

end Planar.Stack
end

-- Planar.PinRound
section
/-!
# Refining a whole list at once
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}
namespace SplitAccess
variable (c : SplitAccess a e d A B F T b)

include c

theorem round [∀ i, Nonempty (D i)] {l : ∀ i, List (Sweep.Step (V i))}
    (hl : Can x (fun i => pack (a.inc.sites.stepCode i) (l i)))
    (hw : ∀ i, Stage (M i) (R i) (K i) (W i)
      ((A i).Atom (F i)ᶜ (T i)) (b i) (T i) (U i) (k i) (P i) (Q i) (l i)) :
    Produces x (fun i => pack (a.inc.sites.stepCode i)) (fun i =>
      Stage (M i) (R i) (K i) (W i) ((A i).Atom (F i)ᶜ (T i)) (b i)
        (T i) (U i) (k i - 1) (P i) (Q i)) := by
  let v := a.inc.sites
  let f := fun u : Entry l => u.arg
  have hc := Can.item x v.stepCode l
  unfold Domain.stepCode prodCode at hc
  obtain ⟨g,hg,hvalid⟩ := (c.pull f (Can.outer x v.stepCode l)).advance
    (P := fun u : Entry l => u.val.1) (Q := fun u : Entry l => u.val.2)
    (U := fun u => U (f u)) (k := fun u => k (f u)) hc.fst hc.snd
    (fun u => ((hw (f u)).chain.mem u.mem).2.1)
    (fun u => (hw (f u)).works u.val u.mem)
  let r : ∀ i, Sweep.Step (V i) → List (Sweep.Step (V i)) := fun i (z : Sweep.Step (V i)) => if h : z ∈ l i then g ⟨i,z,h⟩ else []
  refine ⟨fun i => (l i).flatMap (r i),hl.flatMapList _ r ?_,?_⟩
  · apply hg.congr
    intro u
    dsimp only [r]
    rw [dif_pos u.mem]
    rfl
  · intro i
    apply (hw i).replace
    intro z h
    simpa only [r,dif_pos h] using hvalid ⟨i,z,h⟩

end SplitAccess

end Planar.Stack
end

-- Planar.PinPending
section
/-!
# Encoding a partially expanded passage

The rank is a proof parameter. Neither the rank nor the reserves
appear in the binary word.
-/

namespace Planar.Stack
open Tree.Radial Tree.Radial.Arcs

variable {X Y : Type} {x : X → Word} {y : Y → Word} {E V : X → Type}
    {A : ∀ i, Arcs (E i) (V i)} {e : Domain x E} {v : Domain x V}
    {F : ∀ i, Finset (E i)} {U : ∀ i, Finset (V i)} {n : X → ℕ}
variable {D : X → Type} {d : Domain x D} {B : ∀ i, Arcs (E i) (D i)}
    {t : ∀ i, Trial (E i) (V i) (D i)} {p : ∀ i, Arcs.Pick (E i) (D i)}
    {h : X → ℕ} {u : ∀ i, D i}
variable [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

open Planar.Tree Planar.Tree.Medial
variable {G : ∀ i, SimpleGraph (Fin (n i))} {I : ∀ i, Incidence (G i) (V i)}
    {R : ∀ i, (I i).Representatives} {W : ∀ i, Finset (Fin (n i))}
    {K : X → ℕ} {M : ∀ i, Medial (I i)}
    {L : ∀ i, List (Trial (E i) (V i) (D i))}

open Planar.Tree.Medial.Packet
variable {a : MedialAccess x M R K W} {P Q S T Z : ∀ i, Finset (V i)} {b k : X → ℕ}

omit [∀ i, DecidableEq (V i)] in
open Planar.Stack.Bound in
theorem Domain.step_space (v : Domain x V) :
    ∃ p : Bound, ∀ i (l : List (Sweep.Step (V i))), l.length ≤ Fintype.card (V i) →
      (pack (v.stepCode i) l).length ≤ p (x i).length := by
  obtain ⟨b,hb⟩ := v.listed.length
  obtain ⟨n,hn⟩ := v.count.unary_bound
  refine ⟨n * (2 * (3*b+1) + 1),?_⟩
  intro i l hl
  have hh (e : Sweep.Step (V i)) : (v.stepCode i e).length ≤ 3*b (x i).length+1 := by
    have : (v.subsetCode i e.1).length ≤ b (x i).length := (v.table_le i _).trans (hb i)
    have : (v.subsetCode i e.2).length ≤ b (x i).length := (v.table_le i _).trans (hb i)
    unfold stepCode prodCode
    rw [length_pair]
    omega
  exact (Pack.upper _ _ _ (fun z _ => hh z)).trans (Nat.mul_le_mul_right _ (hl.trans (hn i)))

omit [∀ i, Fintype (V i)] in
theorem Domain.initial_code (v : Domain x V)
    (hp : Can x (fun i => v.subsetCode i (P i)))
    (hu : Can x (fun i => v.subsetCode i (U i))) :
    Can x (fun i => pack (v.stepCode i) (initialList (P i) (U i))) := by
  have hs := (hp.pair (v.union hp hu)).pair (Can.const x [])
  apply ((v.subset hu hp).ite (Can.const x []) hs).congr
  intro i
  unfold initialList
  split <;> rfl

structure Pending {V G : Type} [Fintype V] [Fintype G] [DecidableEq V]
    {H : SimpleGraph G} {I : Incidence H V}
    (M : Medial I) (R : I.Representatives) (K : ℕ) (W : Finset G)
    (atom : Finset V → Prop) (b : ℕ) (T U P : Finset V) where
  rank : ℕ
  steps : List (Sweep.Step V)
  valid : Stage M R K W atom b T U rank P (P ∪ U) steps

end Planar.Stack
end
