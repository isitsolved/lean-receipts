import HeZhangSphere.Branch222FractionalCutLayers

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def bandBlack (e : Edge G) : Fin n :=
  if P.part (src G e) then dst G e else src G e

/-- The high side of an original selected edge belongs to the strict
upper component of the indicated site at the integer threshold. -/
def EdgeInUpperComponent (k : ℕ) (z : Site G) (e : Edge G) : Prop :=
  Via (fun a => 6*k < height P r a) (center (bandBlack P e)) z

private theorem above_iff {k : ℕ} {x : Fin n} :
    6*k < height P r (center x) ↔ k ≤ level P r x := by
  have h := height_mod P r (center x)
  unfold level
  cases b : P.part x <;> simp [phase,b] at h <;> omega

private theorem component_load (k : ℕ) (z : Site G) :
    ∃ q : Fin n → ℚ, ∀ e : Edge G,
      (load P q e = 0 ∨ load P q e = 1) ∧
      (0 < load P q e ↔
        0 < load P (layerPotential P r k) e ∧ EdgeInUpperComponent P r k z e) := by
  classical
  let D := fun a : Site G => 6*k < height P r a
  let reached := fun x : Fin n => Via D (center x) z
  refine ⟨fun x => if reached x then 1 else 0,?_⟩
  intro e
  have aux {b w : Fin n} (adj : w ∈ G.neighbors b) (black : P.part b = false) :
      ((if reached b then (1 : ℚ) else 0) - (if reached w then 1 else 0) = 0 ∨
        (if reached b then (1 : ℚ) else 0) - (if reached w then 1 else 0) = 1) ∧
      (0 < (if reached b then (1 : ℚ) else 0) - (if reached w then 1 else 0) ↔
        (k ≤ level P r b ∧ level P r w < k) ∧ reached b) := by
    have high {x : Fin n} (path : reached x) : k ≤ level P r x := (above_iff P r).mp path.1
    have step := level_step r adj black
    have fromWhite (path : reached w) : reached b := by
      have hb : D (center b) := (above_iff P r).mpr (by have := high path; omega)
      exact ⟨hb,path.2.head ⟨.across adj,hb,path.1⟩⟩
    have fromBlack (path : reached b) (hw : k ≤ level P r w) : reached w := by
      have hw' : D (center w) := (above_iff P r).mpr hw
      exact ⟨hw',path.2.head ⟨.across (G.symmetric _ _ adj),hw',path.1⟩⟩
    by_cases rb : reached b <;> by_cases rw : reached w
    · have hw := high rw
      simp [rb,rw,Nat.not_lt_of_ge hw]
    · have hb := high rb
      have hw : level P r w < k := lt_of_not_ge (fun h => rw (fromBlack rb h))
      norm_num [rb,rw,hb,hw]
    · exact False.elim (rb (fromWhite rw))
    · simp [rb,rw]
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have layer (b w : Fin n) (adj : w ∈ G.neighbors b) (black : P.part b = false) :
      ((k ≤ level P r b) ≠ (k ≤ level P r w)) ↔ k ≤ level P r b ∧ level P r w < k := by
    have step := level_step r adj black
    by_cases hb : k ≤ level P r b <;> by_cases hw : k ≤ level P r w
    · simp [hb,hw,Nat.not_lt_of_ge hw]
    · simp [hb,hw,lt_of_not_ge hw]
    · omega
    · simp [hb,hw]
  rw [layer_load]
  have threshold (a b : Prop) [Decidable a] [Decidable b] :
      0 < (if a ≠ b then (1 : ℚ) else 0) ↔ a ≠ b := by split <;> simp_all
  rw [threshold]
  cases color : P.part (src G e) with
  | false =>
    rw [layer _ _ adj color]
    simpa [load,color,EdgeInUpperComponent,bandBlack,reached] using aux adj color
  | true =>
    have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
    have rev := G.symmetric _ _ adj
    rw [ne_comm,layer _ _ rev black]
    simpa [load,color,EdgeInUpperComponent,bandBlack,reached] using aux rev black

private theorem cross_iff_directed (s : Face G → Bool) (e : Edge G) :
    s (left G e) ≠ s (right G e) ↔ s (tail P e) ≠ s (head P e) := by
  cases c : P.part (src G e) <;> simp [tail,head,c,ne_comm]

/-- Roll back a single strict upper component of an integer layer.
Crossings of its original circulation must occur in both directions in
that very component. -/
theorem common_different_component_crossings {s : Face G → Bool} {k : ℕ} {z : Site G}
    {e : Edge G} (ep : 0 < load P (layerPotential P r k) e)
    (inComponent : EdgeInUpperComponent P r k z e)
    (cross : s (left G e) ≠ s (right G e)) (b : Bool) :
    ∃ d : Edge G, 0 < load P (layerPotential P r k) d ∧ EdgeInUpperComponent P r k z d ∧
      s (tail P d) = b ∧ s (head P d) = !b := by
  classical
  obtain ⟨q,loads⟩ := component_load P r k z
  let shore (g : Face G) := decide (s g = b)
  have nn (d : Edge G) : 0 ≤ load P q d := by rcases (loads d).1 with eq|eq <;> simp [eq]
  by_contra missing
  have closed (d : Edge G) (dp : 0 < load P q d) (ht : shore (tail P d) = true) :
      shore (head P d) = true := by
    by_contra hh
    have t : s (tail P d) = b := by simpa [shore] using ht
    have h : s (head P d) = !b := by
      have hne : s (head P d) ≠ b := fun eq => hh (by simp [shore,eq])
      cases b <;> cases j : s (head P d) <;> simp [j] at hne ⊢
    exact missing ⟨d,((loads d).2.mp dp).1,((loads d).2.mp dp).2,t,h⟩
  have eq := constant_on_support P q nn shore closed e ((loads e).2.mpr ⟨ep,inComponent⟩)
  have disagree := (cross_iff_directed P s e).mp cross
  cases b <;> cases ht : s (tail P e) <;> cases hh : s (head P e) <;>
    simp [shore,ht,hh] at disagree eq

/-- A crossing in one upper component cannot be accounted for by
withdrawn edges in the other. The witnesses are distinct, belong to the
same old layer and component, and cross in opposite directions. -/
theorem common_different_component_removals {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {k : ℕ} {z : Site G} {e : Edge G} (ep : 0 < load P (layerPotential P r k) e)
    (inComponent : EdgeInUpperComponent P r k z e) (cross : s (left G e) ≠ s (right G e)) :
    ∃ a d : Edge G, a ≠ d ∧
      (∀ x ∈ ({a,d} : Finset (Edge G)), 0 < load P (layerPotential P r k) x ∧
        EdgeInUpperComponent P r k z x ∧ (x ∈ ab ∨ x ∈ bc ∨ x ∈ ca)) ∧
      s (tail P a) = true ∧ s (head P a) = false ∧
      s (tail P d) = false ∧ s (head P d) = true := by
  classical
  obtain ⟨a,ap,ac,at',ah⟩ := common_different_component_crossings P r ep inComponent cross true
  obtain ⟨d,dp,dc,dt,dh⟩ := common_different_component_crossings P r ep inComponent cross false
  have removed {x : Edge G} (p : 0 < load P (layerPotential P r k) x)
      (diff : s (tail P x) ≠ s (head P x)) : x ∈ ab ∨ x ∈ bc ∨ x ∈ ca :=
    (relay_crossing P loads flat x ((cross_iff_directed P s x).mpr diff)).mp ((old_layer_positive_iff P r k x).mp p).1
  refine ⟨a,d,fun eq => by simp [eq,dt] at at',?_,at',ah,dt,dh⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨ap,ac,removed ap (by simp [at',ah])⟩
  obtain rfl := Finset.mem_singleton.mp hx
  exact ⟨dp,dc,removed dp (by simp [dt,dh])⟩


/-- A component with at most one withdrawn edge of this layer cannot
meet an omission on any of its old selected edges. -/
theorem common_different_no_single_removal {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {k : ℕ} {z : Site G}
    (single : Set.Subsingleton {d : Edge G | 0 < load P (layerPotential P r k) d ∧
      EdgeInUpperComponent P r k z d ∧ (d ∈ ab ∨ d ∈ bc ∨ d ∈ ca)})
    {e : Edge G} (ep : 0 < load P (layerPotential P r k) e)
    (inComponent : EdgeInUpperComponent P r k z e) : s (left G e) = s (right G e) := by
  classical
  by_contra cross
  obtain ⟨a,d,ne,removed,_,_,_,_⟩ :=
    common_different_component_removals P r loads flat ep inComponent cross
  exact ne (single (removed a (by simp)) (removed d (by simp)))

/-- In the integer layers strictly between the two fractional saddles,
the two removed crossings can be taken either both in the early integer
peak component or both in the common peak component. The latter contains
the late integer peak at these thresholds. -/
theorem common_different_middle_removals {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (early : MixedExit P r u p w) (late : MixedExit P r v t w)
    {k : ℕ} (afterEarly : level P r u < k) (beforeLate : k ≤ level P r v)
    {f : Fin n → ℚ} {ab bc' ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc' e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {e : Edge G} (ep : 0 < load P (layerPotential P r k) e) (cross : s (left G e) ≠ s (right G e)) :
    ∃ z : Site G, (z = corner p ∨ z = center w) ∧ EdgeInUpperComponent P r k z e ∧
      ∃ a d : Edge G, a ≠ d ∧
        (∀ x ∈ ({a,d} : Finset (Edge G)), 0 < load P (layerPotential P r k) x ∧
          EdgeInUpperComponent P r k z x ∧ (x ∈ ab ∨ x ∈ bc' ∨ x ∈ ca)) ∧
        s (tail P a) = true ∧ s (head P a) = false ∧
        s (tail P d) = false ∧ s (head P d) = true := by
  have past : height P r (center u) < 6*k := by unfold level at afterEarly; omega
  have before := (above_iff P r).mpr beforeLate
  have ne : u ≠ v := fun eq => by subst v; omega
  obtain ⟨regions,_,_,lateCommon⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc early late ne (past.trans before).le past.le
  have high : k ≤ level P r (bandBlack P e) := by
    obtain ⟨sel,band⟩ := (old_layer_positive_iff P r k e).mp ep
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases c : P.part (src G e) with
    | false =>
      have step := (level_step r adj c).resolve_left sel
      simp [bandBlack,c]
      omega
    | true =>
      have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,c]
      have step := (level_step r (G.symmetric _ _ adj) black).resolve_left sel.symm
      simp [bandBlack,c]
      omega
  have found : EdgeInUpperComponent P r k (corner p) e ∨ EdgeInUpperComponent P r k (center w) e := by
    rcases regions _ ((above_iff P r).mpr high) with a|b|d
    · exact Or.inl a
    · exact Or.inr ⟨b.1,b.2.trans (lateCommon.mpr before).2⟩
    · exact Or.inr d
  rcases found with a|d
  · exact ⟨corner p,Or.inl rfl,a,common_different_component_removals P r loads flat ep a cross⟩
  · exact ⟨center w,Or.inr rfl,d,common_different_component_removals P r loads flat ep d cross⟩

/-- When the late fractional arm ends at its first white centroid, the
peak and the saddle lie in the same integer band and are linked by an
actual high spoke at the last intermediate threshold. -/
theorem common_different_short_late_component {v w : Fin n} (short : ShortArm P r v w) :
    level P r w = level P r v ∧
    Via (fun a => 6*level P r v < height P r a) (center v) (center w) := by
  obtain ⟨q,third,touch⟩ := short
  have ⟨hv,hw⟩ := third_side_high P r third touch
  have phaseQ := height_mod P r (corner q)
  simp [phase] at phaseQ
  have adj := touch_adj (List.mem_toFinset.mp q.property) touch
  have highV : 6*level P r v < height P r (center v) := (above_iff P r).mpr le_rfl
  constructor
  · unfold level
    omega
  · have highW : 6*level P r v < height P r (center w) := by omega
    exact ⟨highV,.single ⟨.across adj,highV,highW⟩⟩


private theorem short_peak_no_old_edge {v w : Fin n} (short : ShortArm P r v w)
    (peak : CenterPeak P r w) {e : Edge G} (atPeak : atVertex w e) : ¬selected P r e := by
  obtain ⟨q,third,touch⟩ := short
  have vw := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part w = true := by simp [P.cross _ _ vw,third.black]
  obtain ⟨x,adj,_,old⟩ := edge_at P r atPeak
  have black : P.part x = false := by simp [P.cross _ _ adj,white]
  have gap := centroid_gap r (G.symmetric _ _ adj) black
  have high := peak.2 x adj
  have residue := height_mod P r (center x)
  simp [phase,black] at residue
  apply mt old.mp
  unfold level
  omega

private theorem short_saddle_old_edge_unique {v w : Fin n} (short : ShortArm P r v w)
    {a d : Edge G} (av : atVertex v a) (dv : atVertex v d)
    (aOld : selected P r a) (dOld : selected P r d) : a = d := by
  obtain ⟨q,third,_⟩ := short
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨k,rfl⟩ := L.corners q third.incident
  have ends {e : Edge G} (ev : atVertex v e) (old : selected P r e) :
      (src G e = v ∧ dst G e = L.nbr k) ∨ (src G e = L.nbr k ∧ dst G e = v) := by
    obtain ⟨x,adj,ex,was⟩ := edge_at P r ev
    obtain ⟨i,rfl⟩ := L.neighbors x adj
    have ik : i = k := by
      by_contra diff
      have ⟨hv,hx⟩ := third_side_high P r third ((L.touches k i).mpr (fun eq => diff eq.symm))
      have residue := height_mod P r (corner (L.face k))
      simp [phase] at residue
      apply was.mp old
      unfold level
      omega
    subst i
    have ne : v ≠ L.nbr k := fun eq => (G.simple v).2 (by simpa only [←eq] using adj)
    rcases ev with ev|ev <;> rcases ex with ex|ex
    · exact False.elim (ne (ev.symm.trans ex))
    · exact Or.inl ⟨ev,ex⟩
    · exact Or.inr ⟨ex,ev⟩
    · exact False.elim (ne (ev.symm.trans ex))
  have aLt : src G a < dst G a := a.property
  have dLt : src G d < dst G d := d.property
  rcases ends av aOld with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;>
    rcases ends dv dOld with ⟨d₁,d₂⟩|⟨d₁,d₂⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext (a₁.trans d₁.symm) (a₂.trans d₂.symm)))
  · rw [a₁,a₂] at aLt
    rw [d₁,d₂] at dLt
    omega
  · rw [a₁,a₂] at aLt
    rw [d₁,d₂] at dLt
    omega
  · exact Subtype.ext (Subtype.ext (Prod.ext (a₁.trans d₁.symm) (a₂.trans d₂.symm)))

/-- If a missed relay cut crosses the old low spoke at a short late saddle,
its opposite withdrawn edge is in the same last intermediate component
and is incident to neither the saddle nor the common peak. -/
theorem common_different_short_late_off_junction {v w : Fin n} {t : Face G}
    (late : MixedExit P r v t w) (short : ShortArm P r v w)
    {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = h ∧ f (dst G e) = h)
    {e : Edge G} (ev : atVertex v e)
    (ep : 0 < load P (layerPotential P r (level P r v)) e)
    (cross : s (left G e) ≠ s (right G e)) :
    ∃ d : Edge G, 0 < load P (layerPotential P r (level P r v)) d ∧
      EdgeInUpperComponent P r (level P r v) (center w) d ∧
      (d ∈ ab ∨ d ∈ bc ∨ d ∈ ca) ∧ ¬atVertex v d ∧ ¬atVertex w d ∧
      s (tail P d) = s (head P e) ∧ s (head P d) = s (tail P e) := by
  have black : P.part v = false := by
    obtain ⟨_,third,_⟩ := short
    exact third.black
  have be : bandBlack P e = v := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rcases ev with ev|ev
    · simp [bandBlack,ev,black]
    · have white : P.part (src G e) = true := by
        have flip := P.cross _ _ (G.symmetric _ _ adj)
        simpa [ev,black] using flip
      simp [bandBlack,white,ev]
  have ec : EdgeInUpperComponent P r (level P r v) (center w) e := by
    unfold EdgeInUpperComponent
    rw [be]
    exact (common_different_short_late_component P r short).2
  obtain ⟨d,dp,dc,dh,dt⟩ :=
    common_different_component_crossings P r ep ec cross (s (head P e))
  have ed := (cross_iff_directed P s e).mp cross
  have reverse : s (head P d) = s (tail P e) := by
    rw [dt]
    cases ht : s (tail P e) <;> cases hh : s (head P e) <;> simp [ht,hh] at ed ⊢
  have crossed : s (left G d) ≠ s (right G d) :=
    (cross_iff_directed P s d).mpr (by rw [dh,reverse]; exact ed.symm)
  have dOld := ((old_layer_positive_iff P r _ d).mp dp).1
  have eOld := ((old_layer_positive_iff P r _ e).mp ep).1
  refine ⟨d,dp,dc,(relay_crossing P loads flat d crossed).mp dOld,?_,?_,dh,reverse⟩
  · intro dv
    have eq := short_saddle_old_edge_unique P r short ev dv eOld dOld
    exact ed (by simpa only [←eq] using dh)
  · exact fun atPeak => short_peak_no_old_edge P r short late.fractional atPeak dOld


/-- A short late arm forces the earlier arm to have a distinct terminal
black wedge. Its tip lies in the same last intermediate upper component
as the late saddle. -/
theorem common_different_short_late_early_wedge {u v w : Fin n} {p : Face G}
    (early : MixedExit P r u p w) (short : ShortArm P r v w)
    (differentBands : level P r u < level P r v) :
    UpperArm P r u (center w) ∧
      ∃ (g : Face G) (b : Fin n), HighWedge P r g b ∧ w ∈ G.neighbors b ∧
        b ≠ v ∧ level P r b = level P r v ∧
        Via (fun a => 6*level P r v < height P r a) (center b) (center w) := by
  have commonBand := (common_different_short_late_component P r short).1
  have upper : UpperArm P r u (center w) := by
    rcases early.fractionalArm with shortEarly|upper
    · have equal := (common_different_short_late_component P r shortEarly).1
      omega
    · exact upper
  refine ⟨upper,?_⟩
  obtain ⟨start,_,strand⟩ := upper
  obtain ⟨c,proper⟩ := face_three_color G
  have other : c start + 1 ≠ c start := by
    intro eq
    exact one_ne_zero (add_left_cancel (eq.trans (add_zero (c start)).symm))
  obtain ⟨g,_,_,front⟩ := strand_relay P r strand c proper other
  obtain ⟨q,third,touch⟩ := short
  have vw := touch_adj (List.mem_toFinset.mp q.property) touch
  have white : P.part w = true := by simp [P.cross _ _ vw,third.black]
  change (HighWedge P r g w ∧ CenterPeak P r w) ∨
    ∃ b, HighWedge P r g b ∧ w ∈ G.neighbors b ∧ CenterPeak P r w at front
  rcases front with ⟨bad,_⟩|⟨b,wedge,adj,peak⟩
  · exact False.elim (Bool.noConfusion (white.symm.trans bad.black))
  · have distinct : b ≠ v := by
      intro eq
      subst b
      obtain ⟨L⟩ := link_exists (G := G) v
      obtain ⟨i,rfl⟩ := L.corners q third.incident
      obtain ⟨j,rfl⟩ := L.corners g wedge.onFace
      obtain ⟨k,ik,jk⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
      have high := third.rise _ ((L.touches i k).mpr ik)
      have low := wedge.low _ ((L.touches j k).mpr jk)
      have flat := third.flat _ (L.incident j)
      omega
    have gap := centroid_gap r adj wedge.black
    have high := peak.2 b (G.symmetric _ _ adj)
    have residue := height_mod P r (center b)
    simp [phase,wedge.black] at residue
    have same : level P r b = level P r v := by
      rw [←commonBand]
      unfold level
      omega
    have hb : 6*level P r v < height P r (center b) := (above_iff P r).mpr same.ge
    have hw : 6*level P r v < height P r (center w) := (above_iff P r).mpr commonBand.ge
    exact ⟨g,b,wedge,adj,distinct,same,hb,.single ⟨.across adj,hb,hw⟩⟩

#print axioms common_different_component_removals
#print axioms common_different_middle_removals
#print axioms common_different_short_late_component
#print axioms common_different_no_single_removal
#print axioms common_different_short_late_off_junction
#print axioms common_different_short_late_early_wedge
end HeZhang.FacialMap.Sphere.Branch222
