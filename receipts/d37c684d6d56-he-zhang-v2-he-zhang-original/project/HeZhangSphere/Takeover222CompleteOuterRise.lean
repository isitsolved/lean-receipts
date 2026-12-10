import HeZhangSphere.Takeover222CompleteInwardFlat
import HeZhangSphere.Branch330MainPathRhombus

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private inward_into_wedge_unique from HeZhangSphere.WedgeProfile

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem high_face_crosses_dual_edge {e : Edge G} {q g : Face G} (qs : q ∈ sides e)
    (gs : g ∈ sides e) {k H : ℕ} (qHigh : 6*(k+1) ≤ height P r (corner q)) (near : H < 6*k) :
    Via (fun z => H < height P r z) (corner q) (corner g) := by
  obtain ⟨qS,qT⟩ := side_contains qs
  obtain ⟨gS,gT⟩ := side_contains gs
  have edge : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  obtain ⟨x,xq,xg,white⟩ : ∃ x, x ∈ q.val ∧ x ∈ g.val ∧ P.part x = true := by
    cases c : P.part (src G e)
    · exact ⟨_,qT,gT,by simp [P.cross _ _ edge,c]⟩
    · exact ⟨_,qS,gS,c⟩
  have a := height_of_radius P r xq
  have d := height_of_radius P r xg
  simp [phase,white] at a d
  have qh : H < height P r (corner q) := by omega
  have gh : H < height P r (corner g) := by omega
  have xh : H < height P r (center x) := by omega
  exact ⟨qh,(Relation.ReflTransGen.single ⟨Spoke.out xq,qh,xh⟩).tail ⟨Spoke.back xg,xh,gh⟩⟩

private theorem strand_addition_destination {e : Edge G} {q : Face G} {dest : Site G}
    (new : ¬selected P r e) (trace : StrandTraceEdge P r 0 dest e) (qs : q ∈ sides e)
    {k H : ℕ} (qHigh : 6*(k+1) ≤ height P r (corner q)) (near : H < 6*k) :
    Via (fun z => H < height P r z) (corner q) dest := by
  obtain ⟨before,after,b,w,move,_,rest,on⟩ := trace
  have ends := on.2.resolve_left (fun h => new h.1)
  have join := high_face_crosses_dual_edge P r qs ends.2.2 qHigh near
  exact high_join join (strand_above P r rest (via_symm join).1)

private theorem added_bridge_destination {e : Edge G} {q : Face G} {w : Fin n}
    (peak : CenterPeak P r w) (trace : SharedBridgeTrace w e) (qs : q ∈ sides e)
    {k H : ℕ} (qHigh : 6*(k+1) ≤ height P r (corner q)) (near : H < 6*k) :
    Via (fun z => H < height P r z) (corner q) (center w) := by
  obtain ⟨g,gs,wg⟩ := trace
  have join := high_face_crosses_dual_edge P r qs gs qHigh near
  have gh := (via_symm join).1
  exact ⟨join.1,join.2.tail ⟨Spoke.out wg,gh,gh.trans (peak.1 g wg)⟩⟩

private theorem white_predecessor_unique {a d q : Face G} {b c w x z : Fin n}
    (first : Inward P r a q b w) (second : Inward P r d q c x)
    (wedge : HighWedge P r q z) : w = x := by
  obtain ⟨_,rfl⟩ := inward_into_wedge_unique P r first second wedge
  by_contra ne
  have gap := first.blackLegs x second.across (Ne.symm ne)
  have flat := second.flat
  omega

private theorem strand_added_at_predecessor {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {a q p : Face G} {old b w : Fin n} (move : Inward P r a q old w)
    (wedge : HighWedge P r q b) (there : Strand P r q (corner p))
    {e : Edge G} (new : ¬selected P r e) (side : q ∈ sides e)
    (trace : StrandTraceEdge P r 0 (corner p) e) : atVertex w e := by
  obtain ⟨u,v,x,y,mv,_,path,on⟩ := trace
  obtain ⟨_,ye,ve⟩ := on.2.resolve_left (fun h => new h.1)
  have same := (there.endpoint P r c proper).1.symm.trans (path.endpoint P r c proper).1
  have eq : q = v := by
    have pair : c (left G e) ≠ c (right G e) := proper e
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at side ve
    rcases side with h|h <;> rcases ve with k|k
    · exact h.trans k.symm
    · exact (pair ((congrArg c h).symm.trans (same.trans (congrArg c k)))).elim
    · exact (pair ((congrArg c k).symm.trans (same.symm.trans (congrArg c h)))).elim
    · exact h.trans k.symm
  subst v
  exact (white_predecessor_unique P r move mv wedge).symm ▸ ye

private theorem old_regular_wedge_edge {q : Face G} {b : Fin n} {h : ℕ}
    (heightQ : height P r (corner q) = 6*(h+1)) (regular : arity P r q = 1)
    (wedge : HighWedge P r q b) {e : Edge G} (old : selected P r e)
    (side : q ∈ sides e) : atVertex b e := by
  have layer := selected_at_height P r old side
  change height P r (corner q) = 6*oldEdgeLayer P r e at layer
  have layerEq : oldEdgeLayer P r e = h+1 := by omega
  have positive : 0 < load P (layerPotential P r (h+1)) e :=
    (old_layer_positive_iff P r (h+1) e).mpr ⟨old,layerEq⟩
  rw [main_sides P,Finset.mem_insert,Finset.mem_singleton] at side
  rcases side with a|d
  · exact selected_in_at_wedge (.inr rfl) heightQ regular wedge positive (by simpa using a.symm)
  · exact selected_in_at_wedge (.inl rfl) heightQ regular wedge positive d.symm

/-- If new rim edges touch the incoming white centroid, the unit
face gives the full step in repaired potential. -/
theorem GuardedRelayResidual.rim_rise_of_added_at_white
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t a q : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {h : ℕ} (hq : height P r (corner q) = 6*(h+1)) (regular : arity P r q = 1)
    {b old white : Fin n} (move : Inward P r a q old white) (wedge : HighWedge P r q b)
    (addedAt : ∀ {e : Edge G}, ¬selected P r e → q ∈ sides e →
      (e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) → atVertex white e) :
    cut.F b = cut.F white+1 := by
  apply occupied_rim_polar_difference P wedge.onFace move.target wedge.black move.white _ (cut.unit q)
  intro d dOn ab bb aw bw
  let e := undirected d
  have side : q ∈ sides e := by
    have fq := (faceOf_eq G).mpr dOn
    rw [show q = faceOf G d from fq.symm,dart_sides]
    simp
  have off {x : Fin n} (ne₁ : d.val.1 ≠ x) (ne₂ : d.val.2 ≠ x) : ¬atVertex x e := by
    intro h
    unfold atVertex src dst e at h
    rw [edge_pair] at h
    unfold edge at h
    split at h
    · exact h.elim ne₁ ne₂
    · exact h.elim ne₂ ne₁
  have bOff := off ab bb
  have wOff := off aw bw
  have new : ¬selected P r e := fun old => bOff (old_regular_wedge_edge P r hq regular wedge old side)
  have stayA : e ∉ cut.ab := fun on => wOff (addedAt new side (.inl on))
  have stayB : e ∉ cut.bt := fun on => wOff (addedAt new side (.inr (.inl on)))
  have stayC : e ∉ cut.ca := fun on => wOff (addedAt new side (.inr (.inr on)))
  have z := cut.loads e
  unfold initial at z
  rw [height_load] at z
  simpa [new,toggle,stayA,stayB,stayC] using z

/-- On a regular face sufficiently far along either actual outer
strand, every retained live boundary edge touches its incoming white
or its outgoing black centroid. Unit occupation fixes their potential
difference to one. -/
theorem GuardedRelayResidual.outer_inward_rim_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m a q : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H k : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*k) (past : max (level P r u) (level P r v) < k)
    (outer : m = p ∨ m = t) (heightQ : 6*(k+1) ≤ height P r (corner q))
    {old b white : Fin n} (move : Inward P r a q old white)
    (wedge : HighWedge P r q b) (there : Strand P r q (corner m)) :
    cut.F b = cut.F white+1 := by
  let c := classColor (G := G) A B
  let D (z : Site G) := H < height P r z
  have proper := classColor_proper part ac bc cc
  obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  obtain ⟨_,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have toM : Via D (corner q) (corner m) := strand_above P r there (by omega)
  have awayW : ¬Via D (corner m) (center w) := by
    rcases outer with rfl|rfl
    · exact pw
    · exact tw
  have reach_eq {f : Face G} (tag : f = p ∨ f = t) (path : Via D (corner q) (corner f)) : f = m := by
    have route := high_join (via_symm toM) path
    rcases outer with rfl|rfl <;> rcases tag with rfl|rfl
    · rfl
    · exact (pt route).elim
    · exact (pt (via_symm route)).elim
    · rfl
  have regular : arity P r q = 1 := by
    have qr : q ≠ r := by rintro rfl; rw [root_height] at heightQ; omega
    have notPeak (g : Face G) (eq : q = g) (zero : arity P r g = 0) : False := by
      have low := zero_arity_centers P r qr (eq.symm ▸ zero) b wedge.onFace
      exact Nat.lt_asymm low wedge.high
    exact slots q qr (fun h => notPeak p h first.integer) (fun h => notPeak t h second.integer)
  have hk : height P r (corner q) = 6*(height P r (corner q)/6-1+1) := by
    have gm := height_mod P r (corner q)
    simp [phase] at gm
    omega
  obtain ⟨sP,sT,sU,sV,_,_,_,_,mid⟩ := record.middle P r
  have addedAt {e : Edge G} (new : ¬selected P r e) (side : q ∈ sides e)
      (on : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) : atVertex white e := by
    have support {f : Face G} (tag : f = p ∨ f = t)
        (arm : StrandTraceEdge P r 0 (corner f) e) : atVertex white e := by
      have atF := strand_addition_destination P r new arm side heightQ near
      have eq := reach_eq tag atF
      exact strand_added_at_predecessor P r proper move wedge there new side (eq ▸ arm)
    rcases on with inA|inB|inC
    · rcases record.sourceP P r e inA with low|arm
      · have le := low q side
        have fit := le_max_left (level P r u) (level P r v)
        omega
      · exact support (.inl rfl) arm
    · rcases (mid e inB).2 with low|arm|arm|shared|bridge
      · have le := low q side
        omega
      · exact support (.inl rfl) arm
      · exact support (.inr rfl) arm
      · exact (awayW (high_join (via_symm toM) (strand_addition_destination P r new shared side heightQ near))).elim
      · exact (awayW (high_join (via_symm toM) (added_bridge_destination P r first.fractional bridge.1 side heightQ near))).elim
    · rcases record.sourceT P r e inC with low|arm
      · have le := low q side
        have fit := le_max_right (level P r u) (level P r v)
        omega
      · exact support (.inr rfl) arm
  exact cut.rim_rise_of_added_at_white P r hk regular move wedge addedAt

#print axioms GuardedRelayResidual.outer_inward_rim_rise

end HeZhang.FacialMap.Sphere.Branch222
