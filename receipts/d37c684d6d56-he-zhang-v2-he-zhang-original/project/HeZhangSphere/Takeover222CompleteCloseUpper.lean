import HeZhangSphere.Takeover222CompleteBandedOuter
import HeZhangSphere.Branch222WhiteBridge

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem MixedExit.critical_center {v w : Fin n} {p : Face G} (one : MixedExit P r v p w) :
    Critical P r (center v) := by
  cases one.port with
  | third L _ _ _ h _ _ _ _ => exact .inl ⟨_,h⟩
  | twoThirds h _ _ _ _ _ _ _ => exact .inr ⟨_,_,_,h⟩

private theorem only_two_mixed_centers (sq : r.val.length = 4)
    {u v w x : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (crit : Critical P r (center x)) :
    x = u ∨ x = v := by
  classical
  apply Classical.byContradiction
  intro doesNot
  have xu : x ≠ u := fun h => doesNot (.inl h)
  have xv : x ≠ v := fun h => doesNot (.inr h)
  let S : Finset (Site G) := {center u,center v,center x}
  have size : S.card = 3 := by
    simp [S,Finset.card_insert_of_not_mem,uv,Ne.symm xu,Ne.symm xv]
  have cap := joint_budget P r sq (S := S) (fun g hg => by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact first.critical_center P r
    · exact second.critical_center P r
    · exact crit)
  omega

private theorem seed_at_two_high_corners {v w : Fin n} {p g a d : Face G} (port : MixedPortSeed P r v p w g)
    (white : P.part v = true) (av : v ∈ a.val) (dv : v ∈ d.val) (ad : a ≠ d)
    (highA : height P r (center v) < height P r (corner a))
    (highD : height P r (center v) < height P r (corner d)) :
    g = a ∨ g = d := by
  cases port with
  | third L _ _ _ third _ _ _ _ =>
    have h := third.black
    simp [white] at h
  | @twoThirds b v w q t g' j p two _ bg vg _ _ _ _ =>
    obtain ⟨_,l,_,qh,vh⟩ := two_thirds_trace P r two
    have tHeight := two.low.trans qh
    have na : t ≠ a := by
      intro eq
      rw [←eq,tHeight,vh] at highA
      omega
    have nd : t ≠ d := by
      intro eq
      rw [←eq,tHeight,vh] at highD
      omega
    have gHigh : height P r (center v) < height P r (corner g) := by
      have was := two.fan.2.2 g bg (fun eq => two.outside (eq ▸ vg))
      omega
    rcases triangle_faces two.opposite av dv na nd ad vg with o|a|d
    · rw [o,tHeight,vh] at gHigh
      omega
    · exact .inl a
    · exact .inr d

/-- The nonroot shore remains connected
even at the white centroid height immediately below its first layer.
Any horizontal two-thirds bridge would contain a seed attached to a
root-shore corner by an actual, positive source edge. -/
theorem GuardedRelayResidual.nonroot_joined_above_stop_bridge
    {A B C : List (List (Fin n))}
    (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (sources : RelaySaddleEntries P r u v w p t cut.ab cut.ca)
    {a d : Face G} (aNonroot : cut.bond.shore a = !cut.bond.shore r)
    (dNonroot : cut.bond.shore d = !cut.bond.shore r) :
    Via (fun z => 6*cut.bond.firstLayer-2 < height P r z) (corner a) (corner d) := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let H := 6*k-2
  let D (z : Site G) := H < height P r z
  have pos : 0 < k := by
    obtain ⟨e,_,_,old,layer,_⟩ := cut.bond.firstCrossings true
    change max (level P r (src G e)) (level P r (dst G e)) = k at layer
    unfold selected at old
    omega
  have cutoff : 6*(k-1)+4 = H := by dsimp [H]; omega
  have nonrootHigh {g : Face G} (gn : s g = !s r) : 6*k ≤ height P r (corner g) := by
    apply Nat.le_of_not_gt
    intro low
    exact (by decide : ∀ a : Bool, a ≠ !a) _ ((cut.bond.root_shore_below_first_layer P r low).symm.trans gn)
  have hD {g : Face G} (gn : s g = !s r) : D (corner g) := by
    have := nonrootHigh gn
    dsimp [D,H]
    omega
  obtain ⟨seedP,seedT,portP,portT,seedEdgeP,seedEdgeT⟩ := sources.entries
  have reject {v : Fin n} {m seed a d : Face G} {es : List (Edge G)}
      (port : MixedPortSeed P r v m w seed) (source : SourceSeedEdge P r v seed es)
      (inRelay : ∀ e ∈ es, e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca)
      (white : P.part v = true) (va : v ∈ a.val) (vd : v ∈ d.val) (ad : a ≠ d)
      (hV : height P r (center v) = H) (aSide : s a = !s r) (dSide : s d = !s r) : False := by
    have topA : height P r (center v) < height P r (corner a) := hV.symm ▸ hD aSide
    have topD : height P r (center v) < height P r (corner d) := hV.symm ▸ hD dSide
    have atSeed := seed_at_two_high_corners P r port white va vd ad topA topD
    have seedShore : s seed = !s r := atSeed.elim (fun h => h.symm ▸ aSide) (fun h => h.symm ▸ dSide)
    obtain ⟨q,e,mem,side,new,qHeight⟩ := source
    have one := cut.added_edge_load_one P r new (inRelay e mem)
    have all := cut.bond.nonroot_faces_of_live_edge P r (by rw [one]; norm_num)
      (by simp [side] : seed ∈ sides e) seedShore
    have bound := nonrootHigh (all q (by simp [side]))
    have early : level P r v < k := by
      dsimp [H] at hV
      unfold level
      omega
    omega
  have lift {a b : Face G} (aShore : s a = !s r) (bShore : s b = !s r) (ad : a ≠ b)
      {x y : Fin n} (black : P.part x = false) (adj : y ∈ G.neighbors x)
      (xa : x ∈ a.val) (xb : x ∈ b.val) (ya : y ∈ a.val) (yb : y ∈ b.val) :
      Via D (corner a) (corner b) := by
    have ha := hD aShore
    have hb := hD bShore
    change H < height P r (corner a) at ha
    change H < height P r (corner b) at hb
    rw [←cutoff] at ha hb
    rcases upper_white_bridge_or_two_thirds P r black adj ad xa xb ya yb ha hb with up|⟨p',t',two,heightY⟩
    · simpa [D,cutoff] using up
    have yWhite : P.part y = true := by simp [P.cross _ _ adj,black]
    have yHeight := heightY.trans cutoff
    have equal := only_two_mixed_centers P r sq uv first second (.inr ⟨_,_,_,two⟩)
    rcases equal with rfl|rfl
    · exact (reject portP seedEdgeP (fun _ h => .inl h) yWhite ya yb ad yHeight aShore bShore).elim
    · exact (reject portT seedEdgeT (fun _ h => .inr (.inr h)) yWhite ya yb ad yHeight aShore bShore).elim
  have connected : ConnectedSide (fun g => s g = !s r) := by
    cases sr : s r
    · simpa [s,sr] using cut.bond.insideConnected
    · simpa [s,sr] using cut.bond.outsideConnected
  have path := connected a aNonroot d dNonroot
  induction path with
  | nil mem => exact ⟨hD mem,.refl⟩
  | snoc prior adj mem ih =>
    obtain ⟨dart,rfl,rfl⟩ := adj
    let a := faceOf G dart
    let b := faceOf G (reverseDart G dart)
    have A := dart_ends ((faceOf_eq G (d := dart)).mp (rfl : faceOf G dart = a))
    have B := dart_ends ((faceOf_eq G (d := reverseDart G dart)).mp (rfl : faceOf G (reverseDart G dart) = b))
    change dart.val.2 ∈ b.val ∧ dart.val.1 ∈ b.val at B
    have different : a ≠ b := by
      obtain ⟨color,proper⟩ := face_three_color G
      obtain ⟨e,rfl⟩ := (orientations G).surjective dart
      cases e with
      | inl e => exact fun h => proper e (congrArg color h)
      | inr e => exact fun h => proper e (congrArg color h.symm)
    have flip := P.cross _ _ (adjacent G dart)
    change P.part dart.val.2 = !P.part dart.val.1 at flip
    cases color : P.part dart.val.1
    · exact high_join (ih prior.last) (lift prior.last mem different color (adjacent G dart) A.1 B.2 A.2 B.1)
    · exact high_join (ih prior.last) (lift prior.last mem different (by simp [flip,color])
        (G.symmetric _ _ (adjacent G dart)) A.2 B.1 A.1 B.2)

#print axioms GuardedRelayResidual.nonroot_joined_above_stop_bridge

end HeZhang.FacialMap.Sphere.Branch222
