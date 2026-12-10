import HeZhangSphere.Takeover222CompleteOuterRise

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private strand_addition_destination old_regular_wedge_edge white_predecessor_unique
  from HeZhangSphere.Takeover222CompleteOuterRise
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_black_endpoints_same {e : Edge G} {b x : Fin n}
    (be : atVertex b e) (xe : atVertex x e) (black : P.part b = false) (xb : P.part x = false) :
    b = x := by
  have ad : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have colors := P.cross _ _ ad
  rcases be with bS|bT <;> rcases xe with xS|xT
  · exact bS.symm.trans xS
  · simp [bS,xT,black,xb] at colors
  · simp [bT,xS,black,xb] at colors
  · exact bT.symm.trans xT

private theorem any_added_strand_edge_at_its_target
    {a q : Face G} {old b w : Fin n}
    (move : Inward P r a q old w) (wedge : HighWedge P r q b) (regular : arity P r q = 1)
    {e : Edge G} (new : ¬selected P r e) (qe : q ∈ sides e)
    {dest : Site G} (trace : StrandTraceEdge P r 0 dest e) :
    atVertex w e := by
  obtain ⟨f,g,x,y,mv,_,_,on⟩ := trace
  obtain ⟨_,ye,ge⟩ := on.2.resolve_left (fun h => new h.1)
  by_cases same : q = g
  · subst g
    exact (white_predecessor_unique P r move mv wedge).symm ▸ ye
  have yq := endpoints_on_face ye qe
  have yNotF := ((mv.tips P r f).1.mpr rfl).2
  have xNotG := ((mv.tips P r g).2.mpr rfl).2
  have xq := other_corners_shared (G.symmetric _ _ mv.across) mv.target xNotG yq same
  have qf : f ≠ q := fun eq => yNotF (eq.symm ▸ yq)
  obtain ⟨d,xd,side⟩ := incident_dual_edge mv.start.onFace xq qf
  obtain ⟨z,xz,zd,test⟩ := edge_at P r xd
  have zy : z ≠ y := by
    intro eq
    exact yNotF (endpoints_on_face (eq ▸ zd) (show f ∈ sides d by simp [side]))
  have leg := mv.blackLegs z xz zy
  have oldD := test.mpr (by omega)
  have hSame := wedge_corners P r mv.start xq
  have bv := (mv.band P r).1
  obtain ⟨l,_,_,touch,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) wedge.onFace
  have qPositive := wedge.low l touch
  have mod := height_mod P r (corner q)
  simp [phase] at mod
  have qPos : 0 < level P r x := by omega
  have qh : height P r (corner q) = 6*(level P r x-1+1) := by omega
  have bd := old_regular_wedge_edge P r qh regular wedge oldD (show q ∈ sides d by simp [side])
  have bx := two_black_endpoints_same P bd xd wedge.black mv.start.black
  have tq : Touch q.val b y := by
    apply Disk.facial_induced
    · exact bx ▸ mv.across
    · exact wedge.onFace
    · exact yq
  have low := wedge.low y tq
  have yMod := height_mod P r (center y)
  simp [phase,mv.white] at yMod
  have eqLevel := mv.flat
  unfold level at eqLevel
  unfold level at bv
  omega

/-- In the interior of the common component, both inward strands
raise the repaired potential by one at every regular rim. -/
theorem GuardedRelayResidual.shared_inward_rim_rise
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t a q : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H k : ℕ} (hu : height P r (center u) ≤ H) (hv : height P r (center v) ≤ H)
    (near : H < 6*k) (past : max (level P r u) (level P r v) < k)
    (heightQ : 6*(k+1) ≤ height P r (corner q)) (offPeak : w ∉ q.val)
    {old b white : Fin n} (move : Inward P r a q old white)
    (wedge : HighWedge P r q b) (there : Strand P r q (center w)) :
    cut.F b = cut.F white+1 := by
  let D (z : Site G) := H < height P r z
  obtain ⟨slots,_⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv hu hv
  have toW : Via D (corner q) (center w) := strand_above P r there (by omega)
  have regular : arity P r q = 1 := by
    have qr : q ≠ r := by rintro rfl; rw [root_height] at heightQ; omega
    exact slots q qr (fun eq => pw (eq ▸ toW)) (fun eq => tw (eq ▸ toW))
  have hk : height P r (corner q) = 6*(height P r (corner q)/6-1+1) := by
    have gm := height_mod P r (corner q)
    simp [phase] at gm
    omega
  obtain ⟨sP,sT,sU,sV,_,_,_,_,mid⟩ := record.middle P r
  apply cut.rim_rise_of_added_at_white P r hk regular move wedge
  intro e new side on
  have reject {m : Face G} (trace : StrandTraceEdge P r 0 (corner m) e)
      (sep : ¬Via D (corner m) (center w)) : False :=
    sep (high_join (via_symm (strand_addition_destination P r new trace side heightQ near)) toW)
  rcases on with inA|inB|inC
  · rcases record.sourceP P r e inA with low|arm
    · have le := low q side
      have fit := le_max_left (level P r u) (level P r v)
      omega
    · exact (reject arm pw).elim
  · rcases (mid e inB).2 with low|arm|arm|shared|bridge
    · have le := low q side
      omega
    · exact (reject arm pw).elim
    · exact (reject arm tw).elim
    · exact any_added_strand_edge_at_its_target P r move wedge regular new side shared
    · exact (offPeak (endpoints_on_face (bridge.2 new) side)).elim
  · rcases record.sourceT P r e inC with low|arm
    · have le := low q side
      have fit := le_max_right (level P r u) (level P r v)
      omega
    · exact (reject arm tw).elim

#print axioms GuardedRelayResidual.shared_inward_rim_rise

end HeZhang.FacialMap.Sphere.Branch222
