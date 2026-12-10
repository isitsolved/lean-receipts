import HeZhangSphere.Takeover222CompleteSameMixedFlip
import HeZhangSphere.Takeover222CompleteLateWhiteComponent

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private proper_pair from HeZhangSphere.FourClassification
open private GuardedRelayResidual.first_third_middle_boundary_port from HeZhangSphere.RelayNight222MiddleFloorJunction
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private upper_path_lower_threshold from HeZhangSphere.Takeover222CompleteLateWhiteComponent

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem same_mixed_third_outer_corner_neighbor
    {v w x : Fin n} {m seed : Face G} (link : Link (G := G) v) {a d i : Fin 3}
    (ia : i ≠ a) (id : i ≠ d) (ad : a ≠ d) (third : Third P r (link.face i) v)
    (outer : link.nbr a ∈ seed.val) (outerOff : v ∉ seed.val)
    (shared : ThirdEndpoint P r v (link.nbr d) w)
    {k : ℕ} (vk : level P r v = k) (wHigh : k < level P r w)
    (xm : x ∈ m.val) (vm : v ∉ m.val) (adj : x ∈ G.neighbors v)
    (xk : level P r x = k) (mHigh : 6*k+4 < height P r (corner m)) :
    (m = seed ∧ x = link.nbr a) ∨
      (x = link.nbr d ∧ Via (fun s => 6*k+4 < height P r s) (corner m) (center w)) := by
  obtain ⟨j,jx⟩ := link.neighbors x adj
  have ji : j ≠ i := by
    intro eq
    have low := (third_base_levels P r link i third).2
    rw [←jx,eq] at xk
    omega
  have split : j = a ∨ j = d := (by decide : ∀ i a d j : Fin 3,
    i ≠ a → i ≠ d → a ≠ d → j ≠ i → j = a ∨ j = d) _ _ _ _ ia id ad ji
  rcases split with rfl|rfl
  · left
    refine ⟨?_,jx.symm⟩
    apply Classical.byContradiction
    intro ne
    exact vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) outer outerOff (jx.symm ▸ xm) ne)
  · right
    cases shared with
    | short eq =>
      rw [eq,jx] at wHigh
      omega
    | @long q xq vq path =>
      have same : m = q := Classical.byContradiction (fun ne =>
        vm (other_corners_shared (G.symmetric _ _ (link.adjacent j)) xq vq (jx.symm ▸ xm) ne))
      exact ⟨jx.symm,strand_above P r (same.symm ▸ path) mHigh⟩

/-- The actual black saddle has three nonroot low corners once its
outer and shared high components are nonroot. Its two real middle
additions and original source departure provide the three contacts. -/
theorem GuardedRelayResidual.same_mixed_black_strict_of_two_marked_arms
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) {k : ℕ} (uk : level P r u = k)
    (vk : level P r v = k) (white : P.part v = true) (atFloor : cut.bond.firstLayer = k)
    {a0 : Edge G} (on : a0 ∈ cut.ab) (old : selected P r a0)
    (layer : oldEdgeLayer P r a0 = k)
    (cross : cut.bond.shore (left G a0) ≠ cut.bond.shore (right G a0))
    (pSide : ∀ g : Face G, Via (fun z => 6*k+4 < height P r z) (corner g) (corner p) →
      cut.bond.shore g = !cut.bond.shore r)
    (wSide : ∀ g : Face G, Via (fun z => 6*k+4 < height P r z) (corner g) (center w) →
      cut.bond.shore g = !cut.bond.shore r) :
    Strict cut.bond.shore (!cut.bond.shore r) u := by
  have later : k < level P r v ∨ level P r v = k ∧ P.part v = true := .inr ⟨vk,white⟩
  let s := cut.bond.shore
  let D (x : Site G) := 6*k+2 < height P r x
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have root : c r = 0 := by simp [c,classColor,ra]
  have qColor : c q = 0 := (third_base_color P r third c proper).trans root
  obtain ⟨seedP,_,portP,_,entryP,_,_,_⟩ := source.ports
  have seedOpp := cut.first_source_crossing_seed P r entryP (atFloor.trans uk.symm) on old
    (layer.trans atFloor.symm) cross
  obtain ⟨b₀,e₀,e₀Mem,e₀Sides,e₀New,_,slot,_⟩ := entryP
  have qEq := Option.some.inj (slot.symm.trans (source.terminalA q third))
  have qSide : s q = !s r := by
    have live := cut.added_edge_load_one P r e₀New (.inl e₀Mem)
    have ea : sides e₀ = {q,seedP} := by simpa [qEq] using e₀Sides
    exact cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
      (show seedP ∈ sides e₀ by simp [ea]) seedOpp q (by simp [ea])
  have layerOrder : level P r u ≤ level P r v :=
    uk.trans_le (later.elim Nat.le_of_lt (fun h => h.1.symm.le))
  have wBound : k < level P r w := uk.symm.trans_lt
    (upper_arm_floor P r (relay_shared_floors P r first second different layerOrder).1)
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    unfold level at uk
    omega
  have ordered : height P r (center u) ≤ height P r (center v) := by
    rcases later with order|⟨same,white⟩
    · unfold level at uk order
      omega
    · have mod := height_mod P r (center v)
      simp [phase,white] at mod
      unfold level at same
      omega
  obtain ⟨_,_,pw,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered uHeight.le
  obtain ⟨e,eMem,a,b,x,side,new,ah,bh,ub,xa,adj,xk,toP,_⟩ :=
    GuardedRelayResidual.first_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second cut source third uk later false
  obtain ⟨f,fMem,g,d,y,side',new',gh,dh,ud,yg,adj',yk,noP,toW⟩ :=
    GuardedRelayResidual.first_third_middle_boundary_port P r part ac bc cc qa qb qc ra sq none different pb tc
      first second cut source third uk later true
  have notU {a : Face G} (h : height P r (corner a) = 6*(k+1)) : u ∉ a.val := fun on => by
    have flat := (third.flat a on).trans (Third.corner_height_eq_layer P r third)
    omega
  have shapes : c a = c p ∧ c g ≠ c p ∧ s a = !s r ∧ s g = !s r := by
    cases portP with
    | @third u w p seedP L i j l ij il jl th xP uP path arm =>
      have noCommonA : ¬Via D (corner a) (center w) :=
        fun bad => pw (high_join (via_symm (toP.mpr rfl)) bad)
      have aData := (same_mixed_third_outer_corner_neighbor P r L ij il jl th xP uP arm uk (by omega) xa
        (notU ah) adj xk (by omega)).resolve_right (fun h =>
          noCommonA (upper_path_lower_threshold P r (show 6*k+2 ≤ 6*k+4 by omega) h.2))
      have noOuterG : ¬Via D (corner g) (corner p) := fun bad => by simpa using noP.mp bad
      have yData := (same_mixed_third_outer_corner_neighbor P r L ij il jl th xP uP arm uk (by omega) yg
        (notU gh) adj' yk (by omega)).resolve_left
          (fun h => noOuterG (strand_above P r (h.1.symm ▸ path) (by omega)))
      have gColor : c g = c (L.face l) := by
        rw [yData.1] at yg
        exact tip_color L c proper yg (notU gh)
      have seedColor : c seedP = c (L.face j) := tip_color L c proper xP uP
      have neq : c (L.face l) ≠ c (L.face j) := fun e =>
        jl (L.faces (around_distinct G c proper (L.incident j) (L.incident l) e.symm))
      have sp : c seedP = c p := (path.endpoint P r c proper).1.symm
      refine ⟨(congrArg c aData.1).trans sp,?_,
        pSide a (strand_above P r (aData.1.symm ▸ path) (by omega)),wSide g yData.2⟩
      intro eq
      exact neq (gColor.symm.trans (eq.trans (sp.symm.trans seedColor)))
    | twoThirds two _ _ _ _ _ _ _ =>
      have uw := P.cross _ _ two.across
      simp [third.black,two.fan.1] at uw
  obtain ⟨aColor,gNotP,aSide,gSide⟩ := shapes
  have live := cut.added_edge_load_one P r new (.inr (.inl eMem))
  have live' := cut.added_edge_load_one P r new' (.inr (.inl fMem))
  have bSide := cut.bond.nonroot_faces_of_live_edge P r (by rw [live]; norm_num)
    (show a ∈ sides e by simp [side]) aSide b (by simp [side])
  have dSide := cut.bond.nonroot_faces_of_live_edge P r (by rw [live']; norm_num)
    (show g ∈ sides f by simp [side']) gSide d (by simp [side'])
  have bPair := color_on_walk_edge P r cut.walkB eMem (show b ∈ sides e by simp [side])
  have dPair := color_on_walk_edge P r cut.walkB fMem (show d ∈ sides f by simp [side'])
  have gPair := color_on_walk_edge P r cut.walkB fMem (show g ∈ sides f by simp [side'])
  have gColor : c g = 2 := gPair.resolve_left (fun h => gNotP (h.trans pColor.symm))
  have differentAB : a ≠ b := by intro eq; rw [eq] at ah; omega
  have differentGD : g ≠ d := by intro eq; rw [eq] at gh; omega
  have distinctAB := proper_pair c proper (adjacent_of_pair differentAB side)
  have distinctGD := proper_pair c proper (adjacent_of_pair differentGD side')
  have bColor : c b = 2 := bPair.resolve_left
    (fun h => distinctAB (aColor.trans (pColor.trans h.symm)))
  have dColor : c d = 1 := dPair.resolve_right (fun h => distinctGD (gColor.trans h.symm))
  have qb : q ≠ b := fun eq => (by decide : (0 : ZMod 3) ≠ 2) (qColor.symm.trans ((congrArg c eq).trans bColor))
  have qd : q ≠ d := fun eq => (by decide : (0 : ZMod 3) ≠ 1) (qColor.symm.trans ((congrArg c eq).trans dColor))
  have bd : b ≠ d := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (bColor.symm.trans ((congrArg c eq).trans dColor))
  intro x ux
  rcases triangle_faces third.incident ub ud qb qd bd ux with rfl|rfl|rfl
  · exact qSide
  · exact bSide
  · exact dSide

#print axioms GuardedRelayResidual.same_mixed_black_strict_of_two_marked_arms

end HeZhang.FacialMap.Sphere.Branch222
