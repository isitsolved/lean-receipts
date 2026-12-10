import HeZhangSphere.Takeover330CompleteLastArcLocal
import HeZhangSphere.Branch330MainPathCCompensation

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private black_end_of_selected from HeZhangSphere.Branch330MainPathCCompensation
open private incident_to_other from HeZhangSphere.Branch330MainPathRhombus
open private at_saddle_has_safe_black from HeZhangSphere.Branch330IntegerLargeCapCut

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- A saddle-level face belongs to B when its high rim reaches the B peak. -/
def HasSaddleBContact (peaks : IntegerPeakPair P r t A B) (q : Face G) : Prop :=
  ∃ v ∈ q.val, Via (fun z => height P r (corner t) < height P r z) (center v) (corner peaks.bPeak)

/-- An upper contact of a cutoff black centroid uses its upper corner
directly, or follows its high white neighbor when all corners are flat. -/
def CutoffBlackUpperContact (P : Bipartition G) (r t : Face G) (h : ℕ)
    (v : Fin n) (q : Face G) : Prop :=
  height P r (corner q) = height P r (corner t) ∧ q ≠ t ∧
    (v ∈ q.val ∨
      (∀ a, v ∈ a.val → height P r (corner a) = 6*h) ∧
        ∃ w ∈ G.neighbors v, 6*h < height P r (center w) ∧ w ∈ q.val)

noncomputable def cutoffEdgeUsesB (peaks : IntegerPeakPair P r t A B) (h : ℕ) (e : Edge G) : Bool :=
  decide (∃ v, atVertex v e ∧ P.part v = false ∧
    ∃ q, CutoffBlackUpperContact P r t h v q ∧ HasSaddleBContact peaks q)

private theorem edge_black_unique {e : Edge G} {v w : Fin n}
    (ve : atVertex v e) (we : atVertex w e)
    (vb : P.part v = false) (wb : P.part w = false) : v = w := by
  have col : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  rcases ve with v|v <;> rcases we with w|w
  · exact v.symm.trans w
  · simp [v,w,vb,wb] at col
  · simp [v,w,vb,wb] at col
  · exact v.symm.trans w

private theorem side_of_endpoint {e : Edge G} {q : Face G} {v : Fin n}
    (ve : atVertex v e) (qe : q ∈ sides e) : v ∈ q.val :=
  ve.elim (fun eq => eq ▸ (side_contains qe).1) (fun eq => eq ▸ (side_contains qe).2)

variable (part : (A ++ B ++ C).Perm G.faces)
  (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
  (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
  (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
  (none : ∀ v, ¬Critical P r (center v))

include part ac bc cc qa qb qc ra sq none in
/-- On a flat black triangle, the possible high white neighbor is
unique, as the narrow high wedge supplies two low rim neighbors. -/
theorem flat_black_unique_high_white
    {h : ℕ} {v : Fin n} (black : P.part v = false)
    (flat : ∀ q, v ∈ q.val → height P r (corner q) = 6*h)
    {w u : Fin n} (wv : w ∈ G.neighbors v) (uv : u ∈ G.neighbors v)
    (wh : 6*h < height P r (center w)) (uh : 6*h < height P r (center u)) :
    w = u := by
  obtain ⟨p,ph,wedge⟩ := high_wedge_of_flat_black P r part ac bc cc qa qb qc ra sq none black flat
  have outside {z : Fin n} (vz : z ∈ G.neighbors v) (zh : 6*h < height P r (center z)) :
      z ∉ p.val := by
    intro zp
    have low := wedge.low z (Disk.facial_induced vz wedge.onFace zp)
    omega
  exact next_white_unique wedge.onFace wv uv (outside wv wh) (outside uv uh)

include part ac bc cc qa qb qc ra sq saddle none in
/-- Each original cutoff edge can be assigned to an upper cap through
its black endpoint. A flat endpoint uses its unique higher white leg. -/
theorem cutoff_black_has_upper_contact
    {h : ℕ} (th : height P r (corner t) = 6*(h+1))
    {v : Fin n} (vb : P.part v = false)
    (vHeight : height P r (center v) = 6*h+2) :
    ∃ q, CutoffBlackUpperContact P r t h v q := by
  have ranks {q : Face G} (vq : v ∈ q.val) :
      height P r (corner q) = 6*h ∨ height P r (corner q) = height P r (corner t) := by
    have rad := height_of_radius P r vq
    simp [phase,vb,vHeight] at rad
    omega
  by_cases found : ∃ q, v ∈ q.val ∧ height P r (corner q) = height P r (corner t)
  · obtain ⟨q,vq,qh⟩ := found
    have qt : q ≠ t := by
      intro eq
      have high := saddle_all_black_high part ac bc cc qa qb qc ra sq saddle none v (eq ▸ vq) vb
      omega
    exact ⟨q,qh,qt,.inl vq⟩
  have flat (q : Face G) (vq : v ∈ q.val) : height P r (corner q) = 6*h :=
    (ranks vq).resolve_right (fun qh => found ⟨q,vq,qh⟩)
  obtain ⟨w,wv,wh⟩ : ∃ w ∈ G.neighbors v, 6*h < height P r (center w) := by
    apply Classical.byContradiction
    intro no
    apply no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none v
    refine ⟨fun q vq => by rw [flat q vq,vHeight]; omega,?_⟩
    intro w wv
    have le : height P r (center w) ≤ 6*h := Nat.le_of_not_gt (fun wh => no ⟨w,wv,wh⟩)
    omega
  have white : P.part w = true := by simp [P.cross _ _ wv,vb]
  obtain ⟨a,_,_,va,wa,_,_⟩ := edge_faces wv
  have ah := flat a va
  obtain ⟨q,wq,qh,qt⟩ := last_lower_white_has_upper part ac bc cc qa qb qc ra sq saddle none
    ah th wa white (ah.symm ▸ wh)
  exact ⟨q,qh,qt,.inr ⟨flat,w,wv,wh,wq⟩⟩

private theorem same_cap_of_shared_high {peaks : IntegerPeakPair P r t A B} {q q' : Face G}
    (qt : q ≠ t) (q't : q' ≠ t) {v : Fin n} (vq : v ∈ q.val) (vq' : v ∈ q'.val)
    (high : height P r (corner t) < height P r (center v)) :
    HasSaddleBContact peaks q ↔ HasSaddleBContact peaks q' := by
  have transfer {a b : Face G} (at' : a ≠ t) (va : v ∈ a.val) (vb : v ∈ b.val) :
      HasSaddleBContact peaks a → HasSaddleBContact peaks b := by
    rintro ⟨x,xa,xB⟩
    have vB := (peaks.cover _ high).resolve_left
      (fun vA => peaks.high_rim_not_split P r at' va xa vA xB)
    exact ⟨v,vb,vB⟩
  exact ⟨transfer qt vq vq',transfer q't vq' vq⟩

include sq in
/-- The upper cap at a high white is independent of the choice of
either higher corner incident to that white. -/
theorem last_lower_upper_cap_unique_at_white {peaks : IntegerPeakPair P r t A B}
    {h : ℕ} (positive : 0 < h) (th : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {g q q' : Face G} {w : Fin n} (wg : w ∈ g.val) (wq : w ∈ q.val) (wq' : w ∈ q'.val)
    (white : P.part w = true) (gh : height P r (corner g) = 6*h)
    (qh : height P r (corner q) = height P r (corner t))
    (q'h : height P r (corner q') = height P r (corner t)) (qt : q ≠ t) (q't : q' ≠ t) :
    HasSaddleBContact peaks q ↔ HasSaddleBContact peaks q' := by
  by_cases same : q = q'
  · rw [same]
  obtain ⟨v,vq,vq',hi⟩ := last_lower_white_two_higher_share_high sq positive th xy xW yW
    wg wq wq' white gh qh q'h same
  exact same_cap_of_shared_high qt q't vq vq' hi

include part ac bc cc qa qb qc ra sq none in
/-- A cutoff edge incident to a face with a high white takes its cap
label from the high white next to the edge's black endpoint. -/
theorem cutoff_contact_uses_rim_white
    {g : Face G} {h : ℕ} (gh : height P r (corner g) = 6*h)
    (th : height P r (corner t) = 6*(h+1)) (reg : arity P r g = 1)
    {v u w : Fin n} (vg : v ∈ g.val) (vb : P.part v = false)
    (vHeight : height P r (center v) = 6*h+2)
    (vu : Touch g.val v u) (uLow : height P r (center u) < 6*h)
    (vw : Touch g.val v w) (wHigh : 6*h < height P r (center w))
    {q : Face G} (contact : CutoffBlackUpperContact P r t h v q) : w ∈ q.val := by
  obtain ⟨qh,_,cases⟩ := contact
  have wIn := (touch_ends vw).2
  have uIn := (touch_ends vu).2
  have uw : u ≠ w := fun eq => by rw [eq] at uLow; omega
  rcases cases with vq|⟨flat,z,zv,zh,zq⟩
  · have gq : g ≠ q := by intro eq; rw [eq,qh,th] at gh; omega
    obtain ⟨k,vk,sidesEq⟩ := incident_dual_edge vg vq gq
    obtain ⟨z,vz,ends⟩ := incident_to_other vk
    have ze : atVertex z k := ends.elim (fun xs => .inr xs.2) (fun xs => .inl xs.1)
    have zg := side_of_endpoint ze (show g ∈ sides k by rw [sidesEq]; simp)
    have zq := side_of_endpoint ze (show q ∈ sides k by rw [sidesEq]; simp)
    have white : P.part z = true := by simp [P.cross _ _ vz,vb]
    have rad := height_of_radius P r zq
    simp [phase,white,qh,th] at rad
    have zHigh : 6*h < height P r (center z) := by omega
    have zr := Disk.facial_induced vz vg zg
    have eq := (Disk.two_rim_options vu vw uw zr).resolve_left (fun eq => by rw [eq] at zHigh; omega)
    exact eq ▸ zq
  · have zg : z ∈ g.val := by
      by_contra no
      have wedge : HighWedge P r g v := by
        refine ⟨vb,vg,by omega,?_⟩
        intro y vy
        have yg := (touch_ends vy).2
        have vy' := touch_adj (List.mem_toFinset.mp g.property) vy
        exact lt_of_le_of_ne (le_of_not_gt (fun hi => no (
          (flat_black_unique_high_white part ac bc cc qa qb qc ra sq none vb flat vy' zv (gh ▸ hi) zh) ▸ yg)))
          (radial_ne P r yg)
      have empty := regular_high_wedge_no_high_white P r reg wedge
      have ww : P.part w = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) vw),vb]
      have mem := (high_mem P r).mpr ⟨wIn,ww,gh.symm ▸ wHigh⟩
      rw [empty] at mem
      simp at mem
    have zr := Disk.facial_induced zv vg zg
    have eq := (Disk.two_rim_options vu vw uw zr).resolve_left (fun eq => by rw [eq] at zh; omega)
    exact eq ▸ zq


/-- At a non-wedge corner the black endpoint of a selected cutoff
edge has one lower white flank and one higher white flank. -/
theorem cutoff_black_has_lower_and_upper_rim
    {g : Face G} {h : ℕ} (gh : height P r (corner g) = 6*h)
    (reg : arity P r g = 1) (someHigh : ∃ w, w ∈ highs P r g true)
    {e : Edge G} (ep : 0 < load P (layerPotential P r h) e) (gs : g ∈ sides e)
    {v : Fin n} (ve : atVertex v e) (vb : P.part v = false)
    (vh : height P r (center v) = 6*h+2) :
    ∃ (u w : Fin n), atVertex u e ∧ Touch g.val v u ∧ height P r (center u) < 6*h ∧
      Touch g.val v w ∧ 6*h < height P r (center w) := by
  classical
  obtain ⟨u,adj,ends⟩ := incident_to_other ve
  have ue : atVertex u e := ends.elim (fun p => .inr p.2) (fun p => .inl p.1)
  have vg := side_of_endpoint ve gs
  have ug := side_of_endpoint ue gs
  have uWhite : P.part u = true := by simp [P.cross _ _ adj,vb]
  have vLev : h ≤ level P r v := by unfold level; omega
  have uLo : level P r u < h := by
    apply Nat.lt_of_not_ge
    intro hi
    rw [layer_load] at ep
    rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,vLev,hi] at ep
  have low : height P r (center u) < 6*h := by unfold level at uLo; omega
  have vu := Disk.facial_induced adj vg ug
  obtain ⟨x,y,xy,vx,vy⟩ := two_neighbors (List.mem_toFinset.mp g.property) vg
  obtain ⟨w,vw,uw⟩ : ∃ w, Touch g.val v w ∧ u ≠ w := by
    by_cases eq : u = x
    · exact ⟨y,vy,eq.symm ▸ xy⟩
    · exact ⟨x,vx,eq⟩
  have wg := (touch_ends vw).2
  have hi : 6*h < height P r (center w) := by
    apply Nat.lt_of_not_ge
    intro off
    have wLow : height P r (center w) < height P r (corner g) :=
      lt_of_le_of_ne (gh.symm ▸ off) (radial_ne P r wg)
    have wedge : HighWedge P r g v := by
      refine ⟨vb,vg,by omega,?_⟩
      intro z vz
      exact (Disk.two_rim_options vu vw uw vz).elim (fun eq => eq.symm ▸ (gh.symm ▸ low))
        (fun eq => eq.symm ▸ wLow)
    obtain ⟨z,zIn⟩ := someHigh
    rw [regular_high_wedge_no_high_white P r reg wedge] at zIn
    simp at zIn
  exact ⟨u,w,ue,vu,low,vw,hi⟩

include part ac bc cc qa qb qc ra sq saddle none in
/-- For either port of a non-wedge cutoff corner, a higher face at the
higher white flank specifies that port's original cap. -/
theorem cutoff_port_cap_at_rim_white {peaks : IntegerPeakPair P r t A B}
    {g : Face G} {h : ℕ} (positive : 0 < h) (th : height P r (corner t) = 6*(h+1))
    (gh : height P r (corner g) = 6*h) (reg : arity P r g = 1)
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    {e : Edge G} {v u w : Fin n}
    (ve : atVertex v e) (vg : v ∈ g.val) (vb : P.part v = false)
    (vh : height P r (center v) = 6*h+2)
    (vu : Touch g.val v u) (uLow : height P r (center u) < 6*h)
    (vw : Touch g.val v w) (wHigh : 6*h < height P r (center w))
    {q : Face G} (wq : w ∈ q.val) (qh : height P r (corner q) = height P r (corner t))
    (qt : q ≠ t) :
    cutoffEdgeUsesB peaks h e = true ↔ HasSaddleBContact peaks q := by
  have white : P.part w = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) vw),vb]
  have transfer {a : Face G} (contact : CutoffBlackUpperContact P r t h v a) :
      HasSaddleBContact peaks a ↔ HasSaddleBContact peaks q := by
    have wa := cutoff_contact_uses_rim_white part ac bc cc qa qb qc ra sq none
      gh th reg vg vb vh vu uLow vw wHigh contact
    exact last_lower_upper_cap_unique_at_white sq positive th xy xW yW
      (touch_ends vw).2 wa wq white gh contact.1 qh contact.2.1 qt
  refine ⟨?_,?_⟩
  · intro yes
    obtain ⟨z,ze,zb,a,contact,pth⟩ := of_decide_eq_true yes
    have zv := edge_black_unique ze ve zb vb
    exact (transfer (zv ▸ contact)).mp pth
  · intro label
    obtain ⟨a,contact⟩ := cutoff_black_has_upper_contact part ac bc cc qa qb qc ra sq saddle none th vb vh
    exact decide_eq_true ⟨v,ve,vb,a,contact,(transfer contact).mpr label⟩

private theorem higher_neighbor_has_high_white {g q : Face G} {h : ℕ}
    (gh : height P r (corner g) = 6*h)
    (qh : height P r (corner q) = 6*(h+1)) (adj : Adjacent g q) :
    ∃ w ∈ highs P r g true, w ∈ q.val := by
  obtain ⟨dart,gEq,qEq⟩ := adj
  let e := undirected dart
  have sideEq : sides e = {g,q} := by change sides (undirected dart) = _; rw [dart_sides,gEq,qEq]
  obtain ⟨vg,wg⟩ := side_contains (show g ∈ sides e by rw [sideEq]; simp)
  obtain ⟨vq,wq⟩ := side_contains (show q ∈ sides e by rw [sideEq]; simp)
  have flip : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  obtain ⟨w,wg,wq,wWhite⟩ : ∃ w ∈ g.val, w ∈ q.val ∧ P.part w = true := by
    cases col : P.part (src G e)
    · exact ⟨dst G e,wg,wq,by simp [flip,col]⟩
    · exact ⟨src G e,vg,vq,col⟩
  have rad := height_of_radius P r wq
  simp [phase,wWhite] at rad
  exact ⟨w,(high_mem P r).mpr ⟨wg,wWhite,by omega⟩,wq⟩

include part ac bc cc qa qb qc ra sq saddle none in
/-- Consecutive ports at a cutoff corner with at most one higher white
have the same upper-cap label. Every rising neighbor has that label. -/
theorem consecutive_cutoff_edges_use_same_cap
    {peaks : IntegerPeakPair P r t A B}
    {g : Face G} {h : ℕ} (positive : 0 < h) (th : height P r (corner t) = 6*(h+1))
    {x y : Fin n} (xy : x ≠ y) (xW : LowWedge P r t x) (yW : LowWedge P r t y)
    (gh : height P r (corner g) = 6*h) (reg : arity P r g = 1)
    (noTwo : ∀ u v, u ∈ highs P r g true → v ∈ highs P r g true → u = v)
    {e e' : Edge G} (ep : 0 < load P (layerPotential P r h) e)
    (e'p : 0 < load P (layerPotential P r h) e')
    (eg : g ∈ sides e) (e'g : g ∈ sides e') :
    cutoffEdgeUsesB peaks h e = cutoffEdgeUsesB peaks h e' ∧
    ∀ q, Adjacent g q → height P r (corner q) = height P r (corner t) → q ≠ t →
      (cutoffEdgeUsesB peaks h e = true ↔ HasSaddleBContact peaks q) := by
  classical
  by_cases high : ∃ w, w ∈ highs P r g true
  · have link {d : Edge G} (dp : 0 < load P (layerPotential P r h) d)
        (dg : g ∈ sides d) {q : Face G} {w : Fin n} (wh : w ∈ highs P r g true)
        (wq : w ∈ q.val) (qh : height P r (corner q) = height P r (corner t)) (qt : q ≠ t) :
        cutoffEdgeUsesB peaks h d = true ↔ HasSaddleBContact peaks q := by
      obtain ⟨v,ve,vb,vh⟩ := black_end_of_selected dp dg
      obtain ⟨u,w',_,vu,ul,vw,wh'⟩ := cutoff_black_has_lower_and_upper_rim gh reg high dp dg ve vb vh
      have white : P.part w' = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) vw),vb]
      have same := noTwo w' w ((high_mem P r).mpr ⟨(touch_ends vw).2,white,gh.symm ▸ wh'⟩) wh
      exact cutoff_port_cap_at_rim_white part ac bc cc qa qb qc ra sq saddle none positive th gh reg
        xy xW yW ve (side_of_endpoint ve dg) vb vh vu ul vw wh' (same.symm ▸ wq) qh qt
    obtain ⟨w,wh⟩ := high
    have W := (high_mem P r).mp wh
    obtain ⟨q,wq,qh,qt⟩ := last_lower_white_has_upper part ac bc cc qa qb qc ra sq
      saddle none gh th W.1 W.2.1 W.2.2
    have eq := (link ep eg wh wq qh qt).trans (link e'p e'g wh wq qh qt).symm
    refine ⟨?_,?_⟩
    · cases h1 : cutoffEdgeUsesB peaks h e <;> cases h2 : cutoffEdgeUsesB peaks h e' <;>
        simp [h1,h2] at eq ⊢
    · intro q adj qh qt
      obtain ⟨w,wh,wq⟩ := higher_neighbor_has_high_white gh (qh.trans th) adj
      exact link ep eg wh wq qh qt
  · have zeroW : highs P r g true = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun u mu => high ⟨u,mu⟩)
    have cap := (caps P r g).1
    unfold arity at reg
    have one : (highs P r g false).length = 1 := by simp [zeroW] at cap; omega
    obtain ⟨v,ve,vb,vh⟩ := black_end_of_selected ep eg
    obtain ⟨w,we,wb,wh⟩ := black_end_of_selected e'p e'g
    have vg := side_of_endpoint ve eg
    have wg := side_of_endpoint we e'g
    have vm := (high_mem P r).mpr ⟨vg,vb,by omega⟩
    have wm := (high_mem P r).mpr ⟨wg,wb,by omega⟩
    have vw : v = w := by
      obtain ⟨u,list⟩ := List.length_eq_one_iff.mp one
      rw [list,List.mem_singleton] at vm wm
      exact vm.trans wm.symm
    subst w
    have marked {a : Edge G} (va : atVertex v a) :
        cutoffEdgeUsesB peaks h a = true ↔
          ∃ q, CutoffBlackUpperContact P r t h v q ∧ HasSaddleBContact peaks q := by
      constructor
      · intro yes
        obtain ⟨u,ua,black,q,contact,hB⟩ := of_decide_eq_true yes
        have eq := edge_black_unique ua va black vb
        exact ⟨q,eq ▸ contact,hB⟩
      · rintro ⟨q,contact,hB⟩
        exact decide_eq_true ⟨v,va,vb,q,contact,hB⟩
    have eq := (marked ve).trans (marked we).symm
    refine ⟨?_,?_⟩
    · cases h1 : cutoffEdgeUsesB peaks h e <;> cases h2 : cutoffEdgeUsesB peaks h e' <;>
        simp [h1,h2] at eq ⊢
    · intro q adj qh _
      obtain ⟨w,wh,_⟩ := higher_neighbor_has_high_white gh (qh.trans th) adj
      exact (high ⟨w,wh⟩).elim

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.flat_black_unique_high_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.cutoff_black_has_upper_contact
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_upper_cap_unique_at_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.cutoff_contact_uses_rim_white

#print axioms HeZhang.FacialMap.Sphere.Branch330.consecutive_cutoff_edges_use_same_cap
