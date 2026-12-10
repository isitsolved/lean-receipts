import HeZhangSphere.RelayNight222MiddleAnchor
import HeZhangSphere.Takeover222CompleteUpperBounded
import HeZhangSphere.Branch330MainPathSingleton
import HeZhangSphere.Branch330FractionalBondsRollback

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open scoped Classical
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace
open private selected_layer_at_black high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private sum_incident_edges link_sides weight_from_sides corner_upper_level corner_lower_level
  from HeZhangSphere.Split222RelayBelowCoarea
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private peak_corner_levels from HeZhangSphere.Branch330FractionalBondsRollback
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem regular_corner_with_two_high_whites_is_root_color
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {g : Face G} (regular : arity P r g = 1)
    {x y : Fin n} (different : x ≠ y)
    (xh : x ∈ highs P r g true) (yh : y ∈ highs P r g true) : c g = c r := by
  have count := packing_length [x,y] (highs P r g true) (by simp [different]) (by simp [xh,yh])
  have bound := (caps P r g).1
  have bound' := (caps P r g).2
  unfold arity at regular
  simp only [List.length_cons,List.length_nil] at count
  have noLowBlack : (lows P r g false).length = 0 := by omega
  have lowWhite : 0 < (lows P r g true).length := by omega
  obtain ⟨z,low⟩ := List.exists_mem_of_length_pos lowWhite
  have zData : z ∈ g.val ∧ P.part z = true ∧ height P r (center z) < height P r (corner g) := by
    simpa [lows,below] using low
  have neighbors (b : Fin n) (touch : Touch g.val z b) : height P r (corner g) < height P r (center b) := by
    have on := (touch_ends touch).2
    have black : P.part b = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) touch),zData.2.1]
    by_contra! notHigh
    have lowB : b ∈ lows P r g false := by
      have ne := radial_ne P r on
      simp [lows,below,black,on,show height P r (center b) < height P r (corner g) by omega]
    have pos := List.length_pos_of_mem lowB
    omega
  exact wedge_color P r c proper ⟨zData.1,zData.2.1,zData.2.2,neighbors⟩

/-- A black vertex touching the retained high shore, the first ring
and the root shore at the common third layer exposes a crossed old
source edge. A new crossing would put two adjacent corners in the root
color, and a centered old crossing would be at a flat saddle. -/
private theorem first_saddle_black_transition_exposes_outer
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {k : ℕ} (positive : 0 < k) (floor : k = min (level P r u) (level P r v))
    (fanSafe : ∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = k →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e))
    {x : Fin n} (black : P.part x = false) (lev : level P r x = k)
    {g h z : Face G} (xg : x ∈ g.val) (xh : x ∈ h.val) (xz : x ∈ z.val)
    (gHeight : height P r (corner g) = 6*k) (hHeight : 6*k < height P r (corner h))
    (gSide : cut.bond.shore g = !cut.bond.shore r)
    (hSide : cut.bond.shore h = !cut.bond.shore r) (zRoot : cut.bond.shore z = cut.bond.shore r) :
    ∃ e : Edge G, (e ∈ cut.ab ∨ e ∈ cut.ca) ∧ atVertex x e ∧ selected P r e ∧
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ oldEdgeLayer P r e = k := by
  classical
  let c := classColor (G := G) A B
  let s := cut.bond.shore
  have proper := classColor_proper part ac bc cc
  have clash : s r ≠ !s r := by cases s r <;> decide
  have gz : g ≠ z := fun eq => clash (zRoot.symm.trans (eq ▸ gSide))
  have hz : h ≠ z := fun eq => clash (zRoot.symm.trans (eq ▸ hSide))
  have gh : g ≠ h := by intro e; rw [e] at gHeight; omega
  have range (f : Face G) (xf : x ∈ f.val) :
      height P r (corner f) = 6*k ∨ height P r (corner f) = 6*(k+1) := by
    have rad := height_of_radius P r xf
    have mf := height_mod P r (corner f)
    have mx := height_mod P r (center x)
    simp [phase,black] at rad mf mx
    unfold level at lev
    omega
  have hH : height P r (corner h) = 6*(k+1) := (range h xh).resolve_left (by omega)
  rcases range z xz with zH | zH
  · obtain ⟨e,atX,side⟩ := incident_dual_edge xg xz gz
    have cross : s (left G e) ≠ s (right G e) := (cross_iff_slots (s := s) side).mpr (by
      change cut.bond.shore g ≠ cut.bond.shore z
      rw [gSide,zRoot]
      exact clash.symm)
    have isOld : selected P r e := by
      by_cases fresh : selected P r e
      · exact fresh
      exfalso
      obtain ⟨y,adj,atY,selection⟩ := edge_at P r atX
      have yl : level P r y = k := by
        have eq : level P r x = level P r y :=
          Classical.not_not.mp (fun diff => fresh (selection.mpr diff))
        omega
      have yWhite : P.part y = true := by simp [P.cross _ _ adj,black]
      have yHeight : height P r (center y) = 6*k+4 := by
        have mod := height_mod P r (center y)
        simp [phase,yWhite] at mod
        unfold level at yl
        omega
      have yg := endpoints_on_face atY (show g ∈ sides e by simp [side])
      have yz := endpoints_on_face atY (show z ∈ sides e by simp [side])
      have offH : y ∉ h.val := by
        obtain ⟨L⟩ := link_exists (G := G) x
        obtain ⟨i,yi⟩ := L.neighbors y adj
        have off : y ∉ (L.face i).val := fun on =>
          ((neighbor_on_corner L i i).mp (yi.symm ▸ on)) rfl
        rcases triangle_faces xg xz xh gz gh hz.symm (L.incident i) with toG|toZ|toH
        · exact (off (toG.symm ▸ yg)).elim
        · exact (off (toZ.symm ▸ yz)).elim
        · exact toH ▸ off
      have rootColor (f : Face G) (xf : x ∈ f.val) (yf : y ∈ f.val)
          (fh : height P r (corner f) = 6*k) : c f = c r := by
        obtain ⟨n,touchF,touchH⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
          (List.mem_toFinset.mp h.property) xf xh
        have nH := (touch_ends touchH).2
        have nF := (touch_ends touchF).2
        have white : P.part n = true := by
          simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp h.property) touchH),black]
        have rad := height_of_radius P r nH
        simp [phase,white,hH] at rad
        have highN : n ∈ highs P r f true := (high_mem P r).mpr ⟨nF,white,by omega⟩
        have highY : y ∈ highs P r f true := (high_mem P r).mpr ⟨yf,yWhite,by omega⟩
        have ne : n ≠ y := fun eq => offH (eq ▸ nH)
        have nr : f ≠ r := by intro eq; rw [eq,root_height] at fh; omega
        have np (m : Face G) (zero : arity P r m = 0) : f ≠ m := by
          intro eq
          exact Nat.lt_asymm (show height P r (corner f) < height P r (center y) by omega)
            (zero_arity_centers P r nr (eq.symm ▸ zero) y yf)
        have regular := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1
          f nr (np p first.integer) (np t second.integer)
        exact regular_corner_with_two_high_whites_is_root_color P r proper regular ne highN highY
      exact gz (around_distinct G c proper xg xz ((rootColor g xg yg gHeight).trans (rootColor z xz yz zH).symm))
    have eq := selected_at_height P r isOld (show g ∈ sides e by simp [side])
    change height P r (corner g) = 6*oldEdgeLayer P r e at eq
    have band : oldEdgeLayer P r e = k := by omega
    have on := (relay_crossing P cut.loads cut.bond.flat e cross).mp isOld
    rcases on with oa|ob|oc
    · exact ⟨e,.inl oa,atX,isOld,cross,band⟩
    · have atCenter := guarded_middle_floor_removal P r cut.gate ob isOld (band.trans floor)
      exfalso
      have flatCenter {v w : Fin n} {p : Face G} (port : MixedPort P r v p w)
          (on : atVertex v e) : False := by
        obtain ⟨f,third,fh⟩ := mixed_centered_old_third P r port on isOld
        have xv := same_black_endpoint atX on black third.black
        have hF := (third.flat h (xv ▸ xh)).trans (fh.trans (congrArg (fun j => 6*j) band))
        exact (Nat.ne_of_gt hHeight) hF
      exact atCenter.elim (flatCenter first.port) (flatCenter second.port)
    · exact ⟨e,.inr oc,atX,isOld,cross,band⟩
  · have fan : Fan P r g x := by
      refine ⟨black,xg,?_⟩
      intro f xf off
      rcases triangle_faces xg xh xz gh gz hz xf with rfl|rfl|rfl
      · exact (off rfl).elim
      · omega
      · omega
    obtain ⟨e,on,side⟩ := incident_dual_edge xg xz gz
    have distinct : s g ≠ s z := by
      change cut.bond.shore g ≠ cut.bond.shore z
      rw [gSide,zRoot]
      exact clash.symm
    exact ((cross_iff_slots (s := s) side).mpr distinct (fanSafe fan lev e on)).elim

private theorem third_black_transition_exposes_outer
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {k : ℕ} {q t' : Face G} (third : Third P r q u) (other : Third P r t' v)
    (uk : level P r u = k) (vk : level P r v = k)
    {x : Fin n} (black : P.part x = false) (lev : level P r x = k)
    {g h z : Face G} (xg : x ∈ g.val) (xh : x ∈ h.val) (xz : x ∈ z.val)
    (gHeight : height P r (corner g) = 6*k) (hHeight : 6*k < height P r (corner h))
    (gSide : cut.bond.shore g = !cut.bond.shore r)
    (hSide : cut.bond.shore h = !cut.bond.shore r) (zRoot : cut.bond.shore z = cut.bond.shore r) :
    ∃ e : Edge G, (e ∈ cut.ab ∨ e ∈ cut.ca) ∧ atVertex x e ∧ selected P r e ∧
      cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧ oldEdgeLayer P r e = k := by
  have qh := (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) uk)
  have th := (Third.corner_height_eq_layer P r other).trans (congrArg (fun j => 6*j) vk)
  have positive : 0 < k := uk ▸ Third.has_positive_level P r third
  have noFan {f : Face G} {b : Fin n} (fan : Fan P r f b) (lev : level P r b = k) : False := by
    obtain ⟨base,j,arm,fh⟩ := every_fan_on_arm P r fan
    have bh := height_of_radius P r fan.2.1
    have high := fan_black_high P r fan b fan.2.1 fan.1
    have rem := height_mod P r (center b)
    simp [phase,fan.1] at bh rem
    unfold level at lev
    exact relay_pair_of_third_stops_no_fan P r different sq third other qh th (by omega) fan
  exact first_saddle_black_transition_exposes_outer P r part ac bc cc qa qb qc ra sq none pb tc
    first second cut positive (by simp [uk,vk]) (fun fan lev _ _ => (noFan fan lev).elim)
    black lev xg xh xz gHeight hHeight gSide hSide zRoot

private def transitionWeight (a b : Fin 3) : ℤ :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0

private theorem transitionWeight_comm (a b : Fin 3) : transitionWeight a b = transitionWeight b a := by
  revert a b
  decide

private theorem transition_weight_sides (l : Face G → Fin 3) {e : Edge G} {a b : Face G}
    (side : sides e = {a,b}) :
    transitionWeight (l (left G e)) (l (right G e)) = transitionWeight (l a) (l b) := by
  obtain ⟨c,proper⟩ := face_three_color G
  have leftOn : left G e ∈ sides e := by simp [sides]
  have rightOn : right G e ∈ sides e := by simp [sides]
  have no : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  rw [side,Finset.mem_insert,Finset.mem_singleton] at leftOn rightOn
  rcases leftOn with left|left <;> rcases rightOn with right|right
  · exact (no (left.trans right.symm)).elim
  · simp [left,right]
  · simpa [left,right] using transitionWeight_comm (l b) (l a)
  · exact (no (left.trans right.symm)).elim

private theorem transition_weight_count (f : Fin 3 → Fin 3) :
    (∑ j : Fin 3, transitionWeight (f (j+1)) (f (j+2))) ≤ 2 ∧
    ((∀ i, f i ≠ 0) → (∃ i, f i = 1) → (∃ i, f i = 2) →
     (∑ j : Fin 3, transitionWeight (f (j+1)) (f (j+2))) = 2) ∧
    ((∃ i, f i = 0) → (∑ j : Fin 3, transitionWeight (f (j+1)) (f (j+2))) ≤ 1) := by
  revert f
  decide

open Classical in
private def ringLost (s : Face G → Bool) (k : ℕ) (x : Fin n) :=
  Strict s (!s r) x ∧ ∃ q : Face G, x ∈ q.val ∧ height P r (corner q) = 6*k

open Classical in
private noncomputable def ringBlack (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ ringLost P r s k x)

open Classical in
private noncomputable def ringUpperBlack (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ ringLost P r s k x ∧
    ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))

open Classical in
private noncomputable def ringWhite (s : Face G → Bool) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ ringLost P r s k x)

private theorem ringUpperBlack_subset (s : Face G → Bool) (k : ℕ) :
    ringUpperBlack P r s k ⊆ ringBlack P r s k := by
  intro x hx
  obtain ⟨_,black,layer,lost,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,layer,lost⟩

private theorem ringUpperBlack_card_le (s : Face G → Bool) (k : ℕ) :
    (ringUpperBlack P r s k).card ≤ (ringBlack P r s k).card :=
  Finset.card_le_card (ringUpperBlack_subset P r s k)

private theorem ringUpperBlack_card_lt {s : Face G → Bool} {k : ℕ} {x : Fin n}
    (black : P.part x = false) (lev : level P r x = k) (pure : Strict s (!s r) x)
    (flat : ∀ g, x ∈ g.val → height P r (corner g) = 6*k) :
    (ringUpperBlack P r s k).card < (ringBlack P r s k).card := by
  classical
  obtain ⟨L⟩ := link_exists (G := G) x
  have on : x ∈ ringBlack P r s k := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,black,lev,pure,L.face 0,L.incident 0,flat _ (L.incident 0)⟩
  have off : x ∉ ringUpperBlack P r s k := by
    intro mem
    obtain ⟨_,_,_,_,g,xg,high⟩ := Finset.mem_filter.mp mem
    exact (Nat.ne_of_gt high) (flat g xg)
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨ringUpperBlack_subset P r s k,fun eq => off (eq.symm ▸ on)⟩

/-- Edges between the lost first ring and retained high faces count
twice at each lost white. A nonstrict black vertex on such an edge
can contribute only one, and must lie in the given defect set. -/
private theorem third_lost_white_count {s : Face G → Bool} {k : ℕ}
    (defects : Finset (Fin n))
    (highWhite : ∀ x, P.part x = true → level P r x = k →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))
    (blackStrict : ∀ x, P.part x = false → level P r x = k →
      (∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r) →
      (∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) ∧ s g = !s r) →
      Strict s (!s r) x ∨ x ∈ defects) :
    2*((ringWhite P r s k).card : ℤ) ≤
      2*((ringUpperBlack P r s k).card : ℤ)+(defects.card : ℤ) := by
  classical
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let goesHigh (x : Fin n) := ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x ∧ goesHigh x)
  let exceptional := defects.filter (fun x => P.part x = false ∧ level P r x = k ∧ ¬lost x)
  let l (g : Face G) : Fin 3 := if s g = s r then 0 else if 6*k < height P r (corner g) then 2 else 1
  let weight (e : Edge G) : ℤ := transitionWeight (l (left G e)) (l (right G e))
  let spinK (x : Fin n) : ℤ := if level P r x = k then spin P x else 0
  let D (x : Fin n) (e : Edge G) : ℤ := if atVertex x e then spinK x * weight e else 0
  have lowLabel {g : Face G} (tag : l g = 1) : height P r (corner g) ≤ 6*k ∧ s g = !s r := by
    dsimp [l] at tag
    split at tag
    · contradiction
    · rename_i dif
      split at tag
      · contradiction
      · exact ⟨by omega,(by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ dif⟩
  have highLabel {g : Face G} (tag : l g = 2) : 6*k < height P r (corner g) ∧ s g = !s r := by
    dsimp [l] at tag
    split at tag
    · contradiction
    · rename_i dif
      split at tag
      · exact ⟨by assumption,(by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ dif⟩
      · contradiction
  have nonroot {g : Face G} (opp : s g = !s r) : s g ≠ s r :=
    (by decide : ∀ a b : Bool, a = !b → a ≠ b) _ _ opp
  have total (x : Fin n) :
      (∑ e : Edge G, if atVertex x e then weight e else 0) ≤ 2 ∧
      ((∀ e, atVertex x e → weight e = 0) → (∑ e : Edge G, if atVertex x e then weight e else 0) = 0) ∧
      ((Strict s (!s r) x ∧ (∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k) ∧
        (∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))) →
        (∑ e : Edge G, if atVertex x e then weight e else 0) = 2) ∧
      ((∃ g : Face G, x ∈ g.val ∧ s g = s r) →
        (∑ e : Edge G, if atVertex x e then weight e else 0) ≤ 1) := by
    obtain ⟨L⟩ := link_exists (G := G) x
    let f (j : Fin 3) := l (L.face j)
    rw [sum_incident_edges L]
    have edge (j : Fin 3) : weight (undirected (dartOf G (L.adjacent j))) =
        transitionWeight (f (j+1)) (f (j+2)) := transition_weight_sides l (link_sides L j)
    simp_rw [edge]
    refine ⟨(transition_weight_count f).1,?_,?_,?_⟩
    · intro off
      apply Finset.sum_eq_zero
      intro j _
      rw [←edge]
      exact off _ (dart_incident _).1
    · rintro ⟨pure,⟨g,xg,gh⟩,⟨h,xh,hh⟩⟩
      apply (transition_weight_count f).2.1
      · intro j
        have opp := nonroot (pure _ (L.incident j))
        simp only [f,l,if_neg opp]
        split <;> decide
      · obtain ⟨j,eq⟩ := L.corners g xg
        exact ⟨j,by simp [f,l,eq,nonroot (pure g xg),gh]⟩
      · obtain ⟨j,eq⟩ := L.corners h xh
        exact ⟨j,by simp [f,l,eq,nonroot (pure h xh),hh]⟩
    · rintro ⟨g,xg,root⟩
      obtain ⟨j,eq⟩ := L.corners g xg
      exact (transition_weight_count f).2.2 ⟨j,by simp [f,l,eq,root]⟩
  have blackZero (x : Fin n) (black : P.part x = false) (lev : level P r x = k) (notLost : ¬lost x)
      (safe : x ∉ defects ∨ Strict s (!s r) x) : ∀ e, atVertex x e → weight e = 0 := by
    intro e on
    by_cases other : weight e = 0
    · exact other
    exfalso
    have lr : (l (left G e) = 1 ∧ l (right G e) = 2) ∨
        (l (left G e) = 2 ∧ l (right G e) = 1) :=
      Classical.byContradiction (fun no => other (if_neg no))
    have xl := endpoints_on_face on (show left G e ∈ sides e by simp [sides])
    have xr := endpoints_on_face on (show right G e ∈ sides e by simp [sides])
    have lose {g h : Face G} (xg : x ∈ g.val) (xh : x ∈ h.val)
        (low : l g = 1) (hi : l h = 2) : lost x := by
      obtain ⟨gle,gs⟩ := lowLabel low
      obtain ⟨hh,hs⟩ := highLabel hi
      have ge := lower_relay_corner_height_ge_layer P r lev xg
      have gh : height P r (corner g) = 6*k := by omega
      have pure : Strict s (!s r) x := by
        rcases safe with off|strict
        · exact (blackStrict x black lev ⟨g,xg,gh,gs⟩ ⟨h,xh,hh,hs⟩).resolve_right off
        · exact strict
      exact ⟨pure,g,xg,gh⟩
    exact notLost (lr.elim (fun h => lose xl xr h.1 h.2) (fun h => lose xr xl h.2 h.1))
  have highZero (x : Fin n) (flat : ¬goesHigh x) :
      ∀ e, atVertex x e → weight e = 0 := by
    intro e on
    by_cases zero : weight e = 0
    · exact zero
    exfalso
    have tags : (l (left G e) = 1 ∧ l (right G e) = 2) ∨
        (l (left G e) = 2 ∧ l (right G e) = 1) :=
      Classical.byContradiction (fun no => zero (if_neg no))
    rcases tags with ⟨_,hi⟩|⟨hi,_⟩
    · exact flat ⟨right G e,endpoints_on_face on (by simp [sides]),(highLabel hi).1⟩
    · exact flat ⟨left G e,endpoints_on_face on (by simp [sides]),(highLabel hi).1⟩
  have localBound (x : Fin n) : (∑ e : Edge G, D x e) ≤
      ((if x ∈ B then 2 else 0) - (if x ∈ W then 2 else 0)) + (if x ∈ exceptional then 1 else 0) := by
    have factor : (∑ e : Edge G, D x e) = spinK x * (∑ e : Edge G, if atVertex x e then weight e else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      by_cases on : atVertex x e <;> simp [D,on]
    rw [factor]
    by_cases lev : level P r x = k
    · cases co : P.part x
      · by_cases yes : lost x
        · by_cases up : goesHigh x
          · simpa [B,W,exceptional,spinK,spin,co,lev,yes,up] using (total x).1
          · rw [(total x).2.1 (highZero x up)]
            simp [B,W,exceptional,spinK,spin,co,lev,yes,up]
        · by_cases hit : x ∈ defects
          · have one : (∑ e : Edge G, if atVertex x e then weight e else 0) ≤ 1 := by
              by_cases pure : Strict s (!s r) x
              · rw [(total x).2.1 (blackZero x co lev yes (.inr pure))]
                norm_num
              · have root : ∃ g : Face G, x ∈ g.val ∧ s g = s r := by
                  apply Classical.byContradiction
                  intro no
                  exact pure (fun g xg => (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _
                    (fun eq => no ⟨g,xg,eq⟩))
                exact (total x).2.2.2 root
            simpa [B,W,exceptional,spinK,spin,co,lev,yes,hit] using one
          · rw [(total x).2.1 (blackZero x co lev yes (.inl hit))]
            simp [B,W,exceptional,spinK,spin,co,lev,yes,hit]
      · by_cases yes : lost x
        · have eq := (total x).2.2.1 ⟨yes.1,yes.2,highWhite x co lev⟩
          rw [eq]
          simp [B,W,exceptional,spinK,spin,co,lev,yes]
        · have nonneg : 0 ≤ (∑ e : Edge G, if atVertex x e then weight e else 0) := by
            apply Finset.sum_nonneg
            intro e _
            by_cases on : atVertex x e
            · rw [if_pos on]
              unfold weight transitionWeight
              split <;> norm_num
            · simp [on]
          simpa [B,W,exceptional,spinK,spin,co,lev,yes] using neg_nonpos.mpr nonneg
    · simp [B,W,exceptional,spinK,lev]
  have each (e : Edge G) : (∑ x : Fin n, D x e) = 0 := by
    have ne : src G e ≠ dst G e := ne_of_lt e.property
    have terms (x : Fin n) :
        D x e = (if x = src G e then spinK x * weight e else 0) +
          (if x = dst G e then spinK x * weight e else 0) := by
      by_cases a : x = src G e <;> by_cases b : x = dst G e
      · exact (ne (a.symm.trans b)).elim
      · subst x
        simp [D,atVertex,ne]
      · subst x
        simp [D,atVertex,ne,ne.symm]
      · simp [D,atVertex,a,b,Ne.symm a,Ne.symm b]
    simp_rw [terms]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,←add_mul]
    by_cases yes : weight e = 0
    · simp [yes]
    have tags : (l (left G e) = 1 ∧ l (right G e) = 2) ∨
        (l (left G e) = 2 ∧ l (right G e) = 1) :=
      Classical.byContradiction (fun no => yes (if_neg no))
    obtain ⟨xl,yl⟩ := side_contains (show left G e ∈ sides e by simp [sides])
    obtain ⟨xr,yr⟩ := side_contains (show right G e ∈ sides e by simp [sides])
    have levs : level P r (src G e) = k ∧ level P r (dst G e) = k := by
      rcases tags with ⟨l,h⟩|⟨h,l⟩
      · exact ⟨le_antisymm (corner_upper_level P r xl (lowLabel l).1) (corner_lower_level P r xr (highLabel h).1),
          le_antisymm (corner_upper_level P r yl (lowLabel l).1) (corner_lower_level P r yr (highLabel h).1)⟩
      · exact ⟨le_antisymm (corner_upper_level P r xr (lowLabel l).1) (corner_lower_level P r xl (highLabel h).1),
          le_antisymm (corner_upper_level P r yr (lowLabel l).1) (corner_lower_level P r yl (highLabel h).1)⟩
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    have flip := P.cross _ _ adj
    cases col : P.part (src G e) <;> simp [spinK,spin,levs.1,levs.2,col,flip]
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ => localBound x)
  rw [Finset.sum_comm] at sum
  simp_rw [each,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,Finset.filter_mem_eq_inter,Finset.univ_inter] at sum
  change 0 ≤ (B.card : ℤ)*2-(W.card : ℤ)*2+(exceptional.card : ℤ)*1 at sum
  have whiteEq : W = ringWhite P r s k := by
    ext x
    simp [W,lost,ringWhite,ringLost]
  have blackEq : B = ringUpperBlack P r s k := by
    ext x
    simp [B,lost,goesHigh,ringUpperBlack,ringLost]
  rw [←whiteEq,←blackEq]
  have limit : exceptional.card ≤ defects.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega


private theorem rollback_charge_from_third_loss {s : Face G → Bool} {k : ℕ} {lossLimit : ℤ}
    (balanced : charge P s (!s r) = 0)
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (below : ∀ g : Face G, height P r (corner g) < 6*k → s g = s r)
    (loss : ((ringWhite P r s k).card : ℤ) ≤ ((ringBlack P r s k).card : ℤ)+lossLimit) :
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    (-lossLimit ≤ charge P S (!S r)) := by
  classical
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have sr : S r = s r := by simp [S,root_height]
  have clash : s r ≠ !s r := by cases s r <;> decide
  let ring (x : Fin n) := ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let lost (x : Fin n) := Strict s (!s r) x ∧ ring x
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  have strictS (x : Fin n) : Strict S (!S r) x ↔ Strict s (!s r) x ∧ ¬ring x := by
    rw [sr]
    constructor
    · intro mark
      have high (g : Face G) (xg : x ∈ g.val) : 6*k < height P r (corner g) := by
        by_contra h
        exact clash (by simpa [S,h] using mark g xg)
      refine ⟨fun g xg => by simpa [S,high g xg] using mark g xg,?_⟩
      rintro ⟨g,xg,gh⟩
      have := high g xg
      omega
    · rintro ⟨mark,notRing⟩ g xg
      have high : 6*k < height P r (corner g) := by
        by_contra! le
        rcases le.eq_or_lt with eq | lt
        · exact notRing ⟨g,xg,eq⟩
        · exact clash ((below g lt).symm.trans (mark g xg))
      simp [S,high,mark g xg]
  have lostAt {x : Fin n} (hx : lost x) : level P r x = k := by
    have lo := pureAt x hx.1
    obtain ⟨g,xg,gh⟩ := hx.2
    exact le_antisymm (corner_upper_level P r xg gh.le) lo
  have split (x : Fin n) :
      (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
      (if Strict S (!S r) x then if P.part x then (1 : ℤ) else -1 else 0) +
      (if x ∈ W then (1 : ℤ) else 0) - (if x ∈ B then (1 : ℤ) else 0) := by
    by_cases pure : Strict s (!s r) x <;> by_cases on : ring x <;> cases col : P.part x
    all_goals simp [strictS,W,B,lost,pure,on,col]
    all_goals simp [lostAt ⟨pure,on⟩]
  change -lossLimit ≤ charge P S (!S r)
  have whiteEq : W = ringWhite P r s k := by
    ext x
    simp [W,lost,ring,ringWhite,ringLost]
  have blackEq : B = ringBlack P r s k := by
    ext x
    simp [B,lost,ring,ringBlack,ringLost]
  have wb : (W.card : ℤ) ≤ (B.card : ℤ)+lossLimit := by
    simpa only [whiteEq,blackEq] using loss
  unfold charge at balanced ⊢
  simp_rw [split,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at balanced
  omega

/-- The bounded first ring with centered old crossings is impossible.
The first-layer rollback preserves nonnegative charge, and both
original source rays have already stopped. -/
theorem GuardedRelayResidual.no_centered_first_bounded_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (noOuter : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer → e ∉ cut.ab ∧ e ∉ cut.ca)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  have clash : s r ≠ !s r := by cases s r <;> decide
  obtain ⟨f,ft,fh,fOld,fBand,_⟩ := cut.bond.firstCrossings true
  have fCross : s (left G f) ≠ s (right G f) := by
    have dir : s (tail P f) ≠ s (head P f) := by simp [s,ft,fh]
    cases color : P.part (src G f) <;> simpa [tail,head,color,ne_comm] using dir
  have centered (d : Edge G) (cutD : s (left G d) ≠ s (right G d))
      (old : selected P r d) (band : oldEdgeLayer P r d = min (level P r u) (level P r v)) :
      d ∈ cut.bt ∧ (atVertex u d ∨ atVertex v d) := by
    have off := noOuter d cutD old (band.trans atFloor.symm)
    have mem := (((relay_crossing P cut.loads cut.bond.flat d cutD).mp old).resolve_left off.1).resolve_right off.2
    exact ⟨mem,guarded_middle_floor_removal P r cut.gate mem old band⟩
  obtain ⟨same,a,_,d,_,au,dv,_,_,_,pair⟩ := centered_floor_crossings_form_pair P r different first second
    cut.loads cut.bond.flat fCross fOld (fBand.trans atFloor) centered
  have uk : level P r u = k := by simp [k,atFloor,same]
  have vk : level P r v = k := same.symm.trans uk
  obtain ⟨q,third,_⟩ := mixed_centered_old_third P r first.port au ((pair a).mpr (.inl rfl)).2.1
  obtain ⟨t',other,_⟩ := mixed_centered_old_third P r second.port dv ((pair d).mpr (.inr rfl)).2.1
  have pureAt := cut.centered_first_floor_strict_levels P r part ac bc cc ra sq different
    first second source atFloor noOuter
  have late : max (level P r u) (level P r v) ≤ k := by simp [uk,vk]
  have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second late
  have wHigh : k < level P r w := by
    have := upper_arm_floor P r (relay_shared_floors P r first second different same.le).1
    omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have highWhite (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    apply Classical.byContradiction
    intro noneHigh
    have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
      Nat.le_of_not_gt (fun h => noneHigh ⟨g,xg,h⟩)
    have eq := unique x (flat_white_is_peak P r white lev flat)
    exact (Nat.ne_of_gt wHigh) (eq ▸ lev)
  have blackStrict (x : Fin n) (black : P.part x = false) (lev : level P r x = k)
      (low : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r)
      (high : ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) ∧ s h = !s r) :
      Strict s (!s r) x := by
    obtain ⟨g,xg,gh,gs⟩ := low
    obtain ⟨h,xh,hh,hs⟩ := high
    intro z xz
    apply Classical.byContradiction
    intro bad
    have hRoot : s z = s r := (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ bad
    obtain ⟨e,on,_,old,band⟩ := third_black_transition_exposes_outer P r part ac bc cc qa qb qc ra sq none
      different pb tc first second cut third other uk vk black lev xg xh xz gh hh gs hs hRoot
    exact on.elim (fun h => (noOuter e band.1 old band.2).1 h)
      (fun h => (noOuter e band.1 old band.2).2 h)
  have lossCount := third_lost_white_count P r ∅ highWhite (fun x b l g h => .inl (blackStrict x b l g h))
  simp only [Finset.card_empty,Nat.cast_zero] at lossCount
  have active := ringUpperBlack_card_le P r s k
  have below (g : Face G) (gh : height P r (corner g) < 6*k) : s g = s r :=
    cut.bond.root_shore_below_first_layer P r gh
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let R := highShore P r S k
  have sr : S r = s r := by simp [S,root_height]
  have chargeBound : 0 ≤ charge P S (!S r) := by
    have loss := rollback_charge_from_third_loss P r (s := s) (k := k) (lossLimit := 0)
      (cut.bond.balanced _) pureAt below (by
        omega)
    simpa only [neg_zero] using loss
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r bounded
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  have zero : boundaryLength (G := G) R = 0 := by
    change (boundaryLength (G := G) R : ℤ) ≤
      -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
    rw [noEar,Finset.card_empty] at width
    omega
  obtain ⟨_,_,_,highShore'⟩ := cut.centered_first_floor_high_shore P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source atFloor noOuter bounded
  obtain ⟨L⟩ := link_exists (G := G) w
  let g := L.face 0
  have wg : w ∈ g.val := L.incident 0
  have gh : 6*k+4 < height P r (corner g) := by
    have radius := height_of_radius P r wg
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    unfold level at wHigh
    cases color : P.part w <;> simp [phase,color] at radius <;> omega
  have wh : 6*k+4 < height P r (center w) := gh.trans (first.fractional.1 g wg)
  have gSide : s g = !s r := (highShore' g gh).mpr ⟨gh,.single ⟨Spoke.out wg,gh,wh⟩⟩
  have wp : Strict s (!s r) w := gSide ▸ strict_above_bounded P r bounded wHigh wg
  have yes : R w = true := decide_eq_true ⟨wHigh,(kept w wHigh).mpr wp⟩
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have no : R x = false := by
    apply decide_eq_false
    intro hit
    exact clash (sr.symm.trans (hit.2 r xr |>.trans (congrArg Bool.not sr)))
  have widthLow := at_least_three_crossings (G := G) R ⟨w,yes⟩ ⟨x,no⟩
  omega

/-- A bounded common-third omission has at most three old edges
leaving its strict high shore. The only possible charge defects
come from the two unique old source withdrawals. -/
theorem GuardedRelayResidual.bounded_same_third_first_width_detail
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
    boundaryLength (G := G) R ≤ 3 ∧
      (((∀ e ∈ cut.ab, selected P r e → oldEdgeLayer P r e = k → s (left G e) = s (right G e)) ∨
        (∃ x, P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x ∧
          ∀ g, x ∈ g.val → height P r (corner g) = 6*k)) → boundaryLength (G := G) R = 0) := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let hit (x : Fin n) (es : List (Edge G)) :=
    P.part x = false ∧ ∃ e ∈ es, atVertex x e ∧ selected P r e ∧ oldEdgeLayer P r e = k ∧
      s (left G e) ≠ s (right G e)
  let DA := Finset.univ.filter (fun x => hit x cut.ab)
  let DC := Finset.univ.filter (fun x => hit x cut.ca)
  have perList {es : List (Edge G)} (once : OneRemovalPerLayer P r es) :
      (Finset.univ.filter (fun x => hit x es)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xb,e,eMem,eX,eOld,eBand,_⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yb,d,dMem,dY,dOld,dBand,_⟩ := (Finset.mem_filter.mp hy).2
    have same := once e eMem eOld d dMem dOld (eBand.trans dBand.symm)
    exact same_black_endpoint eX (same.symm ▸ dY) xb yb
  have defects : (DA ∪ DC).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (perList source.onceA) (perList source.onceC))
  have pureAt := cut.same_third_floor_strict_levels P r sq different first second source third other uk vk
  have below (g : Face G) (gh : height P r (corner g) < 6*k) : s g = s r :=
    cut.bond.root_shore_below_first_layer P r gh
  have wHigh : k < level P r w := by
    have order : level P r u ≤ level P r v := by omega
    have floor := upper_arm_floor P r (relay_shared_floors P r first second different order).1
    omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have highWhite (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    apply Classical.byContradiction
    intro noHigh
    have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
      Nat.le_of_not_gt (fun h => noHigh ⟨g,xg,h⟩)
    exact (Nat.ne_of_gt wHigh) (unique x (flat_white_is_peak P r white lev flat) ▸ lev)
  have exposure (x : Fin n) (black : P.part x = false) (lev : level P r x = k)
      (low : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r)
      (high : ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) ∧ s h = !s r) :
      Strict s (!s r) x ∨ x ∈ DA ∪ DC := by
    by_cases pure : Strict s (!s r) x
    · exact .inl pure
    right
    obtain ⟨g,xg,gh,gs⟩ := low
    obtain ⟨h,xh,hh,hs⟩ := high
    obtain ⟨a,xa,root⟩ : ∃ a : Face G, x ∈ a.val ∧ s a = s r := by
      apply Classical.byContradiction
      intro missing
      exact pure (fun a xa => (by decide : ∀ c d : Bool, c ≠ d → c = !d) _ _
        (fun eq => missing ⟨a,xa,eq⟩))
    obtain ⟨e,on,atX,old,cross,band⟩ := third_black_transition_exposes_outer P r part ac bc cc qa qb qc ra sq none
      different pb tc first second cut third other uk.symm vk.symm black lev xg xh xa gh hh gs hs root
    apply Finset.mem_union.mpr
    rcases on with left|right
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,e,left,atX,old,band,cross⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,e,right,atX,old,band,cross⟩)
  have lossCount := third_lost_white_count P r (DA ∪ DC) highWhite exposure
  have active := ringUpperBlack_card_le P r s k
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let R := highShore P r S k
  have chargeBound : -1 ≤ charge P S (!S r) := by
    exact rollback_charge_from_third_loss P r (s := s) (k := k) (lossLimit := 1)
      (cut.bond.balanced _) pureAt below (by
        omega)
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r bounded
  have noEar := no_full_ear_after_both_mixed_saddles P r sq different first second
    (show max (level P r u) (level P r v) ≤ k by omega)
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  have bound : boundaryLength (G := G) R ≤ 3 := by
    change (boundaryLength (G := G) R : ℤ) ≤
      -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
    rw [noEar,Finset.card_empty] at width
    omega
  have agree : (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) = R := by
    funext x
    change decide (k < level P r x ∧ Strict s (!s r) x) =
      decide (k < level P r x ∧ Strict S (!S r) x)
    by_cases inside : k < level P r x ∧ Strict s (!s r) x
    · rw [decide_eq_true inside,decide_eq_true ⟨inside.1,(kept x inside.1).mpr inside.2⟩]
    · rw [decide_eq_false inside,decide_eq_false (fun h => inside ⟨h.1,(kept x h.1).mp h.2⟩)]
  dsimp only
  change boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 ∧ _
  refine ⟨by rw [agree]; exact bound,?_⟩
  intro free
  have zeroCharge : 0 ≤ charge P S (!S r) := by
    have losses : ((ringWhite P r s k).card : ℤ) ≤ ((ringBlack P r s k).card : ℤ)+0 := by
      rcases free with noCross|⟨x,black,level',strict,flat⟩
      · have noA : DA = ∅ := by
          ext x
          have absent : x ∉ DA := by
            intro member
            obtain ⟨_,e,on,_,old,band,cross⟩ := (Finset.mem_filter.mp member).2
            exact cross (noCross e on old band)
          simpa using absent
        have limited : (DA ∪ DC).card ≤ 1 := by simpa [noA] using perList source.onceC
        omega
      · have slack : (ringUpperBlack P r s k).card < (ringBlack P r s k).card :=
          ringUpperBlack_card_lt P r black level' strict flat
        omega
    simpa only [neg_zero] using rollback_charge_from_third_loss P r (s := s) (k := k) (lossLimit := 0)
      (cut.bond.balanced _) pureAt below losses
  change boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) = 0
  rw [agree]
  change (boundaryLength (G := G) R : ℤ) ≤
    -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
  rw [noEar,Finset.card_empty] at width
  omega

theorem GuardedRelayResidual.bounded_same_third_first_width
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q z : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 := by
  exact (cut.bounded_same_third_first_width_detail P r part ac bc cc qa qb qc ra sq none different pb tc
    first second source third other uk vk bounded).1

/-- If a bounded common-third first omission contains an integer
peak at least two layers higher, the old high shore gives a separating
three-edge cut with two large sides. -/
theorem GuardedRelayResidual.no_deep_bounded_same_third_first_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q z m : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) (other : Third P r z v)
    (uk : cut.bond.firstLayer = level P r u) (vk : cut.bond.firstLayer = level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (zero : arity P r m = 0) (deep : 6*(cut.bond.firstLayer+2) ≤ height P r (corner m))
    (opp : cut.bond.shore m = !cut.bond.shore r) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  have width : boundaryLength (G := G) R ≤ 3 :=
    cut.bounded_same_third_first_width P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source third other uk vk bounded
  have mr : m ≠ r := by intro eq; rw [eq,root_height] at deep; omega
  have above (x : Fin n) (xm : x ∈ m.val) : k < level P r x := by
    have lev := peak_corner_levels P r mr zero x xm
    omega
  have inside (x : Fin n) (xm : x ∈ m.val) : R x = true :=
    decide_eq_true ⟨above x xm,opp ▸ strict_above_bounded P r bounded (above x xm) xm⟩
  have outside (x : Fin n) (xr : x ∈ r.val) : R x = false := by
    apply decide_eq_false
    intro yes
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (yes.2 r xr)
  have nonempty : 0 < m.val.length := by
    rcases (G.facial _ (List.mem_toFinset.mp m.property)).2 with h|h <;> omega
  obtain ⟨a,am⟩ := List.exists_mem_of_length_pos nonempty
  obtain ⟨b,c,bc,tb,tc'⟩ := two_neighbors (List.mem_toFinset.mp m.property) am
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  obtain ⟨y,z,yz,ty,tz⟩ := two_neighbors (List.mem_toFinset.mp r.property) xr
  have widthLow := at_least_three_crossings (G := G) R ⟨a,inside a am⟩ ⟨x,outside x xr⟩
  exact noThree ⟨R,by omega,
    ⟨b,c,inside b (touch_ends tb).2,inside c (touch_ends tc').2,bc⟩,
    ⟨y,z,by simp [outside y (touch_ends ty).2],by simp [outside z (touch_ends tz).2],yz⟩⟩

#print axioms GuardedRelayResidual.no_centered_first_bounded_cut
#print axioms GuardedRelayResidual.bounded_same_third_first_width
#print axioms GuardedRelayResidual.no_deep_bounded_same_third_first_cut

end HeZhang.FacialMap.Sphere.Branch222
