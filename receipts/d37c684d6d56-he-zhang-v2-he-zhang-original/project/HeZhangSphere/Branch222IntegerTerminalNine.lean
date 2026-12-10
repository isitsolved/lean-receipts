import HeZhangSphere.Branch222IntegerTerminalSix
import HeZhangSphere.Branch600SquareCircuit

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem terminal_same_angle {g q : Face G} {b x y : Fin n} (xy : x ≠ y)
    (xAdj : x ∈ G.neighbors b) (yAdj : y ∈ G.neighbors b)
    (qb : b ∈ q.val) (qx : x ∈ q.val) (qy : y ∈ q.val)
    (gb : b ∈ g.val) (gx : x ∈ g.val) (gy : y ∈ g.val) : g = q :=
  shared_angle_unique xy (Disk.facial_induced xAdj gb gx) (Disk.facial_induced yAdj gb gy)
    (Disk.facial_induced xAdj qb qx) (Disk.facial_induced yAdj qb qy)

/-- All four exceptional contacts in a remaining nine-edge level are
actual edges of the two consecutive rhombi and the exceptional hexagon.
Its two external high contacts are distinct. They cannot both lie in
the selected upper wedge, since that would give adjacent square faces. -/
theorem negative_nine_tip_layout
    (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t))
    (zero : charge P s (!s r) = 0)
    (neg : charge P (fun g => if g = q then s r else s g) (!s r) = -1)
    (nine : boundaryLength (G := G) (highShore P r (fun g => if g = q then s r else s g) (j+1)) = 9) :
    let S (g : Face G) := if g = q then s r else s g
    q.val.length = 6 ∧
    ∃ (v : Face G) (b w x y a c : Fin n), Fan P r q b ∧ Arrival P r q b v w ∧
      Strict s (!s r) b ∧ w ∈ lowWhites P r S (j+1) ∧
      x ≠ y ∧ x ∈ q.val ∧ y ∈ q.val ∧ P.part x = true ∧ P.part y = true ∧
      Strict s (!s r) x ∧ Strict s (!s r) y ∧
      b ∈ G.neighbors x ∧ b ∈ G.neighbors y ∧
      a ∈ G.neighbors x ∧ c ∈ G.neighbors y ∧ a ∉ q.val ∧ c ∉ q.val ∧ a ≠ c ∧
      highShore P r S (j+1) a = true ∧ highShore P r S (j+1) c = true ∧
      ¬(a ∈ G.neighbors w ∧ c ∈ G.neighbors w) := by
  classical
  let S (g : Face G) := if g = q then s r else s g
  have root : S r = s r := by simp [S]
  have qr : q ≠ r := by rintro rfl; simp [root_height] at qh
  have oldCut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have nz : charge P S (!S r) = -1 := by simpa [root] using neg
  have mass := original_ear_mass P r oldCut
  change boundaryLength (G := G) (highShore P r S (j+1)) = 9 at nine
  rw [nine,nz] at mass
  have ear : 2 ≤ (lowWhites P r S (j+1)).card := by omega
  obtain ⟨v,b,w,fan,arr,pb,pw,_⟩ := exceptional_tip_next P r rep cut qh opp late
  obtain ⟨x,y,xy,xq,yq,xw,yw,xs,ys⟩ :=
    negative_exceptional_tip_two_whites P r zero fan.2.1 fan.1 pb neg
  obtain ⟨p,b',z,_,ar,_,_,rootU,_⟩ := rep.exception_band P r cut qh.le opp
  have notZ : ¬Strict s (!s r) z := by
    intro pure
    obtain ⟨g,_,_,bg,zg,_,_⟩ := edge_faces ar.across
    have bad := (rootU g bg).symm.trans (pure g zg)
    cases sr : s r <;> simp [sr] at bad
  have xz : x ≠ z := fun h => notZ (h ▸ xs)
  have yz : y ≠ z := fun h => notZ (h ▸ ys)
  have len : q.val.length = 6 := by
    have whites := packing_length [x,y,z] (q.val.filter P.part) (by simp [xy,xz,yz])
      (by simp [xw,yw,xq,yq,ar.wedge.1,ar.wedge.2.1])
    have cap := (G.facial _ (List.mem_toFinset.mp q.property)).2
    have h := face_whites P q
    simp only [List.length_cons,List.length_nil] at whites
    omega
  have wl := (arrival_levels P r fan arr).2.1
  have wp : Strict S (!S r) w := by
    intro g wg
    have gq : g ≠ q := fun e => arr.leftOld (e ▸ wg)
    simpa [S,root,gq] using pw g wg
  have wEar : w ∈ lowWhites P r S (j+1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,arr.wedge.2.1,by omega,wp⟩
  have xb := exceptional_white_touches_raised_black P r rep cut qh opp xq xw xs fan
  have yb := exceptional_white_touches_raised_black P r rep cut qh opp yq yw ys fan
  have bx := G.symmetric _ _ xb
  have by' := G.symmetric _ _ yb
  obtain ⟨a,xa,aq⟩ := terminal_exterior_neighbor xq
  obtain ⟨c,yc,cq⟩ := terminal_exterior_neighbor yq
  have ax := G.symmetric _ _ xa
  have cy := G.symmetric _ _ yc
  have aH := exceptional_white_external_high P r sq qr oldCut ear xq xw
    (exceptional_white_level P r rep cut qh opp xq xw xs) xs xa aq
  have cH := exceptional_white_external_high P r sq qr oldCut ear yq yw
    (exceptional_white_level P r rep cut qh opp yq yw ys) ys yc cq
  have ba : b ≠ a := fun e => aq (e ▸ fan.2.1)
  have bc : b ≠ c := fun e => cq (e ▸ fan.2.1)
  have ac : a ≠ c := by
    rintro rfl
    obtain ⟨g,_,gb,ga,gx,gy⟩ := Disk.square_of_common_neighbors ba xy bx by' ax cy
    exact aq ((terminal_same_angle xy bx by' fan.2.1 xq yq gb gx gy) ▸ ga)
  have xw' : x ≠ w := fun e => arr.leftOld (e ▸ xq)
  have yw' : y ≠ w := fun e => arr.leftOld (e ▸ yq)
  have noBoth : ¬(a ∈ G.neighbors w ∧ c ∈ G.neighbors w) := by
    rintro ⟨wa,wc⟩
    obtain ⟨g,gl,gb,_,gx,gw⟩ := Disk.square_of_common_neighbors ba xw' bx arr.across ax (G.symmetric _ _ wa)
    obtain ⟨h,hl,hb,_,hy,hw⟩ := Disk.square_of_common_neighbors bc yw' by' arr.across cy (G.symmetric _ _ wc)
    have gh : g ≠ h := by
      rintro rfl
      exact arr.leftOld ((terminal_same_angle xy bx by' fan.2.1 xq yq gb gx hy) ▸ gw)
    exact separated ⟨g,h,w,gh,gl,hl,gw,hw⟩
  exact ⟨len,v,b,w,x,y,a,c,fan,arr,pb,wEar,xy,xq,yq,xw,yw,xs,ys,xb,yb,xa,yc,aq,cq,ac,aH,cH,noBoth⟩

private theorem high_shore_single_face_mass {s h} (cut : BoundaryAt s (level P r) h)
    {t : Face G} (ts : s t = !s r) (heightT : height P r (corner t) = 6*(h+1))
    (only : ∀ v, highShore P r s h v = true → v ∈ t.val) :
    boundaryLength (G := G) (highShore P r s h) = 3*arity P r t := by
  classical
  let R := highShore P r s h
  have vHigh (v : Fin n) : h < level P r v ↔ height P r (corner t) < height P r (center v) := by
    have hm := height_mod P r (center v)
    unfold level
    cases co : P.part v <;> simp [phase,co] at hm <;> omega
  have iffR (v : Fin n) : R v = true ↔ v ∈ t.val ∧ height P r (corner t) < height P r (center v) := by
    constructor
    · intro hx
      exact ⟨only v hx,(vHigh v).mp (of_decide_eq_true hx).1⟩
    · rintro ⟨vt,hi⟩
      have h := (vHigh v).mpr hi
      exact decide_eq_true ⟨h,ts ▸ strict_off_level cut h.ne' vt⟩
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : h+1 ≤ level P r y) : R y = true := by
    obtain ⟨f,_,_,xf,yf,_,_⟩ := edge_faces adj
    have sx := (of_decide_eq_true hx).2 f xf
    exact decide_eq_true ⟨by omega,fun g yg => (strict_off_level cut (by omega : level P r y ≠ h)
      (f := f) yf g yg).trans sx⟩
  have mass := component_mass P r (h+1) R (fun x hx => (of_decide_eq_true hx).1) closed
  have count (co : Bool) : (∑ v : Fin n, if v ∈ (highs P r t co).toFinset then (1 : ℤ) else 0) =
      ((highs P r t co).length : ℤ) := by
    have nd := ((G.facial _ (List.mem_toFinset.mp t.property)).1.filter
      (fun x => (P.part x == co) && decide (height P r (corner t) < height P r (center x))))
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact_mod_cast List.toFinset_card_of_nodup (show (highs P r t co).Nodup from nd)
  have point (v : Fin n) : (if R v then spin P v else (0 : ℤ)) =
      (if v ∈ (highs P r t false).toFinset then 1 else 0) -
      (if v ∈ (highs P r t true).toFinset then 1 else 0) := by
    by_cases z : R v = true
    · obtain ⟨vt,hi⟩ := (iffR v).mp z
      cases c : P.part v <;> simp [z,spin,high_mem,vt,hi,c]
    · cases c : R v
      · have no : ¬(v ∈ t.val ∧ height P r (corner t) < height P r (center v)) := fun h => z ((iffR v).mpr h)
        simp only [c,Bool.false_eq_true,if_false,List.mem_toFinset,high_mem]
        have lo {w : Bool} : ¬(v ∈ t.val ∧ P.part v = w ∧ height P r (corner t) < height P r (center v)) :=
          fun z => no ⟨z.1,z.2.2⟩
        simp [lo]
      · exact False.elim (z c)
  simp_rw [point,Finset.sum_sub_distrib,count] at mass
  have cap := (caps P r t).1
  change boundaryLength (G := G) R = 3*arity P r t
  unfold arity
  change 3*(((highs P r t false).length : ℤ) - (highs P r t true).length) =
    (boundaryLength (G := G) R : ℤ) at mass
  omega

/-- A nine-edge exceptional level needs at least three A faces on the
nonroot side. If it had only two, restoring the exceptional face leaves
every high centroid on the actual terminal, which has mass two. -/
theorem negative_nine_needs_three_A
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {k t f} (rep : Repaired P r k t f) (sd : 2 ≤ arity P r t)
    (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (late : 6*(j+1) < height P r (corner t))
    (atLeast : 2 ≤ Branch330.shoreCount s (!s r) A)
    (nine : boundaryLength (G := G) (highShore P r (fun g => if g = q then s r else s g) (j+1)) = 9) :
    3 ≤ Branch330.shoreCount s (!s r) A := by
  classical
  by_contra! no
  have two : Branch330.shoreCount s (!s r) A = 2 := by omega
  have tall := terminal_gap_two_faces P r part ac bc cc ra rep sd unit cut fan arr qh late opp two
  let S (g : Face G) := if g = q then s r else s g
  have sr : S r = s r := by simp [S]
  have hcut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have ts : S t = !s r := restored_shore_contains_terminal P r part ac bc cc ra rep unit cut fan arr qh opp
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have aColor {g : Face G} (same : c g = c r) : g.val ∈ A := by
    by_contra nh
    by_cases bd : g.val ∈ B
    · simp [c,classColor,ra,nh,bd] at same
    · have twoZero : (2 : ZMod 3) = 0 := by simpa [c,classColor,ra,nh,bd] using same
      exact (by decide : (2 : ZMod 3) ≠ 0) twoZero
  have aq := aColor (Branch411.arrival_color P r c proper fan arr)
  have at' := aColor (saddle_root_color P r c proper sd)
  have qt : q ≠ t := by intro e; rw [e] at qh; omega
  have beforeT : s t = !s r := by simpa [S,qt.symm] using ts
  let H := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = !s r)
  have all : H = {q,t} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl
      · simp [H,aq,opp]
      · simp [H,at',beforeT]
    · change H.card ≤ ({q,t} : Finset (Face G)).card
      rw [Finset.card_pair qt]
      exact two.le
  have only (x : Fin n) (inR : highShore P r S (j+1) x = true) : x ∈ t.val := by
    obtain ⟨v,va,xv⟩ := Disk.class_owner part ac x
    have side := (of_decide_eq_true inR).2 v xv
    have vq : v ≠ q := by
      rintro rfl
      simp [S,sr] at side
    have sV : s v = !s r := by simpa [S,sr,vq] using side
    have hit : v ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,va,sV⟩
    rw [all] at hit
    have vt := Finset.mem_singleton.mp ((Finset.mem_insert.mp hit).resolve_left vq)
    exact vt ▸ xv
  have mass := high_shore_single_face_mass P r hcut (sr.symm ▸ ts) (by omega : height P r (corner t) = 6*((j+1)+1)) only
  have a := arity_le_two P r sq t
  change boundaryLength (G := G) (highShore P r S (j+1)) = 9 at nine
  omega

private theorem two_distinct_strict_need_two {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {s : Face G → Bool} {b : Bool} {x y : Fin n} (xp : Strict s b x) (yp : Strict s b y) (xy : x ≠ y)
    (a : Branch330.shoreCount s b A ≤ 1) (b' : Branch330.shoreCount s b B ≤ 1)
    (c : Branch330.shoreCount s b C ≤ 1) : False := by
  classical
  have unique (X : List (List (Fin n))) (cov : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces)
      (one : Branch330.shoreCount s b X ≤ 1) (g : Face G) (gx : g.val ∈ X) (xg : x ∈ g.val) : y ∈ g.val := by
    obtain ⟨l,lx,yl⟩ := List.mem_flatten.mp (cov.mem_iff.mpr (List.mem_finRange y))
    let d : Face G := ⟨l,List.mem_toFinset.mpr (inside l lx)⟩
    let H := Finset.univ.filter (fun q : Face G => q.val ∈ X ∧ s q = b)
    have sub : ({g,d} : Finset _) ⊆ H := by
      intro q h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨by simp,gx,xp _ xg⟩
      · exact Finset.mem_filter.mpr ⟨by simp,lx,yp _ yl⟩
    have card := (Finset.card_le_card sub).trans one
    by_cases e : g = d
    · exact e.symm ▸ yl
    · simp [e] at card
  apply xy
  apply starFaces_unique
  intro g hg
  have xg := (Finset.mem_filter.mp hg).2
  refine Finset.mem_filter.mpr ⟨by simp,?_⟩
  have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  rcases List.mem_append.mp mem with ba|hc
  · rcases List.mem_append.mp ba with ha|hb
    · exact unique A ac (fun l h => part.mem_iff.mp (by simp [h])) a g ha xg
    · exact unique B bc (fun l h => part.mem_iff.mp (by simp [h])) b' g hb xg
  · exact unique C cc (fun l h => part.mem_iff.mp (by simp [h])) c g hc xg

private theorem integer_root_shore_two (sq : r.val.length = 4)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {k t f} (rep : Repaired P r k t f) (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) : 2 ≤ Branch330.shoreCount s (s r) A := by
  classical
  have count := face_whites P r
  have nd := (G.facial _ (List.mem_toFinset.mp r.property)).1.filter P.part
  have sz : 1 < (r.val.filter P.part).toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp sz
  have pure {v : Fin n} (hv : v ∈ (r.val.filter P.part).toFinset) : Strict s (s r) v := by
    obtain ⟨vr,vw⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
    exact rep.low_shore P r j s cut v (by rw [terminal_root_white_fixed P r rep vr vw]; positivity)
  have ⟨eqB,eqC⟩ := unit_shore_counts P f s ((j : ℚ)+1) cut unit part ac bc cc (s r)
  by_contra! no
  exact two_distinct_strict_need_two part ac bc cc (pure hx) (pure hy) xy
    (by omega) (by omega) (by omega)

private theorem shore_counts_total_le {s : Face G → Bool} {b : Bool} {X : List (List (Fin n))} :
    Branch330.shoreCount s b X + Branch330.shoreCount s (!b) X ≤ X.length := by
  classical
  let U := Finset.univ.filter (fun g : Face G => g.val ∈ X)
  let T := U.filter (fun g => s g = b)
  let V := U.filter (fun g => s g = !b)
  have sub : T ∪ V ⊆ U := fun _ h => (Finset.mem_union.mp h).elim
    (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
  have dis : Disjoint T V := by
    apply Finset.disjoint_left.mpr
    intro v tv vv
    have bad := (Finset.mem_filter.mp tv).2.symm.trans (Finset.mem_filter.mp vv).2
    cases b <;> simp at bad
  have cards := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at cards
  have eqT : T = Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = b) := by
    ext; simp [T,U]
  have eqV : V = Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = !b) := by
    ext; simp [V,U]
  have img : U.image Subtype.val ⊆ X.toFinset := by
    intro l hl
    obtain ⟨g,h,rfl⟩ := Finset.mem_image.mp hl
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  have size := (Finset.card_le_card img).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at size
  unfold Branch330.shoreCount
  rw [←eqT,←eqV]
  exact cards.trans size

/-- With four or fewer faces in A, an isolated map with a unique
integer saddle has the exact completely forcing upper bound. The
remaining nine-edge profile would need five actual A faces in total. -/
theorem isolated_integer_four_A
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t)
    (small : A.length ≤ 4) : cfSize G (2*A.length+B.length) := by
  rcases isolated_integer_only_nine P r part ac bc cc qa qb qc ra sq separated sd unique with
    exactBound|⟨j,k,f,s,p,q,u,z,rep,cut,late,qh,fan,arr,opp,unit,many,zero,oldCut,neg,nine,ears⟩
  · exact exactBound
  have a := negative_nine_needs_three_A P r part ac bc cc ra sq rep sd unit cut fan arr qh opp late many nine
  have b := integer_root_shore_two P r sq part ac bc cc rep unit cut
  have total := shore_counts_total_le (s := s) (b := s r) (X := A)
  omega

theorem isolated_integer_below_twenty_six
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {t : Face G} (sd : 2 ≤ arity P r t) (unique : ∀ g, 2 ≤ arity P r g → g = t)
    (small : n < 26) : cfSize G (2*A.length+B.length) := by
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  exact isolated_integer_four_A P r part ac bc cc qa qb qc ra sq separated sd unique (by omega)

#print axioms isolated_integer_below_twenty_six
#print axioms isolated_integer_four_A
#print axioms negative_nine_needs_three_A
#print axioms negative_nine_tip_layout

end HeZhang.FacialMap.Sphere.Branch222
