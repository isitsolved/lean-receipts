import HeZhangSphere.Branch222CommonRestore
import HeZhangSphere.Branch330FractionalBondsPeaks
import HeZhangSphere.Branch222Common
import HeZhangSphere.Branch330FractionalBondsSweep

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Seam Branch411 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def Upper (v : Fin n) (t : Site G) := height P r (center v) < height P r t
private def UpperWith (v peer : Fin n) (t : Site G) := Upper P r v t ∨ t = center peer
private def PeakSite (t : Site G) :=
  (∃ p : Face G, t = corner p ∧ p ≠ r ∧ arity P r p = 0) ∨
  ∃ v, t = center v ∧ CenterPeak P r v

private theorem via_mono {D E : Site G → Prop} {a b : Site G}
    (sub : ∀ t, D t → E t) (path : Via D a b) : Via E a b :=
  ⟨sub _ path.1,path.2.mono (fun _ _ e => ⟨e.1,sub _ e.2.1,sub _ e.2.2⟩)⟩

private theorem via_then {D : Site G → Prop} {a b c : Site G}
    (p : Via D a b) (q : Via D b c) : Via D a c := ⟨p.1,p.2.trans q.2⟩

private theorem via_end {D : Site G → Prop} {a b : Site G} (p : Via D a b) : D b :=
  (via_symm p).1

private theorem integer_endpoint {g q : Face G} {v : Fin n}
    (hi : Upper P r v (corner g)) (arm : Strand P r g (corner q)) :
    q ≠ r ∧ arity P r q = 0 := by
  obtain ⟨c,proper⟩ := face_three_color G
  have zero := (arm.endpoint P r c proper).2
  have hq := via_end (strand_above P r arm hi)
  have qr : q ≠ r := by
    intro eq
    change height P r (center v) < height P r (corner q) at hq
    rw [eq,root_height] at hq
    omega
  exact ⟨qr,zero⟩

/-- Either fractional saddle type has two actual upper endpoints, and
its two branches cannot be rejoined by admitting a later saddle. -/
private theorem fractional_fork_endpoints {v : Fin n} (crit : Critical P r (center v)) :
    ∃ u t : Site G, u ≠ t ∧ PeakSite P r u ∧ PeakSite P r t ∧
      Upper P r v u ∧ Upper P r v t ∧
      Via (UpperWith P r v v) (center v) u ∧ Via (UpperWith P r v v) (center v) t ∧
      ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
        ¬Via (UpperWith P r v peer) u t := by
  have attach {i j u t : Site G} (si : Spoke (center v) i) (sj : Spoke (center v) j)
      (a : Via (Upper P r v) i u) (b : Via (Upper P r v) j t)
      (peakU : PeakSite P r u) (peakT : PeakSite P r t)
      (sep : ¬Via (Upper P r v) i j)
      (peerSep : ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
        ¬Via (UpperWith P r v peer) i j) :
      ∃ u t : Site G, u ≠ t ∧ PeakSite P r u ∧ PeakSite P r t ∧
        Upper P r v u ∧ Upper P r v t ∧
        Via (UpperWith P r v v) (center v) u ∧ Via (UpperWith P r v v) (center v) t ∧
        ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
          ¬Via (UpperWith P r v peer) u t := by
    have neq : u ≠ t := fun e => sep (via_then a (e.symm ▸ via_symm b))
    have beginAt {i u : Site G} (step : Spoke (center v) i) (path : Via (Upper P r v) i u) :
      Via (UpperWith P r v v) (center v) u :=
      via_then ⟨Or.inr rfl,Relation.ReflTransGen.single ⟨step,Or.inr rfl,Or.inl path.1⟩⟩
        (via_mono (fun _ => Or.inl) path)
    refine ⟨u,t,neq,peakU,peakT,via_end a,via_end b,beginAt si a,beginAt sj b,?_⟩
    intro peer ne le path
    exact peerSep peer ne le (via_then (via_mono (fun _ => Or.inl) a)
      (via_then path (via_symm (via_mono (fun _ => Or.inl) b))))
  rcases crit with ⟨q,third⟩|⟨q,b,d,second⟩
  · obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp q.property) third.incident
    have run {w : Fin n} (tw : Touch q.val v w) :
        ∃ z : Site G, PeakSite P r z ∧ Via (Upper P r v) (center w) z := by
      rcases follow_side P r third tw with ⟨a,pk,path⟩ | ⟨g,q',wg,_,rise,arm⟩
      · exact ⟨center a,Or.inr ⟨a,rfl,pk⟩,path⟩
      have times := third_side_high P r third tw
      have hi : Upper P r v (corner g) := by unfold Upper; omega
      have wi : Upper P r v (center w) := by unfold Upper; omega
      have peak := integer_endpoint P r hi arm
      exact ⟨corner q',Or.inl ⟨q',rfl,peak⟩,
        via_then ⟨wi,Relation.ReflTransGen.single ⟨.back wg,wi,hi⟩⟩ (strand_above P r arm hi)⟩
    obtain ⟨u,pu,a⟩ := run ti
    obtain ⟨t,pt,b⟩ := run tj
    exact attach (.across (touch_adj (List.mem_toFinset.mp q.property) ti))
      (.across (touch_adj (List.mem_toFinset.mp q.property) tj)) a b pu pt
      (third_split P r third ti tj ij) (fun peer ne le => third_split_with_peer P r third ti tj ij ne le)
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨u,a⟩,⟨t,d⟩⟩ := two_thirds_strands P r second
    have run {g : Face G} {z : Site G} (bg : b ∈ g.val) (vg : v ∈ g.val) (arm : Strand P r g z) :
        PeakSite P r z ∧ Via (Upper P r v) (corner g) z := by
      have rise := second.fan.2.2 g bg (fun e => second.outside (e ▸ vg))
      obtain ⟨_,_,_,base,cv⟩ := two_thirds_trace P r second
      have hi : Upper P r v (corner g) := by unfold Upper; omega
      refine ⟨?_,strand_above P r arm hi⟩
      cases z with
      | corner a => exact Or.inl ⟨a,rfl,integer_endpoint P r hi arm⟩
      | center a =>
        obtain ⟨c,proper⟩ := face_three_color G
        exact Or.inr ⟨a,rfl,arm.endpoint P r c proper⟩
    obtain ⟨pu,au⟩ := run bi vi a
    obtain ⟨pt,at'⟩ := run bj vj d
    have orient {D : Site G → Prop}
        (split : ¬Via D (corner (left G (undirected (dartOf G second.across))))
          (corner (right G (undirected (dartOf G second.across))))) :
        ¬Via D (corner i) (corner j) := by
      rcases two_thirds_sides P r second ij bi vi bj vj with ⟨l,h⟩|⟨l,h⟩ <;> rw [l,h] at split
      · exact split
      · exact fun walk => split (via_symm walk)
    exact attach (.back vi) (.back vj) au at' pu pt (orient (two_thirds_split P r second))
      (fun peer ne le => orient (two_thirds_split_with_peer P r second ne le))

/-- If the only possible integer endpoints are the two specified peaks,
the unique fractional peak lies above at least one of two fractional saddles. -/
theorem separate_fraction_peak_above_one {p t : Face G}
    (peaks : ∀ g : Face G, g ≠ r → arity P r g = 0 → g = p ∨ g = t)
    {v w x : Fin n} (vw : v ≠ w) (cv : Critical P r (center v)) (cw : Critical P r (center w))
    (unique : ∀ z, CenterPeak P r z → z = x) :
    min (height P r (center v)) (height P r (center w)) < height P r (center x) := by
  apply lt_of_not_ge
  intro low
  have options {z : Site G} {a : Fin n} (pk : PeakSite P r z) (az : Upper P r a z)
      (ge : height P r (center x) ≤ height P r (center a)) : z = corner p ∨ z = corner t := by
    rcases pk with ⟨g,rfl,gr,g0⟩|⟨y,rfl,py⟩
    · exact (peaks g gr g0).imp (congrArg corner) (congrArg corner)
    · exact False.elim (Nat.not_lt_of_ge ge (by simpa [Upper,unique y py] using az))
  obtain ⟨a,b,ab,pa,pb,ha,hb,va,vb,split⟩ := fractional_fork_endpoints P r cv
  obtain ⟨i,j,ij,pi,pj,hi,hj,wi,wj,split'⟩ := fractional_fork_endpoints P r cw
  have lv := low.trans (min_le_left _ _)
  have lw := low.trans (min_le_right _ _)
  have matchEnd {a b i j : Site G} (as : a = corner p ∨ a = corner t)
      (bs : b = corner p ∨ b = corner t) (is : i = corner p ∨ i = corner t)
      (js : j = corner p ∨ j = corner t) (ab : a ≠ b) (ij : i ≠ j) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    rcases as with rfl|rfl <;> rcases bs with rfl|rfl <;>
      rcases is with rfl|rfl <;> rcases js with rfl|rfl <;> simp_all
  have pairs := matchEnd (options pa ha lv) (options pb hb lv)
    (options pi hi lw) (options pj hj lw) ab ij
  rcases le_total (height P r (center v)) (height P r (center w)) with le|le
  · have path := via_mono (D := UpperWith P r w w) (E := UpperWith P r v w)
      (fun _ ht => ht.imp (fun gt => le.trans_lt gt) id) (via_then (via_symm wi) wj)
    apply split w vw le
    rcases pairs with ⟨aEq,bEq⟩|⟨aEq,bEq⟩
    · exact aEq.symm ▸ bEq.symm ▸ path
    · exact aEq.symm ▸ bEq.symm ▸ via_symm path
  · have path := via_mono (D := UpperWith P r v v) (E := UpperWith P r w v)
      (fun _ ht => ht.imp (fun gt => le.trans_lt gt) id) (via_then (via_symm va) vb)
    apply split' v vw.symm le
    rcases pairs with ⟨aEq,bEq⟩|⟨aEq,bEq⟩
    · exact aEq ▸ bEq ▸ path
    · exact aEq ▸ bEq ▸ via_symm path

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- For two actual fractional saddles and no integer saddle, a restored
nine-edge lower shore with two old ears must be connected. -/
theorem separate_fraction_two_ear_nine_connected (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v w : Fin n} (vw : v ≠ w)
    (cv : Critical P r (center v)) (cw : Critical P r (center w))
    {p t : Face G} (rp : r ≠ p) (rt : r ≠ t) (pt : p ≠ t)
    (p0 : arity P r p = 0) (t0 : arity P r t = 0)
    {S : Face G → Bool} {h : ℕ} (cut : BoundaryAt S (level P r) h)
    (ears : 2 ≤ (lowWhites P r S h).card)
    (width : boundaryLength (G := G) (highShore P r S h) = 9)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z)) :
    (Disk.shoreGraph G (highShore P r S h)).Preconnected := by
  classical
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have zl : level P r z = 0 := by
    have rad := height_of_radius P r zr
    cases c : P.part z <;> simp [phase,c,root_height] at rad <;> unfold level <;> omega
  have off : highShore P r S h z = false := by simp [highShore,highPart,zl]
  by_contra disc
  obtain ⟨x,xp,xh⟩ := disconnected_old_nine_has_first_peak P r cut width ⟨z,off⟩ noThree disc
  obtain ⟨_,_,_,cap,cost⟩ := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  have unique (y : Fin n) (yp : CenterPeak P r y) : y = x :=
    Finset.card_le_one.mp cap _ (Finset.mem_filter.mpr ⟨by simp,yp⟩) _
      (Finset.mem_filter.mpr ⟨by simp,xp⟩)
  have total := cost.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm
  have peaks (g : Face G) (gr : g ≠ r) (g0 : arity P r g = 0) : g = p ∨ g = t := by
    by_contra outside
    obtain ⟨gp,gt⟩ := not_or.mp outside
    have eq := three_holes P r rp rt pt p0 t0 none total g
    simp [gr,g0,gp,gt] at eq
  have high := separate_fraction_peak_above_one P r peaks vw cv cw unique
  have vl := two_old_ears_before_fractional P r sq cut ears cv
  have wl := two_old_ears_before_fractional P r sq cut ears cw
  omega

/-- A far-lower missed cut of a direct candidate restores to a connected
nine-edge original shore, of charge minus one, with both old ears. -/
theorem separate_fraction_lower_connected_nine (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v w : Fin n} (vw : v ≠ w)
    (cv : Critical P r (center v)) (cw : Critical P r (center w))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i t : Face G} {F : Fin n → ℚ} (it : c i ≠ c t) (data : CommonBands P r u i t F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {j : ℕ}
    (below : j+3 ≤ height P r (corner u)/6) (cut : MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (many : 2 ≤ shoreCount s (!s r) A) :
    ∃ (q : Face G) (m : ℕ) (f : Fin n → ℚ),
      Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
      height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
      let S (g : Face G) := if g = q then s r else s g
      charge P S (!S r) = -1 ∧ boundaryLength (G := G) (highShore P r S (j+1)) = 9 ∧
      (lowWhites P r S (j+1)).card = 2 ∧ (Disk.shoreGraph G (highShore P r S (j+1))).Preconnected := by
  classical
  obtain ⟨q,qh,qs,old,negative,nine⟩ :=
    common_lower_only_nine P r part ac bc cc qa qb qc ra sq none separated noThree c proper
      it data unit below cut zero hi lo many
  obtain ⟨m,f,p,q',b,z,rep,bd,fan,arr,qs',qh',rest,_⟩ :=
    common_below_exception P r c proper part ac bc cc ra it data sq unit separated below cut zero hi lo many noThree
  have qeq : q = q' := by
    by_contra neq
    have bad := (rest q qh.le neq).symm.trans qs
    cases sr : s r <;> simp [sr] at bad
  subst q'
  let S (g : Face G) := if g = q then s r else s g
  have sr : S r = s r := by simp [S]
  have mass := original_ear_mass P r old
  rw [negative,nine] at mass
  change (9 : ℤ) = 3*((lowWhites P r S (j+1)).card - (-1 : ℤ)) at mass
  have ears : (lowWhites P r S (j+1)).card = 2 := by omega
  obtain ⟨x,y,xB,yC,x0,y0,xS,yS⟩ :=
    restored_common_peaks P r part ac bc cc qa qb qc ra sq none unit rep bd cut fan arr qh qs
  change S x = !s r at xS
  change S y = !s r at yS
  have rx : r ≠ x := fun eq => by
    rw [←eq,sr] at xS
    cases b : s r <;> simp [b] at xS
  have ry : r ≠ y := fun eq => by
    rw [←eq,sr] at yS
    cases b : s r <;> simp [b] at yS
  obtain ⟨_,_,disj⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have xy : x ≠ y := fun eq => disj _ (List.mem_append_right _ xB) _ yC (congrArg Subtype.val eq)
  have connected := separate_fraction_two_ear_nine_connected P r part ac bc cc qa qb qc ra sq none
    vw cv cw rx ry xy x0 y0 old ears.ge nine noThree
  exact ⟨q,m,f,rep,bd,qh,qs,negative,nine,ears,connected⟩

omit part ac bc cc qa qb qc in
/-- A direct repair whose middle band is at least two also misses
no bond at value zero. At zero all crossing vertices retain the
outgoing repair values. -/
theorem no_separate_fraction_zero_far_below
    (sq : r.val.length = 4)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i t : Face G} {F : Fin n → ℚ} (it : c i ≠ c t) (data : CommonBands P r u i t F)
    (deep : 2 ≤ height P r (corner u)/6)
    {s : Face G → Bool} (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = 0 ∧ F (dst G e) = 0) : False := by
  obtain ⟨m,f,H,rep,bands,_,_,lower,upper,middle⟩ := data.potentials
  let d := height P r (corner u)/6
  have boundary {z : Fin n} (fz : F z = 0) : f z = 0 := by
    by_cases zl : level P r z < d
    · exact (lower z zl).symm.trans fz
    have dr : (2 : ℚ) ≤ d := by exact_mod_cast deep
    rcases eq_or_lt_of_le (Nat.le_of_not_gt zl) with eq|gt
    · have b := (middle z eq.symm).1
      change (d : ℚ)-1 ≤ F z at b
      linarith
    · have b : (d : ℚ) ≤ level P r z := by exact_mod_cast gt.le
      have poss := bands.range P r c proper it z
      rw [←upper z gt,fz,Branch600.initial] at poss
      rcases poss with same|less <;> linarith
  have pos : 0 < m := by
    by_contra! mzero
    obtain rfl : m = 0 := by omega
    cases rep
    simp [d,root_height] at deep
  exact rep.no_zero_cut P r pos sq s yes no (fun e cross =>
    ⟨boundary (cut e cross).1,boundary (cut e cross).2⟩)

/-- Every positive missed level sufficiently below the direct
fractional repair leads to adjacent squares. -/
theorem no_separate_fraction_bond_far_below (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {v w : Fin n} (vw : v ≠ w)
    (cv : Critical P r (center v)) (cw : Critical P r (center w))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun z => !R z))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i t : Face G} {F : Fin n → ℚ} (it : c i ≠ c t) (data : CommonBands P r u i t F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {j : ℕ}
    (below : j+3 ≤ height P r (corner u)/6) (cut : MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (many : 2 ≤ shoreCount s (!s r) A) : False := by
  classical
  obtain ⟨q,m,f,rep,bd,qh,qs,negative,nine,ears,connected⟩ :=
    separate_fraction_lower_connected_nine P r part ac bc cc qa qb qc ra sq none vw cv cw separated
      noThree c proper it data unit below cut zero hi lo many
  have reg (g : Face G) : arity P r g < 2 := by
    by_contra! hg
    have gmem : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    simp [none] at gmem
  exact fractional_negative_nine_adjacent P r part ac bc cc ra sq separated rep bd
    (by omega) qh qs zero reg nine negative ears connected

#print axioms no_separate_fraction_bond_far_below
#print axioms separate_fraction_peak_above_one
#print axioms separate_fraction_two_ear_nine_connected
#print axioms separate_fraction_lower_connected_nine
#print axioms no_separate_fraction_zero_far_below
end HeZhang.FacialMap.Sphere.Branch222
