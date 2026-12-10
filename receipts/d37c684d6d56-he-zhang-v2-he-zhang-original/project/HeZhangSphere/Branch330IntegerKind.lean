import HeZhangSphere.Branch330IntegerSplit
import HeZhangSphere.Branch330Integer
import HeZhangSphere.Branch600Assembly

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem count_slots (j : ℕ) (inside : ∀ l ∈ A, l ∈ G.faces) (nd : A.Nodup) :
    (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ arity P r g = j)).card =
      (A.map (valence P r)).count j := by
  classical
  let U := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ arity P r g = j)
  let L := A.filter (fun a => valence P r a == j)
  have image : U.image Subtype.val = L.toFinset := by
    ext l
    constructor
    · intro hit
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hit
      obtain ⟨qa,qj⟩ := (Finset.mem_filter.mp hq).2
      simpa [L,qa,valence,List.mem_toFinset.mp q.property] using qj
    · intro hit
      have h : l ∈ A ∧ valence P r l = j := by simpa [L] using hit
      let q : Face G := ⟨l,List.mem_toFinset.mpr (inside _ h.1)⟩
      have on : q ∈ U := Finset.mem_filter.mpr ⟨by simp,h.1,by
        simpa [valence,q,inside _ h.1] using h.2⟩
      exact Finset.mem_image.mpr ⟨q,on,rfl⟩
  have card := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    List.toFinset_card_of_nodup (nd.filter _)] at card
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  exact card

private theorem incompatible_integer_splits {q s : Face G} (qs : q ≠ s)
    (order : height P r (corner q) ≤ height P r (corner s))
    {a b x y : Fin n} {p t : Face G}
    (ha : HighWedge P r q a) (hb : HighWedge P r q b) (ab : a ≠ b)
    (hx : HighWedge P r s x) (hy : HighWedge P r s y)
    {ap bp xp yp : Fin n}
    (ea : Lands P r q a (.integer p ap)) (eb : Lands P r q b (.integer t bp))
    (ex : Lands P r s x (.integer p xp)) (ey : Lands P r s y (.integer t yp)) : False := by
  let D : Site G → Prop
    | center v => height P r (corner q) < height P r (center v)
    | corner g => g ≠ q
  have widen {z w} {g : Face G} (p : Via (fun v => height P r (corner g) < height P r v) z w)
      (le : height P r (corner q) ≤ height P r (corner g)) : Via D z w := by
    have inc (v : Site G) (h : height P r (corner g) < height P r v) : D v := by
      cases v with
      | center v => exact le.trans_lt h
      | corner v => exact fun e => (not_lt_of_ge le) (e ▸ h)
    exact ⟨inc _ p.1,p.2.mono (fun v w h => ⟨h.1,inc _ h.2.1,inc _ h.2.2⟩)⟩
  have left := widen (Branch222.landing_above P r ea) le_rfl
  have right := via_symm (widen (Branch222.landing_above P r eb) le_rfl)
  have xl := via_symm (widen (Branch222.landing_above P r ex) order)
  have yr := widen (Branch222.landing_above P r ey) order
  have mid : Via D (center x) (center y) :=
    ⟨order.trans_lt hx.high,Relation.ReflTransGen.tail
      (.single ⟨Spoke.back hx.onFace,order.trans_lt hx.high,qs.symm⟩)
      ⟨Spoke.out hy.onFace,qs.symm,order.trans_lt hy.high⟩⟩
  exact integer_split_through_corners P r ha hb ab
    ⟨left.1,left.2.trans (xl.2.trans (mid.2.trans (yr.2.trans right.2)))⟩

/-- Without fractional saddles, every integer saddle consumes both root
rays. The proof also excludes two single saddles at the same height. -/
theorem no_fractional_integer_kind (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v : Fin n, ¬Critical P r (center v)) {q : Face G} (saddle : 2 ≤ arity P r q) :
    ∃ x y, x ≠ y ∧ LowWedge P r q x ∧ LowWedge P r q y ∧
      ∀ s : Face G, 2 ≤ arity P r s → s = q := by
  classical
  have conclude {x y} (xy : x ≠ y) (a : LowWedge P r q x) (d : LowWedge P r q y) :
      ∃ x y, x ≠ y ∧ LowWedge P r q x ∧ LowWedge P r q y ∧
        ∀ s : Face G, 2 ≤ arity P r s → s = q :=
    ⟨x,y,xy,a,d,fun s hs => Site.corner.inj (double_wedge_exhausts P r sq saddle a d xy
      (t := corner s) hs)⟩
  rcases saddle_wedges P r saddle with ⟨a,b,ab,ha,hb⟩|⟨x,y,xy,hx,hy⟩
  · exfalso
    let col := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    have peaks := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
    simp [none] at peaks
    have noPeak (v : Fin n) : ¬CenterPeak P r v := by
      intro pv
      have mem : v ∈ Finset.univ.filter (fun v => decide (CenterPeak P r v)) := by simp [pv]
      simp_all
    let Aholes := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ arity P r g = 0)
    let S := Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)
    have land {g : Face G} {v} (sg : 2 ≤ arity P r g) (hv : HighWedge P r g v) :
        ∃ (p : Face G) (w : Fin n), p ≠ r ∧ p ∈ Aholes ∧ Lands P r g v (.integer p w) := by
      obtain ⟨port,lp⟩ := Track.lands P r (Track.start sg hv)
      cases port with
      | fractional v => exact False.elim (noPeak _ (lp.peak P r))
      | integer p w =>
        obtain ⟨pr,p0,pc⟩ := lp.integer_data P r col proper
        have ca : col p = 0 := pc.trans (by simp [col,classColor,ra])
        have pa : p.val ∈ A := by
          by_contra h
          by_cases bp : p.val ∈ B <;> simp [col,classColor,h,bp] at ca
          all_goals revert ca; decide
        exact ⟨p,w,pr,Finset.mem_filter.mpr ⟨by simp,pa,p0⟩,lp⟩
    obtain ⟨p,ap,pr,pA,ea⟩ := land saddle ha
    obtain ⟨t,bp,tr,tA,eb⟩ := land saddle hb
    have pt : p ≠ t := fun eq => Branch222.distinct_landings P r ha hb ab ea eb (congrArg Site.corner eq)
    have rA : r ∈ Aholes := Finset.mem_filter.mpr ⟨by simp,ra,by simp [arity,lows,below,root_height]⟩
    have incl : ({r,p,t} : Finset (Face G)) ⊆ Aholes := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have atLeast : 3 ≤ Aholes.card := by
      have le := Finset.card_le_card incl
      simpa [pt,pr.symm,tr.symm] using le
    have ia : ∀ l ∈ A, l ∈ G.faces := fun l h => part.mem_iff.mp (by simp [h])
    have nd := (List.pairwise_append.mp (List.pairwise_append.mp
      (part.nodup_iff.mpr (faces_nodup G))).1).1
    let S2 := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ arity P r g = 2)
    have bal := (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.1
    rw [←count_slots P r 0 ia nd,←count_slots P r 2 ia nd] at bal
    change Aholes.card = S2.card + 1 at bal
    have small : S.card ≤ 2 := (Nat.le_add_right _ _).trans (saddle_counts P r sq)
    have sub : S2 ⊆ S := fun g hg => Finset.mem_filter.mpr ⟨by simp,(Finset.mem_filter.mp hg).2.2.ge⟩
    have size := Finset.card_le_card sub
    have both : Aholes = {r,p,t} := (Finset.eq_of_subset_of_card_le incl (by
      have card : ({r,p,t} : Finset (Face G)).card = 3 := by simp [pt,pr.symm,tr.symm]
      omega)).symm
    have other : ∃ s : Face G, s ≠ q ∧ 2 ≤ arity P r s := by
      by_contra! missing
      have inSingle : S ⊆ {q} := fun v vh => Finset.mem_singleton.mpr (Classical.byContradiction (fun vq => (Nat.not_lt_of_ge (Finset.mem_filter.mp vh).2) (missing v vq)))
      have le := Finset.card_le_card inSingle
      rw [Finset.card_singleton] at le
      omega
    obtain ⟨s,sq',ss⟩ := other
    rcases saddle_wedges P r ss with ⟨x,y,xy,hx,hy⟩|⟨x,y,xy,hx,hy⟩
    · obtain ⟨v,xp,vr,vA,ex⟩ := land ss hx
      obtain ⟨w,yp,wr,wA,ey⟩ := land ss hy
      have vw : v ≠ w := fun eq => Branch222.distinct_landings P r hx hy xy ex ey (congrArg Site.corner eq)
      have peaks' {g} (gr : g ≠ r) (gA : g ∈ Aholes) : g = p ∨ g = t := by
        rwa [both,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton,or_iff_right gr] at gA
      have conflict {x y xp yp} (hx : HighWedge P r s x) (hy : HighWedge P r s y) (xy : x ≠ y)
          (ex : Lands P r s x (.integer p xp)) (ey : Lands P r s y (.integer t yp)) : False := by
        rcases le_total (height P r (corner q)) (height P r (corner s)) with lo|hi
        · exact incompatible_integer_splits P r sq'.symm lo ha hb ab hx hy ea eb ex ey
        · exact incompatible_integer_splits P r sq' hi hx hy xy ha hb ex ey ea eb
      rcases peaks' vr vA with rfl|rfl <;> rcases peaks' wr wA with rfl|rfl
      · exact vw rfl
      · exact conflict hx hy xy ex ey
      · exact conflict hy hx xy.symm ey ex
      · exact vw rfl
    · exact sq' (Site.corner.inj (double_wedge_exhausts P r sq ss hx hy xy (t := corner q) saddle)).symm
  · exact conclude xy hx hy

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_fractional_integer_kind
