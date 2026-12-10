import HeZhangSphere.Takeover330CompleteLastBridge

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude
open private face_at from HeZhangSphere.Branch330MainPathCaps

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- The two C stars with flat dropping B sides at the saddle are
assigned to opposite caps. A cut omitting the A cap can retain at
most one of them. -/
theorem PureIntegerCapped.last_lower_flat_upper_C_unique
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {q z : Face G} (qC : q.val ∈ C) (zC : z.val ∈ C)
    (qh : height P r (corner q) = height P r (corner t))
    (zh : height P r (corner z) = height P r (corner t))
    (qs : s q = true) (zs : s z = true)
    (F : CStarFrame P r q A B) (J : CStarFrame P r z A B)
    (qFlat : height P r (corner F.bDrop.other) = height P r (corner q))
    (zFlat : height P r (corner J.bDrop.other) = height P r (corner z)) : q = z := by
  classical
  let h := i.val+2
  obtain ⟨x,y,xy,xW,yW,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨b,bW,bA⟩ := d.peaks.aRim
  obtain ⟨c,cC,bc'⟩ := face_at part (fun f ht => by simp [ht]) cc b
  have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
  have ct' : c ≠ t := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ tA)
  obtain ⟨v,bv,vc⟩ := common_edge_at_vertex (List.mem_toFinset.mp t.property)
    (List.mem_toFinset.mp c.property) bW.onFace bc'
  have vWhite : P.part v = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) bv),bW.black]
  have options := double_integer_low_white P r sq xy xW yW (touch_ends bv).2 vWhite (bW.low _ bv)
  have vC := (touch_ends vc).2
  have excluded {a : Face G} (aC : a.val ∈ C) (ah : height P r (corner a) = height P r (corner t))
      (as' : s a = true) (va : v ∈ a.val) : False := by
    have eq : a = c := Subtype.ext (common_vertex_unique (cover_separates cc) aC cC va vC)
    have ba : b ∈ a.val := eq.symm ▸ bc'
    have small := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
      closed ct cf last outT outH ah (fun e => ct' (eq.symm.trans e)) ba).1 bA
    exact Bool.false_ne_true ((small.trans aFalse).symm.trans as')
  have identifies {a : Face G} (aC : a.val ∈ C)
      (ah : height P r (corner a) = height P r (corner t))
      (K : CStarFrame P r a A B) (flat : height P r (corner K.bDrop.other) = height P r (corner a)) :
      K.rim.v = x ∨ K.rim.v = y := by
    have H := K.integer_heights part ac bc cc qa qb qc ra sq none
    have va := (touch_ends K.rim.vy).1
    have rad := height_of_radius P r va
    simp [phase,K.rim.vWhite] at rad
    have ear : FullEar P r h K.rim.v := by
      refine ⟨K.rim.vWhite,by unfold h; have := K.rim.vLow; omega,?_⟩
      intro u vu
      rcases triangle_faces va K.aOut.xOther K.bDrop.yOther K.aOut.ne.symm K.bDrop.ne.symm
          (fun eq => main_A_not_B part K.aOutA (eq.symm ▸ K.bDropB)) vu with e|e|e
      · exact e.symm ▸ ah.trans last.symm
      · exact e.symm ▸ H.aOut.trans (ah.trans last.symm)
      · exact e.symm ▸ flat.trans (ah.trans last.symm)
    apply Classical.byContradiction
    intro ne
    have neX : K.rim.v ≠ x := fun eq => ne (.inl eq)
    have neY : K.rim.v ≠ y := fun eq => ne (.inr eq)
    have sub : ({K.rim.v,x,y} : Finset (Fin n)) ⊆ fullEars P r h := by
      intro z elem
      simp only [Finset.mem_insert,Finset.mem_singleton] at elem
      rcases elem with rfl|rfl|rfl
      · exact (mem_fullEars P r).mpr ear
      · exact (mem_fullEars P r).mpr (full_ear_of_low_wedge last.symm xW)
      · exact (mem_fullEars P r).mpr (full_ear_of_low_wedge last.symm yW)
    have le := Finset.card_le_card sub
    have bound := fullEars_card_le_two P r sq (h := h) (by unfold h; omega)
    simp [neX,neY,xy] at le
    omega
  have f := identifies qC qh F qFlat
  have j := identifies zC zh J zFlat
  have neF : F.rim.v ≠ v := fun e => excluded qC qh qs (e ▸ (touch_ends F.rim.vy).1)
  have neJ : J.rim.v ≠ v := fun e => excluded zC zh zs (e ▸ (touch_ends J.rim.vy).1)
  have equal : F.rim.v = J.rim.v := by
    rcases options with eq|eq
    · exact (f.resolve_left (fun ex => neF (ex.trans eq.symm))).trans
        (j.resolve_left (fun ex => neJ (ex.trans eq.symm))).symm
    · exact (f.resolve_right (fun ey => neF (ey.trans eq.symm))).trans
        (j.resolve_right (fun ey => neJ (ey.trans eq.symm))).symm
  exact Subtype.ext (common_vertex_unique (cover_separates cc) qC zC
    (touch_ends F.rim.vy).1 (equal.symm ▸ (touch_ends J.rim.vy).1))

set_option maxHeartbeats 1900000 in
/-- The retained B cap has an ordinary C star at the saddle level
whose two dropping neighbors are on the last lower layer. -/
theorem PureIntegerCapped.last_lower_has_ordinary_upper_B_C
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false) :
    ∃ (q : Face G) (F : CStarFrame P r q A B), q.val ∈ C ∧ s q = true ∧
      height P r (corner q) = height P r (corner t) ∧
      height P r (corner F.aDrop.other) = 6*(i.val+1) ∧
      height P r (corner F.bDrop.other) = 6*(i.val+1) := by
  classical
  let H := height P r (corner t)
  let D (z : Site G) := H < height P r z
  let S (q : Face G) := decide (6*(i.val+1) < height P r (corner q) ∧ s q = true)
  let L := C.toFinset
  obtain ⟨_,_,_,_,aShore,_⟩ := p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last outT outH
  obtain ⟨bAll,_,_⟩ := p.last_lower_B_strict_and_ears_out part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last aFalse outT outH
  have sAbove (q : Face G) (yes : S q = true) : H ≤ height P r (corner q) := by
    have up := (of_decide_eq_true yes).1
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    unfold H
    omega
  have classify (l : List (Fin n)) (lc : l ∈ L) :
      faceHighCharge P S l = 0 ∨
        faceHighCharge P S l = -1 ∧ ∃ (q : Face G) (F : CStarFrame P r q A B),
          q.val = l ∧ s q = true ∧ height P r (corner q) = H := by
    have lc' := List.mem_toFinset.mp lc
    let q : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc']))⟩
    have qC : q.val ∈ C := lc'
    cases sq' : S q
    · exact .inl (no_charge_on_false sq')
    · have keep := (of_decide_eq_true sq').2
      have lev := sAbove q sq'
      have qt : q ≠ t := by
        intro eq
        have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
          (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
        exact (main_C_not_AB part qC).1 (eq.symm ▸ tA)
      have contact {v : Fin n} (vq : v ∈ q.val) (hi : D (center v)) :
          Via D (center v) (corner d.peaks.bPeak) := by
        rcases d.peaks.cover _ hi with a|b
        · have own : s q = s d.peaks.aPeak := by
            rcases eq_or_lt_of_le lev with atT|strict
            · exact (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
                closed ct cf last outT outH atT.symm qt vq).1 a
            · exact aShore q ⟨strict,(Relation.ReflTransGen.single
                ⟨Spoke.out vq,strict,a.1⟩).trans a.2⟩
          exact (Bool.false_ne_true ((own.trans aFalse).symm.trans keep)).elim
        · exact b
      have one {v : Fin n} {a : Face G} (vq : v ∈ q.val) (va : v ∈ a.val)
          (vi : D (center v)) (ah : H ≤ height P r (corner a)) : shoreMark S a = 1 := by
        have up : 6*(i.val+1) < height P r (corner a) := by unfold H at ah; omega
        have yes : S a = true := decide_eq_true ⟨up,bAll v (contact vq vi) a va⟩
        simp [shoreMark,yes]
      obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none qC
      obtain ⟨F⟩ := R.frame part ac bc cc qC
      have K := F.integer_heights part ac bc cc qa qb qc ra sq none
      obtain ⟨wq,_,wh⟩ := (high_mem P r).mp F.rim.wUp
      obtain ⟨xq,_,xh⟩ := (high_mem P r).mp F.rim.xUp
      obtain ⟨yq,_,yh⟩ := (high_mem P r).mp F.rim.yUp
      have ar := one wq F.aRise.xOther (lev.trans_lt wh)
        (K.aRise.elim (fun e => e.symm ▸ lev) (fun e => by omega))
      have br := one wq F.bRise.yOther (lev.trans_lt wh)
        (K.bRise.elim (fun e => e.symm ▸ lev) (fun e => by omega))
      have bi := one xq F.bIn.xOther (lev.trans_lt xh) (K.bIn.symm ▸ lev)
      have ao := one yq F.aOut.yOther (lev.trans_lt yh) (K.aOut.symm ▸ lev)
      have form := F.charge_formula part S
      rw [ar,br,bi,ao] at form
      have gOn : shoreMark S q = 1 := by simp [shoreMark,sq']
      rw [gOn] at form
      change faceHighCharge P S l = _ at form
      by_cases eq : height P r (corner q) = H
      · cases ad : S F.aDrop.other <;> cases bd : S F.bDrop.other <;>
          norm_num [shoreMark,ad,bd] at form
        · exact .inr ⟨form,q,F,rfl,keep,eq⟩
        all_goals exact .inl form
      · left
        have mod := height_mod P r (corner q)
        simp [phase] at mod
        have up : H + 6 ≤ height P r (corner q) := by unfold H at *; omega
        have zg := (touch_ends F.rim.uz).2
        have rad := height_of_radius P r zg
        simp [phase,F.rim.zBlack] at rad
        have vi : D (center F.rim.z) := by unfold D; omega
        have ad := one zg F.aDrop.yOther vi (by have := K.aDrop; omega)
        have bd := one zg F.bDrop.xOther vi (by rcases K.bDrop with flat|drop <;> omega)
        norm_num [ad,bd] at form
        exact form
  let negatives := L.filter (fun l => faceHighCharge P S l = -1)
  have point (l : List (Fin n)) (lc : l ∈ L) :
      faceHighCharge P S l = if l ∈ negatives then -1 else 0 := by
    rcases classify l lc with h|⟨h,_⟩ <;> simp [negatives,lc,h]
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have total : charge P S true = -(negatives.card : ℤ) := by
    rw [high_charge_by_class P S cc,←List.sum_toFinset _ cnd]
    change (∑ l ∈ L, faceHighCharge P S l) = _
    rw [Finset.sum_congr rfl point,←Finset.sum_filter]
    have filter : L.filter (fun l => l ∈ negatives) = negatives := by
      ext l
      exact ⟨fun m => (Finset.mem_filter.mp m).2,
        fun m => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,m⟩⟩
    rw [filter,Finset.sum_const,nsmul_eq_mul]
    ring
  have base := p.last_lower_B_cap_charge part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last outT outH aFalse
  change charge P S true ≤ -2 at base
  rw [total] at base
  have size : 1 < negatives.card := by omega
  obtain ⟨a,aa,b,bb,ab⟩ := Finset.one_lt_card.mp size
  obtain ⟨aC,an⟩ := Finset.mem_filter.mp aa
  obtain ⟨bC,bn⟩ := Finset.mem_filter.mp bb
  obtain ⟨_,q,F,rfl,qs,qh⟩ := (classify a aC).resolve_left (by rw [an]; norm_num)
  obtain ⟨_,z,J,rfl,zs,zh⟩ := (classify b bC).resolve_left (by rw [bn]; norm_num)
  have qC := List.mem_toFinset.mp aC
  have zC := List.mem_toFinset.mp bC
  have FH := F.integer_heights part ac bc cc qa qb qc ra sq none
  have JH := J.integer_heights part ac bc cc qa qb qc ra sq none
  rcases FH.bDrop with qFlat|qDrop
  · rcases JH.bDrop with zFlat|zDrop
    · exact (ab (congrArg Subtype.val (p.last_lower_flat_upper_C_unique part ac bc cc qa qb qc
        ra sq saddle none closed ct cf last aFalse outT outH qC zC qh zh qs zs F J qFlat zFlat))).elim
    · refine ⟨z,J,zC,zs,zh,?_,?_⟩
      · have := JH.aDrop; unfold H at zh; omega
      · unfold H at zh; omega
  · refine ⟨q,F,qC,qs,qh,?_,?_⟩
    · have := FH.aDrop; unfold H at qh; omega
    · unfold H at qh; omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_flat_upper_C_unique
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_has_ordinary_upper_B_C
