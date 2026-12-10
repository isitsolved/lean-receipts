import HeZhangSphere.Takeover330CompleteLastUpper

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private face_at three_at from HeZhangSphere.Branch330MainPathCaps
open private white_root_base from HeZhangSphere.Branch330IntegerRootFrame
open private RimSide.only_ends from HeZhangSphere.Takeover330CompleteLastBridge

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

set_option maxHeartbeats 1800000 in
/-- At the first cutoff with the A peak omitted, the ordinary saddle
C star on the B side forces a retained A rise. The terminal rise
is forbidden by charge, and the root rise breaks the actual matching. -/
theorem PureIntegerCapped.no_first_last_lower_matched_cut
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i) (first : i.val = 0)
    (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s false v → Strict s false (M.mate v))
    (zero : charge P s true = 0) : False := by
  classical
  let Q := d.orientation
  let a₀ := tail Q (p.path.removed i)
  let b₀ := head Q (p.path.removed i)
  let c₀ := p.startC
  let D (z : Site G) := height P r (corner t) < height P r z
  have i0 : i = ⟨0,p.path.positive⟩ := Fin.ext first
  have tHeight : height P r (corner t) = 12 := by omega
  have root : s r = false := low.below r (by rw [root_height]; omega)
  have ra₀ : a₀.val ∈ A := by
    change (tail d.orientation (p.path.removed i)).val ∈ A
    rw [p.sameRemoved]
    exact (d.route.port i).1
  have rb₀ : b₀.val ∈ B := by
    change (head d.orientation (p.path.removed i)).val ∈ B
    rw [p.sameRemoved]
    exact (d.route.port i).2.1
  have removed : MainLayerArc P Q r 1 a₀ b₀ := by
    have pos : 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i) := by
      rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
      exact (d.route.port i).2.2
    exact ⟨p.path.removed i,by simpa [first] using pos,rfl,rfl⟩
  have ha₀ : height P r (corner a₀) = 6 := by
    obtain ⟨e,hit,et,_⟩ := removed
    exact positive_arc_layer P r 1 hit _ (et ▸ main_tail_side Q e)
  have hb₀ : height P r (corner b₀) = 6 := by
    obtain ⟨e,hit,_,eh⟩ := removed
    exact positive_arc_layer P r 1 hit b₀ (by rw [main_sides Q e,eh]; simp)
  obtain ⟨hc₀raw,rc₀,sc₀raw⟩ := p.first_cut_omits_C part ra closed root
  have hc₀ : height P r (corner c₀) = 6 := hc₀raw
  have sc₀ : s c₀ = false := sc₀raw
  obtain ⟨c₁,F,rc₁,hc₁,sc₁,_,aRiseOff,_⟩ :=
    p.first_last_terminal_omits_both_rises part ac bc cc qa qb qc ra sq saddle none
      closed ct cf low first last outT outH aFalse zero
  obtain ⟨b₁,hb₁,rb₁,sb₁⟩ := low.keepsB
  have hc₁' : height P r (corner c₁) = 6 := by simpa [first] using hc₁
  have hb₁' : height P r (corner b₁) = 6 := by simpa [first] using hb₁
  have bApart : b₀ ≠ b₁ := fun eq => Bool.false_ne_true (outH.symm.trans ((congrArg s eq).trans sb₁))
  have cApart : c₀ ≠ c₁ := fun eq => Bool.false_ne_true (sc₀.symm.trans ((congrArg s eq).trans sc₁))
  have regular {a : Face G} (ah : height P r (corner a) = 6) : arity P r a = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nz : arity P r a ≠ 0 := by
      intro eq
      have aH := d.peaks.aAbove
      have bH := d.peaks.bAbove
      rcases (d.peaks.vacancies a).mp eq with rfl|rfl|rfl
      · rw [root_height] at ah; omega
      · omega
      · omega
    have small : ¬2 ≤ arity P r a := by
      intro many
      rw [unique _ many] at ah
      omega
    omega
  obtain ⟨e₁,p₁,h₁⟩ := (oriented_ports_of_regular (h := 1) d.compatible (regular hb₁') hb₁').2.exists
  let a₁ := tail Q e₁
  have a₁Col : classColor A B a₁ = 0 := by
    have relation := d.cyclic e₁
    rw [h₁,main_class_B part rb₁] at relation
    exact (by decide : ∀ x : ZMod 3, 1 = x+1 → x = 0) _ relation
  have ra₁ := (main_class_A_iff (B := B)).mp a₁Col
  have ha₁ : height P r (corner a₁) = 6 :=
    positive_arc_layer P r 1 p₁ a₁ (main_tail_side Q e₁)
  have aApart : a₀ ≠ a₁ := fun eq => bApart (removed.head_unique d.compatible (regular ha₀) ha₀
    ⟨e₁,p₁,eq.symm,h₁⟩)
  have between {x y : Face G} (xA : x.val ∈ A) (yB : y.val ∈ B) : x ≠ y :=
    fun eq => main_A_not_B part xA (eq.symm ▸ yB)
  have betweenAC {x y : Face G} (xA : x.val ∈ A) (yC : y.val ∈ C) : x ≠ y :=
    fun eq => (main_C_not_AB part yC).1 (eq ▸ xA)
  have betweenBC {x y : Face G} (xB : x.val ∈ B) (yC : y.val ∈ C) : x ≠ y :=
    fun eq => (main_C_not_AB part yC).2 (eq ▸ xB)
  let firstFaces := Finset.univ.filter (fun a : Face G => height P r (corner a) = 6)
  let named : Finset (Face G) := {a₀,a₁,b₀,b₁,c₀,c₁}
  have allSix : named ⊆ firstFaces := by
    intro a m
    simp only [named,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [firstFaces,ha₀]
    · simp [firstFaces,ha₁]
    · simp [firstFaces,hb₀]
    · simp [firstFaces,hb₁']
    · simp [firstFaces,hc₀]
    · simp [firstFaces,hc₁']
  have namedCount : named.card = 6 := by
    have setEq : named = [a₀,a₁,b₀,b₁,c₀,c₁].toFinset := by ext a; simp [named]
    have nd : [a₀,a₁,b₀,b₁,c₀,c₁].Nodup := by
      simp [aApart,bApart,cApart,between ra₀ rb₀,between ra₀ rb₁,
        between ra₁ rb₀,between ra₁ rb₁,betweenAC ra₀ (show c₀.val ∈ C from rc₀),betweenAC ra₀ rc₁,
        betweenAC ra₁ (show c₀.val ∈ C from rc₀),betweenAC ra₁ rc₁,betweenBC rb₀ (show c₀.val ∈ C from rc₀),
        betweenBC rb₀ rc₁,betweenBC rb₁ (show c₀.val ∈ C from rc₀),betweenBC rb₁ rc₁]
    rw [setEq,List.toFinset_card_of_nodup nd]
    rfl
  have width : firstFaces.card ≤ 6 :=
    pure_integer_first_layer_card_le_six part ac bc cc qa qb qc ra sq sep saddle none
  have all : firstFaces = named := (Finset.eq_of_subset_of_card_le allSix (by omega)).symm
  have onlyB {x : Face G} (xh : height P r (corner x) = 6) (xB : x.val ∈ B) :
      x = b₀ ∨ x = b₁ := by
    have m : x ∈ firstFaces := by simp [firstFaces,xh]
    rw [all] at m
    simp only [named,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (main_A_not_B part ra₀ xB).elim
    · exact (main_A_not_B part ra₁ xB).elim
    · exact .inl rfl
    · exact .inr rfl
    · exact ((main_C_not_AB part rc₀).2 xB).elim
    · exact ((main_C_not_AB part rc₁).2 xB).elim
  have onlyC {x : Face G} (xh : height P r (corner x) = 6) (xC : x.val ∈ C) :
      x = c₀ ∨ x = c₁ := by
    have m : x ∈ firstFaces := by simp [firstFaces,xh]
    rw [all] at m
    simp only [named,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((main_C_not_AB part xC).1 ra₀).elim
    · exact ((main_C_not_AB part xC).1 ra₁).elim
    · exact ((main_C_not_AB part xC).2 rb₀).elim
    · exact ((main_C_not_AB part xC).2 rb₁).elim
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨w,wr,wb,wc,wWhite⟩ := p.startWhite
  have wb₀ : w ∈ b₀.val := by simpa only [b₀,Q,i0] using wb
  have rootPure : Strict s false w := by
    intro q wq
    rcases three_at part ac bc cc ra rb₀ rc₀ wr wb₀ wc wq with rfl|rfl|rfl
    · exact root
    · exact outH
    · exact sc₀
  have matePure := paired w rootPure
  have mateBlack : P.part (M.mate w) = false := by simp [P.cross _ _ (M.adjacent w),wWhite]
  have mateOff : M.mate w ∉ r.val := by
    intro mr
    obtain ⟨b,mB,mb⟩ := face_at part (fun f ht => by simp [ht]) bc (M.mate w)
    obtain ⟨c,mC,mc⟩ := face_at part (fun f ht => by simp [ht]) cc (M.mate w)
    have mHeight := incident_height (P := P) mr
    simp [phase,mateBlack] at mHeight
    have bHeight : height P r (corner b) = 6 := by
      have rad := height_of_radius P r mb
      simp [phase,mateBlack,mHeight] at rad
      have ne : b ≠ r := fun eq => main_A_not_B part ra (eq ▸ mB)
      have nonzero := lower_incident_center P r ne
      omega
    have cHeight : height P r (corner c) = 6 := by
      have rad := height_of_radius P r mc
      simp [phase,mateBlack,mHeight] at rad
      have ne : c ≠ r := fun eq => (main_C_not_AB part mC).1 (eq.symm ▸ ra)
      have nonzero := lower_incident_center P r ne
      omega
    have bEq : b = b₀ := (onlyB bHeight mB).resolve_right
      (fun e => Bool.false_ne_true ((matePure _ mb).symm.trans (e.symm ▸ sb₁)))
    have cEq : c = c₀ := (onlyC cHeight mC).resolve_right
      (fun e => Bool.false_ne_true ((matePure _ mc).symm.trans (e.symm ▸ sc₁)))
    have sub : starFaces (G := G) (M.mate w) ⊆ starFaces w := by
      intro q member
      have mq := (Finset.mem_filter.mp member).2
      have wq : w ∈ q.val := by
        rcases three_at part ac bc cc ra mB mC mr mb mc mq with rfl|rfl|rfl
        · exact wr
        · exact bEq.symm ▸ wb₀
        · exact cEq.symm ▸ wc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,wq⟩
    have same := starFaces_unique sub
    rw [same,wWhite] at mateBlack
    contradiction
  have mateB₀ := other_corners_shared (M.adjacent w) wr mateOff wb₀ (between ra rb₀).symm
  have mateC₀ := other_corners_shared (M.adjacent w) wr mateOff wc (betweenAC ra rc₀).symm
  obtain ⟨edge,et,eh,ep⟩ := white_root_base P Q r part ac bc cc ra d.cyclic wr wWhite rb₀ rc₀ wb₀ wc
  have startArc : MainLayerArc P Q r 1 b₀ c₀ := ⟨edge,ep,et,eh⟩
  have b₁Arc : MainLayerArc P Q r 1 b₁ c₁ := by
    obtain ⟨e,ep,et⟩ := (oriented_ports_of_regular (h := 1) d.compatible (regular hb₁') hb₁').1.exists
    let c := head Q e
    have cMember : c.val ∈ C := by
      have rel := d.cyclic e
      rw [et,main_class_B part rb₁] at rel
      exact (main_class_C_iff part).mp (by simpa using rel)
    have ch : height P r (corner c) = 6 :=
      positive_arc_layer P r 1 ep _ (by rw [main_sides Q e]; simp [c])
    have cs : s c = true := by
      have pos : 0 < load P (integerSection d.f (i.val+1)) e := by
        rw [old_layer_agrees (d := d) low.lower]
        simpa [first] using ep
      have kept := p.path.edgeSet_kept (integer_section_retains P d.binary pos) (fun j eq => by
        have aA := (d.route.port j).1
        rw [←p.sameRemoved,←eq] at aA
        change (tail Q e).val ∈ A at aA
        rw [et] at aA
        exact main_A_not_B part aA rb₁)
      exact closed e kept (et.symm ▸ sb₁)
    have eq : c = c₁ := (onlyC ch cMember).resolve_left
      (fun e => Bool.false_ne_true (sc₀.symm.trans ((congrArg s e).symm.trans cs)))
    exact ⟨e,ep,et,eq⟩
  obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show c₀.val ∈ C from rc₀)
  obtain ⟨F0⟩ := R.frame part ac bc cc rc₀
  have identifies {c b : Face G} (cC : c.val ∈ C) (ch : height P r (corner c) = 6)
      (K : CStarFrame P r c A B) (arc : MainLayerArc P Q r 1 b c) : K.bIn.other = b := by
    have KH := K.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨⟨et,eh⟩,_⟩ := K.oriented_ports part cC d.cyclic
    obtain ⟨e,ep,ft,fh⟩ := arc
    have selected := main_layer_of_selected P r KH.bInSelected (f := c) (h := 1) (by rw [K.bIn.sidesEq]; simp) ch
    have eq := (oriented_ports_of_regular (h := 1) d.compatible (regular ch) ch).2.unique ⟨selected,eh⟩ ⟨ep,fh⟩
    exact et.symm.trans ((congrArg (tail Q) eq).trans ft)
  have firstB0 := identifies rc₀ hc₀ F0 startArc
  have firstB1 := identifies rc₁ hc₁' F b₁Arc
  have mateAt : M.mate w = F0.rim.x := by
    obtain ⟨e,ev,es⟩ := incident_dual_edge mateC₀ mateB₀ (betweenBC rb₀ rc₀).symm
    have eq : e = F0.bIn.edge := sides_injective
      (es.trans (by rw [F0.bIn.sidesEq,firstB0]))
    have different : F0.rim.x ≠ F0.rim.u := by
      intro eq
      have := ((high_mem P r).mp F0.rim.xUp).2.1
      rw [eq,F0.rim.uWhite] at this
      contradiction
    exact (RimSide.only_ends F0.bIn different (eq ▸ ev)).resolve_right (fun eq => by
      rw [eq,F0.rim.uWhite] at mateBlack
      contradiction)
  obtain ⟨q,J,qC,qs,qh,qAd,qBd⟩ := p.last_lower_has_ordinary_upper_B_C part ac bc cc qa qb qc
    ra sq saddle none closed ct cf last aFalse outT outH
  have qh' : height P r (corner q) = 6*(1+1) := by omega
  have qAd' : height P r (corner J.aDrop.other) = 6 := by omega
  have qBd' : height P r (corner J.bDrop.other) = 6 := by omega
  obtain ⟨bAll,_,_⟩ := p.last_lower_B_strict_and_ears_out part ac bc cc qa qb qc ra sq
    saddle none closed ct cf last aFalse outT outH
  have retainedA {c b : Face G} (ch : height P r (corner c) = 6)
      (K : CStarFrame P r c A B) (bEq : K.bIn.other = b)
      (qEq : J.bDrop.other = b) (bh : height P r (corner b) = 6) :
      s K.aRise.other = true := by
    have join := qEq.trans bEq.symm
    obtain ⟨_,v,va,vq,_,vHigh⟩ := K.upper_drop_reaches_following_A_rise J
      part ac bc cc qa qb qc ra sq none qC (by simpa using ch) qh' (by simpa using qAd') join
      (regular (bEq.symm ▸ bh))
    have vh : D (center v) := by unfold D; omega
    have qt : q ≠ t := by
      intro eq
      have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
        (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
      exact (main_C_not_AB part qC).1 (eq.symm ▸ tA)
    rcases d.peaks.cover _ vh with vA|vB
    · have side := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
        closed ct cf last outT outH qh qt vq).1 vA
      exact (Bool.false_ne_true ((side.trans aFalse).symm.trans qs)).elim
    · exact bAll v vB K.aRise.other va
  rcases onlyB qBd' J.bDropB with eq|eq
  · have rises := retainedA hc₀ F0 firstB0 eq hb₀
    exact Bool.false_ne_true ((matePure _ (mateAt.symm ▸ F0.aRise.yOther)).symm.trans rises)
  · exact Bool.false_ne_true (aRiseOff.symm.trans (retainedA hc₁' F firstB1 eq hb₁'))

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_first_last_lower_matched_cut
