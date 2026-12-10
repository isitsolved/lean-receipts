import HeZhangSphere.Takeover330CompleteLowUpperCount

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem list_of_length_five {X : Type*} (l : List X) (size : l.length = 5) :
    ∃ a b c d e, l = [a,b,c,d,e] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩ <;> simp at size
  exact ⟨a,b,c,d,e,by simp [size]⟩

set_option maxHeartbeats 2200000 in
/-- An actual lower cutoff retaining the whole upper shore cannot have
zero charge. Its five-face suffix can repair only one of at least two
negative contributions from the next layer. -/
theorem PureIntegerCapped.no_lower_full_upper_cut
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (low : PureIntegerLowCut p s i)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (above : ∀ q, 6*(i.val+1) < height P r (corner q) → s q = true)
    (zero : charge P s true = 0)
    {v : Fin n} (fan : Fan P r (tail d.orientation (p.path.removed i)) v) : False := by
  classical
  let h := i.val+1
  let Q := d.orientation
  let aEnd := tail Q (p.path.removed i)
  let bEnd := head Q (p.path.removed i)
  have two := p.lower_fan_keeps_at_most_two_C part ac bc cc qa qb qc ra sq saddle none
    closed low outT outH above zero fan
  obtain ⟨L,lo,hi,split,off,on,_,short⟩ := p.lower_full_upper_suffix_length part ac bc cc qa qb qc
    ra sq saddle none closed low outT outH above zero
  have five := short two
  have later : 0 < i.val := by
    by_contra! small
    have i0 : i.val = 0 := by omega
    obtain ⟨L',lo',hi',split',off',on',len⟩ := low.opened
    have count (X : OrientedOpenedLayer P Q r h (p.path.removed i)) (l k : List (Face G))
        (decomp : X.faces = l ++ k) (away : ∀ a ∈ l, s a = false)
        (kept : ∀ a ∈ k, s a = true) :
        (Finset.univ.filter (fun a : Face G => height P r (corner a) = 6*h ∧ s a = true)) =
          k.toFinset := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
      refine ⟨fun ⟨ha,sa⟩ => ?_,fun mem => ⟨?_,kept _ mem⟩⟩
      · have mem := (X.complete a).mpr ha
        rw [decomp,List.mem_append] at mem
        exact mem.resolve_left (fun m => Bool.false_ne_true ((away _ m).symm.trans sa))
      · exact (X.complete a).mp (decomp.symm ▸ List.mem_append_right l mem)
    have faces := (count L lo hi split off on).symm.trans (count L' lo' hi' split' off' on')
    have nd : hi.Nodup := (List.nodup_append.mp (split ▸ L.nodup)).2.1
    have nd' : hi'.Nodup := (List.nodup_append.mp (split' ▸ L'.nodup)).2.1
    have equal := congrArg Finset.card faces
    rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup nd'] at equal
    have small := (len i0).2
    omega
  obtain ⟨c,a,b,z,a',rfl⟩ := list_of_length_five hi five
  have found (q : Face G) (qh : height P r (corner q) = 6*h) (qs : s q = true) :
      q = c ∨ q = a ∨ q = b ∨ q = z ∨ q = a' := by
    have mem := (L.complete q).mpr qh
    rw [split,List.mem_append] at mem
    simpa using mem.resolve_left (fun m => Bool.false_ne_true ((off q m).symm.trans qs))
  have ht (q : Face G) (mem : q ∈ [c,a,b,z,a']) : height P r (corner q) = 6*h :=
    (L.complete q).mp (split.symm ▸ List.mem_append_right lo mem)
  have ch := ht c (by simp)
  have ah := ht a (by simp)
  have bh := ht b (by simp)
  have zh := ht z (by simp)
  have a'h := ht a' (by simp)
  have cs := on c (by simp)
  have as' := on a (by simp)
  have bs := on b (by simp)
  have zs := on z (by simp)
  have a's := on a' (by simp)
  have aEndEq : a' = aEnd := by
    have last := L.last
    rw [split,List.getLast?_append_of_ne_nil lo (by simp)] at last
    simpa [aEnd,Q] using last
  have chain := L.chain
  rw [split] at chain
  have suffix := (List.chain'_append.mp chain).2.1
  simp only [List.chain'_cons, List.chain'_singleton, and_true] at suffix
  obtain ⟨ca,ab,bz,za⟩  := suffix
  have aEndA : aEnd.val ∈ A := by
    change (tail d.orientation (p.path.removed i)).val ∈ A
    rw [p.sameRemoved]
    exact (d.route.port i).1
  have arcColor {x y : Face G} (arc : MainLayerArc P Q r h x y) :
      classColor A B y = classColor A B x + 1 := by
    obtain ⟨e,_,et,eh⟩ := arc
    simpa [Q,et,eh] using d.cyclic e
  have azero : classColor A B a' = 0 := (main_class_A_iff (B := B)).mpr (aEndEq.symm ▸ aEndA)
  have ztwo : classColor A B z = 2 := (by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _
    (azero ▸ arcColor za)
  have bone : classColor A B b = 1 := (by decide : ∀ x : ZMod 3, 2 = x+1 → x = 1) _
    (ztwo ▸ arcColor bz)
  have azero' : classColor A B a = 0 := (by decide : ∀ x : ZMod 3, 1 = x+1 → x = 0) _
    (bone ▸ arcColor ab)
  have ctwo : classColor A B c = 2 := (by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _
    (azero' ▸ arcColor ca)
  have cC := (main_class_C_iff part).mp ctwo
  have zC := (main_class_C_iff part).mp ztwo
  have distinct : c ≠ z := by
    have nd := (List.nodup_append.mp (split ▸ L.nodup)).2.1
    exact fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
  have onlyC {q : Face G} (qh : height P r (corner q) = 6*h) (qs : s q = true)
      (qC : q.val ∈ C) : q = c ∨ q = z := by
    have qc := (main_class_C_iff part).mpr qC
    rcases found q qh qs with rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact ((by decide : (0 : ZMod 3) ≠ 2) (azero'.symm.trans qc)).elim
    · exact ((by decide : (1 : ZMod 3) ≠ 2) (bone.symm.trans qc)).elim
    · exact .inr rfl
    · exact ((by decide : (0 : ZMod 3) ≠ 2) (azero.symm.trans qc)).elim
  have onlyA {q : Face G} (qh : height P r (corner q) = 6*h) (qs : s q = true)
      (qA : q.val ∈ A) : q = a ∨ q = a' := by
    have qc := (main_class_A_iff (B := B)).mpr qA
    rcases found q qh qs with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide : (2 : ZMod 3) ≠ 0) (ctwo.symm.trans qc)).elim
    · exact .inl rfl
    · exact ((by decide : (1 : ZMod 3) ≠ 0) (bone.symm.trans qc)).elim
    · exact ((by decide : (2 : ZMod 3) ≠ 0) (ztwo.symm.trans qc)).elim
    · exact .inr rfl
  have onlyB {q : Face G} (qh : height P r (corner q) = 6*h) (qs : s q = true)
      (qB : q.val ∈ B) : q = b := by
    have qc := main_class_B part qB
    rcases found q qh qs with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide : (2 : ZMod 3) ≠ 1) (ctwo.symm.trans qc)).elim
    · exact ((by decide : (0 : ZMod 3) ≠ 1) (azero'.symm.trans qc)).elim
    · rfl
    · exact ((by decide : (2 : ZMod 3) ≠ 1) (ztwo.symm.trans qc)).elim
    · exact ((by decide : (0 : ZMod 3) ≠ 1) (azero.symm.trans qc)).elim
  have regular (q : Face G) (qh : height P r (corner q) = 6*h) : arity P r q = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nonzero : arity P r q ≠ 0 := by
      intro eq
      have lo := low.lower
      have ap := d.peaks.aAbove
      have bp := d.peaks.bAbove
      rcases (d.peaks.vacancies q).mp eq with rfl|rfl|rfl
      · rw [root_height] at qh; unfold h at qh; omega
      · unfold h at qh; omega
      · unfold h at qh; omega
    have one : ¬2 ≤ arity P r q := by
      intro more
      rw [unique q more] at qh
      have lo := low.lower
      unfold h at qh
      omega
    omega
  have aPort : MainLayerArc P Q r h aEnd bEnd := by
    refine ⟨p.path.removed i,?_,rfl,rfl⟩
    change 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i)
    rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
    exact (d.route.port i).2.2
  have BEndB : bEnd.val ∈ B := by
    change (head d.orientation (p.path.removed i)).val ∈ B
    rw [p.sameRemoved]
    exact (d.route.port i).2.1
  obtain ⟨neg,J,negC,negH,negS,negB,negA,negCharge⟩ := p.terminal_C_charge_of_retained_B
    part ac bc cc qa qb qc ra sq saddle none closed low.lower outT outH low.below above low.keepsB
  obtain ⟨plus,F,plusC,plusH,plusCharge,plusS,plusB,plusA,_,plusDrop,plusFlat,_⟩ :=
    p.lower_positive_C_of_negative part ac bc cc qa qb qc ra sq none closed low.lower
      outT outH low.below above zero ⟨neg.val,negC,by omega⟩
  have JH := J.integer_heights part ac bc cc qa qb qc ra sq none
  have FH := F.integer_heights part ac bc cc qa qb qc ra sq none
  have incoming {q : Face G} (memberC : q.val ∈ C) (qh : height P r (corner q) = 6*h)
      (V : CStarFrame P r q A B) : MainLayerArc P Q r h V.bIn.other q := by
    have HH := V.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨⟨t,e⟩,_⟩ := V.oriented_ports part memberC d.cyclic
    exact ⟨V.bIn.edge,main_layer_of_selected P r HH.bInSelected (by rw [V.bIn.sidesEq]; simp) qh,t,e⟩
  have outgoing {q : Face G} (memberC : q.val ∈ C) (qh : height P r (corner q) = 6*h)
      (V : CStarFrame P r q A B) : MainLayerArc P Q r h q V.aOut.other := by
    have HH := V.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨_,⟨t,e⟩⟩ := V.oriented_ports part memberC d.cyclic
    exact ⟨V.aOut.edge,main_layer_of_selected P r HH.aOutSelected (by rw [V.aOut.sidesEq]; simp) qh,t,e⟩
  have tailEq {x y a : Face G} (hh : height P r (corner a) = 6*h)
      (m : MainLayerArc P Q r h x a) (n : MainLayerArc P Q r h y a) : x = y := by
    obtain ⟨e,ep,et,eh⟩ := m
    obtain ⟨f,fp,ft,fh⟩ := n
    have eq := (oriented_ports_of_regular d.compatible (regular a hh) hh).2.unique ⟨ep,eh⟩ ⟨fp,fh⟩
    exact et.symm.trans ((congrArg (tail Q) eq).trans ft)
  have negEq : neg = z := by
    rcases onlyC negH negS negC with eq|eq
    · have pr : MainLayerArc P Q r h c J.aOut.other := by simpa only [eq] using outgoing negC negH J
      have ja := pr.head_unique d.compatible (regular c ch) ch ca
      have ends := ja.symm.trans (negA.trans aEndEq.symm)
      have nd := (List.nodup_append.mp (split ▸ L.nodup)).2.1
      have az : a ≠ a' := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
      exact (az ends).elim
    · exact eq
  subst neg
  have plusEq : plus = c := by
    rcases onlyC plusH plusS plusC with eq|eq
    · exact eq
    · have pin : MainLayerArc P Q r h F.bIn.other z := by simpa only [eq] using incoming plusC plusH F
      have fB := tailEq zh pin bz
      exact (Bool.false_ne_true (plusB.symm.trans (fB.symm ▸ bs))).elim
  subst plus
  have fA := (outgoing cC ch F).head_unique d.compatible (regular c ch) ch ca
  have jB := tailEq zh (incoming zC zh J) bz
  have terminal : MainLayerArc P Q r h J.aOut.other bEnd := by rw [negA]; exact aPort
  have tailFan : Fan P r J.aOut.other v := by rw [negA]; exact fan
  have jAHeight : height P r (corner J.aOut.other) = 6*h := JH.aOut.trans zh
  obtain ⟨_,jFlat⟩ := J.integer_terminal_fan_drop JH bc zh tailFan
    (regular _ jAHeight) BEndB terminal
  have direct : MainLayerArc P Q r h F.aOut.other F.bDrop.other :=
    main_AB_arc_of_low_white P Q r part ac bc cc ra d.cyclic F.aOutA F.bDropB
      F.aOut.xOther F.bDrop.yOther F.rim.vWhite (FH.aOut.trans ch) (plusFlat.trans ch)
      (FH.aOut.symm ▸ F.rim.vLow)
  have realDirect : MainLayerArc P Q r h a F.bDrop.other := by simpa only [fA] using direct
  have fB := realDirect.head_unique d.compatible (regular a ah) ah ab
  have before : 6*(h+1) ≤ height P r (corner t) := by
    have mod := height_mod P r (corner t)
    have lo := low.lower
    simp [phase] at mod
    unfold h
    omega
  have noB (q : Face G) (qh : 6*h < height P r (corner q))
      (K : CStarFrame P r q A B) (drop : K.bDrop.other = b) : False := by
    have join := fB.trans jB.symm
    have qhi : height P r (corner F.bDrop.other) < height P r (corner q) := by rw [fB,bh]; exact qh
    have sharing : K.rim.z ∈ F.bDrop.other.val := (drop.trans fB.symm) ▸ K.bDrop.xOther
    exact lower_short_arc_no_upper_B_drop F J FH JH ac cc cC zC distinct later ch zh plusFlat
      jFlat join q qhi K.rim.z (touch_ends K.rim.uz).2 sharing K.rim.zBlack
  have candidate {q : Face G} (qC : q.val ∈ C) (K : CStarFrame P r q A B)
      (qh : height P r (corner q) = 6*(h+1))
      (aH : height P r (corner K.aDrop.other) = 6*h) (bH : height P r (corner K.bDrop.other) = 6*h) :
      faceHighCharge P s q.val = -1 ∨ atVertex K.rim.z (p.path.removed i) := by
    have hi : 6*h < height P r (corner q) := by omega
    have bs' : s K.bDrop.other = false := by
      cases sb : s K.bDrop.other
      · rfl
      · exact (noB q hi K (onlyB bH sb K.bDropB)).elim
    cases sa : s K.aDrop.other
    · left
      rw [K.integer_charge_above_height (K.integer_heights part ac bc cc qa qb qc ra sq none)
        part s h hi above,if_pos qh]
      norm_num [shoreMark,sa,bs']
    · obtain ⟨e,hit,ep,et,eh⟩ := K.integer_lower_ab_port part ac bc cc qa qb qc ra sq
        none d.cyclic qh aH bH
      have eArc : MainLayerArc P Q r h K.aDrop.other K.bDrop.other := ⟨e,ep,et,eh⟩
      rcases onlyA aH sa K.aDropA with aa|aa
      · have arc : MainLayerArc P Q r h a K.bDrop.other := by simpa only [aa] using eArc
        exact (noB q hi K (arc.head_unique d.compatible (regular a ah) ah ab)).elim
      · right
        have aa' := aa.trans aEndEq
        have endHeight : height P r (corner aEnd) = 6*h := aEndEq ▸ a'h
        have existsUnique := (oriented_ports_of_regular d.compatible (regular aEnd endHeight) endHeight).1
        have exactPort : e = p.path.removed i := existsUnique.unique ⟨ep,et.trans aa'⟩
          ⟨by
            change 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i)
            rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
            exact (d.route.port i).2.2,rfl⟩
        exact exactPort ▸ hit
  obtain ⟨q,q',K,K',qq',qC,q'C,qh,q'h,qA,qB,q'A,q'B⟩ :=
    lower_has_two_upper_C_drops part ac bc cc qa qb qc ra sq sep saddle none
      (by unfold h; omega) before
  have negUpper : ∃ q : Face G, q.val ∈ C ∧ 6*h < height P r (corner q) ∧
      faceHighCharge P s q.val = -1 := by
    rcases candidate qC K qh qA qB with bad|e
    · exact ⟨q,qC,by omega,bad⟩
    rcases candidate q'C K' q'h q'A q'B with bad|e'
    · exact ⟨q',q'C,by omega,bad⟩
    have diff : P.part (dst G (p.path.removed i)) = !P.part (src G (p.path.removed i)) :=
      P.cross _ _ (adjacent G (p.path.removed i).val)
    have same : K.rim.z = K'.rim.z := by
      rcases e with e|e <;> rcases e' with e'|e'
      · exact e.symm.trans e'
      · simp [e,e',K.rim.zBlack,K'.rim.zBlack] at diff
      · simp [e,e',K.rim.zBlack,K'.rim.zBlack] at diff
      · exact e.symm.trans e'
    exact (qq' (Subtype.ext (common_vertex_unique (cover_separates cc) qC q'C
      (touch_ends K.rim.uz).2 (same.symm ▸ (touch_ends K'.rim.uz).2)))).elim
  obtain ⟨q,qC,qHi,qNeg⟩ := negUpper
  have cq : c.val ≠ q.val := fun e => by
    rw [←(show c = q from Subtype.ext e)] at qHi
    omega
  have zq : z.val ≠ q.val := fun e => by
    rw [←(show z = q from Subtype.ext e)] at qHi
    omega
  have cz : c.val ≠ z.val := fun e => distinct (Subtype.ext e)
  let S := C.toFinset
  have point (l : List (Fin n)) (lc : l ∈ S) :
      faceHighCharge P s l ≤ (if l = c.val then 1 else 0) -
        (if l = z.val then 1 else 0) - (if l = q.val then 1 else 0) := by
    by_cases eqC : l = c.val
    · simp [eqC,plusCharge,cz,cq]
    by_cases eqZ : l = z.val
    · simp [eqZ,negCharge,Ne.symm cz,zq]
    by_cases eqQ : l = q.val
    · simp [eqQ,qNeg,Ne.symm cq,Ne.symm zq]
    simp only [eqC,eqZ,eqQ,if_false,sub_zero]
    have lc' := List.mem_toFinset.mp lc
    let f : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc']))⟩
    cases fs : s f
    · exact le_of_eq (no_charge_on_false fs)
    · have high : 6*h < height P r (corner f) := by
        apply lt_of_le_of_ne (le_of_not_gt (fun lo => Bool.false_ne_true ((low.below _ lo).symm.trans fs)))
        intro eq
        exact (onlyC eq.symm fs lc').elim (fun e => eqC (congrArg Subtype.val e))
          (fun e => eqZ (congrArg Subtype.val e))
      obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show f.val ∈ C from lc')
      obtain ⟨V⟩ := R.frame part ac bc cc lc'
      have form := V.integer_charge_above_height (V.integer_heights part ac bc cc qa qb qc ra sq none)
        part s h high above
      change faceHighCharge P s f.val ≤ 0
      rw [form]
      by_cases eq : height P r (corner f) = 6*(h+1)
      · cases aS : s V.aDrop.other <;> cases bS : s V.bDrop.other <;>
          norm_num [eq,shoreMark,aS,bS]
      · simp [eq]
  have bound := Finset.sum_le_sum point
  have cc' : c.val ∈ S := List.mem_toFinset.mpr cC
  have zz' : z.val ∈ S := List.mem_toFinset.mpr zC
  have qq'' : q.val ∈ S := List.mem_toFinset.mpr qC
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at bound
  simp [cc',zz',qq''] at bound
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  rw [high_charge_by_class P s cc,←List.sum_toFinset _ cnd] at zero
  change (∑ l ∈ S, faceHighCharge P s l) = 0 at zero
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_lower_full_upper_cut
