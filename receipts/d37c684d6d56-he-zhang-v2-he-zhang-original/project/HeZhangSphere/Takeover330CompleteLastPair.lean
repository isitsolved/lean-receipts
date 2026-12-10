import HeZhangSphere.Takeover330CompleteLastFirst

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- An ordinary retained saddle C star has charge minus one precisely
when both of its lower contacts are omitted. -/
theorem PureIntegerCapped.last_lower_ordinary_upper_charge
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
    {q : Face G} (qc' : q.val ∈ C) (qh : height P r (corner q) = height P r (corner t))
    (qs : s q = true) (K : CStarFrame P r q A B) :
    faceHighCharge P s q.val =
      if s K.aDrop.other = false ∧ s K.bDrop.other = false then -1 else 0 := by
  let D (z : Site G) := height P r (corner t) < height P r z
  obtain ⟨bAll,_,_⟩ := p.last_lower_B_strict_and_ears_out part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last aFalse outT outH
  have qt : q ≠ t := by
    intro eq
    have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
      (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part qc').1 (eq.symm ▸ tA)
  have retain {x : Fin n} {a : Face G} (xq : x ∈ q.val) (xa : x ∈ a.val)
      (hi : height P r (corner q) < height P r (center x)) : shoreMark s a = 1 := by
    have high : D (center x) := by unfold D; omega
    rcases d.peaks.cover _ high with path|path
    · have own := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
        closed ct cf last outT outH qh qt xq).1 path
      exact (Bool.false_ne_true ((own.trans aFalse).symm.trans qs)).elim
    · simp [shoreMark,bAll x path a xa]
  have w := (high_mem P r).mp K.rim.wUp
  have x := (high_mem P r).mp K.rim.xUp
  have y := (high_mem P r).mp K.rim.yUp
  rw [K.charge_formula part,retain w.1 K.aRise.xOther w.2.2,retain w.1 K.bRise.yOther w.2.2,
    retain x.1 K.bIn.xOther x.2.2,retain y.1 K.aOut.yOther y.2.2]
  cases ad : s K.aDrop.other <;> cases bd : s K.bDrop.other <;> norm_num [shoreMark,qs,ad,bd]

/-- Pair an ordinary retained saddle C star with the cutoff C star
following its dropping AB slot. Outside the removed slot, the pair
loses one unit unless the cutoff star uses a retained flat B drop. -/
theorem PureIntegerCapped.last_lower_ordinary_C_pair
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (last : 6*(i.val+2) = height P r (corner t)) (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {q : Face G} (K : CStarFrame P r q A B) (qc' : q.val ∈ C) (qs : s q = true)
    (qh : height P r (corner q) = height P r (corner t))
    (aH : height P r (corner K.aDrop.other) = 6*(i.val+1))
    (bH : height P r (corner K.bDrop.other) = 6*(i.val+1)) :
    ∃ (g : Face G) (F : CStarFrame P r g A B) (e : Edge G),
      g.val ∈ C ∧ height P r (corner g) = 6*(i.val+1) ∧
      F.bIn.other = K.bDrop.other ∧ s F.aRise.other = true ∧
      atVertex K.rim.z e ∧ 0 < load P (layerPotential P r (i.val+1)) e ∧
      tail d.orientation e = K.aDrop.other ∧ head d.orientation e = K.bDrop.other ∧
      faceHighCharge P s q.val + faceHighCharge P s g.val ≤
        -1 + (if e = p.path.removed i then 1 else 0) +
          (if s g = true ∧ s F.bDrop.other = true then 1 else 0) := by
  classical
  let h := i.val+1
  let Q := d.orientation
  let D (z : Site G) := height P r (corner t) < height P r z
  have regular {a : Face G} (ah : height P r (corner a) = 6*h) : arity P r a = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nz : arity P r a ≠ 0 := by
      intro eq
      have aH := d.peaks.aAbove
      have bH := d.peaks.bAbove
      have lt := low.lower
      rcases (d.peaks.vacancies a).mp eq with rfl|rfl|rfl
      · rw [root_height] at ah; unfold h at ah; omega
      · unfold h at ah; omega
      · unfold h at ah; omega
    have small : ¬2 ≤ arity P r a := by
      intro many
      rw [unique _ many] at ah
      have lt := low.lower
      unfold h at ah
      omega
    omega
  obtain ⟨arc,arcPos,arcTail⟩ := (oriented_ports_of_regular (h := h) d.compatible (regular bH) bH).1.exists
  let g := head Q arc
  have gc : g.val ∈ C := by
    have seq := d.cyclic arc
    rw [arcTail,main_class_B part K.bDropB] at seq
    exact (main_class_C_iff part).mp (by simpa using seq)
  have gh : height P r (corner g) = 6*h :=
    positive_arc_layer P r h arcPos g (by rw [main_sides Q arc]; simp [g])
  obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none gc
  obtain ⟨F⟩ := R.frame part ac bc cc gc
  have FH := F.integer_heights part ac bc cc qa qb qc ra sq none
  obtain ⟨⟨et,eh⟩,_⟩ := F.oriented_ports part gc d.cyclic
  have side : g ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
  have eq := (oriented_ports_of_regular d.compatible (regular gh) gh).2.unique
    ⟨main_layer_of_selected P r FH.bInSelected side gh,eh⟩ ⟨arcPos,rfl⟩
  have bEq : F.bIn.other = K.bDrop.other :=
    et.symm.trans ((congrArg (tail Q) eq).trans arcTail)
  have qHeight : height P r (corner q) = 6*(h+1) := by unfold h; omega
  obtain ⟨_,v,va,vq,_,vHigh⟩ := F.upper_drop_reaches_following_A_rise K
    part ac bc cc qa qb qc ra sq none qc' gh qHeight aH bEq.symm (regular (bEq.symm ▸ bH))
  have aRise : s F.aRise.other = true := by
    obtain ⟨bAll,_,_⟩ := p.last_lower_B_strict_and_ears_out part ac bc cc qa qb qc ra sq
      saddle none closed ct cf last aFalse outT outH
    have vh : D (center v) := by unfold D h at *; omega
    rcases d.peaks.cover _ vh with a|b
    · have qt : q ≠ t := by
        intro eq
        have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
          (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
        exact (main_C_not_AB part qc').1 (eq.symm ▸ tA)
      have own := (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
        closed ct cf last outT outH qh qt vq).1 a
      exact (Bool.false_ne_true ((own.trans aFalse).symm.trans qs)).elim
    · exact bAll v b _ va
  obtain ⟨e,hit,ep,ea,eb⟩ := K.integer_lower_ab_port part ac bc cc qa qb qc ra sq
    none d.cyclic qHeight aH bH
  refine ⟨g,F,e,gc,gh,bEq,aRise,hit,ep,ea,eb,?_⟩
  have upper := p.last_lower_ordinary_upper_charge part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last aFalse outT outH qc' qh qs K
  have retain {x : Edge G} (pos : 0 < load P (layerPotential P r h) x)
      (col : (tail Q x).val ∈ B) : x ∈ p.path.edgeSet := by
    rw [←old_layer_agrees (d := d) low.lower] at pos
    refine p.path.edgeSet_kept (integer_section_retains P d.binary pos) (fun j eq => ?_)
    have A' := (d.route.port j).1
    rw [←p.sameRemoved,←eq] at A'
    exact main_A_not_B part A' col
  have gOn (bs : s K.bDrop.other = true) : s g = true :=
    closed arc (retain arcPos (arcTail ▸ K.bDropB)) (arcTail.symm ▸ bs)
  have removed (as' : s K.aDrop.other = true) (bs : s K.bDrop.other = false) :
      e = p.path.removed i := by
    have sections (j : Fin (d.top+1)) :
        0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
      rw [p.sameRemoved]
      exact (d.route.port j).2.2
    obtain ⟨back,_,bt,_,_,ports⟩ :=
      p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
    have ep' : 0 < load P (integerSection d.f h) e := by
      rw [old_layer_agrees (d := d) low.lower]
      exact ep
    have cross : BondEdge s e := (crosses_iff (Q := Q) e).mpr (by simp [Q,ea,eb,as',bs])
    exact ((ports e).mp ⟨cross,integer_section_retains P d.binary ep'⟩).resolve_right
      (fun eq => Bool.false_ne_true (bt.symm.trans (eq ▸ (ea.symm ▸ as'))))
  have lowerOff (gs : s g = false) : faceHighCharge P s g.val = 0 := no_charge_on_false gs
  have lowerOn (gs : s g = true) :
      faceHighCharge P s g.val =
        (if s F.bDrop.other = true then 1 else 0) - (if s K.bDrop.other = true then 1 else 0) := by
    have out := p.lower_retained_C_keeps_outgoing_A part closed low.lower outT outH gc gh gs F FH
    rw [F.integer_charge_at_height FH part s h gh low.below]
    cases bd : s F.bDrop.other <;> cases bs : s K.bDrop.other <;>
      norm_num [shoreMark,gs,out,aRise,bEq,bd,bs]
  by_cases cut : e = p.path.removed i
  · cases gs : s g
    · cases sa : s K.aDrop.other <;> cases sb : s K.bDrop.other <;>
        norm_num [cut,gs,sa,sb,upper,lowerOff gs]
    · cases sa : s K.aDrop.other <;> cases sb : s K.bDrop.other <;> cases bd : s F.bDrop.other <;>
        norm_num [cut,gs,sa,sb,bd,upper,lowerOn gs]
  · cases sb : s K.bDrop.other
    · have sa : s K.aDrop.other = false := by
        cases v : s K.aDrop.other
        · rfl
        · exact (cut (removed v sb)).elim
      cases gs : s g
      · norm_num [cut,gs,sa,sb,upper,lowerOff gs]
      · norm_num [cut,gs,sa,sb,upper,lowerOn gs]
    · have gs := gOn sb
      norm_num [cut,gs,sb,upper,lowerOn gs]

set_option maxHeartbeats 1400000 in
/-- The terminal dropped AB slot consumes one of the two possible
flat fans, leaving at most one retained flat C drop on any lower cut. -/
theorem PureIntegerCapped.lower_retained_flat_C_unique
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {v : Fin n} (fan : Fan P r (tail d.orientation (p.path.removed i)) v)
    {q z : Face G} (qC : q.val ∈ C) (zC : z.val ∈ C)
    (qh : height P r (corner q) = 6*(i.val+1)) (zh : height P r (corner z) = 6*(i.val+1))
    (F : CStarFrame P r q A B) (G' : CStarFrame P r z A B)
    (qDrop : s F.bDrop.other = true) (zDrop : s G'.bDrop.other = true) :
    q = z := by
  classical
  let h := i.val+1
  have flat {a : Face G} (ah : height P r (corner a) = 6*h)
      (K : CStarFrame P r a A B) (drop : s K.bDrop.other = true) :
      height P r (corner K.bDrop.other) = height P r (corner a) := by
    have H := K.integer_heights part ac bc cc qa qb qc ra sq none
    rcases H.bDrop with flat|lower
    · exact flat
    · exact (Bool.false_ne_true ((low.below _ (by omega)).symm.trans drop)).elim
  have qFlat := flat qh F qDrop
  have zFlat := flat zh G' zDrop
  obtain ⟨j,J,jC,jh,_,_,jOut,_⟩ := p.terminal_C_charge_formula part ac bc cc qa qb qc ra sq
    saddle none closed low.lower outT outH low.below low.keepsB
  have JH := J.integer_heights part ac bc cc qa qb qc ra sq none
  have reg : arity P r J.aOut.other = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have jHeight := JH.aOut.trans jh
    have nz : arity P r J.aOut.other ≠ 0 := by
      intro zero
      have aHigh := d.peaks.aAbove
      have bHigh := d.peaks.bAbove
      have lo := low.lower
      rcases (d.peaks.vacancies J.aOut.other).mp zero with eq|eq|eq
      · rw [eq,root_height] at jHeight; omega
      · rw [eq] at jHeight; omega
      · rw [eq] at jHeight; omega
    have small : ¬2 ≤ arity P r J.aOut.other := by
      intro many
      rw [unique _ many] at jHeight
      have lo := low.lower
      omega
    omega
  let bEnd := head d.orientation (p.path.removed i)
  have bB : bEnd.val ∈ B := by
    change (head d.orientation (p.path.removed i)).val ∈ B
    rw [p.sameRemoved]
    exact (d.route.port i).2.1
  have rise : MainLayerArc P d.orientation r h J.aOut.other bEnd := by
    refine ⟨p.path.removed i,?_,jOut.symm,rfl⟩
    change 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i)
    rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
    exact (d.route.port i).2.2
  have fan' : Fan P r J.aOut.other v := by rw [jOut]; exact fan
  obtain ⟨_,jFlat⟩ := J.integer_terminal_fan_drop JH bc jh fan' reg bB rise
  have neq {a : Face G} (aC : a.val ∈ C) (ah : height P r (corner a) = 6*h)
      (K : CStarFrame P r a A B) (ret : s K.bDrop.other = true) : a ≠ j := by
    intro same
    subst a
    have KH := K.integer_heights part ac bc cc qa qb qc ra sq none
    have out (V : CStarFrame P r j A B) : MainLayerArc P d.orientation r h j V.aOut.other := by
      have vh := V.integer_heights part ac bc cc qa qb qc ra sq none
      obtain ⟨_,⟨et,eh⟩⟩ := V.oriented_ports part jC d.cyclic
      exact ⟨V.aOut.edge,main_layer_of_selected P r vh.aOutSelected (by rw [V.aOut.sidesEq]; simp) jh,et,eh⟩
    have eq := (out K).head_unique d.compatible (C_regular_330 P r part ac bc cc qa qb qc ra sq jC)
      jh (out J)
    have other : MainLayerArc P d.orientation r h K.aOut.other bEnd := by rw [eq]; exact rise
    have sameFan : Fan P r K.aOut.other v := by rw [eq]; exact fan'
    obtain ⟨otherB,_⟩ := K.integer_terminal_fan_drop KH bc jh sameFan (eq.symm ▸ reg) bB other
    exact Bool.false_ne_true (((congrArg s otherB).trans (show s bEnd = false from outH)).symm.trans ret)
  have qa' := neq qC qh F qDrop
  have za' := neq zC zh G' zDrop
  obtain ⟨u,w,arms⟩ := square_root_two_fans P r sq i.val
  have chosen {a : Face G} (K : CStarFrame P r a A B)
      (ah : height P r (corner a) = 6*h) (drop : height P r (corner K.bDrop.other) = height P r (corner a)) :
      Arm P r u i.val K.aDrop.other K.rim.z ∨ Arm P r w i.val K.aDrop.other K.rim.z := by
    have H := K.integer_heights part ac bc cc qa qb qc ra sq none
    exact (arms _ _ (K.integer_flat_drop_fan H ah drop).1 (K.integer_flat_drop_fan H ah drop).2)
  have same {a b : Face G} (aC : a.val ∈ C) (bC' : b.val ∈ C)
      (K : CStarFrame P r a A B) (L : CStarFrame P r b A B) {base : Fin n}
      (ka : Arm P r base i.val K.aDrop.other K.rim.z) (la : Arm P r base i.val L.aDrop.other L.rim.z) :
      a = b := by
    have equals := (ka.deterministic P r la).2
    exact Subtype.ext (common_vertex_unique (cover_separates cc) aC bC'
      (touch_ends K.rim.uz).2 (equals.symm ▸ (touch_ends L.rim.uz).2))
  rcases chosen F qh qFlat with qArm|qArm <;> rcases chosen G' zh zFlat with zArm|zArm
  · exact same qC zC F G' qArm zArm
  · exact (chosen J jh jFlat).elim (fun arm => (qa' (same qC jC F J qArm arm)).elim)
      (fun arm => (za' (same zC jC G' J zArm arm)).elim)
  · exact (chosen J jh jFlat).elim (fun arm => (za' (same zC jC G' J zArm arm)).elim)
      (fun arm => (qa' (same qC jC F J qArm arm)).elim)
  · exact same qC zC F G' qArm zArm

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_ordinary_upper_charge
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_ordinary_C_pair

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_retained_flat_C_unique
