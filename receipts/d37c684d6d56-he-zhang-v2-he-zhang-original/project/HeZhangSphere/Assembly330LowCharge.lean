import HeZhangSphere.Takeover330IntegerLow
import HeZhangSphere.Branch330MainPathCLinks
import HeZhangSphere.Branch330IntegerLargeCapCStar

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude
open private strict_of_triangle from HeZhangSphere.Branch330MainPathCCharge
open private corner_zero from HeZhangSphere.Branch330Fraction

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- A retained terminal C corner reaches the omitted B end of the opened
layer through its dropping side, if that side has cutoff height. -/
theorem CStarFrame.integer_terminal_B_omitted {g b : Face G} {Q : Bipartition G}
    (F : CStarFrame P r g A B) (H : IntegerCStarHeights F)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (ra : r.val ∈ A)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ} (gh : height P r (corner g) = 6*h)
    (regular : arity P r F.aOut.other = 1) (last : MainLayerArc P Q r h F.aOut.other b)
    {s : Face G → Bool} (below : ∀ q, height P r (corner q) < 6*h → s q = false)
    (bOff : s b = false) : s F.bDrop.other = false := by
  rcases H.bDrop with flat|low
  · have route : MainLayerArc P Q r h F.aOut.other F.bDrop.other :=
      main_AB_arc_of_low_white P Q r part ac bc cc ra step F.aOutA F.bDropB
        F.aOut.xOther F.bDrop.yOther F.rim.vWhite (H.aOut.trans gh) (flat.trans gh)
        (H.aOut.symm ▸ F.rim.vLow)
    rw [route.head_unique orient regular (H.aOut.trans gh) last]
    exact bOff
  · exact below _ (by omega)

/-- A B face on a retained suffix supplies the C corner immediately
before the removed A-to-B port. The charge of that C corner is negative
exactly when one of its rising neighbors is retained. -/
theorem PureIntegerCapped.terminal_C_charge_formula {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (below : ∀ q, height P r (corner q) < 6*(i.val+1) → s q = false)
    (retainsB : ∃ b : Face G, height P r (corner b) = 6*(i.val+1) ∧ b.val ∈ B ∧ s b = true) :
    ∃ (g : Face G) (F : CStarFrame P r g A B), g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true ∧ s F.bIn.other = true ∧
      F.aOut.other = tail d.orientation (p.path.removed i) ∧
      faceHighCharge P s g.val =
        (1-shoreMark s F.aRise.other)*(1-shoreMark s F.bRise.other)-1 := by
  classical
  let a := tail d.orientation (p.path.removed i)
  let b := head d.orientation (p.path.removed i)
  have aA : a.val ∈ A := by dsimp [a]; rw [p.sameRemoved]; exact (d.route.port i).1
  obtain ⟨L,lo,hi,split,negative,positive⟩ :=
    p.lower_opened_suffix part ac bc cc qa qb qc ra sq saddle none closed lower
  have only_hi {g : Face G} (gh : height P r (corner g) = 6*(i.val+1)) (gs : s g = true) : g ∈ hi := by
    have mem := (L.complete _).mpr gh
    rw [split,List.mem_append] at mem
    exact mem.resolve_left (fun off => Bool.false_ne_true ((negative _ off).symm.trans gs))
  have aL : a ∈ L.faces := List.mem_of_getLast? L.last
  have aHeight := (L.complete a).mp aL
  have aHi := only_hi aHeight outT
  have last : hi.getLast? = some a := by
    have h := L.last
    rwa [split,List.getLast?_append_of_ne_nil lo (List.ne_nil_of_mem aHi)] at h
  have first : hi.reverse.head? = some a := by simpa using last
  have reversed : hi.reverse.Chain' (fun x y => MainLayerArc P d.orientation r (i.val+1) y x) := by
    have chain := L.chain
    rw [split] at chain
    exact List.chain'_reverse.mpr (List.chain'_append.mp chain).2.1
  obtain ⟨ret,retH,retB,retS⟩ := retainsB
  have retHi : ret ∈ hi.reverse := List.mem_reverse.mpr (only_hi retH retS)
  cases shape : hi.reverse with
  | nil => simp [shape] at first
  | cons z xs =>
    simp [shape] at first
    subst z
    cases xs with
    | nil =>
      have eq : ret = a := by simpa [shape] using retHi
      exact (main_A_not_B part aA (eq ▸ retB)).elim
    | cons g ys =>
      rw [shape] at reversed
      obtain ⟨lastArc,rest⟩ := List.chain'_cons.mp reversed
      obtain ⟨e,ep,et,eh⟩ := lastArc
      have gH := positive_arc_layer P r _ ep g (et ▸ main_tail_side d.orientation e)
      have gs : s g = true := positive g (List.mem_reverse.mp (by simp [shape]))
      have seq := d.cyclic e
      rw [et,eh,main_class_A_iff.mpr aA] at seq
      have gc := (main_class_C_iff part).mp ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ seq)
      cases ys with
      | nil =>
        have eq : ret = a ∨ ret = g := by simpa [shape] using retHi
        exact eq.elim (fun q => (main_A_not_B part aA (q ▸ retB)).elim)
          (fun q => ((main_C_not_AB part gc).2 (q ▸ retB)).elim)
      | cons b' rest' =>
        obtain ⟨⟨f,fp,ft,fh⟩,_⟩ := List.chain'_cons.mp rest
        have b'S : s b' = true := positive b' (List.mem_reverse.mp (by simp [shape]))
        obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none gc
        obtain ⟨F⟩ := rim.frame part ac bc cc gc
        have H := F.integer_heights part ac bc cc qa qb qc ra sq none
        obtain ⟨⟨it,ih⟩,⟨ot,oh⟩⟩ := F.oriented_ports part gc d.cyclic
        have gIn : g ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
        have gOut : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
        have inPos := main_layer_of_selected P r H.bInSelected gIn gH
        have outPos := main_layer_of_selected P r H.aOutSelected gOut gH
        have regular := C_regular_330 P r part ac bc cc qa qb qc ra sq gc
        have ports := oriented_ports_of_regular d.compatible regular gH
        have sameIn := ports.2.unique ⟨inPos,ih⟩ ⟨fp,fh⟩
        have sameOut := ports.1.unique ⟨outPos,ot⟩ ⟨ep,et⟩
        have bin : F.bIn.other = b' := it.symm.trans ((congrArg (tail d.orientation) sameIn).trans ft)
        have aout : F.aOut.other = a := oh.symm.trans ((congrArg (head d.orientation) sameOut).trans eh)
        have as := show s F.aOut.other = true from aout.symm ▸ outT
        have bs := show s F.bIn.other = true from bin.symm ▸ b'S
        have notVacant (zero : arity P r a = 0) : False := by
          rcases (d.peaks.vacancies a).mp zero with eq|eq|eq
          · rw [eq,root_height] at aHeight; omega
          · rw [eq] at aHeight; have := d.peaks.aAbove; omega
          · rw [eq] at aHeight; have := d.peaks.bAbove; omega
        obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
        have regularA : arity P r a = 1 := by
          have notSaddle : ¬2 ≤ arity P r a := by
            intro hit
            have eq := unique a hit
            rw [eq] at aHeight
            omega
          have nz : arity P r a ≠ 0 := notVacant
          omega
        have removedPos : 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i) := by
          rw [←old_layer_agrees (d := d) lower,p.sameRemoved]
          exact (d.route.port i).2.2
        have terminal : MainLayerArc P d.orientation r (i.val+1) F.aOut.other b :=
          ⟨p.path.removed i,removedPos,aout.symm,rfl⟩
        have omitted := F.integer_terminal_B_omitted H part ac bc cc ra d.compatible d.cyclic gH
          (aout.symm ▸ regularA) terminal below outH
        exact ⟨g,F,gc,gH,gs,bs,aout,by
          rw [F.integer_charge_at_height H part s _ gH below]
          cases ar : s F.aRise.other <;> cases br : s F.bRise.other <;>
            norm_num [shoreMark,gs,bs,as,omitted,ar,br]⟩

/-- When the whole higher shore is retained, at least one of the rising
neighbors of the terminal C corner is retained. -/
theorem PureIntegerCapped.terminal_C_charge_of_retained_B {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (below : ∀ q, height P r (corner q) < 6*(i.val+1) → s q = false)
    (above : ∀ q, 6*(i.val+1) < height P r (corner q) → s q = true)
    (retainsB : ∃ b : Face G, height P r (corner b) = 6*(i.val+1) ∧ b.val ∈ B ∧ s b = true) :
    ∃ (g : Face G) (F : CStarFrame P r g A B), g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true ∧ s F.bIn.other = true ∧
      F.aOut.other = tail d.orientation (p.path.removed i) ∧ faceHighCharge P s g.val = -1 := by
  obtain ⟨g,F,gc,gh,gs,bi,ao,form⟩ := p.terminal_C_charge_formula
    part ac bc cc qa qb qc ra sq saddle none closed lower outT outH below retainsB
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  refine ⟨g,F,gc,gh,gs,bi,ao,?_⟩
  rcases H.strictRise with ar|br
  · simpa [shoreMark,above _ (by omega : 6*(i.val+1) < height P r (corner F.aRise.other))] using form
  · simpa [shoreMark,above _ (by omega : 6*(i.val+1) < height P r (corner F.bRise.other))] using form

/-- On the last incoming band when the A cap is omitted, the four rising
and level neighbors of a retained C corner above the cutoff stay on the
B shore by their actual high contacts. -/
theorem PureIntegerCapped.last_lower_upper_C_ports {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aFalse : s d.peaks.aPeak = false)
    {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C)
    (gHigh : height P r (corner t) ≤ height P r (corner g)) (gs : s g = true) :
    s F.aRise.other = true ∧ s F.bRise.other = true ∧ s F.bIn.other = true ∧ s F.aOut.other = true := by
  let D (z : Site G) := height P r (corner t) < height P r z
  obtain ⟨_,_,tTrue,_,aShore,bShore⟩ :=
    p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none closed ct cf last outT outH
  have gt : g ≠ t := by
    intro eq
    have tCol := (saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) saddle)
    have tA := (main_class_A_iff (B := B)).mp (tCol.trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part gc).1 (eq.symm ▸ tA)
  have attach {v : Fin n} {q u : Face G} (vPath : Via D (center v) (corner u))
      (vq : v ∈ q.val) (qHigh : D (corner q)) : Via D (corner q) (corner u) :=
    ⟨qHigh,(Relation.ReflTransGen.single ⟨Spoke.out vq,qHigh,vPath.1⟩).trans vPath.2⟩
  have bContact {v : Fin n} (vg : v ∈ g.val) (vh : D (center v)) :
      Via D (center v) (corner d.peaks.bPeak) := by
    rcases d.peaks.cover (center v) vh with toA|toB
    · have own : s g = s d.peaks.aPeak := by
        rcases eq_or_lt_of_le gHigh with atT|strict
        · exact (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
            closed ct cf last outT outH atT.symm gt vg).1 toA
        · exact aShore g (attach toA vg strict)
      exact (Bool.false_ne_true ((own.trans aFalse).symm.trans gs)).elim
    · exact toB
  have retained {v : Fin n} {q : Face G} (vg : v ∈ g.val) (vq : v ∈ q.val)
      (up : height P r (corner g) < height P r (center v))
      (level : height P r (corner g) ≤ height P r (corner q)) : s q = true := by
    have reach := bContact vg (lt_of_le_of_lt gHigh up)
    rcases eq_or_lt_of_le (gHigh.trans level) with eq|qHigh
    · by_cases qt : q = t
      · exact qt.symm ▸ tTrue
      · exact (p.last_lower_saddle_band_shores part ac bc cc qa qb qc ra sq saddle none
          closed ct cf last outT outH eq.symm qt vq).2 reach
    · exact bShore q (attach reach vq qHigh)
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  obtain ⟨wg,_,wh⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨xg,_,xh⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨yg,_,yh⟩ := (high_mem P r).mp F.rim.yUp
  exact ⟨retained wg F.aRise.xOther wh (H.aRise.elim (fun h => h.ge) (fun h => by omega)),
    retained wg F.bRise.yOther wh (H.bRise.elim (fun h => h.ge) (fun h => by omega)),
    retained xg F.bIn.xOther xh H.bIn.ge,retained yg F.aOut.yOther yh H.aOut.ge⟩

/-- Each retained C corner at or above the saddle has nonpositive charge
when the actual A cap is omitted. -/
theorem PureIntegerCapped.last_lower_high_C_nonpositive {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aFalse : s d.peaks.aPeak = false)
    {g : Face G} (gc : g.val ∈ C) (gHigh : height P r (corner t) ≤ height P r (corner g))
    (gs : s g = true) : faceHighCharge P s g.val ≤ 0 := by
  obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none gc
  obtain ⟨F⟩ := rim.frame part ac bc cc gc
  obtain ⟨ar,br,bi,ao⟩ := p.last_lower_upper_C_ports part ac bc cc qa qb qc ra sq saddle none
    closed ct cf last outT outH aFalse F gc gHigh gs
  rw [F.charge_formula part]
  cases ad : s F.aDrop.other <;> cases bd : s F.bDrop.other <;>
    norm_num [shoreMark,gs,ar,br,bi,ao,ad,bd]

private theorem unique_color_two_in_short_reverse {X : Type*} (color : X → ZMod 3)
    {l : List X} {a : X} (first : l.head? = some a) (colA : color a = 0) (short : l.length ≤ 4)
    (chain : l.Chain' (fun x y => color x = color y+1))
    {g q : X} (gm : g ∈ l) (qm : q ∈ l) (gc : color g = 2) (qc : color q = 2) : g = q := by
  have col_at (k : ℕ) (hk : k < l.length) : color l[k] + (k : ZMod 3) = 0 := by
    induction k with
    | zero =>
      have eq := first
      rw [List.head?_eq_getElem?,getElem?_pos l 0 hk] at eq
      simp [Option.some.inj eq,colA]
    | succ k prior =>
      have step := List.chain'_iff_get.mp chain k (by omega : k < l.length-1)
      change color l[k] = color l[k+1]+1 at step
      have prev := prior (by omega)
      rw [step] at prev
      push_cast
      simpa only [add_assoc,add_comm (1 : ZMod 3)] using prev
  have index (k : ℕ) (hk : k < l.length) (eq : color l[k] = 2) : k = 1 := by
    have col := col_at k hk
    rw [eq] at col
    have small : k < 4 := by omega
    interval_cases k <;> revert col <;> decide
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp gm
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp qm
  have hk1 := index k hk gc
  have hj1 := index j hj qc
  subst k
  subst j
  rfl

/-- The first-layer exception has just one retained C corner. The
argument uses cyclic color order and the inherited suffix length bound. -/
theorem PureIntegerLowCut.first_unique_retained_C {d : PureIntegerRoute P r t A B}
    {p : PureIntegerCapped d} {s : Face G → Bool} {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (part : (A ++ B ++ C).Perm G.faces) (first : i.val = 0)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    {g q : Face G} (gc : g.val ∈ C) (qc : q.val ∈ C)
    (gh : height P r (corner g) = 6*(i.val+1)) (qh : height P r (corner q) = 6*(i.val+1))
    (gs : s g = true) (qs : s q = true) : g = q := by
  obtain ⟨L,lo,hi,split,neg,_,len⟩ := low.opened
  let a := tail d.orientation (p.path.removed i)
  have aA : a.val ∈ A := by dsimp [a]; rw [p.sameRemoved]; exact (d.route.port i).1
  have inHi {f : Face G} (fm : f ∈ L.faces) (fs : s f = true) : f ∈ hi := by
    rw [split,List.mem_append] at fm
    exact fm.resolve_left (fun hit => Bool.false_ne_true ((neg _ hit).symm.trans fs))
  have aHi : a ∈ hi := inHi (List.mem_of_getLast? L.last) outT
  have last : hi.getLast? = some a := by
    have h := L.last
    rwa [split,List.getLast?_append_of_ne_nil lo (List.ne_nil_of_mem aHi)] at h
  have starts : hi.reverse.head? = some a := by simpa using last
  have chain := L.chain
  rw [split] at chain
  have rev : hi.reverse.Chain' (fun x y => MainLayerArc P d.orientation r (i.val+1) y x) :=
    List.chain'_reverse.mpr (List.chain'_append.mp chain).2.1
  have colorChain : hi.reverse.Chain' (fun x y => classColor A B x = classColor A B y+1) := by
    apply rev.imp
    rintro x y ⟨e,_,he,hh⟩
    simpa only [he,hh] using d.cyclic e
  apply unique_color_two_in_short_reverse (classColor A B) starts (main_class_A_iff.mpr aA)
    (by simpa using (len first).2) colorChain
    (List.mem_reverse.mpr (inHi ((L.complete g).mpr gh) gs))
    (List.mem_reverse.mpr (inHi ((L.complete q).mpr qh) qs))
    ((main_class_C_iff part).mpr gc) ((main_class_C_iff part).mpr qc)

/-- A balanced first-layer omission with the A cap outside must omit
both rising neighbors of its unique terminal C corner. -/
theorem PureIntegerCapped.first_last_terminal_omits_both_rises {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i) (first : i.val = 0)
    (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aFalse : s d.peaks.aPeak = false) (zero : charge P s true = 0) :
    ∃ (g : Face G) (F : CStarFrame P r g A B), g.val ∈ C ∧ height P r (corner g) = 6*(i.val+1) ∧
      s g = true ∧ F.aOut.other = tail d.orientation (p.path.removed i) ∧
      s F.aRise.other = false ∧ s F.bRise.other = false := by
  classical
  obtain ⟨g,F,gc,gh,gs,_,aout,formula⟩ := p.terminal_C_charge_formula
    part ac bc cc qa qb qc ra sq saddle none closed low.lower outT outH low.below low.keepsB
  have terminal_bound : faceHighCharge P s g.val ≤ 0 := by
    rw [formula]
    cases ar : s F.aRise.other <;> cases br : s F.bRise.other <;> norm_num [shoreMark,ar,br]
  have all_bound (q : Face G) (qC : q.val ∈ C) : faceHighCharge P s q.val ≤ 0 := by
    cases side : s q
    · rw [no_charge_on_false side]
    · have qMod := height_mod P r (corner q)
      simp [phase] at qMod
      have notBelow : ¬height P r (corner q) < 6*(i.val+1) := by
        intro h
        exact Bool.false_ne_true ((low.below q h).symm.trans side)
      by_cases level : height P r (corner q) = 6*(i.val+1)
      · have eq := low.first_unique_retained_C part first outT qC gc level gh side gs
        exact eq.symm ▸ terminal_bound
      · exact p.last_lower_high_C_nonpositive part ac bc cc qa qb qc ra sq saddle none
          closed ct cf last outT outH aFalse qC (by omega) side
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have nn (l : List (Fin n)) (lm : l ∈ C.toFinset) : 0 ≤ -faceHighCharge P s l := by
    have c := List.mem_toFinset.mp lm
    let q : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [c]))⟩
    exact neg_nonneg.mpr (all_bound q c)
  have sum : ∑ l ∈ C.toFinset, -faceHighCharge P s l = 0 := by
    rw [Finset.sum_neg_distrib,List.sum_toFinset _ cnd,←high_charge_by_class P s cc,zero,neg_zero]
  have point := neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp sum _ (List.mem_toFinset.mpr gc))
  rw [formula] at point
  refine ⟨g,F,gc,gh,gs,aout,?_⟩
  cases ar : s F.aRise.other <;> cases br : s F.bRise.other <;> norm_num [shoreMark,ar,br] at point ⊢

/-- The two dropped neighbors and either omitted rising neighbor block
all three white positions of a C rim. -/
theorem CStarFrame.no_strict_white_of_omitted_ports {g : Face G} (F : CStarFrame P r g A B)
    {s : Face G → Bool} (rise : s F.aRise.other = false ∨ s F.bRise.other = false)
    (dropA : s F.aDrop.other = false) (dropB : s F.bDrop.other = false)
    {v : Fin n} (vg : v ∈ g.val) (white : P.part v = true) : ¬Strict s true v := by
  intro strict
  obtain ⟨_,wWhite,_⟩ := (high_mem P r).mp F.rim.wUp
  obtain ⟨_,xBlack,_⟩ := (high_mem P r).mp F.rim.xUp
  obtain ⟨_,yBlack,_⟩ := (high_mem P r).mp F.rim.yUp
  have positions : v = F.rim.w ∨ v = F.rim.u ∨ v = F.rim.v := by
    have mem := F.rim.face.mem_iff.mpr vg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · simp [xBlack] at white
    · exact .inr (.inl rfl)
    · simp [F.rim.zBlack] at white
    · exact .inr (.inr rfl)
    · simp [yBlack] at white
  rcases positions with rfl|rfl|rfl
  · exact rise.elim (fun no => Bool.false_ne_true (no.symm.trans (strict _ F.aRise.xOther)))
      (fun no => Bool.false_ne_true (no.symm.trans (strict _ F.bRise.yOther)))
  · exact Bool.false_ne_true (dropA.symm.trans (strict _ F.aDrop.xOther))
  · exact Bool.false_ne_true (dropB.symm.trans (strict _ F.bDrop.yOther))

/-- At the first-layer exception, a strict white vertex cannot meet a
cutoff C face. Thus any cutoff white matched to the upper B component
has its C face in the B cap. -/
theorem PureIntegerCapped.first_last_no_strict_white_at_C {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i) (first : i.val = 0)
    (last : 6*(i.val+2) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (aFalse : s d.peaks.aPeak = false) (zero : charge P s true = 0)
    {q : Face G} (qc' : q.val ∈ C) (qh : height P r (corner q) = 6*(i.val+1))
    {v : Fin n} (vq : v ∈ q.val) (white : P.part v = true) : ¬Strict s true v := by
  intro strict
  obtain ⟨g,F,gc,gh,gs,aout,ar,br⟩ := p.first_last_terminal_omits_both_rises
    part ac bc cc qa qb qc ra sq saddle none closed ct cf low first last outT outH aFalse zero
  have same := low.first_unique_retained_C part first outT qc' gc qh gh (strict q vq) gs
  subst q
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  have dropA := low.below F.aDrop.other (by have := H.aDrop; omega)
  have removedPos : 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i) := by
    rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
    exact (d.route.port i).2.2
  have terminal : MainLayerArc P d.orientation r (i.val+1) F.aOut.other (head d.orientation (p.path.removed i)) :=
    ⟨p.path.removed i,removedPos,aout.symm,rfl⟩
  have reg : arity P r F.aOut.other = 1 := by
    have lev := H.aOut.trans gh
    have lower := low.lower
    have aTall := d.peaks.aAbove
    have bTall := d.peaks.bAbove
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nz : arity P r F.aOut.other ≠ 0 := by
      intro z
      rcases (d.peaks.vacancies F.aOut.other).mp z with root|aPeak|bPeak
      · rw [root,root_height] at lev; omega
      · rw [aPeak] at lev; omega
      · rw [bPeak] at lev; omega
    have small : ¬2 ≤ arity P r F.aOut.other := by
      intro h
      rw [unique F.aOut.other h] at lev
      omega
    omega
  have dropB := F.integer_terminal_B_omitted H part ac bc cc ra d.compatible d.cyclic gh
    reg terminal low.below outH
  exact F.no_strict_white_of_omitted_ports (.inl ar) dropA dropB vq white strict

/-- Two low white ports of one C star cannot both match upward in the
first-layer exception. Their common black vertex would need a strict
mate at a cutoff C face, which the terminal C calculation forbids. -/
theorem CStarFrame.no_two_upper_mates_at_first_C {g : Face G} (F : CStarFrame P r g A B)
    (H : IntegerCStarHeights F) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : ∀ v, ¬Critical P r (center v))
    (gH : height P r (corner g) = 12) (bH : height P r (corner F.bDrop.other) = 6)
    {s : Face G → Bool} (M : Perfect G) (preserve : ∀ v, Strict s true v → Strict s true (M.mate v))
    (noWhite : ∀ (q : Face G), q.val ∈ C → height P r (corner q) = 6 →
      ∀ v ∈ q.val, P.part v = true → ¬Strict s true v)
    (up : Strict s true F.rim.u) (vp : Strict s true F.rim.v)
    (um : 12 < height P r (center (M.mate F.rim.u)))
    (vm : 12 < height P r (center (M.mate F.rim.v))) : False := by
  let z := F.rim.z
  let v := M.mate z
  let a := F.aDrop.other
  let b := F.bDrop.other
  have za : z ∈ a.val := F.aDrop.yOther
  have zb : z ∈ b.val := F.bDrop.xOther
  have zg : z ∈ g.val := (touch_ends F.rim.uz).2
  have zb' : P.part z = false := F.rim.zBlack
  have aH : height P r (corner a) = 6 := by
    change height P r (corner F.aDrop.other) = 6
    have := H.aDrop
    omega
  have ab : a ≠ b := fun eq => main_A_not_B part (show a.val ∈ A from F.aDropA)
    (eq.symm ▸ (show b.val ∈ B from F.bDropB))
  have strict : Strict s true z := (strict_of_triangle zg za zb F.aDrop.ne.symm F.bDrop.ne.symm ab s).mpr
    ⟨up g (touch_ends F.rim.uz).1,up a F.aDrop.xOther,vp b F.bDrop.yOther⟩
  have vz := preserve z strict
  have adj := M.adjacent z
  have white : P.part v = true := by
    change P.part (M.mate z) = true
    rw [P.cross _ _ adj,zb']
    rfl
  have zH : height P r (center z) < 12 := by simpa only [z,gH] using F.rim.zLow
  have vu : v ≠ F.rim.u := by
    intro eq
    have same : M.mate F.rim.u = z := by simpa [v,M.invol] using congrArg M.mate eq.symm
    rw [same] at um
    omega
  have vv : v ≠ F.rim.v := by
    intro eq
    have same : M.mate F.rim.v = z := by simpa [v,M.invol] using congrArg M.mate eq.symm
    rw [same] at vm
    omega
  have uv : F.rim.u ≠ F.rim.v := by
    have nd := F.rim.face.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp g.property)).1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
    tauto
  have offG : v ∉ g.val := by
    intro vg
    have touch := Disk.facial_induced adj zg vg
    exact (Disk.two_rim_options F.rim.uz.symm F.rim.zv uv touch).elim vu vv
  have va := other_corners_shared adj zg offG za F.aDrop.ne
  have vb := other_corners_shared adj zg offG zb F.bDrop.ne
  have vNotHigh : ¬height P r (corner a) < height P r (center v) := fun h =>
    (AB_no_equal_high_of_no_fractional P r part ac bc cc qa qb qc ra sq none
      F.aDropA F.bDropB va vb white h) (aH.trans bH.symm)
  have vLe : height P r (center v) ≤ 6 := aH ▸ le_of_not_gt vNotHigh
  have vMod := height_mod P r (center v)
  simp [phase,white] at vMod
  have vh : height P r (center v) = 4 := by omega
  obtain ⟨l,lC,vl⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange v))
  let c : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lC]))⟩
  have cr : c ≠ r := fun e => (main_C_not_AB part lC).1 (e.symm ▸ ra)
  have cNonzero : height P r (corner c) ≠ 0 := fun h => cr (corner_zero P r h)
  have rad := height_of_radius P r (show v ∈ c.val from vl)
  simp [phase,white,vh] at rad
  exact noWhite c lC (by omega) v vl white vz

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_terminal_B_omitted
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.terminal_C_charge_formula
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.terminal_C_charge_of_retained_B
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_upper_C_ports
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_high_C_nonpositive
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerLowCut.first_unique_retained_C
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.first_last_terminal_omits_both_rises
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.no_strict_white_of_omitted_ports
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.first_last_no_strict_white_at_C
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.no_two_upper_mates_at_first_C
