import HeZhangSphere.Takeover330CompleteSaddleZero
import HeZhangSphere.Split330IntegerHighMass

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private crosses_iff section_straddles from HeZhangSphere.Split330IntegerHighPorts
open private height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- The whole strict B shore is already retained. Only C stars one
layer above the saddle can depend on the cropped cutoff. -/
theorem CStarFrame.saddle_upper_B_charge_formula {g : Face G}
    (F : CStarFrame P r g A B) (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} {h : ℕ} (atSaddle : 6*h = height P r (corner t))
    (gc : g.val ∈ C)
    (gB : Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak))
    (kept : ∀ q, Via (fun z => height P r (corner t) < height P r z)
      (corner q) (corner peaks.bPeak) → s q = true) :
    faceSaddleBCharge P r t peaks.bPeak s g.val =
      if height P r (corner g) = 6*(h+1) then
        -((1 - shoreMark s F.aDrop.other)*(1 - shoreMark s F.bDrop.other))
      else 0 := by
  let D (z : Site G) := height P r (corner t) < height P r z
  have eq : faceSaddleBCharge P r t peaks.bPeak s g.val = faceHighCharge P s g.val := by
    unfold faceSaddleBCharge faceHighCharge
    congr 1
    apply List.map_congr_left
    intro v vg
    exact if_pos (peaks.rim_in_B_component P r gB vg)
  have near {v : Fin n} {q : Face G} (vg : v ∈ g.val) (vq : v ∈ q.val)
      (hi : D (corner q)) : shoreMark s q = 1 := by
    have vB := peaks.rim_in_B_component P r gB vg
    have qB : Via D (corner q) (corner peaks.bPeak) :=
      ⟨hi,(Relation.ReflTransGen.single ⟨Spoke.out vq,hi,vB.1⟩).trans vB.2⟩
    simp [shoreMark,kept q qB]
  have high : D (corner g) := gB.1
  obtain ⟨H,bd⟩ := F.integer_upper_heights peaks part ac bc cc qa qb qc ra sq none saddle gc gB
  have wg := ((high_mem P r).mp F.rim.wUp).1
  have xg := ((high_mem P r).mp F.rim.xUp).1
  have yg := ((high_mem P r).mp F.rim.yUp).1
  have zg := (touch_ends F.rim.uz).2
  have ar := near wg F.aRise.xOther (by unfold D at *; rcases H.aRise with a|a <;> omega)
  have br := near wg F.bRise.yOther (by unfold D at *; have := H.bRise; omega)
  have bi := near xg F.bIn.xOther (by unfold D at *; have := H.bIn; omega)
  have ao := near yg F.aOut.yOther (by unfold D at *; have := H.aOut; omega)
  have gs : shoreMark s g = 1 := by simp [shoreMark,kept g gB]
  rw [eq,F.charge_formula part,ar,br,bi,ao,gs]
  by_cases next : height P r (corner g) = 6*(h+1)
  · rw [if_pos next]
    ring
  · have mod := height_mod P r (corner g)
    simp [phase] at mod
    have hi : 6*(h+1) < height P r (corner g) := by unfold D at high; omega
    have ad := near zg F.aDrop.yOther (by unfold D; have := H.aDrop; omega)
    have bd' := near zg F.bDrop.xOther (by unfold D; omega)
    norm_num [ad,bd',next]

/-- In the strict B reference shore every supported C star at the
first higher layer has charge minus one, and all other C stars have
charge zero. -/
theorem CStarFrame.saddle_reference_B_charge_formula {g : Face G}
    (F : CStarFrame P r g A B) (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {h : ℕ} (atSaddle : 6*h = height P r (corner t)) (gc : g.val ∈ C) :
    faceHighCharge P (peaks.strict_B_shore P r h) g.val =
      if height P r (corner g) = 6*(h+1) ∧
          Via (fun z => height P r (corner t) < height P r z) (corner g) (corner peaks.bPeak)
      then -1 else 0 := by
  let s := peaks.strict_B_shore P r h
  let D (z : Site G) := height P r (corner t) < height P r z
  change faceHighCharge P s g.val = _
  cases sg : s g
  · have off {v : Fin n} (vg : v ∈ g.val) : ¬ Strict s true v := fun pure =>
      Bool.false_ne_true (sg.symm.trans (pure g vg))
    have zero : faceHighCharge P s g.val = 0 := by
      unfold faceHighCharge
      exact List.sum_eq_zero (fun z hz => by
        obtain ⟨v,vg,rfl⟩ := List.mem_map.mp hz
        simp [highChargeAt,off vg])
    have absent : ¬(height P r (corner g) = 6*(h+1) ∧ Via D (corner g) (corner peaks.bPeak)) := by
      intro ⟨gh,gB⟩
      have gi : 6*h < height P r (corner g) := by omega
      exact Bool.false_ne_true (sg.symm.trans ((peaks.strict_B_shore_iff P r).mpr ⟨gi,gB⟩))
    rw [zero]
    exact (if_neg absent).symm
  · obtain ⟨hi,gB⟩ := (peaks.strict_B_shore_iff P r).mp sg
    have eq : faceSaddleBCharge P r t peaks.bPeak s g.val = faceHighCharge P s g.val := by
      unfold faceSaddleBCharge faceHighCharge
      congr 1
      apply List.map_congr_left
      intro v vg
      exact if_pos (peaks.rim_in_B_component P r gB vg)
    have kept (q : Face G) (path : Via D (corner q) (corner peaks.bPeak)) : s q = true := by
      have hi := path.1
      unfold D at hi
      exact (peaks.strict_B_shore_iff P r).mpr ⟨atSaddle.symm ▸ hi,path⟩
    rw [←eq,F.saddle_upper_B_charge_formula peaks part ac bc cc qa qb qc ra sq
      saddle none atSaddle gc gB kept]
    by_cases next : height P r (corner g) = 6*(h+1)
    · obtain ⟨H,bd⟩ := F.integer_upper_heights peaks part ac bc cc qa qb qc ra sq none saddle gc gB
      have low (q : Face G) (qh : height P r (corner q) = 6*h) : s q = false :=
        Bool.eq_false_iff.mpr (fun yes => (Nat.not_lt_of_ge qh.le) ((peaks.strict_B_shore_iff P r).mp yes).1)
      have adOff := low F.aDrop.other (by have := H.aDrop; omega)
      have bdOff := low F.bDrop.other (by omega)
      simp [next,gB,shoreMark,adOff,bdOff,D]
    · simp [next]

set_option maxHeartbeats 1900000 in
/-- A nonterminal saddle cutoff without a full ear matched into B is
impossible. Zero B charge would require two first-higher C stars to
use the same actual removed port. -/
theorem PureIntegerCapped.no_nonterminal_saddle_cut_without_B_ear
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (beforeEnd : i.val < d.top)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    (noEar : ∀ v, FullEar P r (i.val+1) v → Strict s true v →
      ¬Via (fun z => height P r (corner t) < height P r z)
        (center (M.mate v)) (corner d.peaks.bPeak)) :
    False := by
  classical
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  let Q := d.orientation
  let reference := d.peaks.strict_B_shore P r h
  have kept := (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH).2
  have zero := p.saddle_B_C_zero_of_no_B_ear part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH M paired noEar
  have peak : 6*(h+2) ≤ height P r (corner d.peaks.bPeak) := by
    rw [d.peak_height]
    unfold h
    omega
  have refNegative := d.peaks.strict_B_shore_charge_le_neg_two P r part ac bc cc qa qb qc ra sq
    none saddle atSaddle.ge peak
  have entry (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) entry closed outT outH
  have location {g : Face G} (F : CStarFrame P r g A B) (gc : g.val ∈ C)
      (lev : height P r (corner g) = 6*(h+1)) (gB : Via D (corner g) (corner d.peaks.bPeak)) :
      atVertex F.rim.z (p.path.removed i) := by
    obtain ⟨H,bd⟩ := F.integer_upper_heights d.peaks part ac bc cc qa qb qc ra sq none saddle gc gB
    have aLev : height P r (corner F.aDrop.other) = 6*h := by have := H.aDrop; omega
    have bLev : height P r (corner F.bDrop.other) = 6*h := by omega
    have zB := d.peaks.rim_in_B_component P r gB (touch_ends F.rim.uz).2
    have bOff : s F.bDrop.other = false := by
      cases bs : s F.bDrop.other
      · rfl
      obtain ⟨c,cC,_,_,bad⟩ := p.saddle_kept_B_yields_negative_C part ac bc cc qa qb qc ra sq
        saddle none closed ct cf atSaddle outT outH F.bDropB (bLev.trans atSaddle)
        bs F.bDrop.xOther zB
      rw [zero _ cC] at bad
      norm_num at bad
    have form := F.saddle_upper_B_charge_formula d.peaks part ac bc cc qa qb qc ra sq saddle none
      atSaddle gc gB kept
    have aOn : s F.aDrop.other = true := by
      rw [zero _ gc,if_pos lev] at form
      cases eq : s F.aDrop.other <;> simp [shoreMark,eq,bOff] at form ⊢
    obtain ⟨e,ze,ep,et,eh⟩ := F.integer_lower_ab_port part ac bc cc qa qb qc ra sq none d.cyclic
      lev aLev bLev
    have bSide : F.bDrop.other ∈ sides e := by rw [main_sides Q,eh]; simp
    have bNe : F.bDrop.other ≠ t := by
      have tA := main_class_A_iff.mp ((saddle_root_color P r (classColor A B)
        (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
      intro eq
      exact main_A_not_B part tA (eq ▸ F.bDropB)
    have fixed (v : Fin n) (vb : v ∈ F.bDrop.other.val) : d.f v = initial P r v := by
      by_cases lo : level P r v < h
      · exact d.fixed v (by unfold h at lo; omega)
      have hi : D (center v) := by
        change height P r (corner t) < _
        rw [←atSaddle]
        exact (height_level_high_iff P r h v).mpr (Nat.le_of_not_gt lo)
      have vB := (d.peaks.cover _ hi).resolve_left
        (fun a => d.peaks.high_rim_not_split P r bNe vb F.bDrop.xOther a zB)
      exact d.peaks.inward_fixed_on_B_component P r part ac bc cc qa qb qc ra sq saddle none
        d.uses d.fixed vB
    have positive : 0 < load P (integerSection d.f h) e := by
      rwa [integer_section_unchanged P r fixed bSide]
    have cross : BondEdge s e := (crosses_iff (Q := Q) e).mpr (by simp [Q,et,eh,aOn,bOff])
    have eq := ((ports e).mp ⟨cross,integer_section_retains P d.binary positive⟩).resolve_right
      (fun eq => Bool.false_ne_true (bt.symm.trans (eq ▸ (et.symm ▸ aOn))))
    exact eq ▸ ze
  let S := C.toFinset
  let exceptional (l : List (Fin n)) := ∃ g : Face G, g.val = l ∧
    height P r (corner g) = 6*(h+1) ∧ Via D (corner g) (corner d.peaks.bPeak)
  let special := S.filter exceptional
  have atMost : special.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l ls m ms
    obtain ⟨lc,g,rfl,gl,gB⟩ := Finset.mem_filter.mp ls
    obtain ⟨mc,q,rfl,ql,qB⟩ := Finset.mem_filter.mp ms
    have gc := List.mem_toFinset.mp lc
    have qc' := List.mem_toFinset.mp mc
    obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none gc
    obtain ⟨rim'⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none qc'
    obtain ⟨F⟩ := rim.frame part ac bc cc gc
    obtain ⟨F'⟩ := rim'.frame part ac bc cc qc'
    have z := location F gc gl gB
    have z' := location F' qc' ql qB
    have flip : P.part (dst G (p.path.removed i)) = !P.part (src G (p.path.removed i)) :=
      P.cross _ _ (adjacent G (p.path.removed i).val)
    have eq : F.rim.z = F'.rim.z := by
      rcases z with z|z <;> rcases z' with z'|z'
      · exact z.symm.trans z'
      · simp [z,z',F.rim.zBlack,F'.rim.zBlack] at flip
      · simp [z,z',F.rim.zBlack,F'.rim.zBlack] at flip
      · exact z.symm.trans z'
    exact common_vertex_unique (cover_separates cc) gc qc' (touch_ends F.rim.uz).2
      (eq.symm ▸ (touch_ends F'.rim.uz).2)
  have formula (l : List (Fin n)) (lc : l ∈ S) :
      faceHighCharge P reference l = if l ∈ special then -1 else 0 := by
    have lc' := List.mem_toFinset.mp lc
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc']))⟩
    obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show g.val ∈ C from lc')
    obtain ⟨F⟩ := rim.frame part ac bc cc lc'
    have iff : l ∈ special ↔ height P r (corner g) = 6*(h+1) ∧ Via D (corner g) (corner d.peaks.bPeak) := by
      constructor
      · rintro m
        obtain ⟨_,a,eq,ah,aB⟩ := Finset.mem_filter.mp m
        have same : a = g := Subtype.ext eq
        exact same ▸ And.intro ah aB
      · exact fun m => Finset.mem_filter.mpr ⟨lc,g,rfl,m⟩
    have formula := F.saddle_reference_B_charge_formula d.peaks part ac bc cc qa qb qc ra sq saddle
      none atSaddle lc'
    simpa only [iff] using formula
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have total : charge P reference true = -(special.card : ℤ) := by
    rw [high_charge_by_class P reference cc,←List.sum_toFinset _ cnd]
    change (∑ l ∈ S, faceHighCharge P reference l) = _
    rw [Finset.sum_congr rfl formula,←Finset.sum_filter]
    have filter : S.filter (fun l => l ∈ special) = special := by
      ext l
      exact ⟨fun m => (Finset.mem_filter.mp m).2,
        fun m => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,m⟩⟩
    rw [filter,Finset.sum_const,nsmul_eq_mul]
    ring
  change charge P reference true ≤ -2 at refNegative
  rw [total] at refNegative
  omega

/-- A saddle-level missed cut matches an old full ear into the B component. -/
theorem PureIntegerCapped.saddle_cut_has_B_matched_ear
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    ∃ v, FullEar P r (i.val+1) v ∧ Strict s true v ∧
      Via (fun z => height P r (corner t) < height P r z)
        (center (M.mate v)) (corner d.peaks.bPeak) := by
  classical
  by_contra! no
  by_cases beforeEnd : i.val < d.top
  · exact p.no_nonterminal_saddle_cut_without_B_ear part ac bc cc qa qb qc ra sq saddle none
      closed ct cf atSaddle beforeEnd outT outH M paired no
  have last : i = Fin.last d.top := Fin.ext (by have := i.isLt; simp; omega)
  subst i
  exact p.no_terminal_saddle_cut_without_B_ear part ac bc cc qa qb qc ra sq saddle none
    closed ct cf (by simpa using atSaddle) outT outH M paired (by simpa using no)

set_option maxHeartbeats 900000 in
/-- In every matched saddle cutoff the two first moved A centroids
are strictly retained and the actual matching pairs them together. -/
theorem PureIntegerCapped.saddle_first_move_is_matched
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (tailSaddle : tail d.orientation (p.path.removed i) = t)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v))
    {g : Face G} {b w : Fin n} (mv : Inward P r t g b w)
    (first : ∀ v, level P r v = height P r (corner t)/6 →
      d.f v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0)) :
    Strict s true b ∧ Strict s true w ∧ M.mate b = w := by
  classical
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  obtain ⟨v,vEar,vS,vMate⟩ := p.saddle_cut_has_B_matched_ear part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH M paired
  obtain ⟨x,y,xy,wx,wy,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨u,uEar,uOff⟩ := p.saddle_port_exposes_ear sq xy wx wy atSaddle tailSaddle outH
  have vu : v ≠ u := fun eq => uOff (eq ▸ vS)
  have exactEars : fullEars P r h = {v,u} := by
    have sub : ({v,u} : Finset (Fin n)) ⊆ fullEars P r h := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (mem_fullEars P r).mpr vEar
      · exact (mem_fullEars P r).mpr uEar
    refine (Finset.eq_of_subset_of_card_le sub ?_).symm
    have two := fullEars_card_le_two P r sq (h := h) (by unfold h; omega)
    simpa [vu] using two
  have onRim {z : Fin n} (tz : Touch t.val b z) : z = v ∨ z = u := by
    have zW : P.part z = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) tz),mv.start.black]
    have branch := double_integer_low_white P r sq xy wx wy (touch_ends tz).2 zW (mv.start.low _ tz)
    have ear : FullEar P r h z := by
      rcases branch with eq|eq
      · exact eq.symm ▸ full_ear_of_low_wedge atSaddle.symm wx
      · exact eq.symm ▸ full_ear_of_low_wedge atSaddle.symm wy
    have mem := (mem_fullEars P r).mpr ear
    simpa [exactEars] using mem
  have touchBoth : Touch t.val b v ∧ Touch t.val b u := by
    obtain ⟨k,l,kl,bk,bl⟩ := two_neighbors (List.mem_toFinset.mp t.property) mv.start.onFace
    rcases onRim bk with x|x <;> rcases onRim bl with y|y
    · exact (kl (x.trans y.symm)).elim
    · exact ⟨x ▸ bk,y ▸ bl⟩
    · exact ⟨y ▸ bl,x ▸ bk⟩
    · exact (kl (x.trans y.symm)).elim
  have bv := touch_adj (List.mem_toFinset.mp t.property) touchBoth.1
  have bu := touch_adj (List.mem_toFinset.mp t.property) touchBoth.2
  obtain ⟨wv,bSide⟩ := p.saddle_first_move_shore part ac bc cc qa qb qc ra sq saddle none mv
    first closed atSaddle tailSaddle outT outH
  obtain ⟨a,a',aa',ba,va,ba',va'⟩ := edge_faces bv
  have gTrue : s g = true := by
    by_cases eq : a = t
    · exact (bSide a' ba' (fun other => aa' (eq.trans other.symm))).symm.trans (vS _ va')
    · exact (bSide a ba eq).symm.trans (vS _ va)
  have bStrict : Strict s true b := by
    intro q bq
    by_cases eq : q = t
    · have ts : s t = true := by simpa [tailSaddle] using outT
      exact eq.symm ▸ ts
    · exact (bSide q bq eq).trans gTrue
  refine ⟨bStrict,gTrue ▸ wv,?_⟩
  have bLev := (mv.band P r).1
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have moved : d.f b ≠ initial P r b := by
    intro eq
    rw [first b bLev] at eq
    simp [bw] at eq
  have bA := d.changed_in_A_component part ac bc cc qa qb qc ra sq saddle none moved
  have notV : M.mate b ≠ v := by
    intro eq
    have mvb : M.mate v = b := by rw [←eq,M.invol]
    have bB : Via D (center b) (corner d.peaks.bPeak) := mvb ▸ vMate
    exact d.peaks.separate ⟨(via_symm bA).1,(via_symm bA).2.trans bB.2⟩
  have notU : M.mate b ≠ u := fun eq => uOff (eq ▸ paired b bStrict)
  by_contra notW
  have noW : w ∉ t.val := ((mv.tips P r t).1.mpr rfl).2
  have vw : v ≠ w := fun eq => noW (eq ▸ (touch_ends touchBoth.1).2)
  have uw : u ≠ w := fun eq => noW (eq ▸ (touch_ends touchBoth.2).2)
  have count := packing_length [M.mate b,v,u,w] (G.neighbors b)
    (by simp [notV,notU,notW,vu,vw,uw]) (by simp [M.adjacent b,bv,bu,mv.across])
  simp [G.cubic] at count

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.saddle_upper_B_charge_formula
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.saddle_reference_B_charge_formula

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_nonterminal_saddle_cut_without_B_ear
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_cut_has_B_matched_ear

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_first_move_is_matched
