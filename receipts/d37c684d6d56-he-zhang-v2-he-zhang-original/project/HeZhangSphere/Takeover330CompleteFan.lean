import HeZhangSphere.Takeover330CompleteSuffix

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open private Fold.in_lows from HeZhangSphere.FoldSaddle
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private side_at from HeZhangSphere.Branch330MainPathCaps
open private positive_layer_selected from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P Q : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- At a terminal A fan, both selected ports use the same lower white
centroid. The preceding C star therefore has a flat dropping B side
at the head of the removed A to B port. -/
theorem CStarFrame.integer_terminal_fan_drop {g : Face G}
    (F : CStarFrame P r g A B) (H : IntegerCStarHeights F)
    (bc : CoversOnce B) {h : ℕ} (gh : height P r (corner g) = 6*h)
    {v : Fin n} (fan : Fan P r F.aOut.other v)
    (regular : arity P r F.aOut.other = 1)
    {b : Face G} (bB : b.val ∈ B) (rise : MainLayerArc P Q r h F.aOut.other b) :
    F.bDrop.other = b ∧ height P r (corner F.bDrop.other) = height P r (corner g) := by
  classical
  obtain ⟨e,ep,et,eh⟩ := rise
  let a := F.aOut.other
  have aH : height P r (corner a) = 6*h := H.aOut.trans gh
  have es : sides e = {a,b} := by rw [main_sides Q,et,eh]
  have aSide : a ∈ sides e := by rw [es]; simp
  have bSide : b ∈ sides e := by rw [es]; simp
  have noneBlack : lows P r a false = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨xa,xb,xl⟩ := (Fold.in_lows P r).mp hx
    exact (not_lt_of_ge (fan_black_high P r fan x xa xb).le) xl
  have oneWhite : (lows P r a true).length = 1 := by
    change arity P r a = 1 at regular
    simpa [arity,noneBlack] using regular
  have lowUnique {x y : Fin n} (hx : x ∈ lows P r a true) (hy : y ∈ lows P r a true) : x = y := by
    obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp oneWhite
    rw [eq,List.mem_singleton] at hx hy
    exact hx.trans hy.symm
  let w := F.rim.v
  have wLow : w ∈ lows P r a true :=
    (Fold.in_lows P r).mpr ⟨F.aOut.xOther,F.rim.vWhite,H.aOut.symm ▸ F.rim.vLow⟩
  have signed : P.part (dst G e) = !P.part (src G e) := P.cross _ _ (adjacent G e.val)
  obtain ⟨u,ue,uw⟩ : ∃ u, atVertex u e ∧ P.part u = true := by
    cases color : P.part (src G e)
    · exact ⟨dst G e,.inr rfl,by simp [signed,color]⟩
    · exact ⟨src G e,.inl rfl,color⟩
  have ua := side_at ue aSide
  have ub := side_at ue bSide
  have uLow : height P r (center u) < height P r (corner a) := by
    have hit := positive_layer_selected ep
    have levels (x y : Fin n) (adj : y ∈ G.neighbors x) (xb : P.part x = false)
        (xs : x ∈ a.val) (xu : u = y) (different : level P r x ≠ level P r y) :
        height P r (center u) < height P r (corner a) := by
      have blackHi := fan_black_high P r fan x xs xb
      have xMod := height_mod P r (center x)
      have yMod := height_mod P r (center u)
      have rad := height_of_radius P r xs
      have step := (level_step r adj xb).resolve_left different
      simp [phase,xb] at xMod rad
      simp [phase,uw] at yMod
      rw [←xu] at step
      unfold level at step
      omega
    rcases ue with ue|ue
    · have xb : P.part (dst G e) = false := by simp [signed,ue,uw]
      have diff : level P r (dst G e) ≠ level P r (src G e) := Ne.symm hit
      exact levels _ _ (G.symmetric _ _ (adjacent G e.val)) xb (side_at (.inr rfl) aSide) ue.symm diff
    · have xb : P.part (src G e) = false := by
        cases co : P.part (src G e) <;> simp_all
      exact levels _ _ (adjacent G e.val) xb (side_at (.inl rfl) aSide) ue.symm hit
  have same := lowUnique wLow ((Fold.in_lows P r).mpr ⟨ua,uw,uLow⟩)
  have rwEq : F.rim.v = u := same
  have wIn : F.rim.v ∈ b.val := by rw [rwEq]; exact ub
  have bEq : F.bDrop.other = b :=
    Subtype.ext (common_vertex_unique (cover_separates bc) F.bDropB bB F.bDrop.yOther wIn)
  have bh := positive_arc_layer P r h ep b bSide
  exact ⟨bEq,bEq.symm ▸ bh.trans gh.symm⟩

/-- A balanced cutoff on the traced lower ray retains at most two C
faces when its entire higher shore is kept. Its terminal C star uses
one of the two available flat fans but cannot recover any charge from it. -/
theorem PureIntegerCapped.lower_fan_keeps_at_most_two_C
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (above : ∀ q, 6*(i.val+1) < height P r (corner q) → s q = true)
    (zero : charge P s true = 0)
    {v : Fin n} (fan : Fan P r (tail d.orientation (p.path.removed i)) v) :
    (Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card ≤ 2 := by
  classical
  let e := p.path.removed i
  let a := tail d.orientation e
  let b := head d.orientation e
  have selected : 0 < load P (layerPotential P r (i.val+1)) e := by
    change 0 < load P (layerPotential P r (i.val+1)) (p.path.removed i)
    rw [←old_layer_agrees (d := d) low.lower,p.sameRemoved]
    exact (d.route.port i).2.2
  have aHeight : height P r (corner a) = 6*(i.val+1) :=
    positive_arc_layer P r _ selected a (main_tail_side d.orientation e)
  have bB : b.val ∈ B := by
    change (head d.orientation (p.path.removed i)).val ∈ B
    rw [p.sameRemoved]
    exact (d.route.port i).2.1
  have aRegular : arity P r a = 1 := by
    obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
    have nz : arity P r a ≠ 0 := by
      intro eq
      rcases (d.peaks.vacancies a).mp eq with e|e|e
      · rw [e,root_height] at aHeight
        omega
      · rw [e] at aHeight
        have := d.peaks.aAbove
        have := low.lower
        omega
      · rw [e] at aHeight
        have := d.peaks.bAbove
        have := low.lower
        omega
    have lt : ¬2 ≤ arity P r a := by
      intro many
      have eq := unique a many
      rw [eq] at aHeight
      have := low.lower
      omega
    omega
  obtain ⟨g,F,gc,gh,sg,_,out,_⟩ := p.terminal_C_charge_of_retained_B part ac bc cc qa qb qc ra sq
    saddle none closed low.lower outT outH low.below above low.keepsB
  have omittedFlat (F' : CStarFrame P r g A B) :
      height P r (corner F'.bDrop.other) = 6*(i.val+1) ∧ s F'.bDrop.other = false := by
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    have H' := F'.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨_,⟨et,eh⟩⟩ := F.oriented_ports part gc d.cyclic
    obtain ⟨_,⟨et',eh'⟩⟩ := F'.oriented_ports part gc d.cyclic
    have gSide : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
    have gSide' : g ∈ sides F'.aOut.edge := by rw [F'.aOut.sidesEq]; simp
    have ports := oriented_ports_of_regular d.compatible (C_regular_330 P r part ac bc cc qa qb qc ra sq gc) gh
    have eq := ports.1.unique ⟨main_layer_of_selected P r H'.aOutSelected gSide' gh,et'⟩
      ⟨main_layer_of_selected P r H.aOutSelected gSide gh,et⟩
    have same : F'.aOut.other = a :=
      eh'.symm.trans ((congrArg (head d.orientation) eq).trans (eh.trans out))
    have rising : MainLayerArc P d.orientation r (i.val+1) F'.aOut.other b :=
      ⟨e,selected,same.symm,rfl⟩
    have fan' : Fan P r F'.aOut.other v := by rw [same]; exact fan
    obtain ⟨bDrop,flat⟩ := F'.integer_terminal_fan_drop H' bc gh fan'
      (same.symm ▸ aRegular) bB rising
    exact ⟨flat.trans gh,bDrop.symm ▸ outH⟩
  have bound := p.lower_kept_C_charge_bound part ac bc cc qa qb qc ra sq none closed low.lower
    outT outH low.below above 1 (.inr ⟨rfl,g,gc,gh,sg,omittedFlat⟩)
  rw [zero] at bound
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_terminal_fan_drop

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_fan_keeps_at_most_two_C
