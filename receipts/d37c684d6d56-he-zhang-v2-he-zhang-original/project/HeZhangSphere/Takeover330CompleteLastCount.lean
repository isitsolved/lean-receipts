import HeZhangSphere.Takeover330CompleteLastPair

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private oriented_ports_of_regular from HeZhangSphere.Split330IntegerHighExclude
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- The ordinary saddle C faces kept above the last incoming section. -/
noncomputable def retainedOrdinarySaddleC (P : Bipartition G) (r t : Face G)
    (A B C : List (List (Fin n))) (s : Face G → Bool) (h : ℕ) : Finset (List (Fin n)) :=
  C.toFinset.filter (fun l => ∃ (q : Face G) (F : CStarFrame P r q A B),
    q.val = l ∧ s q = true ∧ height P r (corner q) = height P r (corner t) ∧
    height P r (corner F.aDrop.other) = 6*h ∧ height P r (corner F.bDrop.other) = 6*h)

set_option maxHeartbeats 2300000 in
/-- A retained ordinary saddle C star and the lower C star after its
AB slot account for one negative unit. Across the whole last cutoff,
the removed slot and the single retained flat drop can cancel at
most two such units. -/
theorem PureIntegerCapped.last_lower_charge_bound_of_ordinary_C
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
    {v : Fin n} (fan : Fan P r (tail d.orientation (p.path.removed i)) v) :
    charge P s true ≤ 2 - ((retainedOrdinarySaddleC P r t A B C s (i.val+1)).card : ℤ) := by
  classical
  let h := i.val+1
  let Q := d.orientation
  let S := C.toFinset
  let U := retainedOrdinarySaddleC P r t A B C s h
  let T := ↥U
  let I := (Finset.univ : Finset T)
  let flat (l : List (Fin n)) := ∃ (q : Face G) (F : CStarFrame P r q A B),
    q.val = l ∧ s q = true ∧ height P r (corner q) = 6*h ∧ s F.bDrop.other = true
  let mark (l : List (Fin n)) : ℤ := if flat l then 1 else 0
  let val (l : List (Fin n)) := faceHighCharge P s l
  have upperWitness (l : T) :
      ∃ (q : Face G) (F : CStarFrame P r q A B), q.val = l.val ∧ q.val ∈ C ∧ s q = true ∧
        height P r (corner q) = height P r (corner t) ∧
        height P r (corner F.aDrop.other) = 6*h ∧ height P r (corner F.bDrop.other) = 6*h := by
    obtain ⟨lc,q,F,eq,qs,qh,ad,bd⟩ := Finset.mem_filter.mp l.property
    exact ⟨q,F,eq,eq.symm ▸ List.mem_toFinset.mp lc,qs,qh,ad,bd⟩
  choose q K qVal qC qs qh aH bH using upperWitness
  have pairWitness (l : T) := p.last_lower_ordinary_C_pair part ac bc cc qa qb qc ra sq saddle none
    closed ct cf low last aFalse outT outH (K l) (qC l) (qs l) (qh l) (aH l) (bH l)
  choose g F e gC gh gb _ ez ep et eh pair using pairWitness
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
  have eInj : Function.Injective e := by
    intro a b eq
    have flip : P.part (dst G (e a)) = !P.part (src G (e a)) := P.cross _ _ (adjacent G (e a).val)
    have hit := ez a
    have hit' : atVertex (K b).rim.z (e a) := eq.symm ▸ ez b
    have same : (K a).rim.z = (K b).rim.z := by
      rcases hit with x|x <;> rcases hit' with y|y
      · exact x.symm.trans y
      · simp [x,y,(K a).rim.zBlack,(K b).rim.zBlack] at flip
      · simp [x,y,(K a).rim.zBlack,(K b).rim.zBlack] at flip
      · exact x.symm.trans y
    apply Subtype.ext
    exact (qVal a).symm.trans ((common_vertex_unique (cover_separates cc) (qC a) (qC b)
      (touch_ends (K a).rim.uz).2 (same.symm ▸ (touch_ends (K b).rim.uz).2)).trans (qVal b))
  have inArc (l : T) : MainLayerArc P Q r h (K l).bDrop.other (g l) := by
    have H := (F l).integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨⟨t,j⟩,_⟩ := (F l).oriented_ports part (gC l) d.cyclic
    exact ⟨(F l).bIn.edge,main_layer_of_selected P r H.bInSelected
      (f := g l) (by rw [(F l).bIn.sidesEq]; simp) (gh l),t.trans (gb l),j⟩
  have gInj : Function.Injective (fun l : T => (g l).val) := by
    intro a b eq
    have geq : g a = g b := Subtype.ext eq
    obtain ⟨x,xp,xt,xh⟩ := inArc a
    obtain ⟨y,yp,yt,yh⟩ := inArc b
    have edgeEq := (oriented_ports_of_regular d.compatible (regular (gh a)) (gh a)).2.unique
      ⟨xp,xh⟩ ⟨yp,yh.trans geq.symm⟩
    have bd := xt.symm.trans ((congrArg (tail Q) edgeEq).trans yt)
    exact eInj ((oriented_ports_of_regular d.compatible (regular (bH a)) (bH a)).2.unique
      ⟨ep a,eh a⟩ ⟨ep b,(eh b).trans bd.symm⟩)
  let up : T ↪ List (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
  let down : T ↪ List (Fin n) := ⟨fun l => (g l).val,gInj⟩
  let V := I.map up
  let W := I.map down
  have vu : V = U := by
    ext l
    exact ⟨fun hit => by
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hit
      exact a.property, fun hit => Finset.mem_map.mpr ⟨⟨l,hit⟩,Finset.mem_univ _,rfl⟩⟩
  have vs : V ⊆ S := by rw [vu]; exact Finset.filter_subset _ _
  have ws : W ⊆ S := by
    intro l mem
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp mem
    exact List.mem_toFinset.mpr (gC a)
  have disjoint : Disjoint V W := by
    refine Finset.disjoint_left.mpr ?_
    intro l lv lw
    obtain ⟨a,_,ea⟩ := Finset.mem_map.mp lv
    obtain ⟨b,_,eb⟩ := Finset.mem_map.mp lw
    have same : q a = g b := Subtype.ext ((qVal a).trans (ea.trans eb.symm))
    have top := qh a
    rw [same,gh] at top
    omega
  let left := S \ (V ∪ W)
  have rest_bound (l : List (Fin n)) (ls : l ∈ S) : val l ≤ mark l := by
    have lc' := List.mem_toFinset.mp ls
    let a : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc']))⟩
    have aC : a.val ∈ C := lc'
    have nonnegative : 0 ≤ mark l := by by_cases eq : flat l <;> simp [mark,eq]
    cases as : s a
    · exact (le_of_eq (no_charge_on_false as)).trans nonnegative
    · rcases lt_trichotomy (height P r (corner a)) (6*h) with lt|eq|gt
      · exact (Bool.false_ne_true ((low.below _ lt).symm.trans as)).elim
      · obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none aC
        obtain ⟨F⟩ := R.frame part ac bc cc aC
        have H := F.integer_heights part ac bc cc qa qb qc ra sq none
        have out := p.lower_retained_C_keeps_outgoing_A part closed low.lower outT outH aC eq as F H
        change faceHighCharge P s a.val ≤ mark l
        rw [F.integer_charge_at_height H part s h eq low.below]
        cases bd : s F.bDrop.other
        · cases ar : s F.aRise.other <;> cases br : s F.bRise.other <;> cases bi : s F.bIn.other <;>
            norm_num [shoreMark,as,out,bd,ar,br,bi] <;> omega
        · have on : flat l := ⟨a,F,rfl,as,eq,bd⟩
          cases ar : s F.aRise.other <;> cases br : s F.bRise.other <;> cases bi : s F.bIn.other <;>
            norm_num [shoreMark,mark,on,as,out,bd,ar,br,bi]
      · have mod := height_mod P r (corner a)
        simp [phase] at mod
        have top : height P r (corner t) ≤ height P r (corner a) := by unfold h at gt; omega
        exact (p.last_lower_high_C_nonpositive part ac bc cc qa qb qc ra sq saddle none
          closed ct cf last outT outH aFalse aC top as).trans nonnegative
  have each (a : T) :
      val (up a) + val (down a) ≤ -1 + (if e a = p.path.removed i then 1 else 0) + mark (down a) := by
    have original := pair a
    have m : (if s (g a) = true ∧ s (F a).bDrop.other = true then (1 : ℤ) else 0) ≤ mark (down a) := by
      by_cases on : s (g a) = true ∧ s (F a).bDrop.other = true
      · have shown : flat (down a) := ⟨g a,F a,rfl,on.1,gh a,on.2⟩
        simp [mark,shown,on]
      · by_cases shown : flat (down a) <;> simp [mark,shown,on]
    change val (up a) + val (down a) ≤ _
    rw [show val (up a) = faceHighCharge P s (q a).val from congrArg (faceHighCharge P s) (qVal a).symm]
    exact original.trans (by omega)
  have flatFew : (S.filter flat).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a aMem b bMem
    obtain ⟨aS,x,F,ax,xs,xh,xd⟩ := Finset.mem_filter.mp aMem
    obtain ⟨bS,y,J,by',ys,yh,yd⟩ := Finset.mem_filter.mp bMem
    have eq := p.lower_retained_flat_C_unique part ac bc cc qa qb qc ra sq saddle none
      closed low outT outH fan (ax.symm ▸ List.mem_toFinset.mp aS) (by'.symm ▸ List.mem_toFinset.mp bS)
      xh yh F J xd yd
    exact ax.symm.trans ((congrArg Subtype.val eq).trans by')
  have removedFew : (I.filter (fun a => e a = p.path.removed i)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a am b bm
    exact eInj (((Finset.mem_filter.mp am).2).trans ((Finset.mem_filter.mp bm).2).symm)
  have sumMark : (∑ l ∈ S, mark l) ≤ 1 := by
    unfold mark
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    change ((S.filter flat).card : ℤ) ≤ 1
    exact_mod_cast flatFew
  have sumRemoved : (∑ a ∈ I, if e a = p.path.removed i then (1 : ℤ) else 0) ≤ 1 := by
    rw [←Finset.sum_filter]
    simp
    omega
  have sumPair := Finset.sum_le_sum (s := I) (fun a _ => each a)
  simp only [Finset.sum_add_distrib] at sumPair
  have sumLeft := Finset.sum_le_sum (s := left) (fun l lm =>
    rest_bound l (Finset.mem_sdiff.mp lm).1)
  have unionSub : V ∪ W ⊆ S := Finset.union_subset vs ws
  have sumVal : (∑ l ∈ S, val l) =
      (∑ a ∈ I, val (up a)) + (∑ a ∈ I, val (down a)) + (∑ l ∈ left, val l) := by
    rw [←Finset.sum_map,←Finset.sum_map,←Finset.sum_union disjoint]
    exact (Finset.sum_sdiff unionSub).symm.trans (add_comm _ _)
  have sumBudget : (∑ l ∈ W, mark l) + (∑ l ∈ left, mark l) ≤ ∑ l ∈ S, mark l := by
    have dis : Disjoint W left := Finset.disjoint_left.mpr (fun l lw lm =>
      (Finset.mem_sdiff.mp lm).2 (Finset.mem_union_right _ lw))
    rw [←Finset.sum_union dis]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset ws Finset.sdiff_subset) (fun x _ _ => by unfold mark; split_ifs <;> norm_num)
  rw [Finset.sum_map] at sumBudget
  have iCount : I.card = U.card := by simp [I,T]
  have minus : (∑ _a ∈ I, (-1 : ℤ)) = -(U.card : ℤ) := by simp [iCount]
  rw [minus] at sumPair
  have nd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  rw [high_charge_by_class P s cc,←List.sum_toFinset _ nd]
  change (∑ l ∈ S, val l) ≤ 2 - (U.card : ℤ)
  rw [sumVal]
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_charge_bound_of_ordinary_C
