import HeZhangSphere.Branch330IntegerAugment
import HeZhangSphere.Branch330IntegerLargeCapPeak
import HeZhangSphere.Branch330MainPathCaps

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

def IntegerBackbone.Closed {Q : Bipartition G} {S : Finset (Edge G)} {r q : Face G} {m : ℕ}
    (p : IntegerBackbone Q S r q m) (s : Face G → Bool) : Prop :=
  ∀ e ∈ p.edgeSet, s (tail Q e) = true → s (head Q e) = true

theorem IntegerBackbone.edgeSet_kept {Q : Bipartition G} {S : Finset (Edge G)}
    {r q : Face G} {m : ℕ} (p : IntegerBackbone Q S r q m) {e : Edge G}
    (old : e ∈ S) (different : ∀ i, e ≠ p.removed i) : e ∈ p.edgeSet := by
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,?_⟩))
  rintro bad
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp bad
  exact different i eq.symm

theorem IntegerBackbone.cap_kept {Q : Bipartition G} {S : Finset (Edge G)}
    {r q : Face G} {m : ℕ} (p : IntegerBackbone Q S r q m) {e : Edge G}
    (inCap : e ∈ p.caps) : e ∈ p.edgeSet :=
  Finset.mem_union_right _ inCap

/-- The real selected edges at both end triangles stay in the
augmented support. Any closed shore keeps each whole triangle together. -/
structure PureIntegerCapped (d : PureIntegerRoute P r t A B) where
  path : IntegerBackbone d.orientation (supp P d.f) r d.peaks.bPeak (d.top+1)
  sameRemoved : path.removed = d.route.removed
  startC : Face G
  endC : Face G
  startWhite : ∃ x ∈ r.val, x ∈ (head d.orientation (path.removed ⟨0,path.positive⟩)).val ∧
    x ∈ startC.val ∧ P.part x = true
  start_base : ∃ e ∈ path.edgeSet,
    tail d.orientation e = head d.orientation (path.removed ⟨0,path.positive⟩) ∧
    head d.orientation e = startC
  start_close : ∃ e ∈ path.edgeSet, tail d.orientation e = startC ∧ head d.orientation e = r
  end_base : ∃ e ∈ path.edgeSet, tail d.orientation e = endC ∧ head d.orientation e = d.exit
  end_close : ∃ e ∈ path.edgeSet, tail d.orientation e = d.peaks.bPeak ∧ head d.orientation e = endC

theorem PureIntegerRoute.capped (d : PureIntegerRoute P r t A B)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (integer : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    Nonempty (PureIntegerCapped d) := by
  classical
  let Q := d.orientation
  let g := head Q (d.route.removed 0)
  have gB : g.val ∈ B := (d.route.port 0).2.1
  obtain ⟨c,base,gh,bt,bh,bpos,close,_,white⟩ := root_cap_from_with_centroid P Q r part ac bc cc d.cyclic ra gB d.route.enter
  obtain ⟨close,ct,ch⟩ := close
  have gSide : g ∈ sides base := by rw [main_sides Q base,bt]; simp
  have after := pure_integer_saddle_after_first P r part ac bc cc qa qb qc ra sq sep none integer
  have div := height_mod P r (corner t)
  simp [phase] at div
  have fixed (v) (vg : v ∈ g.val) : d.f v = initial P r v :=
    d.fixed v (by have := integral_corner_rim_level_le P r (show height P r (corner g) = 6*1 by simpa using gh) vg; omega)
  have baseOld : base ∈ supp P d.f := by
    apply integer_section_retains P d.binary (h := 1)
    rwa [integer_section_unchanged P r fixed gSide]
  have aA : d.exit.val ∈ A := d.route.arrive ▸ (d.route.port (Fin.last d.top)).1
  obtain ⟨c',lastBase,lastClose,c'C,bl,be,loadB,_pPos,cl,ce,_zero⟩ :=
    integer_large_peak_cap P Q r d.peaks part ac bc cc qa qb qc ra sq d.cyclic integer none d.uses d.fixed
      (show 0 < d.top+1 by omega) aA d.exit_height d.peak_height d.exit_component d.last
  have lastOld : lastBase ∈ supp P d.f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [loadB]⟩
  let caps : Finset (Edge G) := {close,lastClose}
  obtain ⟨p,removedEq,capsEq⟩ := d.route.to_backbone d.compatible d.binary d.last caps
    (by simpa [caps] using Finset.card_insert_le close ({lastClose} : Finset (Edge G)))
  have oldA (i : Fin (d.top+1)) : (tail Q (p.removed i)).val ∈ A := by
    rw [removedEq]
    exact (d.route.port i).1
  have baseKept := p.edgeSet_kept baseOld (fun j eq => main_A_not_B part
    (oldA j) (by rw [←eq,bt]; exact gB))
  have lastKept := p.edgeSet_kept lastOld (fun j eq =>
    (main_C_not_AB part c'C).1 (by simpa only [←eq,bl] using oldA j))
  have closeKept : close ∈ p.edgeSet := p.cap_kept (by rw [capsEq]; simp [caps])
  have lastCloseKept : lastClose ∈ p.edgeSet := p.cap_kept (by rw [capsEq]; simp [caps])
  refine ⟨⟨p,removedEq,c,c',?_,⟨base,baseKept,?_,bh⟩,⟨close,closeKept,ct,ch⟩,
    ⟨lastBase,lastKept,bl,be⟩,⟨lastClose,lastCloseKept,cl,ce⟩⟩⟩
  · rw [removedEq]
    exact white
  · rw [removedEq]
    exact bt

theorem PureIntegerCapped.root_tied {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (s : Face G → Bool) (closed : p.path.Closed s) :
    s r = s (head d.orientation (p.path.removed ⟨0,p.path.positive⟩)) ∧ s r = s p.startC := by
  have inU : p.path.enter ∈ p.path.edgeSet :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  obtain ⟨b,hb,bt,bh⟩ := p.start_base
  obtain ⟨e,he,et,eh⟩ := p.start_close
  have forward := closed p.path.enter inU
  rw [p.path.enter_tail,p.path.enter_head] at forward
  have middle := closed b hb
  rw [bt,bh] at middle
  have backward := closed e he
  rw [et,eh] at backward
  generalize sr : s r = x at *
  generalize sh : s (head d.orientation (p.path.removed ⟨0,p.path.positive⟩)) = y at *
  generalize sc : s p.startC = z at *
  cases x <;> cases y <;> cases z <;> simp_all

theorem PureIntegerCapped.peak_tied {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (s : Face G → Bool) (closed : p.path.Closed s) :
    s d.peaks.bPeak = s d.exit ∧ s d.peaks.bPeak = s p.endC := by
  obtain ⟨b,hb,bt,bh⟩ := p.end_base
  obtain ⟨e,he,et,eh⟩ := p.end_close
  let i : Fin (d.top+1) := ⟨d.top+1-1,by omega⟩
  have exitEq : tail d.orientation (p.path.removed i) = d.exit := by
    rw [p.sameRemoved]
    exact d.route.arrive
  have adv : p.path.advance i ∈ p.path.edgeSet :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have forward := closed e he
  rw [et,eh] at forward
  have middle := closed b hb
  rw [bt,bh] at middle
  have backward := closed (p.path.advance i) adv
  rw [p.path.advance_tail i,exitEq] at backward
  have atPeak : head d.orientation (p.path.advance i) = d.peaks.bPeak := p.path.advance_last
  rw [atPeak] at backward
  generalize sq : s d.peaks.bPeak = x at *
  generalize sa : s d.exit = y at *
  generalize sc : s p.endC = z at *
  cases x <;> cases y <;> cases z <;> simp_all

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerRoute.capped
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.root_tied
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.peak_tied
