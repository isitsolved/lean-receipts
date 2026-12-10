import HeZhangSphere.Takeover330CompleteLastCapArcs

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private PureIntegerCapped.last_lower_saddle_band_reaches_clear_peak
  from HeZhangSphere.Branch330IntegerLargeCapCut
open private Fold.in_lows from HeZhangSphere.FoldSaddle

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- The retained B cap of an actual last-lower cut needs two matching
partners on the cutoff. The cap arcs leave only the entrance fan
available, and one of its two high whites touches the omitted A cap. -/
theorem PureIntegerCapped.no_last_lower_matched_cut_with_entrance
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
    (low : PureIntegerLowCut p s i)
    (entrance : LastSaddleEntrance P r d (p.path.removed i))
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) : False := by
  classical
  let h := i.val+1
  let a := tail d.orientation (p.path.removed i)
  let R : Site G → Prop := fun z => height P r (corner t) < height P r z
  let S := Finset.univ.filter (fun v : Fin n => Strict s true v ∧ P.part v = true ∧
    level P r v = h ∧ Via R (center (M.mate v)) (corner d.peaks.bPeak) ∧
    ∃! q : Face G, v ∈ q.val ∧ height P r (corner q) = 6*h)
  have positive : 0 < h := by unfold h; omega
  have th : height P r (corner t) = 6*(h+1) := last.symm
  have need : 2 ≤ S.card := p.last_lower_B_requires_two_cutoff_mates part ac bc cc qa qb qc ra sq
    saddle none closed ct cf last aFalse outT outH M paired
  obtain ⟨L,other,pre,post,_,_,_,_,_,split,otherOff,preOff,postA⟩ :=
    p.last_lower_cutoff_cap_arcs part ac bc cc qa qb qc ra sq saddle none closed ct cf last
      aFalse outT outH low entrance
  have ah : height P r (corner a) = 6*h := (L.complete a).mp (List.mem_of_getLast? L.last)
  have onFan {v : Fin n} (mem : v ∈ S) : v ∈ highs P r a true := by
    obtain ⟨_,vStrict,vWhite,vLev,mateB,g,⟨vg,gh⟩,_⟩ := Finset.mem_filter.mp mem
    have mateHi : R (center (M.mate v)) := mateB.1
    have mateBlack : P.part (M.mate v) = false := by
      simp [P.cross _ _ (M.adjacent v),vWhite]
    obtain ⟨q,_,_,vq,mq,_,_⟩ := edge_faces (M.adjacent v)
    have vMod := height_mod P r (center v)
    simp [phase,vWhite] at vMod
    have hv : height P r (center v) + 2 = height P r (corner t) := by unfold level h at *; omega
    have qh : height P r (corner q) = height P r (corner t) := by
      have fromV := height_of_radius P r vq
      have fromMate := height_of_radius P r mq
      simp [phase,vWhite] at fromV
      simp [phase,mateBlack] at fromMate
      unfold R at mateHi
      omega
    have gq : g ≠ q := by intro eq; rw [eq,qh,th] at gh; omega
    have adj := Disk.adjacent_of_incident_faces vg vq gq
    have qt : q ≠ t := by
      intro eq
      exact last_lower_not_adjacent_to_saddle part ac bc cc qa qb qc ra sq saddle none gh th (eq ▸ adj)
    have gs := vStrict g vg
    have gMem := (L.complete g).mpr gh
    rw [split,List.append_assoc,List.singleton_append,List.mem_append,List.mem_cons] at gMem
    rcases gMem with gp|go|gps
    · exact (Bool.false_ne_true ((preOff g gp).symm.trans gs)).elim
    · exact (Bool.false_ne_true (otherOff.symm.trans (go ▸ gs))).elim
    · by_cases ga : g = a
      · exact (high_mem P r).mpr ⟨ga ▸ vg,vWhite,by omega⟩
      · exact ((postA g gps ga q adj qh qt) ⟨M.mate v,mq,mateB⟩).elim
  obtain ⟨x,y,xy,xW,yW,_⟩ :=
    no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨q,u,v,_,_,_,z,_,fan,arr,qB,_,_,vq,zq,_,_,zB⟩ := entrance
  have tA := (main_class_A_iff (B := B)).mp ((saddle_root_color P r (classColor A B)
    (classColor_proper part ac bc cc) saddle).trans (main_class_A_iff.mpr ra))
  obtain ⟨c,cC,uc,_,ch,cAshore⟩ := chosen_fan_upper_C_faces_A part ac bc sq tA
    (by omega) th xy xW yW arr qB vq ⟨z,zq,zB⟩
  have ct' : c ≠ t := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ tA)
  have cOff : s c = false := by
    obtain ⟨b,peak,bc',peakAlt,path,same⟩ :=
      PureIntegerCapped.last_lower_saddle_band_reaches_clear_peak p part ac bc cc qa qb qc ra sq none
        closed ct cf last outT outH ch ct'
    rcases peakAlt with rfl|rfl
    · exact same.trans aFalse
    · exact (cAshore ⟨b,bc',path⟩).elim
  obtain ⟨w,aw,cw⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp c.property) fan.2.1 uc
  have wa := (touch_ends aw).2
  have wc := (touch_ends cw).2
  have uw := touch_adj (List.mem_toFinset.mp a.property) aw
  have white : P.part w = true := by simp [P.cross _ _ uw,fan.1]
  have hi := fan_neighbor_high P r fan wa uw
  have wHigh := (high_mem P r).mpr ⟨wa,white,hi⟩
  have wOut : w ∉ S := by
    intro wm
    have pure := (Finset.mem_filter.mp wm).2.1
    exact Bool.false_ne_true (cOff.symm.trans (pure c wc))
  obtain ⟨ear,earOn,earFull,_⟩ := cutoff_fan_has_full_ear positive fan ah
  have earLow : ear ∈ lows P r a true := by
    apply (Fold.in_lows P r).mpr
    exact ⟨earOn,earFull.1,by have := earFull.2.1; omega⟩
  have cap := (caps P r a).1
  have whiteThree := (caps P r a).2
  have hasLow := List.length_pos_of_mem earLow
  have highFew : (highs P r a true).length ≤ 2 := by omega
  have atMost : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j jm k km
    apply Classical.byContradiction
    intro ne
    have jw : j ≠ w := fun eq => wOut (eq ▸ jm)
    have kw : k ≠ w := fun eq => wOut (eq ▸ km)
    have impossible := packing_length [j,k,w] (highs P r a true)
      (by simp [ne,jw,kw]) (by simp [onFan jm,onFan km,wHigh])
    simp at impossible
    omega
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.no_last_lower_matched_cut_with_entrance
