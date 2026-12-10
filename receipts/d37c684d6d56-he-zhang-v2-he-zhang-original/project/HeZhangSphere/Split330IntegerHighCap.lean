import HeZhangSphere.Split330IntegerHighShore
import HeZhangSphere.Branch330IntegerCapped

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- The C face in the terminal triangle is on the exit layer, even
when the exit is the saddle itself. -/
theorem PureIntegerCapped.end_cap_layer
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v)) :
    d.exit ≠ p.endC ∧ height P r (corner p.endC) = 6*(d.top+1) := by
  obtain ⟨base,_,bt,bh⟩ := p.end_base
  obtain ⟨close,_,ct',ch'⟩ := p.end_close
  have ne : d.exit ≠ p.endC := by
    intro eq
    have col := d.cyclic base
    rw [bt,bh,eq] at col
    exact (by decide : ∀ c : ZMod 3, c ≠ c+1) _ col
  have cNePeak : p.endC ≠ d.peaks.bPeak := by
    intro eq
    have col := d.cyclic close
    rw [ct',ch',eq] at col
    exact (by decide : ∀ c : ZMod 3, c ≠ c+1) _ col
  have sidesClose : sides close = {d.peaks.bPeak,p.endC} := by rw [main_sides,ct',ch']
  have xPeak := (side_contains (show d.peaks.bPeak ∈ sides close by rw [sidesClose]; simp)).1
  have xC := (side_contains (show p.endC ∈ sides close by rw [sidesClose]; simp)).1
  have cm := height_mod P r (corner p.endC)
  simp [phase] at cm
  have cGe : 6*(d.top+1) ≤ height P r (corner p.endC) := by
    have rp := height_of_radius P r xPeak
    have rc := height_of_radius P r xC
    rw [d.peak_height] at rp
    cases color : P.part (src G close) <;> simp [phase,color] at rp rc <;> omega
  have tLe : height P r (corner t) ≤ 6*(d.top+1) := by
    rcases d.exit_component with atT|strict
    · exact (congrArg (fun g : Face G => height P r (corner g)) atT).ge.trans d.exit_height.le
    · exact strict.1.le.trans d.exit_height.le
  have cLe : height P r (corner p.endC) ≤ 6*(d.top+1) := by
    apply le_of_not_gt
    intro cGt
    let D (z : Site G) := height P r (corner t) < height P r z
    have peakPath : Via D (corner d.peaks.bPeak) (corner d.peaks.bPeak) := ⟨d.peaks.bAbove,.refl⟩
    have xB := d.peaks.rim_in_B_component P r peakPath xPeak
    have cHi : D (corner p.endC) := tLe.trans_lt cGt
    have cB : Via D (corner p.endC) (corner d.peaks.bPeak) :=
      ⟨cHi,(Relation.ReflTransGen.single ⟨Spoke.out xC,cHi,xB.1⟩).trans xB.2⟩
    have cLt := d.peaks.b_component_strict_maximum P r
      (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) cNePeak cB
    rw [d.peak_height] at cLt
    omega
  exact ⟨ne,le_antisymm cLe cGe⟩

/-- At the final strict B layer the terminal triangle excludes a
singleton kept suffix. Both its A exit and its C face are kept
distinct faces on the cutoff layer. -/
theorem PureIntegerCapped.last_upper_cut_keeps_cap
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (upper : height P r (corner t) < 6*(d.top+1))
    (outT : s (tail d.orientation (p.path.removed (Fin.last d.top))) = true) :
    d.exit ≠ p.endC ∧ s d.exit = true ∧ s p.endC = true ∧
      height P r (corner d.exit) = 6*(d.top+1) ∧
      height P r (corner p.endC) = 6*(d.top+1) ∧
      Via (fun z => height P r (corner t) < height P r z) (corner p.endC) (corner d.peaks.bPeak) := by
  have peakTrue := p.path.follow s closed (p.path.to_peak (Fin.last d.top)) outT
  obtain ⟨endTrue,cTrue⟩ := p.peak_tied s closed
  obtain ⟨ne,eq⟩ := p.end_cap_layer part ac bc cc qa qb qc ra sq none
  obtain ⟨close,_,ct',ch'⟩ := p.end_close
  let D (z : Site G) := height P r (corner t) < height P r z
  have sidesClose : sides close = {d.peaks.bPeak,p.endC} := by rw [main_sides,ct',ch']
  have xPeak := (side_contains (show d.peaks.bPeak ∈ sides close by rw [sidesClose]; simp)).1
  have xC := (side_contains (show p.endC ∈ sides close by rw [sidesClose]; simp)).1
  have xB := d.peaks.rim_in_B_component P r (⟨d.peaks.bAbove,.refl⟩ :
    Via D (corner d.peaks.bPeak) (corner d.peaks.bPeak)) xPeak
  have cHi : D (corner p.endC) := by change height P r (corner t) < height P r (corner p.endC); rwa [eq]
  have cB : Via D (corner p.endC) (corner d.peaks.bPeak) :=
    ⟨cHi,(Relation.ReflTransGen.single ⟨Spoke.out xC,cHi,xB.1⟩).trans xB.2⟩
  exact ⟨ne,endTrue.symm.trans peakTrue,cTrue.symm.trans peakTrue,d.exit_height,eq,cB⟩

/-- A missed cut at the last section keeps two distinct faces of the
exit layer. This also applies when the last section is the saddle. -/
theorem PureIntegerCapped.last_cut_keeps_cap
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (outT : s (tail d.orientation (p.path.removed (Fin.last d.top))) = true) :
    d.exit ≠ p.endC ∧ s d.exit = true ∧ s p.endC = true ∧
      height P r (corner d.exit) = 6*(d.top+1) ∧
      height P r (corner p.endC) = 6*(d.top+1) := by
  have peakTrue := p.path.follow s closed (p.path.to_peak (Fin.last d.top)) outT
  obtain ⟨endTrue,cTrue⟩ := p.peak_tied s closed
  obtain ⟨ne,eq⟩ := p.end_cap_layer part ac bc cc qa qb qc ra sq none
  exact ⟨ne,endTrue.symm.trans peakTrue,cTrue.symm.trans peakTrue,d.exit_height,eq⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_upper_cut_keeps_cap

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.end_cap_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_cut_keeps_cap
