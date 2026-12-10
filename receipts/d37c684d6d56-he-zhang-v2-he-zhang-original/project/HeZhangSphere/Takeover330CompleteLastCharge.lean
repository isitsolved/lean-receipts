import HeZhangSphere.Takeover330CompleteLowUpper

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- A retained C cutoff corner keeps its outgoing A neighbor.
Only the removed AB arc can leave the retained suffix. -/
theorem PureIntegerCapped.lower_retained_C_keeps_outgoing_A
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces)
    {s : Face G → Bool} (closed : p.path.Closed s) {i : Fin (d.top+1)}
    (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {g : Face G} (gc : g.val ∈ C) (gh : height P r (corner g) = 6*(i.val+1))
    (gs : s g = true) (F : CStarFrame P r g A B) (H : IntegerCStarHeights F) :
    s F.aOut.other = true := by
  let Q := d.orientation
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  obtain ⟨_,⟨et,eh⟩⟩ := F.oriented_ports part gc d.cyclic
  cases off : s F.aOut.other
  · have side : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
    have positive := main_layer_of_selected P r H.aOutSelected side gh
    rw [←old_layer_agrees (d := d) lower] at positive
    have diff : s (tail Q F.aOut.edge) ≠ s (head Q F.aOut.edge) := by simp [Q,et,eh,gs,off]
    rcases (ports _).mp ⟨(crosses_iff (Q := Q) _).mpr diff,
        integer_section_retains P d.binary positive⟩ with eq|eq
    · have removedA : (tail Q (p.path.removed i)).val ∈ A := by
        change (tail d.orientation (p.path.removed i)).val ∈ A
        rw [p.sameRemoved]
        exact (d.route.port i).1
      have same := et.symm.trans (congrArg (tail Q) eq)
      exact ((main_C_not_AB part gc).1 (same ▸ removedA)).elim
    · exact (Bool.false_ne_true (bt.symm.trans (eq ▸ (et.symm ▸ gs)))).elim
  · rfl

/-- A positive cutoff star needs a retained flat dropping B side.
The two alternatives record which rising contacts are present. -/
theorem CStarFrame.lower_positive_requires_flat_drop {g : Face G}
    (F : CStarFrame P r g A B) (H : IntegerCStarHeights F)
    (part : (A ++ B ++ C).Perm G.faces) {s : Face G → Bool} {h : ℕ}
    (gh : height P r (corner g) = 6*h) (gs : s g = true)
    (below : ∀ q, height P r (corner q) < 6*h → s q = false)
    (outgoing : s F.aOut.other = true) (positive : 0 < faceHighCharge P s g.val) :
    faceHighCharge P s g.val = 1 ∧ s F.bDrop.other = true ∧
      height P r (corner F.bDrop.other) = height P r (corner g) ∧
      ((s F.bIn.other = false ∧ (s F.aRise.other = true ∨ s F.bRise.other = false)) ∨
        (s F.bIn.other = true ∧ s F.aRise.other = false ∧ s F.bRise.other = false)) := by
  have formula := F.integer_charge_at_height H part s h gh below
  have drop : s F.bDrop.other = true := by
    cases bd : s F.bDrop.other
    · cases ai : s F.aRise.other <;> cases bi : s F.bIn.other <;>
        cases br : s F.bRise.other <;> simp [shoreMark,gs,outgoing,ai,bi,br,bd] at formula <;> omega
    · rfl
  have flat : height P r (corner F.bDrop.other) = height P r (corner g) := by
    rcases H.bDrop with flat|low
    · exact flat
    · exact (Bool.false_ne_true ((below _ (by omega)).symm.trans drop)).elim
  refine ⟨?_,drop,flat,?_⟩ <;>
    cases ai : s F.aRise.other <;> cases bi : s F.bIn.other <;>
      cases br : s F.bRise.other <;> simp [shoreMark,gs,outgoing,ai,bi,br,drop] at formula ⊢ <;> omega

set_option maxHeartbeats 1400000 in
/-- On the last band with the A peak omitted, any positive C-star charge
is a single unit from the other source fan. -/
theorem PureIntegerCapped.last_lower_positive_C_unique
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (last : 6*(i.val+2) = height P r (corner t))
    (aFalse : s d.peaks.aPeak = false)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    {v : Fin n} (fan : Fan P r (tail d.orientation (p.path.removed i)) v) :
    (∀ q, q.val ∈ C → 0 < faceHighCharge P s q.val →
      height P r (corner q) = 6*(i.val+1) ∧ faceHighCharge P s q.val = 1) ∧
    ∀ q z : Face G, q.val ∈ C → z.val ∈ C →
      0 < faceHighCharge P s q.val → 0 < faceHighCharge P s z.val → q = z := by
  classical
  let h := i.val+1
  have positive (q : Face G) (qc' : q.val ∈ C) (qPos : 0 < faceHighCharge P s q.val) :
      ∃ F : CStarFrame P r q A B, height P r (corner q) = 6*h ∧
        faceHighCharge P s q.val = 1 ∧ height P r (corner F.bDrop.other) = height P r (corner q) := by
    have qs : s q = true := by
      cases e : s q
      · have := no_charge_on_false (P := P) e
        omega
      · rfl
    have qh : height P r (corner q) = 6*h := by
      rcases lt_trichotomy (height P r (corner q)) (6*h) with lt|eq|gt
      · exact (Bool.false_ne_true ((low.below _ lt).symm.trans qs)).elim
      · exact eq
      · have mod := height_mod P r (corner q)
        simp [phase] at mod
        have above : height P r (corner t) ≤ height P r (corner q) := by unfold h at gt; omega
        have := p.last_lower_high_C_nonpositive part ac bc cc qa qb qc ra sq saddle none
          closed ct cf last outT outH aFalse qc' above qs
        omega
    obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none qc'
    obtain ⟨F⟩ := R.frame part ac bc cc qc'
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    have out := p.lower_retained_C_keeps_outgoing_A part closed low.lower outT outH qc' qh qs F H
    obtain ⟨charge,_,flat,_⟩ := F.lower_positive_requires_flat_drop H part qh qs low.below out qPos
    exact ⟨F,qh,charge,flat⟩
  refine ⟨fun q qc' pos => by obtain ⟨_,qh,one,_⟩ := positive q qc' pos; exact ⟨qh,one⟩,?_⟩
  intro q z qC zC qPos zPos
  obtain ⟨F,qh,_,qFlat⟩ := positive q qC qPos
  obtain ⟨G',zh,_,zFlat⟩ := positive z zC zPos
  obtain ⟨j,J,jC,jh,_,_,jOut,jCharge⟩ := p.terminal_C_charge_formula part ac bc cc qa qb qc ra sq
    saddle none closed low.lower outT outH low.below low.keepsB
  have jNonpos : faceHighCharge P s j.val ≤ 0 := by
    rw [jCharge]
    cases ar : s J.aRise.other <;> cases br : s J.bRise.other <;> norm_num [shoreMark,ar,br]
  have qa' : q ≠ j := fun eq => by rw [eq] at qPos; omega
  have za' : z ≠ j := fun eq => by rw [eq] at zPos; omega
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

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_retained_C_keeps_outgoing_A
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.lower_positive_requires_flat_drop
#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.last_lower_positive_C_unique
