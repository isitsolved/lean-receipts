import HeZhangSphere.Parallel222SeparateFractionLower

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch411 Branch330
open Branch600 (saddles occupancyQ)

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

open private peak_all_high face_subset_equal from HeZhangSphere.Branch222CommonRestore

set_option maxHeartbeats 600000 in
/-- With two actual fractional saddles, a positive missed cut strictly
below the junction is impossible when its crossing vertices keep their
original lower bound. This includes the preceding integer level. -/
theorem no_separate_fraction_bond_last_lower
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {v w : Fin n} (vw : v ≠ w) (cv : Critical P r (center v)) (cw : Critical P r (center w))
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i t : Face G} {F : Fin n → ℚ} (it : c i ≠ c t) (data : CommonBands P r u i t F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {j : ℕ}
    (below : j+2 ≤ height P r (corner u)/6)
    (middleLower : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      ∀ v, atVertex v e → level P r v = height P r (corner u)/6 →
        (level P r v : ℚ) ≤ F v)
    (cut : MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (many : 2 ≤ shoreCount s (!s r) A) : False := by
  classical
  obtain ⟨m,f,H,rep,bands,_,_,lower,upper,_⟩ := data.potentials
  let k := j+1
  let d := height P r (corner u)/6
  have kd : k < d := by dsimp [k,d]; omega
  have kd' : (k : ℚ) < d := by exact_mod_cast kd
  have toRepair {v : Fin n} (value : F v = (k : ℚ))
      (midLower : level P r v = d → (level P r v : ℚ) ≤ F v) : f v = (k : ℚ) := by
    by_cases low : level P r v < d
    · exact (lower v low).symm.trans value
    have base : d ≤ level P r v := Nat.le_of_not_gt low
    have base' : (d : ℚ) ≤ level P r v := by exact_mod_cast base
    rcases eq_or_lt_of_le base with mid|up
    · have minimum := midLower mid.symm
      linarith
    have next : (d : ℚ)+1 ≤ level P r v := by exact_mod_cast (Nat.succ_le_of_lt up)
    have val := bands.range P r c proper it v
    rw [←upper v up,value,Branch600.initial] at val
    rcases val with val|val <;> linarith
  have bd : MissedLevel (G := G) f j s := by
    intro e diff
    have srcValue := toRepair (v := src G e)
      (by simpa [k] using (cut e diff).1) (middleLower e diff _ (.inl rfl))
    have dstValue := toRepair (v := dst G e)
      (by simpa [k] using (cut e diff).2) (middleLower e diff _ (.inr rfl))
    simpa [k] using And.intro srcValue dstValue
  let mask (v : Fin n) : ℕ := if f v = (k : ℚ) then 1 else 0
  have bdMask : BoundaryAt s mask 1 := by
    intro e diff
    have flat := bd e diff
    simp [mask,k,flat.1,flat.2]
  have faces (g : Face G) : s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s k v = true := by
    refine ⟨fun opposite => ?_,fun ⟨v,vg,hit⟩ => (of_decide_eq_true hit).2 g vg⟩
    apply Classical.byContradiction
    intro missing
    have fixed (v : Fin n) (vg : v ∈ g.val) : f v = (k : ℚ) := by
      apply le_antisymm
      · apply le_of_not_gt
        intro gt
        have strict := strict_off_level bdMask (show mask v ≠ 1 by simp [mask,gt.ne']) vg
        exact missing ⟨v,vg,decide_eq_true ⟨gt,opposite ▸ strict⟩⟩
      · apply le_of_not_gt
        intro small
        have clash := (rep.low_shore P r j s bd v (by simpa [k] using small) g vg).symm.trans opposite
        cases b : s r <;> simp [b] at clash
    have flat (v : Fin n) (vg : v ∈ g.val) : F v = (k : ℚ) := by
      by_cases low : level P r v < d
      · exact (lower v low).trans (fixed v vg)
      have base : d ≤ level P r v := Nat.le_of_not_gt low
      have base' : (d : ℚ) ≤ level P r v := by exact_mod_cast base
      have fOld := (rep.invariants P r).2.1 v base
      unfold Branch411.initial at fOld
      linarith [fixed v vg]
    have bad := Branch600.flat_occupancy P g F k flat
    rw [unit] at bad
    norm_num at bad
  have existsOpp : ∃ g, s g = !s r := by
    cases b : s r
    · simpa [b] using hi
    · simpa [b] using lo
  obtain ⟨big,other,lb⟩ := high_shores P r sq hi lo zero faces
  obtain ⟨same,div⟩ := rep.perimeter P r s k (by intro e diff; simpa [k] using bd e diff)
  have upperLength := rep.width_nine P r j s sq bd zero
  have three : boundaryLength (G := G) (repairedHigh r f s k) ≠ 3 :=
    fun eq => noThree ⟨_,eq,big,other⟩
  rw [same] at lb three div
  obtain ⟨a,div⟩ := div
  change (boundaryLength (G := G) (highShore P r s k) : ℤ) = 3*a at div
  have width : boundaryLength (G := G) (highShore P r s k) = 6 ∨
      boundaryLength (G := G) (highShore P r s k) = 9 := by
    change boundaryLength (G := G) (highShore P r s k) ≤ 9 at upperLength
    omega
  rcases rep.low_exception P r j s bd with regular|⟨p,q,b,w',fan,arr,qh,_,_,rest⟩
  · exact no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep bd faces existsOpp zero many regular
  have qs : s q = !s r := by
    apply Classical.byContradiction
    intro bad
    have sameSide : s q = s r := by
      cases r' : s r <;> cases q' : s q <;> simp_all
    have normal (g : Face G) (low : height P r (corner g) ≤ 6*k) : s g = s r := by
      by_cases eq : g = q
      · exact eq ▸ sameSide
      · exact rest g low eq
    exact no_regular_covered_repaired_bond P r part ac bc cc ra sq separated rep bd faces existsOpp zero many normal
  let S := restoreRoot r s q
  have sr : S r = s r := by simp [S,restoreRoot]
  have old : BoundaryAt S (level P r) k := restore_band P r rep bd qh qs
  have restoredFaces (g : Face G) : S g = !S r ↔ ∃ v ∈ g.val, highShore P r S k v = true := by
    refine ⟨fun sg => ?_,fun ⟨v,vg,hit⟩ => (of_decide_eq_true hit).2 g vg⟩
    apply Classical.byContradiction
    intro missing
    have plateau (v : Fin n) (vg : v ∈ g.val) : level P r v = k := by
      apply le_antisymm
      · apply le_of_not_gt
        intro gt
        exact missing ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level old gt.ne' vg⟩⟩
      · apply le_of_not_gt
        intro lt
        have clash := (low_strict_root P r old lt g vg).symm.trans sg
        cases b : S r <;> simp [b] at clash
    have gr : g ≠ r := by
      intro eq
      rw [eq] at sg
      cases b : S r <;> simp [b] at sg
    have empty := Branch600.flat_occupancy P g (Branch600.initial P r) k
      (fun v vg => by simp [Branch600.initial,plateau v vg])
    rw [Branch600.initial_occ] at empty
    have fEmpty := repaired_occupancy P r rep g
    rw [if_neg gr,add_zero,empty] at fEmpty
    have eq : occupancyQ P F g = occupancyQ P f g := by
      unfold occupancyQ
      congr 1
      exact List.map_congr_left (fun v vg =>
        congrArg (fun a : ℚ => if P.part v then -a else a) (lower v (by rw [plateau v vg]; exact kd)))
    rw [unit,fEmpty] at eq
    split_ifs at eq <;> norm_num at eq
  have late : 6*k < height P r (corner u) := by dsimp [d] at kd; omega
  have shape := restored_negative_or_balanced_six P r rep bd qh qs zero sq (by
    change 6 ≤ boundaryLength (G := G) (highShore P r s k)
    omega)
  have sameHigh : highShore P r S k = highShore P r s k := restored_high_same P r qh
  have neg : charge P S (!S r) = -1 := by
    rcases shape with neg|⟨balanced,six⟩
    · exact neg
    obtain ⟨x,_,xB,_,xp,_,xS,_⟩ := restored_common_peaks P r part ac bc cc qa qb qc ra sq none
      unit rep bd cut fan arr qh qs
    have xs : S x = !S r := by rw [sr]; exact xS
    obtain ⟨v,vg,high⟩ := (restoredFaces x).mp xs
    obtain ⟨g,_,_,cap,gCol⟩ := Disk.cap_of_balanced_six P r sq old balanced (by omega) six separated noThree
    obtain ⟨nd,_,_⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
    have off {l} (hb : l ∈ B) : l ∉ A := fun ha => (List.pairwise_append.mp nd).2.2 _ ha _ hb rfl
    have xr : x ≠ r := fun eq => off xB (eq.symm ▸ ra)
    have every := peak_all_high P r old xr xp xs vg high
    have eq : x = g := face_subset_equal (fun y hy => cap y (every y hy))
    let color := Branch600.classColor (G := G) A B
    have col := gCol color (Branch600.classColor_proper part ac bc cc)
    simp [←eq,color,Branch600.classColor,ra,xB,off xB] at col
  have nine : boundaryLength (G := G) (highShore P r S k) = 9 := by
    rw [←sameHigh] at width
    rcases width with six|nine
    · exact False.elim (no_negative_restored_six_of_covered P r sq separated noThree rep bd qh qs late zero
        (by simpa [sr] using neg) (fun g => (restoredFaces g).1) six)
    · exact nine
  have ears : (lowWhites P r S k).card = 2 := by
    have mass := original_ear_mass P r old
    rw [nine,neg] at mass
    omega
  obtain ⟨x,y,xB,yC,x0,y0,xS,yS⟩ :=
    restored_common_peaks P r part ac bc cc qa qb qc ra sq none unit rep bd cut fan arr qh qs
  change S x = !s r at xS
  change S y = !s r at yS
  have rx : r ≠ x := fun eq => by
    rw [←eq,sr] at xS
    cases b : s r <;> simp [b] at xS
  have ry : r ≠ y := fun eq => by
    rw [←eq,sr] at yS
    cases b : s r <;> simp [b] at yS
  obtain ⟨_,_,disj⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have xy : x ≠ y := fun eq => disj _ (List.mem_append_right _ xB) _ yC (congrArg Subtype.val eq)
  have connected := separate_fraction_two_ear_nine_connected P r part ac bc cc qa qb qc ra sq none
    vw cv cw rx ry xy x0 y0 old ears.ge nine noThree
  have regular (g : Face G) : arity P r g < 2 := by
    apply Classical.byContradiction
    intro bad
    have gm : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [none] at gm
  exact fractional_negative_nine_adjacent P r part ac bc cc ra sq separated rep bd
    late qh qs zero regular nine neg ears connected

#print axioms no_separate_fraction_bond_last_lower
end HeZhang.FacialMap.Sphere.Branch222
