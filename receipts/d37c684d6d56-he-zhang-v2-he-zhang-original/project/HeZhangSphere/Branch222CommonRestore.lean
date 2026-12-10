import HeZhangSphere.Branch222CommonLower
import HeZhangSphere.Branch222RestoreBand
import HeZhangSphere.Branch222PeakQuota
import HeZhangSphere.Branch222IntegerTerminalSix

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch411 Branch330
open Branch600 (occupancyQ signedValue classColor classColor_proper saddles slots faceArity)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- An exceptional band below a common fractional saddle admits an old
constant-level shore containing both integer peaks. Restoring its A tip
lowers the A count by one, so each of B and C must lose one unit to its
unique original vacancy. -/
theorem restored_common_peaks (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : saddles P r = ∅) {F f : Fin n → ℚ} (unit : ∀ g, occupancyQ P F g = 1)
    {s : Face G → Bool} {j k : ℕ} {u p q : Face G} {b w : Fin n}
    (rep : Repaired P r k u f) (cut : MissedLevel (G := G) f j s) (cutF : MissedLevel (G := G) F j s)
    (fan : Fan P r p b) (arrival : Arrival P r p b q w)
    (heightQ : height P r (corner q) = 6*(j+1)) (opposite : s q = !s r) :
    let S (g : Face G) := if g = q then s r else s g
    ∃ x y : Face G, x.val ∈ B ∧ y.val ∈ C ∧ arity P r x = 0 ∧ arity P r y = 0 ∧
      S x = !s r ∧ S y = !s r := by
  classical
  dsimp only
  let S (g : Face G) := if g = q then s r else s g
  let d := !s r
  have ne : s r ≠ d := by dsimp [d]; cases s r <;> decide
  have actualA (g : List (Fin n)) (ag : g ∈ A) := part.mem_iff.mp (show g ∈ A ++ B ++ C by simp [ag])
  have actualB (g : List (Fin n)) (bg : g ∈ B) := part.mem_iff.mp (show g ∈ A ++ B ++ C by simp [bg])
  have actualC (g : List (Fin n)) (cg : g ∈ C) := part.mem_iff.mp (show g ∈ A ++ B ++ C by simp [cg])
  obtain ⟨_,oneB,oneC,_,size⟩ := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  obtain ⟨xs,xsB,argX⟩ := List.countP_pos_iff.mp (show 0 < slots P r 0 B by omega)
  obtain ⟨ys,ysC,argY⟩ := List.countP_pos_iff.mp (show 0 < slots P r 0 C by omega)
  let x : Face G := ⟨xs,List.mem_toFinset.mpr (actualB xs xsB)⟩
  let y : Face G := ⟨ys,List.mem_toFinset.mpr (actualC ys ysC)⟩
  have xB : x.val ∈ B := xsB
  have yC : y.val ∈ C := ysC
  have ax : arity P r x = 0 := by simpa [x,faceArity,actualB xs xsB] using argX
  have ay : arity P r y = 0 := by simpa [y,faceArity,actualC ys ysC] using argY
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have noAB {l} (a : l ∈ A) (b : l ∈ B) := (List.pairwise_append.mp abnd).2.2 _ a _ b rfl
  have noC {l} (ab : l ∈ A ++ B) (c : l ∈ C) := sep _ ab _ c rfl
  have rx : r ≠ x := fun e => noAB (show x.val ∈ A from e ▸ ra) xB
  have ry : r ≠ y := fun e => noC (List.mem_append_left _ (show y.val ∈ A from e ▸ ra)) yC
  have xy : x ≠ y := fun e => noC (List.mem_append_right _ (show y.val ∈ B from e ▸ xB)) yC
  have total := size.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm
  have old := three_holes P r rx ry xy ax ay none total
  let phi := Branch600.initial P r
  have boundary (e : Edge G) (diff : S (left G e) ≠ S (right G e)) :
      phi (src G e) = (j+1 : ℚ) ∧ phi (dst G e) = (j+1 : ℚ) := by
    obtain ⟨a,b⟩ := restore_band P r rep cut heightQ opposite e diff
    simp [phi,Branch600.initial,a,b]
  let color := classColor (G := G) A B
  have col := arrival_color P r color (classColor_proper part ac bc cc) fan arrival
  have inA : q.val ∈ A := by
    apply Classical.byContradiction
    intro out
    by_cases on : q.val ∈ B
    · have impossible : (1 : ZMod 3) = 0 := by simpa [color,classColor,ra,out,on] using col
      exact (by decide : (1 : ZMod 3) ≠ 0) impossible
    · have impossible : (2 : ZMod 3) = 0 := by simpa [color,classColor,ra,out,on] using col
      exact (by decide : (2 : ZMod 3) ≠ 0) impossible
  have outB : q.val ∉ B := fun h => noAB inA h
  have outC : q.val ∉ C := fun h => noC (List.mem_append_left _ inA) h
  have mass (X : List (List (Fin n))) (cover : CoversOnce X) (actual : ∀ g ∈ X, g ∈ G.faces)
      (full : ∀ g : Face G, g.val ∈ X → S g = d → occupancyQ P phi g = 1) :
      (shoreCount S d X : ℚ) = ∑ v, signedValue P (fun z => if Strict S d z then phi z-(j+1) else 0) v := by
    have sum := shore_sum P phi (j+1) S d boundary X actual cover
    have per (g : Face G) : (if g.val ∈ X ∧ S g = d then occupancyQ P phi g else 0) =
        (if g.val ∈ X ∧ S g = d then (1 : ℚ) else 0) := by
      split
      · next h => exact full _ h.1 h.2
      · rfl
    simp_rw [per,Finset.sum_boole] at sum
    exact sum
  have unitOld (g : Face G) (gr : g ≠ r) (gx : g ≠ x) (gy : g ≠ y) : occupancyQ P phi g = 1 := by
    simpa [phi,Branch600.initial_occ,gr,gx,gy] using old g
  have beforeA : shoreCount s d A = shoreCount S d A + 1 := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = d)
    have no : q ∉ T := by simp [T,S,ne]
    have add : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = d) = insert q T := by
      ext g
      by_cases eq : g = q
      · subst g; simp [inA,opposite,d]
      · simp [eq,T,S]
    change (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = d)).card = T.card + 1
    rw [add,Finset.card_insert_of_not_mem no]
  have before (X : List (List (Fin n))) (out : q.val ∉ X) : shoreCount s d X = shoreCount S d X := by
    unfold shoreCount
    congr 1
    ext g
    by_cases e : g = q
    · subst g; simp [out]
    · simp [S,e]
  have root {g : Face G} (sg : S g = d) : g ≠ r := by
    intro eg
    have eq : S r = s r := by simp [S]
    rw [eg] at sg
    exact ne (eq.symm.trans sg)
  have mA := mass A ac actualA (fun g ga sg => unitOld g (root sg)
    (fun eq => noAB (show x.val ∈ A from eq ▸ ga) xB)
    (fun eq => noC (List.mem_append_left _ (show y.val ∈ A from eq ▸ ga)) yC))
  have equal := unit_shore_counts P F s ((j : ℚ)+1) cutF unit part ac bc cc d
  refine ⟨x,y,xB,yC,ax,ay,?_,?_⟩
  · change S x = d
    apply Classical.byContradiction
    intro missed
    have mB := mass B bc actualB (fun g gb sg => unitOld g (root sg)
      (fun eq => missed (eq ▸ sg)) (fun eq => noC (List.mem_append_right _ (show y.val ∈ B from eq ▸ gb)) yC))
    have eq : shoreCount S d A = shoreCount S d B := by exact_mod_cast mA.trans mB.symm
    have b := before B outB
    omega
  · change S y = d
    apply Classical.byContradiction
    intro missed
    have mC := mass C cc actualC (fun g gc sg => unitOld g (root sg)
      (fun eq => noC (List.mem_append_right _ (show g.val ∈ B from eq.symm ▸ xB)) gc) (fun eq => missed (eq ▸ sg)))
    have eq : shoreCount S d A = shoreCount S d C := by exact_mod_cast mA.trans mC.symm
    have b := before C outC
    omega

omit part ac bc cc qa qb qc in
/-- At a genuinely lower band the original distance covers every face
of the restored nonroot shore, even the two original vacancies. A face
with all rim vertices in the boundary band would still be empty after
the outgoing repair, contradicting unit occupancy of the full candidate. -/
theorem common_restored_high_faces {u i t q : Face G} {F : Fin n → ℚ} (data : CommonBands P r u i t F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {j : ℕ}
    (below : j+3 ≤ height P r (corner u)/6) (cutF : MissedLevel (G := G) F j s)
    (qh : height P r (corner q) = 6*(j+1)) (opposite : s q = !s r)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (it : c i ≠ c t) :
    let S (g : Face G) := if g = q then s r else s g
    ∀ g, S g = !S r ↔ ∃ v ∈ g.val, highShore P r S (j+1) v = true := by
  classical
  dsimp only
  let S (g : Face G) := if g = q then s r else s g
  let R := highShore P r S (j+1)
  obtain ⟨m,f,H,rep,bands,_,_,lower,upper,middle⟩ := data.potentials
  let d := height P r (corner u)/6
  have cut : MissedLevel (G := G) f j s := by
    intro e diff
    have endpoint {v} (value : F v = (j : ℚ)+1) : f v = (j : ℚ)+1 := by
      by_cases lv : level P r v < d
      · exact (lower v lv).symm.trans value
      have base : (j : ℚ)+3 ≤ d := by exact_mod_cast below
      rcases eq_or_lt_of_le (Nat.le_of_not_gt lv) with mid|hi
      · have bound := (middle v mid.symm).1
        change (d : ℚ)-1 ≤ F v at bound
        linarith
      have high : (d : ℚ) ≤ level P r v := by exact_mod_cast hi.le
      have val := bands.range P r c proper it v
      rw [←upper v hi,value,Branch600.initial] at val
      rcases val with val|val <;> linarith
    exact ⟨endpoint (cutF e diff).1,endpoint (cutF e diff).2⟩
  have oldCut : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opposite
  intro g
  refine ⟨fun sg => ?_,fun ⟨v,vg,hit⟩ => (of_decide_eq_true hit).2 g vg⟩
  change S g = !S r at sg
  have gr : g ≠ r := fun e => by rw [e] at sg; cases B : S r <;> simp [B] at sg
  by_contra missing
  have plateau (v : Fin n) (vg : v ∈ g.val) : level P r v = j+1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro gt
      exact missing ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level oldCut gt.ne' vg⟩⟩
    · apply le_of_not_gt
      intro lt
      have root := low_strict_root P r oldCut lt g vg
      have no := root.symm.trans sg
      cases B : S r <;> simp [B] at no
  have gu : g ≠ u := by
    intro eq
    obtain ⟨v,vg⟩ := List.exists_mem_of_length_pos (l := g.val) (by have h := (G.facial _ (List.mem_toFinset.mp g.property)).2; omega)
    have rad := height_of_radius P r vg
    have lv := plateau v vg
    rw [eq] at rad
    unfold level at lv
    cases color : P.part v <;> simp [phase,color] at rad <;> omega
  have oldFlat (v : Fin n) (vg : v ∈ g.val) : Branch600.initial P r v = (j+1 : ℕ) := by
    simp [Branch600.initial,plateau v vg]
  have empty := Branch600.flat_occupancy P g (Branch600.initial P r) (j+1 : ℕ) oldFlat
  rw [Branch600.initial_occ] at empty
  have fEmpty := repaired_occupancy P r rep g
  rw [if_neg gr,if_neg gu,add_zero,sub_zero,empty] at fEmpty
  have same : occupancyQ P F g = occupancyQ P f g := by
    unfold occupancyQ
    congr 1
    exact List.map_congr_left (fun v vg => by
      have bound := plateau v vg
      exact congrArg (fun z : ℚ => if P.part v then -z else z) (lower v (by omega)))
  rw [unit,fEmpty] at same
  norm_num at same

omit part ac bc cc qa qb qc in
private theorem face_subset_equal {g h : Face G} (sub : ∀ v ∈ g.val, v ∈ h.val) : g = h := by
  apply Classical.byContradiction
  intro ne
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  obtain ⟨x,xg⟩ := List.exists_mem_of_length_pos (l := g.val) (by omega)
  obtain ⟨e,_,es⟩ := incident_dual_edge xg (sub x xg) ne
  have all (v : Fin n) (vg : v ∈ g.val) : v ∈ ({src G e,dst G e} : Finset (Fin n)) := by
    obtain ⟨d,dv,ds⟩ := incident_dual_edge vg (sub v vg) ne
    have same := sides_injective (ds.trans es.symm)
    have belongs : atVertex v e := same ▸ dv
    simpa [atVertex,eq_comm] using belongs
  have le := Finset.card_le_card (s := g.val.toFinset) (t := {src G e,dst G e})
    (fun v hv => all v (List.mem_toFinset.mp hv))
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1] at le
  have upper : ({src G e,dst G e} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

omit part ac bc cc qa qb qc in
private theorem peak_all_high {s : Face G → Bool} {h : ℕ} (old : BoundaryAt s (level P r) h)
    {g : Face G} (gr : g ≠ r) (peak : arity P r g = 0) (side : s g = !s r)
    {v} (vg : v ∈ g.val) (high : highShore P r s h v = true) :
    ∀ x ∈ g.val, highShore P r s h x = true := by
  classical
  have band (x : Fin n) (xg : x ∈ g.val) : level P r x + 1 = height P r (corner g)/6 := by
    have lo := Branch600.zero_arity_centers P r gr peak x xg
    have rad := height_of_radius P r xg
    have mod := height_mod P r (corner g)
    simp only [phase] at mod
    unfold level
    cases b : P.part x <;> simp [phase,b] at rad <;> omega
  intro x xg
  have hV := (of_decide_eq_true high).1
  have hx : h < level P r x := by have := band v vg; have := band x xg; omega
  exact decide_eq_true ⟨hx,side ▸ strict_off_level old hx.ne' xg⟩

/-- Far below a common fractional junction, the possible matched
obstruction has a nine-edge restored boundary and charge minus one. A
balanced six-cap cannot contain an original B peak and the negative
six-cut is ruled out by the actual next repair and its short neighbors. -/
theorem common_lower_only_nine (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i t : Face G} {F : Fin n → ℚ} (it : c i ≠ c t) (data : CommonBands P r u i t F)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {j : ℕ}
    (below : j+3 ≤ height P r (corner u)/6) (cut : MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (many : 2 ≤ shoreCount s (!s r) A) :
    ∃ q : Face G, height P r (corner q) = 6*(j+1) ∧ s q = !s r ∧
      let S (g : Face G) := if g = q then s r else s g
      BoundaryAt S (level P r) (j+1) ∧ charge P S (!S r) = -1 ∧
        boundaryLength (G := G) (highShore P r S (j+1)) = 9 := by
  classical
  obtain ⟨m,f,p,q,b,w,rep,bd,fan,arr,opposite,qh,_,width⟩ :=
    common_below_exception P r c proper part ac bc cc ra it data sq unit separated below cut zero hi lo many noThree
  let S (g : Face G) := if g = q then s r else s g
  have rootSide : S r = s r := by simp [S]
  have old := restore_band P r rep bd qh opposite
  have faces := common_restored_high_faces P r data unit below cut qh opposite c proper it
  have late : 6*(j+1) < height P r (corner u) := by omega
  have shape := restored_negative_or_balanced_six P r rep bd qh opposite zero sq (by rcases width with h|h <;> omega)
  have idR : highShore P r S (j+1) = highShore P r s (j+1) := restored_high_same P r qh
  have neg : charge P S (!S r) = -1 := by
    rcases shape with direct|⟨balanced,six⟩
    · exact direct
    obtain ⟨x,y,xB,_,xp,_,xS,_⟩ := restored_common_peaks P r part ac bc cc qa qb qc ra sq none unit rep bd cut fan arr qh opposite
    have xs : S x = !S r := by rw [rootSide]; exact xS
    obtain ⟨v,vg,high⟩ := (faces x).mp xs
    obtain ⟨g,_,_,cap,gCol⟩ := Disk.cap_of_balanced_six P r sq old balanced (by omega) six separated noThree
    obtain ⟨nd,_,_⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
    have off {l} (hb : l ∈ B) : l ∉ A := fun ha => (List.pairwise_append.mp nd).2.2 _ ha _ hb rfl
    have xr : x ≠ r := fun eq => off xB (eq.symm ▸ ra)
    have every := peak_all_high P r old xr xp xs vg high
    have eq : x = g := face_subset_equal (fun y hy => cap y (every y hy))
    let color := classColor (G := G) A B
    have col := gCol color (classColor_proper part ac bc cc)
    have bad : (1 : ZMod 3) = 0 := by simpa [←eq,color,classColor,ra,xB,off xB] using col
    exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) bad)
  have nine : boundaryLength (G := G) (highShore P r S (j+1)) = 9 := by
    rw [←idR] at width
    rcases width with six|nine
    · exact False.elim (no_negative_restored_six_of_covered P r sq separated noThree rep bd qh opposite late zero
        (by simpa [rootSide] using neg) (fun g => (faces g).1) six)
    · exact nine
  exact ⟨q,qh,opposite,old,neg,nine⟩

#print axioms restored_common_peaks
#print axioms common_restored_high_faces
#print axioms common_lower_only_nine
end HeZhang.FacialMap.Sphere.Branch222
