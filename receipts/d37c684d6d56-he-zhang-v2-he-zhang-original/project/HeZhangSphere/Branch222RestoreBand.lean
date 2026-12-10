import HeZhangSphere.Branch222TerminalCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Restore a missed repaired band to an original level cut by putting
its one exceptional low face back on the root shore. The corrected
boundary can run through the raised white center of the incoming move.
The restored boundary is entirely at the original level. -/
theorem restore_band {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r) :
    let s' (g : Face G) := if g = q then s r else s g
    BoundaryAt s' (level P r) (j+1) := by
  classical
  dsimp only
  let s' (g : Face G) := if g = q then s r else s g
  have qr : q ≠ r := fun eq => by have h := qh; rw [eq,root_height] at h; omega
  have sideNe : s q ≠ s r := by cases x : s r <;> simp [opp,x]
  have lowF {g v} (vg : v ∈ (g : Face G).val) (side : s g = !s r) : (j : ℚ)+1 ≤ f v := by
    by_contra! lower
    have e := (rep.low_shore P r j s cut v lower g vg).symm.trans side
    cases a : s r <;> simp [a] at e
  have ge {v} (vq : v ∈ q.val) : j ≤ level P r v := by
    have pay := lowF vq opp
    rcases rep.range P r v with e|e <;> unfold Branch411.initial at e
    · have b : (j : ℚ) ≤ level P r v := by linarith
      exact_mod_cast b
    · have b : (j : ℚ) ≤ level P r v := by linarith
      exact_mod_cast b
  obtain ⟨y,yq,yl⟩ := lower_incident_center P r qr
  have yj : level P r y = j := by
    have ge := ge yq
    unfold level at *
    omega
  have yChanged : f y ≠ Branch411.initial P r y := by
    have b := lowF yq opp
    intro eq
    rw [eq,Branch411.initial,yj] at b
    linarith
  rcases rep.band P r j with still|⟨p,q',u,z,fan,arr,ul,zl,chg⟩
  · exact False.elim (yChanged (still _ yj))
  have rootU : Strict s (s r) u := by
    intro g ug
    obtain ⟨x,tx,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp g.property) fan.2.1 ug
    have adj := touch_adj (List.mem_toFinset.mp p.property) tx
    have xu : x ≠ u := (unequal G (dartOf G adj)).symm
    have xz : x ≠ z := fun e => arr.leftOld (e ▸ (touch_ends tx).2)
    obtain ⟨lu,_,same,_⟩ := arrival_levels P r fan arr
    have xj := (same x adj xz).trans (lu.symm.trans ul)
    have unchanged : f x = Branch411.initial P r x := by simpa [xu,xz] using chg x xj
    exact rep.low_shore P r j s cut x (by rw [unchanged,Branch411.initial,xj]; linarith) g (touch_ends tg).2
  have onZ {g : Face G} (zg : z ∈ g.val) (gq : g ≠ q') : s g = s r :=
    rootU g (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg gq)
  have yu : y ≠ u := fun e => sideNe (rootU q (e ▸ yq))
  have yz : y = z := by
    by_contra h
    exact yChanged (by simpa [yu,h] using chg y yj)
  subst y
  have qeq : q = q' := Classical.byContradiction (fun neq => sideNe (onZ yq neq))
  subst q'
  have qLevel {v} (vq : v ∈ q.val) (vz : v ≠ z) : level P r v = j+1 := by
    have rad := height_of_radius P r vq
    have lowV := ge vq
    have top : level P r v ≤ j+1 := by
      unfold level
      cases black : P.part v <;> simp [phase,black] at rad <;> omega
    by_contra low
    have vj : level P r v = j := by omega
    have vu : v ≠ u := fun e => arr.leftNew (e ▸ vq)
    have old : f v = Branch411.initial P r v := by simpa [vu,vz] using chg v vj
    have money := lowF vq opp
    rw [old,Branch411.initial,vj] at money
    linarith
  have atLevel {v} (fv : f v = (j : ℚ)+1) (vu : v ≠ u) (vz : v ≠ z) : level P r v = j+1 := by
    rcases rep.range P r v with val|val
    · change f v = (level P r v : ℚ) at val
      exact_mod_cast val.symm.trans fv
    · change f v = (level P r v : ℚ)+1 at val
      have jv : level P r v = j := by exact_mod_cast (show (level P r v : ℚ) = j by linarith)
      have old : f v = Branch411.initial P r v := by simpa [vu,vz] using chg v jv
      rw [Branch411.initial] at old
      linarith
  intro e diff
  change s' (left G e) ≠ s' (right G e) at diff
  have occupies {v} (ve : atVertex v e) : v ∈ (left G e).val ∧ v ∈ (right G e).val :=
    ⟨endpoints_on_face ve (by simp [sides]),endpoints_on_face ve (by simp [sides])⟩
  have noU {v} (ve : atVertex v e) : v ≠ u := by
    rintro rfl
    obtain ⟨l,d⟩ := occupies ve
    apply diff
    simp [s',rootU _ l,rootU _ d]
  have noZ {v} (ve : atVertex v e) : v ≠ z := by
    intro eq
    obtain ⟨l,d⟩ := occupies (eq ▸ ve)
    have root {g : Face G} (zg : z ∈ g.val) : s' g = s r := by
      by_cases gq : g = q
      · simp [s',gq]
      · simp [s',gq,onZ zg gq]
    exact diff ((root l).trans (root d).symm)
  by_cases l : left G e = q
  · exact ⟨qLevel (l ▸ (occupies (.inl rfl)).1) (noZ (.inl rfl)),
      qLevel (l ▸ (occupies (.inr rfl)).1) (noZ (.inr rfl))⟩
  by_cases d : right G e = q
  · exact ⟨qLevel (d ▸ (occupies (.inl rfl)).2) (noZ (.inl rfl)),
      qLevel (d ▸ (occupies (.inr rfl)).2) (noZ (.inr rfl))⟩
  have cross : s (left G e) ≠ s (right G e) := by simpa [s',l,d] using diff
  exact ⟨atLevel (cut e cross).1 (noU (.inl rfl)) (noZ (.inl rfl)),
    atLevel (cut e cross).2 (noU (.inr rfl)) (noZ (.inr rfl))⟩

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- Restoring an exceptional face removes one A face from the modified
shore. Conservation on the restored level forces the terminal saddle to
lie on the nonroot shore, where its original extra load supplies that unit. -/
theorem restored_shore_contains_terminal (ra : r.val ∈ A)
    {k t f} (rep : Repaired P r k t f) (unit : ∀ g, occupancyQ P f g = 1) {s j}
    (cut : MissedLevel (G := G) f j s) {p q : Face G} {u z : Fin n}
    (fan : Fan P r p u) (arr : Arrival P r p u q z)
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r) :
    let S (g : Face G) := if g = q then s r else s g
    S t = !s r := by
  classical
  dsimp only
  let S (g : Face G) := if g = q then s r else s g
  let b := !s r
  let phi := Branch411.initial P r
  have bNe : s r ≠ b := by dsimp [b]; cases s r <;> decide
  have cut' : BoundaryAt S (level P r) (j+1) := restore_band P r rep cut qh opp
  have boundary (e : Edge G) (diff : S (left G e) ≠ S (right G e)) :
      phi (src G e) = (j+1 : ℚ) ∧ phi (dst G e) = (j+1 : ℚ) := by
    obtain ⟨a,d⟩ := cut' e diff
    exact ⟨by simpa [phi,Branch411.initial,a],by simpa [phi,Branch411.initial,d]⟩
  have eqCounts := (unit_shore_counts P f s ((j : ℚ)+1) cut unit part ac bc cc b).1
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have qcol := Branch411.arrival_color P r col proper fan arr
  have qa : q.val ∈ A := by
    by_cases qin : q.val ∈ A
    · exact qin
    by_cases qb : q.val ∈ B
    · have impossible : (1 : ZMod 3) = 0 := by simpa only [col,classColor,if_neg qin,if_pos qb,if_pos ra] using qcol
      exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) impossible)
    · have impossible : (2 : ZMod 3) = 0 := by simpa only [col,classColor,if_neg qin,if_neg qb,if_pos ra] using qcol
      exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) impossible)

  have qb : q.val ∉ B := fun h => (List.pairwise_append.mp (List.pairwise_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1).2.2 _ qa _ h rfl
  change S t = b
  apply Classical.byContradiction
  intro no
  have old (g : Face G) (inc : S g = b) : occupancyQ P phi g = 1 := by
    have gr : g ≠ r := by
      rintro rfl
      simp [S,bNe] at inc
    have gt : g ≠ t := fun eq => no (eq ▸ inc)
    have q' := repaired_occupancy P r rep g
    rw [unit,if_neg gr,if_neg gt,add_zero,sub_zero] at q'
    exact (show occupancyQ P phi g = _ from initial_occ P r g).trans q'.symm
  have mass (X : List (List (Fin n))) (cov : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces) :
      (Branch330.shoreCount S b X : ℚ) = ∑ v, signedValue P (fun x => if Strict S b x then phi x-(j+1) else 0) v := by
    have sum := Branch330.shore_sum P phi (j+1) S b boundary X inside cov
    have per (g : Face G) :
        (if g.val ∈ X ∧ S g = b then occupancyQ P phi g else 0) =
        (if g.val ∈ X ∧ S g = b then (1 : ℚ) else 0) := by
      split
      · next h => exact old g h.2
      · rfl
    simp_rw [per,Finset.sum_boole] at sum
    exact sum
  have ma := mass A ac (fun l m => part.mem_iff.mp (by simp [m]))
  have mb := mass B bc (fun l m => part.mem_iff.mp (by simp [m]))
  have beforeA : Branch330.shoreCount s b A = Branch330.shoreCount S b A + 1 := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = b)
    have n : q ∉ T := by simp [T,S,bNe]
    have eq : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b) = insert q T := by
      ext g
      by_cases qg : g = q
      · subst g; simp [qa,opp,b]
      · simp [qg,T,S]
    change (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)).card = T.card + 1
    rw [eq,Finset.card_insert_of_not_mem n]
  have beforeB : Branch330.shoreCount s b B = Branch330.shoreCount S b B := by
    unfold Branch330.shoreCount
    congr 1
    ext g
    by_cases qg : g = q
    · subst g; simp [qb]
    · simp [S,qg]
  have eq : Branch330.shoreCount S b A = Branch330.shoreCount S b B := by exact_mod_cast ma.trans mb.symm
  omega

#print axioms restored_shore_contains_terminal
#print axioms restore_band
end HeZhang.FacialMap.Sphere.Branch222
