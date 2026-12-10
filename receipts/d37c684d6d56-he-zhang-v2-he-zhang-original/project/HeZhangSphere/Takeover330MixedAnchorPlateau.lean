import HeZhangSphere.Takeover330MixedAnchorPorts

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private inward_nat_mono plateauBlacks plateau_mass from HeZhangSphere.Branch330FractionalBondsUpper
open private mixed_inward_value mixed_inward_keeps_shift from HeZhangSphere.Parallel330MixedHigh

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem strict_of_mixed_value {S : Face G → Bool} {H : Fin n → ℚ} {k : ℚ}
    (cut : MixedLevelCut H S k) {v : Fin n} (off : H v ≠ k) {g : Face G} (vg : v ∈ g.val) :
    Strict S (S g) v := by
  classical
  let p (x : Fin n) : ℕ := if H x = k then 0 else 1
  have bd : BoundaryAt S p 0 := fun e cr => by simp [p,(cut e cr).1,(cut e cr).2]
  exact strict_off_level bd (by simp [p,off] : p v ≠ 0) vg

/-- A moved black port at the end of a level edge has its source
on one of the two incident faces of that edge. -/
theorem moved_port_source_side
    {a t u g d : Face G} {b y v : Fin n} {k : ℕ}
    (mv : Inward P r a t b y) (bk : level P r b = k+1)
    (vk : level P r v = k) (vb : b ∈ G.neighbors v)
    (vu : v ∈ u.val) (vg : v ∈ g.val) (vd : v ∈ d.val)
    (bu : b ∉ u.val)
    (gu : g ≠ u) (du : d ≠ u) (gd : g ≠ d) : a = g ∨ a = d := by
  classical
  have outside : y ∉ a.val := ((mv.tips P r a).1.mpr rfl).2
  have yk := mv.flat.symm.trans bk
  have vy : v ≠ y := by intro eq; rw [eq,yk] at vk; omega
  have va : v ∈ a.val := by
    by_contra vOff
    exact vy (next_white_unique mv.start.onFace (G.symmetric _ _ vb) mv.across vOff outside)
  rcases triangle_faces vu vg vd gu.symm du.symm gd va with eq|eq|eq
  · exact (bu (eq.symm ▸ mv.start.onFace)).elim
  · exact .inl eq
  · exact .inr eq

private theorem moved_white_unique
    {arm : Fin n → ℚ} {k : ℕ} {b y v : Fin n} {a t : Face G}
    (mv : Inward P r a t b y) (vals : ∀ v, level P r v = k+1 →
      arm v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    (vk : level P r v = k+1) (vw : P.part v = true)
    (moved : arm v ≠ initial P r v) : v = y := by
  by_contra vy
  have vb : v ≠ b := fun eq => by simp [eq,mv.start.black] at vw
  exact moved (by simp [vals v vk,vb,vy])

/-- At a lowered white tip both other black neighbors stay above
the projected cut. The other arm's black tip has only one neighbor
in its own band, namely its own paired white. -/
theorem moved_white_two_high_neighbors
    {h z : Fin n → ℚ} (other : InwardBands P r z)
    (disj : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {k : ℕ} {S : Face G → Bool}
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) S (k : ℚ))
    {a t : Face G} {b y : Fin n}
    (mv : Inward P r a t b y) (bk : level P r b = k+1)
    (vals : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    (pure : Strict S (!S r) y) :
    ∃ i j : Fin n, i ≠ j ∧ i ∈ G.neighbors y ∧ j ∈ G.neighbors y ∧
      ((k : ℚ) < Branch222.combine (initial P r) h z i ∧ Strict S (!S r) i) ∧
      ((k : ℚ) < Branch222.combine (initial P r) h z j ∧ Strict S (!S r) j) := by
  classical
  let H := Branch222.combine (initial P r) h z
  have yk := mv.flat.symm.trans bk
  have byNe : b ≠ y := unequal G (dartOf G mv.across)
  have zFix : z y = initial P r y := (disj y).resolve_left (by rw [vals y yk]; simp [byNe.symm])
  have leg {i : Fin n} (yi : i ∈ G.neighbors y) (ib : i ≠ b) :
      (k : ℚ) < H i ∧ Strict S (!S r) i := by
    have ik := (mv.whiteLegs i yi ib).trans yk
    have iy : i ≠ y := fun eq => (G.simple y).2 (eq ▸ yi)
    have iBlack : P.part i = false := by simp [P.cross _ _ yi,mv.white]
    have hi : h i = initial P r i := by simp [vals i ik,ib,iy]
    have zi : z i = initial P r i := by
      rcases other (k+1) with fixed|⟨a',t',b',w',mv',bb,ww,values⟩
      · exact fixed i ik
      have yw : y ≠ w' := by
        intro eq
        have yb : y ≠ b' := fun e => by have col := mv.white; simp [e,mv'.start.black] at col
        have h := values y yk
        simp only [if_neg yb,if_pos eq,sub_zero,zFix] at h
        linarith
      have iw : i ≠ w' := fun eq => by simp [eq,mv'.white] at iBlack
      have ib' : i ≠ b' := by
        intro eq
        have step := mv'.blackLegs y (eq ▸ G.symmetric _ _ yi) yw
        omega
      simp [values i ik,iw,ib']
    have high : (k : ℚ) < H i := by simp [H,Branch222.combine,hi,zi,initial,ik,Nat.cast_add]
    obtain ⟨g,_,_,yg,ig,_,_⟩ := edge_faces yi
    exact ⟨high,pure g yg ▸ strict_of_mixed_value cut high.ne' ig⟩
  obtain ⟨i,j,yi,yj,ij,ib,jb⟩ := two_other_primal_neighbors (G.symmetric _ _ mv.across)
  exact ⟨i,j,ij,yi,yj,leg yi ib,leg yj jb⟩

/-- The strict plateau mass of a negative projected cut accounts
for every ordinary ear and every lowered white. The moved port
cancels against its black companion, and an ordinary ear can be
charged to a different strict black. -/
theorem mixed_negative_plateau_of_port
    {h z : Fin n → ℚ} (ah : InwardBands P r h) (az : InwardBands P r z)
    (disj : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {S : Face G → Bool} {k : ℕ} {p : Fin n → ℕ}
    (cast : ∀ v, (p v : ℚ) = Branch222.combine (initial P r) h z v)
    (bin : Binary P (Branch222.combine (initial P r) h z))
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) S (k : ℚ))
    (neg : charge P S (!S r) = -1)
    {a t : Face G} {b y : Fin n} (port : Inward P r a t b y)
    (bk : level P r b = k+1)
    (vals : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    (aFar : S a = !S r)
    (earCap : (Branch411.ordinaryEars P r S k).card ≤ 1)
    (earBlack : ∀ v ∈ Branch411.ordinaryEars P r S k, ∃ i : Fin n, i ≠ b ∧
      i ∈ inwardPlateauBlacks P r p S k) :
    let R := highPart p S (!S r) k
    3 ∣ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≤ 6 ∧
    (6 ≤ boundaryLength (G := G) R →
      ∃ v, level P r v = k+1 ∧ p v = k ∧ P.part v = true ∧ Strict S (!S r) v) := by
  classical
  let H := Branch222.combine (initial P r) h z
  let R := highPart p S (!S r) k
  let W := plateauWhites P p S (!S r) k
  let B := inwardPlateauBlacks P r p S k
  let E := Branch411.ordinaryEars P r S k
  change 3 ∣ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≤ 6 ∧
    (6 ≤ boundaryLength (G := G) R →
      ∃ v, level P r v = k+1 ∧ p v = k ∧ P.part v = true ∧ Strict S (!S r) v)
  change ∀ v, (p v : ℚ) = H v at cast
  obtain ⟨low,cornerLow⟩ := mixed_inward_low_shore P r ah az disj rfl cut
  have ge (v : Fin n) (pure : Strict S (!S r) v) : k ≤ p v := by
    apply le_of_not_gt
    intro lt
    obtain ⟨L⟩ := link_exists (G := G) v
    have hv : H v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
    have bad := (low v hv _ (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases co : S r <;> simp [co] at bad
  have bd : BoundaryAt S p k := fun e cr =>
    ⟨by exact_mod_cast ((cast _).trans (cut e cr).1),by exact_mod_cast ((cast _).trans (cut e cr).2)⟩
  have mass := plateau_mass P r p (inward_nat_mono P cast bin) bd ge
  change 3*((W.card : ℤ) - B.card - charge P S (!S r)) = (boundaryLength (G := G) R : ℤ) at mass
  rw [neg] at mass
  have div : 3 ∣ boundaryLength (G := G) R :=
    ⟨((W.card : ℤ) - B.card + 1).toNat,by omega⟩
  have specs {v : Fin n} (mem : v ∈ W) :
      P.part v = true ∧ p v = k ∧ Strict S (!S r) v := (Finset.mem_filter.mp mem).2
  have classify {v : Fin n} (mem : v ∈ W) :
      v ∈ E ∨ level P r v = k+1 ∧ H v ≠ initial P r v := by
    obtain ⟨white,atK,pure⟩ := specs mem
    by_cases vk : level P r v = k
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,vk.le,white⟩,?_⟩
      intro g vg
      apply lt_of_not_ge
      intro le
      have bad := (cornerLow g le).symm.trans (pure g vg)
      cases co : S r <;> simp [co] at bad
    · right
      have hv : H v = (k : ℚ) := (cast v).symm.trans (by rw [atK])
      have range : H v = initial P r v ∨ H v = initial P r v-1 := mixed_inward_value P r ah az disj v
      rcases range with fixed|down
      · exact (vk (by rw [fixed,initial] at hv; exact_mod_cast hv)).elim
      · have j : (level P r v : ℚ) = (k : ℚ)+1 := by unfold initial at down; linarith
        exact ⟨by exact_mod_cast j,by linarith⟩
  have boundW : (W.erase y).card ≤ E.card + 1 := by
    have sub {Z : Finset (Fin n)} (hitZ : ∀ v, P.part v = true → level P r v = k+1 →
        z v ≠ initial P r v → v ∈ Z) : W.erase y ⊆ E ∪ Z := by
      intro v mem
      obtain ⟨vy,vW⟩ := Finset.mem_erase.mp mem
      rcases classify vW with ear|⟨vk,move⟩
      · exact Finset.mem_union_left _ ear
      have fix : h v = initial P r v := by
        apply Classical.byContradiction
        intro changed
        exact vy (moved_white_unique P r port vals vk (specs vW).1 changed)
      have dz : z v ≠ initial P r v := fun eq => move (by simp [H,Branch222.combine,fix,eq])
      exact Finset.mem_union_right _ (hitZ v (specs vW).1 vk dz)
    rcases az (k+1) with fixed|⟨a',t',b',w',mv',bb,ww,atBand⟩
    · have cap : W.erase y ⊆ E ∪ ∅ := sub (fun v _ vk move => (move (fixed v vk)).elim)
      have h := (Finset.card_le_card cap).trans (Finset.card_union_le _ _)
      simp at h
      omega
    · have cap : W.erase y ⊆ E ∪ {w'} := sub
        (fun v vw vk move => Finset.mem_singleton.mpr (moved_white_unique P r mv' atBand vk vw move))
      exact (Finset.card_le_card cap).trans (by simpa using Finset.card_union_le E {w'})
  have portBlack (white : y ∈ W) : b ∈ B := by
    have yFar := (specs white).2.2
    have bFar : Strict S (!S r) b := by
      intro g bg
      by_cases yg : y ∈ g.val
      · exact yFar g yg
      · exact (((port.tips P r g).1.mp ⟨bg,yg⟩).symm) ▸ aFar
    have byNe : b ≠ y := unequal G (dartOf G port.across)
    have shift : h b = initial P r b - 1 := by simp [vals b bk,byNe]
    have hval := (cast b).trans (mixed_inward_keeps_shift P r disj shift)
    rw [initial,bk,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hval
    have pk : p b = k := by exact_mod_cast hval
    simp [B,inwardPlateauBlacks,plateauBlacks,port.start.black,pk,bFar]
  have net : (W.card : ℤ) - B.card ≤ 1 := by
    by_cases yW : y ∈ W
    · have bB := portBlack yW
      rw [Finset.card_erase_of_mem yW] at boundW
      by_cases eEmpty : E = ∅
      · rw [eEmpty,Finset.card_empty] at boundW
        have blackCount : 0 < B.card := Finset.card_pos.mpr ⟨b,bB⟩
        have w := Finset.card_pos.mpr ⟨y,yW⟩
        omega
      · obtain ⟨v,mem⟩ := Finset.nonempty_iff_ne_empty.mpr eEmpty
        obtain ⟨i,ib,iB⟩ := earBlack v mem
        have two : 1 < B.card := Finset.one_lt_card.mpr ⟨i,iB,b,bB,ib⟩
        have w := Finset.card_pos.mpr ⟨y,yW⟩
        change E.card ≤ 1 at earCap
        omega
    · rw [Finset.erase_eq_of_not_mem yW] at boundW
      by_cases eEmpty : E = ∅
      · rw [eEmpty,Finset.card_empty] at boundW
        omega
      · obtain ⟨v,mem⟩ := Finset.nonempty_iff_ne_empty.mpr eEmpty
        obtain ⟨i,_,iB⟩ := earBlack v mem
        have blackCount : 0 < B.card := Finset.card_pos.mpr ⟨i,iB⟩
        change E.card ≤ 1 at earCap
        omega
  refine ⟨div,by omega,fun lower => ?_⟩
  apply Classical.byContradiction
  intro none
  have only : W ⊆ E := by
    intro v mem
    rcases classify mem with ear|⟨vk,_⟩
    · exact ear
    · obtain ⟨vw,atK,pure⟩ := specs mem
      exact (none ⟨v,vk,atK,vw,pure⟩).elim
  have cap := Finset.card_le_card only
  change E.card ≤ 1 at earCap
  by_cases eEmpty : E = ∅
  · rw [eEmpty,Finset.card_empty] at cap
    omega
  · obtain ⟨v,mem⟩ := Finset.nonempty_iff_ne_empty.mpr eEmpty
    obtain ⟨i,_,iB⟩ := earBlack v mem
    have blackCount : 0 < B.card := Finset.card_pos.mpr ⟨i,iB⟩
    omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.moved_port_source_side
#print axioms HeZhang.FacialMap.Sphere.Branch330.moved_white_two_high_neighbors
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_negative_plateau_of_port
