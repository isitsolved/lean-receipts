import HeZhangSphere.RelayNight222MiddleFloorSuccessorSeeds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_faces_joined from HeZhangSphere.Takeover222CompleteHighProvenance
open private regular_selected_rim_exhaust from HeZhangSphere.Takeover222CompleteLateWhiteRelabel

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def relayNight222_activeSeeds (s : Face G → Bool)
    (j : ℕ) (seeds : Finset (Face G)) : Finset (Face G) := by
  classical
  exact seeds.filter (fun g => ∃ e : Edge G,
    BondEdge s e ∧ selected P r e ∧ oldEdgeLayer P r e = j ∧ g ∈ sides e)

noncomputable def relayNight222_clearSeeds (s : Face G → Bool) (active : Finset (Face G))
    (g : Face G) : Bool := by
  classical
  exact if g ∈ active then !s g else s g

/-- Every successor crossing is removed by changing the labels of the
actual exterior seeds it uses. The other faces keep their labels. -/
theorem RelayBond.toggle_paired_successor_seeds
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (none : saddles P r = ∅) {j H : ℕ} (high : H < 6*j) (earlier : bond.firstLayer < j)
    (upper : ∀ e : Edge G, BondEdge bond.shore e →
      level P r (src G e) ≤ j ∧ level P r (dst G e) ≤ j)
    (seeds : Finset (Face G)) (height' : ∀ g ∈ seeds, height P r (corner g) = 6*j)
    (apart : ∀ g ∈ seeds, ∀ h ∈ seeds, g ≠ h →
      ¬Via (fun z => H < height P r z) (corner g) (corner h))
    (locate : ∀ e : Edge G, BondEdge bond.shore e → selected P r e → oldEdgeLayer P r e = j →
      ∃ g ∈ seeds, ∃ b, HighWedge P r g b ∧ atVertex b e ∧ g ∈ sides e) :
    let active := relayNight222_activeSeeds P r bond.shore j seeds
    let S := relayNight222_clearSeeds bond.shore active
    (∀ e : Edge G, BondEdge S e →
      level P r (src G e) < j ∧ level P r (dst G e) < j) ∧
    ∀ g ∈ active, ∀ x ∈ g.val, j ≤ level P r x →
      P.part x = false ∧ ¬Strict bond.shore (!bond.shore r) x := by
  classical
  let s := bond.shore
  let active := relayNight222_activeSeeds P r s j seeds
  let S := relayNight222_clearSeeds s active
  have pair (e : Edge G) (cross : BondEdge s e) (old : selected P r e) (band : oldEdgeLayer P r e = j) :
      ∃ b d, P.part b = false ∧ atVertex b e ∧ atVertex b d ∧ e ≠ d ∧
        selected P r d ∧ BondEdge s d := by
    obtain ⟨g,gm,b,d,wedge,be,bd,ne,ge,gd,dOld,dCross⟩ := bond.successor_component_pair P r none high seeds height' apart locate cross old band
    exact ⟨b,d,wedge.black,be,bd,ne,dOld,dCross⟩
  have activeData {g : Face G} (on : g ∈ active) :
      ∃ b e d, HighWedge P r g b ∧ atVertex b e ∧ atVertex b d ∧ e ≠ d ∧
        g ∈ sides e ∧ g ∈ sides d ∧ selected P r e ∧ selected P r d ∧ BondEdge s e ∧ BondEdge s d := by
    obtain ⟨gm,e,ec,eo,ej,ge⟩ := Finset.mem_filter.mp on
    obtain ⟨h,hm,b,d,w,be,bd,ne,he,hd,dOld,dCross⟩ := bond.successor_component_pair P r none high seeds height' apart locate ec eo ej
    have eq : g = h := Classical.byContradiction (fun ne =>
      apart g gm h hm ne (selected_faces_joined P r eo (ej.symm ▸ high) ge he))
    subst h
    exact ⟨b,e,d,w,be,bd,ne,ge,hd,eo,dOld,ec,dCross⟩
  have atActive {e : Edge G} {g : Face G} (gm : g ∈ active) (ge : g ∈ sides e)
      (hi : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e)) :
      BondEdge s e ∧ selected P r e ∧ oldEdgeLayer P r e = j := by
    obtain ⟨b,a,d,w,_,_,ne,ga,gd,ao,do',ac,dc⟩ := activeData gm
    have sg := (Finset.mem_filter.mp gm).1
    have hg := height' g sg
    have regular := relayNight222_wedge_regular_of_positive_corner P r none
      (show 0 < height P r (corner g) by omega) w
    obtain ⟨old,band⟩ := relayNight222_successor_seed_high_edge P r regular w hg ge hi
    rcases regular_selected_rim_exhaust P r regular hg ne ao do' ga gd old ge with rfl|rfl
    · exact ⟨ac,old,band⟩
    · exact ⟨dc,old,band⟩
  have noFlat (e : Edge G) (cross : BondEdge s e)
      (hi : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e)) :
      selected P r e ∧ oldEdgeLayer P r e = j := by
    have h := upper e cross
    by_cases old : selected P r e
    · exact ⟨old,by unfold oldEdgeLayer; omega⟩
    · have same : level P r (src G e) = level P r (dst G e) := not_ne_iff.mp old
      exact (bond.no_flat_crossing_at_paired_last_layer P r earlier upper pair cross
        (by omega) (by omega)).elim
  have one (e : Edge G) (sHi : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e)) :
      ¬(left G e ∈ active ∧ right G e ∈ active) := by
    rintro ⟨l,d⟩
    have lm : left G e ∈ sides e := by simp [sides]
    have dm : right G e ∈ sides e := by simp [sides]
    obtain ⟨cross,old,band⟩ := atActive l lm sHi
    have eq : left G e ≠ right G e := fun eq => cross (congrArg s eq)
    exact apart _ (Finset.mem_filter.mp l).1 _ (Finset.mem_filter.mp d).1 eq
      (selected_faces_joined P r old (band.symm ▸ high) lm dm)
  refine ⟨?_,?_⟩
  · intro e cross
    change BondEdge S e at cross
    by_contra! hi
    have hi' : j ≤ level P r (src G e) ∨ j ≤ level P r (dst G e) := by omega
    have lm : left G e ∈ sides e := by simp [sides]
    have dm : right G e ∈ sides e := by simp [sides]
    by_cases l : left G e ∈ active
    · have d : right G e ∉ active := fun d => one e hi' ⟨l,d⟩
      have orig := (atActive l lm hi').1
      have eq : (!s (left G e)) = s (right G e) := by
        change s (left G e) ≠ s (right G e) at orig
        exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ orig
      exact cross (by dsimp [S,relayNight222_clearSeeds]; rw [if_pos l,if_neg d]; exact eq)
    · by_cases d : right G e ∈ active
      · have orig := (atActive d dm hi').1
        have eq : s (left G e) = !s (right G e) := by
          change s (left G e) ≠ s (right G e) at orig
          exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ orig
        exact cross (by dsimp [S,relayNight222_clearSeeds]; rw [if_neg l,if_pos d]; exact eq)
      · have orig : BondEdge s e := by simpa [BondEdge,S,relayNight222_clearSeeds,l,d] using cross
        obtain ⟨old,band⟩ := noFlat e orig hi'
        obtain ⟨g,gm,_,_,_,ge⟩ := locate e orig old band
        have ga : g ∈ active := Finset.mem_filter.mpr ⟨gm,e,orig,old,band,ge⟩
        rcases (show g = left G e ∨ g = right G e by simpa [sides] using ge) with rfl|rfl
        · exact l ga
        · exact d ga
  · intro g gm x xg xHigh
    obtain ⟨b,e,d,wedge,be,bd,ne,ge,gd,eo,do',cross,dc⟩ := activeData gm
    have hg := height' g (Finset.mem_filter.mp gm).1
    have regular := relayNight222_wedge_regular_of_positive_corner P r none
      (show 0 < height P r (corner g) by omega) wedge
    have mod := height_mod P r (center x)
    have gt : height P r (corner g) < height P r (center x) := by
      cases col : P.part x <;> simp [phase,col] at mod <;> unfold level at xHigh <;> omega
    have black : P.part x = false := by
      cases col : P.part x
      · rfl
      · have hit := (high_mem P r).mpr ⟨xg,col,gt⟩
        rw [regular_high_wedge_no_high_white P r regular wedge] at hit
        exact (List.not_mem_nil hit).elim
    have eq := relayNight222_regular_high_black P r regular wedge x xg black gt
    subst x
    refine ⟨black,fun strict => cross ?_⟩
    exact (strict _ (endpoints_on_face be (by simp [sides]))).trans
      (strict _ (endpoints_on_face be (by simp [sides]))).symm

#print axioms RelayBond.toggle_paired_successor_seeds

end HeZhang.FacialMap.Sphere.Branch222
