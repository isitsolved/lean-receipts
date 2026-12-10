import HeZhangSphere.Branch330MainPathCLinks

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

private theorem CStarRim.high_black_positions {P : Bipartition G} {r g : Face G}
    (R : CStarRim P r g) {x : Fin n} (xg : x ∈ g.val) (xb : P.part x = false)
    (xh : height P r (corner g) < height P r (center x)) : x = R.x ∨ x = R.y := by
  obtain ⟨_,ww,_⟩ := (high_mem P r).mp R.wUp
  have ring := R.face.mem_iff.mpr xg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ring
  rcases ring with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [ww] at xb
  · exact .inl rfl
  · simp [R.uWhite] at xb
  · exact (not_lt_of_ge R.zLow.le xh).elim
  · simp [R.vWhite] at xb
  · exact .inr rfl

private theorem CStarRim.low_black_position {P : Bipartition G} {r g : Face G}
    (R : CStarRim P r g) {x : Fin n} (xg : x ∈ g.val) (xb : P.part x = false)
    (xh : height P r (center x) < height P r (corner g)) : x = R.z := by
  obtain ⟨_,ww,_⟩ := (high_mem P r).mp R.wUp
  obtain ⟨_,_,hx⟩ := (high_mem P r).mp R.xUp
  obtain ⟨_,_,hy⟩ := (high_mem P r).mp R.yUp
  have ring := R.face.mem_iff.mpr xg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ring
  rcases ring with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [ww] at xb
  · omega
  · simp [R.uWhite] at xb
  · rfl
  · simp [R.vWhite] at xb
  · omega

private theorem face_in_C_at {x : Fin n} (part : (A ++ B ++ C).Perm G.faces) (cc : CoversOnce C) :
    ∃ c : Face G, c.val ∈ C ∧ x ∈ c.val := by
  obtain ⟨f,fC,xf⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange x))
  exact ⟨⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [fC]))⟩,fC,xf⟩

private theorem black_end_of_selected {P : Bipartition G} {r : Face G} {h : ℕ}
    {e : Edge G} (ep : 0 < load P (layerPotential P r h) e)
    {a : Face G} (aSide : a ∈ sides e) :
    ∃ x : Fin n, atVertex x e ∧ P.part x = false ∧ height P r (center x) = 6*h+2 := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have cross := P.cross _ _ adj
  obtain ⟨x,y,xa,ya,xb,yw,xy,ends⟩ :
      ∃ x y : Fin n, atVertex x e ∧ atVertex y e ∧ P.part x = false ∧ P.part y = true ∧
        y ∈ G.neighbors x ∧ (level P r (src G e) = level P r x ∧ level P r (dst G e) = level P r y ∨
          level P r (src G e) = level P r y ∧ level P r (dst G e) = level P r x) := by
    cases sb : P.part (src G e)
    · exact ⟨src G e,dst G e,.inl rfl,.inr rfl,sb,by simpa [sb] using cross,adj,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨dst G e,src G e,.inr rfl,.inl rfl,by simpa [sb] using cross,sb,
        G.symmetric _ _ adj,.inr ⟨rfl,rfl⟩⟩
  have sel : selected P r e := by
    intro eq
    change level P r (src G e) = level P r (dst G e) at eq
    simp [layer_load,eq] at ep
  have gap := level_step r xy xb
  have diff : level P r x ≠ level P r y := by
    intro same
    apply sel
    rcases ends with h|h <;> rw [h.1,h.2,same]
  have gt : level P r y < level P r x := by omega
  have nh := positive_arc_layer P r h ep a aSide
  have sh := selected_at_height P r sel aSide
  have maxEq : max (level P r (src G e)) (level P r (dst G e)) = level P r x := by
    rcases ends with h|h <;> rw [h.1,h.2] <;> omega
  rw [maxEq] at sh
  have xmod := height_mod P r (center x)
  simp [phase,xb] at xmod
  refine ⟨x,xa,xb,?_⟩
  unfold level at sh
  omega

private theorem positive_head_unique {P Q : Bipartition G} {r : Face G} {h : ℕ}
    {a b c : Face G} (orient : Q = P ∨ Q = reverseMainOrientation P)
    (reg : arity P r a = 1) (lev : height P r (corner a) = 6*h)
    (ab : MainLayerArc P Q r h a b) (ac : MainLayerArc P Q r h a c) : b = c := by
  obtain ⟨e,ep,ea,eb⟩ := ab
  obtain ⟨f,fp,fa,fc⟩ := ac
  have rule := regular_layer_ports P r reg lev
  have ex : ∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = a := by
    rcases orient with rfl|rfl
    · exact rule.1
    · simpa using rule.2
  have ef := ex.unique ⟨ep,ea⟩ ⟨fp,fa⟩
  exact eb.symm.trans ((congrArg (head Q) ef).trans fc)

/-- The AB predecessor of a B-in port has a high C on the other side
whenever the current C's rising A neighbor is strictly higher. The high
C has this same AB pair as its two low neighbors. -/
theorem CStarFrame.upper_compensation {P Q : Bipartition G} {r g : Face G}
    (F : CStarFrame P r g A B) (H : CStarHeights F) (orient : Q = P ∨ Q = reverseMainOrientation P)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (gC : g.val ∈ C) (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {a : Face G} (aA : a.val ∈ A) {h : ℕ} (lev : height P r (corner g) = 6*h)
    (reg : arity P r F.bIn.other = 1)
    (higher : height P r (corner g) < height P r (corner F.aRise.other))
    (enter : MainLayerArc P Q r h a F.bIn.other) :
    ∃ c : Face G, c.val ∈ C ∧ height P r (corner c) = 6*(h+1) ∧
      ∃ J : CStarFrame P r c A B, CStarHeights J ∧ J.aDrop.other = a ∧ J.bDrop.other = F.bIn.other := by
  classical
  obtain ⟨e,ep,ea,eb⟩ := enter
  have es : sides e = {a,F.bIn.other} := by rw [main_sides Q e,ea,eb]
  have aSide : a ∈ sides e := by rw [es]; simp
  have bSide : F.bIn.other ∈ sides e := by rw [es]; simp
  have ah := positive_arc_layer P r h ep a aSide
  obtain ⟨x,xe,xb,xh⟩ := black_end_of_selected ep aSide
  have both (f : Face G) (hf : f ∈ sides e) : x ∈ f.val := by
    obtain ⟨l,r⟩ := side_contains (f := f) hf
    rcases xe with rfl|rfl <;> assumption
  have xa : x ∈ a.val := both a aSide
  have xB : x ∈ F.bIn.other.val := both _ bSide
  obtain ⟨c,cC,xc⟩ := face_in_C_at (x := x) part cc
  obtain ⟨R⟩ := saddle_free_C_rim P r part ac bc cc qa qb qc ra sq free cC
  obtain ⟨J⟩ := R.frame part ac bc cc cC
  have K := J.heights part ac bc cc qa qb qc ra sq free
  have xr := height_of_radius P r xc
  simp [phase,xb] at xr
  have cHigh : height P r (corner c) = 6*(h+1) := by
    by_cases flat : height P r (corner c) = 6*h
    · exfalso
      have up : height P r (corner c) < height P r (center x) := by omega
      rcases J.rim.high_black_positions xc xb up with jx|jy
      · have shares : J.bIn.other = F.bIn.other :=
          Subtype.ext (common_vertex_unique (cover_separates bc) J.bInB F.bInB
            J.bIn.xOther (jx ▸ xB))
        obtain ⟨⟨t₁,h₁⟩,_⟩ := J.oriented_ports part cC step (Q := Q)
        obtain ⟨⟨t₂,h₂⟩,_⟩ := F.oriented_ports part gC step (Q := Q)
        have in₁ : MainLayerArc P Q r h F.bIn.other c :=
          ⟨J.bIn.edge,main_layer_of_selected P r K.bInSelected (by rw [J.bIn.sidesEq]; simp) flat,
            t₁.trans shares,h₁⟩
        have in₂ : MainLayerArc P Q r h F.bIn.other g :=
          ⟨F.bIn.edge,main_layer_of_selected P r H.bInSelected (by rw [F.bIn.sidesEq]; simp) lev,t₂,h₂⟩
        have cg := positive_head_unique orient reg (H.bIn.trans lev) in₁ in₂
        have xg := cg ▸ xc
        have gh : height P r (corner g) < height P r (center x) := by omega
        rcases F.rim.high_black_positions xg xb gh with fx|fy
        · have aeq := Subtype.ext (common_vertex_unique (cover_separates ac) F.aRiseA aA
            F.aRise.yOther (fx ▸ xa))
          rw [aeq,ah,lev] at higher
          omega
        · have beq := Subtype.ext (common_vertex_unique (cover_separates bc) F.bRiseB F.bInB
            F.bRise.xOther (fy ▸ xB))
          have rise := H.bRise
          rw [beq,H.bIn] at rise
          omega
      · have beq := Subtype.ext (common_vertex_unique (cover_separates bc) J.bRiseB F.bInB
          J.bRise.xOther (jy ▸ xB))
        have rise := K.bRise
        rw [beq,H.bIn,lev,flat] at rise
        omega
    · omega
  have low : height P r (center x) < height P r (corner c) := by omega
  have xz := J.rim.low_black_position xc xb low
  have aa := Subtype.ext (common_vertex_unique (cover_separates ac) J.aDropA aA
    J.aDrop.yOther (xz ▸ xa))
  have bb := Subtype.ext (common_vertex_unique (cover_separates bc) J.bDropB F.bInB
    J.bDrop.xOther (xz ▸ xB))
  exact ⟨c,cC,cHigh,J,K,aa,bb⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.upper_compensation
