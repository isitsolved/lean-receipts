import HeZhangSphere.Branch330FractionalBondsRim
import HeZhangSphere.Branch411DoubleCutPrefixes

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411 Disk
open private root_class_of_color from HeZhangSphere.Branch330FractionalBondsRollback
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem edge_not_third {e : Edge G} {u v w : Fin n}
    (uE : atVertex u e) (vE : atVertex v e) (uv : u ≠ v) (wu : w ≠ u) (wv : w ≠ v) :
    ¬atVertex w e := by
  intro wE
  rcases uE with uE|uE <;> rcases vE with vE|vE <;> rcases wE with wE|wE
  all_goals first
    | exact uv (uE.symm.trans vE)
    | exact wu (wE.symm.trans uE)
    | exact wv (wE.symm.trans vE)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
include part ac bc cc

/-- The two negative wings on a nine-edge band start the ribbon sweep
between its actual source rays. The sweep ends at a square adjacent
to the root. -/
theorem fractional_negative_nine_adjacent_at {s : Face G → Bool} {j m : ℕ} {u q : Face G}
    {f : Fin n → ℚ} (ra : r.val ∈ A) (sq : r.val.length = 4) (isolated : ¬Disk.AdjacentSquares G)
    (rep : Repaired P r m u f) (cut : MissedLevel (G := G) f j s)
    (late : 6*(j+1) < height P r (corner u)) (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (zero : charge P s (!s r) = 0) (reg : ∀ g : Face G, height P r (corner g) = 6*(j+1+1) → arity P r g < 2)
    (nine : boundaryLength (G := G) (highShore P r (restoreRoot r s q) (j+1)) = 9)
    (negative : charge P (restoreRoot r s q) (!restoreRoot r s q r) = -1)
    (other : (lowWhites P r (restoreRoot r s q) (j+1)).card = 2)
    (conn : (Disk.shoreGraph G (highShore P r (restoreRoot r s q) (j+1))).Preconnected) : False := by
  classical
  let h := j+1
  let S := restoreRoot r s q
  let R := highShore P r S h
  have ss : S r = s r := by simp [S,restoreRoot]
  have negative' : charge P (fun g => if g = q then s r else s g) (!s r) = -1 := by
    change charge P S (!s r) = -1
    change charge P S (!S r) = -1 at negative
    rwa [ss] at negative
  obtain ⟨oldCut,_⟩ := rep.rollback_exception P r cut qh.le qs
  obtain ⟨_,a,b,z,x₀,x₁,y₀,y₁,fan,arr,bp,zE,x01,x₀q,x₁q,x₀w,x₁w,x₀p,x₁p,bx₀,bx₁,
    x₀y₀,x₁y₁,y₀q,y₁q,_,y₀H,y₁H,_⟩ :=
    Branch222.negative_nine_tip_layout P r sq isolated rep cut qh qs late zero negative' nine
  change z ∈ lowWhites P r S h at zE
  obtain ⟨w,wE,zw⟩ : ∃ w ∈ lowWhites P r S h, z ≠ w := by
    apply Classical.byContradiction
    intro onlyZ
    have sub : lowWhites P r S h ⊆ {z} := by
      intro t ht
      have eq : z = t := not_ne_iff.mp (fun ne => onlyZ ⟨t,ht,ne⟩)
      exact Finset.mem_singleton.mpr eq.symm
    have size := Finset.card_le_card sub
    change (lowWhites P r S h).card = 2 at other
    simp [other] at size
  obtain ⟨o,p,d,b',arm',arr',ds⟩ := fractional_old_ear_arrival P r sq oldCut wE zE zw.symm
  obtain ⟨o',lev,arm,qOld⟩ := every_fan_on_arm P r fan
  have levH : lev = h := by change height P r (corner q) = 6*h at qh; omega
  subst lev
  have distinct : o' ≠ o := by
    intro e
    subst o
    obtain ⟨hp,hb⟩ := arm.deterministic P r arm'
    subst p
    subst b'
    exact zw (next_white_unique fan.2.1 arr.across arr'.across arr.leftOld arr'.leftOld)
  have pq : q ≠ p := doubleCut_fan_distinct_corners P r distinct (by dsimp [h]; omega) arm arm'
  have fan' := arm'.fan P r
  have ph := doubleCut_arm_height P r arm'
  have as : S a = !S r := ((Finset.mem_filter.mp zE).2.2.2) a arr.wedge.1
  have arc := fractional_nine_rim_short_arc_at P r oldCut reg nine conn fan arr qh as fan' arr' ph ds zw
  obtain ⟨i,k,e₁,e₂,e₃,g₁,g₂,g₃,s₁,s₂,s₃,ia,kd,ak,id⟩ := arc
  have side₁ : a ∈ sides e₁ := by rw [s₁]; simp
  have sideI₁ : i ∈ sides e₁ := by rw [s₁]; simp
  have sideK₂ : k ∈ sides e₂ := by rw [s₂]; simp
  have sideD₃ : d ∈ sides e₃ := by rw [s₃]; simp
  have sideK₃ : k ∈ sides e₃ := by rw [s₃]; simp
  have widthA := regular_old_rim_inc_degree_at P r oldCut reg a
  have widthD := regular_old_rim_inc_degree_at P r oldCut reg d
  have widthI := regular_old_rim_inc_degree_at P r oldCut reg i
  have widthK := regular_old_rim_inc_degree_at P r oldCut reg k
  obtain ⟨v,zv,zE₁,vE₁,vH⟩ := doubleCut_ear_gate_end P r oldCut fan arr qh as widthA g₁ side₁
  have zi : z ∈ i.val := Branch222.endpoints_on_face zE₁ sideI₁
  have tx₀ : Touch q.val b x₀ := facial_induced (G.symmetric _ _ bx₀) fan.2.1 x₀q
  have tx₁ : Touch q.val b x₁ := facial_induced (G.symmetric _ _ bx₁) fan.2.1 x₁q
  obtain ⟨iq,x,xChoice,xi⟩ := doubleCut_lip_side_finds_flank P r fan arr ia zi x01 tx₀ tx₁
  obtain ⟨y,tx,xq,xw,xp,xy,yq,yH⟩ :
      ∃ y : Fin n, Touch q.val b x ∧ x ∈ q.val ∧ P.part x = true ∧ Strict s (!s r) x ∧
        y ∈ G.neighbors x ∧ y ∉ q.val ∧ R y = true := by
    rcases xChoice with rfl|rfl
    · exact ⟨y₀,tx₀,x₀q,x₀w,x₀p,x₀y₀,y₀q,y₀H⟩
    · exact ⟨y₁,tx₁,x₁q,x₁w,x₁p,x₁y₁,y₁q,y₁H⟩
  have xz : x ≠ z := fun e => arr.leftOld (e ▸ xq)
  have yi := other_corners_shared xy xq yq xi iq
  have xyI : Touch i.val x y := facial_induced xy xi yi
  have xLevel := Branch222.exceptional_white_level P r rep cut qh qs xq xw xp
  have xLow : R x = false := by simp [R,highShore,highPart,xLevel,h]
  obtain ⟨e,eG,pair⟩ := doubleCut_gate_of_rim (R := R) xyI (by rw [xLow,yH]; decide)
  have xE : atVertex x e := by
    change e.val.val.1 = x ∨ e.val.val.2 = x
    rw [pair]
    unfold edge
    split <;> simp
  have eFirst : e ≠ e₁ := by
    intro eq
    have zv' : z ≠ v := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp a.property) zv))
    have xv : x ≠ v := fun eq => by
      have hit : R v = true := vH
      rw [eq,hit] at xLow
      contradiction
    exact edge_not_third zE₁ vE₁ zv' xz xv (eq ▸ xE)
  have sideI₂ : i ∈ sides e₂ := by rw [s₂]; simp
  have different : e₁ ≠ e₂ := by
    intro eq
    have inside : a ∈ sides e₂ := eq ▸ side₁
    rw [s₂] at inside
    simp [Ne.symm ia,ak] at inside
  let I := (gateEdges G R).filter (fun e => i ∈ sides e)
  have both : ({e₁,e₂} : Finset (Edge G)) ⊆ I := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨g₁,sideI₁⟩
    · exact Finset.mem_filter.mpr ⟨g₂,sideI₂⟩
  have exactSet : ({e₁,e₂} : Finset (Edge G)) = I :=
    Finset.eq_of_subset_of_card_le both (by simpa [I,different] using widthI)
  have eI : e ∈ I := eG
  rw [←exactSet,Finset.mem_insert,Finset.mem_singleton] at eI
  have ee₂ := eI.resolve_left eFirst
  have x₂ : atVertex x e₂ := ee₂ ▸ xE
  have y₂ : atVertex y e₂ := by
    rw [←ee₂]
    change e.val.val.1 = y ∨ e.val.val.2 = y
    rw [pair]
    unfold edge
    split <;> simp
  have xk := Branch222.endpoints_on_face x₂ sideK₂
  have yk := Branch222.endpoints_on_face y₂ sideK₂
  have xyK : Touch k.val x y := facial_induced xy xk yk
  obtain ⟨v',wv',wE₃,v'E₃,v'H⟩ := doubleCut_ear_gate_end P r oldCut fan' arr' ph ds widthD g₃ sideD₃
  have wk := Branch222.endpoints_on_face wE₃ sideK₃
  have vk := Branch222.endpoints_on_face v'E₃ sideK₃
  have wvK : Touch k.val w v' :=
    facial_induced (touch_adj (List.mem_toFinset.mp d.property) wv') wk vk
  let col : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have qA : q.val ∈ A := root_class_of_color r ra (fan_root_color P r col proper fan)
  have pA : p.val ∈ A := root_class_of_color r ra (fan_root_color P r col proper fan')
  have dA : d.val ∈ A := root_class_of_color r ra (arrival_color P r col proper fan' arr')
  have wx : x ≠ w := by
    intro eq
    have pure := (Finset.mem_filter.mp wE).2.2.2
    have bad : s r = !s r := by simpa [S,restoreRoot,ss] using pure q (eq ▸ xq)
    cases b : s r <;> simp [b] at bad
  have wLevel := (Finset.mem_filter.mp wE).2.2.1
  have sameHigh := doubleCut_wing_same_high P r ac oldCut qA pA pq fan' arr' ph xq yq wx
    xw xLevel wLevel xyK wvK yH v'H widthK
  have yd : y ∈ d.val := sameHigh.symm ▸ (touch_ends wv').2
  have qd : q ≠ d := by
    intro eq
    have rise := arr'.unitRise
    rw [←eq] at rise
    change height P r (corner q) = 6*h at qh
    omega
  have xd : x ∉ d.val := fun xd => qd (Subtype.ext (common_vertex_unique (cover_separates ac) qA dA xq xd))
  exact isolated (ribbon_cross_level_adjacent P r part ac bc cc ra sq distinct arm arm' arr arr'
    ⟨xq,yd,xy,yq,xd⟩ tx (sameHigh.symm ▸ wv'))

theorem fractional_negative_nine_adjacent {s : Face G → Bool} {j m : ℕ} {u q : Face G}
    {f : Fin n → ℚ} (ra : r.val ∈ A) (sq : r.val.length = 4) (isolated : ¬Disk.AdjacentSquares G)
    (rep : Repaired P r m u f) (cut : MissedLevel (G := G) f j s)
    (late : 6*(j+1) < height P r (corner u)) (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (zero : charge P s (!s r) = 0) (reg : ∀ g : Face G, arity P r g < 2)
    (nine : boundaryLength (G := G) (highShore P r (restoreRoot r s q) (j+1)) = 9)
    (negative : charge P (restoreRoot r s q) (!restoreRoot r s q r) = -1)
    (other : (lowWhites P r (restoreRoot r s q) (j+1)).card = 2)
    (conn : (Disk.shoreGraph G (highShore P r (restoreRoot r s q) (j+1))).Preconnected) : False :=
  fractional_negative_nine_adjacent_at P r part ac bc cc ra sq isolated rep cut late qh qs
    zero (fun g _ => reg g) nine negative other conn

include qa qb qc

/-- A balanced missed bond of the regular fractional construction
cannot lie strictly below its actual fractional splice. -/
theorem no_fractional_bond_below_separated {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (reg : ∀ g, arity P r g < 2) (hit : ∃ v : Fin n, Critical P r (center v))
    {s : Face G → Bool} {j : ℕ} (below : j+1 < level P r x)
    (cut : MissedLevel (G := G) F j s) (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (zero : charge P s (!s r) = 0) (many : 2 ≤ shoreCount s (!s r) A)
    (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) : False := by
  classical
  obtain ⟨p,pb,pr,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq reg
  obtain ⟨u,q,m,f,rep,bd,late,qh,qs,oldCut,negative,_,_,nine,ears,_⟩ :=
    fractional_below_only_nine P r part ac bc cc data full occ ra sq separate noThree below cut yes no
      zero many tally pb pr slots
  let S := restoreRoot r s q
  let R := highShore P r S (j+1)
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have zl : level P r z = 0 := by
    have rad := height_of_radius P r zr
    cases c : P.part z <;> simp [phase,c,root_height] at rad <;> unfold level <;> omega
  have off : R z = false := by simp [R,highShore,highPart,zl]
  have conn := two_ear_old_nine_connected P r part ac bc cc qa qb qc ra sq slots hit
    oldCut (by omega) nine ⟨z,off⟩ noThree
  exact fractional_negative_nine_adjacent P r part ac bc cc ra sq separate rep bd late qh qs
    zero reg nine negative ears conn

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_negative_nine_adjacent
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_fractional_bond_below_separated
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_negative_nine_adjacent_at
