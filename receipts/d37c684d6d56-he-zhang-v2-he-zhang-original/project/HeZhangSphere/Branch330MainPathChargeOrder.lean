import HeZhangSphere.Branch330MainPathLayerOrder
import HeZhangSphere.Branch330MainPathCLinks

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

private theorem positive_ports {P Q : Bipartition G} {r g : Face G}
    (f : CStarFrame P r g A B) (H : CStarHeights f)
    (part : (A ++ B ++ C).Perm G.faces) (gC : g.val ∈ C)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {h : ℕ} (hg : height P r (corner g) = 6*h) :
    MainLayerArc P Q r h f.bIn.other g ∧ MainLayerArc P Q r h g f.aOut.other := by
  obtain ⟨⟨bt,bh⟩,⟨at',ah⟩⟩ := f.oriented_ports part gC step
  have pos {x y : Fin n} (port : RimSide g x y) (hit : selected P r port.edge) :
      0 < load P (layerPotential P r h) port.edge :=
    main_layer_of_selected P r hit (by rw [port.sidesEq]; simp) hg
  exact ⟨⟨f.bIn.edge,pos _ H.bInSelected,bt,bh⟩,f.aOut.edge,pos _ H.aOutSelected,at',ah⟩

/-- If a sliced layer keeps a C face, its last C face is the predecessor
of the removed edge's A end and has exact high charge equal to its
possible contribution from the cut entrance minus one. -/
theorem LayerLinks.last_C_charge {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (step : ∀ e, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    (j : Fin k) (reg : ∀ f : Face G, f ∈ (d.opened j).faces → arity P r f = 1)
    (aA : (tail Q (d.removed j)).val ∈ A) (bB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (t : ℕ) (cut : ∀ g : Face G, path.suffix t g = true ↔
      6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val))
    (miss : ∃ g ∈ (d.opened j).faces, (path.rank g).val < t)
    (keep : ∃ g : Face G, g.val ∈ C ∧ g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val) :
    ∃ (z : Face G) (F : CStarFrame P r z A B), z.val ∈ C ∧
      z ∈ (d.opened j).faces ∧ t ≤ (path.rank z).val ∧
      (path.rank (tail Q (d.removed j))).val = (path.rank z).val+1 ∧
      (path.rank z).val = (path.rank F.bIn.other).val+1 ∧
      faceHighCharge P (path.suffix t) z.val =
        shoreMark (path.suffix t) F.aRise.other * (1-shoreMark (path.suffix t) F.bIn.other) - 1 := by
  classical
  let s := path.suffix t
  let h := j.val+1
  let a := tail Q (d.removed j)
  let b := head Q (d.removed j)
  have above (g : Face G) (hi : 6*h < height P r (corner g)) : s g = true := (cut g).mpr (.inl hi)
  have below (g : Face G) (lo : height P r (corner g) < 6*h) : s g = false := by
    cases gs : s g
    · rfl
    · rcases (cut g).mp gs with hi|⟨gm,_⟩
      · omega
      · have hh := (d.opened j).complete g |>.mp gm; omega
  have incl {g : Face G} (gh : height P r (corner g) = 6*h) :
      s g = true ↔ t ≤ (path.rank g).val := by
    rw [cut]
    change 6*h < height P r (corner g) ∨ g ∈ (d.opened j).faces ∧
      t ≤ (path.rank g).val ↔ _
    rw [gh]
    simp [show g ∈ (d.opened j).faces from (d.opened j).complete g |>.mpr gh]
  have absent (g : Face G) (nr : (path.rank g).val < t) : s g = false := by
    simp [s,EndPath.suffix,not_le_of_gt nr]
  have frame (g : Face G) (gC : g.val ∈ C) :
      ∃ F : CStarFrame P r g A B, CStarHeights F := by
    obtain ⟨R⟩ := saddle_free_C_rim P r part ac bc cc qa qb qc ra sq free gC
    obtain ⟨F⟩ := R.frame part ac bc cc gC
    exact ⟨F,F.heights part ac bc cc qa qb qc ra sq free⟩
  have aA' : a.val ∈ A := aA
  have bB' : b.val ∈ B := bB
  have ne : a ≠ b := fun e => main_A_not_B part aA' (e.symm ▸ bB')
  obtain ⟨z,zm,zrank,out⟩ := d.layer_before_tail path rank j ne
  have zh := (d.opened j).complete z |>.mp zm
  change (path.rank a).val = (path.rank z).val+1 at zrank
  have endpoint := out
  obtain ⟨e,_,tz,ha⟩ := endpoint
  have seq := step e
  rw [tz,ha,(main_class_A_iff (B := B)).mpr aA] at seq
  have zcol : classColor A B z = 2 := (by decide : ∀ c : ZMod 3, 0 = c+1 → c = 2) _ seq
  have zC := (main_class_C_iff part).mp zcol
  obtain ⟨g,gC,gm,gHigh⟩ := keep
  have gMax := d.layer_tail_rank path rank j gm
  change (path.rank g).val ≤ (path.rank a).val at gMax
  have gNe : g ≠ a := fun e => (main_C_not_AB part gC).1 (e.symm ▸ aA)
  have gRankNe : (path.rank g).val ≠ (path.rank a).val := fun e => gNe (path.rank.injective (Fin.ext e))
  have zs : s z = true := (incl zh).mpr (by omega)
  obtain ⟨F,H⟩ := frame z zC
  obtain ⟨input,output⟩ := positive_ports F H part zC step zh
  have aeq : F.aOut.other = a :=
    output.head_unique orient (reg z zm) zh out
  have aHigh : s F.aOut.other = true := by
    rw [aeq]
    exact (incl (by rw [←aeq,H.aOut,zh])).mpr (by omega)
  have bLow : s F.bDrop.other = false := by
    rcases H.bDrop with flat|drop
    · obtain ⟨_,next⟩ := F.flat_links H part ac bc cc qa qb qc ra sq free step zh
      have hz := (d.opened j).complete F.bDrop.other |>.mpr (flat.trans zh)
      have maxB := d.layer_tail_rank path rank j hz
      change (path.rank F.bDrop.other).val ≤ (path.rank a).val at maxB
      have ord := d.layer_arc_order path orient rank j reg rem (next (flat.trans zh))
      have endEq := ord.resolve_left (fun e => by rw [aeq] at e; omega)
      obtain ⟨m,mm,mlt⟩ := miss
      have minB := d.layer_head_rank path rank j mm
      change (path.rank b).val ≤ (path.rank m).val at minB
      have lastB : b = F.bDrop.other := endEq.2
      rw [←lastB]
      exact absent b (by omega)
    · exact below _ (by omega)
  have ord := d.layer_arc_order path orient rank j reg rem input
  have pre := ord.resolve_right (fun h => (main_C_not_AB part zC).2 (h.2 ▸ bB))
  have zhigh := (incl zh).mp zs
  refine ⟨z,F,zC,zm,zhigh,zrank,pre,?_⟩
  change faceHighCharge P s z.val = shoreMark s F.aRise.other * (1-shoreMark s F.bIn.other)-1
  rw [F.charge_cases H part s h above below,if_pos zh]
  have sm : shoreMark s z = 1 := by simp [shoreMark,zs]
  have am : shoreMark s F.aOut.other = 1 := by simp [shoreMark,aHigh]
  have bm : shoreMark s F.bDrop.other = 0 := by simp [shoreMark,bLow]
  rw [sm,am,bm]
  ring

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.last_C_charge
