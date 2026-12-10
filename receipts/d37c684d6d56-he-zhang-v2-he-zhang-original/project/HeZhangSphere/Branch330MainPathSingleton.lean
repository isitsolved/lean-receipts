import HeZhangSphere.Branch330MainPathSingletonCharge
import HeZhangSphere.Branch330MainPathRhombus
import HeZhangSphere.ParallelLevelCountsSlope

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

private theorem same_black_endpoint {e : Edge G} {x y : Fin n}
    (xe : atVertex x e) (ye : atVertex y e)
    (bx : P.part x = false) (by' : P.part y = false) : x = y := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have flip := P.cross _ _ adj
  rcases xe with xe|xe <;> rcases ye with ye|ye
  · exact xe.symm.trans ye
  · simp [xe,ye,bx,by'] at flip
  · simp [xe,ye,bx,by'] at flip
  · exact xe.symm.trans ye

/-- Keeping just the A tail of the removed port can gain at most one
unit over the next full level. A high wedge at the B head prevents
even that gain. -/
theorem singleton_cut_charge_bounds
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {e₀ : Edge G} {h : ℕ} (hpos : 0 < h)
    (tailA : (tail Q e₀).val ∈ A) (headB : (head Q e₀).val ∈ B)
    (tailReg : arity P r (tail Q e₀) = 1) (headReg : arity P r (head Q e₀) = 1)
    (rem : 0 < load P (layerPotential P r h) e₀)
    {s : Face G → Bool}
    (cut : ∀ f, s f = true ↔ 6*h < height P r (corner f) ∨ f = tail Q e₀) :
    charge P s true ≤ -originalLevelDifference P r (h+1)+1 ∧
    ((∃ x, HighWedge P r (head Q e₀) x) →
      charge P s true = -originalLevelDifference P r (h+1)) := by
  classical
  let a := tail Q e₀
  let b := head Q e₀
  let s₀ : Face G → Bool := fun f => decide (6*h < height P r (corner f))
  let gain (l : List (Fin n)) := faceHighCharge P s l - faceHighCharge P s₀ l
  have aSide : a ∈ sides e₀ := by simp [a,main_sides Q e₀]
  have bSide : b ∈ sides e₀ := by simp [b,main_sides Q e₀]
  have aLev := positive_arc_layer P r _ rem a aSide
  have bLev := positive_arc_layer P r _ rem b bSide
  have step (e : Edge G) : classColor A B (head Q e) = classColor A B (tail Q e)+1 := by
    have eq := main_color_step Q (classColor A B) (classColor_proper part ac bc cc) e e₀
    rw [main_class_B part headB,(main_class_A_iff (B := B)).mpr tailA] at eq
    exact (sub_eq_iff_eq_add.mp (by simpa only [sub_zero] using eq)).trans (add_comm _ _)
  have initial : charge P s₀ true = -originalLevelDifference P r (h+1) := by
    have eq : s₀ = fun f => decide (6*(h+1) ≤ height P r (corner f)) := by
      funext f
      have hm := height_mod P r (corner f)
      simp only [phase] at hm
      have iff : 6*h < height P r (corner f) ↔ 6*(h+1) ≤ height P r (corner f) := by omega
      simp [s₀,iff]
    rw [eq,originalLevelDifference,neg_neg]
  have portUnique : ∃! e : Edge G, 0 < load P (layerPotential P r h) e ∧ tail Q e = a := by
    have ports := regular_layer_ports P r tailReg aLev
    rcases orient with rfl|rfl
    · exact ports.1
    · simpa only [a,reverseMain_tail] using ports.2
  have frames {g : Face G} (gC : g.val ∈ C) :
      ∃ F : CStarFrame P r g A B, gain g.val =
        if height P r (corner g) = 6*(h+1) ∧ F.aDrop.other = a ∧
          height P r (corner F.bDrop.other) = 6*h then 1 else 0 := by
    obtain ⟨R⟩ := saddle_free_C_rim P r part ac bc cc qa qb qc ra sq free gC
    obtain ⟨F⟩ := R.frame part ac bc cc gC
    have H := F.heights part ac bc cc qa qb qc ra sq free
    exact ⟨F,F.singleton_charge_change H part gC tailA aLev cut⟩
  have all {l : List (Fin n)} (lC : l ∈ C) : gain l = 0 ∨ gain l = 1 := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lC]))⟩
    obtain ⟨F,eq⟩ := frames (g := g) lC
    change gain l = _ at eq
    rw [eq]
    split <;> simp
  have witness {l : List (Fin n)} (lC : l ∈ C) (lg : 0 < gain l) :
      ∃ (g : Face G) (z : Fin n), g.val = l ∧ height P r (corner g) = 6*(h+1) ∧
        atVertex z e₀ ∧ P.part z = false ∧ z ∈ l := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lC]))⟩
    obtain ⟨F,eq⟩ := frames (g := g) lC
    change gain l = _ at eq
    have hc : height P r (corner g) = 6*(h+1) ∧ F.aDrop.other = a ∧
      height P r (corner F.bDrop.other) = 6*h := by
      rw [eq] at lg
      split at lg
      · assumption
      · omega
    obtain ⟨gH,aEq,bH⟩ := hc
    obtain ⟨e,inc,pos,et,_⟩ := F.lower_ab_port part ac bc cc qa qb qc ra sq free step
      gH (aEq.symm ▸ aLev) bH
    have eqe := portUnique.unique ⟨pos,et.trans aEq⟩ ⟨rem,rfl⟩
    exact ⟨g,F.rim.z,rfl,gH,eqe ▸ inc,F.rim.zBlack,(touch_ends F.rim.uz).2⟩
  have unique {l m : List (Fin n)} (lC : l ∈ C) (mC : m ∈ C)
      (lg : 0 < gain l) (mg : 0 < gain m) : l = m := by
    obtain ⟨_,x,_,_,xe,xb,xl⟩ := witness lC lg
    obtain ⟨_,y,_,_,ye,yb,ym⟩ := witness mC mg
    have eq := same_black_endpoint xe ye xb yb
    exact common_vertex_unique (cover_separates cc) lC mC xl (eq.symm ▸ ym)
  have topGain {l : List (Fin n)} (lC : l ∈ C) (lg : 0 < gain l)
      {x : Fin n} (wedge : HighWedge P r b x) : False := by
    obtain ⟨g,z,gl,gH,ze,zb,zl⟩ := witness lC lg
    obtain ⟨i,hi⟩ : ∃ i, h = i+1 := ⟨h-1,by omega⟩
    subst h
    have xe := selected_in_at_wedge orient bLev headReg wedge rem rfl
    have eq := same_black_endpoint xe ze wedge.black zb
    have xg : x ∈ g.val := by rw [eq,gl]; exact zl
    have flat := wedge_corners P r wedge xg
    omega
  have ndC := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have totals : charge P s true - charge P s₀ true = ∑ f ∈ C.toFinset, gain f := by
    rw [show (∑ f ∈ C.toFinset, gain f) =
      ∑ f ∈ C.toFinset, (faceHighCharge P s f - faceHighCharge P s₀ f) by rfl]
    rw [Finset.sum_sub_distrib,high_charge_by_class P s cc,high_charge_by_class P s₀ cc,
      List.sum_toFinset _ ndC,List.sum_toFinset _ ndC]
  have noGain (hn : ∀ l ∈ C, ¬ 0 < gain l) : charge P s true = charge P s₀ true := by
    have zero : (∑ f ∈ C.toFinset, gain f) = 0 := by
      apply Finset.sum_eq_zero
      intro f mf
      have fC := List.mem_toFinset.mp mf
      rcases all fC with e|e
      · exact e
      · have := hn f fC
        omega
    omega
  constructor
  · by_cases has : ∃ l ∈ C, 0 < gain l
    · obtain ⟨f,fC,fg⟩ := has
      have fS := List.mem_toFinset.mpr fC
      have sumEq : (∑ l ∈ C.toFinset, gain l) = gain f := by
        apply Finset.sum_eq_single_of_mem f fS
        intro l ml lf
        have lC := List.mem_toFinset.mp ml
        rcases all lC with e|e
        · exact e
        · have p : 0 < gain l := by omega
          exact (lf (unique lC fC p fg)).elim
      rcases all fC with e|e <;> omega
    · have eq := noGain (fun f fm fg => has ⟨f,fm,fg⟩)
      omega
  · rintro ⟨x,wedge⟩
    exact (noGain (fun _ fm fg => topGain fm fg wedge)).trans initial

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.singleton_cut_charge_bounds
