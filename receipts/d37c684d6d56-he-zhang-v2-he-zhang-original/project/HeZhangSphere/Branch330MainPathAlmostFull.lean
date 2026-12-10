import HeZhangSphere.Branch330MainPathAlmostFullCharge
import HeZhangSphere.Branch330MainPathRay

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

/-- The selected AB arc out of an A corner incident to a full ear meets
that ear at its B end as well. -/
theorem full_ear_at_AB_head
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (orient : Q = P ∨ Q = reverseMainOrientation P)
    {h : ℕ} {e : Edge G}
    (aA : (tail Q e).val ∈ A) (bB : (head Q e).val ∈ B)
    (reg : arity P r (tail Q e) = 1)
    (hit : 0 < load P (layerPotential P r h) e)
    {v : Fin n} (ear : FullEar P r h v) (va : v ∈ (tail Q e).val) :
    v ∈ (head Q e).val := by
  let a := tail Q e
  obtain ⟨d,u,fan,arr⟩ := low_wedge_predecessor P r (full_ear_A_wedge part ac bc cc ra aA va ear)
  have aH : height P r (corner a) = 6*h := ear.2.2 a va
  obtain ⟨base,i,_,lev⟩ := every_fan_on_arm P r fan
  have hh : h = i+1 := by have := arr.unitRise; change height P r (corner a) = _ at this; omega
  subst h
  have col := classColor_proper part ac bc cc
  have rootA : classColor A B r = 0 := main_class_A_iff.mpr ra
  have dA : d.val ∈ A := main_class_A_iff.mp ((fan_root_color P r _ col fan).trans rootA)
  have step (f : Edge G) : classColor A B (head Q f) = classColor A B (tail Q f)+1 := by
    have eq := main_color_step Q (classColor A B) col f e
    rw [main_class_B part bB, (main_class_A_iff (B := B)).mpr aA,sub_zero] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  obtain ⟨f,_,_,pos,tailF,_,vf,_⟩ := arrival_main_path_step part orient step dA aA reg lev fan arr
  have ports := regular_layer_ports P r reg aH
  have one : ∃! f : Edge G, 0 < load P (layerPotential P r (i+1)) f ∧ tail Q f = a := by
    rcases orient with rfl|rfl
    · exact ports.1
    · simpa [a] using ports.2
  have fe := one.unique ⟨pos,tailF⟩ ⟨hit,rfl⟩
  have vb : atVertex v e := fe ▸ vf
  have bSide : head Q e ∈ sides e := by rw [main_sides Q e]; simp
  obtain ⟨l,r⟩ := side_contains bSide
  rcases vb with e|e
  · exact e ▸ l
  · exact e ▸ r

/-- The head of the first opened layer is the first step out of the root. -/
private theorem LayerLinks.first_head_rank {p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (j : Fin k) (j0 : j.val = 0) : (path.rank (head Q (d.removed j))).val = 1 := by
  have first := (d.opened j).first
  have hj : (List.ofFn fun i : Fin k => (d.opened i).faces).head? = some (d.opened j).faces := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa using d.nonempty)]
    simp only [List.getElem_ofFn]
    have eq : (⟨0,d.nonempty⟩ : Fin k) = j := Fin.ext j0.symm
    exact congrArg (fun i : Fin k => some (d.opened i).faces) eq
  obtain ⟨tail₁,et⟩ : ∃ tail₁, (List.ofFn fun i : Fin k => (d.opened i).faces) =
      (d.opened j).faces :: tail₁ := ⟨_,List.eq_cons_of_mem_head? (by simp [hj])⟩
  obtain ⟨tail₂,ef⟩ : ∃ tail₂, (d.opened j).faces = head Q (d.removed j) :: tail₂ :=
    ⟨_,List.eq_cons_of_mem_head? (by simp [first])⟩
  have decomp : d.faces = r :: head Q (d.removed j) :: (tail₂ ++ tail₁.flatten ++ [p]) := by
    unfold LayerLinks.faces
    rw [et,ef]
    simp [List.append_assoc]
  have index : 1 < d.faces.length := by rw [decomp]; simp
  have b : d.faces[1] = head Q (d.removed j) := by simp [decomp]
  exact b ▸ rank 1 index

/-- A proper high suffix which deletes only the first B corner of
its cutoff layer cannot be balanced. The only narrow case requires
a full ear at the removed arc's A end. -/
theorem LayerLinks.no_balanced_almost_full
    {p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (free : ∀ z : Site G, ¬Critical P r z) (sep : ¬Disk.AdjacentSquares G)
    (j : Fin k) (t : ℕ) (t4 : 4 ≤ t)
    (portA : (tail Q (d.removed j)).val ∈ A) (portB : (head Q (d.removed j)).val ∈ B)
    (rem : 0 < load P (layerPotential P r (j.val+1)) (d.removed j))
    (cut : ∀ f, path.suffix t f = true ↔ 6*(j.val+1) < height P r (corner f) ∨
      (f ∈ (d.opened j).faces ∧ t ≤ (path.rank f).val))
    (cutAfterHead : t = (path.rank (head Q (d.removed j))).val+1)
    (ear : originalLevelDifference P r (j.val+1) = 1 →
      ∃ v, FullEar P r (j.val+1) v ∧ v ∈ (tail Q (d.removed j)).val) :
    charge P (path.suffix t) true ≠ 0 := by
  classical
  by_cases j0 : j.val = 0
  · have b1 := d.first_head_rank path rank j j0
    omega
  let h := j.val+1
  let a := tail Q (d.removed j)
  let b := head Q (d.removed j)
  have h2 : 2 ≤ h := by unfold h; omega
  have bSide : b ∈ sides (d.removed j) := by rw [main_sides Q (d.removed j)]; simp [b]
  have ha : height P r (corner a) = 6*h :=
    positive_arc_layer P r _ rem _ (main_tail_side Q (d.removed j))
  have hb : height P r (corner b) = 6*h := positive_arc_layer P r _ rem _ bSide
  have bp : b ≠ p := by
    intro eq
    rw [eq,d.peakLevel] at hb
    have := j.isLt
    unfold h at hb
    omega
  have ap : a ≠ p := by
    intro eq
    rw [eq,d.peakLevel] at ha
    have := j.isLt
    unfold h at ha
    omega
  have br : b ≠ r := by
    intro eq
    rw [eq,d.rootLevel] at hb
    omega
  have ar : a ≠ r := by
    intro eq
    rw [eq,d.rootLevel] at ha
    omega
  obtain ⟨p',k',_,_,_,_,highest,slots⟩ :=
    saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  have eq : p = p' := by
    by_contra ne
    exact (not_lt_of_ge (d.peakLevel.symm ▸ d.belowPeak p')) (highest p ne)
  subst p'
  have regB : arity P r b = 1 := by simp [slots,br,bp]
  have regA : arity P r a = 1 := by simp [slots,ar,ap]
  have p0 : arity P r p = 0 := by simp [slots]
  have positive : 0 < originalLevelDifference P r h :=
    saddle_free_original_difference_pos P r part ac bc cc qa qb qc ra sq free
      d.peakNe p0 d.peakLevel
      (fun q qh => d.topOnly q (Nat.le_antisymm (d.belowPeak q) qh)) sep h2 (by have := j.isLt; unfold h; omega)
  have suffix : path.suffix t = fun f => decide (6*h ≤ height P r (corner f) ∧ f ≠ b) := by
    funext f
    rw [Bool.eq_iff_iff,cut,decide_eq_true_eq]
    constructor
    · rintro (above|⟨mem,after⟩)
      · refine ⟨above.le,fun eq => ?_⟩
        change 6*h < height P r (corner f) at above
        rw [eq,hb] at above
        omega
      · refine ⟨((d.opened j).complete f |>.mp mem).ge, fun eq => ?_⟩
        rw [eq,cutAfterHead] at after
        change (path.rank b).val+1 ≤ (path.rank b).val at after
        omega
    · rintro ⟨hi,ne⟩
      rcases eq_or_lt_of_le hi with eq|above
      · refine .inr ⟨(d.opened j).complete f |>.mpr eq.symm,?_⟩
        have min := d.layer_head_rank path rank j ((d.opened j).complete f |>.mpr eq.symm)
        have neq : (path.rank f).val ≠ (path.rank b).val :=
          fun e => ne (path.rank.injective (Fin.ext e))
        change (path.rank b).val ≤ (path.rank f).val at min
        rw [cutAfterHead]
        change (path.rank b).val+1 ≤ (path.rank f).val
        omega
      · exact .inl above
  rw [suffix,full_level_delete_corner_charge P r hb regB]
  rw [show charge P (fun f => decide (6*h ≤ height P r (corner f))) true =
      -originalLevelDifference P r h by simp [originalLevelDifference]]
  by_cases narrow : originalLevelDifference P r h = 1
  · obtain ⟨v,full,va⟩ := ear narrow
    have vb := full_ear_at_AB_head part ac bc cc ra orient portA portB regA rem full va
    have mem : v ∈ (fullEars P r h).filter (fun v => v ∈ b.val) :=
      Finset.mem_filter.mpr ⟨(mem_fullEars P r).mpr full,vb⟩
    have count := Finset.card_pos.mpr ⟨_,mem⟩
    omega
  · omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.full_ear_at_AB_head
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.no_balanced_almost_full
