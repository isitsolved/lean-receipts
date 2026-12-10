import HeZhangSphere.Takeover330CompleteShortArc
import HeZhangSphere.Split330IntegerHighCStar

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- At least two first-higher C stars have both dropping neighbors on the
cutoff layer when the cutoff is positive and still below the double saddle. -/
theorem lower_has_two_upper_C_drops
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v))
    {h : ℕ} (positive : 0 < h) (before : 6*(h+1) ≤ height P r (corner t)) :
    ∃ (q z : Face G) (F : CStarFrame P r q A B) (J : CStarFrame P r z A B),
      q ≠ z ∧ q.val ∈ C ∧ z.val ∈ C ∧
      height P r (corner q) = 6*(h+1) ∧ height P r (corner z) = 6*(h+1) ∧
      height P r (corner F.aDrop.other) = 6*h ∧ height P r (corner F.bDrop.other) = 6*h ∧
      height P r (corner J.aDrop.other) = 6*h ∧ height P r (corner J.bDrop.other) = 6*h := by
  classical
  let above (q : Face G) := decide (6*h < height P r (corner q))
  let S := C.toFinset
  let picked := S.filter (fun l => faceHighCharge P above l = -1)
  have allAbove (q : Face G) (hi : 6*h < height P r (corner q)) : above q = true :=
    decide_eq_true hi
  have classify (l : List (Fin n)) (lc : l ∈ S) :
      faceHighCharge P above l = 0 ∨
        (faceHighCharge P above l = -1 ∧ ∃ q : Face G, q.val = l ∧
          height P r (corner q) = 6*(h+1) ∧ ∃ F : CStarFrame P r q A B,
            height P r (corner F.aDrop.other) = 6*h ∧ height P r (corner F.bDrop.other) = 6*h) := by
    have lc' := List.mem_toFinset.mp lc
    let q : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc']))⟩
    have qC : q.val ∈ C := lc'
    by_cases hq : 6*h < height P r (corner q)
    · obtain ⟨R⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none qC
      obtain ⟨F⟩ := R.frame part ac bc cc qC
      have H := F.integer_heights part ac bc cc qa qb qc ra sq none
      have form := F.integer_charge_above_height H part above h hq allAbove
      change faceHighCharge P above l = _ at form
      by_cases next : height P r (corner q) = 6*(h+1)
      · have aH : height P r (corner F.aDrop.other) = 6*h := by have := H.aDrop; omega
        rw [if_pos next] at form
        have aOff : above F.aDrop.other = false := by simp [above,aH]
        rcases H.bDrop with flat|drop
        · have bOn : above F.bDrop.other = true := allAbove _ (by omega)
          exact .inl (by simpa [shoreMark,aOff,bOn] using form)
        · have bH : height P r (corner F.bDrop.other) = 6*h := by omega
          have bOff : above F.bDrop.other = false := by simp [above,bH]
          exact .inr ⟨by simpa [shoreMark,aOff,bOff] using form,q,rfl,next,F,aH,bH⟩
      · exact .inl (form.trans (if_neg next))
    · have off : above q = false := by simp [above,hq]
      exact .inl (no_charge_on_false off)
  have contribution (l : List (Fin n)) (lc : l ∈ S) :
      faceHighCharge P above l = if l ∈ picked then -1 else 0 := by
    rcases classify l lc with eq|⟨eq,_⟩ <;> simp [picked,lc,eq]
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have total : charge P above true = -(picked.card : ℤ) := by
    rw [high_charge_by_class P above cc,←List.sum_toFinset _ cnd]
    change (∑ l ∈ S, faceHighCharge P above l) = _
    rw [Finset.sum_congr rfl contribution,←Finset.sum_filter]
    have filter : S.filter (fun l => l ∈ picked) = picked := by
      ext l
      exact ⟨fun m => (Finset.mem_filter.mp m).2,
        fun m => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,m⟩⟩
    rw [filter,Finset.sum_const,nsmul_eq_mul]
    ring
  have same : above = fun q => decide (6*(h+1) ≤ height P r (corner q)) := by
    funext q
    have md := height_mod P r (corner q)
    simp [phase] at md
    have sameLevel : 6*h < height P r (corner q) ↔ 6*(h+1) ≤ height P r (corner q) := by omega
    simp [above,sameLevel]
  have bound := pure_integer_low_difference_ge_two P r part ac bc cc qa qb qc ra sq sep
    saddle none (h := h+1) (by omega) before
  unfold originalLevelDifference at bound
  rw [←same,total] at bound
  have card : 1 < picked.card := by omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp card
  obtain ⟨aC,aCharge⟩ := Finset.mem_filter.mp ha
  obtain ⟨bC,bCharge⟩ := Finset.mem_filter.mp hb
  obtain ⟨_,q,rfl,qH,F,aDrop,bDrop⟩ := (classify a aC).resolve_left (by rw [aCharge]; norm_num)
  obtain ⟨_,z,rfl,zH,J,aDrop',bDrop'⟩ := (classify b bC).resolve_left (by rw [bCharge]; norm_num)
  exact ⟨q,z,F,J,fun eq => ab (congrArg Subtype.val eq),
    List.mem_toFinset.mp aC,List.mem_toFinset.mp bC,qH,zH,aDrop,bDrop,aDrop',bDrop'⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.lower_has_two_upper_C_drops
