import HeZhangSphere.Branch330ExactProfile
import HeZhangSphere.Branch600Ascent

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem peak_index {v : Fin n} (h : CenterPeak P r v) :
    markedCount P r v ≤ selectedDegree P r v := by
  classical
  obtain ⟨S⟩ := link_exists (G := G) v
  cases hb : P.part v with
  | true =>
    have empty : markedCount P r v = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨mem,mark⟩ := (Finset.mem_filter.mp hf).2
      exact (Nat.not_lt_of_ge (h.1 f mem).le) (by simpa [marked,hb] using mark)
    omega
  | false =>
    have cap : markedCount P r v ≤ 3 := by
      have sub : Finset.univ.filter (fun q : Face G => v ∈ q.val ∧ marked P r q v) ⊆
          Finset.univ.image S.face := by
        intro q hq
        obtain ⟨i,rfl⟩ := S.corners _ (Finset.mem_filter.mp hq).2.1
        exact Finset.mem_image_of_mem _ (by simp)
      simpa [markedCount,Finset.card_image_of_injective _ S.faces] using Finset.card_le_card sub
    let edgeAt (i : Fin 3) := undirected (dartOf G (S.adjacent i))
    have pair (i) : (edgeAt i).val.val = edge v (S.nbr i) := edge_pair _
    have inj : Function.Injective edgeAt := by
      intro i j e
      have eq := congrArg (fun e : Edge G => e.val.val) e
      change (edgeAt i).val.val = (edgeAt j).val.val at eq
      rw [pair,pair] at eq
      apply S.nbrs
      unfold edge at eq
      split at eq <;> split at eq <;> simp_all
    have sub : Finset.univ.image edgeAt ⊆ Finset.univ.filter (fun e : Edge G => atVertex v e ∧ selected P r e) := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      have lt := h.2 _ (S.adjacent i)
      have w := P.cross _ _ (S.adjacent i)
      have vmod := height_mod P r (center v)
      have wmod := height_mod P r (center (S.nbr i))
      simp [phase,hb,w] at vmod wmod
      have ne : level P r v ≠ level P r (S.nbr i) := by unfold level; omega
      apply Finset.mem_filter.mpr
      refine ⟨by simp,?_⟩
      unfold atVertex selected src dst
      rw [pair]; unfold edge; split <;> simp [ne,ne.symm]
    have count := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at count
    exact cap.trans (by simpa [selectedDegree] using count)

/-- Fractional maxima use at least one unit of the actual fractional-saddle
count apiece. In particular, if no centroid is a saddle, no rise can end
at a centroid maximum. -/
theorem fractional_peaks_le {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (Finset.univ.filter (fun x : Fin n => decide (CenterPeak P r x))).card ≤
    (Finset.univ.filter (fun x : Fin n => decide (Critical P r (center x)))).card := by
  classical
  let k (x : Fin n) := decide (CenterPeak P r x)
  let c (x : Fin n) := decide (Critical P r (center x))
  have localBound (x : Fin n) :
      markedCount P r x + (if k x then 1 else 0) ≤
        selectedDegree P r x + 1 + (if c x then 1 else 0) := by
    by_cases peak : CenterPeak P r x
    · have := peak_index P r peak
      simp only [k,peak,decide_true,if_true]
      omega
    have est := match h : P.part x with
      | true => white_local_index P r sq h
      | false => black_local_index P r h
    rcases est with h|⟨h,crit⟩
    · simp [k,peak]; omega
    · simpa [k,c,peak,crit,Nat.add_assoc] using h
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localBound x)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree,Nat.cast_id] at total
  have e := marked_euler P r
  have cost := (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  have a := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  change (Finset.univ.filter (fun x => k x)).card ≤ (Finset.univ.filter (fun x => c x)).card
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_peaks_le
