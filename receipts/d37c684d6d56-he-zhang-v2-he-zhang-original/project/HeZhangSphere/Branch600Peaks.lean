import HeZhangSphere.Branch600Ascent

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Branch330
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem strict_peak_index {v} (peak : CenterPeak P r v) :
    markedCount P r v ≤ selectedDegree P r v := by
  classical
  obtain ⟨S⟩ := link_exists (G := G) v
  cases c : P.part v with
  | true =>
    have em : Finset.univ.filter (fun q : Face G => v ∈ q.val ∧ marked P r q v) = ∅ := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_mem_empty,iff_false]
      rintro ⟨vq,mark⟩
      simp [marked,c,Nat.not_lt.mpr (peak.1 q vq).le] at mark
    unfold markedCount
    rw [em]
    simp
  | false =>
    have bound : markedCount P r v ≤ 3 := by
      let F := Finset.univ.image S.face
      have sub : Finset.univ.filter (fun q : Face G => v ∈ q.val ∧ marked P r q v) ⊆ F := by
        intro q h
        obtain ⟨i,eq⟩ := S.corners q (Finset.mem_filter.mp h).2.1
        exact Finset.mem_image.mpr ⟨i,by simp,eq⟩
      exact (Finset.card_le_card sub).trans (by rw [show F = _ from rfl,Finset.card_image_of_injective _ S.faces]; decide)
    let ed (i) := undirected (dartOf G (S.adjacent i))
    have pair (i) : (ed i).val.val = edge v (S.nbr i) := edge_pair _
    have inj : Function.Injective ed := by
      intro i j h
      apply S.nbrs
      have e := congrArg (fun e : Edge G => e.val.val) h
      change (ed i).val.val = (ed j).val.val at e
      rw [pair,pair] at e
      unfold edge at e; split at e <;> split at e <;> simp_all
    have sub : Finset.univ.image ed ⊆ Finset.univ.filter (fun e : Edge G => atVertex v e ∧ selected P r e) := by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      have low := peak.2 _ (S.adjacent i)
      have gap := centroid_gap r (S.adjacent i) c
      have bm := height_mod P r (center v)
      have wm := height_mod P r (center (S.nbr i))
      simp [phase,c,P.cross _ _ (S.adjacent i)] at bm wm
      have ne : level P r v ≠ level P r (S.nbr i) := by unfold level; omega
      apply Finset.mem_filter.mpr
      refine ⟨by simp,?_⟩
      unfold atVertex selected src dst
      rw [pair]; unfold edge; split <;> simp [ne,Ne.symm ne]
    have cnt := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj] at cnt
    exact bound.trans cnt

noncomputable def saddles := Finset.univ.filter (fun q : Face G => 2 ≤ arity P r q)
noncomputable def fractionalPeaks : Finset (Fin n) := by
  classical exact Finset.univ.filter (CenterPeak P r)

theorem fractional_budget {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (fractionalPeaks P r).card + (saddles P r).card ≤ 2 := by
  classical
  let D := Finset.univ.filter (fun v : Fin n => selectedDegree P r v + 1 < markedCount P r v)
  let F := fractionalPeaks P r
  let S := saddles P r
  have localI (v : Fin n) := (show markedCount P r v ≤ selectedDegree P r v + 1 ∨
      markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v) from by
    cases e : P.part v with
    | false => exact black_local_index P r e
    | true => exact white_local_index P r sq e)
  let T := D.image (Site.center (G := G)) ∪ S.image Site.corner
  have crit : ∀ v ∈ T, Critical P r v := by
    intro t ht
    rcases Finset.mem_union.mp ht with a|a
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp a
      exact ((localI v).resolve_left (Nat.not_le.mpr (Finset.mem_filter.mp hv).2)).2
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp hq).2
  have d := joint_budget P r sq crit
  have disj : Disjoint (D.image (Site.center (G := G))) (S.image Site.corner) := by
    apply Finset.disjoint_left.mpr
    intro v a b
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp b
    cases e
  unfold T at d
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (fun _ _ e => Site.center.inj e),
    Finset.card_image_of_injective _ (fun _ _ e => Site.corner.inj e)] at d
  have per (v : Fin n) : markedCount P r v + (if v ∈ F then 1 else 0) ≤
      selectedDegree P r v + 1 + (if v ∈ D then 1 else 0) := by
    by_cases a : v ∈ F
    · have le := strict_peak_index P r (Finset.mem_filter.mp a).2
      split_ifs <;> omega
    · by_cases b : v ∈ D
      · simp [a,b]
        have := localI v
        omega
      · have le : markedCount P r v ≤ selectedDegree P r v + 1 := by simpa [D] using b
        simpa [a,b] using le
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree,Nat.cast_id] at sum
  have eu := marked_euler P r
  have size := (peak_quota P r part ac bc cc qa qb qc ra sq).2.2.2
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  obtain ⟨ab,_,_⟩ := quota_geometry part ac bc cc qa qb qc
  change F.card + S.card ≤ 2
  omega

theorem two_saddles_reach_integer_peaks {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (two : (saddles P r).card = 2)
    {q b} (start : HighWedge P r q b) :
    ∃ p, Strand P r q (corner p) ∧ arity P r p = 0 ∧ classColor A B p = classColor A B q := by
  classical
  have cap := fractional_budget P r part ac bc cc qa qb qc ra sq
  have none : fractionalPeaks P r = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨t,path⟩ := wedge_strand P r start
  have e := path.endpoint P r (classColor A B) (classColor_proper part ac bc cc)
  cases t with
  | corner p => exact ⟨p,path,e.2,e.1⟩
  | center w =>
    have mem : w ∈ fractionalPeaks P r := Finset.mem_filter.mpr ⟨by simp,e⟩
    simp [none] at mem

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.fractional_budget
#print axioms HeZhang.FacialMap.Sphere.Branch600.two_saddles_reach_integer_peaks
