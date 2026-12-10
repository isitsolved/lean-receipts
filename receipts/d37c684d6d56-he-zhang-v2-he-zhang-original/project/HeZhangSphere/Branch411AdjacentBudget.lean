import HeZhangSphere.Branch411Adjacent

namespace HeZhang.FacialMap.Sphere.Branch411
open TriangleRoot
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def faceDegree (q : Face G) :=
  ((TriangleRoot.support P o).filter (fun e => q ∈ sides e)).card

theorem count_degrees : (∑ q : Face G, faceDegree P o q) = 2*(TriangleRoot.support P o).card := by
  classical
  have sides2 (e : Edge G) : (sides e).card = 2 := by
    obtain ⟨col,h⟩ := face_three_color G
    have ne : left G e ≠ right G e := fun eq => h e (congrArg col eq)
    simp [sides,ne]
  have fac (q : Face G) : faceDegree P o q =
      ∑ e ∈ TriangleRoot.support P o, if q ∈ sides e then 1 else 0 := by simp [faceDegree]
  simp_rw [fac]
  rw [Finset.sum_comm]
  have per (e : Edge G) : (∑ q : Face G, if q ∈ sides e then 1 else 0) = 2 := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,sides2]; norm_num
  simp_rw [per]; simp [Nat.mul_comm]

private theorem empty_degree {q : Face G} (flat : flatFace P o q) (white : P.part o = true) :
    faceDegree P o q = 0 := by
  unfold faceDegree
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro e m
  obtain ⟨he,side⟩ := Finset.mem_filter.mp m
  have h := (Finset.mem_filter.mp he).2
  obtain ⟨a,b⟩ := side_contains side
  simp [unit_load P o white,flat _ a _ b] at h

private theorem feasible_completed {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4) :
    cfSize G (completed P o).card := by
  let U := completed P o
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simp [primalEdges,U],fun _ he => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
      exact ⟨a.property,adjacent G a.val⟩,
    adjacent_forcing P o part ac bc cc qa qb qc white oi oj ij si sj⟩

/-- For an adjacent square pair, the regular face-root profile already
has the requested completely forcing number of edges. The two profile
conditions concern only the explicitly defined distance, not cuts or
candidate edge sets. -/
theorem exact_regular_adjacent {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val)
    (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    (regular : ∀ g : Face G, faceDegree P o g ≤ 2)
    (one : ∀ g h, flatFace P o g → flatFace P o h → g = h) :
    cfSize G (2*A.length+B.length) := by
  classical
  let old := TriangleRoot.support P o
  let U := completed P o
  have feasible := feasible_completed P o part ac bc cc qa qb qc white oi oj ij si sj
  have lower := forcing_budget_lower part ac bc cc feasible
  have quota := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
  have count := count_degrees P o
  have card : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have upper : U.card ≤ G.faces.length+1 := by
    by_cases ex : ∃ q, flatFace P o q
    · obtain ⟨q,fq⟩ := ex
      have z := empty_degree P o fq white
      have point (g : Face G) : faceDegree P o g + (if g = q then 2 else 0) ≤ 2 := by
        by_cases eq : g = q <;> simp [eq,z,regular]
      have total := Finset.sum_le_sum (s := Finset.univ) (fun g _ => point g)
      rw [Finset.sum_add_distrib] at total
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,card,
        smul_eq_mul,count] at total
      let b := port P o q
      have exP : ∃ b, Port P o q b := descent_port P o white oi oj ij si sj fq
      have bp : Port P o q b := by simpa [b,port,exP] using exP.choose_spec
      obtain ⟨bq,bb,v,bv,ne⟩ := bp
      let e := undirected (dartOf G bv)
      obtain ⟨inc,_⟩ := dart_incident (dartOf G bv)
      change atVertex b e at inc
      have inOld : e ∈ old := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [unit_load P o white]
        have diff : triangleLevel P o (src G e) ≠ triangleLevel P o (dst G e) := by
          unfold src dst; rw [show e.val.val = edge b v from edge_pair _]
          unfold edge; split <;> dsimp <;> first | exact ne | exact ne.symm
        rw [if_neg diff]; decide
      let star := Finset.univ.filter (atVertex (G := G) b)
      have sub : U ⊆ old ∪ star.erase e := by
        intro d hd
        rcases (Finset.mem_filter.mp hd).2 with ho|⟨g,fg,hit⟩
        · exact Finset.mem_union_left _ ho
        · obtain rfl := one g q fg fq
          by_cases eq : d = e
          · exact Finset.mem_union_left _ (eq ▸ inOld)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,Finset.mem_filter.mpr ⟨by simp,hit⟩⟩)
      have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have sc : star.card = 3 := star_size b
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨by simp,inc⟩),sc] at bound
      change 2 * old.card + 2 ≤ _ at total
      omega
    · have sub : U ⊆ old := by
        intro e he
        rcases (Finset.mem_filter.mp he).2 with h|⟨q,fq,_⟩
        · exact h
        · exact False.elim (ex ⟨q,fq⟩)
      have bound := Finset.card_le_card sub
      have total := Finset.sum_le_sum (s := Finset.univ) (fun g _ => regular g)
      rw [count] at total
      simp only [Finset.sum_const,Finset.card_univ,card,smul_eq_mul] at total
      change 2*old.card ≤ _ at total
      omega
  change 2*A.length+B.length ≤ U.card at lower
  exact (show U.card = 2*A.length+B.length by omega) ▸ feasible

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.exact_regular_adjacent
