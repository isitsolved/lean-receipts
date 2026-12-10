import HeZhangSphere.RelayNight222MiddleEntry
import HeZhangSphere.FourClassification

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open scoped Classical

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Each shore has at least two occupied faces of each color, so its
strict vertices cannot all lie on one face of any color. -/
private theorem RelayBond.strict_shore_not_in_one_face
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1) (b : Bool) (q : Face G)
    (inside : ∀ v, Strict bond.shore b v → v ∈ q.val) : False := by
  classical
  have rule (X : List (List (Fin n))) (xc : CoversOnce X) (qX : q.val ∈ X)
      (many : 2 ≤ shoreCount bond.shore b X) : False := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ bond.shore g = b)
    have sub : T ⊆ {q} := by
      intro g hg
      obtain ⟨_,gX,gs⟩ := Finset.mem_filter.mp hg
      obtain ⟨v,vg,hv,_⟩ := occupied_strict P bond.flat g (by simp [unit])
      exact Finset.mem_singleton.mpr (Subtype.ext
        (common_vertex_unique (cover_separates xc) gX qX vg (inside v (gs ▸ hv))))
    have bound := Finset.card_le_card sub
    change 2 ≤ T.card at many
    simp only [Finset.card_singleton] at bound
    omega
  have on := part.mem_iff.mpr (List.mem_toFinset.mp q.property)
  obtain ⟨large,eqB,eqC⟩ := bond.covered b
  simp only [List.mem_append] at on
  rcases on with (a|b')|c
  · exact rule A ac a large
  · exact rule B bc b' (eqB ▸ large)
  · exact rule C cc c (eqC ▸ large)

/-- A missed matched cut with two occupied faces of each color on both
shores has at least three primal exits from its strict white vertices. -/
theorem RelayBond.strict_white_exit_count_ge_three
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (sq : r.val.length = 4)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1) :
    3 ≤ ((crossings (G := G) (pureShore bond.shore (!bond.shore r))).filter
      (fun d => P.part d.val.1)).card := by
  classical
  let s := bond.shore
  let S := pureShore s (!s r)
  let E := crossings (G := G) S
  let W := E.filter (fun d => P.part d.val.1)
  let b := !s r
  have clash : s r ≠ b := by dsimp [b]; cases s r <;> decide
  have absent {x : Fin n} (root : Strict s (s r) x) : S x = false := by
    apply decide_eq_false
    intro opp
    obtain ⟨L⟩ := link_exists (G := G) x
    exact clash ((root _ (L.incident 0)).symm.trans (opp _ (L.incident 0)))
  have lower (x : Fin n) (xr : x ∈ r.val) : S x = false := by
    apply decide_eq_false
    intro opp
    exact clash (opp r xr)
  have oppFace : ∃ q : Face G, s q = b := by
    cases col : s r
    · simpa [s,b,col] using bond.nonempty
    · simpa [s,b,col] using bond.proper
  obtain ⟨g,gs⟩ := oppFace
  obtain ⟨x,_,xs,_⟩ := occupied_strict P bond.flat g (by simp [unit])
  have xPure : Strict s b x := gs ▸ xs
  let y := bond.matching.mate x
  have yPure : Strict s b y := bond.paired _ _ xPure
  have xOn : S x = true := decide_eq_true xPure
  have yOn : S y = true := decide_eq_true yPure
  have adj : y ∈ G.neighbors x := bond.matching.adjacent x
  have xy : x ≠ y := fun eq => (G.simple x).2 (eq.symm ▸ adj)
  have large : 2 < (vertices S).card := by
    apply lt_of_not_ge
    intro small
    have pair : ({x,y} : Finset (Fin n)) ⊆ vertices S := by
      intro v mem
      rcases Finset.mem_insert.mp mem with rfl|same
      · simp [vertices,xOn]
      · obtain rfl := Finset.mem_singleton.mp same
        simp [vertices,yOn]
    have all := (Finset.eq_of_subset_of_card_le pair (by simpa [Finset.card_pair xy] using small)).symm
    obtain ⟨q,_,_,xq,yq,_,_⟩ := edge_faces adj
    apply bond.strict_shore_not_in_one_face P r part ac bc cc unit b q
    intro v pure
    have mem : v ∈ vertices S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true pure⟩
    rw [all] at mem
    rcases Finset.mem_insert.mp mem with rfl|same
    · exact xq
    · obtain rfl := Finset.mem_singleton.mp same
      exact yq
  have rootSub : r.val.toFinset ⊆ vertices (fun x => !S x) := by
    intro v mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [lower v (List.mem_toFinset.mp mem)]⟩
  have other : 2 < (vertices (fun x => !S x)).card := by
    have card := Finset.card_le_card rootSub
    have length := List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1
    omega
  have signed := three_times_mass P S
  have mass : (∑ v : Fin n, if S v then spin P v else 0) = 0 := by
    rw [show (∑ v : Fin n, if S v then spin P v else 0) = -charge P s b from ?_,
      bond.balanced _,neg_zero]
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases pure : Strict s b v <;> cases col : P.part v <;> simp [S,b,pureShore,pure,spin,col]
  rw [mass,mul_zero,←Finset.sum_filter] at signed
  change 0 = ∑ d ∈ E, spin P d.val.1 at signed
  have value (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases c : P.part d.val.1 <;> simp [spin,c]
  simp_rw [value] at signed
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at signed
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at signed
  change 0 = (E.card : ℤ) - 2*(W.card : ℤ) at signed
  obtain ⟨z,zr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have width := at_least_three_crossings (G := G) S ⟨x,xOn⟩ ⟨z,lower z zr⟩
  change 3 ≤ E.card at width
  change 3 ≤ W.card
  apply Nat.le_of_not_gt
  intro small
  have four : boundaryLength (G := G) S = 4 := by
    change E.card = 4
    omega
  obtain ⟨q,_,cap⟩ := Disk.square_cap_of_four_of_separation four large other sep noThree
  rcases cap with cap|cap
  · apply bond.strict_shore_not_in_one_face P r part ac bc cc unit b q
    intro v pure
    have mem : v ∈ vertices S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true pure⟩
    exact List.mem_toFinset.mp (cap ▸ mem)
  · apply bond.strict_shore_not_in_one_face P r part ac bc cc unit (s r) q
    intro v pure
    have mem : v ∈ vertices (fun v => !S v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [absent pure]⟩
    exact List.mem_toFinset.mp (cap ▸ mem)

#print axioms RelayBond.strict_white_exit_count_ge_three

end HeZhang.FacialMap.Sphere.Branch222
