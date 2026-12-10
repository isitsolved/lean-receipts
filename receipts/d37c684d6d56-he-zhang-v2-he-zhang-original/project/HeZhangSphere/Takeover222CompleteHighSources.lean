import HeZhangSphere.Split222RelayAbove

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem ordered_high_step {c : Face G → ZMod 3} {i j : ZMod 3}
    (ij : i ≠ j) {x y : Face G} {e : Edge G} (ends : sides e = {x,y})
    (move : (c x = i ∧ c y = j ∧ ¬selected P r e) ∨
      (c x = j ∧ c y = i ∧ selected P r e))
    (rise : relayRank P r c j y = relayRank P r c j x+1)
    {H k : ℕ} (hk : H < 6*k) (hx : 6*k ≤ height P r (corner x)) :
    6*k ≤ height P r (corner y) ∧
      Via (fun z => H < height P r z) (corner x) (corner y) := by
  have xe : x ∈ sides e := by simp [ends]
  have ye : y ∈ sides e := by simp [ends]
  have bk : ∃ b, b ∈ x.val ∧ b ∈ y.val ∧ P.part b = false ∧
      (selected P r e → level P r b = oldEdgeLayer P r e) := by
    obtain ⟨xa,xb⟩ := side_contains xe
    obtain ⟨ya,yb⟩ := side_contains ye
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases black : P.part (src G e)
    · refine ⟨_,xa,ya,black,fun old => ?_⟩
      have step := (level_step r adj black).resolve_left old
      unfold oldEdgeLayer
      omega
    · have dstBlack : P.part (dst G e) = false := by
        have cross := P.cross _ _ adj
        cases d : P.part (dst G e) <;> simp_all
      refine ⟨_,xb,yb,dstBlack,fun old => ?_⟩
      have step := (level_step r (G.symmetric _ _ adj) dstBlack).resolve_left old.symm
      unfold oldEdgeLayer
      omega
  obtain ⟨b,bx,by',black,bLevel⟩ := bk
  have high (hy : 6*k ≤ height P r (corner y)) (hb : H < height P r (center b)) :
      6*k ≤ height P r (corner y) ∧
        Via (fun z => H < height P r z) (corner x) (corner y) :=
    ⟨hy,hk.trans_le hx,(Relation.ReflTransGen.single ⟨Spoke.out bx,hk.trans_le hx,hb⟩).tail
      ⟨Spoke.back by',hb,hk.trans_le hy⟩⟩
  rcases move with ⟨cx,cy,_⟩|⟨_,_,old⟩
  · simp [relayRank,cx,cy,ij] at rise
    have hy : 6*(k+1) ≤ height P r (corner y) := by omega
    have rad := height_of_radius P r by'
    simp [phase,black] at rad
    exact high (by omega) (by omega)
  · have ex := selected_at_height P r old xe
    have ey := selected_at_height P r old ye
    have hy : 6*k ≤ height P r (corner y) := by omega
    have bLevel := bLevel old
    have mod := height_mod P r (center b)
    simp [phase,black] at mod
    unfold level at bLevel
    exact high hy (by change height P r (corner x) = 6*oldEdgeLayer P r e at ex; omega)

/-- A high suffix of an ordered source walk stays in the old component
of its endpoint. -/
theorem RelayWalk.ordered_high_suffix {c : Face G → ZMod 3} {i j : ZMod 3}
    (ij : i ≠ j) {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {s : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' s (es.length+1))
    {H k : ℕ} (hk : H < 6*k) (hx : 6*k ≤ height P r (corner x)) :
    Via (fun z => H < height P r z) (corner x) (corner y) := by
  induction walk generalizing s with
  | nil => exact ⟨hk.trans_le hx,.refl⟩
  | @cons x z y vs es e ends move rest ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ] at order
    obtain ⟨atX,tail⟩ := List.cons.inj order
    have atZ : relayRank P r c j z = s+1 := by
      cases rest <;> simpa only [List.map_cons,List.range'_succ,List.cons.injEq] using
        (List.cons.inj (by simpa only [List.map_cons,List.range'_succ] using tail)).1
    obtain ⟨high,join⟩ := ordered_high_step P r ij ends move (atX ▸ atZ) hk hx
    exact ⟨join.1,join.2.trans (ih tail high).2⟩

/-- Every removed edge on an ordered source belongs, at its own old
integer layer, to the component of the source's destination peak. -/
theorem RelayWalk.selected_in_endpoint_component {c : Face G → ZMod 3} {i j : ZMod 3}
    (ij : i ≠ j) {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {s : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' s (es.length+1))
    {H : ℕ} {d : Edge G} (on : d ∈ es) (old : selected P r d)
    (high : H < 6*oldEdgeLayer P r d) {g : Face G} (hit : g ∈ sides d) :
    Via (fun z => H < height P r z) (corner g) (corner y) := by
  induction walk generalizing s with
  | nil => simp at on
  | @cons x z y vs es e ends move rest ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ] at order
    obtain ⟨atX,tail⟩ := List.cons.inj order
    rcases List.mem_cons.mp on with rfl|on
    · have hx : 6*oldEdgeLayer P r d ≤ height P r (corner x) :=
        le_of_eq ((selected_at_height P r old (show x ∈ sides d by simp [ends])).symm)
      have full := (RelayWalk.cons ends move rest).ordered_high_suffix P r ij
        (by rw [List.length_cons,List.map_cons,List.range'_succ,atX,tail]) high hx
      have atZ : 6*oldEdgeLayer P r d ≤ height P r (corner z) :=
        le_of_eq ((selected_at_height P r old (show z ∈ sides d by simp [ends])).symm)
      rw [ends,Finset.mem_insert,Finset.mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact full
      · exact rest.ordered_high_suffix P r ij tail high atZ
    · exact ih tail on

private theorem selected_rank_lower_bound {c : Face G → ZMod 3} {i j : ZMod 3}
    {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {s : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' s (es.length+1))
    {d : Edge G} (on : d ∈ es) (old : selected P r d) :
    s ≤ 2*oldEdgeLayer P r d := by
  induction walk generalizing s with
  | nil => simp at on
  | @cons x z y vs es e ends move rest ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ] at order
    obtain ⟨atX,tail⟩ := List.cons.inj order
    rcases List.mem_cons.mp on with rfl|on
    · have cj := ((move.resolve_left (fun h => h.2.2 old))).1
      have h := selected_at_height P r old (show x ∈ sides d by simp [ends])
      change height P r (corner x) = 6*oldEdgeLayer P r d at h
      simp [relayRank,cj,h] at atX
      omega
    · exact Nat.le_of_succ_le (ih tail on)

/-- An ordered source walk can withdraw only one edge of each old
integer layer. -/
theorem RelayWalk.ordered_one_removal {c : Face G → ZMod 3} {i j : ZMod 3}
    {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {s : ℕ}
    (order : vs.map (relayRank P r c j) = List.range' s (es.length+1)) :
    OneRemovalPerLayer P r es := by
  induction walk generalizing s with
  | nil => simp [OneRemovalPerLayer]
  | @cons x z y vs es e ends move rest ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ] at order
    obtain ⟨atX,tail⟩ := List.cons.inj order
    have rank (old : selected P r e) : s = 2*oldEdgeLayer P r e := by
      have cj := (move.resolve_left (fun h => h.2.2 old)).1
      have h := selected_at_height P r old (show x ∈ sides e by simp [ends])
      change height P r (corner x) = 6*oldEdgeLayer P r e at h
      simp [relayRank,cj,h] at atX
      omega
    intro a ha ao b hb bo eq
    change oldEdgeLayer P r a = oldEdgeLayer P r b at eq
    rcases List.mem_cons.mp ha with h|ha
    · subst a
      rcases List.mem_cons.mp hb with h|hb
      · exact h.symm
      · have := selected_rank_lower_bound P r rest tail hb bo
        have := rank ao
        omega
    · rcases List.mem_cons.mp hb with h|hb
      · subst b
        have := selected_rank_lower_bound P r rest tail ha ao
        have := rank bo
        omega
      · exact ih tail a ha ao b hb bo eq

#print axioms RelayWalk.selected_in_endpoint_component
#print axioms RelayWalk.ordered_one_removal

end HeZhang.FacialMap.Sphere.Branch222
