import HeZhangSphere.Branch600Link

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Branch330
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G) {v : Fin n}

private def hits (X : Fin 3 → Bool) := (Finset.univ.filter (fun i => X i)).card
private def blackBend (M E : Fin 3 → Bool) (i : Fin 3) : Prop :=
  M i ∧ ∀ j, i ≠ j → E j = false
private def whiteBend (M E : Fin 3 → Bool) (i : Fin 3) : Prop :=
  E i = false ∧ ∀ j, j ≠ i → M j = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem black_table : ∀ M E : Fin 3 → Bool,
    (∀ i j, blackBend M E i → blackBend M E j → i = j) →
    hits M ≤ hits E + 1 ∨
      (hits M ≤ hits E + 2 ∧ ∃ i, blackBend M E i ∧ ∀ j, M j) := by
  unfold blackBend hits
  letI {p : (Fin 3 → Bool) → Prop} [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem white_table : ∀ M E : Fin 3 → Bool,
    (∀ i j, whiteBend M E i → whiteBend M E j → i = j) →
    hits M ≤ hits E + 1 ∨
      (hits M ≤ hits E + 2 ∧ ∃ i, whiteBend M E i ∧ M i = false) := by
  unfold whiteBend hits
  letI {p : (Fin 3 → Bool) → Prop} [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  decide

private noncomputable def M (S : Link (G := G) v) (i : Fin 3) := marked P r (S.face i) v
private noncomputable def E (S : Link (G := G) v) (i : Fin 3) := decide (level P r v ≠ level P r (S.nbr i))

private theorem read_mark (S : Link (G := G) v) : hits (M P r S) = markedCount P r v := by
  classical
  unfold hits markedCount
  rw [← Finset.card_image_of_injective _ S.faces]
  congr 1
  ext q
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,M]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨S.incident i,hi⟩
  · rintro ⟨inc,mark⟩
    obtain ⟨i,rfl⟩ := S.corners _ inc
    exact ⟨i,mark,rfl⟩

private theorem read_edges (S : Link (G := G) v) : hits (E P r S) ≤ selectedDegree P r v := by
  classical
  let edgeAt (i) := undirected (dartOf G (S.adjacent i))
  have pair (i) : (edgeAt i).val.val = edge v (S.nbr i) := edge_pair _
  have inj : Function.Injective edgeAt := by
    intro i j h
    apply S.nbrs
    have eq := congrArg (fun e : Edge G => e.val.val) h
    change (edgeAt i).val.val = (edgeAt j).val.val at eq
    rw [pair,pair] at eq
    unfold edge at eq
    split at eq <;> split at eq <;> simp_all
  unfold hits
  rw [←Finset.card_image_of_injective _ inj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have ne := of_decide_eq_true (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨by simp,?_⟩
  unfold atVertex selected src dst
  rw [pair]
  unfold edge
  split <;> simp [ne,Ne.symm ne]

private theorem black_height {x y : Fin n} {q : Face G} (black : P.part x = false)
    (adj : y ∈ G.neighbors x) (xq : x ∈ q.val) (mark : marked P r q x = true)
    (eq : level P r x = level P r y) :
    height P r (corner q) < height P r (center y) := by
  have b := height_mod P r (center x)
  have w := height_mod P r (center y)
  have a := height_of_radius P r xq
  have white : P.part y = true := by simp [P.cross _ _ adj,black]
  simp [marked,black] at mark
  simp [phase,black,white] at b w a
  unfold level at eq
  omega

private theorem black_face_color (S : Link (G := G) v) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (black : P.part v = false)
    {i} (bend : blackBend (M P r S) (E P r S) i) : c (S.face i) = c r := by
  obtain ⟨j,k,jk,ij,ik⟩ : ∃ j k : Fin 3, j ≠ k ∧ i ≠ j ∧ i ≠ k := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ t ≠ j ∧ t ≠ k) i
  have hi (l) (il : i ≠ l) := black_height P r black (S.adjacent l) (S.incident i) bend.1
    (by simpa [E] using bend.2 l il)
  exact two_high_color P r c proper (touch_ends ((S.touches i j).mpr ij)).2
    (touch_ends ((S.touches i k).mpr ik)).2 (fun eq => jk (S.nbrs eq))
    (by simp [P.cross _ _ (S.adjacent j),black]) (by simp [P.cross _ _ (S.adjacent k),black])
    (hi j ij) (hi k ik)

theorem black_local_index (black : P.part v = false) :
    markedCount P r v ≤ selectedDegree P r v + 1 ∨
    (markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v)) := by
  obtain ⟨S⟩ := link_exists (G := G) v
  obtain ⟨c,proper⟩ := face_three_color G
  have uniq {i j} (a : blackBend (M P r S) (E P r S) i) (b : blackBend (M P r S) (E P r S) j) :=
    S.faces (around_distinct G c proper (S.incident i) (S.incident j)
      ((black_face_color P r S c proper black a).trans (black_face_color P r S c proper black b).symm))
  have e := read_edges P r S
  rw [←read_mark P r S]
  rcases black_table (M P r S) (E P r S) (fun _ _ => uniq) with h | ⟨h,i,bend,all⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨by omega,Or.inl ⟨S.face i,black,S.incident i,?_,?_⟩⟩
  · intro g vg
    obtain ⟨j,rfl⟩ := S.corners g vg
    have ma := all i
    have mb := all j
    have ha := height_of_radius P r (S.incident i)
    have hb := height_of_radius P r (S.incident j)
    simp [M,marked,black,phase] at ma mb ha hb
    omega
  · intro w tw
    obtain ⟨j,rfl⟩ := S.neighbors _ (touch_adj (List.mem_toFinset.mp (S.face i).property) tw)
    exact black_height P r black (S.adjacent j) (S.incident i) bend.1
      (by simpa [E] using bend.2 j ((S.touches _ _).mp tw))

private theorem white_fan (S : Link (G := G) v) (white : P.part v = true)
    {i} (bend : whiteBend (M P r S) (E P r S) i) :
    ∃ p : Face G, Fan P r p (S.nbr i) ∧
      height P r (corner p) + 4 = height P r (center v) ∧
      (∀ j, j ≠ i → height P r (corner (S.face j)) = height P r (corner p) + 6) := by
  let b := S.nbr i
  have black : P.part b = false := by simp [b,P.cross _ _ (S.adjacent i),white]
  obtain ⟨p,bp,ph⟩ := black_has_low_corner P r black
  have same : level P r v = level P r b := by simpa [E,b] using bend.1
  have bv := height_mod P r (center b)
  have wv := height_mod P r (center v)
  simp [phase,black,white] at bv wv
  unfold level at same
  have high {j} (ne : j ≠ i) : height P r (corner (S.face j)) = height P r (corner p) + 6 := by
    have up := bend.2 j ne
    have rad := height_of_radius P r (S.incident j)
    simp [M,marked,white,phase] at rad up
    omega
  obtain ⟨j,k,jk,ji,ki⟩ := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ t ∧ k ≠ t) i
  have bj := (touch_ends ((S.touches _ _).mpr ji)).2
  have bk := (touch_ends ((S.touches _ _).mpr ki)).2
  have diff {j} (ji : j ≠ i) : p ≠ S.face j := by
    intro eq; have := high ji; rw [←eq] at this; omega
  refine ⟨p,⟨black,bp,?_⟩,by omega,fun _ => high⟩
  intro g bg ne
  rcases triangle_faces bp bj bk (diff ji) (diff ki) (fun h => jk (S.faces h)) bg with eq|eq|eq
  · exact False.elim (ne eq)
  · rw [eq,high ji]
  · rw [eq,high ki]

private theorem white_color (S : Link (G := G) v) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) (white : P.part v = true)
    {i} (bend : whiteBend (M P r S) (E P r S) i) : c (S.face i) = c r := by
  obtain ⟨p,fan,_,up⟩ := white_fan P r S white bend
  obtain ⟨j,k,jk,ji,ki⟩ := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ t ∧ k ≠ t) i
  have dc {j k} (ne : j ≠ k) : c (S.face j) ≠ c (S.face k) := fun h =>
    ne (S.faces (around_distinct G c proper (S.incident j) (S.incident k) h))
  have pc {j} (ji : j ≠ i) : c p ≠ c (S.face j) := by
    intro eq
    have h := around_distinct G c proper fan.2.1 (touch_ends ((S.touches _ _).mpr ji)).2 eq
    have hh := up j ji
    rw [← h] at hh; omega
  have same := (by decide : ∀ a b s t : ZMod 3, a ≠ s → a ≠ t → b ≠ s → b ≠ t → s ≠ t → a = b)
    _ _ _ _ (dc ji.symm) (dc ki.symm) (pc ji) (pc ki) (dc jk)
  exact same.trans (fan_root_color P r c proper fan)

private theorem off_tip (S : Link (G := G) v) (sq : r.val.length = 4)
    (white : P.part v = true) {i p} (fan : Fan P r p (S.nbr i))
    (vh : height P r (corner p) + 4 = height P r (center v))
    (up : ∀ j, j ≠ i → height P r (corner (S.face j)) = height P r (corner p)+6) :
    v ∉ p.val ∧ S.nbr i ∉ (S.face i).val := by
  have pn {j} (ji : j ≠ i) : p ≠ S.face j := by
    intro eq; have h := up j ji; rw [← eq] at h; omega
  have pi : p ≠ S.face i := by
    rintro eq
    subst p
    let q := S.face i
    let b := S.nbr i
    obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) fan.2.1
    have nv : ¬Touch q.val b v := fun h => ((S.touches i i).mp h.symm) rfl
    have xv : x ≠ v := fun e => nv (e ▸ tx)
    have yv : y ≠ v := fun e => nv (e ▸ ty)
    have qm := List.mem_toFinset.mp q.property
    have xw : P.part x = true := by simp [P.cross _ _ (touch_adj qm tx),fan.1]
    have yw : P.part y = true := by simp [P.cross _ _ (touch_adj qm ty),fan.1]
    have nodup : [x,y,v].Nodup := by simp [xy,xv,yv]
    let whites := q.val.filter P.part
    have sub : ∀ w ∈ [x,y,v], w ∈ whites := by
      simp [whites,(touch_ends tx).2,(touch_ends ty).2,S.incident i,q,white,xw,yw]
    have wh := face_whites P q
    have len := (G.facial _ qm).2
    have ge := packing_length _ whites nodup sub
    change 3 ≤ (q.val.filter P.part).length at ge
    have nr : q ≠ r := by intro eq; rw [eq,sq] at wh; rw [eq] at ge; omega
    obtain ⟨z,zq,lo⟩ := lower_incident_center P r nr
    have zw : P.part z = true := by
      cases e : P.part z with
      | false => exact False.elim (Nat.lt_asymm lo (fan_black_high P r fan z zq e))
      | true => rfl
    have zx : z ≠ x := fun e => by
      have := fan_neighbor_high P r fan (touch_ends tx).2 (touch_adj qm tx); subst z; exact Nat.lt_asymm lo this
    have zy : z ≠ y := fun e => by
      have := fan_neighbor_high P r fan (touch_ends ty).2 (touch_adj qm ty); subst z; exact Nat.lt_asymm lo this
    have zv : z ≠ v := by intro e; subst z; change height P r (center v) < height P r (corner (S.face i)) at lo; omega
    have nd : (z :: [x,y,v]).Nodup := List.nodup_cons.mpr ⟨by simp [zx,zy,zv],nodup⟩
    have four := packing_length _ whites nd (fun w hw => by
      rcases List.mem_cons.mp hw with rfl|t
      · simpa [whites,zw] using zq
      · exact sub w t)
    change 4 ≤ (q.val.filter P.part).length at four
    omega
  have away : v ∉ p.val := by
    intro vp
    obtain ⟨j,eq⟩ := S.corners _ vp
    by_cases ji : j = i
    · exact pi (ji ▸ eq.symm)
    · exact pn ji eq.symm
  refine ⟨away,?_⟩
  intro bi
  obtain ⟨j,k,jk,ji,ki⟩ := (by decide : ∀ t : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ t ∧ k ≠ t) i
  have bj := (touch_ends ((S.touches _ _).mpr ji)).2
  have bk := (touch_ends ((S.touches _ _).mpr ki)).2
  rcases triangle_faces fan.2.1 bj bk (pn ji) (pn ki) (fun e => jk (S.faces e)) bi with h|h|h
  · exact pi h.symm
  · exact ji (S.faces h).symm
  · exact ki (S.faces h).symm

theorem white_local_index (sq : r.val.length = 4) (white : P.part v = true) :
    markedCount P r v ≤ selectedDegree P r v + 1 ∨
    (markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v)) := by
  obtain ⟨S⟩ := link_exists (G := G) v
  obtain ⟨c,proper⟩ := face_three_color G
  have uniq {i j} (a : whiteBend (M P r S) (E P r S) i) (b : whiteBend (M P r S) (E P r S) j) :=
    S.faces (around_distinct G c proper (S.incident i) (S.incident j)
      ((white_color P r S c proper white a).trans (white_color P r S c proper white b).symm))
  have e := read_edges P r S
  rw [←read_mark P r S]
  rcases white_table (M P r S) (E P r S) (fun _ _ => uniq) with h | ⟨h,i,bend,mi⟩
  · exact Or.inl (by omega)
  obtain ⟨p,fan,wh,up⟩ := white_fan P r S white bend
  obtain ⟨vp,bq⟩ := off_tip P r S sq white fan wh up
  have rad := height_of_radius P r (S.incident i)
  simp [M,marked,white,phase] at rad mi
  exact Or.inr ⟨by omega,Or.inr ⟨p,S.nbr i,S.face i,fan,G.symmetric _ _ (S.adjacent i),vp,
    S.incident i,bq,by omega⟩⟩

theorem center_index_bound (sq : r.val.length = 4) :
    n ≤ 2*(Finset.univ.filter (selected P r)).card + 4 := by
  classical
  let bad := Finset.univ.filter (fun v : Fin n => selectedDegree P r v + 1 < markedCount P r v)
  have localBound (x : Fin n) := (show markedCount P r x ≤ selectedDegree P r x + 1 ∨
      markedCount P r x ≤ selectedDegree P r x + 2 ∧ Critical P r (center x) from by
    cases e : P.part x with
    | false => exact black_local_index P r e
    | true => exact white_local_index P r sq e)
  have crit : ∀ s ∈ bad.image (Site.center (G := G)), Critical P r s := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
    exact ((localBound x).resolve_left (Nat.not_le.mpr (Finset.mem_filter.mp hx).2)).2
  have budget := joint_budget P r sq crit
  rw [Finset.card_image_of_injective _ (fun _ _ e => Site.center.inj e)] at budget
  have per (x : Fin n) : markedCount P r x ≤ selectedDegree P r x + 1 + (if x ∈ bad then 1 else 0) := by
    by_cases h : x ∈ bad
    · simp [h]; have := localBound x; omega
    · have le : markedCount P r x ≤ selectedDegree P r x + 1 := by simpa [bad] using h
      simpa [h] using le
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => per x)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree] at sum
  change (∑ x : Fin n, markedCount P r x) ≤ 2*(Finset.univ.filter (selected P r)).card + n + bad.card at sum
  have h := marked_euler P r
  omega

theorem peak_quota {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    slots P r 0 B = 0 ∧ slots P r 0 C = 0 ∧ slots P r 0 A = 2 + slots P r 2 A ∧
    (Finset.univ.filter (selected P r)).card + 4 = 2*A.length+B.length := by
  have upper := raw_budget part ac bc cc qa qb qc P r ra sq
  have lower := center_index_bound P r sq
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have sizes := quota_geometry part ac bc cc qa qb qc
  have quota := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  omega

end HeZhang.FacialMap.Sphere.Branch600

#print axioms HeZhang.FacialMap.Sphere.Branch600.center_index_bound
#print axioms HeZhang.FacialMap.Sphere.Branch600.peak_quota
