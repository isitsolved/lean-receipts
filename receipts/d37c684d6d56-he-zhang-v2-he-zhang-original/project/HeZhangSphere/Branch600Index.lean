import HeZhangSphere.Branch600Double
import HeZhangSphere.Branch330Fraction

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the six triangles around a primal center count the lower corners
at a black center and the upper corners at a white center. -/
noncomputable def marked (q : Face G) (x : Fin n) : Bool :=
  if P.part x then decide (height P r (center x) < height P r (corner q))
  else decide (height P r (corner q) < height P r (center x))

noncomputable def markedCount (x : Fin n) : Nat :=
  (Finset.univ.filter (fun q : Face G => x ∈ q.val ∧ marked P r q x)).card

noncomputable def selectedDegree (x : Fin n) : Nat :=
  (Finset.univ.filter (fun e : Edge G => atVertex x e ∧ selected P r e)).card

private theorem marked_face (q : Face G) :
    2*(q.val.filter (marked P r q)).length = q.val.length + 2*arity P r q := by
  let I (x : Fin n) := (marked P r q x).toNat
  let L := level P r
  have oriented {b w} (bq : b ∈ q.val) (wq : w ∈ q.val) (adj : w ∈ G.neighbors b)
      (black : P.part b = false) :
      I b + I w = 1 + (if L b ≠ L w then 1 else 0) := by
    have mb := height_of_radius P r bq
    have mw := height_of_radius P r wq
    have gm := centroid_gap r adj black
    have qm := height_mod P r (corner q)
    have white : P.part w = true := by simp [P.cross _ _ adj,black]
    simp [phase,black,white] at mb mw qm
    simp only [I,marked,black,white,Bool.false_eq_true,if_false,if_true,L,level]
    by_cases a : height P r (corner q) < height P r (center b) <;>
      by_cases t : height P r (center w) < height P r (corner q) <;>
      simp [a,t] <;> (try split_ifs) <;> omega
  have localEq (d : Fin n × Fin n) (hd : d ∈ darts q.val) :
      I d.1 + I d.2 = 1 + (if L d.1 ≠ L d.2 then 1 else 0) := by
    have adj := (dart_iff (G := G)).mpr ⟨_,List.mem_toFinset.mp q.property,hd⟩
    obtain ⟨xq,yq⟩ := dart_ends hd
    cases b : P.part d.1 with
    | false => exact oriented xq yq adj b
    | true => simpa only [ne_comm (a := L d.2),add_comm (I d.2)] using
        oriented yq xq (G.symmetric _ _ adj) (by simp [P.cross _ _ adj,b])
  have cnt (ds : List (Fin n × Fin n)) (ok : ∀ d ∈ ds, d ∈ darts q.val) :
      ((ds.map Prod.fst).map I).sum + ((ds.map Prod.snd).map I).sum =
        ds.length + (ds.filter (fun d => decide (L d.1 ≠ L d.2))).length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have h := localEq d (ok _ (by simp))
      have rec := ih (fun v hv => ok _ (by simp [hv]))
      by_cases ne : L d.1 ≠ L d.2 <;> simp [ne,List.filter_cons] at h rec ⊢ <;> omega
  have sumI (xs : List (Fin n)) : (xs.map I).sum = (xs.filter (marked P r q)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases e : marked P r q x <;> simp [I,e,List.filter_cons,ih,Nat.add_comm]
  have rot : (q.val.rotateLeft 1).Perm q.val := by
    dsimp only [List.rotateLeft]; split
    · rfl
    · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
  have first : (darts q.val).map Prod.fst = q.val := List.map_fst_zip rot.length_eq.ge
  have last : (darts q.val).map Prod.snd = q.val.rotateLeft 1 := List.map_snd_zip rot.length_eq.le
  have h := cnt (darts q.val) (fun _ => id)
  rw [first,last,(rot.map I).sum_eq,sumI,darts_length] at h
  have a := degree_eq_twice_arity P r q
  change ((darts q.val).filter (fun d => decide (L d.1 ≠ L d.2))).length = _ at a
  omega

theorem marked_euler :
    2 * (∑ x : Fin n, markedCount P r x) = 3*n + 2*(Finset.univ.filter (selected P r)).card := by
  classical
  have h (x : Fin n) : markedCount P r x = ∑ q : Face G,
      if x ∈ q.val ∧ marked P r q x then 1 else 0 := by simp [markedCount,Finset.sum_boole]
  have count (q : Face G) : (∑ x : Fin n, if x ∈ q.val ∧ marked P r q x then 1 else 0) =
      (q.val.filter (marked P r q)).length := by
    rw [Finset.sum_boole]
    have eq : Finset.univ.filter (fun x => x ∈ q.val ∧ marked P r q x) =
        (q.val.filter (marked P r q)).toFinset := by ext; simp
    rw [eq,List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [count]
  rw [Finset.mul_sum]
  simp_rw [marked_face]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Branch222.support_card_eq_sum]
  congr 1
  rw [Finset.sum_coe_sort _ List.length,List.sum_toFinset _ (faces_nodup G),←dart_count G]
  simp [List.length_flatMap,Function.comp_def,darts_length]

theorem sum_selectedDegree : (∑ x : Fin n, selectedDegree P r x) =
    2*(Finset.univ.filter (selected P r)).card := by
  classical
  have expand (x : Fin n) : selectedDegree P r x = ∑ e : Edge G,
      if atVertex x e ∧ selected P r e then 1 else 0 := by simp [selectedDegree,Finset.sum_boole]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have per (e : Edge G) : (∑ x : Fin n, if atVertex x e ∧ selected P r e then 1 else 0) =
      if selected P r e then 2 else 0 := by
    by_cases h : selected P r e
    · simp only [h,and_true,if_true,Finset.sum_boole]
      have eq : Finset.univ.filter (fun x => atVertex x e) = {src G e,dst G e} := by ext; simp [atVertex,eq_comm]
      rw [eq,Finset.card_pair (show src G e ≠ dst G e from unequal G e.val)]
      rfl
    · simp [h]
  simp_rw [per]
  simp [←Finset.sum_filter,Nat.mul_comm]

end HeZhang.FacialMap.Sphere.Branch600
