import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem contacts_comm (M : Perfect G) (q t : Face G) : (contacts M q t).card = (contacts M t q).card := by
  let swap {a b : Face G} (v : ↥(contacts M a b)) : ↥(contacts M b a) :=
    ⟨M.mate v,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp v.property).2,
      by rw [M.invol]; exact List.mem_toFinset.mp (Finset.mem_filter.mp v.property).1⟩⟩
  let p : ↥(contacts M q t) ≃ ↥(contacts M t q) := ⟨swap,swap,fun x => Subtype.ext (M.invol x),
    fun x => Subtype.ext (M.invol x)⟩
  simpa using Fintype.card_congr p

theorem partition_peel {R : Fin n → Bool} {q : Face G} (inside : ∀ v ∈ q.val, R v = true) :
    (vertices R).card = q.val.length + (vertices (peel R q)).card := by
  have eq : vertices R = q.val.toFinset ∪ vertices (peel R q) := by
    ext v; by_cases h : v ∈ q.val <;> simp [vertices,peel,h]; exact inside v h
  have dj : Disjoint q.val.toFinset (vertices (peel R q)) := by
    apply Finset.disjoint_left.2
    intro v h hv; simp [vertices,peel,List.mem_toFinset.mp h] at hv
  rw [eq,Finset.card_union_of_disjoint dj,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1]

theorem peel_large_four {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) (alt : ∀ f ∈ B ++ C, alternating M f)
    {q : Face G} (qa : q.val ∈ A) (many : 3 ≤ (border R M q).card)
    (big : 4 < (vertices R).card) (hex : ∀ f : Face G, f.val ∉ A → f.val.length = 6) :
    (border R M q).card = 3 ∧ boundaryLength (G := G) (peel R q) = 4 ∧
    4 < (vertices (peel R q)).card ∧ (vertices (peel R q)).card < (vertices R).card := by
  classical
  let T := peel R q
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (border R M q).card by omega)
  have uq := List.mem_toFinset.mp (Finset.mem_filter.mp hu).1
  have ru := (Finset.mem_filter.mp hu).2.1
  have full (v) (hv : v ∈ q.val) := (pure_same (avoided_pure avoid qa) hv uq).trans ru
  have per := peel_perimeter avoid part ac uses qa full
  have vert := partition_peel full
  have maxPort : border R M q ⊆ leaves M R :=
    fun v h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have limit := Finset.card_le_card maxPort
  rw [leaves_count avoid part ac uses,four] at limit
  change boundaryLength (G := G) T + _ = _ at per
  change (vertices R).card = q.val.length + (vertices T).card at vert
  have qlen := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have inhabited : (vertices T).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! empty
    have none := Finset.card_eq_zero.mp (show (vertices T).card = 0 by omega)
    have off (v) : T v = false := by
      cases t : T v
      · rfl
      · have h : v ∈ vertices T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩
        simp [none] at h
    have p0 : boundaryLength (G := G) T = 0 := by simp [boundaryLength,off]
    omega
  obtain ⟨v,vt⟩ := inhabited
  have tv := (Finset.mem_filter.mp vt).2
  have tu : T u = false := by simp [T,peel,uq]
  have lb := at_least_three_crossings (G := G) T ⟨_,tv⟩ ⟨_,tu⟩
  have card : (border R M q).card = 3 := by omega
  have qhex : q.val.length = 6 := by omega
  have t4 : boundaryLength (G := G) T = 4 := by omega
  refine ⟨card,t4,?_,peel_smaller ⟨_,uq,ru⟩⟩
  change 4 < (vertices T).card
  by_contra! small
  obtain ⟨t,ta,vt'⟩ := class_owner part ac v
  have next := peel_avoids avoid ac qa
  have tsub : t.val.toFinset ⊆ vertices T := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (pure_same (avoided_pure next ta) (List.mem_toFinset.mp hz) vt').trans tv⟩
  have le := Finset.card_le_card tsub
  have nd := (G.facial _ (List.mem_toFinset.mp t.property)).1
  rw [List.toFinset_card_of_nodup nd] at le
  have tl := (G.facial _ (List.mem_toFinset.mp t.property)).2
  have sq : t.val.length = 4 := by omega
  have eq := Finset.eq_of_subset_of_card_le tsub (by rw [List.toFinset_card_of_nodup nd,sq]; exact small)
  have ne : q ≠ t := by
    rintro rfl; have : T v = false := by simp [T,peel,vt']
    simp_all
  have few := square_few_contacts part ac uses alt qa ta ne sq hex
  have cut (z) (zq : z ∈ q.val) : R (M.mate z) = true ↔ M.mate z ∈ t.val := by
    have mq := bc_exits_owner part uses qa zq
    have te := Finset.ext_iff.mp eq (M.mate z)
    simpa [vertices,T,peel,mq] using te.symm
  have partition : (contacts M q t).card + (border R M q).card = q.val.length := by
    have rest : q.val.toFinset.filter (fun z => M.mate z ∉ t.val) = border R M q := by
      ext z; by_cases zq : z ∈ q.val
      · simp [border,zq,full _ zq,←cut _ zq]
      · simp [border,zq]
    have p := Finset.filter_card_add_filter_neg_card_eq_card (s := q.val.toFinset) (fun z => M.mate z ∈ t.val)
    rw [rest,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1] at p
    exact p
  rw [contacts_comm M q t] at partition
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.peel_large_four
