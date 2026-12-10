import HeZhangSphere.Branch600Cap
import HeZhangSphere.PatchStep

namespace HeZhang.FacialMap.Sphere.Disk
open Fold Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

def AdjacentSquares (G : Map n) : Prop :=
  ∃ (f g : Face G) (v : Fin n), f ≠ g ∧ f.val.length = 4 ∧ g.val.length = 4 ∧
    v ∈ f.val ∧ v ∈ g.val

/-- Adjacent vertices of a square with contacts to the same patch force
another square incident to their shared edge. -/
theorem contacts_force_adjacent_squares (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) {M : Perfect G} (alt : ∀ f ∈ B ++ C, alternating M f)
    {q t : Face G} (qa : q.val ∈ A) (ta : t.val ∈ A) (ne : q ≠ t) (sq : t.val.length = 4) {x y}
    (xt : x ∈ t.val) (yt : y ∈ t.val) (xy : y ∈ G.neighbors x)
    (qx : M.mate x ∈ q.val) (qy : M.mate y ∈ q.val) : AdjacentSquares G := by
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := edge_faces xy
  obtain ⟨g,nt,xg,yg⟩ : ∃ g : Face G, g ≠ t ∧ x ∈ g.val ∧ y ∈ g.val := by
    by_cases aeq : a = t
    · exact ⟨b,aeq ▸ Ne.symm ab,xb,yb⟩
    · exact ⟨a,aeq,xa,ya⟩
  have ga : g.val ∉ A := fun h => nt (Subtype.ext (common_vertex_unique (cover_separates ac) h ta xg xt))
  have inBC : g.val ∈ B ++ C := by
    simpa [List.append_assoc,ga] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  have mgx := alternating_closed (alt _ inBC) xg
  have mgy := alternating_closed (alt _ inBC) yg
  have xne : x ≠ y := unequal G (dartOf G xy)
  have inj : Function.Injective M.mate := Function.Involutive.injective M.invol
  have gm := (two_common_touch (fun eq : g = q => ga (eq ▸ qa)) (fun e => xne (inj e)) mgx qx mgy qy).1
  have apart {u v} (ut : u ∈ t.val) (vq : v ∈ q.val) : u ≠ v := fun eq =>
    ne (Subtype.ext (common_vertex_unique (cover_separates ac) qa ta vq (eq ▸ ut)))
  have gs : g.val.length = 4 := (G.facial _ (List.mem_toFinset.mp g.property)).2.resolve_right
    (fun six => Branch600.hex_no_square six (facial_induced xy xg yg)
      (facial_induced (M.adjacent y) yg mgy) gm.symm (facial_induced (M.adjacent x) xg mgx).symm
      (apart xt qy) (apart yt qx))
  exact ⟨g,t,x,nt,gs,sq,xg,xt⟩

theorem square_few_contacts_of_separation (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (separate : ¬AdjacentSquares G)
    {M : Perfect G} (alt : ∀ f ∈ B ++ C, alternating M f)
    {q t : Face G} (qa : q.val ∈ A) (ta : t.val ∈ A) (ne : q ≠ t) (sq : t.val.length = 4) :
    (contacts M t q).card ≤ 2 := by
  classical
  let U := contacts M t q
  by_contra! large
  have le : U ⊆ t.val.toFinset := Finset.filter_subset _ _
  have rem := Finset.card_sdiff_add_card_eq_card le
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp t.property)).1,sq] at rem
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by change 2 < U.card at large; omega)
  have xt := List.mem_toFinset.mp (le hx)
  obtain ⟨a,b,ab,xa,xb⟩ := two_neighbors (List.mem_toFinset.mp t.property) xt
  have outside {y} (h : Touch t.val x y) : y ∈ t.val.toFinset \ U := by
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (touch_ends h).2,fun hy => ?_⟩
    exact separate (contacts_force_adjacent_squares part ac alt qa ta ne sq xt (List.mem_toFinset.mp (le hy))
      (touch_adj (List.mem_toFinset.mp t.property) h) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have sub : ({a,b} : Finset _) ⊆ t.val.toFinset \ U :=
    Finset.insert_subset (outside xa) (Finset.singleton_subset_iff.mpr (outside xb))
  have le := Finset.card_le_card sub
  simp [ab] at le
  change 2 < U.card at large
  omega

/-- A four-cut avoiding A can be shortened by removing an A patch with
three or more gates whenever all square faces are separated. The new
perimeter is four and the remaining shore still has more than four vertices. -/
theorem peel_large_four_of_separation {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (separate : ¬AdjacentSquares G)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) (alt : ∀ f ∈ B ++ C, alternating M f)
    {q : Face G} (qa : q.val ∈ A) (many : 3 ≤ (border R M q).card)
    (big : 4 < (vertices R).card) :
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
  have few := square_few_contacts_of_separation part ac separate alt qa ta ne sq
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
#print axioms HeZhang.FacialMap.Sphere.Disk.peel_large_four_of_separation
