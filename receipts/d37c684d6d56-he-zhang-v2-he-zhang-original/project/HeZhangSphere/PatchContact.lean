import HeZhangSphere.PatchPeel

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem two_rim_options {g : Face G} {u a b v} (ta : Touch g.val u a) (tb : Touch g.val u b)
    (ne : a ≠ b) (tv : Touch g.val u v) : v = a ∨ v = b := by
  have nd := (G.facial _ (List.mem_toFinset.mp g.property)).1
  have p : (g.val.rotateLeft 1).Perm g.val := by
    dsimp only [List.rotateLeft]; split
    · rfl
    · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
  have fst : ((darts g.val).map Prod.fst).Nodup := by rw [darts,List.map_fst_zip p.length_eq.ge]; exact nd
  have snd : ((darts g.val).map Prod.snd).Nodup := by rw [darts,List.map_snd_zip p.length_eq.le]; exact p.symm.nodup nd
  have out {a b} (ha : (u,a) ∈ darts g.val) (hb : (u,b) ∈ darts g.val) : a = b :=
    congrArg Prod.snd (List.inj_on_of_nodup_map fst ha hb rfl)
  have incoming {a b} (ha : (a,u) ∈ darts g.val) (hb : (b,u) ∈ darts g.val) : a = b :=
    congrArg Prod.fst (List.inj_on_of_nodup_map snd ha hb rfl)
  rcases ta with i|i <;> rcases tb with j|j <;> rcases tv with t|t <;>
    first | exact Or.inl (out t i) | exact Or.inr (out t j) | exact Or.inl (incoming t i) |
    exact Or.inr (incoming t j) | exact False.elim (ne (out i j)) | exact False.elim (ne (incoming i j))

private theorem square_of_rim {g : Face G} {x y z w : Fin n} (xy : Touch g.val x y)
    (yz : Touch g.val y z) (zw : Touch g.val z w) (wx : Touch g.val w x)
    (xz : x ≠ z) (yw : y ≠ w) : g.val.length = 4 := by
  classical
  let S := ({x,y,z,w} : Finset (Fin n))
  let R (v : Fin n) := decide (v ∈ S)
  have closed {u v} (inS : u ∈ S) (edge : Touch g.val u v) : v ∈ S := by
    rcases (show u = x ∨ u = y ∨ u = z ∨ u = w by simpa [S] using inS) with rfl|rfl|rfl|rfl
    · rcases two_rim_options xy wx.symm yw edge with rfl|rfl <;> simp [S]
    · rcases two_rim_options xy.symm yz xz edge with rfl|rfl <;> simp [S]
    · rcases two_rim_options yz.symm zw yw edge with rfl|rfl <;> simp [S]
    · rcases two_rim_options wx zw.symm xz edge with rfl|rfl <;> simp [S]
  have pure : g ∉ mixedFaces G R := by
    intro h
    obtain ⟨d,hd,a,b⟩ := mixed_iff_exit.mp h
    exact (of_decide_eq_false b) (closed (of_decide_eq_true a) (Or.inl hd))
  have sub : g.val.toFinset ⊆ S := fun v hv => of_decide_eq_true ((pure_same pure
    (List.mem_toFinset.mp hv) (Fold.touch_ends xy).1).trans (by simp [R,S]))
  have le := Finset.card_le_card sub
  have l : S.card ≤ 4 := by
    have := Finset.card_insert_le x ({y,z,w} : Finset _)
    have := Finset.card_insert_le y ({z,w} : Finset _)
    have := Finset.card_insert_le z ({w} : Finset _)
    simp only [Finset.card_singleton] at *
    unfold S; omega
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1] at le
  rcases (G.facial _ (List.mem_toFinset.mp g.property)).2 with h|h <;> omega

theorem contacts_force_square (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) (alt : ∀ f ∈ B ++ C, alternating M f)
    {q t : Face G} (qa : q.val ∈ A) (ta : t.val ∈ A) (ne : q ≠ t) {x y}
    (xt : x ∈ t.val) (yt : y ∈ t.val) (xy : y ∈ G.neighbors x)
    (qx : M.mate x ∈ q.val) (qy : M.mate y ∈ q.val) :
    ∃ g : Face G, g.val ∉ A ∧ g.val.length = 4 := by
  obtain ⟨a,b,ab,xa,ya,xb,yb⟩ := Fold.edge_faces xy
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
  exact ⟨g,ga,square_of_rim (facial_induced xy xg yg) (facial_induced (M.adjacent y) yg mgy)
    gm.symm (facial_induced (M.adjacent x) xg mgx).symm (apart xt qy) (apart yt qx)⟩

def contacts (M : Perfect G) (t q : Face G) := t.val.toFinset.filter (fun v => M.mate v ∈ q.val)

theorem square_few_contacts (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) (alt : ∀ f ∈ B ++ C, alternating M f)
    {q t : Face G} (qa : q.val ∈ A) (ta : t.val ∈ A) (ne : q ≠ t) (sq : t.val.length = 4)
    (hex : ∀ f : Face G, f.val ∉ A → f.val.length = 6) : (contacts M t q).card ≤ 2 := by
  classical
  let U := contacts M t q
  by_contra! large
  have le : U ⊆ t.val.toFinset := Finset.filter_subset _ _
  have rem := Finset.card_sdiff_add_card_eq_card le
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp t.property)).1,sq] at rem
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by change 2 < U.card at large; omega)
  have xt := List.mem_toFinset.mp (le hx)
  obtain ⟨a,b,ab,xa,xb⟩ := two_neighbors (List.mem_toFinset.mp t.property) xt
  have fail {y} (h : Touch t.val x y) : y ∉ U := by
    intro hy
    obtain ⟨g,ga,gs⟩ := contacts_force_square part ac uses alt qa ta ne xt (List.mem_toFinset.mp (le hy))
      (touch_adj (List.mem_toFinset.mp t.property) h) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have := hex g ga; omega
  have outside {y} (h : Touch t.val x y) : y ∈ t.val.toFinset \ U :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (Fold.touch_ends h).2,fail h⟩
  have sub : ({a,b} : Finset _) ⊆ t.val.toFinset \ U :=
    Finset.insert_subset (outside xa) (Finset.singleton_subset_iff.mpr (outside xb))
  have le := Finset.card_le_card sub
  simp [ab] at le
  change 2 < U.card at large
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.square_few_contacts
