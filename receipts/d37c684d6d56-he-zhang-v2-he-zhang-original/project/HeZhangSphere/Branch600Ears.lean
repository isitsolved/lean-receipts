import HeZhangSphere.Branch600Corners

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

theorem LayerRepair.without_saddles (a : LayerRepair P r f p) (none : saddles P r = ∅) :
    f = initial P r := by
  funext v
  by_contra diff
  obtain ⟨_,all⟩ := a.history
  obtain ⟨t,_⟩ := all v diff
  have := t.property
  simp [none] at this

theorem same_levels (v : Fin n) : corrected P r (initial P r) v = level P r v := by simp [corrected]

theorem unshifted_plateau {x y} (a : Anchored P r p (initial P r) x y)
    (h : BalancedLevel P r s (initial P r) x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r (initial P r)) s (!s r) k) = 6) :
    plateau P r (initial P r) s k false = ∅ ∧
    (plateau P r (initial P r) s k true).card = 2 := by
  classical
  have empty : plateau P r (initial P r) s k false = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro v hv
    obtain ⟨black,lk,pure⟩ := (Finset.mem_filter.mp hv).2
    rw [same_levels] at lk
    obtain ⟨q,vq,ht⟩ := black_has_low_corner P r black
    have m := height_mod P r (corner q)
    simp only [phase] at m
    unfold level at lk
    have sg := a.layers.small_corner P r h.cut (g := q) (by omega)
    have eq := sg.symm.trans (pure q vq)
    cases b : s r <;> simp [b] at eq
  have mass := a.layers.plateau_mass P r h.cut (h.zero _)
  rw [six,empty] at mass
  norm_num at mass
  exact ⟨empty,by omega⟩

/-- Every low neighbour of a pure unchanged white gives a live root arm,
including the specified neighbour as its terminal black center. -/
theorem arm_at_neighbour (a : Anchored P r p (initial P r) x y)
    (h : BalancedLevel P r s (initial P r) x y k) {v u : Fin n}
    (wv : v ∈ plateau P r (initial P r) s k true) (adj : v ∈ G.neighbors u)
    (out : highPart (corrected P r (initial P r)) s (!s r) k u = false) :
    ∃ base j, ∃ arm : Arm P r base k j u, v ∉ j.val := by
  classical
  obtain ⟨white,lk,pure⟩ := (Finset.mem_filter.mp wv).2
  rw [same_levels] at lk
  have black : P.part u = false := by have c := P.cross _ _ adj; cases b : P.part u <;> simp_all
  have high (g : Face G) (vg : v ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have gt : ¬height P r (corner g) ≤ 6*k := by
      intro le
      have eq := (a.layers.small_corner P r h.cut le).symm.trans (pure g vg)
      cases b : s r <;> simp [b] at eq
    have hm := height_mod P r (corner g)
    have rad := height_of_radius P r vg
    simp [phase,white] at hm rad; unfold level at lk; omega
  have ul : level P r u = k := by
    rcases level_step r adj black with eq|eq
    · omega
    · by_contra ne
      have gt : k < corrected P r (initial P r) u := by rw [same_levels]; omega
      obtain ⟨g,_,_,ug,vg,_⟩ := edge_faces adj
      have yes : highPart (corrected P r (initial P r)) s (!s r) k u = true :=
        decide_eq_true ⟨gt,pure g vg ▸ strict_off_level h.cut gt.ne' (f := g) ug⟩
      simp [yes] at out
  obtain ⟨q,uq,qh⟩ := black_has_low_corner P r black
  have qm := height_mod P r (corner q)
  simp only [phase] at qm
  unfold level at ul
  have qk : height P r (corner q) = 6*k := by omega
  have vq : v ∉ q.val := fun m => by have := high q m; omega
  have fan : Fan P r q u := ⟨black,uq,fun t ut tq => by
    rw [qk]; exact high t (other_corners_shared adj uq vq ut tq)⟩
  obtain ⟨base,j,arm,ht⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j
  exact ⟨base,q,arm,vq⟩

theorem unshifted_ear (a : Anchored P r p (initial P r) x y) (sq : r.val.length = 4)
    (h : BalancedLevel P r s (initial P r) x y k)
    (six : boundaryLength (G := G) (highPart (corrected P r (initial P r)) s (!s r) k) = 6)
    {v : Fin n} (wv : v ∈ plateau P r (initial P r) s k true) :
    let R := highPart (corrected P r (initial P r)) s (!s r) k
    ∃! b, v ∈ G.neighbors b ∧ R b = false := by
  classical
  let W := plateau P r (initial P r) s k true
  let R := highPart (corrected P r (initial P r)) s (!s r) k
  let roots := (r.val.filter (fun x => !P.part x)).toFinset
  have number := (unshifted_plateau P r a h six).2
  obtain ⟨z,zw,zv⟩ : ∃ z ∈ W, z ≠ v := by
    obtain ⟨i,j,ij,mi⟩ := Finset.card_eq_two.mp (show W.card = 2 from number)
    by_cases vi : v = i
    · exact ⟨j,by rw [mi]; simp,by exact vi ▸ ij.symm⟩
    · exact ⟨i,by rw [mi]; simp,Ne.symm vi⟩
  have ear {z} (m : z ∈ W) : ∃ base, base ∈ roots ∧ Ear P r k base z := by
    obtain ⟨white,atK,pure⟩ := (Finset.mem_filter.mp m).2
    rw [same_levels] at atK
    obtain ⟨v,vr,vb,hit⟩ := ear_of_pure P r a.layers h.cut white atK pure
    exact ⟨v,by simp [roots,vr,vb],hit⟩
  obtain ⟨bz,mz,ez⟩ := ear zw
  obtain ⟨bv,mv,ev⟩ := ear wv
  have bzv : bz ≠ bv := fun eq => zv ((eq ▸ ez).unique P r ev)
  have size : roots.card = 2 := by
    have white := face_whites P r
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at sum
    change (List.filter _ _).toFinset.card = 2
    rw [List.toFinset_card_of_nodup (((G.facial _ (List.mem_toFinset.mp r.property)).1).filter _)]
    omega
  have pair : roots = {bz,bv} := (Finset.eq_of_subset_of_card_le
    (show ({bz,bv} : Finset (Fin n)) ⊆ roots by intro t mt; rcases Finset.mem_insert.mp mt with eq|rest; exact eq ▸ mz; exact Finset.mem_singleton.mp rest ▸ mv)
    (by simp [size,bzv])).symm
  obtain ⟨q,b,arm,bv',vq⟩ := ev
  have qh := arm_height P r arm
  have fan := arm.fan P r
  have root := a.layers.small_corner P r h.cut qh.le
  have out : R b = false := by
    cases c : R b
    · rfl
    · have eq := root.symm.trans ((of_decide_eq_true c).2 q fan.2.1)
      cases sr : s r <;> simp [sr] at eq
  refine ⟨b,⟨bv',out⟩,?_⟩
  rintro u ⟨vu,ru⟩
  obtain ⟨d,t,other,vt⟩ := arm_at_neighbour P r a h wv vu ru
  have rt := other.base_fan P r
  have dm : d ∈ roots := by simp [roots,rt.1,rt.2.1]
  rw [pair] at dm
  rcases Finset.mem_insert.mp dm with eq|rest
  · subst d; exact False.elim (zv (ez.unique P r ⟨t,u,other,vu,vt⟩))
  · have eq := Finset.mem_singleton.mp rest
    subst d; exact (other.deterministic P r arm).2

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.unshifted_ear
