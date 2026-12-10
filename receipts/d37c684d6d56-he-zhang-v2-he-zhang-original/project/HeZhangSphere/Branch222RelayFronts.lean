import HeZhangSphere.Branch222RelayBands

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem third_base_color {q : Face G} {u : Fin n} (th : Third P r q u)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e)) : c q = c r := by
  obtain ⟨_,_,_,_,_,k,p,b,arm,arr,_⟩ := third_terminal P r th
  exact Branch411.arrival_color P r c proper (arm.fan P r) arr

/-- Any two one-third exits into the same short fractional endpoint
would use the same root-colored terminal corner. That corner has only
one black rim vertex opposite its low entrance. -/
theorem short_arm_unique {u v w : Fin n} (a : ShortArm P r u w) (b : ShortArm P r v w) : u = v := by
  obtain ⟨q,th,tw⟩ := a
  obtain ⟨t,th',tw'⟩ := b
  obtain ⟨c,proper⟩ := face_three_color G
  have eq : q = t := around_distinct G c proper (touch_ends tw).2 (touch_ends tw').2
    ((third_base_color P r th c proper).trans (third_base_color P r th' c proper).symm)
  subst t
  obtain ⟨_,z,_,_,low,_⟩ := third_terminal P r th
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) low.1
  have black {a} (ta : Touch q.val z a) : P.part a = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) ta),low.2.1]
  have far : ¬Touch q.val z u := fun t => Nat.lt_asymm low.2.2.1 (th.rise _ t.symm)
  have far' : ¬Touch q.val z v := fun t => Nat.lt_asymm low.2.2.1 (th'.rise _ t.symm)
  by_contra uv
  have nd : [x,y,u,v].Nodup := by
    simp [xy,uv,show x ≠ u from fun h => far (h ▸ tx),show y ≠ u from fun h => far (h ▸ ty),
      show x ≠ v from fun h => far' (h ▸ tx),show y ≠ v from fun h => far' (h ▸ ty)]
  have count := packing_length [x,y,u,v] (q.val.filter (fun x => !P.part x)) nd
    (by simp [(touch_ends tx).2,(touch_ends ty).2,black tx,black ty,th.black,th'.black,th.incident,th'.incident])
  have cap := face_whites P q
  have len := (List.filter_append_perm P.part q.val).length_eq
  have size := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_cons,List.length_nil,List.length_append] at count len
  omega

theorem short_arm_floor {v w : Fin n} (a : ShortArm P r v w) :
    level P r v = level P r w ∧ height P r (center w) = height P r (center v)+2 := by
  obtain ⟨q,th,tw⟩ := a
  have hs := third_side_high P r th tw
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  unfold level
  omega

theorem fractional_arm_height {v w : Fin n} (a : FractionalArm P r v w) :
    level P r v ≤ level P r w := by
  rcases a with a|⟨g,hg,toPeak⟩
  · exact (short_arm_floor P r a).1.le
  have up := strand_above P r toPeak (show 6*(level P r v) < height P r (corner g) by omega)
  have b := (via_symm up).1
  change _ < height P r (center w) at b
  change level P r v ≤ height P r (center w)/6
  omega

theorem upper_arm_floor {v w : Fin n} (a : UpperArm P r v (center w)) :
    level P r v < level P r w := by
  obtain ⟨g,hg,toPeak⟩ := a
  have up := strand_above P r toPeak (show 6*(level P r v+1)-1 < height P r (corner g) by omega)
  have b := (via_symm up).1
  change _ < height P r (center w) at b
  change level P r v < height P r (center w)/6
  omega

/-- Equal saddle floors force both shared arms to cross an integer
level. With unequal floors the earlier arm always crosses one. -/
theorem relay_shared_floors {u v w : Fin n} {p t : Face G}
    (a : MixedExit P r u p w) (b : MixedExit P r v t w) (uv : u ≠ v) (ord : level P r u ≤ level P r v) :
    UpperArm P r u (center w) ∧
      (level P r u = level P r v → UpperArm P r v (center w)) := by
  have long (au : ShortArm P r u w) : False := by
    rcases b.fractionalArm with bv|bv
    · exact uv (short_arm_unique P r au bv)
    · have e := (short_arm_floor P r au).1
      have g := upper_arm_floor P r bv
      omega
  refine ⟨a.fractionalArm.resolve_left long,fun same => b.fractionalArm.resolve_left ?_⟩
  intro bv
  have e := (short_arm_floor P r bv).1
  have g := upper_arm_floor P r (a.fractionalArm.resolve_left long)
  omega

#print axioms short_arm_unique
#print axioms relay_shared_floors
end HeZhang.FacialMap.Sphere.Branch222
