import HeZhangSphere.Branch330MixedJoin
import HeZhangSphere.Branch330IntegerKind
import HeZhangSphere.Branch330First
import HeZhangSphere.Branch222Common

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch222
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem mixed_slots {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s p t : Face G}
    (only : ∀ q : Face G, 2 ≤ arity P r q → q = s) (pr : p ≠ r) (tr : t ≠ r) (pt : p ≠ t)
    (p0 : arity P r p = 0) (t0 : arity P r t = 0) :
    ∀ g : Face G, (arity P r g : ℚ) + (if g = r then 1 else 0) +
      (if g = p then 1 else 0) + (if g = t then 1 else 0) - (if g = s then 1 else 0) = 1 := by
  classical
  let m (g : Face G) : ℚ := arity P r g + (if g = r then 1 else 0) +
    (if g = p then 1 else 0) + (if g = t then 1 else 0) - (if g = s then 1 else 0)
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have bound (g : Face G) : m g ≤ 1 := by
    by_cases rg : g = r
    · subst g; simp [m,r0,pr.symm,tr.symm]; split_ifs <;> norm_num
    by_cases gp : g = p
    · subst g; simp [m,p0,pr,pt]; split_ifs <;> norm_num
    by_cases gt : g = t
    · subst g; simp [m,t0,tr,pt.symm]; split_ifs <;> norm_num
    by_cases gs : g = s
    · simp only [m,if_neg rg,if_neg gp,if_neg gt,if_pos gs,add_zero]; have cp : (arity P r g : ℚ) ≤ 2 := by exact_mod_cast arity_le_two P r sq g
      linarith
    · have cp : arity P r g ≤ 1 := by
        have h : ¬2 ≤ arity P r g := fun h => gs (only g h)
        omega
      simpa [m,rg,gp,gt,gs] using (show (arity P r g : ℚ) ≤ 1 by exact_mod_cast cp)
  have start := (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  have ia := color_incidence G A (fun l h => part.mem_iff.mp (by simp [h])) ac
  have ic := color_incidence G C (fun l h => part.mem_iff.mp (by simp [h])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  have total : (∑ g : Face G, arity P r g) + 2 = Fintype.card (Face G) := by
    rw [←support_card_eq_sum,Fintype.card_coe,List.toFinset_card_of_nodup (faces_nodup G)]; omega
  have cast : (∑ g : Face G, (arity P r g : ℚ)) + 2 = Fintype.card (Face G) := by exact_mod_cast total
  have sum : (∑ g, m g) = ∑ _ : Face G, (1 : ℚ) := by
    simp only [m,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith
  intro g
  exact (Finset.sum_eq_sum_iff_of_le (fun g (_ : g ∈ (Finset.univ : Finset (Face G))) => bound g)).mp sum g (Finset.mem_univ g)

/-- In the ordinary double-bundle case, use its A peak to remove the
overfull slot. The same binary potential has precisely the root and the
original B peak left vacant, ready for the spanning augmentation. -/
theorem integer_only_occupancy {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G}
    (saddle : 2 ≤ arity P r s) (none : ∀ v : Fin n, ¬Critical P r (center v)) :
    ∃ (p : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ p ≠ r ∧
      arity P r p = 0 ∧ Branch600.Binary P f ∧ (supp P f).card + 3 = 2*A.length+B.length ∧
      (∀ x, level P r x < height P r (corner s)/6 → f x = initial P r x) ∧
      ∀ g, occupancyQ P f g = if g = r ∨ g = p then 0 else 1 := by
  classical
  obtain ⟨_,_,_,_,_,only⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  obtain ⟨t,f,ta,t0,above,bin,cost,low,occ⟩ := integer_repair_all P r part ac bc cc qa qb qc ra sq saddle
  have prof := (exact_profile P r part ac bc cc qa qb qc ra sq).2.1
  have has : 0 ∈ B.map (valence P r) := List.count_pos_iff.mp (by rw [prof]; decide)
  obtain ⟨v,vb,zv⟩ := List.mem_map.mp has
  have vG : v ∈ G.faces := part.mem_iff.mp (by simp [vb])
  let p : Face G := ⟨v,List.mem_toFinset.mpr vG⟩
  have p0 : arity P r p = 0 := by simpa [valence,p,vG] using zv
  have sep := (List.pairwise_append.mp (List.pairwise_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1).2.2
  have pr : p ≠ r := fun e => sep _ ra _ vb (congrArg Subtype.val e).symm
  have pt : p ≠ t := fun e => sep _ ta _ vb (congrArg Subtype.val e).symm
  have tr : t ≠ r := by intro e; rw [e,root_height] at above; omega
  have slots := mixed_slots P r part ac bc cc qa qb qc ra sq only pr tr pt p0 t0
  refine ⟨p,f,vb,pr,p0,bin,cost,low,fun g => ?_⟩
  rw [occ]
  have eq := slots g
  by_cases r' : g = r
  · subst g; simp [pr.symm] at eq ⊢; linarith
  by_cases p' : g = p
  · subst g; simp [pr] at eq ⊢; linarith
  simp [r',p'] at eq ⊢
  linarith

/-- All three vacancy transfers and the anchor fit into one actual binary
potential for either saddle order, including consecutive levels. -/
theorem mixed_occupancy {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ (x : Fin n) (c : Face G) (f : Fin n → ℚ), c.val ∈ C ∧ Branch600.Binary P f ∧
      (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0) := by
  classical
  have budget := saddle_counts P r sq
  let S := Finset.univ.filter (fun g : Face G => 2 ≤ arity P r g)
  let V := Finset.univ.filter (fun w : Fin n => Critical P r (center w))
  have si : s ∈ S := Finset.mem_filter.mpr ⟨by simp,saddle⟩
  have wi : w ∈ V := Finset.mem_filter.mpr ⟨by simp,frac⟩
  change S.card + V.card ≤ 2 at budget
  have sc := Finset.card_pos.mpr (show S.Nonempty from ⟨_,si⟩)
  have vc := Finset.card_pos.mpr (show V.Nonempty from ⟨_,wi⟩)
  have se : S = {s} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr si)
    (by rw [Finset.card_singleton]; omega)).symm
  have ve : V = {w} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr wi)
    (by rw [Finset.card_singleton]; omega)).symm
  have one (v : Fin n) (cv : Critical P r (center v)) : v = w := Finset.mem_singleton.mp
    (ve ▸ (show v ∈ V from Finset.mem_filter.mpr ⟨by simp,cv⟩))
  have only (g : Face G) (cg : 2 ≤ arity P r g) : g = s := Finset.mem_singleton.mp
    (se ▸ (show g ∈ S from Finset.mem_filter.mpr ⟨by simp,cg⟩))
  let col := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pick : ∃ (u g p : Face G) (x : Fin n) (k : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r k u f ∧
      Strand P r g (corner p) ∧ x ∈ u.val ∧ x ∈ g.val ∧ col u = col r ∧
      height P r (corner g) = height P r (corner u)+6 ∧ (lows P r u true).length ≤ 1 ∧
      ∃ v ∈ u.val, height P r (corner u) < height P r (center v) := by
    rcases frac with ⟨u,h⟩|⟨u,b,t,h⟩
    · obtain ⟨x,g,p,tx,xg,_,rise,arm⟩ := single_third_arm P r part ac bc cc qa qb qc ra sq h one
      obtain ⟨k,f,rep⟩ := root_to_third P r h
      obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r h
      exact ⟨u,g,p,x,k,f,rep,arm,(touch_ends tx).2,xg,wedge_color P r col proper wedge,rise,
        third_low_whites P r h,_,(touch_ends tx).2,h.rise _ tx⟩
    · obtain ⟨g,p,bg,wg,arm⟩ := single_two_thirds_arm P r part ac bc cc qa qb qc ra sq h one
      obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
      have rise := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      exact ⟨u,g,p,b,k,f,rep,arm,h.fan.2.1,bg,fan_root_color P r col proper h.fan,rise,
        fan_low_whites P r h.fan,_,h.fan.2.1,fan_black_high P r h.fan b h.fan.2.1 h.fan.1⟩
  obtain ⟨u,g,p,x,k,f,rep,arm,xu,xg,cr,rise,cap,up⟩ := pick
  obtain ⟨_,t,_,land⟩ := integer_port P r part ac bc cc qa qb qc ra sq saddle
  have high := land.integer_strand P r
  have endA := high.endpoint P r col proper
  have endB := arm.endpoint P r col proper
  have sg := saddle_root_color P r col proper saddle
  have ug : u ≠ g := by intro eq; rw [eq] at rise; omega
  have diff : col g ≠ col s := fun eq => ug (around_distinct G col proper xu xg (cr.trans (sg.symm.trans eq.symm)))
  have pr : p ≠ r := fun eq => diff (endB.1.symm.trans ((congrArg col eq).trans sg.symm))
  have pt : p ≠ t := fun eq => diff (endB.1.symm.trans ((congrArg col eq).trans endA.1))
  have tr := (land.integer_data P r col proper).1
  have slots := mixed_slots P r part ac bc cc qa qb qc ra sq only pr tr pt endB.2 endA.2
  obtain ⟨F,bin,cost,occ⟩ := mixed_join P r col proper rep land arm rise cr (fun c => diff (c.trans sg.symm)) tr cap up
  have holes (v : Face G) : occupancyQ P F v = 1 - (if v = u then 1 else 0) - (if v = g then 1 else 0) := by
    rw [occ]; linarith [slots v]
  obtain ⟨cv,cvC,xc⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange x))
  let c : Face G := ⟨cv,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [cvC]))⟩
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have noA {f} (fc : f ∈ C) : f ∉ A := fun fa => nd.2.2 _ (List.mem_append_left _ fa) _ fc rfl
  have noB {f} (fc : f ∈ C) : f ∉ B := fun fb => nd.2.2 _ (List.mem_append_right _ fb) _ fc rfl
  have colC : col c = 2 := by simp [col,classColor,c,noA cvC,noB cvC]
  have colU : col u = 0 := by rw [cr]; simp [col,classColor,ra]
  have nu : u ≠ c := fun e => by
    have ne : (0 : ZMod 3) ≠ 2 := by decide
    exact ne (colU.symm.trans ((congrArg col e).trans colC))
  have noPc : p.val ∉ C := by
    intro pc
    have prof := (exact_profile P r part ac bc cc qa qb qc ra sq).1
    have isZero : valence P r p.val = 0 := by simpa [valence,List.mem_toFinset.mp p.property] using endB.2
    exact List.count_eq_zero.mp prof (List.mem_map.mpr ⟨_,pc,isZero⟩)
  have ng : g ≠ c := by
    intro e
    have colP : col p = 2 := endB.1.trans ((congrArg col e).trans colC)
    have pm : p.val ∈ A ∨ p.val ∈ B := by
      simpa [noPc] using part.mem_iff.mpr (List.mem_toFinset.mp p.property)
    rcases pm with pa|pb
    · simp [col,classColor,pa] at colP
      revert colP; decide
    · by_cases pa : p.val ∈ A <;> simp [col,classColor,pa,pb] at colP <;> revert colP <;> decide
  have empty (e : Edge G) (xe : atVertex x e) : load P F e = 0 :=
    empty_star_of_two_holes P xu xg ug bin (by simp [holes,ug]) (by simp [holes,ug.symm]) xe
  obtain ⟨unit,size⟩ := fill_triangle P F bin x empty
  have init : supp P (initial P r) = Finset.univ.filter (selected P r) := Branch222.initial_support P r
  refine ⟨x,c,anchorPotential P F x,cvC,unit,?_,fun e he => by simp [anchor_load,he,empty e he],?_⟩
  · change (support P (anchorPotential P F x)).card = _
    rw [size,cost]; change (supp P (initial P r)).card + 3 = _
    rw [init]; exact (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  · intro v
    rw [Branch222.anchor_occupancy,holes]
    have xc' : x ∈ c.val := xc
    have iff : x ∈ v.val ↔ v = u ∨ v = g ∨ v = c := by
      constructor
      · exact triangle_faces xu xg xc' ug nu ng
      · rintro (rfl|rfl|rfl)
        · exact xu
        · exact xg
        · exact xc'
    by_cases vu : v = u
    · subst v; simp [ug,xu,nu]
    by_cases vg : v = g
    · subst v; simp [ug.symm,xg,ng]
    simp [vu,vg,iff]

theorem mixed_fill {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ (x : Fin n) (f : Fin n → ℚ), Branch600.Binary P f ∧
      (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      ∀ g, 1 ≤ occupancyQ P f g := by
  obtain ⟨x,c,f,_,bin,cost,full,occ⟩ := mixed_occupancy P r part ac bc cc qa qb qc ra sq saddle frac
  exact ⟨x,f,bin,cost,full,fun g => by rw [occ]; split_ifs <;> norm_num⟩

theorem mixed_fractional_first {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (_order : height P r (center w) < height P r (corner s)) :
    ∃ (x : Fin n) (f : Fin n → ℚ), Branch600.Binary P f ∧
      (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      ∀ g, 1 ≤ occupancyQ P f g :=
  mixed_fill P r part ac bc cc qa qb qc ra sq saddle frac

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fractional_first

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fill

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_occupancy

#print axioms HeZhang.FacialMap.Sphere.Branch330.integer_only_occupancy
