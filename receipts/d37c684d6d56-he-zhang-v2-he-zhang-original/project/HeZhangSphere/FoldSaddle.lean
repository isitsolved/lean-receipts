import HeZhangSphere.FoldTrace

namespace HeZhang.FacialMap.Sphere.Fold
open Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def below (q : Face G) (v : Fin n) : Bool :=
  decide (height P r (center v) < height P r (corner q))

noncomputable def lows (q : Face G) (white : Bool) :=
  q.val.filter (fun x => (P.part x == white) && below P r q x)

/-- The number of level arcs entering the vertex q. The facial incidence
identity below identifies this difference with half its selected edge degree. -/
noncomputable def arity (q : Face G) :=
  (lows P r q true).length - (lows P r q false).length

private theorem in_lows {q : Face G} {w x} :
    x ∈ lows P r q w ↔ x ∈ q.val ∧ P.part x = w ∧ height P r (center x) < height P r (corner q) := by
  simp [lows,below,and_assoc]

private theorem lows_nd (q : Face G) (w) : (lows P r q w).Nodup :=
  ((G.facial _ (List.mem_toFinset.mp q.property)).1).filter _

private theorem lows_bound (q : Face G) (w) : (lows P r q w).length ≤ 3 := by
  have white := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  cases w with
  | true =>
    have cap := packing_length _ (q.val.filter P.part) (lows_nd P r q true) (by
      intro x hx
      obtain ⟨xq,xw,_⟩ := (in_lows P r).mp hx
      simp [xq,xw])
    omega
  | false =>
    have sum := (List.filter_append_perm P.part q.val).length_eq
    simp only [List.length_append] at sum
    have cap := packing_length _ (q.val.filter (fun x => !P.part x)) (lows_nd P r q false) (by
      intro x hx
      obtain ⟨xq,xb,_⟩ := (in_lows P r).mp hx
      simp [xq,xb])
    omega

private theorem high_or_low {q : Face G} {x} (xq : x ∈ q.val) :
    height P r (corner q) < height P r (center x) ∨ height P r (center x) < height P r (corner q) := by
  have h := height_of_radius P r xq
  cases e : P.part x <;> simp [phase,e] at h <;> omega

private theorem map_rotate_perm {α : Type} (f : List α) : (f.rotateLeft 1).Perm f := by
  dsimp only [List.rotateLeft]; split
  · rfl
  · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)

private theorem face_neighbor_options {q : Face G} {x} (xq : x ∈ q.val) :
    ∃ i j, ∀ t, Touch q.val x t → t = i ∨ t = j := by
  have qf := List.mem_toFinset.mp q.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors qf xq
  have p := map_rotate_perm q.val
  have nd := (G.facial _ qf).1
  have fst : ((darts q.val).map Prod.fst).Nodup := by rw [darts,List.map_fst_zip p.length_eq.ge]; exact nd
  have snd : ((darts q.val).map Prod.snd).Nodup := by rw [darts,List.map_snd_zip p.length_eq.le]; exact p.symm.nodup nd
  have out {a b} (ha : (x,a) ∈ darts q.val) (hb : (x,b) ∈ darts q.val) : a = b :=
    congrArg Prod.snd (List.inj_on_of_nodup_map fst ha hb rfl)
  have incoming {a b} (ha : (a,x) ∈ darts q.val) (hb : (b,x) ∈ darts q.val) : a = b :=
    congrArg Prod.fst (List.inj_on_of_nodup_map snd ha hb rfl)
  refine ⟨i,j,?_⟩
  intro t h
  rcases ti with di|di <;> rcases tj with dj|dj <;> rcases h with d|d <;>
    first | exact Or.inl (out d di) | exact Or.inr (out d dj) | exact Or.inl (incoming d di) |
    exact Or.inr (incoming d dj) | exact False.elim (ij (out di dj)) | exact False.elim (ij (incoming di dj))

theorem saddle_has_wedge {q : Face G} (saddle : 2 ≤ arity P r q) :
    ∃ z, LowWedge P r q z := by
  have bound := lows_bound P r q true
  unfold arity at saddle
  have lowB := lows P r q false
  have bsize : (lows P r q false).length ≤ 1 := by omega
  have make {z} (zl : z ∈ lows P r q true)
      (none : ∀ i ∈ lows P r q false, ¬Touch q.val z i) : LowWedge P r q z := by
    obtain ⟨zq,wz,hz⟩ := (in_lows P r).mp zl
    refine ⟨zq,wz,hz,?_⟩
    intro i t
    have iq := (touch_ends t).2
    have bi : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),wz]
    rcases high_or_low P r iq with h|h
    · exact h
    · exact False.elim (none i ((in_lows P r).mpr ⟨iq,bi,h⟩) t)
  by_cases empty : (lows P r q false).length = 0
  · obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < (lows P r q true).length by omega)
    exact ⟨z,make hz (by simp [List.length_eq_zero_iff.mp empty])⟩
  obtain ⟨b,one⟩ := List.length_eq_one_iff.mp (show (lows P r q false).length = 1 by omega)
  have only {x} (hx : x ∈ lows P r q false) : x = b := by simpa [one] using hx
  have bq := ((in_lows P r).mp (show b ∈ lows P r q false by simp [one])).1
  obtain ⟨i,j,possible⟩ := face_neighbor_options bq
  by_contra no
  have size := packing_length _ [i,j] (lows_nd P r q true) (by
    intro z hz
    by_contra outside
    apply no
    refine ⟨z,make hz ?_⟩
    intro x hx t
    have eq := only hx
    subst x
    exact outside (by simpa using possible z t.symm))
  simp at size
  omega

theorem saddle_ends_arm {q : Face G} (saddle : 2 ≤ arity P r q) : ∀ b, ¬Fan P r q b := by
  intro b fan
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors qm fan.2.1
  have au := touch_adj qm tu
  have av := touch_adj qm tv
  have uq := (touch_ends tu).2
  have vq := (touch_ends tv).2
  have notLow {w} (wq : w ∈ q.val) (adj : w ∈ G.neighbors b) : w ∉ lows P r q true := by
    intro low
    have := ((in_lows P r).mp low).2.2
    have := fan_neighbor_high P r fan wq adj
    omega
  have un := notLow uq au
  have vn := notLow vq av
  have nd : (u :: v :: lows P r q true).Nodup :=
    List.nodup_cons.mpr ⟨by simp [uv,un],List.nodup_cons.mpr ⟨vn,lows_nd P r q true⟩⟩
  have cap := packing_length _ (q.val.filter P.part) nd (by
    intro x h
    rcases List.mem_cons.mp h with h|h
    · subst x; simp [uq,P.cross _ _ au,fan.1]
    rcases List.mem_cons.mp h with h|h
    · subst x; simp [vq,P.cross _ _ av,fan.1]
    obtain ⟨xq,hx,_⟩ := (in_lows P r).mp h
    simp [xq,hx])
  have white := face_whites P q
  have len := (G.facial _ qm).2
  unfold arity at saddle
  simp only [List.length_cons] at cap
  omega

private theorem arrival_determined {p q q' : Face G} {u z w : Fin n} (old : Fan P r p u)
    (a : Arrival P r p u q z) (b : Arrival P r p u q' w) : q = q' ∧ z = w := by
  have zw := next_white_unique old.2.1 a.across b.across a.leftOld b.leftOld
  subst w
  obtain ⟨s,t,st,us,zs,ut,zt⟩ := edge_faces a.across
  have zq := a.wedge.1
  have eq : q' = q := by
    rcases triangle_faces zq zs zt (fun e => a.leftNew (e ▸ us))
      (fun e => a.leftNew (e ▸ ut)) st b.wedge.1 with eq|eq|eq
    · exact eq
    · exact False.elim (b.leftNew (eq ▸ us))
    · exact False.elim (b.leftNew (eq ▸ ut))
  exact ⟨eq.symm,rfl⟩

private theorem follows_arrival {p q : Face G} {u b : Fin n} (fan : Fan P r q b)
    (step : Follows P r p u q b) : ∃ z, Arrival P r p u q z := by
  obtain ⟨z,zq,zu,zp,uq,white,lo,_⟩ := step.witness
  refine ⟨z,⟨⟨zq,white,lo,?_⟩,zu,zp,uq,step.unitRise⟩⟩
  intro i t
  have hi : P.part i = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),white]
  exact fan_black_high P r fan i (touch_ends t).2 hi

def ArmEnds (base : Fin n) (q : Face G) (z : Fin n) : Prop :=
  ∃ k p u, Arm P r base k p u ∧ Arrival P r p u q z ∧ ∀ b, ¬Fan P r q b

private theorem Arm.prefix {base h q b} (a : Arm P r base h q b) {k : Nat} (le : k ≤ h) :
    ∃ t u, Arm P r base k t u ∧ (k < h → ∃ g v, Follows P r t u g v ∧ Fan P r g v) := by
  induction a with
  | start f =>
    have : k = 0 := by omega
    subst k
    exact ⟨_,_,Arm.start f,by omega⟩
  | @step h p u g v prior step fan ih =>
    by_cases e : k = h+1
    · subst k; exact ⟨_,_,prior.step step fan,by omega⟩
    by_cases ek : k = h
    · subst k; exact ⟨_,_,prior,fun _ => ⟨g,v,step,fan⟩⟩
    obtain ⟨t,x,pa,more⟩ := ih (by omega)
    exact ⟨t,x,pa,fun _ => more (by omega)⟩

/-- A root ray can terminate in at most one low wedge, even when the two
candidate terminal heights differ. -/
theorem terminal_unique {base q g z w} (first : ArmEnds P r base q z)
    (second : ArmEnds P r base g w) : q = g ∧ z = w := by
  obtain ⟨j,p,u,a,stop,dead⟩ := first
  obtain ⟨k,t,v,b,last,dead'⟩ := second
  have noLater {j k base p u q z t v} (a : Arm P r base j p u) (stop : Arrival P r p u q z)
      (dead : ∀ b, ¬Fan P r q b) (b : Arm P r base k t v) (lt : j < k) : False := by
    obtain ⟨p',u',initial,more⟩ := Arm.prefix P r b (Nat.le_of_lt lt)
    obtain ⟨rfl,rfl⟩ := Arm.deterministic P r a initial
    obtain ⟨g,w,step,fan⟩ := more lt
    obtain ⟨z',arr⟩ := follows_arrival P r fan step
    obtain ⟨eq,_⟩ := arrival_determined P r (Arm.fan P r a) stop arr
    exact dead w (eq ▸ fan)
  by_cases lt : j < k
  · exact False.elim (noLater a stop dead b lt)
  by_cases gt : k < j
  · exact False.elim (noLater b last dead' a gt)
  have eq : k = j := by omega
  subst k
  obtain ⟨rfl,rfl⟩ := Arm.deterministic P r a b
  exact arrival_determined P r (Arm.fan P r a) stop last

theorem saddle_wedge_on_terminal_arm {q : Face G} (saddle : 2 ≤ arity P r q) {z}
    (wedge : LowWedge P r q z) : ∃ base, base ∈ r.val ∧ P.part base = false ∧ ArmEnds P r base q z := by
  obtain ⟨p,u,fan,arr⟩ := low_wedge_predecessor P r wedge
  obtain ⟨base,k,a,_⟩ := every_fan_on_arm P r fan
  have rootFan := Arm.base_fan P r a
  exact ⟨base,rootFan.2.1,rootFan.1,k,p,u,a,arr,saddle_ends_arm P r saddle⟩

#print axioms saddle_has_wedge
#print axioms terminal_unique
#print axioms saddle_wedge_on_terminal_arm

noncomputable def terminalWedges : Finset (Face G × Fin n) := by
  classical
  exact Finset.univ.filter (fun v => 2 ≤ arity P r v.1 ∧ LowWedge P r v.1 v.2)

theorem terminal_budget (square : r.val.length = 4) : (terminalWedges P r).card ≤ 2 := by
  classical
  let field := terminalWedges P r
  let roots := (r.val.filter (fun x => !P.part x)).toFinset
  have len : roots.card = 2 := by
    have white := face_whites P r
    have sum := (List.filter_append_perm P.part r.val).length_eq
    simp only [List.length_append] at sum
    have nd := ((G.facial _ (List.mem_toFinset.mp r.property)).1).filter (fun x => !P.part x)
    change (List.filter _ _).toFinset.card = 2
    rw [List.toFinset_card_of_nodup nd]
    omega
  have witness (t : ↥field) : ∃ b : ↥roots, ArmEnds P r b.val t.val.1 t.val.2 := by
    have ht := (Finset.mem_filter.mp t.property).2
    obtain ⟨base,br,black,hit⟩ := saddle_wedge_on_terminal_arm P r ht.1 ht.2
    exact ⟨⟨base,by simp [roots,br,black]⟩,hit⟩
  let origin (t : ↥field) : ↥roots := (witness t).choose
  have inj : Function.Injective origin := by
    intro a b e
    have first := (witness a).choose_spec
    have second := (witness b).choose_spec
    change ArmEnds P r (origin a).val _ _ at first
    change ArmEnds P r (origin b).val _ _ at second
    rw [←e] at second
    obtain ⟨eq,h⟩ := terminal_unique P r first second
    exact Subtype.ext (Prod.ext eq h)
  have card := Fintype.card_le_of_injective origin inj
  simpa [field,Fintype.card_coe,len] using card

theorem saddle_faces_budget (square : r.val.length = 4) :
    (Finset.univ.filter (fun q : Face G => 2 ≤ arity P r q)).card ≤ 2 := by
  classical
  have sub : Finset.univ.filter (fun q : Face G => 2 ≤ arity P r q) ⊆
      (terminalWedges P r).image Prod.fst := by
    intro q h
    have saddle := (Finset.mem_filter.mp h).2
    obtain ⟨z,low⟩ := saddle_has_wedge P r saddle
    exact Finset.mem_image.mpr ⟨(q,z),Finset.mem_filter.mpr ⟨by simp,saddle,low⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (terminal_budget P r square))

theorem arity_le_two (square : r.val.length = 4) (q : Face G) : arity P r q ≤ 2 := by
  classical
  by_contra greater
  have cap := lows_bound P r q true
  have s : 2 ≤ arity P r q := by omega
  have empty : (lows P r q false).length = 0 := by unfold arity at greater; omega
  have size : (lows P r q true).length = 3 := by unfold arity at greater; omega
  let ws := (lows P r q true).toFinset
  have allTerminal : ∀ z ∈ ws, (q,z) ∈ terminalWedges P r := by
    intro z hz
    obtain ⟨zq,white,low⟩ := (in_lows P r).mp (List.mem_toFinset.mp hz)
    refine Finset.mem_filter.mpr ⟨by simp,s,zq,white,low,?_⟩
    intro b t
    have bq := (touch_ends t).2
    have black : P.part b = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),white]
    rcases high_or_low P r bq with h|h
    · exact h
    · have m := (in_lows P r).mpr ⟨bq,black,h⟩
      simp [List.length_eq_zero_iff.mp empty] at m
  have sub : ws.image (Prod.mk q) ⊆ terminalWedges P r := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact allTerminal z hz
  have h := (Finset.card_le_card sub).trans (terminal_budget P r square)
  rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)] at h
  change (lows P r q true).toFinset.card ≤ 2 at h
  rw [List.toFinset_card_of_nodup (lows_nd P r q true),size] at h
  omega

theorem saddle_root_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {q}
    (saddle : 2 ≤ arity P r q) : c q = c r := by
  obtain ⟨z,w⟩ := saddle_has_wedge P r saddle
  obtain ⟨p,u,old,a⟩ := low_wedge_predecessor P r w
  obtain ⟨s,t,st,us,zs,ut,zt⟩ := edge_faces a.across
  have qz := w.1
  have ps : c p ≠ c s := fun e => a.leftOld ((around_distinct G c proper old.2.1 us e) ▸ zs)
  have pt : c p ≠ c t := fun e => a.leftOld ((around_distinct G c proper old.2.1 ut e) ▸ zt)
  have qs : c q ≠ c s := fun e => a.leftNew ((around_distinct G c proper qz zs e) ▸ us)
  have qt : c q ≠ c t := fun e => a.leftNew ((around_distinct G c proper qz zt e) ▸ ut)
  have cs : c s ≠ c t := fun e => st (around_distinct G c proper us ut e)
  have f : ∀ a b s t : ZMod 3, a ≠ s → a ≠ t → b ≠ s → b ≠ t → s ≠ t → a = b := by decide
  exact (f _ _ _ _ qs qt ps pt cs).trans (fan_root_color P r c proper old)

#print axioms terminal_budget
#print axioms saddle_faces_budget
#print axioms arity_le_two
#print axioms saddle_root_color

private noncomputable def signedLow (q : Face G) (x : Fin n) : ℤ :=
  if below P r q x then (if P.part x then 1 else -1) else 0

private theorem on_dart {q : Face G} {x y : Fin n} (d : (x,y) ∈ darts q.val) :
    (if level P r x ≠ level P r y then (1 : ℤ) else 0) =
      signedLow P r q x + signedLow P r q y := by
  obtain ⟨xq,yq⟩ := dart_ends d
  have edge := (dart_iff (G := G)).mpr ⟨q.val,List.mem_toFinset.mp q.property,d⟩
  have localEq {b w} (bq : b ∈ q.val) (wq : w ∈ q.val)
      (adj : w ∈ G.neighbors b) (black : P.part b = false) :
      (if level P r b ≠ level P r w then (1 : ℤ) else 0) =
        signedLow P r q b + signedLow P r q w := by
    have white : P.part w = true := by simp [P.cross _ _ adj,black]
    have o := height_mod P r (corner q)
    have a := height_of_radius P r bq
    have b' := height_of_radius P r wq
    have gap := centroid_gap r adj black
    simp only [phase,white,black,Bool.false_eq_true,if_false,if_true,reduceCtorEq] at a b' o
    simp only [signedLow,below,level,black,white,decide_eq_true_eq,if_false,if_true,Bool.false_eq_true]
    split_ifs <;> omega
  cases hx : P.part x with
  | false => exact localEq xq yq edge hx
  | true =>
    have hy : P.part y = false := by simp [P.cross _ _ edge,hx]
    simpa only [ne_comm (a := level P r y),add_comm (signedLow P r q y)] using
      localEq yq xq (G.symmetric _ _ edge) hy

private theorem sum_low (q : Face G) (xs : List (Fin n)) :
    (xs.map (signedLow P r q)).sum =
      ((xs.filter (fun x => (P.part x == true) && below P r q x)).length : ℤ) -
      ((xs.filter (fun x => (P.part x == false) && below P r q x)).length : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases l : below P r q x <;> cases c : P.part x <;>
      simp [signedLow,List.filter_cons,l,c] at * <;> omega

/-- On the actual face boundary, the number of selected dual edges is
exactly twice the arity. In particular all degree-four layer vertices
are counted by the square-root saddle budget above. -/
theorem degree_eq_twice_arity (q : Face G) :
    ((darts q.val).filter (fun d => decide (level P r d.1 ≠ level P r d.2))).length =
      2 * arity P r q := by
  let selectedDart (d : Fin n × Fin n) := decide (level P r d.1 ≠ level P r d.2)
  let ds := darts q.val
  have count (xs : List (Fin n × Fin n)) :
      ((xs.filter selectedDart).length : ℤ) =
      (xs.map (fun d => if level P r d.1 ≠ level P r d.2 then (1 : ℤ) else 0)).sum := by
    induction xs with
    | nil => rfl
    | cons d xs ih =>
      by_cases h : level P r d.1 = level P r d.2 <;> simp [selectedDart,h,List.filter_cons] at * <;> omega
  have h := count ds
  rw [List.map_congr_left (l := ds) (f := fun d => if level P r d.1 ≠ level P r d.2 then (1 : ℤ) else 0) (g := fun d => signedLow P r q d.1 + signedLow P r q d.2)
    (fun d hd => on_dart P r hd)] at h
  have both (xs : List (Fin n × Fin n)) :
      (xs.map (fun d => signedLow P r q d.1 + signedLow P r q d.2)).sum =
      ((xs.map Prod.fst).map (signedLow P r q)).sum + ((xs.map Prod.snd).map (signedLow P r q)).sum := by
    induction xs with
    | nil => rfl
    | cons d xs ih => simp only [List.map_cons,List.sum_cons]; omega
  have p := map_rotate_perm q.val
  have first : ds.map Prod.fst = q.val := List.map_fst_zip p.length_eq.ge
  have last : ds.map Prod.snd = q.val.rotateLeft 1 := List.map_snd_zip p.length_eq.le
  rw [both,first,last,(p.map (signedLow P r q)).sum_eq,sum_low] at h
  change (ds.filter selectedDart).length = 2 * ((lows P r q true).length - (lows P r q false).length)
  unfold lows
  omega

#print axioms degree_eq_twice_arity

end HeZhang.FacialMap.Sphere.Fold
