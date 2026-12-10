import HeZhangSphere.Branch222IntegerTerminalRibbon
import HeZhangSphere.Branch222IntegerTerminalArc
import HeZhangSphere.Branch411NineStartEar

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem face_four_class_patches {A : List (List (Fin n))} (ac : CoversOnce A) (g : Face G)
    (f : Fin 4 → Face G) (inj : Function.Injective f) (on : ∀ i, (f i).val ∈ A)
    (touches : ∀ i, ∃ v, v ∈ g.val ∧ v ∈ (f i).val) : False := by
  classical
  have two (i : Fin 4) : ∃ v w, v ≠ w ∧ v ∈ g.val ∧ w ∈ g.val ∧
      v ∈ (f i).val ∧ w ∈ (f i).val := by
    obtain ⟨v,vg,vf⟩ := touches i
    obtain ⟨w,tg,tf⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property)
      (List.mem_toFinset.mp (f i).property) vg vf
    have vw := touch_adj (List.mem_toFinset.mp g.property) tg
    exact ⟨v,w,unequal G (dartOf G vw),vg,(touch_ends tg).2,vf,(touch_ends tf).2⟩
  choose a b ne ag bg af bf using two
  let pack (i : Fin 4 × Bool) : ↥g.val.toFinset :=
    if i.2 then ⟨a i.1,List.mem_toFinset.mpr (ag i.1)⟩ else ⟨b i.1,List.mem_toFinset.mpr (bg i.1)⟩
  have inP (i : Fin 4 × Bool) : (pack i).val ∈ (f i.1).val := by
    rcases i with ⟨i,c⟩
    cases c <;> simp [pack,af,bf]
  have pi : Function.Injective pack := by
    rintro ⟨i,c⟩ ⟨j,d⟩ eq
    have ij : i = j := inj (Subtype.ext (common_vertex_unique (cover_separates ac)
      (on i) (on j) (inP (i,c)) (eq.symm ▸ inP (j,d))))
    subst j
    have q := congrArg Subtype.val eq
    have cd : c = d := by cases c <;> cases d <;> simp_all [pack,Ne.symm (ne i)]
    exact Prod.ext rfl cd
  have count := Fintype.card_le_of_injective pack pi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1] at count
  have size := (G.facial _ (List.mem_toFinset.mp g.property)).2
  omega

private theorem terminal_high_excludes_low {q : Face G} {v : Fin n} {h}
    (qh : height P r (corner q) = 6*h) (hi : h < level P r v) : v ∉ q.val := by
  intro vq
  have rad := height_of_radius P r vq
  cases c : P.part v <;> simp [phase,c,qh] at rad <;> unfold level at hi <;> omega

/-- The second intermediate face of the short arc supplies the initial
connector. Its four potential A owners would exceed the rim size,
so the external high contact of the first tip belongs to the upper
face of the other ray. Crossing that face gives the two/one-step
connector on the preceding A level. -/
theorem terminal_short_arc_start_from_contacts
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {h : ℕ} {p q l m g : Face G} {u v w z x a : Fin n}
    (pHeight : height P r (corner p) = 6*h) (qHeight : height P r (corner q) = 6*h)
    (pq : p ≠ q) (fan₁ : Fan P r p u) (fan₂ : Fan P r q v)
    (arr₁ : Arrival P r p u l w) (arr₂ : Arrival P r q v m z)
    (contact : Touch p.val u x) (adj : a ∈ G.neighbors x) (hi : h < level P r a)
    (xg : x ∈ g.val) (ag : a ∈ g.val) (vg : v ∈ g.val) (zg : z ∈ g.val) :
    ∃ x' y', RibbonPort p x' q y' ∧
      (∃ d, Touch p.val u d ∧ Touch p.val d x' ∧ x' ≠ u) ∧ Touch q.val v y' := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have inA {g : Face G} (e : c g = c r) : g.val ∈ A := by
    by_contra no
    by_cases on : g.val ∈ B
    · simp [c,classColor,ra,no,on] at e
    · have bad : (2 : ZMod 3) = 0 := by simpa [c,classColor,ra,no,on] using e
      exact (by decide : (2 : ZMod 3) ≠ 0) bad
  have pA := inA (fan_root_color P r c proper fan₁)
  have qA := inA (fan_root_color P r c proper fan₂)
  have lA := inA (Branch411.arrival_color P r c proper fan₁ arr₁)
  have mA := inA (Branch411.arrival_color P r c proper fan₂ arr₂)
  have mHeight := arr₂.unitRise
  have lHeight := arr₁.unitRise
  have pm : p ≠ m := by
    intro e
    rw [←e] at mHeight
    omega
  have qm : q ≠ m := by
    intro e
    rw [←e] at mHeight
    omega
  have lq : l ≠ q := by
    intro e
    rw [e] at lHeight
    omega
  obtain ⟨d,dA,ad⟩ := Disk.class_owner part ac a
  have dP : d ≠ p := fun e => terminal_high_excludes_low P r pHeight hi (e ▸ ad)
  have dQ : d ≠ q := fun e => terminal_high_excludes_low P r qHeight hi (e ▸ ad)
  have dm : d = m := by
    by_contra nd
    let patches : Fin 4 → Face G := ![p,q,m,d]
    have injective : Function.Injective patches := by
      intro i j e
      fin_cases i <;> fin_cases j
      all_goals first
        | rfl
        | exact False.elim (pq e)
        | exact False.elim (pq e.symm)
        | exact False.elim (pm e)
        | exact False.elim (pm e.symm)
        | exact False.elim (qm e)
        | exact False.elim (qm e.symm)
        | exact False.elim (dP e)
        | exact False.elim (dP e.symm)
        | exact False.elim (dQ e)
        | exact False.elim (dQ e.symm)
        | exact False.elim (nd e)
        | exact False.elim (nd e.symm)
    refine face_four_class_patches ac g patches injective (fun i => ?_) (fun i => ?_)
    · fin_cases i
      · exact pA
      · exact qA
      · exact mA
      · exact dA
    · fin_cases i
      · exact ⟨x,xg,(touch_ends contact).2⟩
      · exact ⟨v,vg,fan₂.2.1⟩
      · exact ⟨z,zg,arr₂.wedge.1⟩
      · exact ⟨a,ag,ad⟩
  have am : a ∈ m.val := dm ▸ ad
  have qg : q ≠ g := fun e => terminal_high_excludes_low P r qHeight hi (e.symm ▸ ag)
  have gm : g ≠ m := fun e => qm (Subtype.ext (common_vertex_unique (cover_separates ac) qA mA
    fan₂.2.1 (e ▸ vg)))
  have xa := (touch_ends contact).2
  have notP : a ∉ p.val := terminal_high_excludes_low P r pHeight hi
  have notM : x ∉ m.val := fun h => pm (Subtype.ext (common_vertex_unique (cover_separates ac) pA mA xa h))
  have viaX : RibbonPort p x m a := ⟨xa,am,adj,notP,notM⟩
  have viaZ := Branch411.arrival_port P r fan₂ arr₂
  have za : z ≠ a := by
    intro e
    have hh := (arrival_levels P r fan₂ arr₂).2.1
    rw [e,qHeight] at hh
    omega
  have atM := (Disk.two_common_touch gm za zg arr₂.wedge.1 ag am).2
  rcases ribbonPort_triangle part ac bc cc mA pA qA atM.symm viaX.symm viaZ.symm with same|conn
  · exact False.elim (pq same.1)
  · obtain ⟨x',y',link,tx,ty⟩ := conn
    have no : x' ≠ u := by
      rintro rfl
      exact lq ((ribbonPort_same_owner ac link (Branch411.arrival_port P r fan₁ arr₁) qA lA).symm)
    exact ⟨x',y',link,⟨x,contact,tx,no⟩,ty⟩

private theorem rim_two_neighbors
    {U : Finset (Edge G)} {g a b d : Face G}
    (deg : (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1)
    (aR : RimAdj P U g a) (bR : RimAdj P U g b) (dR : RimAdj P U g d)
    (ab : a ≠ b) (da : d ≠ a) : d = b := by
  classical
  by_contra db
  obtain ⟨na,ea,eaU,egA,eaA⟩ := (rimAdj_iff_sides P).mp aR
  obtain ⟨nb,eb,ebU,egB,ebB⟩ := (rimAdj_iff_sides P).mp bR
  obtain ⟨nd,ed,edU,egD,edD⟩ := (rimAdj_iff_sides P).mp dR
  have same {u v : Face G} (gu : g ≠ u) (gv : g ≠ v) {e : Edge G}
      (eg : g ∈ sides e) (eu : u ∈ sides e) (ev : v ∈ sides e) : u = v := by
    simp only [sides,Finset.mem_insert,Finset.mem_singleton] at eg eu ev
    rcases eg with rfl|rfl <;> rcases eu with k|k <;> rcases ev with l|l <;>
      first | exact k.trans l.symm | exact False.elim (gu k.symm) | exact False.elim (gv l.symm)
  have eaeb : ea ≠ eb := fun e => ab (same na nb egA eaA (e ▸ ebB))
  have eaed : ea ≠ ed := fun e => da (same na nd egA eaA (e ▸ edD)).symm
  have ebed : eb ≠ ed := fun e => db (same nb nd egB ebB (e ▸ edD)).symm
  have sub : ({ea,eb,ed} : Finset (Edge G)) ⊆
      (U.filter (fun e => tail P e = g)) ∪ (U.filter (fun e => head P e = g)) := by
    have item (e : Edge G) (he : e ∈ U) (hg : g ∈ sides e) :
        e ∈ (U.filter (fun e => tail P e = g)) ∪ (U.filter (fun e => head P e = g)) := by
      simpa [Branch330.main_sides P,he,eq_comm] using hg
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact item _ eaU egA
    · exact item _ ebU egB
    · exact item _ edU egD
  have cards := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have count : ({ea,eb,ed} : Finset (Edge G)).card = 3 := by
    simp [Finset.card_insert_of_not_mem,eaeb,eaed,ebed]
  rw [count] at cards
  omega

theorem terminal_rim_adj_colors {U : Finset (Edge G)} {g m : Face G}
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (hit : RimAdj P U g m) : c g ≠ c m := by
  obtain ⟨_,e,_,eg,em⟩ := (rimAdj_iff_sides P).mp hit
  simp only [sides,Finset.mem_insert,Finset.mem_singleton] at eg em
  rcases eg with rfl|rfl <;> rcases em with same|same
  · exact False.elim (((rimAdj_iff_sides P).mp hit).1 same.symm)
  · rw [same]; exact proper e
  · rw [same]; exact (proper e).symm
  · exact False.elim (((rimAdj_iff_sides P).mp hit).1 same.symm)

/-- An actual three-edge old rim arc, with its two specified ear contacts,
is enough to extract the initial two/one-step ribbon. -/
theorem terminal_nine_ribbon_from_arc
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {s : Face G → Bool} {h : ℕ}
    {p q l m f k : Face G} {u v w z x y a b : Fin n}
    (pHeight : height P r (corner p) = 6*h) (qHeight : height P r (corner q) = 6*h)
    (pq : p ≠ q) (fan₁ : Fan P r p u) (fan₂ : Fan P r q v)
    (arr₁ : Arrival P r p u l w) (arr₂ : Arrival P r q v m z)
    (tx : Touch p.val u x) (ty : Touch p.val u y) (xy : x ≠ y)
    (xLev : level P r x = h) (yLev : level P r y = h)
    (xa : a ∈ G.neighbors x) (yb : b ∈ G.neighbors y)
    (aIn : highShore P r s h a = true) (bIn : highShore P r s h b = true)
    (lf : RimAdj P (gateEdges G (highShore P r s h)) l f)
    (fk : RimAdj P (gateEdges G (highShore P r s h)) f k)
    (km : RimAdj P (gateEdges G (highShore P r s h)) k m)
    (wf : w ∈ f.val) (uf : u ∈ f.val) (zk : z ∈ k.val) (vk : v ∈ k.val)
    (degF : let U := gateEdges G (highShore P r s h)
      (U.filter (fun e => tail P e = f)).card = (U.filter (fun e => head P e = f)).card ∧
      (U.filter (fun e => tail P e = f)).card ≤ 1) :
    ∃ x' y', RibbonPort p x' q y' ∧
      (∃ d, Touch p.val u d ∧ Touch p.val d x' ∧ x' ≠ u) ∧ Touch q.val v y' := by
  classical
  let U := gateEdges G (highShore P r s h)
  let R := highShore P r s h
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have cEq := (Branch411.arrival_color P r c proper fan₁ arr₁).trans
    (Branch411.arrival_color P r c proper fan₂ arr₂).symm
  have kl : k ≠ l := fun e => terminal_rim_adj_colors P c proper km (e.symm ▸ cEq)
  have fp : f ≠ p := fun e => arr₁.leftOld (e ▸ wf)
  obtain ⟨x',tp,tF⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
    (List.mem_toFinset.mp f.property) fan₁.2.1 uf
  have met : x' = x ∨ x' = y := Disk.two_rim_options tx ty xy tp
  have doContact {v' a' : Fin n} (touch : Touch p.val u v') (vf : v' ∈ f.val)
      (vLev : level P r v' = h) (vAdj : a' ∈ G.neighbors v') (high : R a' = true) :
      ∃ x' y', RibbonPort p x' q y' ∧
        (∃ d, Touch p.val u d ∧ Touch p.val d x' ∧ x' ≠ u) ∧ Touch q.val v y' := by
    have hi := (of_decide_eq_true high).1
    have ap : a' ∉ p.val := terminal_high_excludes_low P r pHeight hi
    have af := other_corners_shared vAdj (touch_ends touch).2 ap vf fp
    let edge := undirected (dartOf G vAdj)
    have vLow : R v' = false := by simp [R,highShore,highPart,vLev]
    have edgeU : edge ∈ U :=
      gate_of_two_ends (dart_incident (dartOf G vAdj)).1 (dart_incident (dartOf G vAdj)).2
        (by change R v' ≠ R a'; simp [vLow,high])
    obtain ⟨f₁,f₂,f12,vf₁,af₁,vf₂,af₂⟩ := edge_faces vAdj
    obtain ⟨g,gn,vg,ag⟩ : ∃ g : Face G, g ≠ f ∧ v' ∈ g.val ∧ a' ∈ g.val := by
      by_cases eq : f₁ = f
      · exact ⟨f₂,fun e => f12 (eq.trans e.symm),vf₂,af₂⟩
      · exact ⟨f₁,eq,vf₁,af₁⟩
    have fTouch := Disk.facial_induced vAdj vf af
    have gTouch := Disk.facial_induced vAdj vg ag
    have sides' : sides edge = {f,g} := by
      have sidesF := fTouch.imp (fun h => (faceOf_eq G (d := dartOf G vAdj)).mpr h)
        (fun h => (faceOf_eq G (d := reverseDart G (dartOf G vAdj))).mpr h)
      have sidesG := gTouch.imp (fun h => (faceOf_eq G (d := dartOf G vAdj)).mpr h)
        (fun h => (faceOf_eq G (d := reverseDart G (dartOf G vAdj))).mpr h)
      change sides (undirected (dartOf G vAdj)) = _
      rw [dart_sides]
      rcases sidesF with f'|f' <;> rcases sidesG with g'|g'
      · exact False.elim (gn (g'.symm.trans f'))
      · simp [f',g']
      · simp [f',g',Finset.pair_comm]
      · exact False.elim (gn (g'.symm.trans f'))
    have fg : RimAdj P U f g := (rimAdj_iff_sides P).mpr ⟨gn.symm,edge,edgeU,
      by simp [sides'],by simp [sides']⟩
    have gl : g ≠ l := by
      intro eq
      have cpm : c p = c l := (fan_root_color P r c proper fan₁).trans
        (Branch411.arrival_color P r c proper fan₁ arr₁).symm
      have same := around_distinct G c proper (touch_ends touch).2 (eq ▸ vg) cpm
      have rise := arr₁.unitRise
      rw [←same] at rise
      omega
    have gk := rim_two_neighbors P degF lf.symm fk fg kl.symm gl
    exact terminal_short_arc_start_from_contacts P r part ac bc cc ra pHeight qHeight pq
      fan₁ fan₂ arr₁ arr₂ touch vAdj hi (gk ▸ vg) (gk ▸ ag) vk zk
  rcases met with rfl|rfl
  · exact doContact tx (touch_ends tF).2 xLev xa aIn
  · exact doContact ty (touch_ends tF).2 yLev yb bIn

/-- The actual old short arc and the two high external contacts give
the initial ribbon connector for the two different source rays. -/
theorem terminal_lower_nine_initial_ribbon
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {s h} (cut : BoundaryAt s (level P r) h)
    (regular : ∀ g : Face G, height P r (corner g) = 6*(h+1) → arity P r g ≤ 1)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    {p q l m : Face G} {u v w z x y a b : Fin n}
    (pHeight : height P r (corner p) = 6*h) (qHeight : height P r (corner q) = 6*h)
    (pq : p ≠ q) (fan₁ : Fan P r p u) (fan₂ : Fan P r q v)
    (arr₁ : Arrival P r p u l w) (arr₂ : Arrival P r q v m z)
    (wz : w ≠ z) (ls : s l = !s r) (ms : s m = !s r)
    (tx : Touch p.val u x) (ty : Touch p.val u y) (xy : x ≠ y)
    (xLev : level P r x = h) (yLev : level P r y = h)
    (xa : a ∈ G.neighbors x) (yb : b ∈ G.neighbors y)
    (aIn : highShore P r s h a = true) (bIn : highShore P r s h b = true) :
    ∃ x' y', RibbonPort p x' q y' ∧
      (∃ d, Touch p.val u d ∧ Touch p.val d x' ∧ x' ≠ u) ∧ Touch q.val v y' := by
  classical
  let U := gateEdges G (highShore P r s h)
  let R := highShore P r s h
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have lh : height P r (corner l) = 6*(h+1) := by rw [arr₁.unitRise,pHeight]; omega
  have mh : height P r (corner m) = 6*(h+1) := by rw [arr₂.unitRise,qHeight]; omega
  have lm : l ≠ m := by
    intro eq
    subst m
    have lo := arity_of_two_white_wedges P r wz arr₁.wedge arr₂.wedge
    have le := regular l lh
    omega
  have cEq := (Branch411.arrival_color P r c proper fan₁ arr₁).trans
    (Branch411.arrival_color P r c proper fan₂ arr₂).symm
  obtain ⟨hit₁,nt₁,shape₁⟩ := old_arrival_rim_no_triangle P r cut regular fan₁ arr₁ lh ls
  obtain ⟨hit₂,nt₂,shape₂⟩ := old_arrival_rim_no_triangle P r cut regular fan₂ arr₂ mh ms
  have count : U.card = 9 := (gateEdges_card_eq (G := G) _).trans nine
  have allDeg := old_high_regular_rim_degrees P r cut regular
  obtain ⟨f,k,lf,fk,km⟩ := rim_short_arc P count allDeg c proper lm cEq hit₁ hit₂ nt₁ nt₂
  obtain ⟨_,wf,uf⟩ := shape₁ f lf
  obtain ⟨_,zk,vk⟩ := shape₂ k km.symm
  exact terminal_nine_ribbon_from_arc P r part ac bc cc ra pHeight qHeight pq fan₁ fan₂ arr₁ arr₂
    tx ty xy xLev yLev xa yb aIn bIn lf fk km wf uf zk vk (allDeg f)

#print axioms terminal_lower_nine_initial_ribbon
#print axioms terminal_short_arc_start_from_contacts

end HeZhang.FacialMap.Sphere.Branch222
