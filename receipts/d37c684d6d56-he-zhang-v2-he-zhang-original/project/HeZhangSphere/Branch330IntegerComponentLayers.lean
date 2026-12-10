import HeZhangSphere.Branch330IntegerLayers
import HeZhangSphere.Branch330FractionalBondsRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private original_low_path from HeZhangSphere.Branch330FractionalBondsRim
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def highComponent (h : ℕ) (a v : Fin n) : Bool := by
  classical
  exact decide (h ≤ level P r v ∧
    Branch222.PrimalPath (G := G) (fun w => h ≤ level P r w) a v)

theorem highComponent_iff {h : ℕ} {a x : Fin n} :
    highComponent P r h a x = true ↔ h ≤ level P r x ∧
      Branch222.PrimalPath (G := G) (fun v => h ≤ level P r v) a x := by
  classical
  simp [highComponent]

theorem highComponent_of_step {h : ℕ} {a x y : Fin n}
    (xx : highComponent P r h a x = true) (xy : y ∈ G.neighbors x)
    (hy : h ≤ level P r y) : highComponent P r h a y = true := by
  obtain ⟨hx,path⟩ := (highComponent_iff P r).mp xx
  exact (highComponent_iff P r).mpr ⟨hy,path.tail ⟨xy,hx,hy⟩⟩

/-- The complement of a strict high component connects through the
original low side, since a high omitted vertex has no high neighbor in
that component. -/
theorem highComponent_complement_path {h : ℕ} (hp : 0 < h) (a : Fin n) {x y : Fin n}
    (hx : highComponent P r h a x = false) (hy : highComponent P r h a y = false) :
    Branch222.PrimalPath (G := G) (fun v => highComponent P r h a v = false) x y := by
  let R := highComponent P r h a
  have outside (v : Fin n) (lv : level P r v < h) : R v = false := by
    apply Bool.eq_false_iff.mpr
    exact fun m => (not_le_of_gt lv) ((highComponent_iff P r).mp m).1
  obtain ⟨root,rm⟩ := List.exists_mem_of_length_pos (l := r.val)
    (by have := (G.facial _ (List.mem_toFinset.mp r.property)).2; omega)
  have rootL : level P r root = 0 := by
    have hh := incident_height (P := P) rm
    unfold level
    cases col : P.part root <;> simp [phase,col] at hh <;> omega
  have fromRoot {v : Fin n} (route : Reach (fun x y : Fin n => y ∈ G.neighbors x) [] root v)
      (vout : R v = false) :
      Branch222.PrimalPath (G := G) (fun v => R v = false) root v := by
    induction route with
    | start => exact Relation.ReflTransGen.refl
    | @step u v path uv _ ih =>
      by_cases small : level P r v < h
      · have lo := original_low_path P r (h := h-1) (a := root) (b := v) (by omega) (by omega)
        exact lo.mono (fun _ _ h => ⟨h.1,outside _ (by omega),outside _ (by omega)⟩)
      have uout : R u = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        have both := highComponent_of_step P r hit uv (le_of_not_gt small)
        change R v = true at both
        rw [vout] at both
        contradiction
      exact (ih uout).tail ⟨uv,uout,vout⟩
  have path (v : Fin n) (vo : R v = false) :
      Branch222.PrimalPath (G := G) (fun v => R v = false) root v :=
    fromRoot (G.connected [] (by simp) root v (by simp) (by simp)) vo
  have back : Branch222.PrimalPath (G := G) (fun v => R v = false) x root := by
    apply Relation.ReflTransGen.symmetric ?_ (path x hx)
    intro a b e
    exact ⟨G.symmetric _ _ e.1,e.2.2,e.2.1⟩
  exact back.trans (path y hy)

theorem highComponent_path {h : ℕ} (a : Fin n) {x y : Fin n}
    (ah : h ≤ level P r a) (hx : highComponent P r h a x = true)
    (hy : highComponent P r h a y = true) :
    Branch222.PrimalPath (G := G) (fun v => highComponent P r h a v = true) x y := by
  have lift {v : Fin n} (walk : Branch222.PrimalPath (G := G) (fun v => h ≤ level P r v) a v) :
      Branch222.PrimalPath (G := G) (fun v => highComponent P r h a v = true) a v ∧
      highComponent P r h a v = true := by
    induction walk with
    | refl => exact ⟨Relation.ReflTransGen.refl,(highComponent_iff P r).mpr ⟨ah,Relation.ReflTransGen.refl⟩⟩
    | tail _ leg ih =>
      have yes := highComponent_of_step P r ih.2 leg.1 leg.2.2
      exact ⟨ih.1.tail ⟨leg.1,ih.2,yes⟩,yes⟩
  have left := (lift ((highComponent_iff P r).mp hx).2).1
  have right := (lift ((highComponent_iff P r).mp hy).2).1
  have back : Branch222.PrimalPath (G := G) (fun v => highComponent P r h a v = true) x a := by
    apply Relation.ReflTransGen.symmetric ?_ left
    intro a b e
    exact ⟨G.symmetric _ _ e.1,e.2.2,e.2.1⟩
  exact back.trans right

/-- A positive edge on the boundary of a high component is an old
positive layer edge. Every component indicator has binary load. -/
theorem highComponent_load {h : ℕ} (a : Fin n) (e : Edge G) :
    load P (indicator (highComponent P r h a)) e =
      if highComponent P r h a (src G e) = highComponent P r h a (dst G e)
      then 0 else load P (layerPotential P r h) e := by
  let R := highComponent P r h a
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  by_cases eq : R (src G e) = R (dst G e)
  · have val : indicator R (src G e) = indicator R (dst G e) := by simp [indicator,eq]
    change load P (indicator R) e = _
    rw [if_pos eq]
    unfold load
    simp [val]
  have atLevel : indicator R (src G e) = layerPotential P r h (src G e) ∧
      indicator R (dst G e) = layerPotential P r h (dst G e) := by
    cases l : R (src G e) <;> cases rr : R (dst G e)
    · exact (eq (l.trans rr.symm)).elim
    · have up : h ≤ level P r (dst G e) := ((highComponent_iff P r).mp rr).1
      have down : ¬h ≤ level P r (src G e) := fun lo => by
        have hit := highComponent_of_step P r rr (G.symmetric _ _ adj) lo
        change R (src G e) = true at hit
        rw [l] at hit
        contradiction
      simp [indicator,l,rr,layerPotential,up,down]
    · have up : h ≤ level P r (src G e) := ((highComponent_iff P r).mp l).1
      have down : ¬h ≤ level P r (dst G e) := fun lo => by
        have hit := highComponent_of_step P r l adj lo
        change R (dst G e) = true at hit
        rw [rr] at hit
        contradiction
      simp [indicator,l,rr,layerPotential,up,down]
    · exact (eq (l.trans rr.symm)).elim
  change load P (indicator R) e = _
  rw [if_neg eq]
  unfold load
  rw [atLevel.1,atLevel.2]

/-- A regular band on a single upper component can be opened even if
the same original height has other disjoint components. -/
theorem open_component_layer {h : ℕ} (hp : 0 < h) (a : Fin n) (ah : h ≤ level P r a)
    (regular : ∀ g, height P r (corner g) = 6*h → arity P r g = 1)
    (e : Edge G) (pos : 0 < load P (indicator (highComponent P r h a)) e) :
    let live (d : Edge G) := 0 < load P (indicator (highComponent P r h a)) d
    Nonempty (OpenedSupport P live (fun g => ∃ d, live d ∧ tail P d = g) e) := by
  classical
  dsimp only
  let R := highComponent P r h a
  let live (d : Edge G) := 0 < load P (indicator R) d
  have bin : Binary P (indicator R) := by
    intro e
    rw [highComponent_load P r a e]
    split_ifs
    · exact .inl rfl
    · rw [layer_load]
      split <;> simp
  have old {d : Edge G} (p : live d) : 0 < load P (layerPotential P r h) d := by
    change 0 < load P (indicator R) d at p
    rw [highComponent_load P r a d] at p
    split at p
    · norm_num at p
    · exact p
  have nn (d : Edge G) : 0 ≤ load P (indicator R) d := by rcases bin d with eq|eq <;> simp [eq]
  have tails (g : Face G) : Finset.univ.filter (fun e => live e ∧ tail P e = g) =
      Finset.univ.filter (fun e => e ∈ supp P (indicator R) ∧ tail P e = g) := by ext; simp [live,supp]
  have heads (g : Face G) : Finset.univ.filter (fun e => live e ∧ head P e = g) =
      Finset.univ.filter (fun e => e ∈ supp P (indicator R) ∧ head P e = g) := by ext; simp [live,supp]
  have balanced (g : Face G) :
      (Finset.univ.filter (fun e => live e ∧ tail P e = g)).card =
      (Finset.univ.filter (fun e => live e ∧ head P e = g)).card := by
    rw [tails,heads]
    have eq := degree_eq_occupancy P _ bin g
    exact_mod_cast eq.1.trans eq.2.symm
  have enter (d : Edge G) (liveD : live d) : ∃ e, live e ∧ tail P e = head P d := by
    have h : 0 < (Finset.univ.filter (fun e => live e ∧ head P e = head P d)).card :=
      Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,liveD,rfl⟩⟩
    rw [←balanced] at h
    obtain ⟨e,he⟩ := Finset.card_pos.mp h
    exact ⟨e,(Finset.mem_filter.mp he).2⟩
  have ports (g : Face G) (hit : ∃ d, live d ∧ tail P d = g) :
      (∃! d : Edge G, live d ∧ tail P d = g) ∧ (∃! d : Edge G, live d ∧ head P d = g) := by
    obtain ⟨d,liveD,dg⟩ := hit
    have gS : g ∈ sides d := by rw [main_sides P d,dg]; simp
    have gh := positive_arc_layer P r h (old liveD) g gS
    have rule := regular_layer_ports P r (regular g gh) gh
    have count : 0 < (Finset.univ.filter (fun e => live e ∧ tail P e = g)).card :=
      Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨by simp,liveD,dg⟩⟩
    rw [balanced] at count
    obtain ⟨f,fm⟩ := Finset.card_pos.mp count
    have fh := (Finset.mem_filter.mp fm).2
    exact ⟨⟨d,⟨liveD,dg⟩,fun e hi => rule.1.unique ⟨old hi.1,hi.2⟩ ⟨old liveD,dg⟩⟩,
      ⟨f,fh,fun e hi => rule.2.unique ⟨old hi.1,hi.2⟩ ⟨old fh.1,fh.2⟩⟩⟩
  have reach (d f : Edge G) (dp : live d) (fp : live f) :
      Relation.ReflTransGen (SupportArc P live) (tail P d) (tail P f) := by
    let s (g : Face G) := decide (Relation.ReflTransGen (SupportArc P live) (tail P d) g)
    have closed (a) (ap : live a) (h : s (tail P a) = true) : s (head P a) = true :=
      decide_eq_true ((of_decide_eq_true h : Relation.ReflTransGen (SupportArc P live) _ _).tail ⟨a,ap,rfl,rfl⟩)
    have eq := indicator_closed_constant P R nn
      (fun _ _ => highComponent_path P r a ah)
      (fun _ _ => highComponent_complement_path P r hp a) s closed dp fp
    have here : s (tail P d) = true := decide_eq_true Relation.ReflTransGen.refl
    exact of_decide_eq_true (eq.symm.trans here)
  exact open_supported_cycle P live _ ports (fun e he => ⟨e,he,rfl⟩) enter reach e pos

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.highComponent_path
#print axioms HeZhang.FacialMap.Sphere.Branch330.highComponent_complement_path
#print axioms HeZhang.FacialMap.Sphere.Branch330.highComponent_load
#print axioms HeZhang.FacialMap.Sphere.Branch330.open_component_layer
