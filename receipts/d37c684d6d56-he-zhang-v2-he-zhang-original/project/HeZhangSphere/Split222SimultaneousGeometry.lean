import HeZhangSphere.Parallel222DoubleSame
import HeZhangSphere.Branch222IntegerFirstHeight
import HeZhangSphere.BondCycle
import HeZhangSphere.Branch600SquareCircuit

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
open private Branch600.external_side from HeZhangSphere.Branch600Local
open private Branch600.high_low from HeZhangSphere.Branch600Ascent
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A split inward rhombus pins the cut to the two outer edges at its
black tip. Its white tip is strict on the target shore, so the matching
must use one of its two outer edges on that shore. -/
theorem simultaneous_split_ports {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (qH : height P r (corner q) = 6*(K+1))
    (rep : Branch411.Repaired P r k q f) (mv : Inward P r t p b w)
    (split : s t ≠ s p) (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 →
      h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ))
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    (∀ e : Edge G, atVertex b e → (BondEdge s e ↔ ¬atVertex w e)) ∧
      Strict s (s p) w ∧ M.mate w ≠ b ∧
      Strict s (s p) (M.mate w) ∧ level P r (M.mate w) = K+1 ∧
      combine (initial P r) f h (M.mate w) = (K : ℚ)+1 := by
  classical
  let F := combine (initial P r) f h
  have unchanged {x : Fin n} (lev : level P r x = K+1) (xb : x ≠ b) (xw : x ≠ w) :
      F x = (K : ℚ)+1 := by
    rw [show F x = combine (initial P r) f h x from rfl, combine,
      (rep.invariants P r).2.1 x (by omega),first x lev]
    simp [Branch411.initial,initial,lev,xb,xw]
  have cut : BoundaryAt s (fun x => if F x = (K : ℚ) then 0 else 1) 0 :=
    fun e cross => by simp [F,(flat e cross).1,(flat e cross).2]
  have pureW : Strict s (s p) w := by
    intro g wg
    obtain ⟨x,px,gx⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp g.property) mv.target wg
    have adj := touch_adj (List.mem_toFinset.mp p.property) px
    have xb : x ≠ b := fun eq => ((mv.tips P r p).2.mpr rfl).2 (eq ▸ (touch_ends px).2)
    have xw : x ≠ w := (unequal G (dartOf G adj)).symm
    have val := unchanged ((mv.whiteLegs x adj xb).trans wl) xb xw
    exact strict_off_level cut (x := x) (by simp [val]) (touch_ends px).2 g (touch_ends gx).2
  have legs (e : Edge G) (be : atVertex b e) : BondEdge s e ↔ ¬atVertex w e := by
    have mem {x : Fin n} (xe : atVertex x e) :
        x ∈ (left G e).val ∧ x ∈ (right G e).val :=
      ⟨endpoints_on_face xe (by simp [sides]),endpoints_on_face xe (by simp [sides])⟩
    constructor
    · intro cross we
      exact cross ((pureW _ (mem we).1).trans (pureW _ (mem we).2).symm)
    · intro we
      have tq := Branch600.external_side ((mv.tips P r t).1.mpr rfl).1 mv.across
        ((mv.tips P r t).1.mpr rfl).2 be we
      have other {g : Face G} (bg : b ∈ g.val) (gt : g ≠ t) : s g = s p :=
        pureW g (other_corners_shared mv.across mv.start.onFace ((mv.tips P r t).1.mpr rfl).2 bg gt)
      obtain ⟨c,proper⟩ := face_three_color G
      have distinct : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
      simp only [sides,Finset.mem_insert,Finset.mem_singleton] at tq
      rcases tq with tl|tr
      · have rt : right G e ≠ t := fun eq => distinct (tl.symm.trans eq.symm)
        exact fun eq => split ((congrArg s tl).trans (eq.trans (other (mem be).2 rt)))
      · have lt : left G e ≠ t := fun eq => distinct (eq.trans tr)
        exact fun eq => split ((congrArg s tr).trans (eq.symm.trans (other (mem be).1 lt)))
  have matePure := matched (s p) w pureW
  have notB : M.mate w ≠ b := by
    intro eq
    exact split (matePure t (eq.symm ▸ mv.start.onFace))
  have mateLevel := (mv.whiteLegs _ (M.adjacent w) notB).trans wl
  exact ⟨legs,pureW,notB,matePure,mateLevel,
    unchanged mateLevel notB (unequal G (dartOf G (M.adjacent w))).symm⟩

/-- Each of two distinct integer saddles has two high black tips. -/
theorem simultaneous_high_black_count {q t : Face G}
    (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) :
    (highs P r q false).length = 2 := by
  have profile := distinct_integer_saddle_star P r sq qt qs ts
  have total := Branch600.high_low P r q false
  have white := face_whites P q
  have sum := (List.filter_append_perm P.part q.val).length_eq
  simp only [List.length_append] at sum
  have raw : (highs P r q false).length + (lows P r q false).length =
      (q.val.filter (fun x => !P.part x)).length := by simpa using total
  rw [profile.1] at sum
  rw [profile.2.1] at raw
  omega

/-- One high black tip of the inward saddle lies strictly on its own
shore. Both high black tips of the descent saddle lie strictly on its
shore. This identifies the high tips retained on each saddle shore. -/
theorem simultaneous_split_retained_high {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool}
    (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1)) (tH : height P r (corner t) = 6*(K+1))
    (rep : Branch411.Repaired P r k q f) (mv : Inward P r t p b w)
    (first : ∀ x, level P r x = K+1 →
      h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ)) :
    (∀ x ∈ highs P r q false, Strict s (s q) x) ∧
    ∃ x ∈ highs P r t false, x ≠ b ∧ Strict s (s t) x := by
  classical
  let F := combine (initial P r) f h
  have pure {g : Face G} {x : Fin n} (gH : height P r (corner g) = 6*(K+1))
      (mem : x ∈ highs P r g false) (xb : x ≠ b) : Strict s (s g) x := by
    obtain ⟨on,black,high⟩ := (high_mem P r).mp mem
    have radius := height_of_radius P r on
    simp [phase,black,gH] at radius
    have lev : level P r x = K+1 := by unfold level; omega
    have xw : x ≠ w := fun eq => by rw [eq,mv.white] at black; contradiction
    have value : F x = (K : ℚ)+1 := by
      rw [show F x = combine (initial P r) f h x from rfl,combine,
        (rep.invariants P r).2.1 x (by omega),first x lev]
      simp [Branch411.initial,initial,lev,xb,xw]
    have cut : BoundaryAt s (fun v => if F v = (K : ℚ) then 0 else 1) 0 :=
      fun e cross => by simp [F,(flat e cross).1,(flat e cross).2]
    exact strict_off_level cut (x := x) (by simp [value]) on
  constructor
  · intro x on
    apply pure qH on
    rintro rfl
    obtain ⟨c,proper⟩ := face_three_color G
    exact qt (around_distinct G c proper ((high_mem P r).mp on).1 mv.start.onFace
      ((saddle_root_color P r c proper qs).trans (saddle_root_color P r c proper ts).symm))
  · have n := simultaneous_high_black_count P r sq qt.symm ts qs
    have nd := ((G.facial _ (List.mem_toFinset.mp t.property)).1).filter
      (fun x => (P.part x == false) && decide (height P r (corner t) < height P r (center x)))
    change (highs P r t false).Nodup at nd
    have card : 1 < (highs P r t false).toFinset.card := by
      rw [List.toFinset_card_of_nodup nd,n]
      decide
    obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp card
    obtain ⟨z,zm,zb⟩ : ∃ z ∈ highs P r t false, z ≠ b := by
      by_cases eq : x = b
      · exact ⟨y,List.mem_toFinset.mp ym,eq ▸ xy.symm⟩
      · exact ⟨x,List.mem_toFinset.mp xm,eq⟩
    exact ⟨z,zm,zb,pure tH zm zb⟩

set_option maxHeartbeats 800000 in
/-- The two crossed legs exit toward distinct black boundary vertices
one old level below the inward tip. A common black exit would close
a square at the inward saddle, whose old face is a hexagon. -/
theorem simultaneous_split_distinct_lower_contacts {q t p : Face G} {k K : ℕ} {f h : Fin n → ℚ}
    {b w : Fin n} {s : Face G → Bool} (M : Perfect G)
    (sq : r.val.length = 4) (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qH : height P r (corner q) = 6*(K+1))
    (rep : Branch411.Repaired P r k q f) (mv : Inward P r t p b w)
    (split : s t ≠ s p) (bl : level P r b = K+1) (wl : level P r w = K+1)
    (first : ∀ x, level P r x = K+1 →
      h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0))
    (flat : ∀ e : Edge G, BondEdge s e →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧
      combine (initial P r) f h (dst G e) = (K : ℚ))
    (matched : ∀ a x, Strict s a x → Strict s a (M.mate x)) :
    ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧
      Touch t.val b x ∧ Touch t.val b y ∧
      level P r x = K ∧ level P r y = K ∧
      u ∈ G.neighbors x ∧ v ∈ G.neighbors y ∧
      P.part u = false ∧ P.part v = false ∧ level P r u = K ∧ level P r v = K ∧
      BoundaryAdjacent s x u ∧ BoundaryAdjacent s y v := by
  classical
  obtain ⟨legs,_,_,_,_,_⟩ := simultaneous_split_ports P r M qH rep mv split bl wl first flat matched
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp t.property) mv.start.onFace
  have adj {z : Fin n} (tz : Touch t.val b z) := touch_adj (List.mem_toFinset.mp t.property) tz
  have notW {z : Fin n} (tz : Touch t.val b z) : z ≠ w :=
    fun eq => ((mv.tips P r t).1.mpr rfl).2 (eq ▸ (touch_ends tz).2)
  have old {z : Fin n} (tz : Touch t.val b z) : level P r z = K := by
    have eq := mv.blackLegs z (adj tz) (notW tz)
    omega
  let OnBond (z : Fin n) := ∃ e : Edge G, BondEdge s e ∧ atVertex z e
  have onLeg {z : Fin n} (tz : Touch t.val b z) : OnBond z := by
    let d := dartOf G (adj tz)
    have inc := dart_incident d
    have notOn : ¬atVertex w (undirected d) := by
      have bw : b ≠ w := unequal G (dartOf G mv.across)
      have zw := notW tz
      unfold atVertex src dst
      rw [edge_pair]
      change ¬((edge b z).1 = w ∨ (edge b z).2 = w)
      unfold edge
      split <;> simp [bw,zw]
    exact ⟨_, (legs _ inc.1).2 notOn,inc.2⟩
  have contact {z : Fin n} (tz : Touch t.val b z) :
      ∃ u, u ≠ b ∧ u ∈ G.neighbors z ∧ P.part u = false ∧
        level P r u = K ∧ BoundaryAdjacent s z u := by
    obtain ⟨e,ec,ze⟩ := onLeg tz
    have em : e ∈ incidentBondEdges s z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ec,ze⟩
    have pos := Finset.card_pos.mpr ⟨e,em⟩
    have card : (incidentBondEdges s z).card = 2 := by
      rcases even_boundary_degree s z with zero|two <;> omega
    have count := boundary_graph_neighbor_count s z
    let neighbors := ((boundaryGraph s).neighborSet z).toFinset
    have two : neighbors.card = 2 := by
      rw [show neighbors = ((boundaryGraph s).neighborSet z).toFinset from rfl,
        ← Set.ncard_eq_toFinset_card',count,card]
    obtain ⟨a,ha,d,hd,ad⟩ := Finset.one_lt_card.mp (show 1 < neighbors.card by omega)
    have crossing {a : Fin n} (mem : a ∈ neighbors) : BoundaryAdjacent s z a := by
      change a ∈ ((boundaryGraph s).neighborSet z).toFinset at mem
      have adj : a ∈ (boundaryGraph s).neighborSet z := Set.mem_toFinset.mp mem
      exact adj
    obtain ⟨u,ub,zu⟩ : ∃ u, u ≠ b ∧ BoundaryAdjacent s z u := by
      by_cases eq : a = b
      · exact ⟨d,fun h => ad (eq.trans h.symm),crossing hd⟩
      · exact ⟨a,eq,crossing ha⟩
    obtain ⟨e,ec,ends⟩ := zu
    have inc : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    have edgeAdj : u ∈ G.neighbors z := by
      rcases ends with ⟨l,d⟩|⟨l,d⟩
      · simpa [l,d] using inc
      · simpa [l,d] using G.symmetric _ _ inc
    have ue : atVertex u e := ends.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have zw : P.part z = true := by simp [P.cross _ _ (adj tz),mv.start.black]
    have ub' : P.part u = false := by simp [P.cross _ _ edgeAdj,zw]
    refine ⟨u,ub,edgeAdj,ub',?_,⟨e,ec,ends⟩⟩
    rcases level_step r (G.symmetric _ _ edgeAdj) ub' with eq|eq
    · exact eq.trans (old tz)
    have lev : level P r u = K+1 := by rw [eq,old tz]
    have uw : u ≠ w := fun eq => by rw [eq,mv.white] at ub'; contradiction
    have val : combine (initial P r) f h u = (K : ℚ) :=
      ue.elim (fun eq => eq ▸ (flat e ec).1) (fun eq => eq ▸ (flat e ec).2)
    rw [combine,(rep.invariants P r).2.1 u (by omega),first u lev] at val
    simp [Branch411.initial,initial,lev,ub,uw] at val
  obtain ⟨u,ub,xu,uc,ul,uOn⟩ := contact tx
  obtain ⟨v,vb,yv,vc,vl,vOn⟩ := contact ty
  have uv : u ≠ v := by
    rintro rfl
    obtain ⟨g,len,bg,ug,xg,yg⟩ := Disk.square_of_common_neighbors ub.symm xy (adj tx) (adj ty)
      (G.symmetric _ _ xu) (G.symmetric _ _ yv)
    have xw : P.part x = true := by simp [P.cross _ _ (adj tx),mv.start.black]
    have yw : P.part y = true := by simp [P.cross _ _ (adj ty),mv.start.black]
    have wg : w ∉ g.val := by
      intro wg
      have pack := packing_length [x,y,w] (g.val.filter P.part)
        (by simp [xy,notW tx,notW ty]) (by simp [xg,yg,wg,xw,yw,mv.white])
      have count := face_whites P g
      simp only [len] at count
      simp at pack
      omega
    have gt := (mv.tips P r g).1.mp ⟨bg,wg⟩
    have six := (distinct_integer_saddle_star P r sq qt.symm ts qs).1
    rw [gt,six] at len
    omega
  exact ⟨x,y,u,v,xy,uv,tx,ty,old tx,old ty,xu,yv,uc,vc,ul,vl,uOn,vOn⟩

#print axioms simultaneous_split_ports
#print axioms simultaneous_split_retained_high
#print axioms simultaneous_split_distinct_lower_contacts
end HeZhang.FacialMap.Sphere.Branch222
