import HeZhangSphere.FoldSaddle
import HeZhangSphere.RootAnchor

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The one-third configuration on the actual mesh: the three corners
are at the same integer height and the two white neighbors on q rise. -/
structure Third (q : Face G) (b : Fin n) : Prop where
  black : P.part b = false
  incident : b ∈ q.val
  flat : ∀ g : Face G, b ∈ g.val → height P r (corner g) = height P r (corner q)
  rise : ∀ w, Touch q.val b w → height P r (corner q) < height P r (center w)

private theorem opposite_unique {q : Face G} {z b u : Fin n} (zq : z ∈ q.val)
    (wz : P.part z = true) (bq : b ∈ q.val) (uq : u ∈ q.val)
    (bb : P.part b = false) (bu : P.part u = false)
    (far : ¬Touch q.val z b) (far' : ¬Touch q.val z u) : b = u := by
  by_contra ne
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp q.property) zq
  have black {v} (t : Touch q.val z v) : P.part v = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),wz]
  have nd : [i,j,b,u].Nodup := by
    simp [List.nodup_cons,ij,ne,show i ≠ b from fun e => far (e ▸ ti),
      show j ≠ b from fun e => far (e ▸ tj),show i ≠ u from fun e => far' (e ▸ ti),
      show j ≠ u from fun e => far' (e ▸ tj)]
  have count := packing_length _ (q.val.filter (fun x => !P.part x)) nd
    (by simp [(touch_ends ti).2,(touch_ends tj).2,bq,uq,black ti,black tj,bb,bu])
  have w := face_whites P q
  have tot := (List.filter_append_perm P.part q.val).length_eq
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  simp only [List.length_append] at tot
  simp only [List.length_cons,List.length_nil] at count
  omega

private theorem third_not_fan {q b} (h : Third P r q b) : ¬Fan P r q b := by
  intro f
  obtain ⟨i,j,_,ti,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
  obtain ⟨a,c,ac,ba,_,bc,_⟩ := edge_faces (touch_adj (List.mem_toFinset.mp q.property) ti)
  by_cases e : a = q
  · have := f.2.2 c bc (fun eq => ac (e.trans eq.symm))
    have := h.flat c bc
    omega
  · have := f.2.2 a ba e
    have := h.flat a ba
    omega

private theorem corner_zero {g : Face G} (zero : height P r (corner g) = 0) : g = r := by
  have path := height_path P r (corner g)
  rw [zero] at path
  generalize st : corner r = start at path
  generalize de : corner g = dest at path
  generalize d : (0 : ℕ) = k at path
  cases path with
  | nil => cases st; cases de; rfl
  | step _ step =>
    cases step <;> try simp only [phase] at d
    all_goals first | omega | split_ifs at d

theorem Third.corner_ne_root {q b} (h : Third P r q b) : q ≠ r := by
  rintro rfl
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨i,_,_,t,_⟩ := two_neighbors qm h.incident
  obtain ⟨a,c,ne,ba,_,bc,_⟩ := edge_faces (touch_adj qm t)
  have eq {g} (bg : b ∈ g.val) : g = q := corner_zero P q ((h.flat g bg).trans (root_height P q))
  exact ne ((eq ba).trans (eq bc).symm)

theorem third_terminal {q b} (h : Third P r q b) :
    ∃ base z, base ∈ r.val ∧ P.part base = false ∧
      LowWedge P r q z ∧ ArmEnds P r base q z := by
  have qm := List.mem_toFinset.mp q.property
  have nr := h.corner_ne_root P r
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors qm h.incident
  have wh {v} (t : Touch q.val b v) : P.part v = true := by
    simp [P.cross _ _ (touch_adj qm t),h.black]
  have allHi {u : Fin n} (uq : u ∈ q.val) (bu : P.part u = false) := all_black_high P r (touch_ends ti).2 (touch_ends tj).2 ij (wh ti) (wh tj)
    (h.rise _ ti) (h.rise _ tj) uq bu
  obtain ⟨z,zq,low⟩ := lower_incident_center P r nr
  have wz : P.part z = true := by
    cases e : P.part z
    · have := allHi zq e; omega
    · rfl
  have wedge : LowWedge P r q z := ⟨zq,wz,low,fun u t => allHi (touch_ends t).2
    (by simp [P.cross _ _ (touch_adj qm t),wz])⟩
  have far : ¬Touch q.val z b := fun t => (Nat.lt_asymm low) (h.rise z t.symm)
  have dead : ∀ u, ¬Fan P r q u := by
    intro u f
    have far' : ¬Touch q.val z u := fun t => (Nat.lt_asymm low)
      (fan_neighbor_high P r f zq (touch_adj qm t.symm))
    have eq := opposite_unique P zq wz h.incident f.2.1 h.black f.1 far far'
    exact third_not_fan P r h (eq ▸ f)
  obtain ⟨p,u,old,a⟩ := low_wedge_predecessor P r wedge
  obtain ⟨base,k,arm,_⟩ := every_fan_on_arm P r old
  have root := Arm.base_fan P r arm
  exact ⟨base,z,root.2.1,root.1,wedge,k,p,u,arm,a,dead⟩

/-- A two-thirds saddle has two high corners across the incoming edge and
a low opposite corner on the white triangle. -/
structure TwoThirds (p : Face G) (b w : Fin n) (t : Face G) : Prop where
  fan : Fan P r p b
  across : w ∈ G.neighbors b
  outside : w ∉ p.val
  opposite : w ∈ t.val
  notShared : b ∉ t.val
  low : height P r (corner t) = height P r (corner p)

theorem TwoThirds.corner_ne_root {p b w t} (h : TwoThirds P r p b w t) : p ≠ r := by
  intro eq
  have zero : height P r (corner t) = 0 := h.low.trans (eq ▸ root_height P r)
  have same : t = p := (corner_zero P r zero).trans eq.symm
  exact h.outside (same ▸ h.opposite)

/-- No integer arrival exists after this fan, even at a corner different
from the advertised opposite corner. -/
theorem two_thirds_no_arrival {p b w t} (h : TwoThirds P r p b w t)
    {q z} (a : Arrival P r p b q z) : False := by
  have wz := next_white_unique h.fan.2.1 h.across a.across h.outside a.leftOld
  subst z
  obtain ⟨s,v,sv,bs,ws,bv,wv⟩ := edge_faces h.across
  have ts : t ≠ s := fun e => h.notShared (e ▸ bs)
  have tv : t ≠ v := fun e => h.notShared (e ▸ bv)
  rcases triangle_faces h.opposite ws wv ts tv sv a.wedge.1 with eq|eq|eq
  · have rise := a.unitRise
    rw [eq,h.low] at rise
    omega
  · exact a.leftNew (eq ▸ bs)
  · exact a.leftNew (eq ▸ bv)

/-- The terminal centroid really has residue 4 modulo 6, and its incoming
fan lies on an actual square-root arm. -/
theorem two_thirds_trace {p b w t} (h : TwoThirds P r p b w t) :
    ∃ base k, Arm P r base k p b ∧ height P r (corner p) = 6*k ∧
      height P r (center w) = 6*k+4 := by
  obtain ⟨base,k,arm,pk⟩ := every_fan_on_arm P r h.fan
  refine ⟨base,k,arm,by omega,?_⟩
  obtain ⟨s,v,sv,bs,ws,bv,wv⟩ := edge_faces h.across
  have sp : s ≠ p := fun e => h.outside (e ▸ ws)
  have sh := h.fan.2.2 s bs sp
  have a := height_of_radius P r ws
  have c := height_of_radius P r h.opposite
  have white : P.part w = true := by simp [P.cross _ _ h.across,h.fan.1]
  simp [phase,white] at a c
  have lo := h.low
  omega

/-- A one-third stop has no integer saddle at its preceding corner. -/
theorem third_arity {q b} (h : Third P r q b) : arity P r q ≤ 1 := by
  have qm := List.mem_toFinset.mp q.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors qm h.incident
  have miss {u} (t : Touch q.val b u) : u ∉ lows P r q true := by
    have hh := h.rise _ t
    simp [lows,below,Nat.not_lt_of_ge hh.le]
  have nd := ((G.facial _ qm).1).filter (fun x => (P.part x == true) && below P r q x)
  have nd' : (i :: j :: lows P r q true).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ij,miss ti],List.nodup_cons.mpr ⟨miss tj,nd⟩⟩
  have wi {u} (t : Touch q.val b u) : P.part u = true := by simp [P.cross _ _ (touch_adj qm t),h.black]
  have bound := packing_length _ (q.val.filter P.part) nd' (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [(touch_ends ti).2,wi ti]
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [(touch_ends tj).2,wi tj]
    simpa [lows] using (show u ∈ q.val ∧ P.part u = true from by
      simp [lows] at hu; exact ⟨hu.1,hu.2.1⟩))
  have := face_whites P q
  have := (G.facial _ qm).2
  simp only [List.length_cons] at bound
  unfold arity
  omega

private theorem successor_arrives {p u q b} (fan : Fan P r q b) (step : Follows P r p u q b) :
    ∃ z, Arrival P r p u q z := by
  obtain ⟨z,zq,zu,zp,uq,white,lo,_⟩ := step.witness
  exact ⟨z,⟨⟨zq,white,lo,fun i t => fan_black_high P r fan i (touch_ends t).2
    (by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) t),white])⟩,
    zu,zp,uq,step.unitRise⟩⟩

private theorem arrival_eq {p u q z t w} (fan : Fan P r p u) (a : Arrival P r p u q z)
    (b : Arrival P r p u t w) : q = t ∧ z = w := by
  have zw := next_white_unique fan.2.1 a.across b.across a.leftOld b.leftOld
  subst w
  obtain ⟨i,j,ij,ui,zi,uj,zj⟩ := edge_faces a.across
  rcases triangle_faces a.wedge.1 zi zj (fun e => a.leftNew (e ▸ ui))
      (fun e => a.leftNew (e ▸ uj)) ij b.wedge.1 with e|e|e
  · exact ⟨e.symm,rfl⟩
  · exact False.elim (b.leftNew (e ▸ ui))
  · exact False.elim (b.leftNew (e ▸ uj))

/-- Every integer/one-third stop has a terminal arrival. A two-thirds
stop dies on the preceding half-step. -/
inductive Stop (p : Face G) (u : Fin n) : Site G → Prop where
  | integer {q z} : Arrival P r p u q z → 2 ≤ arity P r q → Stop p u (corner q)
  | third {q z b} : Arrival P r p u q z → Third P r q b → Stop p u (center b)
  | twoThirds {w t} : TwoThirds P r p u w t → Stop p u (center w)

private theorem third_index {q z b} (a : LowWedge P r q z) (h : Third P r q b) :
    ¬Touch q.val z b := fun t => Nat.lt_asymm a.2.2.1 (h.rise _ t.symm)

private theorem stop_unique {p u v w} (fan : Fan P r p u) (a : Stop P r p u v)
    (b : Stop P r p u w) : v = w := by
  cases a with
  | integer aa as =>
    cases b with
    | integer ba bs => exact congrArg corner (arrival_eq P r fan aa ba).1
    | third ba bh =>
      obtain ⟨rfl,_⟩ := arrival_eq P r fan aa ba
      have := third_arity P r bh
      omega
    | twoThirds bh => exact False.elim (two_thirds_no_arrival P r bh aa)
  | third aa ah =>
    cases b with
    | integer ba bs =>
      obtain ⟨rfl,_⟩ := arrival_eq P r fan aa ba
      have := third_arity P r ah
      omega
    | third ba bh =>
      obtain ⟨rfl,rfl⟩ := arrival_eq P r fan aa ba
      exact congrArg center (opposite_unique P aa.wedge.1 aa.wedge.2.1 ah.incident bh.incident ah.black
        bh.black (third_index P r aa.wedge ah) (third_index P r aa.wedge bh))
    | twoThirds bh => exact False.elim (two_thirds_no_arrival P r bh aa)
  | twoThirds ah =>
    cases b with
    | integer ba _ | third ba _ => exact False.elim (two_thirds_no_arrival P r ah ba)
    | twoThirds bh => exact congrArg center (next_white_unique fan.2.1 ah.across bh.across ah.outside bh.outside)

private theorem stop_dead {p u v q b} (start : Fan P r p u) (ending : Stop P r p u v)
    (step : Follows P r p u q b) (fan : Fan P r q b) : False := by
  obtain ⟨z,arr⟩ := successor_arrives P r fan step
  cases ending with
  | integer a sa =>
    obtain ⟨rfl,_⟩ := arrival_eq P r start arr a
    exact saddle_ends_arm P r sa b fan
  | third a h =>
    obtain ⟨rfl,rfl⟩ := arrival_eq P r start arr a
    have far : ¬Touch q.val z b := fun t => Nat.lt_asymm arr.wedge.2.2.1
      (fan_neighbor_high P r fan arr.wedge.1 (touch_adj (List.mem_toFinset.mp q.property) t.symm))
    have eq := opposite_unique P arr.wedge.1 arr.wedge.2.1 h.incident fan.2.1 h.black fan.1
      (third_index P r arr.wedge h) far
    exact third_not_fan P r h (eq ▸ fan)
  | twoThirds h => exact two_thirds_no_arrival P r h arr

private theorem arm_prefix_step {base k p u} (arm : Arm P r base k p u) {j} (le : j < k) :
    ∃ q b t v, Arm P r base j q b ∧ Follows P r q b t v ∧ Fan P r t v := by
  induction arm with
  | start => omega
  | @step k p u q b prior s f ih =>
    by_cases e : j = k
    · subst j; exact ⟨p,u,q,b,prior,s,f⟩
    · exact ih (by omega)

def StopsAt (base : Fin n) (v : Site G) := ∃ k p u, Arm P r base k p u ∧ Stop P r p u v

theorem stopped_arm_max_index {base k j p u v q b} (pa : Arm P r base k p u)
    (s : Stop P r p u v) (pb : Arm P r base j q b) : j ≤ k := by
  by_contra! lt
  obtain ⟨q',b',t',v',initial,step,fan⟩ := arm_prefix_step P r pb lt
  obtain ⟨rfl,rfl⟩ := Arm.deterministic P r pa initial
  exact stop_dead P r (Arm.fan P r pa) s step fan

theorem single_stop {base v w} (a : StopsAt P r base v) (b : StopsAt P r base w) : v = w := by
  obtain ⟨k,p,u,aa,sa⟩ := a
  obtain ⟨j,t,x,ab,sb⟩ := b
  have eq := Nat.le_antisymm (stopped_arm_max_index P r ab sb aa) (stopped_arm_max_index P r aa sa ab)
  subst j
  obtain ⟨rfl,rfl⟩ := Arm.deterministic P r aa ab
  exact stop_unique P r (Arm.fan P r aa) sa sb

/-- One of the two actual black root rays has already stopped in or
before this integer band. -/
def EndedRay (j : ℕ) : Prop :=
  ∃ v ∈ r.val, P.part v = false ∧
    (∀ k > j, ∀ (p : Face G) (b : Fin n), ¬Arm P r v k p b) ∧
    ∀ (p : Face G) (b : Fin n), Arm P r v j p b → ∀ w ∈ G.neighbors b, w ∉ p.val →
      ∃ g : Face G, w ∈ g.val ∧ height P r (corner g) ≤ 6*j

private theorem arm_band {base j q b} (arm : Arm P r base j q b) :
    height P r (corner q) = 6*j := by
  induction arm with
  | start => exact root_height P r
  | step _ step _ ih => rw [step.unitRise,ih]; omega

theorem Third.ended_ray {q b} (h : Third P r q b) :
    EndedRay P r (height P r (corner q)/6) := by
  obtain ⟨v,z,vr,vb,_,j,p,u,a,arr,_⟩ := third_terminal P r h
  have step := arr.unitRise
  have ph := arm_band P r a
  have idx : height P r (corner q)/6 = j+1 := by omega
  refine ⟨v,vr,vb,?_,?_⟩
  · intro k hk t w aa
    have ub := stopped_arm_max_index P r a (.third arr h) aa
    omega
  · intro t w aa
    have ub := stopped_arm_max_index P r a (.third arr h) aa
    omega

theorem TwoThirds.ended_ray {p b w t} (h : TwoThirds P r p b w t) :
    EndedRay P r (height P r (corner p)/6) := by
  obtain ⟨v,j,arm,hp,_⟩ := two_thirds_trace P r h
  have root := arm.base_fan P r
  have index : height P r (corner p)/6 = j := by omega
  refine ⟨v,root.2.1,root.1,?_,?_⟩
  · intro k hk q z aa
    have ub := stopped_arm_max_index P r arm (.twoThirds h) aa
    omega
  · intro q z aa w' nb out
    rw [index] at aa
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r aa
    obtain rfl := next_white_unique h.fan.2.1 h.across nb h.outside out
    have tl := h.low
    exact ⟨t,h.opposite,by omega⟩

def Critical : Site G → Prop
  | corner q => 2 ≤ arity P r q
  | center w => (∃ q, Third P r q w) ∨ ∃ p b t, TwoThirds P r p b w t

theorem critical_stop {v} (c : Critical P r v) : ∃ base, StopsAt P r base v := by
  cases v with
  | corner q =>
    obtain ⟨z,lo⟩ := saddle_has_wedge P r c
    obtain ⟨base,_,_,k,p,u,a,arr,_⟩ := saddle_wedge_on_terminal_arm P r c lo
    exact ⟨base,k,p,u,a,.integer arr c⟩
  | center w =>
    rcases c with ⟨q,h⟩|⟨p,b,t,h⟩
    · obtain ⟨base,z,_,_,_,k,p,u,a,arr,_⟩ := third_terminal P r h
      exact ⟨base,k,p,u,a,.third arr h⟩
    · obtain ⟨base,k,a,_⟩ := every_fan_on_arm P r h.fan
      exact ⟨base,k,p,b,a,.twoThirds h⟩

/-- Uniform joint bound without prescribing saddle heights, order or
residues. The two origins are the black vertices of the actual root face. -/
theorem joint_budget (sq : r.val.length = 4) {S : Finset (Site G)}
    (allCrit : ∀ v ∈ S, Critical P r v) : S.card ≤ 2 := by
  classical
  let roots := (r.val.filter (fun x => !P.part x)).toFinset
  have rise (v : ↥S) := critical_stop P r (allCrit v.val v.property)
  let origin (v : ↥S) := (rise v).choose
  have inRoots (v : ↥S) : origin v ∈ roots := by
    obtain ⟨_,_,_,arm,_⟩ := (rise v).choose_spec
    have rf := Arm.base_fan P r arm
    simpa [roots,origin,rf.1] using rf.2.1
  let pick (v : ↥S) : ↥roots := ⟨origin v,inRoots v⟩
  have inj : Function.Injective pick := by
    intro a b eq
    have first := (rise a).choose_spec
    have last := (rise b).choose_spec
    change StopsAt P r (origin a) a.val at first
    change StopsAt P r (origin b) b.val at last
    have same : origin a = origin b := congrArg Subtype.val eq
    rw [←same] at last
    exact Subtype.ext (single_stop P r first last)
  have card := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_coe] at card
  have nd := ((G.facial _ (List.mem_toFinset.mp r.property)).1).filter (fun x => !P.part x)
  have count := List.toFinset_card_of_nodup nd
  have wh := face_whites P r
  have tot := (List.filter_append_perm P.part r.val).length_eq
  simp only [List.length_append] at tot
  change S.card ≤ (r.val.filter (fun x => !P.part x)).toFinset.card at card
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.third_terminal

#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_no_arrival
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_trace

#print axioms HeZhang.FacialMap.Sphere.Branch330.joint_budget

#print axioms HeZhang.FacialMap.Sphere.Branch330.Third.corner_ne_root
#print axioms HeZhang.FacialMap.Sphere.Branch330.TwoThirds.corner_ne_root

#print axioms HeZhang.FacialMap.Sphere.Branch330.Third.ended_ray
#print axioms HeZhang.FacialMap.Sphere.Branch330.TwoThirds.ended_ray
