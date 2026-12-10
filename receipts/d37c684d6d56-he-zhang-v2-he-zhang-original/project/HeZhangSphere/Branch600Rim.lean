import HeZhangSphere.Branch600Six

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

def indicator (R : Fin n → Bool) (v : Fin n) : ℚ := if R v then 1 else 0

theorem BalancedLevel.gate_order (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    {u v} (adj : v ∈ G.neighbors u)
    (hu : highPart (corrected P r f) s (!s r) k u = true)
    (hv : highPart (corrected P r f) s (!s r) k v = false) :
    P.part u = false ∧ corrected P r f v = k ∧ corrected P r f u = k+1 := by
  classical
  obtain ⟨g,_,_,ug,vg,_⟩ := edge_faces adj
  obtain ⟨up,pure⟩ := of_decide_eq_true hu
  have sg := pure g ug
  have le : corrected P r f v ≤ k := by
    apply le_of_not_gt
    intro gt
    have yes : highPart (corrected P r f) s (!s r) k v = true :=
      decide_eq_true ⟨gt,sg ▸ strict_off_level h.cut gt.ne' (f := g) vg⟩
    simp [yes] at hv
  have ge : k ≤ corrected P r f v := by
    by_contra! lt
    have eq := (a.layers.low_incident_root P r h.cut lt g vg).symm.trans sg
    cases b : s r <;> simp [b] at eq
  have black : P.part u = false := by
    cases col : P.part u
    · rfl
    · have bv : P.part v = false := by simp [P.cross _ _ adj,col]
      have mon := a.layers.monotone P r (G.symmetric _ _ adj) bv
      omega
  have c := P.cross _ _ adj
  let d := dartOf G adj
  have mark : load P f (undirected d) = f u - f v := by
    unfold load src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf,c,black]
  have bin := a.layers.binary (undirected d)
  rw [mark,←a.layers.cast_corrected P r u,←a.layers.cast_corrected P r v] at bin
  have gap : (corrected P r f u : ℚ) = (corrected P r f v : ℚ)+1 := by
    have gt : (corrected P r f v : ℚ) < corrected P r f u := by exact_mod_cast (lt_of_le_of_lt le up)
    rcases bin with z|z <;> linarith
  have ng : corrected P r f u = corrected P r f v+1 := by exact_mod_cast gap
  exact ⟨black,le_antisymm le ge,by omega⟩

theorem BalancedLevel.rim_load (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (e : Edge G) :
    let R := highPart (corrected P r f) s (!s r) k
    load P (indicator R) e = (if R (src G e) = R (dst G e) then 0 else 1) ∧
    load P (indicator R) e ≤ load P f e := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have nn : 0 ≤ load P f e := by rcases a.layers.binary e with z|z <;> simp [z]
  have gate {u v} (uv : v ∈ G.neighbors u) (ru : R u = true) (rv : R v = false) :
      P.part u = false ∧ P.part v = true ∧ f u = f v+1 := by
    obtain ⟨bl,vo,uo⟩ := h.gate_order P r a uv ru rv
    refine ⟨bl,by simp [P.cross _ _ uv,bl],?_⟩
    rw [←a.layers.cast_corrected P r u,←a.layers.cast_corrected P r v,uo,vo]; simp
  change load P (indicator R) e = _ ∧ _
  cases u : R (src G e) <;> cases v : R (dst G e)
  · simpa [load,indicator,u,v,R] using nn
  · obtain ⟨_,co,eq⟩ := gate (G.symmetric _ _ adj) v u
    simp [load,indicator,u,v,co,eq,R] at *
  · obtain ⟨co,_,eq⟩ := gate adj u v
    simp [load,indicator,u,v,co,eq,R] at *
  · simpa [load,indicator,u,v,R] using nn

private def dartVal (F : Fin n → ℚ) (d : Fin n × Fin n) :=
  if P.part d.1 then F d.2-F d.1 else F d.1-F d.2

private theorem dartVal_load (F : Fin n → ℚ) (d : Dart G) :
    dartVal P F d.val = load P F (undirected d) := by
  have c := P.cross _ _ (adjacent G d)
  unfold dartVal load src dst
  simp only [edge_pair]
  unfold edge
  by_cases le : d.val.1 ≤ d.val.2 <;> cases b : P.part d.val.1 <;> simp [le,b,c]

noncomputable def rimSize (R : Fin n → Bool) (g : Face G) : Nat :=
  ((darts g.val).filter (fun d => R d.1 != R d.2)).length

theorem BalancedLevel.rim_count (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (g : Face G) :
    let R := highPart (corrected P r f) s (!s r) k
    (rimSize R g : ℚ) = 2*occupancyQ P (indicator R) g ∧
    (rimSize R g : ℚ) ≤ 2*occupancyQ P f g := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  let score (d : Fin n × Fin n) : ℚ := if R d.1 = R d.2 then 0 else 1
  have point (d : Fin n × Fin n) (md : d ∈ darts g.val) :
      dartVal P (indicator R) d = score d ∧ score d ≤ dartVal P f d := by
    let t : Dart G := ⟨d,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g.val,List.mem_toFinset.mp g.property,md⟩)⟩
    have pair : t.val = d := rfl
    have e := h.rim_load P r a (undirected t)
    change load P (indicator R) _ = _ ∧ _ at e
    have sc : (if R (src G (undirected t)) = R (dst G (undirected t)) then (0 : ℚ) else 1) = score d := by
      unfold src dst score; rw [edge_pair,pair]; unfold edge; split <;> simp [eq_comm]
    rw [←dartVal_load,←dartVal_load,sc,pair] at e
    exact ⟨e.1,e.1 ▸ e.2⟩
  have count (ds : List (Fin n × Fin n)) : (ds.map score).sum =
      ((ds.filter (fun d => R d.1 != R d.2)).length : ℚ) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      by_cases eq : R d.1 = R d.2 <;> simp [score,ih,eq,List.filter_cons,add_comm]
  have small : ∀ ds : List (Fin n × Fin n), (∀ d ∈ ds, d ∈ darts g.val) →
      (ds.map score).sum ≤ (ds.map (dartVal P f)).sum := by
    intro ds; induction ds with
    | nil => simp
    | cons d ds ih =>
      intro mem
      exact add_le_add (point d (mem _ (by simp))).2 (ih (fun z hz => mem z (List.mem_cons_of_mem _ hz)))
  have big := small (darts g.val) (fun _ m => m)
  change _ ≤ Branch411.boundaryLoad P f g at big
  rw [Branch222.boundary_occupancy,count] at big
  refine ⟨?_,big⟩
  rw [←Branch222.boundary_occupancy]
  change (rimSize R g : ℚ) = ((darts g.val).map (dartVal P (indicator R))).sum
  rw [List.map_congr_left (fun d md => (point d md).1),count]; rfl

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.BalancedLevel.rim_count
