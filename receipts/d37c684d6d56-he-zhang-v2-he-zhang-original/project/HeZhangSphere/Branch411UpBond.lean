import HeZhangSphere.Branch411UpCut
import HeZhangSphere.Branch600Corners
import HeZhangSphere.Branch411Below

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {f : Fin n → ℚ} {x : Fin n} {s : Face G → Bool} {k : Nat}

/-- The support of a positive root star is insensitive to its multiplicity. -/
theorem UpRepair.double_anchor_support (rep : UpRepair P r f) (x : Fin n) :
    supp P (anchorPotential P f x) = supp P (anchoredPotential P f x x) := by
  classical
  ext e
  simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,anchoredPotential,anchor_load]
  split_ifs with atX
  · rcases rep.binary e with eq|eq <;> norm_num [eq]
  · simp

theorem UpRepair.failure_level {x} (rep : UpRepair P r f)
    (failure : ¬forcing G (primalEdges G (supp P (anchorPotential P f x)))) :
    ∃ s k, BalancedLevel P r s f x x k := by
  classical
  rw [rep.double_anchor_support P r x] at failure
  let F := anchoredPotential P f x x
  have grow (e) : load P f e ≤ load P F e := by
    simp only [F,anchoredPotential,anchor_load]; split_ifs <;> linarith
  obtain ⟨s,hi,lo,ct,cf,closed,zero⟩ := balanced_cut_of_not_forcing P _ failure
  have sealed := constant_on_support P F (fun e => by simp only [F,anchoredPotential,anchor_load]; rcases rep.binary e with eq|eq <;> rw [eq] <;> positivity) s (fun e pos =>
    closed e ((primalEdges_mem G).mpr (Finset.mem_filter.mpr ⟨by simp,pos⟩)))
  have safe (e) (he : e ∈ supp P F) : s (left G e) = s (right G e) := by
    have v := sealed e (Finset.mem_filter.mp he).2
    cases h : P.part (src G e) <;> simp [tail,head,h] at v <;> tauto
  have flat (e) (d : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    have nz : ¬0 < load P f e := fun pos => d (safe e (Finset.mem_filter.mpr ⟨by simp,pos.trans_le (grow e)⟩))
    have z : load P f e = 0 := (rep.binary e).resolve_right (by intro h; simp [h] at nz)
    cases h : P.part (src G e) <;> simp [load,h] at z <;> linarith
  obtain ⟨v,cv⟩ := bond_boundary_value s f hi lo ct cf flat
  obtain ⟨e,d⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! h
    obtain ⟨g,hg⟩ := hi
    obtain ⟨t,ht⟩ := lo
    simpa [hg,ht] using dual_connected G s h g t
  let k := corrected P r f (src G e)
  have kv : (k : ℚ) = v := (rep.cast_corrected P r _).trans (cv e d).1
  refine ⟨s,k,hi,lo,ct,cf,safe,?_,zero⟩
  intro i di
  have h := cv i di
  rw [←kv,←rep.cast_corrected P r (src G i),←rep.cast_corrected P r (dst G i)] at h
  exact_mod_cast h

theorem UpRepair.shore_faces (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (g : Face G) : s g = !s r ↔ ∃ v ∈ g.val, highPart (corrected P r f) s (!s r) k v = true := by
  classical
  constructor
  · intro sg
    have ge {t : Face G} (st : s t = !s r) {v} (vt : v ∈ t.val) : k ≤ corrected P r f v := by
      by_contra! low
      have eq := (rep.low_incident_root P r h.cut low t vt).symm.trans st
      cases b : s r <;> simp [b] at eq
    have add {v} (vg : v ∈ g.val) (gt : k < corrected P r f v) :
        ∃ w ∈ g.val, highPart (corrected P r f) s (!s r) k w = true :=
      ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level h.cut gt.ne' (f := g) vg⟩⟩
    have gr : g ≠ r := by rintro rfl; cases b : s g <;> simp [b] at sg
    have occ := rep.regular g
    simp only [if_neg gr] at occ
    apply Classical.byContradiction
    intro none
    have flat (v : Fin n) (vg : v ∈ g.val) : f v = (k : ℚ) := by
      have le : corrected P r f v ≤ k := by
        exact le_of_not_gt (fun gt => none (add vg gt))
      rw [←rep.cast_corrected P r v,le_antisymm le (ge sg vg)]
    linarith [flat_occupancy P g f k flat]
  · rintro ⟨v,vg,hv⟩
    exact (of_decide_eq_true hv).2 g vg

theorem UpRepair.gate_order (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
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
    have eq := (rep.low_incident_root P r h.cut lt g vg).symm.trans sg
    cases b : s r <;> simp [b] at eq
  have black : P.part u = false := by
    cases col : P.part u
    · rfl
    · have bv : P.part v = false := by simp [P.cross _ _ adj,col]
      have mon := rep.monotone P r (G.symmetric _ _ adj) bv
      omega
  have c := P.cross _ _ adj
  let d := dartOf G adj
  have mark : load P f (undirected d) = f u - f v := by
    unfold load src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf,c,black]
  have bin := rep.binary (undirected d)
  rw [mark,←rep.cast_corrected P r u,←rep.cast_corrected P r v] at bin
  have gap : (corrected P r f u : ℚ) = (corrected P r f v : ℚ)+1 := by
    have gt : (corrected P r f v : ℚ) < corrected P r f u := by exact_mod_cast (lt_of_le_of_lt le up)
    rcases bin with z|z <;> linarith
  have ng : corrected P r f u = corrected P r f v+1 := by exact_mod_cast gap
  exact ⟨black,le_antisymm le ge,by omega⟩

theorem UpRepair.rim_load (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
    (e : Edge G) :
    let R := highPart (corrected P r f) s (!s r) k
    load P (indicator R) e = (if R (src G e) = R (dst G e) then 0 else 1) ∧
    load P (indicator R) e ≤ load P f e := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have nn : 0 ≤ load P f e := by rcases rep.binary e with z|z <;> simp [z]
  have gate {u v} (uv : v ∈ G.neighbors u) (ru : R u = true) (rv : R v = false) :
      P.part u = false ∧ P.part v = true ∧ f u = f v+1 := by
    obtain ⟨bl,vo,uo⟩ := rep.gate_order P r h uv ru rv
    refine ⟨bl,by simp [P.cross _ _ uv,bl],?_⟩
    rw [←rep.cast_corrected P r u,←rep.cast_corrected P r v,uo,vo]; simp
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

theorem UpRepair.rim_count (rep : UpRepair P r f) (h : BalancedLevel P r s f x x k)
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
    have e := rep.rim_load P r h (undirected t)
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


end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.UpRepair.failure_level
#print axioms HeZhang.FacialMap.Sphere.Branch411.UpRepair.shore_faces
#print axioms HeZhang.FacialMap.Sphere.Branch411.UpRepair.rim_count
