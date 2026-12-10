import HeZhangSphere.Branch330FractionalJunction
import HeZhangSphere.Branch222Common
import HeZhangSphere.Branch222ThirdPort

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n}

/-- Splitting a strict high shore into regions with no intervening
primal edge adds their perimeters. -/
theorem split_shore_perimeter (R : Fin n → Bool) (region : Fin n → Bool)
    (closed : ∀ x y, R x = true → R y = true → y ∈ G.neighbors x → region x = region y) :
    boundaryLength (G := G) R =
      boundaryLength (G := G) (fun v => R v && region v) +
        boundaryLength (G := G) (fun v => R v && !region v) := by
  classical
  let A : Fin n → Bool := fun v => R v && region v
  let B : Fin n → Bool := fun v => R v && !region v
  have edges : gateEdges G R = gateEdges G A ∪ gateEdges G B := by
    ext e
    rw [Finset.mem_union,gateEdges_iff,gateEdges_iff,gateEdges_iff]
    have h : R (src G e) = true → R (dst G e) = true → region (src G e) = region (dst G e) :=
      fun a b => closed _ _ a b (adjacent G e.val)
    cases a : R (src G e) <;> cases b : R (dst G e) <;>
      cases c : region (src G e) <;> cases d : region (dst G e) <;>
      simp [A,B,a,b,c,d] at h ⊢
  have disjoint : Disjoint (gateEdges G A) (gateEdges G B) := Finset.disjoint_left.mpr (by
    intro e ea eb
    rw [gateEdges_iff] at ea eb
    have h : R (src G e) = true → R (dst G e) = true → region (src G e) = region (dst G e) :=
      fun a b => closed _ _ a b (adjacent G e.val)
    cases a : R (src G e) <;> cases b : R (dst G e) <;>
      cases c : region (src G e) <;> cases d : region (dst G e) <;>
      simp [A,B,a,b,c,d] at h ea eb)
  simpa [gateEdges_card_eq,A,B] using (congrArg Finset.card edges).trans (Finset.card_union_of_disjoint disjoint)

/-- Two isolated high regions, one of which contains at least two
vertices, cost at least nine boundary edges when a third vertex lies
outside the high shore. -/
theorem high_shore_two_regions_width (P : Bipartition G) (p : Fin n → ℕ) (h : ℕ)
    (order : ∀ x y, y ∈ G.neighbors x → P.part x = false → p y ≤ p x)
    (R region : Fin n → Bool)
    (high : ∀ v, R v = true → h ≤ p v)
    (closed : ∀ x y, R x = true → y ∈ G.neighbors x → h ≤ p y → R y = true)
    (noEdge : ∀ x y, R x = true → R y = true → y ∈ G.neighbors x → region x = region y)
    (many : largeShore (fun v => R v && region v))
    (other : ∃ v, R v = true ∧ region v = false) (outside : ∃ v, R v = false)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    9 ≤ boundaryLength (G := G) R := by
  let A : Fin n → Bool := fun v => R v && region v
  let B : Fin n → Bool := fun v => R v && !region v
  obtain ⟨x,y,xa,ya,xy⟩ := many
  obtain ⟨z,zR,zF⟩ := other
  obtain ⟨w,wF⟩ := outside
  have zB : B z = true := by simp [B,zR,zF]
  have zA : A z = false := by simp [A,zF]
  have wA : A w = false := by simp [A,wF]
  have wB : B w = false := by simp [B,wF]
  have distinct : z ≠ w := by intro e; rw [e,wF] at zR; contradiction
  have outerA : largeShore (fun v => !A v) := ⟨z,w,by simp [zA],by simp [wA],distinct⟩
  have aMin := at_least_three_crossings (G := G) A ⟨x,xa⟩ ⟨w,wA⟩
  have bMin := at_least_three_crossings (G := G) B ⟨z,zB⟩ ⟨w,wB⟩
  have neq : boundaryLength (G := G) A ≠ 3 := fun eq => noThree ⟨A,eq,⟨x,y,xa,ya,xy⟩,outerA⟩
  have inA {v : Fin n} : A v = true ↔ R v = true ∧ region v = true := by simp [A]
  have aHigh (v : Fin n) (vA : A v = true) : h ≤ p v := high v (inA.mp vA).1
  have aClosed (u v) (uA : A u = true) (uv : v ∈ G.neighbors u) (vp : h ≤ p v) : A v = true := by
    obtain ⟨uR,uF⟩ := inA.mp uA
    have vR := closed u v uR uv vp
    have vF := (noEdge u v uR vR uv).symm.trans uF
    exact inA.mpr ⟨vR,vF⟩
  have div := component_mass_of_order P p order h A aHigh aClosed
  have sum := split_shore_perimeter (G := G) R region noEdge
  change boundaryLength (G := G) R = boundaryLength (G := G) A + boundaryLength (G := G) B at sum
  omega

/-- A pure vertex can be detected from two distinct pure primal neighbors. -/
theorem strict_of_two_neighbors {s : Face G → Bool} {side : Bool} {x y z : Fin n}
    (xy : y ∈ G.neighbors x) (xz : z ∈ G.neighbors x) (yz : y ≠ z)
    (yPure : Strict s side y) (zPure : Strict s side z) :
    Strict s side x := by
  classical
  intro g xg
  obtain ⟨a,b,ab,xa,xb⟩ := two_neighbors (List.mem_toFinset.mp g.property) xg
  by_cases ya : y = a
  · exact yPure g (ya.symm ▸ (touch_ends xa).2)
  by_cases yb : y = b
  · exact yPure g (yb.symm ▸ (touch_ends xb).2)
  by_cases za : z = a
  · exact zPure g (za.symm ▸ (touch_ends xa).2)
  by_cases zb : z = b
  · exact zPure g (zb.symm ▸ (touch_ends xb).2)
  have adjA := touch_adj (List.mem_toFinset.mp g.property) xa
  have adjB := touch_adj (List.mem_toFinset.mp g.property) xb
  have pack := packing_length [y,z,a,b] (G.neighbors x)
    (by simp [yz,ya,yb,za,zb,ab]) (by simp [xy,xz,adjA,adjB])
  rw [G.cubic] at pack
  norm_num at pack

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.split_shore_perimeter
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_shore_two_regions_width
#print axioms HeZhang.FacialMap.Sphere.Branch330.strict_of_two_neighbors

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The doubled face of a far black anchor meets a strict high
component other than the isolated anchor itself. -/
theorem fractional_excess_face_has_nonanchor_high {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g, 0 < occupancyQ P F g) {s : Face G → Bool} {k : ℕ}
    (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (black : P.part x = false) (far : Strict s (!s r) x)
    {c : Face G} (cx : x ∈ c.val) (two : occupancyQ P F c = 2)
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v) :
    ∃ v ∈ c.val, v ≠ x ∧ highPart p s (!s r) k v = true := by
  classical
  obtain ⟨q,val,low,_,_,_,_,_,_,_⟩ := fractional_junction_shore P r data full occ junction bound
  have pq : q = p := funext fun v => Nat.cast_injective (R := ℚ) ((val v).trans (cast v).symm)
  subst q
  obtain ⟨px,_,_,_⟩ := fractional_black_anchor_isolated P r data full junction black far cast
  have cFar := far c cx
  have cut : BoundaryAt s p k := fun e cross =>
    ⟨by exact_mod_cast ((cast _).trans (bound e cross).1),by exact_mod_cast ((cast _).trans (bound e cross).2)⟩
  by_contra! none
  have constant {v} (vc : v ∈ c.val) (vx : v ≠ x) : p v = k := by
    apply le_antisymm
    · by_contra! hi
      have high : highPart p s (!s r) k v = true :=
        decide_eq_true ⟨hi,cFar ▸ strict_off_level cut hi.ne' vc⟩
      exact none v vc vx high
    · by_contra! small
      have clash := (low v vx small c vc).symm.trans cFar
      cases root : s r <;> simp [root] at clash
  let f (v : Fin n) : ℚ := k
  have zero : occupancyQ P f c = 0 := by
    have eq := Branch222.boundary_occupancy P f c
    simp only [Branch411.boundaryLoad,f,sub_self,ite_self,List.map_const',List.sum_replicate,nsmul_zero] at eq
    linarith
  have aligned : occupancyQ P F c = occupancyQ P (anchorPotential P f x) c := by
    unfold occupancyQ
    congr 1
    apply List.map_congr_left
    intro v vc
    unfold signedValue
    by_cases vx : v = x
    · subst v
      rw [←cast,px,Nat.cast_add,Nat.cast_one]
      simp [anchorPotential,signed,black,f]
    · rw [←cast,constant vc vx]
      simp [anchorPotential,f,vx]
  rw [Branch222.anchor_occupancy,if_pos cx,zero,zero_add,two] at aligned
  norm_num at aligned

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_excess_face_has_nonanchor_high

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The shared edge of two incident faces has an actual adjacent
triangle on the second face. Its far edge reaches the third face of
that triangle without returning to the anchor. -/
theorem anchor_neighbor_ports {a g : Face G} {x : Fin n} (ax : x ∈ a.val) (gx : x ∈ g.val)
    (ag : a ≠ g) :
    ∃ (y b : Fin n) (d : Face G),
      Touch a.val x y ∧ Touch g.val x y ∧ b ≠ x ∧
      Touch g.val y b ∧ Touch d.val y b ∧ b ∉ a.val ∧
      x ∉ d.val ∧ d ≠ a ∧ d ≠ g := by
  obtain ⟨y,ay,gy⟩ := common_edge_at_vertex (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp g.property) ax gx
  have yx := touch_adj (List.mem_toFinset.mp a.property) ay.symm
  obtain ⟨L⟩ := link_exists (G := G) y
  obtain ⟨i,fi⟩ := L.corners a (touch_ends ay).2
  obtain ⟨j,fj⟩ := L.corners g (touch_ends gy).2
  obtain ⟨l,nl⟩ := L.neighbors x yx
  have il : i ≠ l := (L.touches i l).mp (by simpa [fi,nl] using ay.symm)
  have jl : j ≠ l := (L.touches j l).mp (by simpa [fj,nl] using gy.symm)
  have ij : i ≠ j := fun eq => ag (fi.symm.trans ((congrArg L.face eq).trans fj))
  refine ⟨y,L.nbr i,L.face l,ay,gy,?_,?_,(L.touches l i).mpr il.symm,?_,?_,?_,?_⟩
  · exact fun eq => il (L.nbrs (eq.trans nl.symm))
  · simpa [fj] using (L.touches j i).mpr ij.symm
  · intro h
    exact ((Branch222.neighbor_on_corner L i i).mp (by simpa [fi] using h)) rfl
  · intro h
    exact ((Branch222.neighbor_on_corner L l l).mp (by simpa [nl] using h)) rfl
  · exact fun eq => il (L.faces (fi.trans eq.symm))
  · exact fun eq => jl (L.faces (fj.trans eq.symm))

/-- Two different neighbors of a primal vertex share one incident face
with it. -/
theorem neighbors_share_incident_face {v x y : Fin n} (vx : x ∈ G.neighbors v)
    (vy : y ∈ G.neighbors v) (xy : x ≠ y) : ∃ q : Face G, v ∈ q.val ∧ x ∈ q.val ∧ y ∈ q.val := by
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨i,ei⟩ := L.neighbors x vx
  obtain ⟨j,ej⟩ := L.neighbors y vy
  have ij : i ≠ j := fun eq => xy (ei.symm.trans ((congrArg L.nbr eq).trans ej))
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j) i j ij
  exact ⟨L.face k,L.incident k,ei ▸ (Branch222.neighbor_on_corner L k i).mpr ki,
    ej ▸ (Branch222.neighbor_on_corner L k j).mpr kj⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.anchor_neighbor_ports
#print axioms HeZhang.FacialMap.Sphere.Branch330.neighbors_share_incident_face

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600
variable {n : ℕ} {G : Map n}

theorem two_other_primal_neighbors {u v : Fin n} (uv : v ∈ G.neighbors u) :
    ∃ a b : Fin n, a ∈ G.neighbors u ∧ b ∈ G.neighbors u ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v := by
  obtain ⟨L⟩ := link_exists (G := G) u
  obtain ⟨i,hi⟩ := L.neighbors v uv
  obtain ⟨a,b,ab,ai,bi⟩ := (by decide : ∀ i : Fin 3, ∃ a b, a ≠ b ∧ a ≠ i ∧ b ≠ i) i
  exact ⟨L.nbr a,L.nbr b,L.adjacent a,L.adjacent b,fun e => ab (L.nbrs e),
    fun e => ai (L.nbrs (e.trans hi.symm)),fun e => bi (L.nbrs (e.trans hi.symm))⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_other_primal_neighbors
