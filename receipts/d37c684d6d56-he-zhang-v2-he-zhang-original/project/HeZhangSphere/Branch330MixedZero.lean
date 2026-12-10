import HeZhangSphere.Parallel330MixedCut
import HeZhangSphere.Branch600SquareCircuit
import HeZhangSphere.Branch600ShortCut
import HeZhangSphere.BondCycle

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private first_black from HeZhangSphere.RootAnchor
open private Branch411.Repaired.unique_zero_black from HeZhangSphere.Branch411Bottom
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r : Face G}

/-- A vertex on a nonconstant face cut has two distinct incident
boundary neighbors. -/
private theorem two_boundary_neighbors {s : Face G → Bool} {v : Fin n}
    (hit : ∃ e : Edge G, BondEdge s e ∧ atVertex v e) :
    ∃ x y : Fin n, x ≠ y ∧ x ∈ G.neighbors v ∧ y ∈ G.neighbors v ∧
      (∃ e : Edge G, BondEdge s e ∧ atVertex x e) ∧
      ∃ f : Edge G, BondEdge s f ∧ atVertex y f := by
  classical
  obtain ⟨e,cross,ve⟩ := hit
  have em : e ∈ incidentBondEdges s v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross,ve⟩
  have many : 1 < (incidentBondEdges s v).card := by
    have pos := Finset.card_pos.mpr ⟨e,em⟩
    rcases even_boundary_degree s v with h|h <;> omega
  obtain ⟨i,im,j,jm,ij⟩ := Finset.one_lt_card.mp many
  have side {d : Edge G} (dm : d ∈ incidentBondEdges s v) :
      ∃ w ∈ G.neighbors v, atVertex w d := by
    have adj : dst G d ∈ G.neighbors (src G d) := adjacent G d.val
    rcases (Finset.mem_filter.mp dm).2.2 with src|dst
    · exact ⟨dst G d,src ▸ adj,Or.inr rfl⟩
    · exact ⟨src G d,dst ▸ G.symmetric _ _ adj,Or.inl rfl⟩
  obtain ⟨x,vx,xi⟩ := side im
  obtain ⟨y,vy,yj⟩ := side jm
  have ne := unequal G (dartOf G vx)
  have xy : x ≠ y := by
    rintro rfl
    exact ij (primal_pair_unique ne (Finset.mem_filter.mp im).2.2 xi
      (Finset.mem_filter.mp jm).2.2 yj)
  exact ⟨x,y,xy,vx,vy,⟨i,(Finset.mem_filter.mp im).2.1,xi⟩,j,(Finset.mem_filter.mp jm).2.1,yj⟩

/-- The mixed construction has no level-zero missed cut on a graph with
separated squares, including when the integer inward repair starts at level one.
A zero boundary would give an actual square sharing a root black vertex. -/
theorem MixedRepairs.no_zero_of_separation {t u : Face G} {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r t u f h z) {F : Fin n → ℚ} {a : Fin n}
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) a)
    (full : ∀ e, atVertex a e → load P F e = 1)
    (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G) (tr : t ≠ r) (ur : u ≠ r)
    {s : Face G → Bool} (yes : ∃ g, s g = true) (no : ∃ g, s g = false) :
    ¬MixedLevelCut F s 0 := by
  classical
  intro cut
  have positiveBand {g : Face G} (gr : g ≠ r) : 0 < height P r (corner g)/6 := by
    obtain ⟨v,_,hv⟩ := lower_incident_center P r gr
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    omega
  have bound := (rep.boundary_reductions (eq ▸ full) (eq ▸ cut)).1 (by
    exact_mod_cast positiveBand ur)
  let R := Branch222.combine (initial P r) f h
  let OnBond (v : Fin n) := ∃ e : Edge G, BondEdge s e ∧ atVertex v e
  have val {v : Fin n} (hit : OnBond v) : R v = 0 := by
    obtain ⟨e,cross,ve⟩ := hit
    obtain ⟨src,dst⟩ := bound e cross
    exact ve.elim (fun e => e ▸ src) (fun e => e ▸ dst)
  obtain ⟨i,ray⟩ := rep.source
  have ipos : 0 < i := by
    cases ray with
    | root => exact (ur rfl).elim
    | extend => omega
  have low {v : Fin n} (hit : OnBond v) : level P r v ≤ 1 := by
    by_contra hi
    have value := val hit
    have two : 2 ≤ level P r v := by omega
    have lower : (2 : ℚ) ≤ (level P r v : ℚ) := by exact_mod_cast two
    rcases ray.range P r v with fs|fs <;> rcases rep.aBands.range P r v with ha|ha <;>
      simp only [R,Branch222.combine,fs,ha,initial,Branch411.initial] at value <;> linarith
  have root {v : Fin n} (black : P.part v = false) (lev : level P r v = 0) : v ∈ r.val := by
    have mod := height_mod P r (center v)
    simp [phase,black] at mod
    unfold level at lev
    exact first_black black (by omega)
  have sameZero {v w : Fin n} (vx : OnBond v) (wx : OnBond w)
      (vb : P.part v = false) (wb : P.part w = false)
      (vl : level P r v = 0) (wl : level P r w = 0) : v = w := by
    have value {x : Fin n} (hit : OnBond x) (lev : level P r x = 0) : f x = 0 := by
      have atX := val hit
      have fix := rep.aLow x (by rw [lev]; exact positiveBand tr)
      simpa [R,Branch222.combine,fix] using atX
    exact Branch411.Repaired.unique_zero_black P r ray ipos sq vb wb (value vx vl) (value wx wl)
  have sameOne {v w : Fin n} (vx : OnBond v) (wx : OnBond w)
      (vb : P.part v = false) (wb : P.part w = false)
      (vl : level P r v = 1) (wl : level P r w = 1) : v = w := by
    have change {x : Fin n} (hit : OnBond x) (lev : level P r x = 1) :
        h x ≠ initial P r x := by
      intro fixed
      have z := val hit
      rcases ray.range P r x with fx|fx <;>
        simp [R,Branch222.combine,fx,fixed,initial,Branch411.initial,lev] at z
    rcases rep.aBands 1 with fixed|⟨p,q,b,u,move,_,_,formula⟩
    · exact (change vx vl (fixed v vl)).elim
    have which {x : Fin n} (hit : OnBond x) (black : P.part x = false) (lev : level P r x = 1) :
        x = b := by
      by_contra ne
      have nu : x ≠ u := fun e => by rw [e,move.white] at black; contradiction
      exact change hit lev (by simpa [ne,nu] using formula x lev)
    exact (which vx vb vl).trans (which wx wb wl).symm
  have whiteTwo {v : Fin n} (white : P.part v = true) (hit : OnBond v) :
      ∃ x y : Fin n, OnBond x ∧ OnBond y ∧ x ∈ G.neighbors v ∧ y ∈ G.neighbors v ∧
        P.part x = false ∧ P.part y = false ∧ level P r x = 0 ∧ level P r y = 1 := by
    obtain ⟨x,y,xy,vx,vy,xB,yB⟩ := two_boundary_neighbors hit
    have xb : P.part x = false := by simp [P.cross _ _ vx,white]
    have yb : P.part y = false := by simp [P.cross _ _ vy,white]
    have xl := low xB
    have yl := low yB
    by_cases zero : level P r x = 0
    · have one : level P r y = 1 := by
        by_contra ne
        exact xy (sameZero xB yB xb yb zero (by omega))
      exact ⟨x,y,xB,yB,vx,vy,xb,yb,zero,one⟩
    · have one : level P r x = 1 := by omega
      have other : level P r y = 0 := by
        by_contra ne
        exact xy (sameOne xB yB xb yb one (by omega))
      exact ⟨y,x,yB,xB,vy,vx,yb,xb,other,one⟩
  obtain ⟨e,eCross⟩ : ∃ e : Edge G, BondEdge s e := by
    by_contra! none
    obtain ⟨g,hg⟩ := yes
    obtain ⟨q,hq⟩ := no
    have same (e : Edge G) : s (left G e) = s (right G e) :=
      not_ne_iff.mp (none e)
    have eq := dual_connected G s same g q
    simp [hg,hq] at eq
  obtain ⟨v,vw,vOn⟩ : ∃ v, P.part v = true ∧ OnBond v := by
    have cr := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cr
    cases color : P.part (src G e)
    · exact ⟨dst G e,by simp [cr,color],e,eCross,Or.inr rfl⟩
    · exact ⟨src G e,color,e,eCross,Or.inl rfl⟩
  obtain ⟨x,y,xOn,yOn,vx,vy,xb,yb,x0,y1⟩ := whiteTwo vw vOn
  obtain ⟨u,w,uw,xu,xw,uOn,wOn⟩ := two_boundary_neighbors xOn
  obtain ⟨q,qv,qx,qOn⟩ : ∃ q, q ≠ v ∧ q ∈ G.neighbors x ∧ OnBond q := by
    by_cases eq : u = v
    · exact ⟨w,fun h => uw (eq.trans h.symm),xw,wOn⟩
    · exact ⟨u,eq,xu,uOn⟩
  have qw : P.part q = true := by simp [P.cross _ _ qx,xb]
  obtain ⟨x',y',xB,yB,qX,qY,x'B,y'B,x'0,y'1⟩ := whiteTwo qw qOn
  have sameX := sameZero xB xOn x'B xb x'0 x0
  have sameY := sameOne yB yOn y'B yb y'1 y1
  have ne : x ≠ y := by intro h; rw [h,y1] at x0; contradiction
  obtain ⟨g,len,vg,qg,xg,yg⟩ := Disk.square_of_common_neighbors qv.symm ne vx vy
    (sameX ▸ qX) (sameY ▸ qY)
  have notR : y ∉ r.val := fun yr => by
    have z := incident_height (P := P) yr
    simp [phase,yb] at z
    unfold level at y1
    omega
  exact sep ⟨r,g,x,fun e => notR (e.symm ▸ yg),sq,len,root xb x0,xg⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.no_zero_of_separation
