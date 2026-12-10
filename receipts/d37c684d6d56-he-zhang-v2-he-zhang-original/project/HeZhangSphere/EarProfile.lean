import HeZhangSphere.Branch411Peak
import HeZhangSphere.DualTriangles
import HeZhangSphere.RootAnchor
import HeZhangSphere.ConcaveLevels

namespace HeZhang.FacialMap.Sphere
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A white centroid just below a full integral level, whose three
actual corners all belong to that level. -/
def FullEar (h : ℕ) (w : Fin n) : Prop :=
  P.part w = true ∧ height P r (center w) + 2 = 6*h ∧
    ∀ f : Face G, w ∈ f.val → height P r (corner f) = 6*h

noncomputable def fullEars (h : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (FullEar P r h)

theorem mem_fullEars {h w} : w ∈ fullEars P r h ↔ FullEar P r h w := by
  classical
  simp [fullEars]

private theorem positive_fan_unique {q : Face G} (neq : q ≠ r) {u v : Fin n}
    (fu : Fan P r q u) (fv : Fan P r q v) : u = v := by
  obtain ⟨z,zq,zh⟩ := lower_incident_center P r neq
  have white : P.part z = true := by
    cases c : P.part z
    · have high := fan_black_high P r fu z zq c
      omega
    · rfl
  have apart {x} (fan : Fan P r q x) : x ∉ G.neighbors z := by
    intro adj
    have high := fan_neighbor_high P r fan zq (G.symmetric _ _ adj)
    omega
  exact (Branch411.opposite_capacity P zq white fu.2.1 fv.2.1 fu.1 fv.1 (apart fu) (apart fv)).2

private theorem ear_of_follows {q p : Face G} {u v : Fin n} {h : ℕ}
    (hp : height P r (corner p) = 6*h) (prev : Fan P r p u)
    (step : Follows P r p u q v) : ∃ z, z ∈ q.val ∧ FullEar P r (h+1) z := by
  obtain ⟨z,zq,adj,zp,uq,white,low,_⟩ := step.witness
  have hq := step.unitRise
  have rem := height_mod P r (center z)
  have gap := height_of_radius P r zq
  simp only [phase,white,if_true] at rem gap
  have level : height P r (center z) + 2 = 6*(h+1) := by omega
  refine ⟨z,zq,white,level,?_⟩
  obtain ⟨a,b,ab,ua,za,ub,zb⟩ := edge_faces adj
  intro f zf
  rcases triangle_faces zq za zb (fun e => uq (e ▸ ua)) (fun e => uq (e ▸ ub)) ab zf with h|h|h
  · subst f; omega
  · subst f
    have above := prev.2.2 a ua (fun eq => zp (eq ▸ za))
    omega
  · subst f
    have above := prev.2.2 b ub (fun eq => zp (eq ▸ zb))
    omega

/-- From any later low ear there is an earlier low ear on the same
arm. Distinct later ears have distinct predecessors. This is a
monotonicity theorem on the actual integer levels of the map. -/
theorem full_ears_nonincreasing {h : ℕ} (positive : 0 < h) :
    (fullEars P r (h+1)).card ≤ (fullEars P r h).card := by
  classical
  obtain ⟨c,proper⟩ := face_three_color G
  let X := ↥(fullEars P r (h+1))
  let Y := ↥(fullEars P r h)
  have trace (x : X) : ∃ (q : Face G) (u z : Fin n),
      Fan P r q u ∧ height P r (corner q) = 6*h ∧ x.val ∈ G.neighbors u ∧
      x.val ∉ q.val ∧ z ∈ q.val ∧ FullEar P r h z := by
    obtain ⟨white,ht,high⟩ := (mem_fullEars P r).mp x.property
    obtain ⟨q,u,fan,hq,adj,out⟩ :=
      fan_of_low_white P r white (show height P r (center x.val) = 6*h+4 by omega)
        (fun f fx => by have hf := high f fx; omega)
    have qr : q ≠ r := by intro eq; rw [eq,root_height] at hq; omega
    obtain ⟨p,v,prev,step⟩ := fan_predecessor P r fan qr
    have rise := step.unitRise
    obtain ⟨z,zq,ear⟩ := ear_of_follows P r
      (show height P r (corner p) = 6*(h-1) by omega) prev step
    exact ⟨q,u,z,fan,hq,adj,out,zq,(show h-1+1 = h by omega) ▸ ear⟩
  choose q u z fan hq adj out zq ear using trace
  let f (x : X) : Y := ⟨z x,(mem_fullEars P r).mpr (ear x)⟩
  have inj : Function.Injective f := by
    intro x y eq
    have zz : z x = z y := congrArg Subtype.val eq
    have qeq : q x = q y := by
      by_contra ne
      obtain ⟨e,_,es⟩ := incident_dual_edge (zq x) (zz.symm ▸ zq y) ne
      have leftMem : left G e ∈ ({q x,q y} : Finset (Face G)) := by rw [←es]; simp [sides]
      have rightMem : right G e ∈ ({q x,q y} : Finset (Face G)) := by rw [←es]; simp [sides]
      have fixc (a : Face G) (mem : a ∈ ({q x,q y} : Finset (Face G))) : c a = c r := by
        rcases (show a = q x ∨ a = q y by simpa using mem) with rfl|rfl
        · exact fan_root_color P r c proper (fan x)
        · exact fan_root_color P r c proper (fan y)
      exact proper e ((fixc _ leftMem).trans (fixc _ rightMem).symm)
    have qr : q x ≠ r := by
      intro e
      have qheight := hq x
      rw [e,root_height] at qheight
      omega
    have uv := positive_fan_unique P r qr (fan x) (qeq.symm ▸ fan y)
    exact Subtype.ext (next_white_unique (fan x).2.1 (adj x) (uv.symm ▸ adj y) (out x) (qeq.symm ▸ out y))
  simpa only [X,Y,Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The corner threshold decomposes its strict primal triangles into
the full centroid high region and its actual white ears. -/
theorem full_level_strict_iff (h : ℕ) (x : Fin n) :
    Strict (fun q : Face G => decide (6*h ≤ height P r (corner q))) true x ↔
      h ≤ level P r x ∨ FullEar P r h x := by
  simp only [Strict,decide_eq_true_eq]
  have rem := height_mod P r (center x)
  constructor
  · intro high
    by_cases lev : h ≤ level P r x
    · exact Or.inl lev
    · right
      have someCorner : ∃ f : Face G, x ∈ f.val := by
        obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := G.neighbors x) (by rw [G.cubic]; decide)
        obtain ⟨q,_,_,xq,_,_,_⟩ := edge_faces hy
        exact ⟨q,xq⟩
      rcases someCorner with ⟨f,xf⟩
      have heightMin := high f xf
      cases col : P.part x with
      | false =>
        obtain ⟨q,xq,low⟩ := black_has_low_corner P r col
        have hq := high q xq
        unfold level at lev
        omega
      | true =>
        have bound := height_of_radius P r xf
        simp only [phase,col,if_true] at bound rem
        unfold level at lev
        have near : height P r (center x) + 2 = 6*h := by omega
        exact ⟨col,near,fun q xq => by
          have b := height_of_radius P r xq
          have qh := high q xq
          simp only [phase,col,if_true] at b
          omega⟩
  · rintro (lev|ear) q xq
    · have bound := height_of_radius P r xq
      have qr := height_mod P r (corner q)
      unfold level at lev
      cases col : P.part x <;> simp [phase,col] at bound qr rem <;> omega
    · exact (ear.2.2 q xq).ge

/-- The strict charge of the whole high corner set is the centroid
rim length divided by three minus the number of actual low ears.
The orientation here gives positive mass to black centroids. -/
theorem full_level_mass (h : ℕ) :
    let s (q : Face G) := decide (6*h ≤ height P r (corner q))
    let R (x : Fin n) := decide (h ≤ level P r x)
    3 * (-charge P s true + ((fullEars P r h).card : ℤ)) =
      (boundaryLength (G := G) R : ℤ) := by
  classical
  let s (q : Face G) := decide (6*h ≤ height P r (corner q))
  let R (x : Fin n) := decide (h ≤ level P r x)
  have disjoint {x : Fin n} (ear : FullEar P r h x) : ¬h ≤ level P r x := by
    have ht := ear.2.1
    unfold level
    omega
  have point (x : Fin n) :
      -(if Strict s true x then if P.part x then (1 : ℤ) else -1 else 0) +
        (if FullEar P r h x then 1 else 0) = if R x then spin P x else 0 := by
    by_cases ear : FullEar P r h x
    · have strict : Strict s true x := (full_level_strict_iff P r h x).2 (Or.inr ear)
      simp [strict,ear,ear.1,R,disjoint ear]
    · have strict : Strict s true x ↔ h ≤ level P r x := by
        simpa [s,ear] using full_level_strict_iff P r h x
      by_cases lev : h ≤ level P r x <;> cases col : P.part x <;>
        simp [R,lev,strict,col,ear,spin]
  have ea : ((fullEars P r h).card : ℤ) = ∑ x : Fin n, if FullEar P r h x then 1 else 0 := by
    rw [←Finset.sum_filter]
    simp [fullEars]
  have eq : -charge P s true + ((fullEars P r h).card : ℤ) =
      ∑ x : Fin n, if R x then spin P x else 0 := by
    rw [ea]
    unfold charge
    rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => point x)
  change 3 * (-charge P s true + ((fullEars P r h).card : ℤ)) = _
  rw [eq]
  exact layer_disk_mass P r h

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.full_ears_nonincreasing
#print axioms HeZhang.FacialMap.Sphere.full_level_strict_iff
#print axioms HeZhang.FacialMap.Sphere.full_level_mass
