import HeZhangSphere.Branch411Descent
import HeZhangSphere.LowEars

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Total unsigned dual boundary load, counting the actual darts of a face
once. Each load itself is the oriented flow, positive from black to white. -/
def boundaryLoad (f : Fin n → ℚ) (g : Face G) : ℚ :=
  ((darts g.val).map (fun d => if P.part d.1 then f d.2 - f d.1 else f d.1 - f d.2)).sum

def signedAt (f : Fin n → ℚ) (x : Fin n) := if P.part x then -f x else f x

theorem boundaryLoad_eq (f : Fin n → ℚ) (g : Face G) :
    boundaryLoad P f g = 2 * ∑ x ∈ g.val.toFinset, signedAt P f x := by
  have gm := List.mem_toFinset.mp g.property
  have rot : (g.val.rotateLeft 1).Perm g.val := by
    dsimp only [List.rotateLeft]; split
    · rfl
    · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)
  have splitSum (ds : List (Fin n × Fin n)) :
      (ds.map (fun d => signedAt P f d.1 + signedAt P f d.2)).sum =
        ((ds.map Prod.fst).map (signedAt P f)).sum + ((ds.map Prod.snd).map (signedAt P f)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  unfold boundaryLoad
  rw [List.map_congr_left (l := darts g.val) (g := fun d => signedAt P f d.1 + signedAt P f d.2) (by
    intro d hd
    have adj := (dart_iff (G := G)).mpr ⟨g.val,gm,hd⟩
    cases c : P.part d.1 <;> simp [signedAt,c,P.cross _ _ adj] <;> ring),splitSum]
  rw [darts,List.map_fst_zip rot.length_eq.ge,List.map_snd_zip rot.length_eq.le,(rot.map _).sum_eq,
    List.sum_toFinset _ (G.facial _ gm).1]
  ring

/-- Each intermediate corner receives net zero from the full ray.
Its two endpoint loads change by exactly one incoming and one outgoing
arc apiece (two unsigned boundary units). -/
theorem Repaired.transfers {k q f} (rep : Repaired P r k q f) (g : Face G) :
    boundaryLoad P f g = boundaryLoad P (initial P r) g +
      (if g = r then 2 else 0) - (if g = q then 2 else 0) := by
  induction rep with
  | root => simp
  | @extend k p u q z f rep fan hit ih =>
    have delta (x) : signedAt P (rhombusPotential f u z) x =
        signedAt P f x + (if x = u then 1 else 0) - (if x = z then 1 else 0) := by
      have neq : u ≠ z := fun eq => by have := fan.1; simp [eq,hit.wedge.2.1] at this
      by_cases a : x = u <;> by_cases b : x = z <;> cases c : P.part x <;>
        simp_all [signedAt,rhombusPotential,fan.1,hit.wedge.2.1] <;> ring
    have localLoad : boundaryLoad P (rhombusPotential f u z) g =
        boundaryLoad P f g + (if u ∈ g.val then 2 else 0) - (if z ∈ g.val then 2 else 0) := by
      rw [boundaryLoad_eq,boundaryLoad_eq]
      simp only [delta,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',List.mem_toFinset]
      split_ifs <;> ring
    rw [localLoad,ih]
    by_cases a : g = p
    · subst g
      simp [fan.2.1,hit.leftOld,show p ≠ q from fun eq => hit.leftNew (eq ▸ fan.2.1)]
    by_cases b : g = q
    · subst g
      simp [a,hit.leftNew,hit.wedge.1]
    have shared : u ∈ g.val ↔ z ∈ g.val :=
      ⟨fun ug => other_corners_shared hit.across fan.2.1 hit.leftOld ug a,
       fun zg => other_corners_shared (G.symmetric _ _ hit.across) hit.wedge.1 hit.leftNew zg b⟩
    simp [a,b,shared]

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.transfers

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem touched_side {g : Face G} {e : Edge G} (t : Touch g.val (src G e) (dst G e)) :
    left G e = g ∨ right G e = g := by
  rcases t with a|a
  · exact Or.inl ((faceOf_eq G).mpr a)
  · exact Or.inr ((faceOf_eq G).mpr a)

private theorem outside_hits {g : Face G} {x y : Fin n} (xg : x ∈ g.val)
    (adj : y ∈ G.neighbors x) (out : y ∉ g.val) {e : Edge G}
    (inc : atVertex x e) (miss : ¬atVertex y e) : left G e = g ∨ right G e = g := by
  have a := adjacent G e.val
  change dst G e ∈ G.neighbors (src G e) at a
  apply touched_side
  rcases inc with h|h
  · subst x
    exact external_touch xg adj out a (fun eq => miss (Or.inr eq))
  · subst x
    exact (external_touch xg adj out (G.symmetric _ _ a) (fun eq => miss (Or.inl eq))).symm

theorem arrival_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {p q u z}
    (fan : Fan P r p u) (hit : Arrival P r p u q z) : c q = c r := by
  obtain ⟨a,b,ab,ua,za,ub,zb⟩ := edge_faces hit.across
  have diff {x : Fin n} {f g : Face G} (xf : x ∈ f.val) (xg : x ∈ g.val) (fg : f ≠ g) :
      c f ≠ c g := fun h => fg (around_distinct G c proper xf xg h)
  have pa := diff fan.2.1 ua (fun e => hit.leftOld (e ▸ za))
  have pb := diff fan.2.1 ub (fun e => hit.leftOld (e ▸ zb))
  have qa := diff hit.wedge.1 za (fun e => hit.leftNew (e ▸ ua))
  have qb := diff hit.wedge.1 zb (fun e => hit.leftNew (e ▸ ub))
  have uniq : ∀ a b s t : ZMod 3, a ≠ s → a ≠ t → b ≠ s → b ≠ t → s ≠ t → a = b := by decide
  exact (uniq _ _ _ _ qa qb pa pb (diff ua ub ab)).trans (fan_root_color P r c proper fan)

theorem Repaired.preserves_base (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {k q f}
    (rep : Repaired P r k q f) (e : Edge G)
    (l : c (left G e) ≠ c r) (h : c (right G e) ≠ c r) :
    load P f e = load P (initial P r) e := by
  induction rep with
  | root => rfl
  | extend rep fan hit ih =>
    rw [rhombus_load P _ fan.1 hit.wedge.2.1,ih]
    have no {g : Face G} (cg : c g = c r) (side : left G e = g ∨ right G e = g) : False := by
      rcases side with eq|eq
      · exact l ((congrArg c eq).trans cg)
      · exact h ((congrArg c eq).trans cg)
    split_ifs with a b b
    · ring
    · exact False.elim (no (fan_root_color P r c proper fan) (outside_hits fan.2.1 hit.across hit.leftOld a b))
    · exact False.elim (no (arrival_color P r c proper fan hit)
        (outside_hits hit.wedge.1 (G.symmetric _ _ hit.across) hit.leftNew b a))
    · ring

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.preserves_base
