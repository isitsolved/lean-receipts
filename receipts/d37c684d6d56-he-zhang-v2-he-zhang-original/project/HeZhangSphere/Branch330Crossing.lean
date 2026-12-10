import HeZhangSphere.Branch330Regions
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

private abbrev div (G : Map n) := (incidence (K := ZMod 2) (left G) (right G))ᵀ.mulVecLin
private def Route (allow : Edge G → Prop) (a b : Face G) :=
  ∃ v : Edge G → ZMod 2, (∀ e, ¬allow e → v e = 0) ∧
    ∀ f, div G v f = (if a = f then 1 else 0) - (if b = f then 1 else 0)

private theorem route_nil {D : Edge G → Prop} (a : Face G) : Route D a a :=
  ⟨0,by simp,by simp⟩

private theorem route_add {D : Edge G → Prop} {a b c : Face G} (p : Route D a b) (q : Route D b c) :
    Route D a c := by
  obtain ⟨u,uz,h⟩ := p
  obtain ⟨v,vz,k⟩ := q
  exact ⟨u+v,fun e ne => by simp [uz e ne,vz e ne],fun f => by rw [map_add,Pi.add_apply,h,k]; ring⟩

private theorem signal (e : Edge G) (f : Face G) :
    div G (fun d => if d = e then 1 else 0) f =
    (if left G e = f then 1 else 0) - (if right G e = f then 1 else 0) := by
  simp only [div,mulVecLin_apply,mulVec,dotProduct,transpose_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,incidence]

private def Uses (D : Fin n → Prop) (e : Edge G) := ∃ x, D x ∧ atVertex x e

private theorem route_star {D : Fin n → Prop} {x : Fin n} {a b : Face G}
    (hi : D x) (xa : x ∈ a.val) (xb : x ∈ b.val) : Route (Uses D) a b := by
  classical
  by_cases eq : a = b
  · subst b; exact route_nil _
  obtain ⟨e,inc,s⟩ := incident_dual_edge xa xb eq
  refine ⟨fun d => if d = e then 1 else 0,fun d nd => if_neg (fun (t : d = e) => nd (t.symm ▸ (show Uses D e from ⟨x,hi,inc⟩))),?_⟩
  have al : a ∈ sides e := by simp [s]
  have bl : b ∈ sides e := by simp [s]
  simp only [sides,Finset.mem_insert,Finset.mem_singleton] at al bl
  intro f; rw [signal]
  rcases al with ha|ha <;> rcases bl with hb|hb
  · exact False.elim (eq (ha.trans hb.symm))
  · rw [ha,hb]
  · rw [ha,hb]; split_ifs <;> decide
  · exact False.elim (eq (ha.trans hb.symm))

private def Port : Site G → Face G → Prop
  | corner g, q => g = q
  | center x, q => x ∈ q.val

private theorem project_high (H : Site G → Prop) {a b : Face G} (walk : Via H (corner a) (corner b)) :
    Route (Uses (fun x => H (center x))) a b := by
  have go {v : Site G} (path : Relation.ReflTransGen (fun i j => Spoke i j ∧ H i ∧ H j) (corner a) v) :
      ∀ q : Face G, Port v q → Route (Uses (fun x => H (center x))) a q := by
    induction path with
    | refl => rintro q rfl; exact route_nil _
    | tail _ last ih =>
      obtain ⟨st,hi,hj⟩ := last
      cases st with
      | @out f x hx => exact fun q hq => route_add (ih f rfl) (route_star hj hx hq)
      | @back f x hx => rintro q rfl; exact ih f hx
      | @across x y adj =>
        obtain ⟨i,_,_,xi,yi,_,_⟩ := edge_faces adj
        exact fun q hq => route_add (ih _ xi) (route_star hj yi hq)
  exact go walk.2 b rfl

/-- Returning along a single unused ridge converts an upstairs path into
a primal vertex label with a unit jump across the ridge. Every other jump
needs an upstairs endpoint. This works even if the original path repeats edges. -/
theorem ridge_label {e : Edge G} {H : Site G → Prop}
    (walk : Via H (corner (left G e)) (corner (right G e)))
    (unused : ∀ x, atVertex x e → ¬H (center x)) :
    ∃ R : Fin n → ZMod 2, R (src G e) ≠ R (dst G e) ∧
      ∀ d : Edge G, d ≠ e → (∀ x, atVertex x d → ¬H (center x)) → R (src G d) = R (dst G d) := by
  classical
  obtain ⟨v,out,bd⟩ := project_high H walk
  let sig : Edge G → ZMod 2 := fun d => if d = e then 1 else 0
  have closed : v-sig ∈ LinearMap.ker (div G) := by
    apply LinearMap.mem_ker.mpr
    ext f
    simp only [map_sub,Pi.sub_apply,Pi.zero_apply,bd,sig,signal,sub_self]
  obtain ⟨R,eq⟩ := (exactness (K := ZMod 2) G).ge closed
  have jump (d : Edge G) := congrFun eq d
  simp only [incidence_apply,Pi.sub_apply] at jump
  have no {d : Edge G} (off : ∀ x, atVertex x d → ¬H (center x)) : v d = 0 := by
    apply out; rintro ⟨x,h,inc⟩; exact off x inc h
  refine ⟨R,?_,fun d ne off => sub_eq_zero.mp (by simpa [sig,ne,no off] using jump d)⟩
  intro same
  have imp := jump e
  simp [sig,no unused,same] at imp

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.ridge_label
