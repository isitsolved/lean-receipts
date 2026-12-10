import HeZhangSphere.BondCycle
import HeZhangSphere.RimArcs
import HeZhangSphere.PatchContact
import HeZhangSphere.FoldTrace

namespace HeZhang.FacialMap.Sphere.Branch330

open Fold
open private endDarts zip_tail_mem from HeZhangSphere.RimArcs
variable {n : ℕ} {G : Map n}

private theorem touch_at_side {r : Face G} {e : Edge G} (inc : r ∈ sides e) :
    Touch r.val (src G e) (dst G e) := by
  rcases (show r = left G e ∨ r = right G e by simpa [sides] using inc) with rfl|rfl
  · exact .inl ((faceOf_eq G (d := e.val)).mp rfl)
  · exact .inr ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)

private theorem propagate_zip {V : Type} {P : V → Prop} {x : V} {l t : List V}
    (source : P x) (step : ∀ d ∈ (x::l).zip (l++t), P d.1 → P d.2) :
    ∀ y ∈ x::l, P y := by
  induction l generalizing x with
  | nil => simpa using source
  | cons a rest ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hy|hy
    · exact hy.symm ▸ source
    · have base := step (x,a) (by simp [List.zip]) source
      exact ih base (fun d mem => step d (zip_tail_mem mem x)) y hy

/-- A dual bond supported on a face boundary uses the entire boundary.
This is the local parity propagation along that actual facial cycle. -/
theorem bond_on_face_is_full {r : Face G} {s : Face G → Bool} {base : Edge G}
    (start : BondEdge s base) (rim : ∀ e, BondEdge s e → r ∈ sides e)
    {e : Edge G} (on : r ∈ sides e) : BondEdge s e := by
  classical
  let Hit (v : Fin n) := ∃ e : Edge G, BondEdge s e ∧ atVertex v e
  have rm : r.val ∈ G.faces := List.mem_toFinset.mp r.property
  have boundStep {x y : Fin n} (tx : Touch r.val x y) (hx : Hit x)
      {e : Edge G} (ex : atVertex x e) (ey : atVertex y e) : BondEdge s e := by
    obtain ⟨base,bc,bx⟩ := hx
    have bmem : base ∈ incidentBondEdges s x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,bc,bx⟩
    have many : 1 < (incidentBondEdges s x).card := by
      have pos := Finset.card_pos.mpr ⟨base,bmem⟩
      rcases even_boundary_degree s x with h|h <;> omega
    obtain ⟨a,ax,b,bx,ab⟩ := Finset.one_lt_card.mp many
    obtain ⟨z,w,zw,tz,tw⟩ := two_neighbors rm (touch_ends tx).1
    have options (j : Edge G) (jc : BondEdge s j) (jx : atVertex x j) :
        ∃ v, atVertex v j ∧ (v = z ∨ v = w) := by
      have side := touch_at_side (rim j jc)
      rcases jx with xS|xT
      · exact ⟨dst G j,.inr rfl,Disk.two_rim_options tz tw zw (xS ▸ side)⟩
      · exact ⟨src G j,.inl rfl,Disk.two_rim_options tz tw zw (xT ▸ side.symm)⟩
    obtain ⟨_,aC,aX⟩ := Finset.mem_filter.mp ax
    obtain ⟨_,bC,bX⟩ := Finset.mem_filter.mp bx
    obtain ⟨aV,aI,aW⟩ := options a aC aX
    obtain ⟨bV,bI,bW⟩ := options b bC bX
    have xz : x ≠ z := unequal G (dartOf G (touch_adj rm tz))
    have xw : x ≠ w := unequal G (dartOf G (touch_adj rm tw))
    have is : y = z ∨ y = w := Disk.two_rim_options tz tw zw tx
    rcases aW with rfl|rfl <;> rcases bW with rfl|rfl
    · exact (ab (primal_pair_unique xz aX aI bX bI)).elim
    · exact is.elim (fun yz => primal_pair_unique xz aX aI ex (yz ▸ ey) ▸ aC)
        (fun yw => primal_pair_unique xw bX bI ex (yw ▸ ey) ▸ bC)
    · exact is.elim (fun yz => primal_pair_unique xz bX bI ex (yz ▸ ey) ▸ bC)
        (fun yw => primal_pair_unique xw aX aI ex (yw ▸ ey) ▸ aC)
    · exact (ab (primal_pair_unique xw aX aI bX bI)).elim
  have extend {x y : Fin n} (xy : Touch r.val x y) (hx : Hit x) : Hit y := by
    let edge := undirected (dartOf G (touch_adj rm xy))
    have ends := dart_incident (dartOf G (touch_adj rm xy))
    exact ⟨edge,boundStep xy hx ends.1 ends.2,ends.2⟩
  have along {x y : Fin n} (hxy : (x,y) ∈ darts r.val) (start : Hit x) :
      ∀ v ∈ r.val, Hit v := by
    have many := (G.facial _ rm).2
    obtain ⟨tail,verts,walk⟩ := start_at_dart (by omega) hxy
    intro v hv
    apply propagate_zip (t := [x]) (l := y::tail) start _ v (verts.mem_iff.mpr hv)
    intro step mem hit
    apply extend (x := step.1) (y := step.2) _ hit
    exact Or.inl (walk.mem_iff.mp (by rw [endDarts]; exact mem))
  have whole : ∀ v ∈ r.val, Hit v := by
    rcases touch_at_side (rim base start) with a|a
    · exact along a ⟨base,start,.inl rfl⟩
    · exact along a ⟨base,start,.inr rfl⟩
  have h := whole _ (side_contains on).1
  exact boundStep (touch_at_side on) h (.inl rfl) (.inr rfl)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.bond_on_face_is_full
