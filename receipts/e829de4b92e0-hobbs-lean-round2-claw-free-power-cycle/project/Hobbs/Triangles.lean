
import Hobbs.Statement

/-! Section A. The vertices of the new graph are unordered triangles. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- A representation in which two orderings give the same triangle. -/
def Tri := {s : Finset V // s.card = 3 ∧ ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ≠ y → G.Adj x y}

noncomputable instance [Fintype V] : Fintype (Tri G) := by
  classical
  unfold Tri
  infer_instance

variable {G}
namespace Tri
instance : Membership V (Tri G) := ⟨fun T x => x ∈ T.val⟩
variable {T U W : Tri G} {x y z a b : V}

theorem card (T : Tri G) : T.val.card = 3 := T.property.1
theorem adj (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : G.Adj x y :=
  T.property.2 hx hy hne

theorem third (T : Tri G) (x y : V) : ∃ z ∈ T, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! h
  have sub : T.val ⊆ ({x, y} : Finset V) := by
    intro a ha
    by_cases e : a = x
    · simp [e]
    · simp [h a ha e]
  have c := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp [T.card] at c

theorem other (T : Tri G) (x : V) : ∃ y ∈ T, y ≠ x := by
  exact Finset.exists_mem_ne (by simp [T.card] : 1 < T.val.card) x

theorem mk_three (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    ∃ T : Tri G, x ∈ T ∧ y ∈ T ∧ z ∈ T := by
  classical
  have c : ({x, y, z} : Finset V).card = 3 := by
    simp [xy.ne, xz.ne, yz.ne]
  have e : ∀ ⦃a b : V⦄, a ∈ ({x, y, z} : Finset V) → b ∈ ({x, y, z} : Finset V) →
      a ≠ b → G.Adj a b := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) h
    all_goals first | exact (h rfl).elim | assumption | exact xy.symm | exact yz.symm | exact xz.symm
  refine ⟨⟨{x, y, z}, c, e⟩, ?_, ?_, ?_⟩
  all_goals change _ ∈ ({x, y, z} : Finset V); simp

theorem through [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, 3 ≤ G.degree v)
    (hf : ClawFree G) (x : V) : ∃ T : Tri G, x ∈ T := by
  have h : 2 < (G.neighborFinset x).card := hd x
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp h
  simp only [mem_neighborFinset] at ha hb hc
  rcases hf ha hb hc ab ac bc with e | e | e
  · obtain ⟨T, hx, _⟩ := mk_three ha hb e
    exact ⟨T, hx⟩
  · obtain ⟨T, hx, _⟩ := mk_three ha hc e
    exact ⟨T, hx⟩
  · obtain ⟨T, hx, _⟩ := mk_three hb hc e
    exact ⟨T, hx⟩

theorem nonempty [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hd : ∀ v, 3 ≤ G.degree v) (hf : ClawFree G) : Nonempty (Tri G) := by
  obtain ⟨T, _⟩ := through hd hf (Classical.arbitrary V)
  exact ⟨T⟩

/-- No vertex outside a triangle sees two of its corners. -/
theorem mem_of_adj (h4 : NoFour G) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : z ∈ T := by
  obtain ⟨w, hw, wx, wy⟩ := T.third x y
  rw [h4.unique hne xz yz (adj hx hw wx.symm) (adj hy hw wy.symm)]
  exact hw

theorem eq_of_pair (h4 : NoFour G) (tx : x ∈ T) (ty : y ∈ T)
    (ux : x ∈ U) (uy : y ∈ U) (hne : x ≠ y) : T = U := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (by simp [card])
  intro z tz
  by_cases ex : x = z
  · exact ex ▸ ux
  by_cases ey : y = z
  · exact ey ▸ uy
  exact mem_of_adj h4 ux uy hne (adj tx tz ex) (adj ty tz ey)

theorem outside [Fintype V] [DecidableRel G.Adj] (hd : ∀ v, 3 ≤ G.degree v)
    (tx : x ∈ T) : ∃ y, G.Adj x y ∧ y ∉ T := by
  classical
  by_contra! h
  have sub : G.neighborFinset x ⊆ T.val.erase x := by
    intro y hy
    have e := (G.mem_neighborFinset x y).mp hy
    exact Finset.mem_erase.mpr ⟨e.ne', h y e⟩
  have c := (hd x).trans (Finset.card_le_card sub)
  rw [Finset.card_erase_of_mem tx, T.card] at c
  exact (by decide : ¬3 ≤ 3 - 1) c

/-- Distinct neighbors outside a triangle through the center form one edge. -/
theorem outside_adj (hf : ClawFree G) (h4 : NoFour G) (tx : x ∈ T)
    (xy : G.Adj x y) (xz : G.Adj x z) (ny : y ∉ T) (nz : z ∉ T)
    (yz : y ≠ z) : G.Adj y z := by
  obtain ⟨a, ta, ax⟩ := T.other x
  rcases hf (adj tx ta ax.symm) xy xz (fun h => ny (h ▸ ta)) (fun h => nz (h ▸ ta)) yz
      with ay | az | e
  · exact (ny (mem_of_adj h4 tx ta ax.symm xy ay)).elim
  · exact (nz (mem_of_adj h4 tx ta ax.symm xz az)).elim
  · exact e

/-- A bare edge belongs to no triangle. -/
def Bare (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ z, G.Adj x z → ¬G.Adj y z

theorem Bare.symm (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun z yz xz => h.2 z xz yz⟩

theorem Bare.out (h : Bare G x y) (tx : x ∈ T) : y ∉ T := by
  intro ty
  obtain ⟨z, tz, zx, zy⟩ := T.third x y
  exact h.2 z (adj tx tz zx.symm) (adj ty tz zy.symm)

/-- A third neighbor is unique if the first extra edge is bare. -/
theorem Bare.only (h : Bare G x y) (hf : ClawFree G) (h4 : NoFour G)
    (tx : x ∈ T) (xz : G.Adj x z) (nz : z ∉ T) : y = z :=
  Classical.byContradiction fun ne => h.2 z xz (outside_adj hf h4 tx h.1 xz (h.out tx) nz ne)

/-- There is only one triangle through an endpoint of a bare edge. -/
theorem Bare.equal (h : Bare G x y) (hf : ClawFree G) (h4 : NoFour G)
    (tx : x ∈ T) (ux : x ∈ U) : T = U := by
  obtain ⟨z, uz, zx⟩ := U.other x
  by_cases tz : z ∈ T
  · exact eq_of_pair h4 tx tz ux uz zx.symm
  · exact (h.out ux ((h.only hf h4 tx (adj ux uz zx.symm) tz).symm ▸ uz)).elim

theorem other_triangle_unique (hf : ClawFree G) (h4 : NoFour G)
    (tx : x ∈ T) (ux : x ∈ U) (wx : x ∈ W) (tu : T ≠ U) (tw : T ≠ W) : U = W := by
  obtain ⟨a, ua, ax⟩ := U.other x
  obtain ⟨b, wb, bx⟩ := W.other x
  by_cases e : a = b
  · exact eq_of_pair h4 ux ua wx (e.symm ▸ wb) ax.symm
  have xa := adj ux ua ax.symm
  have xb := adj wx wb bx.symm
  have na : a ∉ T := fun ta => tu (eq_of_pair h4 tx ta ux ua ax.symm)
  have nb : b ∉ T := fun tb => tw (eq_of_pair h4 tx tb wx wb bx.symm)
  have ab := outside_adj hf h4 tx xa xb na nb e
  exact eq_of_pair h4 ux (mem_of_adj h4 ux ua ax.symm xb ab) wx wb bx.symm

end Tri
end Hobbs

