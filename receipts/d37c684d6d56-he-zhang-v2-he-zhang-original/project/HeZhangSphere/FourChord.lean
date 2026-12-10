import HeZhangSphere.FourCircuit
import HeZhangSphere.SeparatingTriangle

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n}

theorem adjacent_of_pair {e : Edge G} {a b : Face G} (ne : a ≠ b) (h : sides e = {a,b}) :
    Adjacent a b := by
  have ha : a ∈ sides e := by simp [h]
  have hb : b ∈ sides e := by simp [h]
  rcases Finset.mem_insert.mp ha with a₁|a₂ <;> rcases Finset.mem_insert.mp hb with b₁|b₂
  · exact False.elim (ne (a₁.trans b₁.symm))
  · exact ⟨e.val,a₁.symm,(Finset.mem_singleton.mp b₂).symm⟩
  · exact adjacent_symm ⟨e.val,b₁.symm,(Finset.mem_singleton.mp a₂).symm⟩
  · exact False.elim (ne ((Finset.mem_singleton.mp a₂).trans (Finset.mem_singleton.mp b₂).symm))

private theorem incident_options {x : Fin n} {e f g : Edge G}
    (xe : atVertex x e) (xf : atVertex x f) (xg : atVertex x g)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    ∀ d : Edge G, atVertex x d → d = e ∨ d = f ∨ d = g := by
  classical
  let set := Finset.univ.filter (atVertex (G := G) x)
  have sub : ({e,f,g} : Finset (Edge G)) ⊆ set := by
    intro d hd
    rcases (show d = e ∨ d = f ∨ d = g by simpa using hd) with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xe⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xg⟩
  have same := Finset.eq_of_subset_of_card_le sub (by
    change (Finset.univ.filter (atVertex (G := G) x)).card ≤ _
    rw [incident_card]
    simp [ef,eg,fg])
  intro d hd
  have hit : d ∈ set := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  simpa using (same.symm ▸ hit : d ∈ ({e,f,g} : Finset (Edge G)))

/-- A diagonal of the dual rim either exposes a nontrivial primal
three-edge cut, or cuts off a shore with just two primal vertices. -/
theorem chord_four {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    {a b c d : Face G} {e f g h : Edge G}
    (distinct : [a,b,c,d].Nodup) (EG : gateEdges G R = {e,f,g,h})
    (es : sides e = {a,b}) (fs : sides f = {b,c}) (gs : sides g = {c,d})
    (hs : sides h = {d,a}) (chord : Adjacent a c) :
    (vertices R).card ≤ 2 ∨ (vertices (fun v => !R v)).card ≤ 2 ∨
      ∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
        largeShore S ∧ largeShore (fun v => !S v) := by
  classical
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,or_false,not_false_eq_true,and_true] at distinct
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := distinct
  have ab' := adjacent_of_pair ab es
  have bc' := adjacent_of_pair bc fs
  have cd' := adjacent_of_pair cd gs
  have da' := adjacent_of_pair (Ne.symm ad) hs
  by_cases tri : ∃ x, x ∈ a.val ∧ x ∈ b.val ∧ x ∈ c.val
  swap
  · exact Or.inr (Or.inr (three_cut_of_nonfacial_triangle ab' bc' (adjacent_symm chord) ab bc (Ne.symm ac) tri))
  by_cases tri' : ∃ y, y ∈ a.val ∧ y ∈ c.val ∧ y ∈ d.val
  swap
  · exact Or.inr (Or.inr (three_cut_of_nonfacial_triangle chord cd' da' ac cd (Ne.symm ad) tri'))
  obtain ⟨x,xa,xb,xc⟩ := tri
  obtain ⟨y,ya,yc,yd⟩ := tri'
  have xy : x ≠ y := fun z => (Fold.triangle_faces xa xb xc ab ac bc (z ▸ yd)).elim (Ne.symm ad)
    (fun h => h.elim (Ne.symm bd) (Ne.symm cd))
  obtain ⟨t,j⟩ := join_of_adj chord
  have ts := joins_sides j
  have tx := shared_vertex_ends ac ts xa xc
  have ty := shared_vertex_ends ac ts ya yc
  have extents {u : Fin n} (hit : atVertex u t) : u = x ∨ u = y := by
    rcases tx with sx|dx <;> rcases ty with sy|dy <;> rcases hit with su|du
    · exact Or.inl (su.symm.trans sx)
    · exact False.elim (xy (sx.symm.trans sy))
    · exact Or.inl (su.symm.trans sx)
    · exact Or.inr (du.symm.trans dy)
    · exact Or.inr (su.symm.trans sy)
    · exact Or.inl (du.symm.trans dx)
    · exact False.elim (xy (dx.symm.trans dy))
    · exact Or.inr (du.symm.trans dy)
  have unique {z w : Edge G} {u v : Face G} (zs : sides z = {a,c}) (ws : sides w = {u,v})
      (m : u ≠ a ∧ u ≠ c) : z ≠ w := fun eq => by
    have hit : u ∈ sides z := eq.symm ▸ (by simp [ws] : u ∈ sides w)
    simp [zs,m.1,m.2] at hit
  have tf : t ≠ f := unique ts fs ⟨(Ne.symm ab),bc⟩
  have tg : t ≠ g := unique ts (gs.trans (Finset.pair_comm ..)) ⟨(Ne.symm ad),(Ne.symm cd)⟩
  have th : t ≠ h := unique ts hs ⟨(Ne.symm ad),(Ne.symm cd)⟩
  have te : t ≠ e := unique ts (es.trans (Finset.pair_comm ..)) ⟨(Ne.symm ab),bc⟩
  have ng : t ∉ gateEdges G R := by simp [EG,te,tf,tg,th]
  have ef : e ≠ f := fun eq => by
    have p : a ∈ sides f := eq ▸ (by simp [es] : a ∈ sides e)
    simp [fs,ab,ac] at p
  have gh : g ≠ h := fun eq => by
    have p : c ∈ sides h := eq ▸ (by simp [gs] : c ∈ sides g)
    simp [hs,cd,(Ne.symm ac)] at p
  have near {u v} (uv : v ∈ G.neighbors u) (same : R v = R u) (p : u = x ∨ u = y) :
      v = x ∨ v = y := by
    let D := dartOf G uv
    let E := undirected D
    have notGate : E ∉ gateEdges G R := by
      intro h
      have ne := (gateEdges_iff E).1 h
      dsimp only [E,undirected,src,dst] at ne
      split at ne
      · exact ne same.symm
      · exact ne same
    have active : atVertex u E := (dart_incident D).1
    have opp : atVertex v E := (dart_incident D).2
    rcases p with rfl|rfl
    · rcases incident_options (shared_vertex_ends ab es xa xb)
        (shared_vertex_ends bc fs xb xc) tx ef te.symm tf.symm E active with rfl|rfl|rfl
      · exact False.elim (notGate (by simp [EG]))
      · exact False.elim (notGate (by simp [EG]))
      · exact extents opp
    · rcases incident_options (shared_vertex_ends cd gs yc yd)
        (shared_vertex_ends (Ne.symm ad) hs yd ya) ty gh tg.symm th.symm E active with rfl|rfl|rfl
      · exact False.elim (notGate (by simp [EG]))
      · exact False.elim (notGate (by simp [EG]))
      · exact extents opp
  have finite (S : Fin n → Bool) (conn : (shoreGraph G S).Preconnected) (sx : S x = true)
      (shore : ∀ u v, S u = true → S v = true → R v = R u) : (vertices S).card ≤ 2 := by
    have path {u v : ↥{z | S z = true}} (w : (shoreGraph G S).Walk u v) :
        u.val = x ∨ u.val = y → v.val = x ∨ v.val = y := by
      induction w with
      | nil => exact id
      | @cons u j v a w ih => exact fun ok => ih (near a (shore _ _ u.property j.property) ok)
    have sub : vertices S ⊆ {x,y} := by
      intro v hv
      obtain ⟨w⟩ := conn ⟨x,sx⟩ ⟨v,(Finset.mem_filter.mp hv).2⟩
      exact Finset.mem_insert.mpr ((path w (Or.inl rfl)).imp_right Finset.mem_singleton.mpr)
    exact (Finset.card_le_card sub).trans (by simp [xy])
  cases pos : R x
  · right; left
    exact finite (fun v => !R v) (connected_of_five _ (by rw [reverse_boundary,four]; decide))
      (by simp [pos]) (fun u v a b => by simpa using congrArg Bool.not (b.trans a.symm))
  · exact Or.inl (finite R (connected_of_five _ (by omega)) pos (fun _ _ a b => b.trans a.symm))

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.chord_four
