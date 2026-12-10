import HeZhangSphere.Branch222Common
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

theorem neighbor_on_corner {b : Fin n} (L : Link (G := G) b) (k a : Fin 3) :
    L.nbr a ∈ (L.face k).val ↔ k ≠ a := by
  refine ⟨fun on eq => ?_,fun ne => (touch_ends ((L.touches k a).mpr ne)).2⟩
  subst k
  have eq : b = L.nbr a := by
    apply starFaces_unique
    intro g hg
    obtain ⟨l,rfl⟩ := L.corners g (Finset.mem_filter.mp hg).2
    apply Finset.mem_filter.mpr
    by_cases e : l = a
    · exact ⟨by simp,e ▸ on⟩
    exact ⟨by simp,(touch_ends ((L.touches l a).mpr e)).2⟩
  exact (G.simple b).2 (by have adj := L.adjacent a; rwa [←eq] at adj)

theorem tip_color {b : Fin n} (L : Link (G := G) b) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {g : Face G} {a : Fin 3}
    (on : L.nbr a ∈ g.val) (off : b ∉ g.val) : c g = c (L.face a) := by
  obtain ⟨k,l,kl,ak,al⟩ := (by decide : ∀ a : Fin 3, ∃ k l, k ≠ l ∧ a ≠ k ∧ a ≠ l) a
  have diff {v : Fin n} {q s : Face G} (qv : v ∈ q.val) (sv : v ∈ s.val) (ne : q ≠ s) :
      c q ≠ c s := fun h => ne (around_distinct G c proper qv sv h)
  have atTip (j) (ne : a ≠ j) : c g ≠ c (L.face j) :=
    diff on ((neighbor_on_corner L j a).mpr ne.symm) (fun e => off (e ▸ L.incident j))
  have atCenter {i j : Fin 3} (ne : i ≠ j) := diff (L.incident i) (L.incident j) (fun e => ne (L.faces e))
  exact (by decide : ∀ s t p q : ZMod 3, s ≠ p → s ≠ q → t ≠ p → t ≠ q → p ≠ q → s = t)
    _ _ _ _ (atTip k ak) (atTip l al) (atCenter ak) (atCenter al) (atCenter kl)

variable (P : Bipartition G) (r : Face G)

theorem third_base_levels {b : Fin n} (L : Link (G := G) b) (k : Fin 3)
    (h : Branch330.Third P r (L.face k) b) :
    level P r b = height P r (corner (L.face k))/6 ∧
    level P r (L.nbr k)+1 = level P r b := by
  obtain ⟨a,d,ad,ka,kd⟩ := (by decide : ∀ k : Fin 3, ∃ a d, a ≠ d ∧ k ≠ a ∧ k ≠ d) k
  have white (i) : P.part (L.nbr i) = true := by simp [P.cross _ _ (L.adjacent i),h.black]
  have rise (i) (ne : k ≠ i) := h.rise (L.nbr i) ((L.touches _ _).mpr ne)
  have bh := white_high_black_high P r (L.adjacent a) h.black (rise a ka) h.incident ((neighbor_on_corner L k a).mpr ka)
  have rad := height_of_radius P r h.incident
  have md := height_mod P r (corner (L.face k))
  simp [phase,h.black] at rad md
  obtain ⟨c,proper⟩ := face_three_color G
  have rootCol := two_high_color P r c proper ((neighbor_on_corner L k a).mpr ka)
    ((neighbor_on_corner L k d).mpr kd) (fun eq => ad (L.nbrs eq)) (white a) (white d) (rise a ka) (rise d kd)
  have low : ¬height P r (corner (L.face k)) < height P r (center (L.nbr k)) := by
    intro high
    have same := h.flat (L.face a) (L.incident _)
    have other := two_high_color P r c proper ((neighbor_on_corner L a k).mpr ka.symm)
      ((neighbor_on_corner L a d).mpr ad) (fun eq => kd (L.nbrs eq)) (white k) (white d) (same ▸ high) (same ▸ rise d kd)
    exact ka (L.faces (around_distinct G c proper (L.incident k) (L.incident a) (rootCol.trans other.symm)))
  have gap := centroid_gap r (L.adjacent k) h.black
  unfold level; omega

theorem third_splice_incidence {b : Fin n} (L : Link (G := G) b) {k a d : Fin 3}
    (ka : k ≠ a) (kd : k ≠ d) (ad : a ≠ d) {i j : Face G}
    (xi : L.nbr a ∈ i.val) (bi : b ∉ i.val) (yj : L.nbr d ∈ j.val) (bj : b ∉ j.val) (g : Face G) :
    (if L.nbr a ∈ g.val then (1:ℚ) else 0) + (if L.nbr d ∈ g.val then 1 else 0) -
      (if b ∈ g.val then 1 else 0) =
    (if g = L.face k then 1 else 0) + (if g = i then 1 else 0) + (if g = j then 1 else 0) := by
  classical
  by_cases bg : b ∈ g.val
  · obtain ⟨l,rfl⟩ := L.corners g bg
    have li : L.face l ≠ i := fun e => bi (e ▸ bg)
    have lj : L.face l ≠ j := fun e => bj (e ▸ bg)
    rw [if_neg li,if_neg lj,if_pos bg]
    simp only [neighbor_on_corner,L.faces.eq_iff]
    have : l = k ∨ l = a ∨ l = d := by omega
    rcases this with e|e|e <;> subst l <;> simp [ka,kd,ad,Ne.symm ka,Ne.symm kd,Ne.symm ad]
  · have gk : g ≠ L.face k := fun e => bg (e ▸ L.incident k)
    have occurs {l : Fin 3} {t : Face G} (ltip : L.nbr l ∈ t.val) (bt : b ∉ t.val) :
        L.nbr l ∈ g.val ↔ g = t :=
      ⟨fun hg => Classical.byContradiction (fun ne => bg
          (other_corners_shared (G.symmetric _ _ (L.adjacent l)) ltip bt hg ne)),fun e => e ▸ ltip⟩
    simp [bg,gk,occurs xi bi,occurs yj bj]

#print axioms third_base_levels
#print axioms third_splice_incidence
end HeZhang.FacialMap.Sphere.Branch222
