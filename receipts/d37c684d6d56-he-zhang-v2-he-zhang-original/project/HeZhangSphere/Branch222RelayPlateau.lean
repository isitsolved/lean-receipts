import HeZhangSphere.Branch222RelayLowerEars
import HeZhangSphere.ParallelSharedNineMatching

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam
open scoped Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 700000 in
/-- At an interior lower relay omission the strict white vertices of
the crossed old level are exactly the mates of its strict black
vertices and of the matching ports in the whole next old disk. -/
theorem lower_relay_exact_plateau_matching
    {s : Face G → Bool} {k : ℕ}
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x)) :
    let R (x : Fin n) := decide (k < level P r x)
    let W := plateauWhites P (level P r) s (!s r) k
    let B := Finset.univ.filter (fun x : Fin n =>
      P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x)
    let T := matchingPorts R M
    (∀ x : Fin n, x ∈ W ↔ M.mate x ∈ B ∨ M.mate x ∈ T) ∧
    3*W.card = 3*B.card + boundaryLength (G := G) R := by
  classical
  let R (x : Fin n) := decide (k < level P r x)
  let W := plateauWhites P (level P r) s (!s r) k
  let B := Finset.univ.filter (fun x : Fin n =>
    P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x)
  let T := matchingPorts R M
  change (∀ x : Fin n, x ∈ W ↔ M.mate x ∈ B ∨ M.mate x ∈ T) ∧ _
  have pureHigh {x : Fin n} (hi : k < level P r x) : Strict s (!s r) x := by
    intro q xq
    apply above
    have rad := height_of_radius P r xq
    have qm := height_mod P r (corner q)
    simp only [phase] at qm
    unfold level at hi
    cases col : P.part x <;> simp [phase,col] at rad <;> omega
  have gate {x y : Fin n} (xy : y ∈ G.neighbors x)
      (hi : R x = true) (lo : R y = false) :
      P.part x = false ∧ P.part y = true ∧ level P r x = k+1 ∧ level P r y = k := by
    have hx : k < level P r x := of_decide_eq_true hi
    have hy : level P r y ≤ k := by simpa [R] using lo
    cases xb : P.part x
    · have yw : P.part y = true := by simp [P.cross _ _ xy,xb]
      rcases level_step r xy xb with eq|eq <;> exact ⟨rfl,yw,by omega,by omega⟩
    · have yb : P.part y = false := by simp [P.cross _ _ xy,xb]
      rcases level_step r (G.symmetric _ _ xy) yb with eq|eq <;> omega
  have memW (x : Fin n) : x ∈ W ↔ P.part x = true ∧ level P r x = k ∧ Strict s (!s r) x := by
    simp [W,plateauWhites]
  have memB (x : Fin n) : x ∈ B ↔ P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x := by
    simp [B]
  have memT (x : Fin n) : x ∈ T ↔ R x = true ∧ R (M.mate x) = false := by
    simp [T,matchingPorts,Bool.and_eq_true]
  have equiv (x : Fin n) : x ∈ W ↔ M.mate x ∈ B ∨ M.mate x ∈ T := by
    constructor
    · intro xm
      obtain ⟨color,atK,pure⟩ := (memW x).mp xm
      have black : P.part (M.mate x) = false := by simp [P.cross _ _ (M.adjacent x),color]
      have closed := paired x pure
      have ge := pureLevel _ closed
      rcases eq_or_lt_of_le ge with same|higher
      · exact .inl ((memB _).mpr ⟨black,same.symm,closed⟩)
      · exact .inr ((memT _).mpr ⟨decide_eq_true higher,by simp [R,M.invol,atK]⟩)
    · rintro (b|t)
      · obtain ⟨black,atK,pure⟩ := (memB _).mp b
        have white : P.part x = true := by simpa only [M.invol,black,Bool.not_false] using
          (P.cross _ _ (M.adjacent (M.mate x)))
        have closed : Strict s (!s r) x := by simpa only [M.invol] using paired _ pure
        have ge := pureLevel _ closed
        have step := level_step r (M.adjacent (M.mate x)) black
        rw [M.invol,atK] at step
        have eq : level P r x = k := by omega
        exact (memW _).mpr ⟨white,eq,closed⟩
      · obtain ⟨hi,lo⟩ := (memT _).mp t
        obtain ⟨_,white,_,atK⟩ := gate (M.adjacent (M.mate x)) hi lo
        have pure := paired _ (pureHigh (of_decide_eq_true hi))
        rw [M.invol] at pure white atK
        exact (memW _).mpr ⟨white,atK,pure⟩
  refine ⟨equiv,?_⟩
  have separate : Disjoint B T := by
    refine Finset.disjoint_left.mpr (fun x xb xt => ?_)
    have atK := ((memB _).mp xb).2.1
    have high : k < level P r x := of_decide_eq_true ((memT _).mp xt).1
    omega
  let E : Fin n ↪ Fin n := ⟨M.mate,fun x y eq => by simpa only [M.invol] using congrArg M.mate eq⟩
  have eq : W = (B ∪ T).map E := by
    ext x
    constructor
    · intro w
      exact Finset.mem_map.mpr ⟨M.mate x,Finset.mem_union.mpr ((equiv x).mp w),M.invol x⟩
    · intro on
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp on
      apply (equiv (M.mate y)).mpr
      simpa only [E,Function.Embedding.coeFn_mk,M.invol] using Finset.mem_union.mp hy
  have card : W.card = B.card+T.card := by
    rw [eq,Finset.card_map,Finset.card_union_of_disjoint separate]
  have colors (d : Dart G) (cross : d ∈ crossings (G := G) R) : P.part d.val.1 = false := by
    obtain ⟨hi,lo⟩ := mem_crossings.mp cross
    exact (gate (adjacent G d) hi lo).1
  have width := Disk.monochrome_matching_ports P M R colors
  change 3 * T.card = boundaryLength (G := G) R at width
  change 3 * W.card = 3 * B.card + boundaryLength (G := G) R
  omega

#print axioms lower_relay_exact_plateau_matching
end HeZhang.FacialMap.Sphere.Branch222
