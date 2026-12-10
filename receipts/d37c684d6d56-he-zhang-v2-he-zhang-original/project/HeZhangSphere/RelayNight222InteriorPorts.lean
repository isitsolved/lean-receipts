import HeZhangSphere.RelayNight222InteriorRim

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private highShore_eq from HeZhangSphere.ParallelLevelCountsShort

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem relay_night_lost_gate_not_narrow {k : ℕ} {x : Fin n} {g : Face G}
    (white : P.part x = true) (lev : level P r x = k) (inc : x ∈ g.val)
    (ring : height P r (corner g) = 6*k) (reg : arity P r g = 1) :
    ∀ b, ¬HighWedge P r g b := by
  intro b wedge
  have mod := height_mod P r (center x)
  simp [phase,white] at mod
  unfold level at lev
  have high : height P r (corner g) < height P r (center x) := by omega
  have mem := (high_mem P r).mpr ⟨inc,white,high⟩
  rw [regular_high_wedge_no_high_white P r reg wedge] at mem
  exact List.not_mem_nil mem

/-- The three actual matching ports of the old upper threshold remain
on the strict nonroot side of the omitted relay. Those going through
a crossed ring corner have a unique upper neighbor and cannot go
through a narrow high wedge. -/
theorem GuardedRelayResidual.interior_nine_upper_matching
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v)) :
    let k := cut.bond.firstLayer
    let M := cut.bond.matching
    let s := cut.bond.shore
    let R (x : Fin n) := decide (k+1 ≤ level P r x)
    (matchingPorts R M).card = 3 ∧
    ∀ x ∈ matchingPorts R M, P.part x = false ∧ k+1 = level P r x ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict s (!s r) (M.mate x) ∧
      (M.mate x ∈ fullEars P r (k+1) ∨
        ∃ g : Face G, M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
          s g = !s r ∧ (∀ b, ¬HighWedge P r g b) ∧
          (∀ z ∈ G.neighbors (M.mate x), k < level P r z → z = x) ∧
          (∀ q : Face G, M.mate x ∈ q.val → height P r (corner q) = 6*k → q = g)) := by
  classical
  dsimp only
  let k := cut.bond.firstLayer
  let M := cut.bond.matching
  let s := cut.bond.shore
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  let S (g : Face G) := decide (6*(k+1) ≤ height P r (corner g))
  have early : k < min (level P r u) (level P r v) := by omega
  obtain ⟨_,above,pure⟩ := (cut.lowerShore early).resolve_right (fun ⟨eq,_⟩ => by omega)
  obtain ⟨nine,_,_,_⟩ := lower_relay_interior_nine_residual P r part ac bc cc qa qb qc ra sq none
    sep noThree diff pb tc first second cut.bond interior above pure
  have mask : highShore P r S k = R := by
    simpa only [Nat.add_sub_cancel] using highShore_eq P r (h := k+1) (by omega)
  have old : BoundaryAt S (level P r) k := by
    simpa only [Nat.add_sub_cancel] using full_level_boundary P r (k+1) (by omega)
  have gate {a b : Fin n} (adj : b ∈ G.neighbors a) (ha : R a = true) (hb : R b = false) :=
    Branch411.old_high_gate P r old adj (mask.symm ▸ ha) (mask.symm ▸ hb)
  have black (d : Dart G) (hd : d ∈ crossings (G := G) R) : P.part d.val.1 = false := by
    obtain ⟨ha,hb⟩ := mem_crossings.mp hd
    exact (gate (adjacent G d) ha hb).1
  refine ⟨monochrome_nine_matching_ports P M R nine black,?_⟩
  intro x hx
  let y := M.mate x
  have adj : x ∈ G.neighbors y := by simpa [y,M.invol] using M.adjacent y
  obtain ⟨ins,out⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
  change (!R y) = true at out
  have out' : R y = false := by cases hy : R y <;> simp [hy] at out ⊢
  obtain ⟨xb,yw,xl,yl⟩ := gate (M.adjacent x) ins out'
  change P.part y = true at yw
  change level P r y = k at yl
  have hi : k+1 ≤ level P r x := of_decide_eq_true ins
  have strictX : Strict s (!s r) x := by
    intro q xq
    exact above q (by have := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) xq; omega)
  have strictY : Strict s (!s r) y := cut.bond.paired _ _ strictX
  refine ⟨xb,xl.symm,yw,yl,strictY,?_⟩
  by_cases hit : ∃ g : Face G, y ∈ g.val ∧ height P r (corner g) = 6*k
  · obtain ⟨g,yg,gh⟩ := hit
    have reg : arity P r g = 1 := by
      have cap : arity P r g < 2 := by
        by_contra! tooMany
        have bad : g ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
        simp [none] at bad
      have nonRoot : g ≠ r := by
        intro eq
        rw [eq,root_height] at gh
        obtain ⟨e,_,_,selected,layer,_⟩ := cut.bond.firstCrossings true
        unfold oldEdgeLayer at layer
        change level P r (src G e) ≠ level P r (dst G e) at selected
        omega
      have positive : arity P r g ≠ 0 := by
        intro zero
        have eq := zero_arity_centers P r nonRoot zero _ yg
        have mod := height_mod P r (center y)
        simp [phase,yw] at mod
        unfold level at yl
        omega
      omega
    have localGate := lower_relay_lost_gate_unique P r adj hi yg gh
    exact .inr ⟨g,yg,gh,strictY g yg,relay_night_lost_gate_not_narrow P r yw yl yg gh reg,
      localGate.1,localGate.2.1⟩
  · left
    have yh : height P r (center y) = 6*k+4 := by
      have mod := height_mod P r (center y)
      simp [phase,yw] at mod
      unfold level at yl
      omega
    change y ∈ fullEars P r (k+1)
    refine (mem_fullEars P r).mpr ⟨yw,by omega,?_⟩
    intro g yg
    have radius := height_of_radius P r yg
    have mod := height_mod P r (corner g)
    have ne : height P r (corner g) ≠ 6*k := fun eq => hit ⟨g,yg,eq⟩
    simp [phase,yw,yh] at radius
    simp [phase] at mod
    omega

#print axioms GuardedRelayResidual.interior_nine_upper_matching

end HeZhang.FacialMap.Sphere.Branch222
