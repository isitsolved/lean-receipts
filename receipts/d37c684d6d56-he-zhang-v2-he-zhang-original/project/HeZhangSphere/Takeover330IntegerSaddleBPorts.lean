import HeZhangSphere.Takeover330IntegerSaddleMatching
import HeZhangSphere.Branch330IntegerLowCharge
import HeZhangSphere.ParallelSharedNineMatching

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Branch222 Seam
open scoped Classical
open private no_three_of_330 from HeZhangSphere.Branch330MainPathFullLevel
open private height_level_high_iff stable_component_rim from HeZhangSphere.Branch330IntegerLowCharge

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

set_option maxHeartbeats 700000 in
/-- In a nonterminal saddle cut, the strict upper B component uses at
least two matched gates. Their mates are distinct strict white vertices
at the saddle level and belong to the old B component. -/
theorem PureIntegerCapped.saddle_nonterminal_B_white_mates
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    {i : Fin (d.top+1)} (atSaddle : 6*(i.val+1) = height P r (corner t))
    (nonterminal : i.val < d.top)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    2 ≤ (Finset.univ.filter (fun v : Fin n =>
      Strict s true v ∧ P.part v = true ∧ level P r v = i.val+1 ∧
      Via (fun z => height P r (corner t) < height P r z) (center v) (corner d.peaks.bPeak))).card := by
  classical
  let h := i.val+1
  let D (z : Site G) := height P r (corner t) < height P r z
  have bHigh : 6*(h+1) < height P r (corner d.peaks.bPeak) := by
    rw [d.peak_height]
    unfold h
    omega
  obtain ⟨a,aB⟩ := List.exists_mem_of_length_pos (l := d.peaks.bPeak.val) (by
    have len := (G.facial _ (List.mem_toFinset.mp d.peaks.bPeak.property)).2
    omega)
  let R := highComponent P r (h+1) a
  have aHi : D (center a) := by
    change height P r (corner t) < _
    rw [←atSaddle]
    exact (height_level_high_iff P r h a).mpr (by
      have := stable_component_rim P r bHigh aB
      unfold h at *
      omega)
  have toB {v : Fin n} (on : R v = true) : Via D (center v) (corner d.peaks.bPeak) := by
    obtain ⟨hi,walk⟩ := (highComponent_iff P r).mp on
    have dHigh {x : Fin n} (hx : h+1 ≤ level P r x) : D (center x) := by
      change height P r (corner t) < _
      rw [←atSaddle]
      exact (height_level_high_iff P r h x).mpr (by omega)
    have lift {u : Fin n} (path : PrimalPath (G := G) (fun v => h+1 ≤ level P r v) a u) :
        Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) (center a) (center u) := by
      induction path with
      | refl => exact .refl
      | tail _ e ih => exact ih.tail ⟨Spoke.across e.1,dHigh e.2.1,dHigh e.2.2⟩
    have back := via_symm (show Via D (center a) (center v) from ⟨aHi,lift walk⟩)
    exact ⟨dHigh hi,back.2.tail ⟨Spoke.back aB,aHi,d.peaks.bAbove⟩⟩
  have keep := (p.saddle_missed_shores part ac bc cc qa qb qc ra sq saddle none
    closed ct cf atSaddle outT outH).2
  have pure {v : Fin n} (on : R v = true) : Strict s true v := by
    intro g vg
    have hi := ((highComponent_iff P r).mp on).1
    have rad := height_of_radius P r vg
    have gmod := height_mod P r (corner g)
    simp [phase] at gmod
    have gh : D (corner g) := by
      unfold D level at *
      cases color : P.part v <;> simp [phase,color] at rad <;> omega
    have path := toB on
    exact keep g ⟨gh,(Relation.ReflTransGen.single ⟨Spoke.out vg,gh,path.1⟩).trans path.2⟩
  have gate {v w : Fin n} (adj : w ∈ G.neighbors v) (on : R v = true) (off : R w = false) :
      P.part v = false ∧ P.part w = true ∧ level P r w = h := by
    have hi := ((highComponent_iff P r).mp on).1
    have low : level P r w < h+1 := by
      exact Nat.lt_of_not_ge (fun ge =>
        Bool.false_ne_true (off.symm.trans (highComponent_of_step P r on adj ge)))
    cases vColor : P.part v
    · have step := level_step r adj vColor
      have white : P.part w = true := by simp [P.cross _ _ adj,vColor]
      exact ⟨rfl,white,by rcases step with eq|eq <;> omega⟩
    · have black : P.part w = false := by simp [P.cross _ _ adj,vColor]
      have step := level_step r (G.symmetric _ _ adj) black
      rcases step with eq|eq <;> omega
  have count := Disk.monochrome_matching_ports P M R (b := false) (fun e hit => by
    obtain ⟨on,off⟩ := mem_crossings.mp hit
    exact (gate (adjacent G e) on off).1)
  have wide := high_component_width_ge_six P r (by omega : 0 < h+1) bHigh aB
    (no_three_of_330 part ac bc cc qa qb qc)
  have many : 2 ≤ (matchingPorts R M).card := by change 6 ≤ boundaryLength (G := G) R at wide; omega
  let mate : Fin n ↪ Fin n :=
    ⟨M.mate,fun x y eq => by simpa only [M.invol] using congrArg M.mate eq⟩
  apply many.trans
  rw [← Finset.card_map mate]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
  have off' : R (M.mate x) = false := by simpa using off
  obtain ⟨_,white,lev⟩ := gate (M.adjacent x) on off'
  have mateHi : D (center (M.mate x)) := by
    change height P r (corner t) < _
    rw [←atSaddle]
    exact (height_level_high_iff P r h _).mpr lev.ge
  have path := toB on
  have mateB : Via D (center (M.mate x)) (corner d.peaks.bPeak) :=
    ⟨mateHi,(Relation.ReflTransGen.single
      ⟨Spoke.across (G.symmetric _ _ (M.adjacent x)),mateHi,path.1⟩).trans path.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,paired x (pure on),white,lev,mateB⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.saddle_nonterminal_B_white_mates
