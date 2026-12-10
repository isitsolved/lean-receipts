import HeZhangSphere.Takeover222RelayNine
import HeZhangSphere.Takeover222RelayBuild
import HeZhangSphere.TriangleSupport

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open Classical

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Match the two threshold port constraints to the guarded candidate
used by the quota assembly. -/
theorem GuardedRelayResidual.interior_two_threshold_ports
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬ Disk.AdjacentSquares G)
    (noThree : ¬ ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (diff : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (interior : cut.bond.firstLayer+1 < min (level P r u) (level P r v)) :
    let k := cut.bond.firstLayer
    let M := cut.bond.matching
    let R := highShore P r (fun g : Face G => decide (6*k ≤ height P r (corner g))) (k-1)
    ((matchingPorts R M).filter (fun x => x ∉ flatBlackTriangles P r k)).card = 1 ∧
    ∃ x : Fin n, ∃ g : Face G, k < level P r x ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict cut.bond.shore (!cut.bond.shore r) (M.mate x) ∧
      M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
      (∀ z ∈ G.neighbors (M.mate x), k < level P r z → z = x) ∧
      (∀ q : Face G, M.mate x ∈ q.val → height P r (corner q) = 6*k → q = g) := by
  obtain ⟨_,above,pure⟩ := (cut.lowerShore (by omega)).resolve_right (fun ⟨eq,_⟩ => by omega)
  exact lower_relay_interior_two_threshold_ports P r part ac bc cc qa qb qc ra sq none
    sep noThree diff pb tc first second cut.loads cut.bond interior cut.lowerUnique above pure

/-- Above a guarded spanning cut with a uniform upper shore, every
matching port across the full upper threshold uses a strict white
vertex of the saddle ring. -/
theorem GuardedRelayResidual.spanning_upper_ring_mates
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (diff : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v))
    (above : ∀ g : Face G, 6*min (level P r u) (level P r v) < height P r (corner g) →
      cut.bond.shore g = !cut.bond.shore r) :
    let k := min (level P r u) (level P r v)
    let R (x : Fin n) := decide (k+1 ≤ level P r x)
    let M := cut.bond.matching
    3 * (matchingPorts R M).card = boundaryLength (G := G) R ∧
    ∀ x ∈ matchingPorts R M, P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict cut.bond.shore (!cut.bond.shore r) (M.mate x) ∧
      ∃ g : Face G, M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
        cut.bond.shore g = !cut.bond.shore r := by
  classical
  dsimp only
  let k := min (level P r u) (level P r v)
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  let M := cut.bond.matching
  obtain ⟨_,d,_,f,_,du,fv,_,_,_,pair⟩ := cut.spanningPair next hit
  obtain ⟨_,dOld,dLayer⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨_,fOld,fLayer⟩ := (pair f).mpr (.inr rfl)
  obtain ⟨q,one,qh⟩ := mixed_centered_old_third P r first.port du dOld
  obtain ⟨z,two,zh⟩ := mixed_centered_old_third P r second.port fv fOld
  rw [dLayer] at qh
  rw [fLayer] at zh
  have gate {x y : Fin n} (adj : y ∈ G.neighbors x) (hi : R x = true) (lo : R y = false) :
      P.part x = false ∧ P.part y = true ∧ level P r y = k := by
    have hx : k+1 ≤ level P r x := of_decide_eq_true hi
    have hy : level P r y ≤ k := by
      have lt : level P r y < k+1 := by simpa [R] using lo
      omega
    cases xb : P.part x
    · have yw : P.part y = true := by simp [P.cross _ _ adj,xb]
      have step := level_step r adj xb
      exact ⟨rfl,yw,by omega⟩
    · have yb : P.part y = false := by simp [P.cross _ _ adj,xb]
      have step := level_step r (G.symmetric _ _ adj) yb
      omega
  have color (e : Dart G) (he : e ∈ crossings (G := G) R) : P.part e.val.1 = false :=
    (gate (adjacent G e) (mem_crossings.mp he).1 (mem_crossings.mp he).2).1
  refine ⟨Disk.monochrome_matching_ports P M R color,?_⟩
  intro x xp
  obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp xp).2
  change R x = true at hi
  have hx : k+1 ≤ level P r x := of_decide_eq_true hi
  change (!R (M.mate x)) = true at lo
  have lo' : R (M.mate x) = false := by
    cases hm : R (M.mate x) <;> simp [hm] at lo ⊢
  obtain ⟨black,white,lev⟩ := gate (M.adjacent x) hi lo'
  have strict : Strict cut.bond.shore (!cut.bond.shore r) x := by
    intro g xg
    apply above
    have rad := height_of_radius P r xg
    simp [phase,black] at rad
    unfold level at hx
    change 6*k < height P r (corner g)
    omega
  have mate := cut.bond.paired _ _ strict
  obtain ⟨g,yg,gh⟩ := relay_center_pair_white_on_first_ring P r diff sq one two qh zh white lev
  exact ⟨white,lev,mate,g,yg,gh,mate g yg⟩

/-- A spanning cut whose faces strictly above the saddle ring all
lie opposite the root must supply a strict matched white on that ring.
Its higher neighbor and its corner on the ring are each unique. -/
theorem GuardedRelayResidual.spanning_exists_upper_ring_gate
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (diff : u ≠ v) (sq : r.val.length = 4)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (next : cut.bond.firstLayer+1 = min (level P r u) (level P r v))
    (hit : ∃ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = min (level P r u) (level P r v))
    (above : ∀ g : Face G, 6*min (level P r u) (level P r v) < height P r (corner g) →
      cut.bond.shore g = !cut.bond.shore r) :
    let k := min (level P r u) (level P r v)
    let M := cut.bond.matching
    ∃ x : Fin n, ∃ g : Face G, k < level P r x ∧
      P.part (M.mate x) = true ∧ level P r (M.mate x) = k ∧
      Strict cut.bond.shore (!cut.bond.shore r) (M.mate x) ∧
      M.mate x ∈ g.val ∧ height P r (corner g) = 6*k ∧
      (∀ z ∈ G.neighbors (M.mate x), k < level P r z → z = x) ∧
      (∀ q : Face G, M.mate x ∈ q.val → height P r (corner q) = 6*k → q = g) := by
  classical
  dsimp only
  let k := min (level P r u) (level P r v)
  let R (x : Fin n) := decide (k+1 ≤ level P r x)
  let M := cut.bond.matching
  have highW : k < level P r w := by
    rcases le_total (level P r u) (level P r v) with le | le
    · simpa [k,min_eq_left le] using upper_arm_floor P r (relay_shared_floors P r first second diff le).1
    · simpa [k,min_eq_right le] using upper_arm_floor P r (relay_shared_floors P r second first diff.symm le).1
  obtain ⟨a,ar⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  have la : level P r a = 0 := by
    have rad := height_of_radius P r ar
    have root := root_height P r
    unfold level
    cases c : P.part a <;> simp [phase,c,root] at rad <;> omega
  have positive : 0 < boundaryLength (G := G) R := by
    apply Nat.pos_of_ne_zero
    intro zero
    have eq := empty_boundary_constant R zero w a
    have aOff : R a = false := by simp [R,la]
    have wOn : R w = true := decide_eq_true (by omega)
    rw [aOff,wOn] at eq
    contradiction
  obtain ⟨count,profile⟩ := cut.spanning_upper_ring_mates P r diff sq first second next hit above
  change 3*(matchingPorts R M).card = boundaryLength (G := G) R at count
  obtain ⟨x,port⟩ := Finset.card_pos.mp (show 0 < (matchingPorts R M).card by omega)
  have on := (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp port).2).1
  change R x = true at on
  have hi : k < level P r x := Nat.lt_of_succ_le (of_decide_eq_true on)
  obtain ⟨white,lev,pure,g,inc,gh,_⟩ := profile x port
  have adj : x ∈ G.neighbors (M.mate x) := by
    simpa only [M.invol] using M.adjacent (M.mate x)
  obtain ⟨uniq,ring,_⟩ := lower_relay_lost_gate_unique P r adj hi inc gh
  exact ⟨x,g,hi,white,lev,pure,inc,gh,uniq,ring⟩

#print axioms GuardedRelayResidual.interior_two_threshold_ports
#print axioms GuardedRelayResidual.spanning_upper_ring_mates
#print axioms GuardedRelayResidual.spanning_exists_upper_ring_gate
end HeZhang.FacialMap.Sphere.Branch222
