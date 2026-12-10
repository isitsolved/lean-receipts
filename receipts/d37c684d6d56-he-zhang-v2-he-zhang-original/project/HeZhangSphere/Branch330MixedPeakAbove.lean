import HeZhangSphere.Branch330MixedPeak
import HeZhangSphere.Branch330Integer
import HeZhangSphere.Branch222IntegerSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)

include sq in
theorem mixed_integer_saddle_unique {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∀ g : Face G, 2 ≤ arity P r g → g = s := by
  classical
  intro g gs
  by_contra different
  have budget := saddle_counts P r sq
  have fracPos : 1 ≤ (Finset.univ.filter (fun v : Fin n => Critical P r (center v))).card :=
    Finset.card_pos.mpr ⟨w,by simp [frac]⟩
  have double := Finset.card_le_card (show {g,s} ⊆ Finset.univ.filter
    (fun x : Face G => 2 ≤ arity P r x) from by
    intro x h
    rw [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp [gs,saddle])
  rw [Finset.card_pair different] at double
  omega

include part ac bc cc qa qb qc ra sq in
private theorem mixed_a_peak_unique {s p q : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (pA : p.val ∈ A) (qA : q.val ∈ A) (pr : p ≠ r) (qr : q ≠ r)
    (pz : arity P r p = 0) (qz : arity P r q = 0) : p = q := by
  classical
  let two := A.filter (fun f => valence P r f == 2)
  let zero := A.filter (fun f => valence P r f == 0)
  have ndA := (List.nodup_append.mp (List.nodup_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1).1
  have nTwo : two.Nodup := ndA.sublist List.filter_sublist
  have cap : two.length ≤ 1 := by
    have small := packing_length two [s.val] nTwo (by
      intro f m
      obtain ⟨fA,f2⟩ := List.mem_filter.mp m
      have mf : f ∈ G.faces := part.mem_iff.mp (by simp [fA])
      let g : Face G := ⟨f,List.mem_toFinset.mpr mf⟩
      have g2 : arity P r g = 2 := by
        have eq : valence P r f = 2 := beq_iff_eq.mp f2
        simpa [valence,g,mf] using eq
      have gs := mixed_integer_saddle_unique P r sq saddle frac g g2.ge
      exact List.mem_singleton.mpr (congrArg Subtype.val gs))
    simpa using small
  have count := (exact_profile P r part ac bc cc qa qb qc ra sq).2.2.1
  rw [List.count_eq_countP,(List.count_eq_countP (a := 2)),List.countP_map,List.countP_map,
    List.countP_eq_length_filter,List.countP_eq_length_filter] at count
  have len : zero.length = two.length+1 := count
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have mem {g : Face G} (gA : g.val ∈ A) (g0 : arity P r g = 0) : g.val ∈ zero := by
    have eq : valence P r g.val = 0 := by simpa [valence,List.mem_toFinset.mp g.property] using g0
    simp [zero,gA,eq]
  by_contra pq
  have pne : p.val ≠ q.val := fun e => pq (Subtype.ext e)
  have pre : p.val ≠ r.val := fun e => pr (Subtype.ext e)
  have qre : q.val ≠ r.val := fun e => qr (Subtype.ext e)
  have vac := packing_length [p.val,q.val,r.val] zero
    (by simp [pne,pre,qre])
    (by simp [mem pA pz,mem qA qz,mem ra r0])
  simp at vac
  omega

include part ac bc cc qa qb qc ra sq in
/-- In the mixed case the two strict upper arms of the integer saddle
also have distinct peaks. Both could not land at the sole non-source A
peak, so the fractional maximum is strictly above the integer saddle. -/
theorem mixed_fractional_peak_above_both_saddles {s : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w)) :
    ∃ x : Fin n, CenterPeak P r x ∧ height P r (center w) < height P r (center x) ∧
      height P r (corner s) < height P r (center x) ∧
      ∀ v, CenterPeak P r v → v = x := by
  classical
  obtain ⟨x,xPeak,xAbove,unique⟩ := mixed_fractional_peak_above_saddle P r
    part ac bc cc qa qb qc ra sq saddle frac
  refine ⟨x,xPeak,xAbove,?_,unique⟩
  obtain ⟨i,j,ij,hi,hj⟩ : ∃ i j, i ≠ j ∧ HighWedge P r s i ∧ HighWedge P r s j := by
    rcases saddle_wedges P r saddle with high|⟨i,j,ij,li,lj⟩
    · exact high
    · cases double_wedge_exhausts P r sq saddle li lj ij frac
  obtain ⟨u,ui⟩ := Track.lands P r (Track.start saddle hi)
  obtain ⟨v,vj⟩ := Track.lands P r (Track.start saddle hj)
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have sCol : c s = 0 := (saddle_root_color P r c proper saddle).trans (by simp [c,classColor,ra])
  have a_data {l y : Fin n} {p : Face G} (land : Lands P r s l (.integer p y)) :
      p.val ∈ A ∧ p ≠ r ∧ arity P r p = 0 := by
    have endpt := (land.integer_strand P r).endpoint P r c proper
    have col : c p = 0 := endpt.1.trans sCol
    have pA : p.val ∈ A := by
      by_contra outside
      by_cases pB : p.val ∈ B <;> simp [c,classColor,outside,pB] at col
      all_goals revert col; decide
    have high : height P r (corner s) < height P r (corner p) :=
      (via_symm (Branch222.landing_above P r land)).1
    have pr : p ≠ r := by intro eq; rw [eq,root_height] at high; omega
    exact ⟨pA,pr,endpt.2⟩
  have finish {l y : Fin n} (land : Lands P r s l (.fractional y)) :
      height P r (corner s) < height P r (center x) := by
    have yx := unique y (land.peak P r)
    have high : height P r (corner s) < height P r (center y) :=
      (via_symm (Branch222.landing_above P r land)).1
    exact yx ▸ high
  cases u with
  | fractional y => exact finish ui
  | integer p a =>
    cases v with
    | fractional y => exact finish vj
    | integer q b =>
      have apart := Branch222.distinct_landings P r hi hj ij ui vj
      obtain ⟨pA,pr,p0⟩ := a_data ui
      obtain ⟨qA,qr,q0⟩ := a_data vj
      have eq := mixed_a_peak_unique P r part ac bc cc qa qb qc ra sq saddle frac pA qA pr qr p0 q0
      exact (apart (congrArg corner eq)).elim

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fractional_peak_above_both_saddles
