import HeZhangSphere.Branch411FaceCutCharge
import HeZhangSphere.Branch411Index
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable {q : Face G} {f : Fin n → ℚ}

set_option maxHeartbeats 800000 in
/-- The inward strand from the unique triangle-source saddle leaves no
balanced missed bond once the residual empty face has its black anchor
with a strictly positive old base edge. -/
theorem FaceCutRepair.forcing (rep : FaceCutRepair P o q f)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) (saddle : 2 < faceDegree P o q)
    {p : Face G} {x : Fin n} (xp : x ∈ p.val) (xb : P.part x = false)
    (full : ∀ g : Face G, g ≠ p → occupancyQ P f g ≠ 0)
    {base : Edge G} (incidentBase : atVertex x base) (posBase : 0 < load P f base) :
    forcing G (primalEdges G (supp P (anchorPotential P f x))) := by
  classical
  by_contra fail
  let F := anchorPotential P f x
  let U := supp P F
  obtain ⟨s,hi,lo,ct,cf,closed',zero⟩ := balanced_cut_of_not_forcing P _ fail
  have closed (e) (he : e ∈ U) : s (tail P e) = true → s (head P e) = true :=
    closed' e ((primalEdges_mem G).mpr he)
  have pos : 0 < dist P o (corner q) := by
    apply Nat.pos_of_ne_zero
    intro h
    have oq := (triangle_corner_zero P o q).mp h
    have small := root_corner_degree P o white oq
    omega
  have nn (e : Edge G) : 0 ≤ load P f e := by rcases rep.binary e with z|z <;> simp [z]
  have grow (e : Edge G) : load P f e ≤ load P F e := by
    simp only [F,anchor_load]
    split <;> linarith
  have sealed := constant_on_support P F (fun e => (nn e).trans (grow e)) s (fun e h =>
    closed e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have safe (e : Edge G) (h : 0 < load P f e) : s (left G e) = s (right G e) := by
    have sides := sealed e (h.trans_le (grow e))
    cases cl : P.part (src G e) <;> simp [tail,head,cl] at sides <;> tauto
  have flat (e : Edge G) (diff : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    have z : load P f e = 0 := (rep.binary e).resolve_right (fun one => diff (safe e (by simp [one])))
    cases cl : P.part (src G e) <;> simp [load,cl] at z <;> linarith
  obtain ⟨v,cv⟩ := bond_boundary_value s f hi lo ct cf flat
  obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    obtain ⟨a,sa⟩ := hi
    obtain ⟨b,sb⟩ := lo
    simpa [sa,sb] using dual_connected G s same a b
  let L := faceCutLevel P o f
  let K := L (src G e)
  have kv : (K : ℚ) = v := (rep.cast_level P o pos _).trans (cv e diff).1
  have cutNat : BoundaryAt s L K := by
    intro h hd
    have a := cv h hd
    rw [←kv,←rep.cast_level P o pos (src G h),←rep.cast_level P o pos (dst G h)] at a
    exact_mod_cast a
  have nz : K ≠ 0 := by
    intro z
    have fromRoot {y : Fin n} (h : L y = 0) : y = o := by
      by_cases ne : y = o
      · exact ne
      · have hy : 0 < L y := rep.level_nonroot P o pos ne
        exact False.elim ((Nat.lt_irrefl 0) (h ▸ hy))
    exact unequal G e.val ((fromRoot ((cutNat e diff).1.trans z)).trans (fromRoot ((cutNat e diff).2.trans z)).symm)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have cut : BoundaryAt s L (k+1) := by rw [hk] at cutNat; exact cutNat
  let c := s i
  have opp : (!c) ≠ c := by cases c <;> decide
  have root : Strict s c o := strict_off_level cut (by rw [show L o = 0 from faceCutLevel_root P o]; omega) oi
  let R := highPart L s (!c) (k+1)
  have anchorPure : Strict s (s p) x := by
    have star (h : Edge G) (atX : atVertex x h) : h ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [anchor_load,if_pos atX]
      linarith [nn h]
    exact sealed_star P closed star xp
  have ge {g : Face G} {y : Fin n} (gy : y ∈ g.val) (sg : s g = !c) : k+1 ≤ L y := by
    apply le_of_not_gt
    intro lt
    exact opp (sg.symm.trans (rep.low_shore P o cut root lt g gy))
  have highAt {g : Face G} (sg : s g = !c) : ∃ y ∈ g.val, R y = true := by
    have mk {y : Fin n} (gy : y ∈ g.val) (gt : k+1 < L y) : R y = true :=
      decide_eq_true ⟨gt,sg ▸ strict_off_level cut gt.ne' gy⟩
    by_cases gp : g = p
    · subst g
      have adj : dst G base ∈ G.neighbors (src G base) := adjacent G base.val
      obtain ⟨a,_,_,sa,da,_,_⟩ := Fold.edge_faces adj
      have side : s a = !c := (anchorPure a (incidentBase.elim (fun h => h ▸ sa) (fun h => h ▸ da))).trans sg
      refine ⟨x,xp,mk xp ?_⟩
      rcases incidentBase with h|h
      · have old := posBase
        rw [load,h,xb] at old
        have lower := ge da side
        simp only [Bool.false_eq_true,if_false] at old
        have lt : L (dst G base) < L x := by
          rw [←rep.cast_level P o pos x,←rep.cast_level P o pos (dst G base)] at old
          exact_mod_cast (sub_pos.mp old)
        omega
      · have col : P.part (src G base) = true := by
          have parity := P.cross _ _ adj
          rw [h,xb] at parity
          cases pc : P.part (src G base) <;> simp [pc] at parity ⊢
        have old := posBase
        rw [load,h,col,if_pos rfl] at old
        have lower := ge sa side
        have lt : L (src G base) < L x := by
          rw [←rep.cast_level P o pos x,←rep.cast_level P o pos (src G base)] at old
          exact_mod_cast (sub_pos.mp old)
        omega
    · apply Classical.byContradiction
      intro absent
      have eq (y : Fin n) (gy : y ∈ g.val) : L y = k+1 := by
        apply le_antisymm _ (ge gy sg)
        exact le_of_not_gt (fun gt => absent ⟨y,gy,mk gy gt⟩)
      apply full g gp
      apply flat_occupancy P g f ((k+1 : ℕ) : ℚ)
      intro y gy
      rw [←rep.cast_level P o pos y]
      exact congrArg (fun n : ℕ => (n : ℚ)) (eq y gy)
  have small := rep.width_three P o white oi oj ij si sj saddle cut root (zero _)
  change boundaryLength (G := G) R ≤ 3 at small
  obtain ⟨g,sg⟩ : ∃ g, s g = !c := by cases h : c <;> simp only [h,Bool.not_false,Bool.not_true] <;> assumption
  obtain ⟨y,_,hy⟩ := highAt sg
  have rootOut {w : Fin n} {g : Face G} (wg : w ∈ g.val) (og : o ∈ g.val) : R w = false := by
    cases h : R w with
    | false => rfl
    | true => exact False.elim (opp (((of_decide_eq_true h).2 g wg).symm.trans (root g og)))
  have ro : R o = false := rootOut oi oi
  have compLarge : largeShore (fun y => !R y) := by
    obtain ⟨z,oz⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors o).length by rw [G.cubic]; decide)
    obtain ⟨a,_,_,oa,za,_,_⟩ := Fold.edge_faces oz
    exact ⟨o,z,by simp [ro],by simp [rootOut za oa],fun eq => (G.simple _).2 (eq ▸ oz)⟩
  have notEmpty : boundaryLength (G := G) R ≠ 0 := by
    intro z
    have same := empty_boundary_constant R z y o
    simp [hy,ro] at same
  have closedHigh (a b) (ha : R a = true) (ab : b ∈ G.neighbors a) (hb : k+2 ≤ L b) : R b = true := by
    obtain ⟨t,_,_,ta,tb,_,_⟩ := Fold.edge_faces ab
    have st := (of_decide_eq_true ha).2 t ta
    exact decide_eq_true ⟨hb,st ▸ strict_off_level cut (by omega : L b ≠ k+1) tb⟩
  have mass := component_mass_of_order P L (fun a b ab bb => rep.monotone P o pos ab bb)
    (k+2) R (fun _ h => (of_decide_eq_true h).1) closedHigh
  have three : boundaryLength (G := G) R = 3 := by omega
  have single := three_boundary_small part ac bc cc qa qb qc R three
  have onlyHigh {w} (hw : R w = true) : w = y := by
    apply Classical.byContradiction
    intro ne
    exact single ⟨⟨w,y,hw,hy,ne⟩,compLarge⟩
  have pureEq (w) : Strict s (!c) w ↔ w = y := by
    refine ⟨?_,fun h => h ▸ (of_decide_eq_true hy).2⟩
    intro pure
    apply starFaces_unique
    intro a aw
    obtain ⟨z,za,rz⟩ := highAt (pure a (Finset.mem_filter.mp aw).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,onlyHigh rz ▸ za⟩
  have z := zero (!c)
  simp only [charge,pureEq] at z
  have sum : (∑ w : Fin n, if w = y then (if P.part w then (1 : ℤ) else -1) else 0) =
      (if P.part y then 1 else -1) := by simp
  rw [sum] at z
  split at z <;> norm_num at z

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.forcing
