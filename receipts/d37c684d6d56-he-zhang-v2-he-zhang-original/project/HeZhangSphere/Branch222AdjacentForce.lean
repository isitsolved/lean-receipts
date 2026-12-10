import HeZhangSphere.Branch222AdjacentRoute
import HeZhangSphere.Branch222ThreeCut
import HeZhangSphere.Branch411FaceCutCharge

namespace HeZhang.FacialMap.Sphere.Branch222
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- A unit face-root repair either already forces or produces an actual
nontrivial primal three-edge seam. -/
theorem triangle_unit_forcing_or_seam (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {q : Face G} (saddle : 2 < faceDegree P o q) {f : Fin n → ℚ}
    (rep : FaceCutRepair P o q f) (unit : ∀ g, occupancyQ P f g = 1) :
    forcing G (primalEdges G (Branch222.support P f)) ∨
      ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x) := by
  classical
  by_cases forcing' : forcing G (primalEdges G (Branch222.support P f))
  · exact Or.inl forcing'
  have pos : 0 < dist P o (corner q) := by
    by_contra! no
    have oq := (triangle_corner_zero P o q).mp (by omega)
    have small := root_corner_degree P o white oq
    omega
  let L := faceCutLevel P o f
  have eq : (fun x => (L x : ℚ)) = f := funext (rep.cast_level P o pos)
  have nn (e) : 0 ≤ load P (fun x => (L x : ℚ)) e := by
    rw [eq]
    rcases rep.binary e with z|z <;> simp [z]
  have fail : ¬forcing G (primalEdges G (Finset.univ.filter (fun e => 0 < load P (fun x => (L x : ℚ)) e))) := by
    rw [eq]
    exact forcing'
  obtain ⟨s,K,yes,no,_,_,h,zero⟩ := nat_level_of_failure P L nn fail
  have nz : K ≠ 0 := by
    intro z
    obtain ⟨e,d⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
      by_contra! same
      obtain ⟨u,su⟩ := yes
      obtain ⟨v,sv⟩ := no
      simpa [su,sv] using dual_connected G s same u v
    have root {v : Fin n} (hv : L v = 0) : v = o := by
      by_contra ne
      have lb := rep.level_nonroot P o pos ne
      change 0 < L v at lb
      omega
    exact unequal G e.val ((root ((h e d).1.trans z)).trans (root ((h e d).2.trans z)).symm)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
  let c := s i
  have opp : (!c) ≠ c := by cases c <;> decide
  have root : Strict s c o := strict_off_level h (by rw [show L o = 0 from faceCutLevel_root P o]; omega) oi
  let R := highPart L s (!c) (k+1)
  have faces (g : Face G) : s g = !c ↔ ∃ v ∈ g.val, R v = true := by
    refine ⟨fun sg => ?_,fun ⟨v,vg,hv⟩ => (of_decide_eq_true hv).2 g vg⟩
    by_contra missing
    have flat (v : Fin n) (vg : v ∈ g.val) : L v = k+1 := by
      apply le_antisymm
      · apply le_of_not_gt
        intro gt
        exact missing ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level h gt.ne' vg⟩⟩
      · apply le_of_not_gt
        intro lt
        exact opp (sg.symm.trans (rep.low_shore P o h root lt g vg))
    have z := flat_occupancy P g f (k+1 : ℕ) (fun v vg => by
      rw [←rep.cast_level P o pos v]
      exact congrArg (fun k : ℕ => (k : ℚ)) (flat v vg))
    rw [unit] at z
    norm_num at z
  obtain ⟨g,sg⟩ : ∃ g, s g = !c := by cases c <;> simpa using (by assumption : ∃ g, s g = _)
  obtain ⟨v,_,hv⟩ := (faces g).mp sg
  have outside {x : Fin n} (xi : x ∈ i.val) : R x = false := by
    cases hr : R x
    · rfl
    · exact False.elim (opp ((faces i).mpr ⟨x,xi,hr⟩).symm)
  obtain ⟨u,w,uw,tu,tw⟩ := two_neighbors (List.mem_toFinset.mp i.property) oi
  have hu := outside (Fold.touch_ends tu).2
  have hw := outside (Fold.touch_ends tw).2
  have lb := at_least_three_crossings (G := G) R ⟨v,hv⟩ ⟨u,hu⟩
  have ub := rep.width_three P o white oi oj ij si sj saddle h root (zero _)
  change boundaryLength (G := G) R ≤ 3 at ub
  refine Or.inr ⟨R,le_antisymm ub lb,?_,⟨u,w,by simp [hu],by simp [hw],uw⟩⟩
  by_contra miss
  have only {x} (hx : R x = true) : x = v := Classical.byContradiction (fun ne => miss ⟨x,v,hx,hv,ne⟩)
  have single (g : Face G) : s g = !c ↔ v ∈ g.val := by
    rw [faces]
    exact ⟨fun ⟨x,xg,hx⟩ => only hx ▸ xg,fun vg => ⟨v,vg,hv⟩⟩
  have ch := Branch330.facial_shore_charge (P := P) v s (!c) single
  rw [zero] at ch
  cases col : P.part v <;> simp [col] at ch

#print axioms triangle_unit_forcing_or_seam
end HeZhang.FacialMap.Sphere.Branch222
