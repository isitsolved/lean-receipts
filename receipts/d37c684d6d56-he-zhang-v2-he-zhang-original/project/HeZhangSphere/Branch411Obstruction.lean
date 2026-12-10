import HeZhangSphere.Branch411Width
import HeZhangSphere.Branch411Saddle

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Branch600
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- For a missed half after anchoring, the connected balanced cut is still
a cut of the pre-anchor repaired potential. Its old high region has at
most nine boundary edges, including the bottom level. -/
theorem Repaired.anchored_obstruction {k t f} (rep : Repaired P r k t f) (x : Fin n)
    (sq : r.val.length = 4)
    (failure : ¬forcing G (primalEdges G (support P (anchorPotential P f x)))) :
    ∃ (s : Face G → Bool) (h : Nat), (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
      ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
      (∀ e ∈ support P (anchorPotential P f x), s (left G e) = s (right G e)) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) →
        f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ)) ∧
      boundaryLength (G := G) (highShore P r s h) ≤ 9 ∧ ∀ b, charge P s b = 0 := by
  classical
  let F := anchorPotential P f x
  have unit := (rep.invariants P r).2.2
  have nn (e) : 0 ≤ load P f e := by rcases unit e with h|h <;> rw [h] <;> decide
  have grow (e) : load P f e ≤ load P F e := by rw [show F = _ from rfl,anchor_load]; split <;> linarith
  obtain ⟨s,hi,lo,ct,cf,closed,zero⟩ := balanced_cut_of_not_forcing P _ failure
  have sealed := constant_on_support P F (fun e => (nn e).trans (grow e)) s (fun e pos =>
    closed e ((primalEdges_mem G).mpr (Finset.mem_filter.mpr ⟨by simp,pos⟩)))
  have safe (e) (he : e ∈ support P F) : s (left G e) = s (right G e) := by
    have v := sealed e (Finset.mem_filter.mp he).2
    cases a : P.part (src G e) <;> simp [tail,head,a] at v <;> tauto
  have flat (e) (d : s (left G e) ≠ s (right G e)) : f (src G e) = f (dst G e) := by
    have z : load P f e = 0 := le_antisymm (le_of_not_gt (fun pos => d (safe e
      (Finset.mem_filter.mpr ⟨by simp,pos.trans_le (grow e)⟩)))) (nn e)
    cases a : P.part (src G e) <;> simp [load,a] at z <;> linarith
  obtain ⟨v,cv⟩ := bond_boundary_value s f hi lo ct cf flat
  obtain ⟨e,d⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    apply Classical.byContradiction
    intro neg
    push_neg at neg

    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := lo
    have eq := dual_connected G s neg a b
    simp [ha,hb] at eq
  obtain ⟨h,hv⟩ : ∃ h : Nat, v = (h : ℚ) := by
    have value := (cv e d).1
    rcases rep.range P r (src G e) with eq|eq
    · exact ⟨_,value.symm.trans eq⟩
    · exact ⟨level P r (src G e)+1,by rw [←value,eq]; simp [initial]⟩
  subst v
  refine ⟨s,h,hi,lo,ct,cf,safe,cv,?_,zero⟩
  cases h with
  | zero =>
    have old {x} (z : f x = 0) : level P r x = 0 := by
      rcases rep.range P r x with eq|eq <;> unfold initial at eq
      · exact_mod_cast eq.symm.trans z
      · have nn : 0 ≤ (level P r x : ℚ) := by positivity
        linarith
    have cut : BoundaryAt s (level P r) 0 := fun e d => ⟨old (by simpa using (cv e d).1),old (by simpa using (cv e d).2)⟩
    exact (balanced_short_boundary P r sq cut (zero _)).trans (by decide)
  | succ j =>
    apply rep.width_nine P r j s sq _ (zero _)
    intro e d
    simpa using cv e d

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.anchored_obstruction

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Branch600
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

/-- A single entry point from the actual (4,1,1) input classes. For the
saddle case it returns the constructed support itself, its cost, the
doubled anchor base, and the residual width bound for every incoming
wedge. No supplied peak, ray, candidate or cut is needed. -/
theorem point_source_construction (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1) :
    ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧
      ∀ (t : Face G), 2 ≤ arity P r t →
      (∃ z, LowWedge P r t z) ∧
      ∀ z, LowWedge P r t z → ∃ (k : ℕ) (f : Fin n → ℚ) (q : Face G) (x : Fin n),
        Repaired P r k t f ∧ q.val ∈ A ∧ q ≠ r ∧ arity P r q = 0 ∧ x ∈ q.val ∧
        let F := anchorPotential P f x
        let U := support P F
        U.card + 3*slots P r 0 B = 2*A.length+B.length ∧
        (∀ e, 0 ≤ load P F e) ∧ (∃ e : Edge G, atVertex x e ∧ load P F e = 2) ∧
        (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (h : ℕ),
          (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
          ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
          (∀ e ∈ U, s (left G e) = s (right G e)) ∧
          (∀ e : Edge G, s (left G e) ≠ s (right G e) →
            f (src G e) = (h : ℚ) ∧ f (dst G e) = (h : ℚ)) ∧
          boundaryLength (G := G) (highShore P r s h) ≤ 9 ∧ ∀ b, charge P s b = 0) := by
  obtain ⟨P⟩ := bipartition G
  obtain ⟨r,ra,sq⟩ := square_root G A B C part qa
  refine ⟨P,r,ra,sq,fun t saddle => ⟨saddle_has_wedge P r saddle,?_⟩⟩
  intro z wz
  obtain ⟨k,f,q,x,ray,inA,ne,zero,atPeak,sz,pos,base⟩ :=
    saddle_construction P r part ac bc cc qa qb qc ra sq saddle wz
  exact ⟨k,f,q,x,ray,inA,ne,zero,atPeak,sz,pos,base,ray.anchored_obstruction P r x sq⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.point_source_construction
