import HeZhangSphere.Rhombus

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix BigOperators
variable {n : Nat} {G : Map n}

private theorem constant_on_shore (s : Face G → Bool) (p : Face G → ℚ) {b : Bool}
    (conn : ConnectedSide (fun f => s f = b))
    (eq : ∀ e : Edge G, s (left G e) = s (right G e) → p (left G e) = p (right G e))
    {f g : Face G} (hf : s f = b) (hg : s g = b) : p f = p g := by
  have along {u v} (a : Adjacent (G := G) u v) (h : s u = s v) : p u = p v := by
    obtain ⟨d,rfl,rfl⟩ := a
    obtain ⟨e,rfl⟩ := (orientations G).surjective d
    cases e with
    | inl e => exact eq e h
    | inr e => exact (eq e h.symm).symm
  have path := conn f hf g hg
  induction path with
  | nil => rfl
  | snoc prev adj mem ih => exact (ih prev.last).trans (along adj (prev.last.trans mem.symm))

/-- A vertex function constant separately on each crossing edge of a bond
has one value on the whole boundary. Integrate the cut gradient weighted by
that function, then use connectedness on the two shores. -/
theorem bond_boundary_value (s : Face G → Bool) (q : Fin n → ℚ)
    (yes : ∃ f, s f = true) (no : ∃ f, s f = false)
    (ct : ConnectedSide (fun f => s f = true)) (cf : ConnectedSide (fun f => s f = false))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → q (src G e) = q (dst G e)) :
    ∃ k, ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      q (src G e) = k ∧ q (dst G e) = k := by
  classical
  let A := incidence (K := ℚ) (src G) (dst G)
  let B := incidence (K := ℚ) (left G) (right G)
  let z (f : Face G) : ℚ := if s f then 1 else 0
  let d := B.mulVecLin z
  have closed : Aᵀ.mulVecLin d = 0 := LinearMap.mem_ker.mp
    ((dual_exactness (K := ℚ) G).le (LinearMap.mem_range_self _ z))
  have de (e : Edge G) : d e = z (left G e) - z (right G e) := incidence_apply _ _ _ _
  let w (e : Edge G) := q (src G e) * d e
  have same (x : Fin n) (e : Edge G) : A e x * w e = q x * (A e x * d e) := by
    by_cases a : src G e = x
    · rw [← a]; simp only [w]; ring
    by_cases b : dst G e = x
    · by_cases j : s (left G e) = s (right G e)
      · have zero : d e = 0 := by rw [de]; simp [z,j]
        simp [w,zero]
      · rw [show w e = q x * d e by rw [← b,← flat e j]]; ring
    · simp [A,incidence,a,b]
  have cls : w ∈ LinearMap.ker Aᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext x
    have hx := congrFun closed x
    change (∑ e, A e x * d e) = 0 at hx
    change (∑ e, A e x * w e) = 0
    simp_rw [same]
    rw [← Finset.mul_sum,hx,mul_zero]
  obtain ⟨p,hp⟩ := (dual_exactness (K := ℚ) G).ge cls
  have jump (e : Edge G) : p (left G e) - p (right G e) =
      q (src G e) * (z (left G e) - z (right G e)) := by
    simpa only [incidence_apply,w,de] using congrFun hp e
  have eq (e : Edge G) (h : s (left G e) = s (right G e)) :
      p (left G e) = p (right G e) := sub_eq_zero.mp (by simpa [z,h] using jump e)
  obtain ⟨u,hu⟩ := yes
  obtain ⟨v,hv⟩ := no
  refine ⟨p u - p v,fun e h => ?_⟩
  have j := jump e
  suffices H : q (src G e) = p u - p v from ⟨H,(flat e h).symm.trans H⟩
  cases l : s (left G e) <;> cases r : s (right G e) <;> try exact False.elim (h (l.trans r.symm))
  · rw [constant_on_shore s p cf eq l hv,constant_on_shore s p ct eq r hu] at j
    simp [z,l,r] at j; linarith
  · rw [constant_on_shore s p ct eq l hu,constant_on_shore s p cf eq r hv] at j
    simpa [z,l,r] using j.symm

/-- A failed positive-support construction produces one missed level, even
after local changes of the centroid potential. -/
theorem level_bond_of_not_forcing (P : Bipartition G) (q : Fin n → ℚ)
    (nonneg : ∀ e, 0 ≤ load P q e)
    (failure : ¬ forcing G (primalEdges G (Finset.univ.filter (fun e => 0 < load P q e)))) :
    ∃ (s : Face G → Bool) (k : ℚ), (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → q (src G e) = k ∧ q (dst G e) = k) ∧
      ∀ b, charge P s b = 0 := by
  classical
  obtain ⟨s,yes,no,ct,cf,closed,zero⟩ := balanced_cut_of_not_forcing P _ failure
  have constant := constant_on_support P q nonneg s (fun e pos => closed e
    ((primalEdges_mem G).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)))
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) : q (src G e) = q (dst G e) := by
    have z : load P q e = 0 := le_antisymm (le_of_not_gt (fun pos => by
      have h := constant e pos
      cases c : P.part (src G e) <;> simp [tail,head,c] at h <;> tauto)) (nonneg e)
    cases c : P.part (src G e) <;> simp [load,c] at z <;> linarith
  obtain ⟨k,hk⟩ := bond_boundary_value s q yes no ct cf flat
  exact ⟨s,k,yes,no,ct,cf,hk,zero⟩

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.level_bond_of_not_forcing
