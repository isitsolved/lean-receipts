import HohnPaths

namespace HohnGraph

private theorem reindex_valid (r : Radii) (hr : SourceValid r) (π : Equiv.Perm (Fin 4)) :
    SourceValid (fun i => r (π i)) := by
  constructor
  · exact fun i => hr.pos (π i)
  · intro p hp
    obtain ⟨k,hk⟩ := hr.primitive p hp
    exact ⟨π.symm k, by simpa using hk⟩
  · change (∑ i, curvature r (π i)) ^ 2 = 3 * ∑ i, (curvature r (π i)) ^ 2
    rw [Equiv.sum_comp π (curvature r), Equiv.sum_comp π (fun i => (curvature r i)^2)]
    exact hr.descartes

private theorem sum_replace (x y : Vec) (k : Fin 4) (h : ∀ i, i ≠ k → x i = y i) :
    (∑ i, y i) = (∑ i, x i) - x k + y k := by
  have aux : (∑ i ∈ Finset.univ.erase k, y i) = ∑ i ∈ Finset.univ.erase k, x i :=
    Finset.sum_congr rfl (fun i hi => (h i (Finset.mem_erase.mp hi).1).symm)
  rw [← Finset.sum_erase_add _ y (Finset.mem_univ k),
    ← Finset.sum_erase_add _ x (Finset.mem_univ k), aux]
  ring

/-- For fixed three entries, subtracting the two sphere equations gives
Vieta's formula for the fourth curvature. -/
private theorem reflected (a b : Radii) (ha : SourceValid a) (hb : SourceValid b)
    (k : Fin 4) (hd : a ≠ b) (same : ∀ i, i ≠ k → a i = b i) :
    curvature b k = (∑ i, curvature a i) - 2 * curvature a k := by
  have hc : ∀ i, i ≠ k → curvature a i = curvature b i := by
    intro i hi
    simp [curvature, same i hi]
  have hk : curvature b k ≠ curvature a k := by
    intro hh
    have he : b k = a k := by simpa [curvature] using hh
    apply hd
    funext i
    by_cases hi : i = k
    · simpa [hi] using he.symm
    · exact same _ hi
  have hb' := hb.descartes
  rw [sum_replace _ _ k hc,
    sum_replace _ _ k (fun i hi => congrArg (fun q : ℚ => q^2) (hc i hi))] at hb'
  have factor : (curvature b k - curvature a k) *
      (curvature b k - ((∑ i, curvature a i) - 2 * curvature a k)) = 0 := by
    nlinarith only [ha.descartes, hb']
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hk))

private theorem dot_step (f : Frame) (j : Fin 4) (x : Vec) :
    dotQ (step j f j) x = (∑ i, dotQ (f i) x) - 2 * dotQ (f j) x := by
  simp only [dotQ, step, if_true, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

private noncomputable def SharedPath.matchPerm {n} (P : SharedPath n) (j : Nat) :
    Equiv.Perm (Fin 4) :=
  if h : j < n then (P.adjacent j h).choose else Equiv.refl _

private noncomputable def SharedPath.changed {n} (P : SharedPath n) (j : Nat) : Fin 4 :=
  if h : j < n then (P.adjacent j h).choose_spec.choose else 0

private theorem SharedPath.match_ok {n} (P : SharedPath n) (j : Nat) (hj : j < n) :
    ∀ i, i ≠ P.changed j → P.vertex j i = P.vertex (j+1) (P.matchPerm j i) := by
  simpa [SharedPath.matchPerm, SharedPath.changed, hj] using (P.adjacent j hj).choose_spec.choose_spec

/-- The permutation labels each frame in slots inherited from its predecessor. -/
private noncomputable def SharedPath.labels {n} (P : SharedPath n) :
    Nat → Equiv.Perm (Fin 4)
  | 0 => Equiv.refl _
  | j + 1 => (P.labels j).trans (P.matchPerm j)

private noncomputable def SharedPath.aligned {n} (P : SharedPath n) (j : Nat) : Radii :=
  fun i => P.vertex j (P.labels j i)

private noncomputable def SharedPath.move {n} (P : SharedPath n) (j : Nat) : Fin 4 :=
  (P.labels j).symm (P.changed j)

private theorem SharedPath.aligned_valid {n} (P : SharedPath n) (j : Nat) (hj : j ≤ n) :
    SourceValid (P.aligned j) := reindex_valid _ (P.valid j hj) _

private theorem SharedPath.aligned_distinct {n} (P : SharedPath n) (a b : Nat)
    (hab : a < b) (hb : b ≤ n) : P.aligned a ≠ P.aligned b := by
  intro h
  apply P.distinct a b hab hb
  refine ⟨(P.labels a).symm.trans (P.labels b), fun i => ?_⟩
  simpa [SharedPath.aligned] using congrFun h ((P.labels a).symm i)

private theorem SharedPath.unchanged {n} (P : SharedPath n) (j : Nat) (hj : j < n)
    (i : Fin 4) (hi : i ≠ P.move j) : P.aligned j i = P.aligned (j+1) i := by
  change P.vertex j (P.labels j i) = P.vertex (j+1) (P.matchPerm j (P.labels j i))
  apply P.match_ok j hj
  intro h
  exact hi ((P.labels j).eq_symm_apply.mpr h)

private theorem SharedPath.aligned_eval {n} (P : SharedPath n) (j : Nat) (hj : j ≤ n) :
    ∀ i, dotQ (frame P.move j i) (curvature (P.aligned 0)) = curvature (P.aligned j) i := by
  induction j with
  | zero =>
    intro i
    simp [frame, basisFrame, dotQ, Int.cast_ite]
  | succ j ih =>
    intro i
    have hjn : j < n := by omega
    have prev := ih (by omega)
    change dotQ (step (P.move j) (frame P.move j) i) _ = _
    by_cases he : i = P.move j
    · subst i
      rw [dot_step, Finset.sum_congr rfl (fun a _ => prev a), prev]
      exact (reflected _ _ (P.aligned_valid j (by omega)) (P.aligned_valid _ hj) _
        (P.aligned_distinct j _ (by omega) hj) (P.unchanged j hjn)).symm
    · have hs : step (P.move j) (frame P.move j) i = frame P.move j i := by
        funext a
        simp [step, he]
      rw [hs, prev]
      simp [curvature, P.unchanged j hjn i he]

noncomputable def SharedPath.encode {n : ℕ} (P : SharedPath n) : EncodedPath n where
  vertex := P.aligned
  word := P.move
  valid := P.aligned_valid
  distinct := P.aligned_distinct
  eval := P.aligned_eval

#print axioms SharedPath.encode
end HohnGraph
