import Physics.Cartan.Equivariance

section
namespace FieldTheory.Cartan.CanonicalResponse

open FieldTheory.Cartan.Naturality FieldTheory.Cartan.CoefficientExtraction FieldTheory.Cartan.RawRestrictions
open FieldTheory.Cartan.ProperEquivariance FieldTheory.Cartan.Contractions
open scoped BigOperators

noncomputable section

private abbrev Joint := Idx ⊕ (Idx × Idx) → ℝ
private abbrev Int := Idx → ℝ
abbrev Coeff := Int →ₗ[ℝ] Joint →ₗ[ℝ] ℝ

def wedge (F : Coeff) (d : RawData) : ℝ :=
  (1 / 6) * ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
    F (d.one (σ 0)) (d.two (σ 1) (σ 2))

private abbrev X := Carrier (Fin 3)

private def readOne (d : Input (Option (Fin 3)) Int Joint) : X →ₗ[ℝ] Int where
  toFun x := ∑ j, x j • d.one j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    RingHom.id_apply]

private def readTwo (d : Input (Option (Fin 3)) Int Joint) : X →ₗ[ℝ] X →ₗ[ℝ] Joint where
  toFun x :=
    { toFun y := ∑ i, ∑ j, (x i * y j) • d.two i j
      map_add' y z := by simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' r y := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, mul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  map_add' x y := by
    apply LinearMap.ext; intro z
    change (∑ i, ∑ j, ((x i + y i) * z j) • d.two i j) =
      (∑ i, ∑ j, (x i * z j) • d.two i j) + ∑ i, ∑ j, (y i * z j) • d.two i j
    simp only [add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    apply LinearMap.ext; intro y
    change (∑ i, ∑ j, ((r * x i) * y j) • d.two i j) =
      r • ∑ i, ∑ j, (x i * y j) • d.two i j
    simp only [mul_assoc, mul_smul, ← Finset.smul_sum]

set_option linter.unusedSimpArgs false in
private def mono (F : Coeff) (d : Input (Option (Fin 3)) Int Joint) :
    MultilinearMap ℝ (fun _ : Fin 3 => X) ℝ where
  toFun x := F (readOne d (x 0)) (readTwo d (x 1) (x 2))
  map_update_add' := @fun inst x i a b => by
    have he : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp [map_add, LinearMap.add_apply]
  map_update_smul' := @fun inst x i r a => by
    have he : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst inst
    fin_cases i <;> simp [map_smul, LinearMap.smul_apply]

theorem wedge_natural (F : Coeff) : NaturalAlt (wedge F) := by
  intro d _ _
  refine ⟨(1 / 6 : ℝ) • MultilinearMap.alternatization (mono F d), ?_⟩
  intro x
  simp only [AlternatingMap.smul_apply, smul_eq_mul, MultilinearMap.alternatization_apply, wedge]
  congr 1

def vol (a b c d : Int) : ℝ := Matrix.detRowAlternating ![a,b,c,d]

set_option maxHeartbeats 1000000 in
theorem vol_act (M : Mat ℝ) (hM : Proper M) (a b c d : Int) :
    vol (actOne M a) (actOne M b) (actOne M c) (actOne M d) = vol a b c d := by
  change (Matrix.of (![actOne M a, actOne M b, actOne M c, actOne M d] : Idx → Int)).det =
    (Matrix.of (![a,b,c,d] : Idx → Int)).det
  have he : Matrix.of (![actOne M a, actOne M b, actOne M c, actOne M d] : Idx → Int) =
      (Matrix.of (![a,b,c,d] : Idx → Int)) * (Matrix.of M).transpose := by
    ext i j
    fin_cases i <;> simp [actOne, Matrix.mul_apply, mul_comm]
  rw [he, Matrix.det_mul, Matrix.det_transpose, hM.1, mul_one]

private theorem upd₂ (a b c d v : Int) :
    Function.update (![a,b,c,d] : Idx → Int) 2 v = ![a,b,v,d] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem upd₃ (a b c d v : Int) :
    Function.update (![a,b,c,d] : Idx → Int) 3 v = ![a,b,c,v] := by
  funext i
  fin_cases i <;> simp [Function.update]

set_option maxHeartbeats 1000000 in
private def rowBiv (a b : Int) : Coeff where
  toFun h :=
    { toFun t := vol a b (t ∘ Sum.inl) h
      map_add' t u := by
        change vol a b ((t ∘ Sum.inl) + (u ∘ Sum.inl)) h = _
        simpa only [vol, upd₂, upd₃, RingHom.id_apply] using
          (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_add
            ![a,b,(0 : Int),h] 2 (t ∘ Sum.inl) (u ∘ Sum.inl)
      map_smul' r t := by
        change vol a b (r • (t ∘ Sum.inl)) h = _
        simpa only [vol, upd₂, upd₃, RingHom.id_apply] using
          (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_smul
            ![a,b,(0 : Int),h] 2 r (t ∘ Sum.inl) }
  map_add' h k := by
    apply LinearMap.ext; intro t
    change vol a b (t ∘ Sum.inl) (h+k) = vol a b (t ∘ Sum.inl) h + vol a b (t ∘ Sum.inl) k
    simpa only [vol, upd₂, upd₃, RingHom.id_apply] using
      (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_add
        ![a,b,t ∘ Sum.inl,(0 : Int)] 3 h k
  map_smul' r h := by
    apply LinearMap.ext; intro t
    change vol a b (t ∘ Sum.inl) (r • h) = r • vol a b (t ∘ Sum.inl) h
    simpa only [vol, upd₂, upd₃, RingHom.id_apply] using
      (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_smul
        ![a,b,t ∘ Sum.inl,(0 : Int)] 3 r h

theorem axis_expand (M : Mat ℝ) (a : Idx) :
    actOne M (VectorContraction.axis a) = ∑ b, M b a • VectorContraction.axis b := by
  funext b
  simp [actOne, VectorContraction.axis, Pi.single_apply, mul_ite]

private def outBiv (u v : Int) : MultilinearMap ℝ (fun _ : Fin 2 => Int) ℝ where
  toFun x := vol (x 0) (x 1) u v
  map_update_add' := @fun inst x i a b => by
    have he : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst inst
    fin_cases i
    · simp [Function.update]
      have h (z : Int) : Function.update (![0,x 1,u,v] : Idx → Int) 0 z = ![z,x 1,u,v] := by
        funext j
        fin_cases j <;> simp [Function.update]
      simpa only [vol, h, smul_eq_mul] using (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_add
        ![0,x 1,u,v] 0 a b
    · simp [Function.update]
      have h (z : Int) : Function.update (![x 0,0,u,v] : Idx → Int) 1 z = ![x 0,z,u,v] := by
        funext j
        fin_cases j <;> simp [Function.update]
      simpa only [vol, h, smul_eq_mul] using (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_add
        ![x 0,0,u,v] 1 a b
  map_update_smul' := @fun inst x i r a => by
    have he : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    subst inst
    fin_cases i
    · simp [Function.update]
      have h (z : Int) : Function.update (![0,x 1,u,v] : Idx → Int) 0 z = ![z,x 1,u,v] := by
        funext j
        fin_cases j <;> simp [Function.update]
      simpa only [vol, h, smul_eq_mul] using (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_smul
        ![0,x 1,u,v] 0 r a
    · simp [Function.update]
      have h (z : Int) : Function.update (![x 0,0,u,v] : Idx → Int) 1 z = ![x 0,z,u,v] := by
        funext j
        fin_cases j <;> simp [Function.update]
      simpa only [vol, h, smul_eq_mul] using (Matrix.detRowAlternating (n := Idx) (R := ℝ)).map_update_smul
        ![x 0,0,u,v] 1 r a

private theorem biv_transform (M : Mat ℝ) (hM : Proper M) (a : Fin 2 → Idx)
    (u v : Int) :
    (∑ b : Fin 2 → Idx, (∏ i, M (b i) (a i)) *
      vol (VectorContraction.axis (b 0)) (VectorContraction.axis (b 1))
        (actOne M u) (actOne M v)) =
      vol (VectorContraction.axis (a 0)) (VectorContraction.axis (a 1)) u v := by
  let L := outBiv (actOne M u) (actOne M v)
  calc
    _ = L (fun i => ∑ b, M b (a i) • VectorContraction.axis b) := by
      rw [L.map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [L.map_smul_univ]
      rfl
    _ = _ := by
      simp only [← axis_expand, L]
      exact vol_act M hM _ _ _ _

def bivector : RawBiv := fun a b => wedge (rowBiv (VectorContraction.axis a) (VectorContraction.axis b))

theorem bivector_natural : ∀ a b, NaturalAlt (bivector a b) :=
  fun a b => wedge_natural (rowBiv (VectorContraction.axis a) (VectorContraction.axis b))

set_option maxHeartbeats 1000000 in
theorem bivector_proper (M : Mat ℝ) (hM : Proper M) :
    OutputEqAt 2 M (fun i => bivector (i 0) (i 1)) := by
  intro d _ _ a
  let w (b : Fin 2 → Idx) := ∏ i, M (b i) (a i)
  let c (σ : Equiv.Perm (Fin 3)) := (1 / 6 : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let P (σ : Equiv.Perm (Fin 3)) := d.two (σ 1) (σ 2) ∘ Sum.inl
  let Q (σ : Equiv.Perm (Fin 3)) := d.one (σ 0)
  change (∑ b : Fin 2 → Idx, w b * ((1 / 6) * ∑ σ : Equiv.Perm (Fin 3),
    Equiv.Perm.sign σ • vol (VectorContraction.axis (b 0)) (VectorContraction.axis (b 1))
      (actOne M (P σ)) (actOne M (Q σ)))) =
    (1 / 6) * ∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • vol (VectorContraction.axis (a 0)) (VectorContraction.axis (a 1))
        (P σ) (Q σ)
  simp_rw [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [show ∀ (r : ℝ) (x : ℝ), r * ((1 / 6) * ((Equiv.Perm.sign σ : ℤ) * x)) =
    c σ * (r * x) by intro r x; dsimp [c]; ring]
  rw [← Finset.mul_sum]
  simpa only [c, w, mul_assoc] using congrArg (c σ * ·) (biv_transform M hM a (P σ) (Q σ))

private def fixedFirst : Finset (Equiv.Perm (Fin 3)) :=
  {1, Equiv.swap 1 2}

private theorem fixedFirst_spec (σ : Equiv.Perm (Fin 3)) :
    σ ∈ fixedFirst ↔ σ 0 = 0 := by
  revert σ
  decide

/-- Sparse readout of the alternating response has exactly two terms. -/
theorem wedge_sparse (F : Coeff) (h : Int) (t : Joint) :
    wedge F (sparse h t) = (1 / 3 : ℝ) * F h t := by
  classical
  unfold wedge
  rw [← Finset.sum_subset (s₁ := fixedFirst) (s₂ := Finset.univ)]
  · have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
    have h₀ : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h₁ : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have h₂ : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    simp [fixedFirst, hne, sparse, h₀, h₁, h₂]
    ring
  · exact Finset.subset_univ _
  · intro σ _ hσ
    have hh : σ 0 ≠ 0 := mt (fixedFirst_spec σ).2 hσ
    simp [sparse, hh]

private def inv (a b : Idx) : ℕ := if b < a then 1 else 0
private def ep (a b c d : Idx) : ℝ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else (-1) ^ (inv a b + inv a c + inv a d + inv b c + inv b d + inv c d)

private theorem minor_index (p : Fin 4) (i : Fin 3) :
    p.succAbove i = (![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]] : Fin 4 → Fin 3 → Fin 4) p i := by
  revert p i
  decide

set_option maxRecDepth 1200 in
set_option maxHeartbeats 2600000 in
theorem vol_axis (a b c d : Idx) :
    vol (VectorContraction.axis a) (VectorContraction.axis b)
      (VectorContraction.axis c) (VectorContraction.axis d) = epsilon a b c d := by
  change (Matrix.of (![VectorContraction.axis a,VectorContraction.axis b,
    VectorContraction.axis c,VectorContraction.axis d] : Idx → Int)).det = ep a b c d
  rw [Matrix.det_succ_row_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, VectorContraction.axis,
      Pi.single_apply, minor_index, ep, inv]

private theorem bivector_coefficient (a b d : Idx) (v : Int) :
    coefficient (restrictBiv bivector a b) (VectorContraction.axis d) v =
      (1 / 3 : ℝ) * ∑ c, v c * epsilon a b c d := by
  unfold restrictBiv bivector
  rw [coefficient_map]
  unfold coefficient
  rw [wedge_sparse]
  congr 1
  let base (c : Idx) : Joint := Sum.elim (VectorContraction.axis c) 0
  have hb : Sum.elim v (0 : Idx × Idx → ℝ) = ∑ c, v c • base c := by
    funext i
    cases i <;> simp [base, VectorContraction.axis, Pi.single_apply, mul_ite]
  change rowBiv (VectorContraction.axis a) (VectorContraction.axis b)
    (VectorContraction.axis d) (Sum.elim v 0) = _
  rw [hb, map_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_smul]
    change v c * vol (VectorContraction.axis a) (VectorContraction.axis b)
      (VectorContraction.axis c) (VectorContraction.axis d) = _
    rw [vol_axis]

private theorem epsilon_cycle (i j d s : Idx) : epsilon i j d s = epsilon j d i s := by
  change ep i j d s = ep j d i s
  fin_cases i <;> fin_cases j <;> fin_cases d <;> fin_cases s <;> norm_num [ep, inv]

private theorem sum_cycle (f : Idx → Idx → Idx → ℝ) :
    (∑ i, ∑ j, ∑ d, f i j d) = ∑ i, ∑ j, ∑ d, f j d i := by
  calc
    _ = ∑ i, ∑ d, ∑ j, f i j d := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem centered_on_axes (T : Torsion)
    (hs : ∀ c i j, T c i j = -T c j i) (a b i j d : Idx) :
    let e : Fin 3 → Idx := ![i,j,d]
    centered (restrictBiv bivector a b) (VectorContraction.axis ∘ e)
        (fun p q c => T c (e p) (e q)) =
      (1 / 3 : ℝ) * (∑ c, T c j d * epsilon a b c i) +
      (1 / 3 : ℝ) * (∑ c, T c d i * epsilon a b c j) +
      (1 / 3 : ℝ) * (∑ c, T c i j * epsilon a b c d) := by
  dsimp only
  have hn : NaturalAlt (restrictBiv bivector a b) :=
    naturalAlt_map _ _ _ (bivector_natural a b)
  rw [centered_eq_cyclic _ hn _ _
    (fun p => by funext c; change T c _ _ = (0:ℝ); exact by linarith [hs c (![i,j,d] p) (![i,j,d] p)])
    (fun p q => funext fun c => hs c (![i,j,d] p) (![i,j,d] q))]
  change coefficient (restrictBiv bivector a b) (VectorContraction.axis i) (fun c => T c j d) +
    coefficient (restrictBiv bivector a b) (VectorContraction.axis j) (fun c => T c d i) +
    coefficient (restrictBiv bivector a b) (VectorContraction.axis d) (fun c => T c i j) = _
  simp only [bivector_coefficient]

/-- The normalization of the alternating row does not affect its kernel. -/
theorem bivector_detector (T : Torsion)
    (hs : ∀ c i j, T c i j = -T c j i) (s a b : Idx) :
    3 * FieldTheory.Cartan.RawVacuum.bivectorVolume (restrictBiv bivector) T s a b =
      torsionVolume T s a b := by
  let f (i j d : Idx) := epsilon i j d s * ((1 / 3 : ℝ) * ∑ c, T c i j * epsilon a b c d)
  have h₁ (i j d : Idx) : epsilon i j d s * ((1 / 3 : ℝ) * ∑ c, T c j d * epsilon a b c i) =
      f j d i := by dsimp only [f]; rw [epsilon_cycle i j d s]
  have h₂ (i j d : Idx) : epsilon i j d s * ((1 / 3 : ℝ) * ∑ c, T c d i * epsilon a b c j) =
      f d i j := by dsimp only [f]; rw [← epsilon_cycle d i j s]
  unfold FieldTheory.Cartan.RawVacuum.bivectorVolume
  simp only [centered_on_axes T hs, mul_add, Finset.sum_add_distrib, h₁, h₂]
  change 3 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f j d i)) +
    3 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f d i j)) +
    3 * ((1 / 6 : ℝ) * (∑ i, ∑ j, ∑ d, f i j d)) = _
  rw [← sum_cycle f, ← sum_cycle (fun i j d => f j d i), ← sum_cycle f]
  unfold f torsionVolume
  let g (i j d c : Idx) := epsilon a b c d * epsilon i j d s * T c i j
  have he (i j d : Idx) : epsilon i j d s * ((1 / 3 : ℝ) * ∑ c, T c i j * epsilon a b c d) =
      (1 / 3 : ℝ) * ∑ c, g i j d c := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp [g]; ring)
  simp only [he, ← Finset.mul_sum]
  have hg : (∑ c, ∑ d, ∑ i, ∑ j, g i j d c) = ∑ i, ∑ j, ∑ d, ∑ c, g i j d c := by
    calc
      _ = ∑ d, ∑ c, ∑ i, ∑ j, g i j d c := Finset.sum_comm
      _ = ∑ d, ∑ i, ∑ c, ∑ j, g i j d c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ d, ∑ i, ∑ j, ∑ c, g i j d c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ i, ∑ d, ∑ j, ∑ c, g i j d c := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  change _ = (1/2:ℝ) * ∑ c, ∑ d, ∑ i, ∑ j, g i j d c
  rw [hg]
  ring

theorem bivector_detects (T : Torsion) (hs : ∀ c i j, T c i j = -T c j i)
    (h : ∀ s a b, FieldTheory.Cartan.RawVacuum.bivectorVolume (restrictBiv bivector) T s a b = 0) : T = 0 := by
  apply (torsionVolume_zero_iff T hs).mp
  funext s a b
  rw [← bivector_detector T hs,h,mul_zero]
  rfl

end
end FieldTheory.Cartan.CanonicalResponse
end

section
/-! The canonical rank-one Cartan response is the internal determinant
contracted with the shifted curvature two-form. -/
namespace FieldTheory.Cartan.CanonicalVector

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.Naturality
open FieldTheory.Cartan.CoefficientExtraction FieldTheory.Cartan.ProperEquivariance
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.CanonicalResponse
open FieldTheory.Cartan.VectorContraction (axis raised wedgeAxis)
open scoped BigOperators

noncomputable section

private abbrev IVec := Idx → ℝ
private abbrev Joint := Idx ⊕ (Idx × Idx) → ℝ

private def detSeat (x : Idx → IVec) (i : Idx) : IVec →ₗ[ℝ] ℝ where
  toFun v := Matrix.detRowAlternating (Function.update x i v)
  map_add' u v := Matrix.detRowAlternating.map_update_add x i u v
  map_smul' r v := by
    simpa only [RingHom.id_apply] using
      Matrix.detRowAlternating.map_update_smul x i r v

private theorem upd₀ (a b c d u : IVec) :
    Function.update (![a,b,c,d] : Idx → IVec) 0 u = ![u,b,c,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem upd₁ (a b c d u : IVec) :
    Function.update (![a,b,c,d] : Idx → IVec) 1 u = ![a,u,c,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem upd₂ (a b c d u : IVec) :
    Function.update (![a,b,c,d] : Idx → IVec) 2 u = ![a,b,u,d] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem upd₃ (a b c d u : IVec) :
    Function.update (![a,b,c,d] : Idx → IVec) 3 u = ![a,b,c,u] := by
  funext i; fin_cases i <;> simp [Function.update]

private theorem detSeat₀ (a b c d u : IVec) :
    detSeat ![a,b,c,d] 0 u = vol u b c d := by simp [detSeat, upd₀, vol]

private theorem detSeat₁ (a b c d u : IVec) :
    detSeat ![a,b,c,d] 1 u = vol a u c d := by simp [detSeat, upd₁, vol]

private theorem detSeat₂ (a b c d u : IVec) :
    detSeat ![a,b,c,d] 2 u = vol a b u d := by simp [detSeat, upd₂, vol]

private theorem detSeat₃ (a b c d u : IVec) :
    detSeat ![a,b,c,d] 3 u = vol a b c u := by simp [detSeat, upd₃, vol]

private def contracted (a h : IVec) (r : Joint) : ℝ :=
  ∑ b, ∑ c, r (Sum.inr (b,c)) * vol a h (axis b) (axis c)

private def vectorCoeff (a : IVec) : Coeff where
  toFun h :=
    { toFun r := contracted a h r
      map_add' r s := by
        simp only [contracted, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' q r := by
        simp only [contracted, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum] }
  map_add' h k := by
    apply LinearMap.ext; intro r
    change contracted a (h+k) r = contracted a h r + contracted a k r
    unfold contracted
    simp_rw [← detSeat₁ a 0 _ _, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' q h := by
    apply LinearMap.ext; intro r
    change contracted a (q • h) r = q * contracted a h r
    unfold contracted
    simp_rw [← detSeat₁ a 0 _ _, map_smul, smul_eq_mul, mul_left_comm _ q, ← Finset.mul_sum]

private def outer : IVec →ₗ[ℝ] IVec →ₗ[ℝ] Joint where
  toFun h :=
    { toFun k := Sum.elim 0 (fun (i,j) => h i * k j - k i * h j)
      map_add' u v := by
        ext (i | ⟨i,j⟩)
        · simp
        · simp; ring
      map_smul' q u := by
        ext (i | ⟨i,j⟩)
        · simp
        · simp; ring }
  map_add' u v := by
    apply LinearMap.ext; intro w
    ext (i | ⟨i,j⟩)
    · simp
    · simp; ring
  map_smul' q u := by
    apply LinearMap.ext; intro w
    ext (i | ⟨i,j⟩)
    · simp
    · simp; ring

private theorem outer_apply (h k : IVec) (i j : Idx) :
    outer h k (Sum.inr (i,j)) = h i * k j - k i * h j := rfl

private theorem outer_diag (h : IVec) : outer h h = 0 := by
  ext (i | ⟨i,j⟩)
  · rfl
  · simp [outer_apply]

private theorem outer_skew (h k : IVec) : outer h k = -outer k h := by
  ext (i | ⟨i,j⟩)
  · simp [outer]
  · simp [outer_apply]

private def shift {J : Type*} (H : ℝ) (d : Input J IVec Joint) : Input J IVec Joint :=
  ⟨d.one, fun i j => d.two i j - H^2 • outer (d.one i) (d.one j)⟩

private theorem shift_diag {J : Type*} (H : ℝ) (d : Input J IVec Joint)
    (hd : ∀ i, d.two i i = 0) : ∀ i, (shift H d).two i i = 0 := by
  intro i
  simp [shift, hd, outer_diag]

private theorem shift_skew {J : Type*} (H : ℝ) (d : Input J IVec Joint)
    (hd : ∀ i j, d.two i j = -d.two j i) : ∀ i j, (shift H d).two i j = -(shift H d).two j i := by
  intro i j
  simp only [shift]
  rw [hd i j, outer_skew (d.one i) (d.one j), smul_neg, neg_sub, sub_neg_eq_add]
  abel

private theorem shift_pullback (H : ℝ) (d : Input (Option (Fin 3)) IVec Joint)
    (x : Fin 3 → Carrier (Fin 3)) : shift H (pullback d x) = pullback (shift H d) x := by
  unfold shift pullback
  congr 1
  funext i j
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [LinearMap.map_sum₂]
  simp_rw [LinearMap.map_smul₂, map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

/-- The actual raw vector three-form, with the curvature of the calibrated
background subtracted before taking its determinant contraction. -/
def vector (H : ℝ) : RawVec := fun a d => wedge (vectorCoeff (axis a)) (shift H d)

theorem vector_natural (H : ℝ) (a : Idx) : NaturalAlt (vector H a) := by
  intro d hd hs
  obtain ⟨A,hA⟩ := wedge_natural (vectorCoeff (axis a)) (shift H d)
    (shift_diag H d hd) (shift_skew H d hs)
  exact ⟨A, fun x => by simpa only [vector, shift_pullback] using hA x⟩

private theorem outer_act (M : Mat ℝ) (u v : IVec) :
    actJoint M (outer u v) = outer (actOne M u) (actOne M v) := by
  funext q
  cases q with
  | inl i =>
      change (∑ p, M i p * (0 : ℝ)) = 0
      simp
  | inr z =>
      rcases z with ⟨b,c⟩
      change (∑ i, ∑ j, (M b i * M c j) * (u i * v j - v i * u j)) =
        (∑ i, M b i * u i) * (∑ j, M c j * v j) -
          (∑ i, M b i * v i) * (∑ j, M c j * u j)
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem shift_act (H : ℝ) (M : Mat ℝ) (d : RawData) :
    shift H (mapData (actOne M) (actJoint M) d) =
      mapData (actOne M) (actJoint M) (shift H d) := by
  unfold shift mapData
  congr 1
  funext i j
  simp [outer_act]

private theorem pairs_sum_swap (f : Idx → Idx → Idx → Idx → ℝ) :
    (∑ b, ∑ c, ∑ i, ∑ j, f b c i j) = ∑ i, ∑ j, ∑ b, ∑ c, f b c i j := by
  calc
    _ = ∑ p : Idx × Idx, ∑ q : Idx × Idx, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : Idx × Idx, ∑ p : Idx × Idx, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

private theorem vol_expand_pair (M : Mat ℝ) (a h : IVec) (i j : Idx) :
    vol a h (actOne M (axis i)) (actOne M (axis j)) =
      ∑ b, ∑ c, M b i * M c j * vol a h (axis b) (axis c) := by
  rw [← detSeat₂ a h 0 (actOne M (axis j)), axis_expand M i, map_sum]
  simp only [map_smul, detSeat₂, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [← detSeat₃ a h (axis b) 0, axis_expand M j, map_sum]
  simp only [map_smul, detSeat₃, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem contracted_act (M : Mat ℝ) (hM : Proper M) (a h : IVec) (r : Joint) :
    contracted (actOne M a) (actOne M h) (actJoint M r) = contracted a h r := by
  change (∑ b, ∑ c, (∑ i, ∑ j, (M b i * M c j) * r (Sum.inr (i,j))) *
        vol (actOne M a) (actOne M h) (axis b) (axis c)) = _
  simp_rw [Finset.sum_mul]
  rw [pairs_sum_swap]
  unfold contracted
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hcoef : ∀ b c : Idx, M b i * M c j * r (Sum.inr (i,j)) *
      vol (actOne M a) (actOne M h) (axis b) (axis c) =
        r (Sum.inr (i,j)) * (M b i * M c j *
          vol (actOne M a) (actOne M h) (axis b) (axis c)) := by intro b c; ring
  simp_rw [hcoef, ← Finset.mul_sum]
  rw [← vol_expand_pair, vol_act M hM]

private theorem contracted_expand_output (M : Mat ℝ) (a : Idx) (u : IVec) (r : Joint) :
    (∑ b, M b a * contracted (axis b) u r) = contracted (actOne M (axis a)) u r := by
  unfold contracted
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← detSeat₀ 0 u (axis c) (axis d), axis_expand M a, map_sum]
  simp only [map_smul, detSeat₀, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- All proper real internal actions commute with the calibrated
determinant contraction on arbitrary raw input, including the shift. -/
theorem vector_proper (H : ℝ) (M : Mat ℝ) (hM : Proper M) : VectorEqAt M (vector H) := by
  intro d a
  simp only [vector, shift_act]
  let D := shift H d
  let c (σ : Equiv.Perm (Fin 3)) := (1 / 6 : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)
  change (∑ b, M b a * ((1 / 6) * ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
      contracted (axis b) (actOne M (D.one (σ 0))) (actJoint M (D.two (σ 1) (σ 2))))) =
    (1 / 6) * ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
      contracted (axis a) (D.one (σ 0)) (D.two (σ 1) (σ 2))
  simp_rw [Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [show ∀ (r x : ℝ), r * ((1 / 6) * ((Equiv.Perm.sign σ : ℤ) * x)) =
    c σ * (r * x) by intro r x; dsimp [c]; ring]
  rw [← Finset.mul_sum, contracted_expand_output, contracted_act M hM]
  simp only [c, mul_assoc]

private theorem g_entry (a b : Idx) :
    lorentzMetric a b = if a = b then sign a else 0 := rfl

private theorem g_symm (a b : Idx) : lorentzMetric a b = lorentzMetric b a := by
  by_cases h : a=b
  · subst b; rfl
  · simp [g_entry,h,Ne.symm h]

set_option maxHeartbeats 1500000 in
private theorem raised_calibration (c : ℝ) (i j b e : Idx) :
    raised (constantCurvature c) i j (b,e) =
      c * outer (axis i) (axis j) (Sum.inr (b,e)) := by
  fin_cases i <;> fin_cases j <;> fin_cases b <;> fin_cases e <;>
    norm_num [raised,constantCurvature,g_entry, sign, outer_apply,axis,Pi.single_apply]

/-- The calibration is exactly the shifted curvature identity on the
coframe axes. The unshifted cubic is not separately postulated. -/
theorem vector_calibrated (H : ℝ) : CalibratedAxes (vector H) H := by
  intro a e
  have hz : (shift H (combined (axis ∘ e) 0
      (fun p q => raised (constantCurvature (H^2)) (e p) (e q)))).two = 0 := by
    funext i j q
    cases q with
    | inl b => simp [shift,combined,outer]
    | inr z =>
      rcases z with ⟨b,c⟩
      change raised (constantCurvature (H^2)) (e i) (e j) (b,c) -
        H^2 * outer (axis (e i)) (axis (e j)) (Sum.inr (b,c)) = 0
      rw [raised_calibration, sub_self]
  unfold vector wedge
  simp [hz]

private theorem shift_sparse (H : ℝ) (h : IVec) (r : Joint) :
    shift H (sparse h r) = sparse h r := by
  unfold shift
  congr 1
  funext i j
  have hh : outer ((sparse h r).one i) ((sparse h r).one j) = 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [sparse,hi,hj,outer_diag]
  rw [hh,smul_zero,sub_zero]
  rfl

private theorem contracted_wedgeAxis (a d b c : Idx) :
    contracted (axis a) (axis d) (Sum.elim 0 (wedgeAxis b c)) =
      vol (axis a) (axis d) (axis b) (axis c) -
        vol (axis a) (axis d) (axis c) (axis b) := by
  unfold contracted
  simp only [Sum.elim_inr, wedgeAxis, Pi.sub_apply, Pi.single_apply, Prod.mk.injEq,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp

private def inv (a b : Idx) : ℕ := if b < a then 1 else 0

private def ep (a b c d : Idx) : ℝ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else (-1) ^ (inv a b + inv a c + inv a d + inv b c + inv b d + inv c d)

set_option maxHeartbeats 1000000 in
private theorem epsilon_pair (a b c d : Idx) :
    epsilon a d b c - epsilon a d c b = 2 * epsilon b c a d := by
  change ep a d b c - ep a d c b = 2 * ep b c a d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [ep,inv]

private theorem tensor_eq (H : ℝ) : VectorContraction.tensor (restrictVec (vector H)) =
    fun b c a d => (2 / 3 : ℝ) * epsilon b c a d := by
  funext b c a d
  unfold VectorContraction.tensor restrictVec
  rw [coefficient_map]
  change wedge (vectorCoeff (axis a))
      (shift H (sparse (axis d) (Sum.elim 0 (wedgeAxis b c)))) = _
  rw [shift_sparse, wedge_sparse]
  change (1 / 3 : ℝ) * contracted (axis a) (axis d) (Sum.elim 0 (wedgeAxis b c)) = _
  rw [contracted_wedgeAxis, vol_axis, vol_axis, epsilon_pair]
  ring

private theorem const_skew_left : SkewLeft (constantCurvature 1) := by
  intro a b i j
  unfold constantCurvature
  ring

private theorem const_skew_right : SkewRight (constantCurvature 1) := by
  intro a b i j
  unfold constantCurvature
  ring

private theorem const_bianchi : ∀ a i j d, bianchiRow (constantCurvature 1) a i j d = 0 := by
  intro a i j d
  simpa only [bianchiRow,constantCurvature,one_mul] using constant_curvature_bianchi lorentzMetric g_symm a i j d

/-- The coefficient witnessed on an unshifted algebraic curvature is
the same nonzero Einstein trace reversal, with a fixed factor. -/
theorem vector_nonzero (H : ℝ) :
    ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
      (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, VectorContraction.rawVolume (restrictVec (vector H)) K s a ≠ 0 := by
  let K := constantCurvature 1
  refine ⟨K,const_skew_left,const_skew_right,const_bianchi,?_⟩
  by_contra! h
  have hz : qVolume K = 0 := by
    funext s a
    have hg := VectorContraction.rawVolume_eq _ (natural_restrictVec _ (vector_natural H))
      K const_skew_left const_skew_right s a
    rw [h s a, mul_zero, tensor_eq] at hg
    have hv : VectorContraction.volume (fun b c a d => (2 / 3 : ℝ) * epsilon b c a d)
        K s a = (2 / 3 : ℝ) * VectorContraction.volume epsilon K s a := by
      unfold VectorContraction.volume
      simp_rw [← mul_assoc, mul_comm _ (2 / 3 : ℝ), mul_assoc, ← Finset.mul_sum]
      ring
    rw [hv, VectorContraction.epsilon_volume] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left (by norm_num)
  have hr := (qVolume_zero_iff K const_skew_left const_skew_right).mp hz
  have hh := congrFun (congrFun hr (0 : Idx)) (0 : Idx)
  unfold mixedRicci at hh
  change sign 0 * (∑ i : Idx, sign i * K i 0 i 0) = 0 at hh
  norm_num [K,Fin.sum_univ_succ,constantCurvature,g_entry,sign] at hh

end
end FieldTheory.Cartan.CanonicalVector
end
