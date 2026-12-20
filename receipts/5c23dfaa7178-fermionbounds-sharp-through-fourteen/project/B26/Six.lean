import B26.Joint
import B26.Locked
import B26.Spectrum

/-! The unrestricted N=6 case of Yang’s proposed upper bound. -/
namespace B26.Fock
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem three_wedge (hd : 6 ≤ Fintype.card ι) :
    Bound ι 3 3 (2-4/((Fintype.card ι:ℝ)-2)) :=
  three_upper_of_spectral (fun A h => B26.diagonalize A h) hd

theorem yang_six {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m) :
    DensityBound ι 6 3 (catalogue m 3 3) := by
  have hd : 6 ≤ Fintype.card ι := by omega
  have hb : 0 ≤ catalogue m 3 3 := by
    rw [← yang_catalogue hn (by decide)]
    exact (yang_pos ..).le
  apply (density_iff (ι := ι) (p := 3) (q := 3) hb).mpr
  rw [six_constant hm hn]
  exact three_wedge hd

theorem six_twelve (hm : Fintype.card ι = 12) :
    DensityBound ι 6 3 (8/5) := by
  have hc : catalogue 6 3 3 = 8/5 := by norm_num [catalogue]
  rw [← hc]
  exact yang_six (m := 6) hm (by decide)

/-- The exact maximum, with the upper bound and a nonzero attaining
vector in the same unrestricted Slater coordinates. -/
theorem sharp_six {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m) :
    DensityBound ι 6 3 (catalogue m 3 3) ∧
    ∃ x z : State ι, Degree 3 x ∧ Degree 6 z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m 3 3 * sq x * sq z := by
  have hb := yang_six hm hn
  obtain ⟨x,y,hx,hy,px,py,he⟩ := locked_witness hm hn
  rw [← six_constant hm hn] at he
  have hz : Degree 6 (wedge x y) := wedge_deg hx hy
  have hpos : 0 < catalogue m 3 3 := by
    rw [← yang_catalogue hn (by decide)]
    exact yang_pos ..
  have pz : 0 < sq (wedge x y) := by rw [he]; exact mul_pos (mul_pos hpos px) py
  refine ⟨hb,x,wedge x y,hx,hz,px,pz,le_antisymm (hb x _ hx hz) ?_⟩
  apply le_of_mul_le_mul_left _ py
  have h := ip_sq y (residual x (wedge x y))
  rw [← residual_pairing] at h
  change sq (wedge x y)^2 ≤ sq y * rayleigh x (wedge x y) at h
  calc
    _ = (catalogue m 3 3 * sq x * sq y) * sq (wedge x y) := by ring
    _ = sq (wedge x y)^2 := by rw [← he,pow_two]
    _ ≤ _ := h

/-- The conjectured upper bound for every cut of six fermions,
including all coherent superpositions of unpaired Slater determinants. -/
theorem all_six {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m) (K : ℕ) (hk : K ≤ 6) :
    DensityBound ι 6 K (catalogue m 3 K) :=
  all_six_core hm hn (yang_six hm hn) K hk

end
end B26.Fock
