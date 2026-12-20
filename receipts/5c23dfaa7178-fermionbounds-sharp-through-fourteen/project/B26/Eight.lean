import B26.ThreeWorst
import B26.SlaterWitness

/-!
# A comparison using only two cuts, and the eight-particle theorem

The proof for a three-form uses two operator bounds.  When the other form
has degree five the first is supplied by the *same* maximizing problem
by duality.  The second is the three-versus-three bound with two more holes.
There is no need to take the largest ratio over other particle counts.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {b c k p q r : ℕ} {x y : State ι} {D B : ℝ}

/-- Compare the contraction of the second form with a product against
the first. Only the displayed bound on the rotated cut is used. -/
theorem Maximizes.local_cut (h : Maximizes q p y x)
    (hd : Fintype.card ι = q+p+r) (hf : 0 < Fock.sq (wedge y x))
    {v : State ι} (hv : Degree k v) (hp : k ≤ p)
    (hb : 0 ≤ B) (hm : Bound ι (p-k) r B) :
    Fock.sq (wedge y x) * Fock.sq (rightCut v x) ≤ B * Fock.sq (wedge y v) := by
  have e := (h.rotate hd hf).contract_transfer hv hp hm hb
  rw [h.third_sq hd,h.third_product hd,rightCut_scale,sq_scale,Real.sq_sqrt hf.le,
    cut_holes h.dx,holes_sq] at e
  apply le_of_mul_le_mul_left _ hf
  linarith only [e]

/-- If both comparisons are available with multiplier F/Y, a maximum
with first degree three in the indicated range is at most Y. -/
theorem Maximizes.three_local (h : Maximizes 3 (2*b+1) y x)
    (hd : Fintype.card ι = 3+(2*b+1)+2*c)
    (hb : 1 ≤ b) (hle : b ≤ 3*c+2)
    (hf : 0 < Fock.sq (wedge y x))
    (hD : 0 < D) (he : Fock.sq (wedge y x) = D * factor 3 (2*b+1) (2*c))
    (hs : Scaled ι D (2*b+1-2) (2*c) 5)
    (ht : Scaled ι D 3 (2*b+1-2) (2*c+2)) :
    Fock.sq (wedge y x) ≤ factor 3 (2*b+1) (2*c) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hz := h.orthogonal hf (by decide)
  have gain : cutOverlap x y = Fock.sq (wedge y x) - 1 + firstMoment y x := by
    have e := three_order h.dx x
    rw [hz,h.nx,h.ny,(sq_zero_iff _).mpr rfl] at e
    unfold firstMoment
    linarith only [e]
  have low : ((c:ℝ)+2) * (Fock.sq (wedge y x)-1) ≤ c * cutOverlap x y := by
    have e := first_two h.dx h.dy (by decide) (by omega) hd hz
    push_cast at e
    unfold firstMoment at gain
    linear_combination e/4 - ((c:ℝ)+2)*gain
  have same : 2*((b:ℝ)+c)*cutOverlap x y ≤ b*(c+2)*selfEnergy y := by
    have e := sum_le_sum (s:=univ) fun i _ =>
      h.local_cut hd hf (ann_deg h.dx i) (by omega)
        (mul_pos hD (factor_pos ..)).le hs
    rw [← mul_sum,← mul_sum] at e
    change Fock.sq (wedge y x) * cutOverlap x y ≤
      D * factor (2*b+1-2) (2*c) 5 * selfEnergy y at e
    have id : 2*((b:ℝ)+c) * (D * factor (2*b+1-2) (2*c) 5) =
        b*(c+2)*Fock.sq (wedge y x) := by
      have g : factor 3 (2*b+1) (2*c) = factor (2*b+1) 3 (2*c) := yang_swap ..
      rw [he,g]
      linear_combination D * self_factor hb c
    apply le_of_mul_le_mul_left _ hf
    linear_combination 2*((b:ℝ)+c)*e + selfEnergy y * id
  have center := h.centered_transfer hd hf (by decide)
    (mul_pos hD (factor_pos ..)).le ht (by omega) (Fock.sq (wedge y x) / (c+1))
  rw [h.mixed,show 2-selfEnergy y+firstMoment y x+Fock.sq (wedge y x) =
    3-selfEnergy y+cutOverlap x y by linarith only [gain]] at center
  push_cast at center
  have coeff : ((b:ℝ)+1)*(c+1)*(D*factor 3 (2*b+1-2) (2*c+2)) =
      b*(c+2)*Fock.sq (wedge y x) := by
    rw [he]
    linear_combination D * center_factor hb c
  have cent := center_scalar hb' (by positivity) hf coeff center
  rw [factor, show (2*b+1)/2=b by omega, show 2*c/2=c by omega,
    show 3/2=1 by decide, yang_single]
  exact gain_scalar hb' (by positivity) (by exact_mod_cast hle) low same cent

/-- At b=2 the cut (3,2c,5) is the original cut rotated and
interchanged. The required constant is therefore the actual maximum. -/
theorem three_five (hd : Fintype.card ι = 3+5+2*c) :
    Triple ι 3 5 (2*c) := by
  apply reduce_max (factor_pos 3 5 (2*c)).le
  intro y x hy hx ny nx hf hm
  let h : Maximizes 3 5 y x := ⟨hy,hx,ny,nx,hm⟩
  by_contra! hgt
  let D := Fock.sq (wedge y x) / factor 3 5 (2*c)
  have hD : 1 < D := (one_lt_div (factor_pos ..)).mpr hgt
  have e : Fock.sq (wedge y x) = D * factor 3 5 (2*c) :=
    (div_mul_cancel₀ _ (factor_pos ..).ne').symm
  have hs : Scaled ι D 3 (2*c) 5 := by
    have g : Scaled ι D 3 5 (2*c) := by rw [Scaled,← e]; exact hm
    exact (g.cycle hd (zero_le_one.trans hD.le)).swap
  have ht : Scaled ι D 3 3 (2*c+2) := by
    apply Scaled.mono _ hD.le
    rw [Scaled,one_mul]
    exact triple_six (by omega) (m:=c+4) (by omega)
  exact (not_lt_of_ge (h.three_local (b:=2) hd (by decide) (by omega) hf
    (zero_lt_one.trans hD) e hs ht)) hgt

end
end B26.Color

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {m n K p q r : ℕ}

/-- A triple with two slots totaling eight and both of those slots odd. -/
theorem triple_three_five (hd : Fintype.card ι = 3+5+r)
    (he : Fintype.card ι = 2*m) : Triple ι 3 5 r := by
  obtain ⟨c,rfl⟩ : ∃ c, r = 2*c := ⟨r/2,by omega⟩
  exact three_five hd

/-- Sharp upper bounds when at most eight particles are present,
with no further restriction on the number of orbitals. -/
theorem all_eight (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hn8 : n ≤ 4)
    (hk : K ≤ 2*n) : DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases h : K ≤ 2 ∨ 2*n-K ≤ 2 ∨ 2*n ≤ 6
  · exact (triple_iff he hn hk).mpr (triple_known (by omega) he (by omega))
  have h4 : n = 4 := by omega
  subst n
  have t := triple_three_five (ι:=ι) (r:=Fintype.card ι-2*4) (by omega) he
  have g := (triple_iff he hn (by decide : 3 ≤ 2*4)).mpr t
  rcases (show K=3 ∨ K=4 ∨ K=5 by omega) with rfl|rfl|rfl
  · exact g
  · exact density_step (k:=2) he hn (by decide) (by decide) g
  · exact (triple_iff he hn hk).mpr t.swap

/-- Unrestricted upper bound and a nonzero attaining pair in the same
Slater coordinates, including both endpoints of each cut. -/
theorem sharp_eight (he : Fintype.card ι = 2*m) (hn : 4 ≤ m) (hk : K ≤ 8) :
    DensityBound ι 8 K (catalogue m 4 K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree 8 z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m 4 K * sq x * sq z :=
  ⟨all_eight he hn le_rfl hk,slater_attained he hn hk⟩

end
end B26.Fock
