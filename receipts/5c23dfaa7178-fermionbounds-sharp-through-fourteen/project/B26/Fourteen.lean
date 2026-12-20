import B26.FiveGap
import B26.FiveArrays
import B26.OrbitalDegree
import B26.SlaterWitness

/-!
# The sharp bound through fourteen orbitals

The only new averaged inequality has input degrees 5, 5 and 4.
The integer identity checks 46 positive symmetric tensor tests and
184 instances of transpose or exchange symmetry.
-/

namespace B26.Color
open B26.Fock
namespace FourHoles

def total : Packed := pCode + qMoved + sMoved + relationCode zeros

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 65536 in
theorem total_check : agrees total (gapCode scale) = true := by
  decide +kernel

lemma total_positive {P Q S : Poly Three} {w : ℕ → ℝ}
    (h : Shape 5 5 4 P Q S) (hw : Coordinates 5 P w) : PositiveCode w total := by
  have hq := transferred_positive hw h.transferQ (fun _ hu => qPositive h.posQ hu)
    qArrayValid qArrayChecked
  have hs := transferred_positive hw h.transferS (fun _ hu => sPositive h.posS hu)
    sArrayValid sArrayChecked
  rw [qArrayMoved] at hq
  rw [sArrayMoved] at hs
  have hz : PositiveCode w (relationCode zeros) :=
    ⟨0,le_rfl,relation_rep h hw zerosValid⟩
  exact (((pPositive h.pos hw).add hq).add hs).add hz

end FourHoles

open FourHoles

theorem average_five_four : AverageBound 5 5 4 := by
  intro P Q S c d h hc hd
  obtain ⟨w,hw⟩ := coordinates_exist 5 P
  exact gap_le h hw hc hd (n := scale) (by decide) (total_positive h hw) total_check

variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- Every admissible particle count and every cut in up to fourteen orbitals. -/
theorem all_through_fourteen (he : Fintype.card ι = 2*m)
    (hm : m ≤ 7) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five he hn hk
  intro a b c ha hab hc x y D w
  have hd := w.dim
  obtain ⟨rfl,rfl,rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 := by omega
  exact average_five_four.orbital.exclude w

theorem sharp_through_fourteen (he : Fintype.card ι = 2*m)
    (hm : m ≤ 7) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < Fock.sq x ∧ 0 < Fock.sq z ∧
      rayleigh x z = catalogue m n K * Fock.sq x * Fock.sq z :=
  ⟨all_through_fourteen he hm hn hk, slater_attained he hn hk⟩

theorem middle_ten_fourteen (he : Fintype.card ι = 14) :
    DensityBound ι 10 5 (12/5) := by
  have e : catalogue 7 5 5 = 12/5 := by norm_num [catalogue, Nat.choose]
  rw [← e]
  exact all_through_fourteen (m:=7) (n:=5) he le_rfl (by decide) (by decide)

end B26.Color
