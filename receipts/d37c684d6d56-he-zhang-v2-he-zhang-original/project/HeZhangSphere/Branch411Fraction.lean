import HeZhangSphere.Branch411Index
import HeZhangSphere.Branch330NoFraction
import HeZhangSphere.Branch330Entrances
import HeZhangSphere.CapExtrema

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch330 Branch600 Classical
variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- An adjacent square pair in this quota always has a hexagon as its third corner. -/
theorem no_square_cap (o : Fin n) : ¬ ∀ f : Face G, o ∈ f.val → f.val.length = 4 := by
  intro allSq
  have upper := Seam.complete_of_square_cap o allSq
  have bound := forcing_budget_lower part ac bc cc upper
  have size := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
  omega

variable (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4)
include ra sq

/-- Without assuming the manuscript's global saddle separation, any small-color
vacancy already forces *two* distinct fractional critical centers, no fractional
peak, and no integer saddle. -/
theorem vacancy_saturation (hole : 0 < slots P r 0 B) :
    slots P r 0 B = 1 ∧ slots P r 0 C = 1 ∧
    (∀ q : Face G, arity P r q ≤ 1) ∧ (∀ v : Fin n, ¬ CenterPeak P r v) ∧
    (Finset.univ.filter (fun x : Fin n => Critical P r (center x))).card = 2 := by
  classical
  let D := Finset.univ.filter (fun x : Fin n => Critical P r (center x))
  have joint := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  have out := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  have bound := saddle_counts P r sq
  have cs : (saddles P r).card = 0 := by omega
  have cp : (fractionalPeaks P r).card = 0 := by omega
  have noS (q : Face G) : arity P r q ≤ 1 := by
    by_contra h
    have hit : q ∈ saddles P r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    simp [Finset.card_eq_zero.mp cs] at hit
  have noP (v : Fin n) : ¬ CenterPeak P r v := by
    intro p
    have hit : v ∈ fractionalPeaks P r := Finset.mem_filter.mpr ⟨by simp,p⟩
    simp [Finset.card_eq_zero.mp cp] at hit
  have per (v : Fin n) : markedCount P r v ≤ selectedDegree P r v + 1 + (if v ∈ D then 1 else 0) := by
    have h : markedCount P r v ≤ selectedDegree P r v + 1 ∨
        markedCount P r v ≤ selectedDegree P r v + 2 ∧ Critical P r (center v) := by
      cases col : P.part v with
      | false => exact black_local_index P r col
      | true => exact white_local_index P r sq col
    by_cases m : v ∈ D
    · simp [m]; omega
    · have nc : ¬Critical P r (center v) := by simpa [D] using m
      simpa [m] using h.resolve_right (fun x => nc x.2)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => per v)
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,sum_selectedDegree,Nat.cast_id] at sum
  have euler := marked_euler P r
  have size := Branch411.raw_budget part ac bc cc qa qb qc P r ra sq
  have b := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ab := (quota_lengths G A B C part ac bc cc qa qb qc).1
  change _ + D.card ≤ 2 at bound
  change _ ∧ _ ∧ _ ∧ _ ∧ D.card = 2
  exact ⟨by omega,by omega,noS,noP,by omega⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.no_square_cap
#print axioms HeZhang.FacialMap.Sphere.Branch411.vacancy_saturation
