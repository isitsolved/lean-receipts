import HeZhangSphere.EarProfile
import HeZhangSphere.Branch330MainPathFullLevel
import HeZhangSphere.ShortCovered

namespace HeZhang.FacialMap.Sphere
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Every low white centroid of a constant integer cut is an ear of the
whole next corner threshold, independently of the chosen high components. -/
theorem lowWhites_subset_fullEars {s k} (cut : BoundaryAt s (level P r) k) :
    lowWhites P r s k ⊆ fullEars P r (k+1) := by
  classical
  intro w hw
  obtain ⟨white,wk,pure⟩ := (Finset.mem_filter.mp hw).2
  have hm := height_mod P r (center w)
  simp [phase,white] at hm
  unfold level at wk
  refine (mem_fullEars P r).2 ⟨white,by omega,?_⟩
  intro f wf
  have lo : ¬height P r (corner f) ≤ 6*k := by
    intro le
    have e := (low_corner_root P r cut le).symm.trans (pure f wf)
    cases hr : s r <;> simp [hr] at e
  have rad := height_of_radius P r wf
  simp [phase,white] at rad
  omega

theorem fullEars_card_le_two (sq : r.val.length = 4) {h : ℕ} (pos : 0 < h) :
    (fullEars P r h).card ≤ 2 := by
  classical
  let s : Face G → Bool := fun f => decide (6*h ≤ height P r (corner f))
  have root : s r = false := by simp [s,root_height,show ¬6*h ≤ 0 by omega]
  have sub : fullEars P r h ⊆ lowWhites P r s (h-1) := by
    intro w hw
    obtain ⟨white,ht,high⟩ := (mem_fullEars P r).mp hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,white,?_,?_⟩
    · unfold level
      omega
    · intro f wf
      simp [root,s,high f wf]
  exact (Finset.card_le_card sub).trans
    (lowWhites_card P r sq (Branch330.full_level_boundary P r h pos))

/-- The earliest available whole-layer ear count bounds all subsequent
constant-cut high shores, with no hypothesis on their connectivity. -/
theorem original_cut_boundary_le_ear_history {s k h}
    (cut : BoundaryAt s (level P r) k) (pos : 0 < h) (le : h ≤ k+1) :
    (boundaryLength (G := G) (highShore P r s k) : ℤ) ≤
      -3 * charge P s (!s r) + 3 * ((fullEars P r h).card : ℤ) := by
  have bound := opposite_charge_bound P r cut
  have present := Finset.card_le_card (lowWhites_subset_fullEars P r cut)
  have past : (fullEars P r (k+1)).card ≤ (fullEars P r h).card := by
    have mono : ∀ j, h ≤ j → (fullEars P r j).card ≤ (fullEars P r h).card := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact (full_ears_nonincreasing P r (pos.trans_le hi)).trans ih
    exact mono _ le
  omega

/-- A previously measured level with at most one ear excludes all
subsequent original balanced cuts with a nontrivial high component and
a nontrivial complement, in the absence of a three-edge seam. -/
theorem no_balanced_original_cut_after_one_ear {s k h}
    (cut : BoundaryAt s (level P r) k) (pos : 0 < h) (le : h ≤ k+1)
    (few : (fullEars P r h).card ≤ 1) (zero : charge P s (!s r) = 0)
    (inside : largeShore (highShore P r s k))
    (outside : largeShore (fun v => !(highShore P r s k) v))
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) : False := by
  have bound := original_cut_boundary_le_ear_history P r cut pos le
  have ⟨u,_,hu,_,_⟩ := inside
  have ⟨v,_,hv,_,_⟩ := outside
  have lo := at_least_three_crossings (G := G) (highShore P r s k) ⟨u,hu⟩ ⟨v,by simpa using hv⟩
  exact noThree ⟨_,by omega,inside,outside⟩

/-- At the first positive corner threshold, exactly the root's own
centroids are excluded from the strict high side. Their two bipartition
counts agree, so the whole-layer charge is zero. -/
theorem full_level_first_charge_zero :
    charge P (fun q => decide (6 ≤ height P r (corner q))) true = 0 := by
  classical
  let s (q : Face G) := decide (6 ≤ height P r (corner q))
  have pure (x : Fin n) : Strict s true x ↔ x ∉ r.val := by
    constructor
    · intro yes xr
      have e := yes r xr
      simp [s,root_height] at e
    · intro off q xq
      have ne : q ≠ r := fun e => off (e ▸ xq)
      obtain ⟨_,_,lo⟩ := lower_incident_center P r ne
      have rem := height_mod P r (corner q)
      simp only [phase] at rem
      exact decide_eq_true (by omega)
  have all : (∑ x : Fin n, spin P x) = 0 := by
    have eq := three_times_mass P (fun _ => true)
    simp at eq
    omega
  have atRoot : (∑ x ∈ r.val.toFinset, spin P x) = 0 := by
    rw [List.sum_toFinset _ (G.facial _ (List.mem_toFinset.mp r.property)).1]
    have cnt := face_whites P r
    have splits (l : List (Fin n)) :
        (l.map (spin P)).sum = (l.length : ℤ) - 2 * ((l.filter P.part).length : ℤ) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        cases h : P.part x <;> simp [h,spin,ih] <;> omega
    rw [splits]
    omega
  have sum : charge P s true =
      (∑ x ∈ r.val.toFinset, spin P x) - ∑ x : Fin n, spin P x := by
    have rootSum : (∑ x ∈ r.val.toFinset, spin P x) =
        ∑ x : Fin n, if x ∈ r.val then spin P x else 0 := by
      rw [←Finset.sum_filter]
      congr 1
      ext x
      simp
    unfold charge
    rw [rootSum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases xr : x ∈ r.val <;> cases col : P.part x <;> simp [pure,xr,col,spin]
  simpa [atRoot,all] using sum

/-- A threshold containing at most one actual corner contains no strict
triangle because every primal vertex has three different incident faces. -/
theorem full_level_charge_zero_of_unique_corner {h : ℕ} {p : Face G}
    (unique : ∀ q : Face G, 6*h ≤ height P r (corner q) → q = p) :
    charge P (fun q => decide (6*h ≤ height P r (corner q))) true = 0 := by
  classical
  have none (x : Fin n) : ¬Strict (fun q => decide (6*h ≤ height P r (corner q))) true x := by
    intro pure
    have sub : starFaces (G := G) x ⊆ {p} := by
      intro q hq
      exact Finset.mem_singleton.mpr (unique q (of_decide_eq_true (pure q (Finset.mem_filter.mp hq).2)))
    have le := Finset.card_le_card sub
    rw [starFaces_card,Finset.card_singleton] at le
    omega
  simp [charge,none]

/-- A full level of strict difference one has an actual low ear
whenever both centroid shores are nontrivial and a three-edge seam
is forbidden. -/
theorem full_level_ear_of_difference_one {h : ℕ}
    (one : -charge P (fun q => decide (6*h ≤ height P r (corner q))) true = 1)
    (inside : largeShore (fun v => decide (h ≤ level P r v)))
    (outside : largeShore (fun v => !decide (h ≤ level P r v)))
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v)) :
    (fullEars P r h).Nonempty := by
  have mass := full_level_mass P r h
  dsimp only at mass
  rw [one] at mass
  apply Finset.card_pos.mp
  by_contra! empty
  exact noThree ⟨_,by omega,inside,outside⟩

end HeZhang.FacialMap.Sphere

#print axioms HeZhang.FacialMap.Sphere.lowWhites_subset_fullEars
#print axioms HeZhang.FacialMap.Sphere.fullEars_card_le_two
#print axioms HeZhang.FacialMap.Sphere.original_cut_boundary_le_ear_history
#print axioms HeZhang.FacialMap.Sphere.no_balanced_original_cut_after_one_ear

#print axioms HeZhang.FacialMap.Sphere.full_level_first_charge_zero
#print axioms HeZhang.FacialMap.Sphere.full_level_charge_zero_of_unique_corner

#print axioms HeZhang.FacialMap.Sphere.full_level_ear_of_difference_one
