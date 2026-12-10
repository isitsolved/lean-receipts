import HeZhangSphere.Takeover330IntegerSaddleMatching
import HeZhangSphere.Branch330IntegerLowCharge
import HeZhangSphere.ParallelSharedNineMatching

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600 Seam
open scoped Classical BigOperators
open private height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge
open private Disk.matched_mass from HeZhangSphere.ParallelSharedNineMatching

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r : Face G}

/-- The retained strict vertices of one original high component.
The same definition applies to the A and B components. -/
noncomputable def saddleStrictComponent (P : Bipartition G) (r : Face G)
    (s : Face G → Bool) (h : ℕ) (peak : Face G) (v : Fin n) : Bool :=
  decide (Strict s true v ∧ Via (fun z => 6*h < height P r z) (center v) (corner peak))

/-- The spin of a retained high component equals the number of retained
full ears matched into it. In particular the contribution can only come
through actual matching edges at the original saddle level. -/
theorem saddle_strict_component_mass {s : Face G → Bool} {h : ℕ} (peak : Face G)
    (below : ∀ g, height P r (corner g) < 6*h → s g = false)
    (M : Perfect G) (paired : ∀ v, Strict s true v → Strict s true (M.mate v)) :
    let R := saddleStrictComponent P r s h peak
    (∑ v : Fin n, if R v then spin P v else 0) =
      ((Finset.univ.filter (fun v : Fin n =>
        FullEar P r h v ∧ Strict s true v ∧ R (M.mate v) = true)).card : ℤ) := by
  classical
  let D (z : Site G) := 6*h < height P r z
  let R := saddleStrictComponent P r s h peak
  let E := Finset.univ.filter (fun v : Fin n =>
    FullEar P r h v ∧ Strict s true v ∧ R (M.mate v) = true)
  have memR {v : Fin n} : R v = true ↔ Strict s true v ∧ Via D (center v) (corner peak) := by
    simp [R,saddleStrictComponent,D]
  have neighbor {v u : Fin n} (hv : R v = true) (vu : u ∈ G.neighbors v)
      (hu : Strict s true u) (hi : h ≤ level P r u) : R u = true := by
    have path := (memR.mp hv).2
    have up : D (center u) := (height_level_high_iff P r h u).mpr hi
    exact memR.mpr ⟨hu,up,(Relation.ReflTransGen.single
      ⟨Spoke.across (G.symmetric _ _ vu),up,path.1⟩).trans path.2⟩
  have offLevel {v : Fin n} (on : R v = true) (off : R (M.mate v) = false) :
      level P r (M.mate v) < h :=
    Nat.lt_of_not_ge (fun hi => Bool.false_ne_true (off.symm.trans
      (neighbor on (M.adjacent v) (paired v (memR.mp on).1) hi)))
  have gate {v : Fin n} (on : R v = true) (off : R (M.mate v) = false) :
      P.part v = false ∧ M.mate v ∈ E := by
    have strict := paired v (memR.mp on).1
    have low := offLevel on off
    obtain ⟨ear,_,black,_,_⟩ := saddle_low_vertex_matches_on_layer below M paired strict low
    rw [M.invol] at black
    exact ⟨black,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ear,strict,by simpa [M.invol] using on⟩⟩
  let mate : Fin n ↪ Fin n := ⟨M.mate,fun x y eq => by simpa only [M.invol] using congrArg M.mate eq⟩
  have eqSets : (matchingPorts R M).map mate = E := by
    ext v
    constructor
    · rintro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
      exact (gate on (by simpa using off)).2
    · intro hv
      obtain ⟨_,ear,_,on⟩ := Finset.mem_filter.mp hv
      have low : ¬D (center v) := by
        have heightEq := ear.2.1
        unfold D
        omega
      have off : R v = false := Bool.eq_false_iff.mpr (fun hit => low (memR.mp hit).2.1)
      have port : M.mate v ∈ matchingPorts R M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr
          ⟨on,by simpa [M.invol] using off⟩⟩
      exact Finset.mem_map.mpr ⟨M.mate v,port,M.invol v⟩
  change (∑ v : Fin n, if R v then spin P v else 0) = (E.card : ℤ)
  rw [←eqSets,Finset.card_map,Disk.matched_mass P R M,←Finset.sum_filter]
  change (∑ v ∈ matchingPorts R M, spin P v) = ((matchingPorts R M).card : ℤ)
  trans ∑ _v ∈ matchingPorts R M, (1 : ℤ)
  · apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨on,off⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hv).2
    simp [spin,(gate on (by simpa using off)).1]
  · simp

/-- The two original high components and the strict full ears account
for every strict vertex on the peak shore. -/
theorem IntegerPeakPair.saddle_charge_split {t : Face G} {A B : List (List (Fin n))}
    (peaks : IntegerPeakPair P r t A B) {s : Face G → Bool} {h : ℕ}
    (atSaddle : 6*h = height P r (corner t))
    (below : ∀ g, height P r (corner g) < 6*h → s g = false) :
    let RA := saddleStrictComponent P r s h peaks.aPeak
    let RB := saddleStrictComponent P r s h peaks.bPeak
    charge P s true =
      ((Finset.univ.filter (fun v : Fin n => FullEar P r h v ∧ Strict s true v)).card : ℤ) -
      (∑ v : Fin n, if RA v then spin P v else 0) -
      (∑ v : Fin n, if RB v then spin P v else 0) := by
  classical
  let RA := saddleStrictComponent P r s h peaks.aPeak
  let RB := saddleStrictComponent P r s h peaks.bPeak
  let D (z : Site G) := 6*h < height P r z
  let E (v : Fin n) := FullEar P r h v ∧ Strict s true v
  have count : ((Finset.univ.filter E).card : ℤ) = ∑ v : Fin n, if E v then 1 else 0 := by
    rw [←Finset.sum_filter]
    simp
  change charge P s true = ((Finset.univ.filter E).card : ℤ) -
    (∑ v : Fin n, if RA v then spin P v else 0) -
    (∑ v : Fin n, if RB v then spin P v else 0)
  rw [count,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  unfold charge
  apply Finset.sum_congr rfl
  intro v _
  by_cases pure : Strict s true v
  · have onFull : Strict (fun g => decide (6*h ≤ height P r (corner g))) true v := by
      intro g vg
      exact decide_eq_true (le_of_not_gt (fun lt =>
        Bool.false_ne_true ((below g lt).symm.trans (pure g vg))))
    rcases (full_level_strict_iff P r h v |>.mp onFull) with high|ear
    · have hi : D (center v) := (height_level_high_iff P r h v).mpr high
      have noEar : ¬FullEar P r h v := fun e => by have := e.2.1; unfold D at hi; omega
      have peaksCover : Via D (center v) (corner peaks.aPeak) ∨
          Via D (center v) (corner peaks.bPeak) := by
        simpa [D,atSaddle] using peaks.cover (center v) (atSaddle ▸ hi)
      have disjoint (a : Via D (center v) (corner peaks.aPeak))
          (b : Via D (center v) (corner peaks.bPeak)) : False := by
        have back := via_symm a
        have both : Via D (corner peaks.aPeak) (corner peaks.bPeak) :=
          ⟨back.1,back.2.trans b.2⟩
        apply peaks.separate
        simpa [D,atSaddle] using both
      rcases peaksCover with a|b
      · have banB : ¬Via D (center v) (corner peaks.bPeak) := disjoint a
        simp only [D] at a banB
        cases color : P.part v <;> simp [E,RA,RB,saddleStrictComponent,pure,noEar,a,banB,spin,color]
      · have banA : ¬Via D (center v) (corner peaks.aPeak) := fun a => disjoint a b
        simp only [D] at b banA
        cases color : P.part v <;> simp [E,RA,RB,saddleStrictComponent,pure,noEar,b,banA,spin,color]
    · have low : ¬D (center v) := by have := ear.2.1; unfold D; omega
      have noPath (g : Face G) : ¬Via D (center v) (corner g) := fun path => low path.1
      simp only [D] at noPath
      simp [E,RA,RB,saddleStrictComponent,pure,ear,noPath,ear.1]
  · simp [E,RA,RB,saddleStrictComponent,pure]

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_strict_component_mass

#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.saddle_charge_split
