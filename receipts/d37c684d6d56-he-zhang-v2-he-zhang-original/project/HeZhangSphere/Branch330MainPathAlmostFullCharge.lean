import HeZhangSphere.ParallelLevelCountsSlope

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem strict_threshold_black {h : ℕ} {b : Face G} {v : Fin n}
    (lev : height P r (corner b) = 6*h) (vb : v ∈ b.val) (col : P.part v = false) :
    Strict (fun f => decide (6*h ≤ height P r (corner f))) true v ↔
      6*h < height P r (center v) := by
  constructor
  · intro pure
    obtain ⟨f,vf,hf⟩ := black_has_low_corner P r col
    have hf' := of_decide_eq_true (pure f vf)
    omega
  · intro high f vf
    have hv := height_of_radius P r vb
    have hf := height_of_radius P r vf
    simp [phase,col,lev] at hv
    simp [phase,col] at hf
    exact decide_eq_true (by omega)

private theorem strict_threshold_white {h : ℕ} {b : Face G} {v : Fin n}
    (lev : height P r (corner b) = 6*h) (vb : v ∈ b.val) (col : P.part v = true) :
    Strict (fun f => decide (6*h ≤ height P r (corner f))) true v ↔
      6*h < height P r (center v) ∨ FullEar P r h v := by
  have hv := height_of_radius P r vb
  simp [phase,col,lev] at hv
  constructor
  · intro pure
    by_cases high : 6*h < height P r (center v)
    · exact Or.inl high
    · refine Or.inr ⟨col,by omega,fun f vf => ?_⟩
      have ge := of_decide_eq_true (pure f vf)
      have hf := height_of_radius P r vf
      simp [phase,col] at hf
      omega
  · rintro (high|ear) f vf
    · have hf := height_of_radius P r vf
      simp [phase,col] at hf
      exact decide_eq_true (by omega)
    · simp [ear.2.2 f vf]

/-- Deleting a regular corner of height `h` changes the whole-level
high charge by one minus the number of full ears incident to that corner. -/
theorem full_level_delete_corner_charge {h : ℕ} {b : Face G}
    (lev : height P r (corner b) = 6*h) (reg : arity P r b = 1) :
    charge P (fun f => decide (6*h ≤ height P r (corner f) ∧ f ≠ b)) true =
      charge P (fun f => decide (6*h ≤ height P r (corner f))) true + 1 -
        (((fullEars P r h).filter (fun v => v ∈ b.val)).card : ℤ) := by
  classical
  let S (f : Face G) := decide (6*h ≤ height P r (corner f))
  let T (f : Face G) := decide (6*h ≤ height P r (corner f) ∧ f ≠ b)
  let B := (highs P r b false).toFinset
  let W := (highs P r b true).toFinset
  let E := (fullEars P r h).filter (fun v => v ∈ b.val)
  have black (v : Fin n) : v ∈ B ↔ v ∈ b.val ∧ P.part v = false ∧ 6*h < height P r (center v) := by
    change v ∈ (highs P r b false).toFinset ↔ _
    rw [List.mem_toFinset,high_mem,lev]
  have white (v : Fin n) : v ∈ W ↔ v ∈ b.val ∧ P.part v = true ∧ 6*h < height P r (center v) := by
    change v ∈ (highs P r b true).toFinset ↔ _
    rw [List.mem_toFinset,high_mem,lev]
  have ear (v : Fin n) : v ∈ E ↔ FullEar P r h v ∧ v ∈ b.val := by
    simp [E,mem_fullEars]
  have pure (v : Fin n) : Strict T true v ↔ Strict S true v ∧ v ∉ b.val := by
    constructor
    · intro p
      refine ⟨fun f vf => decide_eq_true (of_decide_eq_true (p f vf)).1,fun vb => ?_⟩
      exact (of_decide_eq_true (p b vb)).2 rfl
    · rintro ⟨p,nb⟩ f vf
      apply decide_eq_true
      exact ⟨of_decide_eq_true (p f vf),fun e => nb (e ▸ vf)⟩
  have signed (v : Fin n) :
      (if Strict T true v then (if P.part v then (1 : ℤ) else -1) else 0) -
        (if Strict S true v then (if P.part v then (1 : ℤ) else -1) else 0) =
      (if v ∈ B then 1 else 0) - (if v ∈ W then 1 else 0) - (if v ∈ E then 1 else 0) := by
    by_cases vb : v ∈ b.val
    · cases col : P.part v
      · have noEar : ¬FullEar P r h v := fun e => by have := e.1; simp [col] at this
        have hv : Strict S true v ↔ 6*h < height P r (center v) :=
          strict_threshold_black P r lev vb col
        by_cases hi : 6*h < height P r (center v) <;>
          simp [pure,black,white,ear,hv,col,vb,noEar,hi]
      · have hv : Strict S true v ↔ 6*h < height P r (center v) ∨ FullEar P r h v :=
          strict_threshold_white P r lev vb col
        by_cases hi : 6*h < height P r (center v)
        · have noEar : ¬FullEar P r h v := fun e => by have := e.2.1; omega
          simp [pure,black,white,ear,hv,col,vb,hi,noEar]
        · by_cases e : FullEar P r h v <;> simp [pure,black,white,ear,hv,col,vb,hi,e]
    · simp [pure,black,white,ear,vb]
  have delta : charge P T true - charge P S true = (B.card : ℤ) - (W.card : ℤ) - (E.card : ℤ) := by
    unfold charge
    rw [←Finset.sum_sub_distrib]
    simp_rw [signed,Finset.sum_sub_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have nd := (G.facial _ (List.mem_toFinset.mp b.property)).1
  have cB : B.card = (highs P r b false).length :=
    List.toFinset_card_of_nodup (nd.filter _)
  have cW : W.card = (highs P r b true).length :=
    List.toFinset_card_of_nodup (nd.filter _)
  have cap := (caps P r b).1
  unfold arity at reg
  change charge P T true = charge P S true + 1 - (E.card : ℤ)
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.full_level_delete_corner_charge
