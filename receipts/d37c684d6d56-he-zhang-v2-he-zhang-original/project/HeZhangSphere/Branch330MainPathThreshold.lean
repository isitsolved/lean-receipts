import HeZhangSphere.Branch330MainPath
import HeZhangSphere.SixLevel

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n}

/-- The actual ordered faces have nondecreasing distances from the source. -/
theorem LayerLinks.height_sorted {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) :
    d.faces.Pairwise (fun a b => height P r (corner a) ≤ height P r (corner b)) := by
  let R (a b : Face G) := height P r (corner a) ≤ height P r (corner b)
  let pieces : List (List (Face G)) := List.ofFn (fun j : Fin k => (d.opened j).faces)
  have middle : pieces.flatten.Pairwise R := by
    apply List.pairwise_flatten.mpr
    constructor
    · intro l lm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp lm
      apply List.pairwise_iff_getElem.mpr
      intro s t hs ht st
      have hs' := (d.opened i).complete _ |>.mp (List.getElem_mem hs)
      have ht' := (d.opened i).complete _ |>.mp (List.getElem_mem ht)
      change _ ≤ _
      rw [hs',ht']
    · apply List.pairwise_ofFn.mpr
      intro i j ij a am b bm
      have aa := (d.opened i).complete a |>.mp am
      have bb := (d.opened j).complete b |>.mp bm
      change _ ≤ _
      rw [aa,bb]
      have h : i.val < j.val := ij
      omega
  change (([r] ++ pieces.flatten) ++ [p]).Pairwise R
  apply List.pairwise_append.mpr
  refine ⟨?_,by simp,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨by simp,middle,?_⟩
    intro a am b _
    have ar : a = r := by simpa using am
    change _ ≤ _
    rw [ar,d.rootLevel]
    exact Nat.zero_le _
  · intro a _ b bm
    have bp : b = p := by simpa using bm
    change _ ≤ _
    rw [bp,d.peakLevel]
    exact d.belowPeak a

theorem reverse_main_charge (P : Bipartition G) (s : Face G → Bool) (b : Bool) :
    charge (reverseMainOrientation P) s b = -charge P s b := by
  classical
  unfold charge
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases p : Strict s b x <;> cases e : P.part x <;> simp [reverseMainOrientation,p,e]

/-- A cut along the spanning order contains every face strictly above
its cutoff height, no face strictly below it, and the final portion of
one actual integer layer. -/
theorem LayerLinks.cut_in_one_layer {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    {t : ℕ} (t0 : 0 < t) (tm : t < d.faces.length-1) :
    ∃ j : Fin k, (∀ g : Face G, path.suffix t g = true ↔
      6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val)) ∧
      ∃ g ∈ (d.opened j).faces, (path.rank g).val = t := by
  classical
  obtain ⟨_,span,_,root,peak⟩ := d.spanning_list
  let f := d.faces[t]'(by omega)
  have fr := rank t (by omega)
  change (path.rank f).val = t at fr
  have rootNat : (path.rank r).val = 0 := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at root
    have rf := Option.some.inj root
    exact (congrArg (fun g => (path.rank g).val) rf).symm.trans (rank 0 (by omega))
  have peakNat : (path.rank p).val = d.faces.length-1 := by
    have nl : d.faces ≠ [] := by intro e; simp [e] at tm
    rw [List.getLast?_eq_getLast nl,List.getLast_eq_getElem] at peak
    have pf := Option.some.inj peak
    exact (congrArg (fun g => (path.rank g).val) pf).symm.trans (rank _ (by omega))
  have fnr : f ≠ r := by
    intro e; rw [e,rootNat] at fr; omega
  have fnp : f ≠ p := by
    intro e; rw [e,peakNat] at fr; omega
  have fMid : f ∈ (List.ofFn (fun i : Fin k => (d.opened i).faces)).flatten := by
    have fm := span f
    simpa [LayerLinks.faces,fnr,fnp] using fm
  obtain ⟨l,lm,fl⟩ := List.mem_flatten.mp fMid
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp lm
  have fh := (d.opened j).complete f |>.mp fl
  refine ⟨j,fun g => ?_,f,fl,fr⟩
  obtain ⟨i,hi,gi⟩ := List.mem_iff_getElem.mp (span g)
  have ir : (path.rank g).val = i := gi ▸ rank i hi
  have ord := List.pairwise_iff_getElem.mp d.height_sorted
  have greater : t < i → height P r (corner f) ≤ height P r (corner g) := fun le =>
    gi ▸ ord t i (by omega) hi le
  have smaller : i < t → height P r (corner g) ≤ height P r (corner f) := fun lt =>
    gi ▸ ord i t hi (by omega) lt
  have same : t = i → height P r (corner f) = height P r (corner g) := by
    intro e
    have fg : f = g := path.rank.injective (Fin.ext (fr.trans (e.trans ir.symm)))
    rw [fg]
  simp only [EndPath.suffix,decide_eq_true_eq,ir]
  constructor
  · intro le
    have hle : height P r (corner f) ≤ height P r (corner g) := by
      rcases eq_or_lt_of_le le with e|lt
      · exact (same e).le
      · exact greater lt
    rw [fh] at hle
    rcases eq_or_lt_of_le hle with e|lt
    · exact Or.inr ⟨(d.opened j).complete g |>.mpr e.symm,le⟩
    · exact Or.inl lt
  · rintro (less|⟨_,le⟩)
    · exact le_of_not_gt (fun lt => by have e := smaller lt; omega)
    · exact le

/-- Failure of the saddle-free augmented path is reduced to a signed
charge on a single sliced layer of the original distance. -/
theorem LayerLinks.failure_in_one_layer {P Q : Bipartition G} {r p : Face G} {k : ℕ}
    (d : LayerLinks P Q r p k) (path : EndPath Q (d.faces.length-1))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (rank : ∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qc : squares C = 0)
    (fail : ¬ forcing G (primalEdges G path.arcs)) :
    ∃ (t : ℕ) (j : Fin k), 4 ≤ t ∧ t+3 ≤ d.faces.length-1 ∧
      (∀ g : Face G, path.suffix t g = true ↔ 6*(j.val+1) < height P r (corner g) ∨
        (g ∈ (d.opened j).faces ∧ t ≤ (path.rank g).val)) ∧
      (∃ g ∈ (d.opened j).faces, (path.rank g).val = t) ∧
      ∀ b, charge P (path.suffix t) b = 0 := by
  obtain ⟨t,t0,tm,zero⟩ := path.failure_threshold part ac bc cc qa qc fail
  obtain ⟨j,cut,tip⟩ := d.cut_in_one_layer path rank (t := t) (by omega) (by omega)
  refine ⟨t,j,t0,tm,cut,tip,fun b => ?_⟩
  have h := zero b
  rcases orient with rfl|rfl
  · exact h
  · rw [reverse_main_charge] at h
    omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.height_sorted
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.cut_in_one_layer
#print axioms HeZhang.FacialMap.Sphere.Branch330.LayerLinks.failure_in_one_layer
