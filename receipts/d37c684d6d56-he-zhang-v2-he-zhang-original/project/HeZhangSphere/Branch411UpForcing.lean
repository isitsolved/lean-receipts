import HeZhangSphere.Branch411UpGate
import HeZhangSphere.Branch411Separated

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem upward_cut_seam (ra : r.val ∈ A) (sq : r.val.length = 4)
    {f : Fin n → ℚ} (rep : UpRepair P r f) {x : Fin n} (xr : x ∈ r.val) (white : P.part x = true)
    {s : Face G → Bool} {k : ℕ} (h : BalancedLevel P r s f x x k) :
    FourSeam G A (pureShore s (!s r)) := by
  classical
  let R := highPart (corrected P r f) s (!s r) k
  let S := pureShore s (!s r)
  have faces := rep.shore_faces P r h
  have large := large_high P r part ac bc cc qa qb qc sq h.yes h.no (h.zero _) faces
  have mass := rep.plateau_mass P r h.cut (h.zero _)
  have width := rep.plateau_width P r sq h.cut
  have six : boundaryLength (G := G) R = 6 := by
    change 3 < boundaryLength (G := G) R at large
    change (boundaryLength (G := G) R : ℤ) = _ at mass
    omega
  obtain ⟨four,avoid⟩ := up_bicolored_four P r part ac bc cc ra rep sq h six
  have spinTotal : (∑ v : Fin n, if R v then spin P v else 0) = 2 := by
    have m := three_times_mass P R
    conv_rhs at m => rw [←Finset.sum_filter]
    have black (d : Dart G) (hd : d ∈ crossings (G := G) R) : spin P d.val.1 = 1 := by
      obtain ⟨src,dst⟩ := mem_crossings.mp hd
      simp [spin,(rep.gate_order P r h (adjacent G d) src dst).1]
    change 3*(∑ v : Fin n, if R v then spin P v else 0) = ∑ d ∈ crossings (G := G) R, spin P d.val.1 at m
    rw [Finset.sum_congr rfl black] at m
    change 3*(∑ v : Fin n, if R v then spin P v else 0) = ∑ _ ∈ crossings (G := G) R, 1 at m
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at m
    change 3*(∑ v : Fin n, if R v then spin P v else 0) = (boundaryLength (G := G) R : ℤ) at m
    omega
  have inside : 4 < (Seam.vertices S).card := by
    apply Classical.byContradiction
    intro notLarge
    have small := le_of_not_gt notLarge
    obtain ⟨g,sg⟩ : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> first | exact h.yes | exact h.no
    obtain ⟨v,_,hv⟩ := (faces g).mp sg
    obtain ⟨q,qa',vq⟩ := Disk.class_owner part ac v
    have sub : q.val.toFinset ⊆ Seam.vertices S := by
      intro w hw
      have sw : S w = true := (class_uniform avoid qa' (List.mem_toFinset.mp hw) vq).trans
        (decide_eq_true (of_decide_eq_true hv).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sw⟩
    have ⟨nd,len⟩ := G.facial q.val (List.mem_toFinset.mp q.property)
    have cap := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at cap
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd]; rcases len with h|h <;> omega)
    have massQ : faceMass P R q.val = 2 := by
      unfold faceMass
      rw [←List.sum_toFinset _ nd,←spinTotal]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ notIn
      have rw' : R w = false := by
        cases h' : R w
        · rfl
        · exact False.elim (notIn (eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (of_decide_eq_true h').2⟩))
      simp [rw']
    obtain ⟨sum,capR⟩ := rep.rim_count P r h q
    change (rimSize R q : ℚ) = 2*occupancyQ P (indicator R) q at sum
    have occ : occupancyQ P (indicator R) q = 2 := by rw [←mass_cast,massQ]; norm_num
    rw [occ] at sum
    change (rimSize R q : ℚ) ≤ 2*occupancyQ P f q at capR
    rw [rep.regular] at capR
    split at capR <;> linarith
  have root : Strict s (s r) x := by
    let mark (v : Fin n) : ℕ := if v = x then 1 else 0
    have flat : BoundaryAt s mark 0 := by
      intro e d
      have no : ¬atVertex x e := by
        intro inc
        apply d (h.sealed e (Finset.mem_filter.mpr ⟨by simp,?_⟩))
        simp only [anchoredPotential,anchor_load,if_pos inc]
        rcases rep.binary e with z|z <;> rw [z] <;> positivity
      simp [mark,(not_or.mp no).1,(not_or.mp no).2]
    exact strict_off_level flat (by simp [mark] : mark x ≠ 0) xr
  exact ⟨four,avoid,inside,root_anchor_outside P r sq xr white root⟩

theorem upward_or_adjacent (ra : r.val ∈ A) (sq : r.val.length = 4)
    (exits : ∀ q, 2 ≤ arity P r q → ∃ b p w, Lands P r q b (.integer p w)) :
    cfSize G (2*A.length+B.length) ∨ Disk.AdjacentSquares G := by
  classical
  obtain ⟨f,rep⟩ := upward_repair P r part ac bc cc qa qb qc ra sq exits
  obtain ⟨x,a,d,b,xr,white,xa,xd,xb,base,ma,md,ad,_⟩ := square_anchor P r sq
  let U := supp P (anchorPotential P f x)
  have pos (e) : 0 ≤ load P f e := by rcases rep.binary e with h|h <;> simp [h]
  have orig {e} (inc : atVertex x e) : e ∈ supp P f ↔ e ∈ Finset.univ.filter (selected P r) := by
    have loadEq := rep.anchors e ⟨x,inc,xr⟩
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,loadEq]
    change 0 < load P (fun x => (level P r x : ℚ)) e ↔ _
    rw [height_load]
    split <;> simp_all
  have missingA : a ∉ supp P f := fun h => ma ((orig xa).mp h)
  have missingD : d ∉ supp P f := fun h => md ((orig xd).mp h)
  have outer : a ∉ insert d (supp P f) := by simp [ad,missingA]
  have eq : U = insert a (insert d (supp P f)) := attach_star P pos xa xd xb missingA missingD ((orig xb).mpr base) ad
  have initialCard := congrArg Finset.card (Branch222.initial_support P r)
  change (supp P (Branch600.initial P r)).card = _ at initialCard
  have size : U.card = 2*A.length+B.length := by
    rw [eq,Finset.card_insert_of_not_mem outer,Finset.card_insert_of_not_mem missingD,rep.size,initialCard]
    exact (exact_point_profile P r part ac bc cc qa qb qc ra sq).2.2.2
  by_cases good : forcing G (primalEdges G U)
  · left
    exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges] using size,fun e he => by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
        exact ⟨v.property,adjacent G v.val⟩,good⟩
  · obtain ⟨s,k,h⟩ := rep.failure_level P r good
    exact Or.inr (Disk.adjacent_squares_of_four_seam part ac bc cc
      (upward_cut_seam P r part ac bc cc qa qb qc ra sq rep xr white h))

theorem two_integer_separated (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (separate : ¬Disk.AdjacentSquares G) : cfSize G (2*A.length+B.length) := by
  apply (upward_or_adjacent P r part ac bc cc qa qb qc ra sq ?_).resolve_right separate
  intro w ws
  by_cases wq : w = q
  · subst w
    exact integer_exit P r part ac bc cc qa qb qc ra sq qs ts qt
  · exact integer_exit P r part ac bc cc qa qb qc ra sq ws qs wq

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.upward_cut_seam
#print axioms HeZhang.FacialMap.Sphere.Branch411.upward_or_adjacent
#print axioms HeZhang.FacialMap.Sphere.Branch411.two_integer_separated
