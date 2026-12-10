import HeZhangSphere.Branch600Peel

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold Disk Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

theorem FourSeam.not_all_low (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 0) (qc : squares C = 0)
    {R : Fin n → Bool} (h : FourSeam G A R)
    (low : ∀ g ∈ mixedFaces G R, sectors R g = 2) : False := by
  obtain ⟨M,uses,alt⟩ := bc_matching part ac bc cc
  obtain ⟨q,qa,all⟩ := low_shared_owner h.four h.bc part ac bc cc low
  have sub : leaves M R ⊆ border R M q := by
    intro v m
    obtain ⟨inside,out⟩ := (Finset.mem_filter.mp m).2
    let d := dartOf G (M.adjacent v)
    let g : Gate G R := ⟨d,mem_crossings.mpr ⟨inside,out⟩⟩
    have gate : undirected d ∈ gateEdges G R := Finset.mem_image.mpr ⟨g,by simp,rfl⟩
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (all _ gate v (dart_incident d).1 inside),inside,out⟩
  have size := Finset.card_le_card sub
  rw [leaves_count h.bc part ac uses,h.four] at size
  have step := (h.peel_three part ac qb qc uses alt qa (by omega)).1
  omega

theorem FourSeam.low_pair (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 0) (qc : squares C = 0)
    {R : Fin n → Bool} (h : FourSeam G A R) :
    ∃ b ∈ inClass B (mixedFaces G R), ∃ c ∈ inClass C (mixedFaces G R), sectors R b = 2 ∧ sectors R c = 2 := by
  classical
  have notAll : ¬∀ g ∈ mixedFaces G R, sectors R g = 4 := by
    intro all
    apply h.reverse.not_all_low part ac bc cc qb qc
    intro g m
    have eq : mixedFaces G (fun v => !R v) = mixedFaces G R := by simp [mixedFaces,Finset.union_comm]
    rw [eq] at m
    have hex := six_of_small_face part qb qc g (fun ga => avoided_pure h.bc ga m)
    have small := all g m
    have count := Finset.filter_card_add_filter_neg_card_eq_card (s := g.val.toFinset) (fun v => R v = true)
    rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,hex] at count
    have equal : sectors R g + sectors (fun v => !R v) g = 6 := by simpa [sectors] using count
    omega
  obtain ⟨twoB,twoC,_⟩ := two_each_four h.four h.bc part bc cc
  have both := uniform_broad_pair h.four h.bc part ac bc cc qb qc
  have low {X : List (List (Fin n))} (two : (inClass X (mixedFaces G R)).card = 2)
      (small : (inClass X (broad (G := G) R)).card < 2) :
      ∃ g ∈ inClass X (mixedFaces G R), sectors R g = 2 := by
    by_contra! no
    have sub : inClass X (mixedFaces G R) ⊆ inClass X (broad (G := G) R) := by
      intro g gg
      obtain ⟨m,x⟩ := Finset.mem_filter.mp gg
      have p := (sector_two_or_four h.bc part ac bc cc m).resolve_left (no g gg)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,p⟩,x⟩
    have := Finset.card_le_card sub; omega
  have small : (inClass B (broad (G := G) R)).card < 2 := by
    apply Classical.byContradiction
    intro neg
    apply notAll
    have eq {X : List (List (Fin n))} (two : (inClass X (mixedFaces G R)).card = 2)
        (ge : 2 ≤ (inClass X (broad (G := G) R)).card) :
        inClass X (broad (G := G) R) = inClass X (mixedFaces G R) := by
      apply Finset.eq_of_subset_of_card_le _ (by omega)
      intro g gm
      obtain ⟨inB,m⟩ := Finset.mem_filter.mp gm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inB).1,m⟩
    intro g gm
    have ga : g.val ∉ A := fun m => avoided_pure h.bc m gm
    rcases (show g.val ∈ B ∨ g.val ∈ C by simpa [ga] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)) with b|c
    · have m : g ∈ inClass B (mixedFaces G R) := Finset.mem_filter.mpr ⟨gm,b⟩
      rw [←eq twoB (by omega)] at m
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
    · have m : g ∈ inClass C (mixedFaces G R) := Finset.mem_filter.mpr ⟨gm,c⟩
      rw [←eq twoC (by omega)] at m
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
  obtain ⟨b,bm,bl⟩ := low twoB small
  obtain ⟨c,cm,cl⟩ := low twoC (by omega)
  exact ⟨b,bm,c,cm,bl,cl⟩

theorem no_bicolored_four (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 0) (qc : squares C = 0)
    (R : Fin n → Bool) : ¬FourSeam G A R := by
  intro h
  obtain ⟨M,uses,alt⟩ := bc_matching part ac bc cc
  generalize eq : (vertices R).card = m
  induction m using Nat.strong_induction_on generalizing R with
  | h m ih =>
    obtain ⟨b,bm,c,cm,lb,lc⟩ := h.low_pair part ac bc cc qb qc
    obtain ⟨q,qa,three⟩ := three_ports_in_owner h.four h.bc part ac bc cc uses alt bm cm lb lc
    obtain ⟨_,next,less⟩ := h.peel_three part ac qb qc uses alt qa three
    exact ih _ (less.trans_le eq.le) _ next rfl

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.no_bicolored_four
