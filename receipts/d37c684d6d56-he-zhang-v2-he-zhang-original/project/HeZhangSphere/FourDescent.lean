import HeZhangSphere.PatchStep

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem reverse_avoids {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A) :
    avoidsClass (G := G) (fun v => !R v) A := fun e h =>
  avoid e ((gateEdges_iff e).2 (fun eq => (gateEdges_iff e).1 h (congrArg Bool.not eq)))

theorem reverse_mixed (R : Fin n → Bool) : mixedFaces G (fun v => !R v) = mixedFaces G R := by
  unfold mixedFaces
  simp [Finset.union_comm]

theorem reverse_sectors (R : Fin n → Bool) (g : Face G) :
    sectors R g + sectors (fun v => !R v) g = g.val.length := by
  have eq := Finset.filter_card_add_filter_neg_card_eq_card (s := g.val.toFinset) (fun v => R v = true)
  simpa [sectors,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1] using eq

theorem thin_or_thick {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) (qb : squares B = 0) (qc : squares C = 0) :
    (∃ f ∈ inClass B (mixedFaces G R), ∃ g ∈ inClass C (mixedFaces G R), sectors R f = 2 ∧ sectors R g = 2) ∨
      ∀ f ∈ mixedFaces G R, sectors R f = 4 := by
  classical
  obtain ⟨twoB,twoC,_⟩ := two_each_four four avoid part bc cc
  have same := uniform_broad_pair four avoid part ac bc cc qb qc
  let thick (X : List (List (Fin n))) := (inClass X (broad (G := G) R)).card
  have sub (X : List (List (Fin n))) : inClass X (broad (G := G) R) ⊆ inClass X (mixedFaces G R) :=
    fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have all {X : List (List (Fin n))} (two : (inClass X (mixedFaces G R)).card = 2) :
      thick X = 2 ↔ ∀ f ∈ inClass X (mixedFaces G R), sectors R f = 4 := by
    constructor
    · intro full f hf
      have eq := Finset.eq_of_subset_of_card_le (sub X) (show _ ≤ _ from two.trans_le full.ge)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (eq ▸ hf : f ∈ inClass X (broad R))).1).2
    · intro h
      have eq := Finset.Subset.antisymm (sub X) (fun f hf => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,h f hf⟩,(Finset.mem_filter.mp hf).2⟩)
      exact (congrArg Finset.card eq).trans two
  by_cases full : thick B = 2
  · right
    have fullC : thick C = 2 := same.symm.trans full
    intro f hf
    have fa : f.val ∉ A := fun h => avoided_pure avoid h hf
    rcases (show f.val ∈ B ∨ f.val ∈ C by simpa [fa] using part.mem_iff.mpr (List.mem_toFinset.mp f.property)) with b|c
    · exact (all twoB).mp full _ (Finset.mem_filter.mpr ⟨hf,b⟩)
    · exact (all twoC).mp fullC _ (Finset.mem_filter.mpr ⟨hf,c⟩)
  · left
    have one {X : List (List (Fin n))} (two : (inClass X (mixedFaces G R)).card = 2) (small : thick X ≠ 2) :
        ∃ f ∈ inClass X (mixedFaces G R), sectors R f = 2 := by
      have no := mt (all two).2 small
      push_neg at no
      obtain ⟨f,hf,bad⟩ := no
      exact ⟨f,hf,(sector_two_or_four avoid part ac bc cc (Finset.mem_filter.mp hf).1).resolve_right bad⟩
    obtain ⟨f,hf,t⟩ := one twoB full
    obtain ⟨g,hg,s⟩ := one twoC (fun eq => full (same.trans eq))
    exact ⟨f,hf,g,hg,t,s⟩

theorem thin_all_four {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A)
    (bc : CoversOnce B) (cc : CoversOnce C) {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x))
    (low : ∀ f ∈ mixedFaces G R, sectors R f = 2) :
    ∃ q : Face G, q.val ∈ A ∧ (border R M q).card = 4 := by
  obtain ⟨q,qa,all⟩ := low_shared_owner four avoid part ac bc cc low
  have eq : border R M q = leaves M R := by
    ext v
    constructor
    · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro hit
      obtain ⟨rv,mv⟩ := (Finset.mem_filter.mp hit).2
      let d := dartOf G (M.adjacent v)
      let z : Gate G R := ⟨d,mem_crossings.mpr ⟨rv,mv⟩⟩
      have he : undirected d ∈ gateEdges G R := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (all _ he v (dart_incident d).1 rv),rv,mv⟩
  exact ⟨q,qa,eq ▸ (leaves_count avoid part ac uses).trans four⟩

/-- If every square belongs to the avoided color, each bicolored four-cut
has a four-vertex shore. Proved by descent on an actual shore, without
assuming a description of the pieces. -/
theorem uniform_four_cap (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B)
    (cc : CoversOnce C) (qb : squares B = 0) (qc : squares C = 0)
    (R : Fin n → Bool) (four : boundaryLength (G := G) R = 4) (avoid : avoidsClass (G := G) R A) :
    (vertices R).card ≤ 4 ∨ (vertices (fun v => !R v)).card ≤ 4 := by
  classical
  by_contra! big
  obtain ⟨M,uses,alt⟩ := bc_matching part ac bc cc
  have hex (g : Face G) (ga : g.val ∉ A) : g.val.length = 6 := by
    rcases (G.facial _ (List.mem_toFinset.mp g.property)).2 with h|h
    · have no {X : List (List (Fin n))} (sx : squares X = 0) : g.val ∉ X := by
        intro mem; have bad := List.countP_eq_zero.mp sx _ mem; simp [h] at bad
      have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
      simp [ga,no qb,no qc] at mem
    · exact h
  have descend (k : ℕ) (R : Fin n → Bool) (size : (vertices R).card = k)
      (four : boundaryLength (G := G) R = 4) (avoid : avoidsClass (G := G) R A)
      (big : 4 < (vertices R).card) (other : 4 < (vertices (fun v => !R v)).card) : False := by
    induction k using Nat.strong_induction_on generalizing R with
    | h k ih =>
      rcases thin_or_thick four avoid part ac bc cc qb qc with ⟨f,hf,g,hg,s,t⟩|all
      · obtain ⟨q,qa,bound⟩ := three_ports_in_owner four avoid part ac bc cc uses alt hf hg s t
        obtain ⟨_,next,large,lt⟩ := peel_large_four four avoid part ac uses alt qa bound big hex
        have sub : vertices (fun v => !R v) ⊆ vertices (fun v => !peel R q v) := by
          intro v hv
          have off : R v = false := by simpa [vertices] using hv
          simp [vertices,peel,off]
        exact ih _ (lt.trans_le size.le) _ rfl next (peel_avoids avoid ac qa) large
          (other.trans_le (Finset.card_le_card sub))
      · let T (v : Fin n) := !R v
        have next : boundaryLength (G := G) T = 4 := (reverse_boundary R).trans four
        have off := reverse_avoids avoid
        have low (f : Face G) (mf : f ∈ mixedFaces G T) : sectors T f = 2 := by
          have hf : f ∈ mixedFaces G R := reverse_mixed R ▸ mf
          have fa : f.val ∉ A := fun h => avoided_pure avoid h hf
          have l := hex f fa
          have a := all f hf
          have b := reverse_sectors R f
          change sectors R f + sectors T f = _ at b
          omega
        obtain ⟨q,qa,b⟩ := thin_all_four next off part ac bc cc uses low
        have bad := (peel_large_four next off part ac uses alt qa (by omega) other hex).1
        omega
  exact descend _ R rfl four avoid big.1 big.2

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.uniform_four_cap
