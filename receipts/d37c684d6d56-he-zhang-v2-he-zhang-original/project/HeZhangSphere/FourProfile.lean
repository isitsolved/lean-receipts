import HeZhangSphere.FourThin
import HeZhangSphere.Branch600ShortCut

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

theorem broad_partition {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (large : 4 < (vertices R).card) (other : 4 < (vertices (fun v => !R v)).card) :
    (broad (G := G) R).card = 2 ∧
    (broad (G := G) (fun v => !R v)).card = 2 ∧
    ∀ f ∈ mixedFaces G R, f.val.length = 6 := by
  classical
  let T (v : Fin n) := !R v
  have tf : boundaryLength (G := G) T = 4 := (reverse_boundary R).trans four
  have i := two_broad_of_large four avoid part ac bc cc large
  have j := two_broad_of_large tf (reverse_avoids avoid) part ac bc cc other
  have disj : Disjoint (broad (G := G) R) (broad (G := G) T) := by
    apply Finset.disjoint_left.mpr
    intro f h k
    have hs := (Finset.mem_filter.mp h).2
    have ks := (Finset.mem_filter.mp k).2
    have balance := reverse_sectors R f
    change sectors R f + sectors T f = _ at balance
    change sectors R f = 4 at hs
    change sectors T f = 4 at ks
    have size := (G.facial _ (List.mem_toFinset.mp f.property)).2
    omega
  have sub : broad (G := G) R ∪ broad (G := G) T ⊆ mixedFaces G R := by
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact reverse_mixed R ▸ (Finset.mem_filter.mp h).1
  have size := (curvature_of_four R four).1
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,size] at bound
  change (broad (G := G) R).card = 2 ∧ (broad (G := G) T).card = 2 ∧ _
  refine ⟨by omega,by omega,fun f h => ?_⟩
  have same := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_union_of_disjoint disj,size]; omega)
  have status := Finset.mem_union.mp (same ▸ h)
  have h' : f ∈ mixedFaces G T := reverse_mixed R ▸ h
  have total := reverse_sectors R f
  change sectors R f + sectors T f = _ at total
  have len := (G.facial _ (List.mem_toFinset.mp f.property)).2
  rcases status with hi|hi
  · have a := (Finset.mem_filter.mp hi).2
    change sectors R f = 4 at a
    have opts := sector_two_or_four (reverse_avoids avoid) part ac bc cc h'
    change sectors T f = 2 ∨ sectors T f = 4 at opts
    omega
  · have a := (Finset.mem_filter.mp hi).2
    change sectors T f = 4 at a
    have ae : sectors (fun v => !R v) f = 4 := a
    have ht := reverse_sectors R f
    rcases sector_two_or_four avoid part ac bc cc h with q|q <;> omega

def opposing (G : Map n) (R : Fin n → Bool) (B C : List (List (Fin n))) :=
  ((∀ f ∈ inClass B (mixedFaces G R), sectors R f = 4) ∧
   (∀ f ∈ inClass C (mixedFaces G R), sectors R f = 2)) ∨
  ((∀ f ∈ inClass C (mixedFaces G R), sectors R f = 4) ∧
   (∀ f ∈ inClass B (mixedFaces G R), sectors R f = 2))

private theorem low_exists_of_not_all_broad {R : Fin n → Bool}
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) {X : List (List (Fin n))}
    (no : ¬∀ f ∈ inClass X (mixedFaces G R), sectors R f = 4) :
    ∃ f ∈ inClass X (mixedFaces G R), sectors R f = 2 := by
  classical
  push_neg at no
  obtain ⟨f,hf,h⟩ := no
  exact ⟨f,hf,(sector_two_or_four avoid part ac bc cc (Finset.mem_filter.mp hf).1).resolve_right h⟩

theorem opposing_or_peel {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (large : 4 < (vertices R).card) (other : 4 < (vertices (fun v => !R v)).card)
    (separate : ¬AdjacentSquares G) :
    opposing G R B C ∨ ∃ S : Fin n → Bool, boundaryLength (G := G) S = 4 ∧
      avoidsClass (G := G) S A ∧ 4 < (vertices S).card ∧
      4 < (vertices (fun v => !S v)).card ∧ (vertices S).card < (vertices R).card := by
  classical
  have ⟨profile,_,_⟩ := broad_partition four avoid part ac bc cc large other
  obtain ⟨twoB,twoC,_⟩ := two_each_four four avoid part bc cc
  have low_other {X Y : List (List (Fin n))} (two : (inClass X (mixedFaces G R)).card = 2)
      (noSame : ∀ f ∈ inClass X (mixedFaces G R), f ∉ inClass Y (mixedFaces G R))
      (all : ∀ f ∈ inClass X (mixedFaces G R), sectors R f = 4) :
      ∀ f ∈ inClass Y (mixedFaces G R), sectors R f = 2 := by
    have sub : inClass X (mixedFaces G R) ⊆ broad R :=
      fun f h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,all f h⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    intro f h
    apply (sector_two_or_four avoid part ac bc cc (Finset.mem_filter.mp h).1).resolve_right
    intro z
    exact noSame f (eq ▸ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,z⟩ : f ∈ broad R)) h
  have sep {f : Face G} (b : f ∈ inClass B (mixedFaces G R)) (c : f ∈ inClass C (mixedFaces G R)) :
      False := (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2 _
        (List.mem_append_right A (Finset.mem_filter.mp b).2) _ (Finset.mem_filter.mp c).2 rfl
  by_cases b : ∀ f ∈ inClass B (mixedFaces G R), sectors R f = 4
  · exact Or.inl (Or.inl ⟨b,low_other twoB (fun _ h j => sep h j) b⟩)
  by_cases c : ∀ f ∈ inClass C (mixedFaces G R), sectors R f = 4
  · exact Or.inl (Or.inr ⟨c,low_other twoC (fun _ h j => sep j h) c⟩)
  obtain ⟨f,hf,fl⟩ := low_exists_of_not_all_broad avoid part ac bc cc b
  obtain ⟨g,hg,gl⟩ := low_exists_of_not_all_broad avoid part ac bc cc c
  obtain ⟨M,uses,alt⟩ := bc_matching part ac bc cc
  obtain ⟨q,qa,ports⟩ := three_ports_in_owner four avoid part ac bc cc uses alt hf hg fl gl
  obtain ⟨_,pf,pl,drops⟩ := peel_large_four_of_separation four avoid part ac separate uses alt qa ports large
  have sub : vertices (fun v => !R v) ⊆ vertices (fun v => !peel R q v) := by
    intro v hv
    have off : R v = false := by simpa [vertices] using hv
    simp [vertices,peel,off]
  exact Or.inr ⟨_,pf,peel_avoids avoid ac qa,pl,other.trans_le (Finset.card_le_card sub),drops⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.broad_partition
#print axioms HeZhang.FacialMap.Sphere.Disk.opposing_or_peel
