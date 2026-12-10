import HeZhangSphere.Branch222RelayConstruction
import HeZhangSphere.Branch222Adjacent
import HeZhangSphere.Branch222AdjacentComplete
import HeZhangSphere.Branch222AdjacentProfile
import HeZhangSphere.Branch222Cap
import HeZhangSphere.Branch222Components
import HeZhangSphere.Branch222Cover
import HeZhangSphere.Branch222DoubleCut
import HeZhangSphere.Branch222Exits
import HeZhangSphere.Branch222FractionalCutAssembly
import HeZhangSphere.Branch222Index
import HeZhangSphere.Branch222IntegerJoin
import HeZhangSphere.Branch222IntegerTerminalCap
import HeZhangSphere.Branch222IntegerTerminalNine
import HeZhangSphere.Branch222IntegerTerminalLower
import HeZhangSphere.Branch222Residue
import HeZhangSphere.Branch222RestoredCharge
import HeZhangSphere.Branch222Routing
import HeZhangSphere.Branch222Stopped
import HeZhangSphere.Branch222Small
import HeZhangSphere.Branch222Third
import HeZhangSphere.Branch222TerminalGap
import HeZhangSphere.Parallel222DoubleExact

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- The adjacent cone branch and every nontrivial three-edge seam are
closed. The remaining case is exactly the isolated no-seam case. -/
theorem exact_or_isolated : cfSize G (2*A.length+B.length) ∨
    (¬Disk.AdjacentSquares G ∧ ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) := by
  by_cases adj : Disk.AdjacentSquares G
  · exact Or.inl (adjacent_squares part ac bc cc qa qb qc adj)
  by_cases seam : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)
  · obtain ⟨R,length,big,small⟩ := seam
    exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R length big small)
  exact Or.inr ⟨adj,seam⟩

/-- Closed forcing subcases of the balanced branch. -/
theorem cap_or_seam (h : (∃ x : Fin n, ∀ g : Face G, x ∈ g.val → g.val.length = 4) ∨
    ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) :
    cfSize G (2*A.length+B.length) := by
  rcases h with ⟨x,h⟩|⟨R,big,l,r⟩
  · exact three_square_root part ac bc cc qa qb qc x h
  · exact nontrivial_three_cut part ac bc cc qa qb qc R big l r

/-- For one fractional saddle, both residues yield an actual binary
potential with the target support and with exactly unit occupancy at each
face. The root and the bipartition are constructed from the input. -/
theorem single_fractional_construction :
    ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧
      (saddles P r = ∅ → (∃! w : Fin n, Branch330.Critical P r (center w)) →
        ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
          ∀ g : Face G, occupancyQ P f g = 1) := by
  obtain ⟨P⟩ := bipartition G
  obtain ⟨r,ra,sq⟩ := a_source (G := G) part qa
  refine ⟨P,r,ra,sq,?_⟩
  rintro none ⟨w,crit,single⟩
  rcases crit with ⟨q,h⟩|⟨u,b,s,h⟩
  · exact single_third_unit P r part ac bc cc qa qb qc h ra sq none single
  · obtain ⟨f,bin,cost,occ,_⟩ := single_two_thirds_unit P r part ac bc cc qa qb qc h ra sq none single
    exact ⟨f,bin,cost,occ⟩

/-- Exhaustive routing for any square source in the supplied A class.
The only alternative to an explicit potential is a pair of actual mixed
saddles with a shared fractional endpoint and separate B/C endpoints. -/
theorem balanced_routing (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1) ∨
    (saddles P r = ∅ ∧ ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧
      Branch330.Critical P r (center u) ∧ Branch330.Critical P r (center v) ∧
      p.val ∈ B ∧ t.val ∈ C ∧ p ≠ t ∧ MixedExit P r u p w ∧ MixedExit P r v t w) := by
  rcases balanced_source_geometry part ac bc cc qa qb qc P r ra sq with
    (⟨_,saddle,_⟩|⟨_,_,_,saddle,_⟩|⟨_,_,_,exit⟩|⟨none,v,u,w,p,t,diff,first,second,pb,tc,pt,left,right⟩)
  · exact Or.inl (any_integer_construction P r part ac bc cc qa qb qc ra sq saddle)
  · exact Or.inl (any_integer_construction P r part ac bc cc qa qb qc ra sq saddle)
  · exact Or.inl (exit.unit_support P r)
  · exact Or.inr ⟨none,v,u,w,p,t,diff,first,second,pb,tc,pt,left,right⟩

/-- Construct the exact-size unit potential from every actual square
source. For a shared fractional peak, the support is obtained by all
three explicit relay paths. -/
theorem any_square_construction (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    ∃ f : Fin n → ℚ, Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 := by
  rcases balanced_routing part ac bc cc qa qb qc P r ra sq with direct | relay
  · exact direct
  · obtain ⟨none,u,v,w,p,t,_,_,_,pb,tc,_,left,right⟩ := relay
    obtain ⟨f,_,_,_,bin,cost,occ,_⟩ :=
      traced_mixed_relay_construction P r part ac bc cc qa qb qc ra sq none pb tc left right
    exact ⟨f,bin,cost,occ⟩

/-- The actual square source reduces the isolated balanced problem to
simultaneous integer saddles or an actual fractional exit. -/
theorem exact_or_remaining_source_geometry :
    cfSize G (2*A.length+B.length) ∨
    (¬Disk.AdjacentSquares G ∧
      (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
        largeShore R ∧ largeShore (fun x => !R x)) ∧
      ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧
        ((∃ t u : Face G, t ≠ u ∧ 2 ≤ arity P r t ∧ 2 ≤ arity P r u ∧
          height P r (corner t) = height P r (corner u)) ∨
        (saddles P r = ∅ ∧
          ((∃ v : Fin n, Branch330.Critical P r (center v) ∧ CommonExit P r v (2*A.length+B.length)) ∨
           (∃ (v u w : Fin n) (p t : Face G), v ≠ u ∧ p.val ∈ B ∧ t.val ∈ C ∧
             MixedExit P r v p w ∧ MixedExit P r u t w))))) := by
  rcases exact_or_isolated part ac bc cc qa qb qc with done|⟨separated,noThree⟩
  · exact Or.inl done
  obtain ⟨P⟩ := bipartition G
  obtain ⟨r,ra,sq⟩ := a_source (G := G) part qa
  rcases balanced_source_geometry part ac bc cc qa qb qc P r ra sq with
    ⟨t,sd,unique⟩|⟨t,u,ne,first,second⟩|⟨none,v,critical,exit⟩|⟨none,v,u,w,p,t,ne,_,_,pb,tc,_,first,second⟩
  · exact Or.inl (isolated_unique_integer_upper P r part ac bc cc qa qb qc ra sq separated sd unique)
  · by_cases same : height P r (corner t) = height P r (corner u)
    · exact Or.inr ⟨separated,noThree,P,r,ra,sq,.inl ⟨t,u,ne,first,second,same⟩⟩
    · exact Or.inl (different_height_integer_exact P r part ac bc cc qa qb qc ra sq first second same)
  · exact Or.inr ⟨separated,noThree,P,r,ra,sq,.inr ⟨none,.inl ⟨v,critical,exit⟩⟩⟩
  · exact Or.inr ⟨separated,noThree,P,r,ra,sq,.inr ⟨none,.inr ⟨v,u,w,p,t,ne,pb,tc,first,second⟩⟩⟩

#print axioms any_square_construction
#print axioms exact_or_remaining_source_geometry
#print axioms balanced_routing
#print axioms cap_or_seam
#print axioms exact_or_isolated
#print axioms single_fractional_construction
#print axioms two_edges_per_face
end HeZhang.FacialMap.Sphere.Branch222
