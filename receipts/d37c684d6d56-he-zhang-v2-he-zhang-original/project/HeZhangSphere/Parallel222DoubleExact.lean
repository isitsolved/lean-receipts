import HeZhangSphere.Parallel222DoubleReduce
import HeZhangSphere.Parallel222DoubleUpperBridge
import HeZhangSphere.Branch222AdjacentComplete

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two integer saddles at different heights give the exact forcing
budget in the isolated balanced class. -/
theorem different_height_integer_saddles
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (order : height P r (corner q) < height P r (corner t)) :
    cfSize G (2*A.length+B.length) := by
  classical
  by_cases hasThree : ∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)
  · obtain ⟨R,three,large,other⟩ := hasThree
    exact nontrivial_three_cut part ac bc cc qa qb qc R three large other
  have qt : q ≠ t := fun e => order.ne (congrArg (fun g => height P r (corner g)) e)
  rcases double_integer_matched_cut_reduction P r part ac bc cc qa qb qc ra sq separated hasThree
      qs ts qt order.le with done|⟨k,K,f,h,M,s,rep,bands,bh,first,below,unit,flat,zero,matched,tallies,⟨v,pure⟩,next⟩
  · exact done
  have mod := height_mod P r (corner q)
  simp only [phase] at mod
  have qK : height P r (corner q) ≤ 6*K := by omega
  have inwardFlat := joined_cut_at_or_above_descent P r rep qs order.le below bands qK flat
  have rootBand (x : Fin n) (hx : level P r x = 0) : h x = initial P r x := below x (by omega)
  have start := first
  unfold FirstInwardBand at start
  have div : height P r (corner t)/6 = K+1 := by omega
  rw [div] at start
  exact False.elim (no_balanced_inward_bridge P r sq qs ts qt bh bands rootBand qK start inwardFlat (zero _) pure)

/-- Integration entry for two different integer heights in the balanced
quota, independent of their order and of square adjacency. -/
theorem different_height_integer_exact
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (diff : height P r (corner q) ≠ height P r (corner t)) :
    cfSize G (2*A.length+B.length) := by
  classical
  by_cases adj : Disk.AdjacentSquares G
  · exact adjacent_squares part ac bc cc qa qb qc adj
  rcases lt_or_gt_of_ne diff with lo|hi
  · exact different_height_integer_saddles P r part ac bc cc qa qb qc ra sq adj qs ts lo
  · exact different_height_integer_saddles P r part ac bc cc qa qb qc ra sq adj ts qs hi

#print axioms different_height_integer_exact
#print axioms different_height_integer_saddles
end HeZhang.FacialMap.Sphere.Branch222
