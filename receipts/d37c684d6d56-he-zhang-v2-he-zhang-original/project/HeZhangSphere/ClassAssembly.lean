import HeZhangSphere.Branch600
import HeZhangSphere.Branch411
import HeZhangSphere.Takeover330CompleteFinal
import HeZhangSphere.Assembly222OrderedWindows
import HeZhangSphere.OriginalNumbers
import HeZhangSphere.WalkPlaneInput
import HeZhangSphere.RotationPlaneInput
import HeZhangSphere.SeparatedOrder

namespace HeZhang.FacialMap.Sphere
open Seam
variable {n : ℕ} {G : Map n}

/-- The structural possibility still available to a counterexample,
with its actual ordered face classes and a balanced relay omission. -/
def RemainingQuotas (G : Map n) : Prop :=
  30 ≤ n ∧ ¬Disk.AdjacentSquares G ∧
    (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) ∧
    ∃ A B C : List (List (Fin n)), (A ++ B ++ C).Perm G.faces ∧
      CoversOnce A ∧ CoversOnce B ∧ CoversOnce C ∧ B.length ≤ A.length ∧ C.length ≤ B.length ∧
      ¬cfSize G (2*A.length+B.length) ∧
      squares A = 2 ∧ squares B = 2 ∧ squares C = 2 ∧ Branch222.BalancedQuotaOrderedWindows G A B C

/-- For any input, the verified quota cases give the original attained
extrema. If they do not cover the input, the conclusion identifies its
actual ordered classes and the remaining matched saddle windows. -/
theorem original_extrema_or_remaining (G : Map n) :
    (∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
      greatestSize (faceSize G false) fries ∧ cf = clar + fries) ∨
    RemainingQuotas G := by
  classical
  obtain ⟨A,B,C,part,ac,bc,cc,ab,cb⟩ := ordered_classes G
  have solved (size : cfSize G (2*A.length+B.length)) :
      ∃ cf clar fries, leastSize (cfSize G) cf ∧ greatestSize (faceSize G true) clar ∧
        greatestSize (faceSize G false) fries ∧ cf = clar + fries :=
    original_extrema_of_construction part ac bc cc ab cb size
  by_cases target : cfSize G (2*A.length+B.length)
  · exact .inl (solved target)
  rcases ordered_face_quotas G A B C part ac bc cc ab cb with
    ⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩|⟨qa,qb,qc,_⟩
  · rcases Branch222.balanced_quota_exact_or_ordered_saddles part ac bc cc qa qb qc with done|remainder
    · exact .inl (solved done)
    have adj := remainder.1
    have seam := remainder.2.1
    have order := Disk.order_gt_26_of_two_square_classes part ac bc cc adj (by omega) (by omega)
    have inc := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
    exact .inr ⟨by omega,adj,seam,A,B,C,part,ac,bc,cc,ab,cb,target,qa,qb,qc,remainder⟩
  · exact .inl (solved (Branch330.complete part ac bc cc qa qb qc))
  · exact .inl (solved (Branch411.complete part ac bc cc qa qb qc))
  · exact .inl (solved (Branch600.complete part ac bc cc qa qb qc))

end HeZhang.FacialMap.Sphere

namespace HeZhang.FacialMap.GraphModel

/-- Transport the resolved cases all the way to the original number
functions on the arbitrary finite vertex type. -/
theorem original_numbers_or_remaining {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (P : PlaneInput H) :
    completeForcingNumber P = clarNumber P + friesNumber P ∨
      Sphere.RemainingQuotas (toMap P (Fintype.equivFin V)) := by
  refine (Sphere.original_extrema_or_remaining _).imp ?_ id
  rintro ⟨k,a,b,hk,ha,hb,eq⟩
  obtain ⟨ck,ca,cb⟩ := numbers_of_map_extrema P hk ha hb
  rwa [ck,ca,cb]

/-- All input graphs of order less than thirty satisfy the
original equality. -/
theorem original_numbers_below_30 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (P : PlaneInput H) (small : Fintype.card V < 30) :
    completeForcingNumber P = clarNumber P + friesNumber P :=
  (original_numbers_or_remaining P).resolve_right (fun rem => Nat.not_le_of_lt small rem.1)

/-- Every input with positive excess, including both width-one quotas
and the width-two quota, attains the original equality. -/
theorem original_numbers_of_positive_width {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (P : PlaneInput H) (positive : 0 < width P) :
    completeForcingNumber P = clarNumber P + friesNumber P := by
  apply (original_numbers_or_remaining P).resolve_right
  rintro ⟨_,_,_,A,B,C,part,ac,bc,cc,ab,cb,_,qa,qb,qc,_⟩
  obtain ⟨ab',bc',_⟩ := Sphere.Branch222.balanced_sizes part ac bc cc qa qb qc
  rw [width_of_partition P part ac bc cc ab cb,ab',bc',Nat.sub_self] at positive
  exact (Nat.lt_irrefl _ positive)

/-- The same verified coverage with arbitrary-vertex closed facial walks
as the geometric input. -/
theorem WalkPlaneInput.original_numbers_or_remaining {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (P : WalkPlaneInput H) :
    completeForcingNumber P.toPlaneInput = clarNumber P.toPlaneInput + friesNumber P.toPlaneInput ∨
      Sphere.RemainingQuotas (toMap P.toPlaneInput (Fintype.equivFin V)) :=
  GraphModel.original_numbers_or_remaining P.toPlaneInput

/-- Use the original numerical definitions on the facial cycles of an
arbitrary finite spherical rotation system. -/
theorem RotationPlaneInput.original_numbers_or_remaining {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (P : RotationPlaneInput H) :
    completeForcingNumber P.toPlaneInput = clarNumber P.toPlaneInput + friesNumber P.toPlaneInput ∨
      Sphere.RemainingQuotas (toMap P.toPlaneInput (Fintype.equivFin V)) :=
  GraphModel.original_numbers_or_remaining P.toPlaneInput

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.Sphere.original_extrema_or_remaining
#print axioms HeZhang.FacialMap.GraphModel.original_numbers_or_remaining
#print axioms HeZhang.FacialMap.GraphModel.WalkPlaneInput.original_numbers_or_remaining
#print axioms HeZhang.FacialMap.GraphModel.RotationPlaneInput.original_numbers_or_remaining
#print axioms HeZhang.FacialMap.GraphModel.original_numbers_below_30
#print axioms HeZhang.FacialMap.GraphModel.original_numbers_of_positive_width
