import HeZhangSphere.ThreeColor
import HeZhangSphere.LayerFlow

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped BigOperators Matrix
variable {n : Nat} {G : Map n} {K : Type} [Field K]

def signed (P : Bipartition G) (x : Fin n) : K := if P.part x then -1 else 1

def matchedAt (M : Perfect G) (x y : Fin n) : K := if M.mate x = y then 1 else 0

def differenceWeight (P : Bipartition G) (M N : Perfect G) (d : Dart G) : K :=
  signed P d.val.1 * (matchedAt M d.val.1 d.val.2 - matchedAt N d.val.1 d.val.2)

private theorem matched_symm (M : Perfect G) (x y : Fin n) :
    matchedAt (K := K) M x y = matchedAt M y x := by
  have h : M.mate x = y ↔ M.mate y = x := ⟨fun e => e ▸ M.invol x, fun e => e ▸ M.invol y⟩
  simp only [matchedAt,h]

private theorem difference_reverse (P : Bipartition G) (M N : Perfect G) (d : Dart G) :
    differenceWeight (K := K) P M N (reverseDart G d) = -differenceWeight P M N d := by
  change signed P d.val.2 * (matchedAt M d.val.2 d.val.1 - matchedAt N d.val.2 d.val.1) = _
  rw [matched_symm M d.val.2,matched_symm N d.val.2]
  simp only [differenceWeight,signed,P.cross _ _ (adjacent G d)]
  cases P.part d.val.1 <;> simp

theorem difference_closed (P : Bipartition G) (M N : Perfect G) :
    (fun e : Edge G => differenceWeight (K := K) P M N e.val) ∈
    LinearMap.ker (incidence (src G) (dst G))ᵀ.mulVecLin := by
  classical
  apply LinearMap.mem_ker.mpr
  funext x
  change _ = (0 : K)
  rw [show ((incidence (src G) (dst G))ᵀ.mulVecLin
       (fun e : Edge G => differenceWeight (K := K) P M N e.val)) x =
       ∑ d : Dart G, if d.val.1 = x then differenceWeight P M N d else 0 from
       sum_orientations G (fun d => d.val.1) x (differenceWeight P M N) (fun e => difference_reverse P M N e.val)]
  rw [← Finset.sum_filter,Finset.sum_subtype _ (by intro d; simp : ∀ d : Dart G,
       d ∈ Finset.univ.filter (fun d : Dart G => d.val.1 = x) ↔ d.val.1 = x)]
  let w (y : ↥(G.neighbors x).toFinset) : K := signed P x * (matchedAt M x y.val - matchedAt N x y.val)
  have he (d : {d : Dart G // d.val.1 = x}) : differenceWeight P M N d.val = w (starEquiv G x d) := by
    dsimp only [differenceWeight,w,starEquiv]
    simp only [d.property]; rfl
  simp_rw [he]
  rw [(starEquiv G x).sum_comp w]
  unfold w
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  have one (m : Perfect G) : (∑ y : ↥(G.neighbors x).toFinset, matchedAt (K := K) m x y.val) = 1 := by
    rw [Finset.sum_coe_sort]
    simp [matchedAt,Finset.sum_ite_eq,m.adjacent]
  rw [one,one,sub_self,mul_zero]

/-- The difference of any two actual perfect matchings integrates to a face
potential. The formula holds on both orientations of every edge. -/
theorem matching_potential (P : Bipartition G) (M N : Perfect G) :
    ∃ H : Face G → K, ∀ d : Dart G,
      H (faceOf G d) - H (faceOf G (reverseDart G d)) = differenceWeight P M N d := by
  have cls := difference_closed (K := K) P M N
  rw [← dual_exactness] at cls
  obtain ⟨h,hh⟩ := cls
  have plus (e : Edge G) := congrFun hh e
  simp only [incidence_apply] at plus
  refine ⟨h,fun d => ?_⟩
  obtain ⟨e,rfl⟩ := (orientations G).surjective d
  cases e with
  | inl e => exact plus e
  | inr e =>
    exact ((neg_sub ..).symm.trans (congrArg Neg.neg (plus e))).trans (difference_reverse P M N e.val).symm

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.matching_potential
