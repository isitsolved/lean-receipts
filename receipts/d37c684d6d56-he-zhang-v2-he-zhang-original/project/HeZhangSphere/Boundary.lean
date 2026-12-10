import HeZhangSphere.Incidence
import HeZhang.WalkParity

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped BigOperators Matrix
variable {n : Nat} (G : Map n) {K : Type} [Field K]

def src (e : Edge G) := e.val.val.1
def dst (e : Edge G) := e.val.val.2
def left (e : Edge G) := faceOf G e.val
def right (e : Edge G) := faceOf G (reverseDart G e.val)

theorem sum_orientations {I : Type} [DecidableEq I] (site : Dart G → I) (i : I)
    (w : Dart G → K) (anti : ∀ e : Edge G, w (reverseDart G e.val) = -w e.val) :
    ((incidence (fun e : Edge G => site e.val) (fun e => site (reverseDart G e.val)))ᵀ.mulVecLin
      (fun e => w e.val)) i = ∑ d, if site d = i then w d else 0 := by
  classical
  let term (d : Dart G) := if site d = i then w d else 0
  rw [← (orientations G).sum_comp term,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [mulVecLin_apply,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro e _
  change ((if site e.val = i then 1 else 0) - (if site (reverseDart G e.val) = i then 1 else 0))*w e.val =
    (if site e.val = i then w e.val else 0) +
    (if site (reverseDart G e.val) = i then w (reverseDart G e.val) else 0)
  rw [anti]
  split <;> split <;> simp

theorem face_sum (f : Face G) (w : Fin n × Fin n → K)
    (anti : ∀ e : Edge G, w ((reverseDart G e.val).val) = - w e.val.val) :
    ((incidence (left G) (right G) (K := K))ᵀ.mulVecLin
      (fun e => w e.val.val)) f = ((darts f.val).map w).sum := by
  classical
  let term (d : Dart G) := if faceOf G d = f then w d.val else 0
  change _ = _
  rw [show ((incidence (left G) (right G) (K := K))ᵀ.mulVecLin
      (fun e => w e.val.val)) f = ∑ d, term d from
      sum_orientations G (faceOf G) f (fun d => w d.val) anti]
  have hterm (d : Dart G) : term d = if d.val ∈ darts f.val then w d.val else 0 := by
    unfold term
    simp only [faceOf_eq]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort _ (fun d => if d ∈ darts f.val then w d else 0), ← Finset.sum_filter]
  have cut : ((G.faces.flatMap darts).toFinset.filter (· ∈ darts f.val)) = (darts f.val).toFinset := by
    ext d
    simp only [Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,and_iff_right_iff_imp]
    exact fun hd => ⟨f.val,List.mem_toFinset.mp f.property,hd⟩
  rw [cut,List.sum_toFinset]
  exact (List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp f.property)

private theorem rotate_perm {α : Type} (l : List α) : (l.rotateLeft 1).Perm l := by
  unfold List.rotateLeft
  dsimp only
  split
  · rfl
  · exact List.perm_append_comm.trans (List.take_append_drop .. ▸ List.Perm.refl _)

theorem face_telescope (f : List (Fin n)) (p : Fin n → K) :
    ((darts f).map (fun d => p d.1 - p d.2)).sum = 0 := by
  have sep (ds : List (Fin n × Fin n)) :
      (ds.map (fun d => p d.1 - p d.2)).sum =
      ((ds.map Prod.fst).map p).sum - ((ds.map Prod.snd).map p).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih => simp [ih]; abel
  have len := (rotate_perm f).length_eq
  rw [sep, darts, List.map_fst_zip (by omega), List.map_snd_zip (by omega),
    ((rotate_perm f).map p).sum_eq,sub_self]

theorem chain_zero :
    LinearMap.range (incidence (src G) (dst G) (K := K)).mulVecLin ≤
      LinearMap.ker (incidence (left G) (right G) (K := K))ᵀ.mulVecLin := by
  rintro _ ⟨p,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext f
  simp_rw [show (incidence (src G) (dst G)).mulVecLin p =
    (fun e => p (src G e) - p (dst G e)) from funext (incidence_apply _ _ _)]
  exact (face_sum G f (fun d => p d.1 - p d.2) (fun _ => (neg_sub ..).symm)).trans (face_telescope _ _)

end HeZhang.FacialMap.Sphere
