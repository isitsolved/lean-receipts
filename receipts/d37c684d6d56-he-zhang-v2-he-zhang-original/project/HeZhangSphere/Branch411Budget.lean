import HeZhangSphere.Branch411Quota
import HeZhangSphere.Branch600Quota
import HeZhangSphere.Branch222Layers
import HeZhangSphere.ShortObstruction

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Branch600
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem occupancy {X : List (List (Fin n))} (cap : ∀ f ∈ X, faceArity P r f ≤ 2) :
    (X.map (faceArity P r)).sum + slots P r 0 X = X.length + slots P r 2 X := by
  induction X with
  | nil => simp [slots]
  | cons f rest ih =>
    have tail := ih (fun g hg => cap g (by simp [hg]))
    have h := cap f (by simp)
    unfold slots at *
    interval_cases eq : faceArity P r f <;> simp [eq,List.countP_cons] <;> omega

theorem zero_slot_quota (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    slots P r 0 A = 1 + slots P r 2 A + slots P r 0 B ∧
    slots P r 0 B = slots P r 0 C ∧ slots P r 2 B = 0 ∧ slots P r 2 C = 0 := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have OA {X} (hm : ∀ f ∈ X, f ∈ G.faces) := occupancy P r (X := X) (fun f hf => by
    simpa [faceArity,hm f hf] using arity_le_two P r sq ⟨f,List.mem_toFinset.mpr (hm f hf)⟩)
  have nd := part.nodup_iff.mpr (faces_nodup G)
  obtain ⟨ab,_,sepC⟩ := List.pairwise_append.mp nd
  have notB {f} (hf : f ∈ B) : f ∉ A := fun ha => (List.pairwise_append.mp ab).2.2 f ha f hf rfl
  have notC {f} (hf : f ∈ C) : f ∉ A := fun ha => sepC f (List.mem_append_left _ ha) f hf rfl
  have off {X} (hm : ∀ f ∈ X, f ∈ G.faces) (out : ∀ f ∈ X, f ∉ A) : slots P r 2 X = 0 := by
    apply List.countP_eq_zero.mpr
    intro f hf
    let q : Face G := ⟨f,List.mem_toFinset.mpr (hm f hf)⟩
    have h : arity P r q ≠ 2 := by
      intro eq
      have hcol := saddle_root_color P r (classColor A B) (classColor_proper part ac bc cc) (q := q) (by omega)
      simp [classColor,q,out f hf,ra] at hcol
      split at hcol <;> first | exact (by decide : (1 : ZMod 3) ≠ 0) hcol | exact (by decide : (2 : ZMod 3) ≠ 0) hcol
    simpa [faceArity,hm f hf,q] using h
  have oB := off bm (fun _ => notB)
  have oC := off cm (fun _ => notC)
  obtain ⟨ab',bc',_⟩ := quota_lengths G A B C part ac bc cc qa qb qc
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have a' := OA am
  have b' := OA bm
  have c' := OA cm
  exact ⟨by omega,by omega,oB,oC⟩


variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem raw_budget (P : Bipartition G) (r : Face G) (ra : r.val ∈ A) (sq : r.val.length = 4) :
    (Finset.univ.filter (selected P r)).card + 2 + 3 * slots P r 0 B = 2*A.length+B.length := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have a := cover_arity P r am ac
  have b := cover_arity P r bm bc
  have c := cover_arity P r cm cc
  have h := Branch222.support_card_eq_sum P r
  have sum : (∑ q : Face G, arity P r q) = (G.faces.map (faceArity P r)).sum := by
    have same (q : Face G) : arity P r q = faceArity P r q.val := by
      simp [faceArity,List.mem_toFinset.mp q.property]
    simp_rw [same]
    rw [Finset.sum_coe_sort G.faces.toFinset (faceArity P r),List.sum_toFinset _ (faces_nodup G)]
  rw [sum,← (part.map (faceArity P r)).sum_eq,List.map_append,List.map_append,List.sum_append,List.sum_append] at h
  have ⟨_,_,empty,_⟩ := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  have sizes := quota_lengths G A B C part ac bc cc qa qb qc
  have occ : (B.map (faceArity P r)).sum + slots P r 0 B = B.length + slots P r 2 B :=
    occupancy P r (fun f hf => by simpa [faceArity,bm f hf] using arity_le_two P r sq ⟨f,List.mem_toFinset.mpr (bm f hf)⟩)
  omega


/-- On the supplied classes the construction yields a real anchored edge
set. Its exact deficit and the width of any remaining balanced cut are
both derived for that same set. -/
theorem anchored_candidate :
    ∃ (P : Bipartition G) (r : Face G) (U : Finset (Edge G)), r.val ∈ A ∧ r.val.length = 4 ∧
      U.card + 3 * slots P r 0 B = 2*A.length + B.length ∧
      (∃ x ∈ r.val, ∃ a d base : Edge G, base ∈ U ∧ a ∈ U ∧ d ∈ U ∧ a ≠ d ∧ atVertex x a ∧
        atVertex x d ∧ atVertex x base ∧ selected P r base ∧ ¬selected P r a ∧ ¬selected P r d) ∧
      (¬forcing G (primalEdges G U) → ∃ (s : Face G → Bool) (k : Nat),
        (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
        ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
        (∀ e ∈ U, s (tail P e) = true → s (head P e) = true) ∧
        BoundaryAt s (level P r) k ∧ boundaryLength (G := G) (highShore P r s k) ≤ 6 ∧
        ∀ b, charge P s b = 0) := by
  classical
  obtain ⟨P⟩ := bipartition G
  obtain ⟨r,ra,sq⟩ := square_root G A B C part qa
  let old := Finset.univ.filter (selected P r)
  obtain ⟨x,a,d,base,xr,_,xa,xd,xb,bs,ma,md,ad,sz⟩ := square_anchor P r sq
  let U := insert a (insert d old)
  change U.card = old.card + 2 at sz
  have cost := raw_budget part ac bc cc qa qb qc P r ra sq
  change old.card + 2 + _ = _ at cost
  refine ⟨P,r,U,ra,sq,by omega,?_,?_⟩
  · refine ⟨x,xr,a,d,base,by simp [U,old,bs],by simp [U],by simp [U],ad,xa,xd,xb,
      (Finset.mem_filter.mp bs).2,?_,?_⟩
    · simpa using ma
    · simpa using md
  · exact short_obstruction_of_failure P r sq U (fun e he => by simp [U,old,he])

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.anchored_candidate
