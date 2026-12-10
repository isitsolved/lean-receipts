import HeZhangSphere.CutLevel
import HeZhangSphere.Branch600Repair

namespace HeZhang.FacialMap.Sphere.Branch330
open private Jumps Subcut strict_invol subcut_balanced from HeZhangSphere.StrictCut
variable {n : ℕ} {G : Map n}

/-- Retain the actual matching behind a balanced omitted bond. All strict
vertices are paired inside their own shore. -/
theorem matched_bond_of_not_forcing (P : Bipartition G) (es : List (Fin n × Fin n))
    (failure : ¬ forcing G es) :
    ∃ (M : Perfect G) (s : Face G → Bool), (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e : Edge G, edge (src G e) (dst G e) ∈ es → s (tail P e) = true → s (head P e) = true) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) := by
  classical
  unfold forcing at failure
  push_neg at failure
  obtain ⟨M,N,agree,x,disagree⟩ := failure
  obtain ⟨H,jump⟩ := matching_potential (K := ℚ) P M N
  let d := dartOf G (M.adjacent x)
  let u := faceOf G d
  let v := faceOf G (reverseDart G d)
  have different : H u ≠ H v := by
    have h := jump d
    change H u - H v = signed P x * ((if M.mate x = M.mate x then 1 else 0) -
        (if N.mate x = M.mate x then 1 else 0)) at h
    intro eq
    simp only [eq,sub_self,if_pos rfl,if_neg disagree,sub_zero,mul_one,signed] at h
    split at h <;> norm_num at h
  let t := min (H u) (H v)
  let s (f : Face G) := decide (t < H f)
  have both : (∃ f, s f = true) ∧ ∃ f, s f = false := by
    rcases lt_or_gt_of_ne different with lt|gt
    · exact ⟨⟨v,by simp [s,t,min_eq_left lt.le,lt]⟩,⟨u,by simp [s,t,min_eq_left lt.le]⟩⟩
    · exact ⟨⟨u,by simp [s,t,min_eq_right gt.le,gt]⟩,⟨v,by simp [s,t,min_eq_right gt.le]⟩⟩
  obtain ⟨bond,yes,no,conn,conn',orient⟩ := bond_inside s both.1 both.2
  have subcut : Subcut H bond := by
    intro f g adj same
    cases hf : bond f <;> cases hg : bond g <;> try rfl
    · obtain ⟨p,q⟩ := orient _ _ (adjacent_symm adj) hg hf
      change decide (t < H g) = true at p
      change decide (t < H f) = false at q
      simp [same,p] at q
    · obtain ⟨p,q⟩ := orient _ _ adj hf hg
      change decide (t < H f) = true at p
      change decide (t < H g) = false at q
      simp [same,q] at p
  refine ⟨M,bond,yes,no,conn,conn',?_,subcut_balanced jump subcut,
    fun b v => (strict_invol jump subcut b v).mp⟩
  intro e selectedEdge hb
  by_contra miss
  have headLow : bond (head P e) = false := by cases h : bond (head P e) <;> simp_all
  have adj : Adjacent (tail P e) (head P e) := by
    cases h : P.part (src G e) <;> simp only [head,tail,h,Bool.false_eq_true,if_false,if_true]
    · exact ⟨e.val,rfl,rfl⟩
    · exact ⟨reverseDart G e.val,rfl,rfl⟩
  obtain ⟨hi,lo⟩ := orient _ _ adj hb headLow
  have h := jump e.val
  change H (left G e) - H (right G e) = signed P (src G e) *
    (matchedAt M (src G e) (dst G e) - matchedAt N (src G e) (dst G e)) at h
  have le : matchedAt (K := ℚ) M (src G e) (dst G e) ≤ matchedAt N (src G e) (dst G e) := by
    by_cases m : M.mate (src G e) = dst G e
    · have same := agree (src G e) (by rwa [m])
      simp [matchedAt,m,same]
    · simp only [matchedAt,if_neg m]; split <;> norm_num
  have mono : H (tail P e) ≤ H (head P e) := by
    cases hp : P.part (src G e) <;> simp [tail,head,signed,hp] at h ⊢ <;> linarith
  exact (of_decide_eq_false lo) (lt_of_lt_of_le (of_decide_eq_true hi) mono)

/-- A matched missed bond of a nonnegative potential has one value
around its full primal boundary. -/
theorem matched_level_bond (P : Bipartition G) (q : Fin n → ℚ)
    (nonneg : ∀ e, 0 ≤ load P q e)
    (failure : ¬forcing G (primalEdges G (Branch600.supp P q))) :
    ∃ (M : Perfect G) (s : Face G → Bool) (k : ℚ),
      (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → q (src G e) = k ∧ q (dst G e) = k) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) := by
  classical
  obtain ⟨M,s,yes,no,ct,cf,closed,zero,internal⟩ := matched_bond_of_not_forcing P _ failure
  have constant := constant_on_support P q nonneg s (fun e pos => closed e
    ((primalEdges_mem G).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩)))
  have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) : q (src G e) = q (dst G e) := by
    have z : load P q e = 0 := le_antisymm (le_of_not_gt (fun pos => by
      have h := constant e pos
      cases q : P.part (src G e) <;> simp [tail,head,q] at h <;> tauto)) (nonneg e)
    cases c : P.part (src G e) <;> simp [load,c] at z <;> linarith
  obtain ⟨k,hk⟩ := bond_boundary_value s q yes no ct cf flat
  exact ⟨M,s,k,yes,no,ct,cf,hk,zero,internal⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.matched_bond_of_not_forcing
#print axioms HeZhang.FacialMap.Sphere.Branch330.matched_level_bond
