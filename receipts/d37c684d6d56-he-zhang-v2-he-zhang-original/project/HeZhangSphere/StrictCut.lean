import Mathlib.Tactic.Linarith
import HeZhangSphere.Bond
import HeZhangSphere.MatchingCut

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

def Strict (s : Face G → Bool) (b : Bool) (x : Fin n) :=
  ∀ f : Face G, x ∈ f.val → s f = b

private def Jumps (P : Bipartition G) (M N : Perfect G) (H : Face G → ℚ) :=
  ∀ d : Dart G, H (faceOf G d) - H (faceOf G (reverseDart G d)) = differenceWeight P M N d

private theorem across_values {P M N H} (jump : Jumps (G := G) P M N H) (d : Dart G) :
    H (faceOf G d) = H (faceOf G (reverseDart G d)) ∨
    H (faceOf G d) = H (faceOf G (reverseDart G d)) + 1 ∨
    H (faceOf G (reverseDart G d)) = H (faceOf G d) + 1 := by
  have h := jump d
  unfold differenceWeight signed matchedAt at h
  split at h <;> split at h <;> split at h <;> norm_num at h <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

private theorem around_values {P M N H} (jump : Jumps (G := G) P M N H) {x} {f g : Face G}
    (xf : x ∈ f.val) (xg : x ∈ g.val) :
    H f = H g ∨ H f = H g + 1 ∨ H g = H f + 1 := by
  obtain ⟨y,fd,gd⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
    (List.mem_toFinset.mp g.property) xf xg
  let d := dartOf G (touch_adj (List.mem_toFinset.mp f.property) fd)
  have plus {k : Face G} (h : (x,y) ∈ darts k.val) : faceOf G d = k := (faceOf_eq G).mpr h
  have minus {k : Face G} (h : (y,x) ∈ darts k.val) : faceOf G (reverseDart G d) = k := (faceOf_eq G).mpr h
  have h := across_values jump d
  rcases fd with hf|hf <;> rcases gd with hg|hg
  · exact Or.inl (congrArg H ((plus hf).symm.trans (plus hg)))
  · rwa [plus hf,minus hg] at h
  · rw [plus hg,minus hf] at h; rcases h with h|h|h <;> grind
  · exact Or.inl (congrArg H ((minus hf).symm.trans (minus hg)))

private theorem around_fixed {P M N H} (jump : Jumps (G := G) P M N H) {x}
    (same : M.mate x = N.mate x) {f g : Face G} (xf : x ∈ f.val) (xg : x ∈ g.val) :
    H f = H g := by
  obtain ⟨y,fd,gd⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
    (List.mem_toFinset.mp g.property) xf xg
  let d := dartOf G (touch_adj (List.mem_toFinset.mp f.property) fd)
  have h := jump d
  change _ = signed P x * ((if M.mate x = y then 1 else 0) - (if N.mate x = y then 1 else 0)) at h
  simp [same] at h
  replace h := sub_eq_zero.mp h
  have plus {k : Face G} (a : (x,y) ∈ darts k.val) : faceOf G d = k := (faceOf_eq G).mpr a
  have minus {k : Face G} (a : (y,x) ∈ darts k.val) : faceOf G (reverseDart G d) = k := (faceOf_eq G).mpr a
  rcases fd with hf|hf <;> rcases gd with hg|hg
  · exact congrArg H ((plus hf).symm.trans (plus hg))
  · rwa [plus hf,minus hg] at h
  · exact (by rwa [plus hg,minus hf] at h : H g = H f).symm
  · exact congrArg H ((minus hf).symm.trans (minus hg))

private theorem matching_brackets {P M N H} (jump : Jumps (G := G) P M N H)
    (x : Fin n) (f : Face G) (xf : x ∈ f.val) :
    let d := dartOf G (M.adjacent x)
    H f = H (faceOf G d) ∨ H f = H (faceOf G (reverseDart G d)) := by
  let d := dartOf G (M.adjacent x)
  have ea := dart_ends ((faceOf_eq G (d := d)).mp rfl)
  have eb := dart_ends ((faceOf_eq G (d := reverseDart G d)).mp rfl)
  by_cases same : M.mate x = N.mate x
  · exact Or.inl (around_fixed jump same xf ea.1)
  have j := jump d
  change _ = signed P x * ((if M.mate x = M.mate x then 1 else 0) -
      (if N.mate x = M.mate x then 1 else 0)) at j
  simp [Ne.symm same,signed] at j
  have a := around_values jump xf ea.1
  have b := around_values jump xf eb.2
  change H f = H (faceOf G d) ∨ H f = H (faceOf G (reverseDart G d))
  cases hx : P.part x <;> simp [hx] at j <;> rcases a with a|a|a <;> rcases b with b|b|b <;> first | (left; linarith) | (right; linarith)

private def Subcut (H : Face G → ℚ) (s : Face G → Bool) :=
  ∀ f g, Adjacent f g → H f = H g → s f = s g

private theorem same_around {H : Face G → ℚ} {s} (subcut : Subcut H s) {f g : Face G}
    {x} (xf : x ∈ f.val) (xg : x ∈ g.val) (eq : H f = H g) : s f = s g := by
  obtain ⟨y,fd,gd⟩ := common_edge_at_vertex (List.mem_toFinset.mp f.property)
    (List.mem_toFinset.mp g.property) xf xg
  let d := dartOf G (touch_adj (List.mem_toFinset.mp f.property) fd)
  have plus {k : Face G} (a : (x,y) ∈ darts k.val) : faceOf G d = k := (faceOf_eq G).mpr a
  have minus {k : Face G} (a : (y,x) ∈ darts k.val) : faceOf G (reverseDart G d) = k := (faceOf_eq G).mpr a
  rcases fd with hf|hf <;> rcases gd with hg|hg
  · exact congrArg s ((plus hf).symm.trans (plus hg))
  · exact subcut _ _ ⟨d,plus hf,minus hg⟩ eq
  · exact (subcut _ _ ⟨d,plus hg,minus hf⟩ eq.symm).symm
  · exact congrArg s ((minus hf).symm.trans (minus hg))

private theorem strict_invol {P M N H} (jump : Jumps (G := G) P M N H) {s}
    (subcut : Subcut H s) (b : Bool) (x) : Strict s b x ↔ Strict s b (M.mate x) := by
  have forward (z) (h : Strict s b z) : Strict s b (M.mate z) := by
    intro f hf
    let d := dartOf G (M.adjacent (M.mate z))
    have ea := dart_ends ((faceOf_eq G (d := d)).mp rfl)
    have eb := dart_ends ((faceOf_eq G (d := reverseDart G d)).mp rfl)
    have za : z ∈ (faceOf G d).val := (M.invol z) ▸ ea.2
    have zb : z ∈ (faceOf G (reverseDart G d)).val := (M.invol z) ▸ eb.1
    rcases matching_brackets jump _ f hf with e|e
    · exact (same_around subcut hf ea.1 e).trans (h _ za)
    · exact (same_around subcut hf eb.2 e).trans (h _ zb)
  exact ⟨forward x,fun h => by simpa [M.invol] using forward _ h⟩

noncomputable def charge (P : Bipartition G) (s : Face G → Bool) (b : Bool) : ℤ := by
  classical
  exact ∑ x : Fin n, if Strict s b x then (if P.part x then 1 else -1) else 0

private theorem subcut_balanced {P M N H} (jump : Jumps (G := G) P M N H) {s}
    (subcut : Subcut H s) (b : Bool) : charge P s b = 0 := by
  classical
  let w (x : Fin n) : ℤ := if Strict s b x then (if P.part x then 1 else -1) else 0
  let partner : Fin n ≃ Fin n := ⟨M.mate,M.mate,M.invol,M.invol⟩
  have perm := partner.sum_comp w
  have neg (x) : w (partner x) = - w x := by
    change w (M.mate x) = - w x
    dsimp only [w]
    simp only [← strict_invol jump subcut b x, P.cross _ _ (M.adjacent x)]
    cases P.part x <;> split <;> simp_all
  simp_rw [neg] at perm
  rw [Finset.sum_neg_distrib] at perm
  change (∑ x, w x) = 0
  omega

/-- Every failure of forcing supplies a nontrivial dual cut without a selected
outgoing edge and with zero signed count on both strict sides. -/
theorem balanced_cut_of_not_forcing (P : Bipartition G) (es : List (Fin n × Fin n))
    (failure : ¬ forcing G es) :
    ∃ s : Face G → Bool, (∃ f, s f = true) ∧ (∃ f, s f = false) ∧
      ConnectedSide (fun f => s f = true) ∧ ConnectedSide (fun f => s f = false) ∧
      (∀ e : Edge G, edge (src G e) (dst G e) ∈ es → s (tail P e) = true → s (head P e) = true) ∧
      ∀ b, charge P s b = 0 := by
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
  refine ⟨bond,yes,no,conn,conn',?_,subcut_balanced jump subcut⟩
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

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.balanced_cut_of_not_forcing
