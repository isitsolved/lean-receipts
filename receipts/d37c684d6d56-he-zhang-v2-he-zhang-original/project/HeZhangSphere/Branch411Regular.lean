import HeZhangSphere.Branch411Pure
import HeZhangSphere.Branch411Adjacent

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

theorem regular_point (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) {q : Face G} (qr : q ≠ r) : arity P r q = 1 := by
  have ⟨b,c,a,_⟩ := exact_point_profile P r part ac bc cc qa qb qc ra sq
  have rz : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have two : slots P r 2 A = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨l,la,hit⟩ := List.countP_pos_iff.mp pos
    have act := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [la])
    let g : Face G := ⟨l,List.mem_toFinset.mpr act⟩
    have z : arity P r g = 2 := by simpa [g,faceArity,act] using hit
    have := none g; omega
  have lim := none q
  suffices h : arity P r q ≠ 0 by omega
  intro zero
  have pick {X : List (List (Fin n))} {v : Face G} (vx : v.val ∈ X) (z : arity P r v = 0) :
      v.val ∈ X.filter (fun l => faceArity P r l == 0) := by simp [vx,faceArity,List.mem_toFinset.mp v.property,z]
  have small {X : List (List (Fin n))} (z : slots P r 0 X = 0) (qx : q.val ∈ X) : False := by
    have hit := pick qx zero
    have empty : X.filter (fun l => faceArity P r l == 0) = [] := List.length_eq_zero_iff.mp
      (by simpa [slots,List.countP_eq_length_filter] using z)
    simp [empty] at hit
  have union := part.mem_iff.mpr (List.mem_toFinset.mp q.property)
  rcases List.mem_append.mp union with ab|qc'
  · rcases List.mem_append.mp ab with aq|bq
    · have len : (A.filter (fun l => faceArity P r l == 0)).length = 1 := by
        rw [←List.countP_eq_length_filter]; change slots P r 0 A = 1; omega
      obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp len
      have ql : q.val = l := by simpa [eq] using pick aq zero
      have rl : r.val = l := by simpa [eq] using pick ra rz
      exact qr (Subtype.ext (ql.trans rl.symm))
    · exact small b bq
  · exact small c qc'

omit part ac bc cc qa qb qc in
theorem regular_high_faces {s k} (cut : BoundaryAt s (level P r) k)
    (regular : ∀ g : Face G, g ≠ r → arity P r g = 1) (g : Face G) :
    s g = !s r ↔ ∃ x ∈ g.val, highShore P r s k x = true := by
  constructor
  · intro sg
    have nr : g ≠ r := by rintro rfl; cases b : s g <;> simp [b] at sg
    apply Classical.byContradiction
    intro none
    have constant (x : Fin n) (xg : x ∈ g.val) : Branch411.initial P r x = (k : ℚ) := by
      have notLow (lt : level P r x < k) : False := by
        have eq := (low_strict_root P r cut lt g xg).symm.trans sg
        cases b : s r <;> simp [b] at eq
      have notHigh (gt : k < level P r x) : False := none
        ⟨x,xg,decide_eq_true ⟨gt,sg ▸ strict_off_level cut gt.ne' xg⟩⟩
      unfold Branch411.initial
      exact_mod_cast le_antisymm (le_of_not_gt notHigh) (le_of_not_gt notLow)
    have zero := flat_occupancy P g (Branch411.initial P r) k constant
    have occ := initial_occ P r g
    change occupancyQ P (Branch411.initial P r) g = _ at occ
    rw [zero,regular g nr] at occ
    norm_num at occ
  · rintro ⟨v,vg,yes⟩; exact (of_decide_eq_true yes).2 g vg

/-- Each regular missed cut produces a six-edge high boundary, two
different exposed white centers, and a four-edge boundary on the full
pure shore; all four edges avoid the big class. -/
theorem regular_cut_shape (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ g : Face G, arity P r g < 2) {s k} (cut : BoundaryAt s (level P r) k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s k) = 6 ∧ (lowWhites P r s k).card = 2 ∧
    boundaryLength (G := G) (pureShore s (!s r)) = 4 ∧ Disk.avoidsClass (G := G) (pureShore s (!s r)) A := by
  have faces := regular_high_faces P r cut (fun _ nr => regular_point P r part ac bc cc qa qb qc ra sq none nr)
  have gt := large_high P r part ac bc cc qa qb qc sq yes no zero faces
  have le := balanced_short_boundary P r sq cut zero
  have rep : Repaired P r 0 r (Branch411.initial P r) := .root
  have cut' (e : Edge G) (ne : s (left G e) ≠ s (right G e)) :
      Branch411.initial P r (src G e) = (k : ℚ) ∧ Branch411.initial P r (dst G e) = (k : ℚ) := by
    unfold Branch411.initial
    obtain ⟨a,b⟩ := cut e ne; exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  obtain ⟨same,d,ed⟩ := rep.perimeter P r s k cut'
  have six : boundaryLength (G := G) (highShore P r s k) = 6 := by omega
  have bound := opposite_charge_bound P r cut
  rw [zero,six] at bound
  have cap := lowWhites_card P r sq cut
  have wh : (lowWhites P r s k).card = 2 := by omega
  have ⟨four,parity⟩ := pure_four_parity P r sq cut zero
  obtain ⟨g,sg⟩ : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_false,Bool.not_true] <;> assumption
  obtain ⟨v,_,hv⟩ := (faces g).mp sg
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have out : pureShore s (!s r) x = false := by
    cases h : pureShore s (!s r) x with
    | false => rfl
    | true => have eq := of_decide_eq_true h r xr; cases b : s r <;> simp [b] at eq
  have lb := at_least_three_crossings (G := G) (pureShore s (!s r))
    ⟨v,decide_eq_true (of_decide_eq_true hv).2⟩ ⟨x,out⟩
  obtain ⟨d,ed⟩ := parity
  exact ⟨six,wh,by omega,pure_avoids_root_color P r part ac bc cc ra cut zero⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.regular_cut_shape
