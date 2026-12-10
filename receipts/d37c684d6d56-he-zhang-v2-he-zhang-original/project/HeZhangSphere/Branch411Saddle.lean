import HeZhangSphere.Branch411Transfer
import HeZhangSphere.Branch411Budget

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

/-- No pair of bumped centers touches a distinct unoccupied corner of the
source color. Hence even the base edge of its peak anchor is untouched. -/
theorem Repaired.avoids_peak (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {k t f} (rep : Repaired P r k t f)
    {q : Face G} (qr : q ≠ r) (same : c q = c r) (zero : arity P r q = 0) :
    ∀ x ∈ q.val, f x = initial P r x := by
  have low := zero_arity_centers P r qr zero
  induction rep with
  | root => exact fun _ _ => rfl
  | @extend k p u t z f rep fan hit ih =>
    intro x xq
    have xu : x ≠ u := by
      intro eq
      subst x
      have pq := around_distinct G c proper fan.2.1 xq ((fan_root_color P r c proper fan).trans same.symm)
      have hi := fan_black_high P r fan u fan.2.1 fan.1
      rw [pq] at hi
      have := low _ xq
      omega
    have xz : x ≠ z := by
      intro eq
      subst x
      have tq := around_distinct G c proper hit.wedge.1 xq ((arrival_color P r c proper fan hit).trans same.symm)
      obtain ⟨i,_,_,touch,_⟩ := two_neighbors (List.mem_toFinset.mp t.property) hit.wedge.1
      have hi := hit.wedge.2.2.2 _ touch
      have lo := low i (tq ▸ (touch_ends touch).2)
      rw [tq] at hi
      omega
    simpa [rhombusPotential,xu,xz] using ih x xq

theorem Repaired.star_at_peak (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {k t f} (rep : Repaired P r k t f)
    {q : Face G} (qr : q ≠ r) (same : c q = c r) (zero : arity P r q = 0)
    {x : Fin n} (xq : x ∈ q.val) {e : Edge G} (inc : atVertex x e) :
    load P f e = load P (initial P r) e := by
  have endsL := dart_ends ((faceOf_eq G (d := e.val)).mp (rfl : faceOf G e.val = left G e))
  have endsR := (dart_ends ((faceOf_eq G (d := reverseDart G e.val)).mp
    (rfl : faceOf G (reverseDart G e.val) = right G e))).symm
  have via {g : Face G} (ends : src G e ∈ g.val ∧ dst G e ∈ g.val) (col : c g = c r) :
      load P f e = load P (initial P r) e := by
    have xg : x ∈ g.val := inc.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
    have eq := around_distinct G c proper xg xq (col.trans same.symm)
    rw [eq] at ends
    simp only [load,rep.avoids_peak P r c proper qr same zero _ ends.1,
      rep.avoids_peak P r c proper qr same zero _ ends.2]
  by_cases l : c (left G e) = c r
  · exact via endsL l
  by_cases h : c (right G e) = c r
  · exact via endsR h
  exact rep.preserves_base P r c proper e l h

theorem star_size (x : Fin n) : (Finset.univ.filter (atVertex (G := G) x)).card = 3 := by
  let term (d : Dart G) : Nat := if d.val.1 = x then 1 else 0
  have count : (∑ d, term d) = 3 := by
    simp only [term,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have c := Fintype.card_congr (starEquiv G x)
    rwa [Fintype.card_subtype,Fintype.card_coe,List.toFinset_card_of_nodup (G.simple x).1,G.cubic] at c
  rw [←(orientations G).sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib] at count
  have st : (Finset.univ.filter (atVertex (G := G) x)).card =
      ∑ e : Edge G, if atVertex x e then 1 else 0 := by
    simp only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  rw [st]
  refine Eq.trans (Finset.sum_congr rfl (fun e _ => ?_)) count
  change (if atVertex x e then 1 else 0) = (if src G e = x then 1 else 0) + (if dst G e = x then 1 else 0)
  have ne : src G e ≠ dst G e := unequal G e.val
  by_cases a : src G e = x <;> by_cases b : dst G e = x <;> simp_all [atVertex]

private theorem attach_two {f : Fin n → ℚ} (nonneg : ∀ e, 0 ≤ load P f e)
    {x : Fin n} {a d b : Edge G} (xa : atVertex x a) (xd : atVertex x d) (xb : atVertex x b)
    (ma : a ∉ support P f) (md : d ∉ support P f) (base : b ∈ support P f) (ad : a ≠ d) :
    (support P (anchorPotential P f x)).card = (support P f).card + 2 := by
  let star := Finset.univ.filter (atVertex (G := G) x)
  have sub : ({a,d,b} : Finset (Edge G)) ⊆ star := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp_all [star]
  have ab : a ≠ b := fun h => ma (h ▸ base)
  have db : d ≠ b := fun h => md (h ▸ base)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [show star.card = 3 from star_size x]
    simp [ad,ab,db])
  have all {e} (h : atVertex x e) : e = a ∨ e = d ∨ e = b := by
    have mem : e ∈ star := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simpa [←eq] using mem
  have union : support P (anchorPotential P f x) = insert a (insert d (support P f)) := by
    ext e
    by_cases h : atVertex x e
    · have pos : e ∈ support P (anchorPotential P f x) := by
        simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,anchor_load,if_pos h]
        linarith [nonneg e]
      simp only [pos,true_iff,Finset.mem_insert]
      exact (all h).imp id (Or.imp id (fun (eq : e = b) => eq ▸ base))
    · have ha : e ≠ a := fun eq => h (eq ▸ xa)
      have hd : e ≠ d := fun eq => h (eq ▸ xd)
      simp [support,anchor_load,h,ha,hd]
  rw [union,Finset.card_insert_of_not_mem (by simp [ad,ma]),Finset.card_insert_of_not_mem md]

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- For any incoming wedge of an integer saddle, derive an actual remaining
peak from the supplied classes, repair the entire ray, then attach the peak
triangle. All cardinality and positivity statements refer to this explicit
final potential. -/
theorem saddle_anchor_data (ra : r.val ∈ A) (sq : r.val.length = 4) {t z}
    (saddle : 2 ≤ arity P r t) (wedge : LowWedge P r t z) :
    ∃ (k : Nat) (f : Fin n → ℚ) (q : Face G) (x : Fin n), Repaired P r k t f ∧ q.val ∈ A ∧ q ≠ r ∧
      arity P r q = 0 ∧ x ∈ q.val ∧ P.part x = false ∧
      (support P (anchorPotential P f x)).card + 3 * slots P r 0 B = 2*A.length+B.length ∧
      (∀ e, 0 ≤ load P (anchorPotential P f x) e) ∧
      ∃ e : Edge G, atVertex x e ∧ load P (anchorPotential P f x) e = 2 := by
  classical
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have tc := saddle_root_color P r c proper saddle
  have ta : t.val ∈ A := by
    by_contra miss
    simp only [c,classColor,if_neg miss,if_pos ra] at tc
    split at tc <;> revert tc <;> decide
  have eq := arity_le_two P r sq t
  have pos : 0 < slots P r 2 A := by
    apply List.countP_pos_iff.mpr
    exact ⟨t.val,ta,by simp [faceArity,List.mem_toFinset.mp t.property,show arity P r t = 2 by omega]⟩
  have quota := (zero_slot_quota P r part ac bc cc qa qb qc ra sq).1
  let holes := A.filter (fun f => faceArity P r f == 0)
  have size : 2 ≤ holes.length := by
    change 2 ≤ (List.filter _ A).length
    rw [←List.countP_eq_length_filter]
    change 2 ≤ slots P r 0 A
    omega
  have nd := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
  obtain ⟨g,gm,gr⟩ : ∃ g ∈ holes, g ≠ r.val := by
    by_contra! only
    have cap := packing_length holes [r.val] (nd.filter _) (fun g hg => by simp [only g hg])
    simp at cap; omega
  obtain ⟨ga,gz⟩ := List.mem_filter.mp gm
  let q : Face G := ⟨g,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [ga]))⟩
  have qr : q ≠ r := fun e => gr (congrArg Subtype.val e)
  have same : c q = c r := by simp [c,classColor,q,ga,ra]
  have zero : arity P r q = 0 := by simpa [faceArity,List.mem_toFinset.mp q.property,q] using gz
  obtain ⟨k,p,u,f,_,_,rep,card,unit⟩ := saddle_wedge_repair P r saddle wedge
  let F := rhombusPotential f u z
  obtain ⟨x,a,d,b,xq,black,xa,xd,xb,base,ma,md,ad,_⟩ := Branch600.peak_anchor P r c proper qr same zero
  have keep (e) (he : atVertex x e) : load P F e = if selected P r e then 1 else 0 :=
    (rep.star_at_peak P r c proper qr same zero xq he).trans (height_load P r e)
  have cap : support P (initial P r) = Finset.univ.filter (selected P r) := by
    ext e
    simp only [support,initial,Finset.mem_filter,Finset.mem_univ,true_and,height_load]
    rw [show load P (initial P r) e = _ from height_load P r e]
    split <;> simp_all
  have test {e} (he : atVertex x e) : e ∈ support P F ↔ selected P r e := by
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,keep _ he]
    split <;> simp_all
  have nn (e) : 0 ≤ load P F e := by rcases unit e with l|l <;> change load P F e = _ at l <;> rw [l] <;> decide
  have sz := attach_two P nn xa xd xb (fun h => ma (Finset.mem_filter.mpr ⟨by simp,(test xa).mp h⟩))
    (fun h => md (Finset.mem_filter.mpr ⟨by simp,(test xd).mp h⟩)) ((test xb).mpr (Finset.mem_filter.mp base).2) ad
  rw [cap] at card
  have budget := raw_budget part ac bc cc qa qb qc P r ra sq
  change (support P F).card = _ at card
  refine ⟨k+1,F,q,x,rep,ga,qr,zero,xq,black,by omega,?_,b,xb,?_⟩
  · intro e; rw [anchor_load]; split <;> linarith [nn e]
  · rw [anchor_load,if_pos xb,keep b xb,if_pos (Finset.mem_filter.mp base).2]; norm_num

theorem saddle_construction (ra : r.val ∈ A) (sq : r.val.length = 4) {t z}
    (saddle : 2 ≤ arity P r t) (wedge : LowWedge P r t z) :
    ∃ (k : Nat) (f : Fin n → ℚ) (q : Face G) (x : Fin n), Repaired P r k t f ∧ q.val ∈ A ∧ q ≠ r ∧
      arity P r q = 0 ∧ x ∈ q.val ∧
      (support P (anchorPotential P f x)).card + 3 * slots P r 0 B = 2*A.length+B.length ∧
      (∀ e, 0 ≤ load P (anchorPotential P f x) e) ∧
      ∃ e : Edge G, atVertex x e ∧ load P (anchorPotential P f x) e = 2 := by
  obtain ⟨k,f,q,x,rep,qa',qr,z,xq,_,rest⟩ :=
    saddle_anchor_data P r part ac bc cc qa qb qc ra sq saddle wedge
  exact ⟨k,f,q,x,rep,qa',qr,z,xq,rest⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.saddle_construction
