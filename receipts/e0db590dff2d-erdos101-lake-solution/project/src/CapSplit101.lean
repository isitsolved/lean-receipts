import CapCDF101
import CapSupport101

/-!
# Exact finite angular energy and its telescoping identity

Mass throughout this file is unnormalized. Divide by the square of
the total number of primal points to obtain the global probability
convention, or by a selected root count for a local probability.
-/
namespace CapSplit101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101

variable {H T R U V : Type} [Field R]

theorem perm_mass {l m : List H} (h : l.Perm m) (f : H → R) : mass l f=mass m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [mass_cons,mass_cons,ih]
  | swap a b l => simp only [mass_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem flat_mass (l : List U) (g : U → List H) (f : H → R) :
    mass (l.flatMap g) f = mass l (fun a => mass (g a) f) := by
  induction l with
  | nil => rw [List.flatMap_nil,mass_nil,mass_nil]
  | cons a l ih => rw [List.flatMap_cons,mass_append,ih,mass_cons]

theorem split_count {l : List H} {cs : List U} {g : U → List H}
    (hs : (cs.flatMap g).Perm l) : mass cs (fun b => cnt R (g b).length) = cnt R l.length := by
  have h₁ := perm_mass hs (fun _ => (1:R))
  rw [flat_mass,mass_const] at h₁
  simp only [mass_const] at h₁
  have he (b : U) : cnt R (g b).length*1=cnt R (g b).length := by grind
  rw [mass_congr _ (fun b _ => he b)] at h₁
  grind

def mean (l : List H) (f : H → R) := mass l f / cnt R l.length

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem expand_mean (l : List H) (f : H → R) : cnt R l.length*mean l f=mass l f := by
  cases l with
  | nil => rw [List.length_nil,cnt_zero,mass_nil]; grind
  | cons a l =>
    have h₁ := cnt_pos (R := R) (by simp : 0 < (a::l).length)
    have h₂ := Field.div_mul_cancel (x := mass (a::l) f)
      (by grind : cnt R (a::l).length ≠ 0)
    unfold mean
    grind

theorem mean_bits (l : List H) (f : H → R) (hf : ∀ x ∈ l, f x=0 ∨ f x=1) :
    0 ≤ mean l f ∧ mean l f ≤ 1 := by
  have h₁ := mass_nonneg l (f := f) (fun x hx => by have := hf x hx; grind)
  have h₂ := mass_le l (f := f) (g := fun _ => (1:R)) (fun x hx => by have := hf x hx; grind)
  rw [mass_const] at h₂
  by_cases ht : 0 < l.length
  · have h₃ := cnt_pos (R := R) ht
    have he := expand_mean l f
    constructor <;> apply le_mul_cancel h₃ <;> grind
  · have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he,mean,mass_nil]
    grind

theorem scalar_split {l : List H} {cs : List U} {g : U → List H}
    (hs : (cs.flatMap g).Perm l) (f : H → R) :
    mass cs (fun b => cnt R (g b).length *
      ((mean (g b) f-mean l f)*(mean (g b) f-mean l f))) =
    mass cs (fun b => cnt R (g b).length*(mean (g b) f*mean (g b) f))-
      cnt R l.length*(mean l f*mean l f) := by
  have h₁ := perm_mass hs f
  rw [flat_mass] at h₁
  have he (b : U) : cnt R (g b).length*((mean (g b) f-mean l f)*(mean (g b) f-mean l f)) =
      cnt R (g b).length*(mean (g b) f*mean (g b) f)-
      2*mean l f*mass (g b) f+cnt R (g b).length*(mean l f*mean l f) := by
    rw [← expand_mean]
    grind
  rw [mass_congr _ (fun b _ => he b),mass_add,mass_sub,mass_mul,mass_mul_right,h₁,split_count hs]
  rw [← expand_mean l f]
  grind

structure Detector (H T R : Type) [Field R] [LE R] where
  labels : List T
  wt : T → R
  read : T → H → R
  budget : mass labels wt ≤ 54
  positive : ∀ t ∈ labels, 0 ≤ wt t
  bits : ∀ t ∈ labels, ∀ p, read t p=0 ∨ read t p=1

variable {cs : List U} {g : U → List H} {l : List H} (S : Detector H T R)

def score (l : List H) := mass S.labels fun t =>
  S.wt t*(cnt R l.length*(mean l (S.read t)*mean l (S.read t)))

def jump (l r : List H) := mass S.labels fun t =>
  S.wt t*((mean r (S.read t)-mean l (S.read t))*(mean r (S.read t)-mean l (S.read t)))

def charge (l : List H) (cs : List U) (g : U → List H) :=
  mass cs fun b => cnt R (g b).length*jump S l (g b)

theorem score_nonneg (l : List H) : 0 ≤ score S l :=
  mass_nonneg _ (fun t ht => OrderedRing.mul_nonneg (S.positive t ht)
    (OrderedRing.mul_nonneg (cnt_nonneg _) (sq_nonneg _)))

theorem score_max (l : List H) : score S l ≤ 54*cnt R l.length := by
  have he (t : T) (ht : t ∈ S.labels) :
      S.wt t*(cnt R l.length*(mean l (S.read t)*mean l (S.read t))) ≤ S.wt t*cnt R l.length := by
    obtain ⟨h₁,h₂⟩ := mean_bits l (S.read t) (fun p _ => S.bits t ht p)
    have h₃ : mean l (S.read t)*mean l (S.read t) ≤ 1 := by
      have := mul_le h₁ h₁ h₂ h₂
      grind
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (cnt_nonneg (R := R) l.length)
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (S.positive t ht)
  have h₁ := mass_le _ he
  rw [mass_mul_right] at h₁
  exact Std.IsPreorder.le_trans _ _ _ h₁
    (OrderedRing.mul_le_mul_of_nonneg_right S.budget (cnt_nonneg _))

theorem jump_nonneg (l r : List H) : 0 ≤ jump S l r :=
  mass_nonneg _ (fun t ht => OrderedRing.mul_nonneg (S.positive t ht) (sq_nonneg _))

theorem charge_nonneg (l : List H) (cs : List U) (g : U → List H) :
    0 ≤ charge S l cs g :=
  mass_nonneg _ (fun _ _ => OrderedRing.mul_nonneg (cnt_nonneg _) (jump_nonneg S _ _))

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem jump_same (l : List H) : jump S l l=0 := by
  unfold jump
  exact (mass_congr _ (g := fun _ => (0:R)) (fun _ _ => by grind)).trans (mass_zero _)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem charge_zero (h : ∀ b ∈ cs, g b=[] ∨ g b=l) : charge S l cs g=0 := by
  unfold charge
  refine (mass_congr _ (g := fun _ => (0:R)) ?_).trans (mass_zero _)
  intro b hb
  rcases h b hb with he | he
  · rw [he,List.length_nil,cnt_zero]; grind
  · rw [he,jump_same]; grind

theorem variance (hs : (cs.flatMap g).Perm l) :
    charge S l cs g = mass cs (fun b => score S (g b))-score S l := by
  unfold charge jump score
  simp only [← mass_mul]
  rw [swap_mass cs S.labels,swap_mass cs S.labels,← mass_sub]
  apply mass_congr
  intro t _
  have he (b : U) : cnt R (g b).length *
      (S.wt t*((mean (g b) (S.read t)-mean l (S.read t))*
        (mean (g b) (S.read t)-mean l (S.read t)))) =
      S.wt t*(cnt R (g b).length*((mean (g b) (S.read t)-mean l (S.read t))*
        (mean (g b) (S.read t)-mean l (S.read t)))) := by grind
  rw [mass_congr _ (fun b _ => he b),mass_mul,scalar_split hs,mass_mul]
  grind

open CapShift101 CapPlaced101 CapSupport101

variable {J : R} (Z : List H) (u : H → R×R)

noncomputable def cost (J : R) (Z : List H) (u : H → R×R) (a : Tag) :=
  charge S (atTag J Z u a) (children a) (atTag J Z u)

theorem cost_nonneg (J : R) (a : Tag) : 0 ≤ cost S J Z u a :=
  charge_nonneg _ _ _ _

theorem cost_support (hJ : 0 < J) (ha : Accumulates R) :
    ∃ n, ∀ a : Tag, a ∉ forestTags n → cost S J Z u a=0 := by
  obtain ⟨n,hn⟩ := finite_support hJ ha Z u
  refine ⟨n,?_⟩
  intro a ha'
  apply charge_zero
  intro b hb
  rcases hn a ha' with h | ⟨c,_,he,he'⟩
  · exact .inl (h.2 b hb)
  · by_cases heq : b=c
    · exact .inr (heq.symm ▸ he)
    · exact .inl (he' b hb heq)

theorem level_counts (hJ : 0 < J) (n : Nat) :
    mass (levels n) (fun a => cnt R (atTag J Z u a).length) ≤ 3*cnt R Z.length := by
  induction n with
  | zero =>
    have h (a : Tag) := cnt_mono (R := R) (atTag_length J Z u a)
    have h₁ := h (0,[])
    have h₂ := h (1,[])
    have h₃ := h (2,[])
    simp only [levels,topTags,mass_cons,mass_nil]
    grind
  | succ n ih =>
    rw [levels,flat_mass]
    have he (a : Tag) :
        mass (children a) (fun b => cnt R (atTag J Z u b).length) =
        cnt R (atTag J Z u a).length :=
      split_count (g := atTag J Z u) (partition hJ a Z u)
    rw [mass_congr _ (fun a _ => he a)]
    exact ih

theorem level_identity (hJ : 0 < J) (n : Nat) :
    mass (levels n) (cost S J Z u) =
      mass (levels (n+1)) (fun a => score S (atTag J Z u a)) -
      mass (levels n) (fun a => score S (atTag J Z u a)) := by
  rw [levels,flat_mass,← mass_sub]
  apply mass_congr
  intro a _
  exact variance S (g := atTag J Z u) (partition hJ a Z u)

theorem forest_identity (hJ : 0 < J) (n : Nat) :
    mass (forestTags n) (cost S J Z u) =
      mass (levels n) (fun a => score S (atTag J Z u a)) -
      mass topTags (fun a => score S (atTag J Z u a)) := by
  induction n with
  | zero => rw [forestTags,levels,mass_nil]; grind
  | succ n ih =>
    rw [forestTags,mass_append,ih,level_identity S Z u hJ]
    grind

theorem forest_budget (hJ : 0 < J) (n : Nat) :
    mass (forestTags n) (cost S J Z u) ≤ 162*cnt R Z.length := by
  have h₁ := level_counts Z u hJ n
  have h₂ := mass_le (levels n) (fun a _ => score_max S (atTag J Z u a))
  rw [mass_mul] at h₂
  have h₃ := mass_nonneg topTags (fun a _ => score_nonneg S (atTag J Z u a))
  rw [forest_identity S Z u hJ n]
  grind

variable {s : List V} {X : V → R} {A : List (Arc R)}

noncomputable def angular (h : Mesh s X A) (η : R) (z : Quad R) :
    Detector (V×V) (Index R) R :=
  ⟨codes A,wgt,sensor η z X,by rw [h.budget]; grind,h.wgt_pos,
    fun t _ u => signal_bit η z X t.1 t.2 u⟩

theorem one_term {l : List H} {f : H → R} {x : H}
    (hf : ∀ a ∈ l, 0 ≤ f a) (hx : x ∈ l) : f x ≤ mass l f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [mass_cons]
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hf
    rcases List.mem_cons.mp hx with he | he
    · have := mass_nonneg l h₂
      rw [he]
      grind
    · have := ih h₂ he
      grind

noncomputable def avg (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (l : List (V×V)) (p : Rectangle R) := mean l (signal η z X ij p)

noncomputable def diff (η : R) (z : Quad R) (X : V → R) (ij : Role×Role)
    (l r : List (V×V)) (p : Rectangle R) := avg η z X ij r p-avg η z X ij l p

theorem component (h : Mesh s X A) (η : R) (z : Quad R) {i j : Role} (hb : Before i j)
    (l r : List (V×V)) : energy A (diff η z X (i,j) l r) ≤ jump (angular h η z) l r := by
  unfold jump angular
  simp only
  rw [codes_mass]
  change energy A (diff η z X (i,j) l r) ≤
    mass families (fun ij => energy A (diff η z X ij l r))
  refine one_term (f := fun ij => energy A (diff η z X ij l r)) ?_ ((family_mem i j).mpr hb)
  intro ij _
  exact mass_nonneg _ (fun p hp => OrderedRing.mul_nonneg (h.positive hp) (sq_nonneg _))

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mean_pair (h : Mesh s X A) (η : R) (z : Quad R) (ij : Role×Role)
    {f : R → R → R} {B : R} (hf : Test f B) {l : List (V×V)} (hl : l ⊆ atoms s η z X) :
    pair A f (avg η z X ij l)=mean l (observable η z X ij f) := by
  unfold pair avg mean
  simp only [Field.div_eq_mul_inv]
  have he (p : Rectangle R) : mass l (signal η z X ij p)*(cnt R l.length)⁻¹*coeff f p=
      mass l (fun u => signal η z X ij p u*coeff f p)*(cnt R l.length)⁻¹ := by
    rw [mass_mul_right]
    grind
  rw [mass_congr _ (fun p _ => he p),mass_mul_right,swap_mass]
  have h₁ := mass_congr l (fun u hu => h.exact_signal η z ij hf u (hl hu))
  rw [h₁]

theorem mean_test (h : Mesh s X A) (η : R) (z : Quad R) {i j : Role} (hb : Before i j)
    {f : R → R → R} {B : R} (hf : Test f B) (hB : 0 ≤ B)
    {l r : List (V×V)} (hl : l ⊆ atoms s η z X) (hr : r ⊆ atoms s η z X) :
    let val := observable η z X (i,j) f
    (mean r val-mean l val)*(mean r val-mean l val) ≤ 9*B*B*jump (angular h η z) l r := by
  have he : pair A f (diff η z X (i,j) l r) =
      pair A f (avg η z X (i,j) r)-pair A f (avg η z X (i,j) l) := by
    unfold pair diff
    rw [← mass_sub]
    exact mass_congr _ (fun _ _ => by grind)
  have h₁ := h.dual f (diff η z X (i,j) l r) (h.test_bound hf hB)
  rw [he,mean_pair h η z _ hf hr,mean_pair h η z _ hf hl] at h₁
  exact Std.IsPreorder.le_trans _ _ _ h₁ (OrderedRing.mul_le_mul_of_nonneg_left
    (component h η z hb l r) (by have := sq_nonneg B; grind))

noncomputable def part (η : R) (z : Quad R) (X : V → R) (i j : Role) (l : List (V×V)) :=
  cnt R (choose l (Family η z X i j)).length / cnt R l.length

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem anchor (η : R) (z : Quad R) (X : V → R) (i j : Role) (l : List (V×V)) :
    avg η z X (i,j) l ((1,2),(1,2))=part η z X i j l := by
  unfold avg mean part
  rw [mass_congr _ (fun u _ => terminal η z X (i,j) u)]
  rw [← tally_cnt]
  rfl

theorem mass_jump (h : Mesh s X A) (η : R) (z : Quad R) {i j : Role} (hb : Before i j)
    (l r : List (V×V)) :
    let t := part η z X i j r-part η z X i j l
    t*t ≤ jump (angular h η z) l r := by
  let f := diff η z X (i,j) l r
  have hv := cart_mem h.terminal h.terminal
  have hp (p : Rectangle R) (hp : p ∈ cart A A) :
      0 ≤ weight p*(f p*f p) := OrderedRing.mul_nonneg (h.positive hp) (sq_nonneg _)
  have ht := one_term hp hv
  have hw : weight (((1:R),2),(1,2))=1 := by unfold weight CapCDF101.gap; grind
  rw [hw] at ht
  apply Std.IsPreorder.le_trans _ _ _ _ (component h η z hb l r)
  have he : f ((1,2),(1,2))=part η z X i j r-part η z X i j l := by
    unfold f diff
    rw [anchor,anchor]
  rw [he] at ht
  change _ ≤ energy A f
  unfold energy
  grind

end CapSplit101

#print axioms CapSplit101.mean_bits
#print axioms CapSplit101.scalar_split
#print axioms CapSplit101.score_max
#print axioms CapSplit101.charge_nonneg
#print axioms CapSplit101.variance
#print axioms CapSplit101.cost_support
#print axioms CapSplit101.level_counts
#print axioms CapSplit101.forest_identity
#print axioms CapSplit101.forest_budget
#print axioms CapSplit101.angular
#print axioms CapSplit101.mean_test
#print axioms CapSplit101.mass_jump
