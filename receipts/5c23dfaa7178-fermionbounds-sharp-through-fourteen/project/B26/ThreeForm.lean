import B26.Maximum

/-! Annihilators in arbitrary complex orthonormal orbital bases. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]

def innerC (x y : State ι) : ℂ := ∑ s, conj (x s) * y s

lemma innerC_self (x : State ι) : innerC x x = (sq x : ℂ) := by
  rw [sq_eq]
  simp [innerC,Complex.conj_mul']

lemma innerC_flip (x y : State ι) : conj (innerC x y) = innerC y x := by
  simp [innerC,mul_comm]

lemma innerC_add (x y z : State ι) :
    innerC (x+y) z = innerC x z + innerC y z := by
  simp [innerC,add_mul,sum_add_distrib]

lemma innerC_add' (x y z : State ι) :
    innerC x (y+z) = innerC x y + innerC x z := by
  simp [innerC,mul_add,sum_add_distrib]

lemma innerC_smul (a : ℂ) (x y : State ι) :
    innerC (a • x) y = conj a * innerC x y := by
  simp [innerC,mul_assoc,mul_sum]

lemma innerC_smul' (a : ℂ) (x y : State ι) :
    innerC x (a • y) = a * innerC x y := by
  simp [innerC,mul_left_comm,mul_sum]

lemma innerC_sum {α : Type*} (s : Finset α) (f : α → State ι) (y : State ι) :
    innerC (∑ i ∈ s, f i) y = ∑ i ∈ s, innerC (f i) y := by
  simp only [innerC,Finset.sum_apply,map_sum,sum_mul]
  rw [sum_comm]

lemma innerC_sum' {α : Type*} (s : Finset α) (f : α → State ι) (x : State ι) :
    innerC x (∑ i ∈ s, f i) = ∑ i ∈ s, innerC x (f i) := by
  simp only [innerC,Finset.sum_apply,mul_sum]
  rw [sum_comm]

lemma innerC_empty {x : State ι} (hx : Degree 0 x) (y : State ι) :
    innerC x y = conj (x ∅) * y ∅ := by
  exact sum_eq_single_of_mem ∅ (mem_univ _) (fun s _ hs =>
    by simp [hx s (mt card_eq_zero.mp hs)])

structure Frame (ι : Type*) [Fintype ι] [LinearOrder ι] where
  vec : ι → ι → ℂ
  unit : ∀ i, ∑ j, ‖vec i j‖^2 = 1
  complete : ∀ j k, ∑ i, vec i j * conj (vec i k) = if j = k then 1 else 0


variable [LinearOrder ι]

lemma adj_innerC (e : ι → ℂ) (x y : State ι) :
    innerC (create e x) y = innerC x (annihilate e y) := by
  have h (w : State ι) : (innerC (create e w) y).re = (innerC w (annihilate e y)).re := by
    simpa only [innerC,Complex.re_sum,ip] using adj_c e w y
  have eq : create e (Complex.I • x) = Complex.I • create e x := by
    simp only [create,cre_scale,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  apply Complex.ext (h x)
  have hh := h (Complex.I • x)
  rw [eq,innerC_smul,innerC_smul] at hh
  simpa using hh

lemma ann_anti (i j : ι) (x : State ι) :
    ann i (ann j x) + ann j (ann i x) = 0 := by
  let z := ann i (ann j x) + ann j (ann i x)
  apply (sq_zero_iff _).mp
  have he := congrArg (fun u => ip u x) (cre_index i j z)
  rw [ip_add,adjoint,adjoint,adjoint,adjoint,ip_comm z,ip_comm z,add_comm,← ip_add] at he
  exact he.trans (by simp [ip])

lemma ann_anti_c (e f : ι → ℂ) (x : State ι) :
    annihilate e (annihilate f x) = (-1 : ℂ) • annihilate f (annihilate e x) := by
  unfold annihilate
  simp only [ann_finsum,ann_scale,smul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [eq_neg_of_add_eq_zero_left (ann_anti i j x),smul_neg,smul_neg,neg_one_smul,
    smul_comm (conj (e i)) (conj (f j))]

namespace Frame
variable (U : Frame ι)

def cut (i : ι) (x : State ι) := annihilate (U.vec i) x

lemma deg {p : ℕ} {x : State ι} (h : Degree (p+1) x) (i : ι) :
    Degree p (U.cut i x) := by
  intro s hs
  rw [cut,annihilate,Finset.sum_apply]
  exact sum_eq_zero fun j _ => by rw [Pi.smul_apply,ann_deg h j s hs,smul_zero]

lemma anti (V : Frame ι) (i j : ι) (x : State ι) :
    U.cut i (V.cut j x) = (-1:ℂ) • V.cut j (U.cut i x) := ann_anti_c ..

lemma number_c {p : ℕ} {x : State ι} (h : Degree p x) :
    ∑ i, create (U.vec i) (U.cut i x) = (p:ℂ) • x := by
  have aux (v : ι → ℂ) (j : ι) : cre j (annihilate v x) = ∑ k, conj (v k) • cre j (ann k x) := by
    funext s
    by_cases hs : j ∈ s <;> simp [annihilate,cre,hs,Finset.sum_apply,mul_sum,mul_left_comm]
  rw [← Complex.ofReal_natCast,Complex.coe_smul,← number h]
  simp only [cut,create,aux,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_smul,U.complete]
  simp [ite_smul]

lemma trace_c {p : ℕ} {x : State ι} (h : Degree p x) (y : State ι) :
    ∑ i, innerC (U.cut i x) (U.cut i y) = (p:ℂ) * innerC x y := by
  have e := congrArg (fun w => innerC w y) (U.number_c h)
  simpa only [innerC_sum,adj_innerC,innerC_smul,map_natCast,cut] using e

lemma trace_sq {p : ℕ} {x : State ι} (h : Degree p x) :
    ∑ i, sq (U.cut i x) = (p:ℝ) * sq x := by
  have e := U.trace_c h x
  simp only [innerC_self] at e
  exact_mod_cast e

lemma peel {p : ℕ} {x : State ι} (h : Degree p x) (y z : State ι) :
    ∑ i, innerC (wedge (U.cut i x) y) (U.cut i z) =
      (p:ℂ) * innerC (wedge x y) z := by
  have hw (e : ι → ℂ) (u : State ι) :
      wedge (create e u) y = create e (wedge u y) := by
    simp only [create,wedge_lsum,wedge_cl,cre_wedge_l]
  have e := congrArg (fun w => innerC (wedge w y) z) (U.number_c h)
  simpa only [wedge_lsum,hw,innerC_sum,adj_innerC,wedge_cl,innerC_smul,map_natCast,cut] using e

end Frame
end
end B26.Fock

/-! Ordered tensor coordinates for three-forms. A determinant occurs six
times in the sum of squares of the ordered coordinates. -/
namespace B26.Fock.Frame
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (U : Frame ι)

def pair (x : State ι) (i j : ι) := U.cut j (U.cut i x)
def triple (x : State ι) (i j k : ι) := U.cut k (U.pair x i j)
def coeff (x : State ι) (i j k : ι) := U.triple x i j k ∅

lemma scale (i : ι) (a : ℂ) (x : State ι) : U.cut i (a • x) = a • U.cut i x := by
  simp only [cut,annihilate,smul_sum,ann_scale]
  exact sum_congr rfl fun j _ => smul_comm _ _ _

lemma plus (i : ι) (x y : State ι) : U.cut i (x+y) = U.cut i x + U.cut i y := by
  simp only [cut,annihilate,ann_add,smul_add,sum_add_distrib]

lemma pair_deg {x : State ι} (hx : Degree 3 x) (i j : ι) :
    Degree 1 (U.pair x i j) := U.deg (U.deg hx i) j

lemma triple_deg {x : State ι} (hx : Degree 3 x) (i j k : ι) :
    Degree 0 (U.triple x i j k) := U.deg (U.pair_deg hx i j) k

lemma swap12 (x : State ι) (i j k : ι) :
    U.coeff x i j k = -U.coeff x j i k := by
  unfold coeff triple pair
  rw [U.anti U j i,U.scale,neg_one_smul,Pi.neg_apply]

lemma swap23 (x : State ι) (i j k : ι) :
    U.coeff x i j k = -U.coeff x i k j := by
  unfold coeff triple pair
  rw [U.anti U k j,neg_one_smul,Pi.neg_apply]

lemma cycle3 (x : State ι) (i j k : ι) :
    U.coeff x i j k = U.coeff x k i j := by
  rw [U.swap23 x i j k,U.swap12 x i k j,neg_neg]

lemma trace_one {x : State ι} (hx : Degree 1 x) (z : State ι) :
    ∑ i, conj (U.cut i x ∅) * U.cut i z ∅ = innerC x z := by
  have h := U.trace_c hx z
  simp only [fun i => innerC_empty (U.deg hx i),Nat.cast_one,one_mul] at h
  exact h

lemma coord_pair {x : State ι} (hx : Degree 3 x) (z : State ι) (i j k l : ι) :
    ∑ m, conj (U.coeff x m i j) * U.coeff z m k l =
      innerC (U.pair x i j) (U.pair z k l) := by
  simp_rw [← U.cycle3 x i j,← U.cycle3 z k l]
  exact U.trace_one (U.pair_deg hx i j) _

lemma coord_one {x : State ι} (hx : Degree 3 x) (z : State ι) (i j : ι) :
    ∑ k, ∑ l, conj (U.coeff x k l i) * U.coeff z k l j =
      2 * innerC (U.cut i x) (U.cut j z) := by
  simp_rw [U.cycle3 x _ _ i,U.cycle3 z _ _ j]
  have h (k : ι) : ∑ l, conj (U.coeff x i k l) * U.coeff z j k l =
      innerC (U.pair x i k) (U.pair z j k) := U.trace_one (U.pair_deg hx i k) _
  simp_rw [h]
  simpa only [pair,Nat.cast_ofNat] using U.trace_c (U.deg hx i) (U.cut j z)

lemma coord_three {x : State ι} (hx : Degree 3 x) (z : State ι) :
    ∑ i, ∑ j, ∑ k, conj (U.coeff x i j k) * U.coeff z i j k =
      6 * innerC x z := by
  have h (i j : ι) : ∑ k, conj (U.coeff x i j k) * U.coeff z i j k =
      innerC (U.pair x i j) (U.pair z i j) := U.trace_one (U.pair_deg hx i j) _
  simp_rw [h,pair,fun i => U.trace_c (U.deg hx i) (U.cut i z)]
  rw [← mul_sum,U.trace_c hx]; norm_num; ring

lemma peel_one {x : State ι} (hx : Degree 1 x) (y z : State ι) :
    ∑ i, conj (U.cut i x ∅) * innerC y (U.cut i z) = innerC (wedge x y) z := by
  have h := U.peel hx y z
  simp only [fun i => wedge_empty (U.deg hx i),innerC_smul,Nat.cast_one,one_mul] at h
  exact h

lemma peel_two {x : State ι} (hx : Degree 2 x) (y z : State ι) :
    ∑ i, ∑ j, conj (U.pair x i j ∅) * innerC y (U.pair z i j) =
      2 * innerC (wedge x y) z := by
  simp only [pair,fun i => U.peel_one (U.deg hx i) y (U.cut i z)]
  simpa only [Nat.cast_ofNat] using U.peel hx y z

lemma peel_three {x : State ι} (hx : Degree 3 x) (y z : State ι) :
    ∑ i, ∑ j, ∑ k, conj (U.coeff x i j k) * innerC y (U.triple z i j k) =
      6 * innerC (wedge x y) z := by
  change ∑ i, ∑ j, ∑ k, conj (U.pair (U.cut i x) j k ∅) *
    innerC y (U.pair (U.cut i z) j k) = _
  simp only [fun i => U.peel_two (U.deg hx i) y (U.cut i z)]
  rw [← mul_sum,U.peel hx]; norm_num; ring

end
end B26.Fock.Frame

/-! The eight terms obtained by applying three contractions to a wedge
product. The alternating tensor of coefficients reduces these to four. -/
namespace B26.Fock.Frame
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (U : Frame ι)

def bracket (x : State ι) (f : ι → ι → ι → ℂ) :=
  ∑ i, ∑ j, ∑ k, conj (U.coeff x i j k) * f i j k

lemma bracket12 (x : State ι) (f : ι → ι → ι → ℂ) :
    U.bracket x (fun i j k => f j i k) = -U.bracket x f := by
  unfold bracket
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [U.swap12 x j i k,map_neg,neg_mul]

lemma bracket23 (x : State ι) (f : ι → ι → ι → ℂ) :
    U.bracket x (fun i j k => f i k j) = -U.bracket x f := by
  unfold bracket
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [U.swap23 x i k j,map_neg,neg_mul]

lemma cut_product {p : ℕ} {x : State ι} (hx : Degree p x) (i : ι) (y : State ι) :
    U.cut i (wedge x y) =
    wedge (U.cut i x) y + ((-1:ℂ)^p) • wedge x (U.cut i y) :=
  annihilate_wedge hx _ _

lemma eight {x : State ι} (hx : Degree 3 x) (y : State ι) (i j k : ι) :
    innerC y (U.triple (wedge x y) i j k) =
    innerC y (wedge (U.triple x i j k) y) -
    innerC y (wedge (U.pair x i j) (U.cut k y)) +
    innerC y (wedge (U.pair x i k) (U.cut j y)) -
    innerC y (wedge (U.pair x j k) (U.cut i y)) +
    innerC y (wedge (U.cut i x) (U.pair y j k)) -
    innerC y (wedge (U.cut j x) (U.pair y i k)) +
    innerC y (wedge (U.cut k x) (U.pair y i j)) -
    innerC y (wedge x (U.triple y i j k)) := by
  unfold triple pair
  simp only [U.cut_product hx,fun l => U.cut_product (U.deg hx l),
    fun l m => U.cut_product (U.deg (U.deg hx l) m), U.plus,U.scale,innerC_add',innerC_smul']
  ring

def first (x y : State ι) (i j k : ι) := innerC y (wedge (U.pair x i j) (U.cut k y))
def second (x y : State ι) (i j k : ι) := innerC y (wedge (U.cut i x) (U.pair y j k))

lemma four {x : State ι} (hx : Degree 3 x) (y : State ι) :
    6 * innerC (wedge x y) (wedge x y) =
      U.bracket x (fun i j k => innerC y (wedge (U.triple x i j k) y)) -
      3 * U.bracket x (U.first x y) + 3 * U.bracket x (U.second x y) -
      U.bracket x (fun i j k => innerC y (wedge x (U.triple y i j k))) := by
  have e : 6 * innerC (wedge x y) (wedge x y) =
      U.bracket x (fun i j k => innerC y (wedge (U.triple x i j k) y)) -
      U.bracket x (U.first x y) +
      U.bracket x (fun i j k => U.first x y i k j) -
      U.bracket x (fun i j k => U.first x y j k i) +
      U.bracket x (U.second x y) -
      U.bracket x (fun i j k => U.second x y j i k) +
      U.bracket x (fun i j k => U.second x y k i j) -
      U.bracket x (fun i j k => innerC y (wedge x (U.triple y i j k))) := by
    rw [← U.peel_three hx y (wedge x y)]
    simp only [bracket,first,second,U.eight hx,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have h1 := U.bracket12 x (fun i j k => U.first x y i k j)
  have h2 := U.bracket23 x (fun i j k => U.second x y j i k)
  rw [U.bracket23 x (U.first x y)] at h1
  rw [U.bracket12 x (U.second x y)] at h2
  rw [e,h1,h2,U.bracket23 x (U.first x y),U.bracket12 x (U.second x y)]
  ring

lemma ends {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y) :
    U.bracket x (fun i j k => innerC y (wedge (U.triple x i j k) y)) =
      6 * innerC x x * innerC y y ∧
    U.bracket x (fun i j k => innerC y (wedge x (U.triple y i j k))) =
      6 * innerC x y * innerC y x := by
  constructor
  · unfold bracket
    simp only [fun i j k => wedge_empty (U.triple_deg hx i j k),innerC_smul',
      ← mul_assoc,← sum_mul]
    exact congrArg (fun z => z * innerC y y) (U.coord_three hx x)
  · have he {v : State ι} (h : Degree 0 v) : wedge x v = v ∅ • x := by
      funext s
      rw [wedge,sum_eq_single s]
      · simp [sign,phase,mul_comm]
      · intro a ha hn
        have hne : (s \ a).card ≠ 0 := by
          intro hz
          exact hn (Subset.antisymm (mem_powerset.mp ha) (sdiff_eq_empty_iff_subset.mp
            (card_eq_zero.mp hz)))
        simp [h _ hne]
      · simp
    unfold bracket
    simp only [fun i j k => he (U.triple_deg hy i j k),innerC_smul',
      ← mul_assoc,← sum_mul]
    exact congrArg (fun z => z * innerC y x) (U.coord_three hx y)

end
end B26.Fock.Frame

/-! Reassemble the one- and two-orbital Gram matrices in the alternating
expansion, using the same frame for every contraction. -/
namespace B26.Fock.Frame
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (U : Frame ι)

def gram (x : State ι) (i j : ι) := innerC (U.cut i x) (U.cut j x)
def gram2 (x : State ι) (i j k l : ι) := innerC (U.pair x i j) (U.pair x k l)

def overlap (x y : State ι) :=
  ∑ i, ∑ j, U.gram x i j * U.gram y j i

def overlap2 (x y : State ι) :=
  ∑ i, ∑ j, ∑ k, ∑ l, U.gram2 x i j k l * U.gram2 y k l i j

lemma sumfirst {x : State ι} (hx : Degree 3 x) (y : State ι) :
    U.bracket x (U.first x y) = 2 * U.overlap x y := by
  have e (i j k : ι) : U.first x y i j k = ∑ l, U.coeff x i j l * U.gram y l k := by
    have h := congrArg (fun z => conj z) (U.peel_one (U.pair_deg hx i j) (U.cut k y) y)
    simp only [map_sum,map_mul,starRingEnd_self_apply,innerC_flip] at h
    exact h.symm
  unfold bracket overlap
  simp only [e,mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
    arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [← mul_assoc,← sum_mul,U.coord_one hx]
  rfl

lemma sumsecond {x : State ι} (hx : Degree 3 x) (y : State ι) :
    2 * U.bracket x (U.second x y) = U.overlap2 x y := by
  have e (i j k : ι) : 2 * U.second x y i j k =
      ∑ l, ∑ m, U.coeff x i l m * U.gram2 y l m j k := by
    have h := congrArg (fun z => conj z) (U.peel_two (U.deg hx i) (U.pair y j k) y)
    simp only [map_sum,map_mul,starRingEnd_self_apply,innerC_flip,map_ofNat] at h
    exact h.symm
  unfold bracket overlap2
  simp only [mul_sum,fun i j k => mul_left_comm (2:ℂ) (conj (U.coeff x i j k)) (U.second x y i j k),
    e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [← mul_assoc,← sum_mul,U.coord_pair hx]
  rfl

theorem alternating {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y) :
    (sq (wedge x y) : ℂ) =
      (sq x:ℂ) * sq y - U.overlap x y + U.overlap2 x y / 4 -
        innerC x y * innerC y x := by
  have e := U.four hx y
  rw [(U.ends hx hy).1,(U.ends hx hy).2,U.sumfirst hx,
    innerC_self,innerC_self,innerC_self] at e
  linear_combination e / 6 + (U.sumsecond hx y) / 4

end
end B26.Fock.Frame

/-! Orthogonality and changes of basis in a maximizing two-plane. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma wedge_swap_three {y : State ι} (hy : Degree 3 y) {p : ℕ} {x : State ι} (hx : Degree p x) :
    wedge x y = ((-1:ℝ)^p) • wedge y x := by
  induction p generalizing x with
  | zero =>
    rw [wedge_empty hx,pow_zero,one_smul]
    funext s
    rw [wedge,sum_eq_single s]
    · simp [sign,phase,mul_comm]
    · intro t ht hn
      have hne : (s \ t).card ≠ 0 := by
        intro hz
        exact hn (Subset.antisymm (mem_powerset.mp ht)
          (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)))
      simp [hx _ hne]
    · simp
  | succ p ih =>
    have h (i : ι) : wedge (cre i (ann i x)) y =
        ((-1:ℝ)^(p+1)) • wedge y (cre i (ann i x)) := by
      rw [cre_wedge_l,ih (ann_deg hx i),cre_wedge_r hy,smul_smul,
        show (-1:ℝ)^(p+1)*(-1)^3 = (-1)^p by rw [pow_succ]; ring]
      rw [← Complex.coe_smul,cre_scale,Complex.coe_smul]
    have e := congrArg (fun f : ι → State ι => ∑ i, f i) (funext h)
    rw [← wedge_lsum,← smul_sum,← wedge_rsum,number hx,wedge_singleL,wedge_singleR,
      smul_comm ((-1:ℝ)^(p+1))] at e
    exact smul_right_injective _ (by positivity : ((p+1:ℕ) : ℝ) ≠ 0) e

lemma wedge_vanish {x : State ι} (hx : Degree 3 x) : wedge x x = 0 := by
  have h := wedge_swap_three hx hx
  norm_num at h
  funext s
  have e := congrFun h s
  simp only [Pi.neg_apply] at e
  exact (mul_eq_zero.mp (show (2:ℂ)*wedge x x s = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left (by norm_num)

lemma best_perp {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (hp : 0 < sq (wedge x y))
    (hm : Bound ι 3 3 (sq (wedge x y))) : innerC x y = 0 := by
  have hz (t : ℂ) : (conj t * innerC x y).re = 0 := by
    have e := best_right hx hy hx1 hy1 hm
      (show Degree 3 (t • x) from fun s hs => by simp [hx s hs])
    rw [wedge_cr,wedge_vanish hx,smul_zero,show ip (0:State ι) (wedge x y) = 0
      from by simp [ip],eq_comm] at e
    rw [← innerC_smul]
    simpa only [innerC,Complex.re_sum,ip] using (mul_eq_zero.mp e).resolve_left hp.ne'
  exact Complex.ext (by simpa using hz 1) (by simpa using hz Complex.I)

def rotate (t : ℂ) (x y : State ι) := (Real.sqrt 2)⁻¹ • (x + t • y)

omit [Fintype ι] [LinearOrder ι] in
lemma rotate_deg {x y : State ι} {p : ℕ} (hx : Degree p x) (hy : Degree p y) (t : ℂ) :
    Degree p (rotate t x y) := by
  intro s hs; simp [rotate,hx s hs,hy s hs]

omit [LinearOrder ι] in
lemma rotate_sq (x y : State ι) {t : ℂ} (ht : ‖t‖ = 1) :
    sq (rotate t x y) = (sq x + sq y + 2 * (t * innerC x y).re)/2 := by
  have h : sq (t • y) = sq y := by
    simp [sq_eq,ht]
  have e : ip (t • y) x = (t * innerC x y).re := by
    rw [ip_comm,← innerC_smul']; simp only [ip,innerC,Complex.re_sum]
  have eq := sq_expand 1 x (t • y)
  rw [one_smul,ip_comm x,e,h] at eq
  rw [rotate,sq_scale,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),eq]
  ring

lemma rotate_product {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y)
    {t : ℂ} (ht : ‖t‖ = 1) :
    sq (wedge (rotate t x y) (rotate (-t) x y)) = sq (wedge x y) := by
  have h : wedge (x+t • y) (x+(-t) • y) = (-2*t) • wedge x y := by
    rw [wedge_al,wedge_ar,wedge_cl,wedge_ar,wedge_cr,wedge_cr,
      wedge_vanish hx,wedge_vanish hy,wedge_swap_three hx hy]
    norm_num
    funext s
    simp [Pi.smul_apply]; ring
  rw [rotate,rotate,wedge_singleL,wedge_singleR,h,sq_scale,sq_scale,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [sq_eq,Pi.smul_apply,norm_smul,norm_mul,norm_neg,ht,mul_one,
    Complex.norm_ofNat,mul_pow,← mul_sum]
  ring

end
end B26.Fock
