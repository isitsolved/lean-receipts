import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n]

def chi (z : ZMod n) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) ^ z.val

theorem chi_nat (i : ℕ) :
    chi (i : ZMod n) = Complex.exp (2 * Real.pi * Complex.I / n) ^ i := by
  rw [chi,ZMod.val_natCast]
  conv => rhs; rw [← Nat.mod_add_div i n,pow_add,pow_mul,
    (Complex.isPrimitiveRoot_exp n (NeZero.ne _)).pow_eq_one,one_pow,mul_one]

theorem chi_add (x y : ZMod n) : chi (x+y) = chi x * chi y := by
  have a := chi_nat (n:=n) (x.val+y.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at a
  exact a

@[simp] theorem chi_zero : chi (0 : ZMod n) = 1 := by simp [chi]

theorem chi_inj : Function.Injective (chi (n:=n)) :=
  fun x y e => ZMod.val_injective n
    ((Complex.isPrimitiveRoot_exp n (NeZero.ne _)).pow_inj x.val_lt y.val_lt e)

theorem chi_mul (x : ZMod n) (i : ℕ) : chi (x*(i : ZMod n))=(chi x)^i := by
  have a := chi_nat (n:=n) (x.val*i)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,pow_mul] at a
  exact a

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod n) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [sum_insert h,prod_insert h,chi_add,ih]

theorem chi_order (x : ZMod n) : orderOf (chi x) = addOrderOf x := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← chi_mul, mul_comm, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, chi_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,mul_comm]
    apply chi_inj
    rw [chi_mul,pow_orderOf_eq_one,chi_zero]

theorem orth (x : ZMod n) :
    ∑ t : ZMod n, chi (t*x) = if x=0 then (n:ℂ) else 0 := by
  split_ifs with h
  · subst x; simp [ZMod.card]
  · have e := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun t => chi (t*x))
    simp only [Equiv.coe_addRight,add_mul,one_mul,chi_add,← sum_mul] at e
    exact (mul_eq_zero.mp (show (∑ t, chi (t*x)) * (chi x-1) = 0 by rw [mul_sub,e,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr fun b => h (chi_inj (b.trans chi_zero.symm)))

theorem prod_zmod {M : Type} [CommMonoid M] (f : ZMod n → M) :
    ∏ i, f i = ∏ j ∈ range n, f j := by
  symm
  exact prod_bij (fun i _ => (i : ZMod n)) (by simp)
    (fun i hi j hj e => by
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] using
        congrArg ZMod.val e)
    (fun i _ => ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩) (by simp)

theorem repeat_prod {M : Type} [CommMonoid M] (f : ℕ → M) (d : ℕ)
    (h : ∀ j, f (j+d) = f j) (a : ℕ) :
    ∏ j ∈ range (d*a), f j = (∏ j ∈ range d, f j)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Nat.add_comm,prod_range_add,pow_succ',← ih]
    congr 1
    exact prod_congr rfl fun j _ => (Nat.add_comm _ _ ▸ h j : f (d+j) = f j)

theorem prod_linear {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) (y : ℂ) :
    (∏ i ∈ range d, (1-z^i*y)) = 1-y^d := by
  have : NeZero d := ⟨hd.ne'⟩
  by_cases hy : y=0
  · simp [hy,zero_pow hd.ne']
  have eq := congrArg (Polynomial.eval y⁻¹) (Polynomial.X_pow_sub_one_eq_prod hd hz)
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C] at eq
  have ea : (∏ i ∈ range d, (y⁻¹-z^i)) = y⁻¹^d-1 := by
    rw [eq]
    refine prod_bij (fun i _ => z^i) ?_ ?_ ?_ (by simp)
    · intro i _
      rw [mem_nthRootsFinset hd, ← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    · exact fun _ hi _ hj e => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
    · intro b hb
      obtain ⟨i,hi,e⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hd _).mp hb)
      exact ⟨i,mem_range.mpr hi,e⟩
  calc
    _ = ∏ i ∈ range d, ((y⁻¹-z^i)*y) := by
      exact prod_congr rfl fun i _ => by rw [sub_mul,inv_mul_cancel₀ hy]
    _ = _ := by
      rw [prod_mul_distrib,ea,prod_const,card_range,sub_mul,inv_pow,
          inv_mul_cancel₀ (pow_ne_zero d hy),one_mul]

theorem odvd (x : ZMod n) : addOrderOf x ∣ n := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x:=x))

def lin (x : ZMod n) (Y : ℂ[X]) := (1-Y^(addOrderOf x))^(n/addOrderOf x)

theorem product (x : ZMod n) (Y : ℂ[X]) :
    ∏ j : ZMod n, (1-C (chi (x*j))*Y) = lin x Y := by
  apply Polynomial.funext
  intro t
  let d := addOrderOf x
  have hz : IsPrimitiveRoot (chi x) d := by
    unfold d; rw [← chi_order]; exact IsPrimitiveRoot.orderOf _
  rw [prod_zmod,eval_prod,lin,eval_pow,eval_sub,eval_one,eval_pow]
  simp only [eval_sub,eval_one,eval_mul,eval_C,chi_mul]
  let f (i : ℕ) := 1 - chi x ^ i * eval t Y
  have hp : ∀ i, f (i+d) = f i := by
    intro i
    simp only [f,pow_add,hz.pow_eq_one,mul_one]
  have e := repeat_prod f d hp (n/d)
  rw [Nat.mul_div_cancel' (odvd x)] at e
  exact e.trans (congrArg (· ^ (n/d)) (prod_linear (addOrderOf_pos x) hz (eval t Y)))

abbrev Word (n q : ℕ) := ZMod n → Fin q
variable {q : ℕ}
def mass (a : Word n q) := ∑ i, (a i).val
def moment (a : Word n q) := ∑ i, i * ((a i).val : ZMod n)
def spectral (q : ℕ) (x : ZMod n) : ℂ[X] :=
  ∑ a : Word n q, C (chi (x * moment a)) * X ^ mass a

theorem expand (q : ℕ) (x : ZMod n) :
    spectral q x = ∏ j : ZMod n, ∑ b : Fin q, (C (chi (x*j))*X) ^ b.val := by
  rw [spectral,Fintype.prod_sum (κ:=fun _ => Fin q)]
  refine sum_congr rfl fun a _ => ?_
  simp only [mass,moment,mul_sum,chi_sum,map_prod,← mul_assoc,chi_mul,map_pow,
    mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem spectrum (q : ℕ) (x : ZMod n) :
    spectral q x * lin x X = lin (x*(q : ZMod n)) (X^q) := by
  rw [expand,← product,← product,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  let y : ℂ[X] := C (chi (x*j))*X
  rw [mul_right_comm x (q : ZMod n),chi_mul,map_pow,← mul_pow]
  change (∑ b : Fin q, y^b.val) * (1-y) = 1-y^q
  rw [Fin.sum_univ_eq_sum_range (fun i => y ^ i),← neg_sub y 1,mul_neg,geom_sum_mul,neg_sub]

def restricted (q k : ℕ) (r : ZMod n) : ℕ :=
  #{a : Word n q | mass a = k ∧ moment a = r}

theorem filtered (q k : ℕ) (r : ZMod n) :
    (n:ℂ) * restricted q k r =
      ∑ x : ZMod n, chi (x * (-r)) * (spectral q x).coeff k := by
  simp only [spectral,finsetSum_coeff,coeff_C_mul_X_pow,mul_sum]
  rw [sum_comm]
  unfold restricted
  rw [← sum_boole,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases e : mass a = k
  · simp only [e, if_true, ← chi_add, ← mul_add, orth, true_and]
    simp only [add_comm (-r),← sub_eq_add_neg,sub_eq_zero]
    split <;> simp
  · simp [e, Ne.symm e]

def rot (x : ZMod n) (a : Word n q) : Word n q := fun i => a (i+x)
@[simp] theorem rot_zero (a : Word n q) : rot 0 a = a := by ext; simp [rot]
theorem rot_rot (x y : ZMod n) (a : Word n q) : rot x (rot y a) = rot (x+y) a := by
  ext; simp only [rot,add_assoc]
theorem rot_mass (x : ZMod n) (a : Word n q) : mass (rot x a) = mass a :=
  Equiv.sum_comp (Equiv.addRight x) fun i => (a i).val

def orbit (a : Word n q) : Finset (Word n q) := univ.image fun x => rot x a
def stab (a : Word n q) : Finset (ZMod n) := {x | rot x a = a}
def per (a : Word n q) := Function.minimalPeriod (rot 1) a
def reps (a : Word n q) := n / per a

theorem per_iff (a : Word n q) (i : ℕ) : per a ∣ i ↔ rot i a = a := by
  have E : (rot (1 : ZMod n))^[i] a = rot i a := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih,rot_rot,Nat.cast_succ,add_comm]
  rw [per,← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change (rot (1 : ZMod n))^[i] a = a ↔ _
  rw [E]

theorem per_dvd (a : Word n q) : per a ∣ n := (per_iff a n).mpr (by simp)

theorem per_pos (a : Word n q) : 0 < per a :=
  Nat.pos_of_dvd_of_pos (per_dvd a) (NeZero.pos n)

theorem orbit_rot (x : ZMod n) (a : Word n q) : orbit (rot x a) = orbit a := by
  ext b
  simp only [orbit,mem_image,mem_univ,true_and,rot_rot]
  exact ⟨fun ⟨t,h⟩ => ⟨t+x,h⟩,fun ⟨t,h⟩ => ⟨t-x,by rw [sub_add_cancel,h]⟩⟩

theorem self (a : Word n q) : a ∈ orbit a :=
  mem_image.mpr ⟨0,mem_univ _,rot_zero _⟩

theorem fiber (a b : Word n q) : orbit b = orbit a ↔ b ∈ orbit a := by
  constructor
  · intro h; rw [← h]; exact self _
  · intro h; obtain ⟨x,_,rfl⟩ := mem_image.mp h; exact orbit_rot x a

theorem shift_fixed (x t : ZMod n) (a : Word n q) :
    rot t (rot x a) = rot x a ↔ rot t a = a := by
  constructor
  · intro h
    have e := congrArg (rot (-x)) h
    rwa [rot_rot,rot_rot,rot_rot,neg_add_cancel,rot_zero,add_comm (-x) t,
      add_assoc,neg_add_cancel,add_zero] at e
  · intro h; rw [rot_rot,add_comm,← rot_rot,h]

theorem stab_rot (x : ZMod n) (a : Word n q) : stab (rot x a) = stab a := by
  ext; simp [stab,shift_fixed]

theorem reps_rot (x : ZMod n) (a : Word n q) : reps (rot x a) = reps a := by
  have e : per (rot x a) = per a :=
    Nat.dvd_antisymm ((per_iff _ _).mpr ((shift_fixed _ _ _).mpr ((per_iff _ _).mp dvd_rfl)))
      ((per_iff _ _).mpr ((shift_fixed _ _ _).mp ((per_iff _ _).mp dvd_rfl)))
  rw [reps,e]; rfl

theorem orbit_stab (a : Word n q) : #(orbit a) * #(stab a) = n := by
  let f (t : ZMod n) := rot t a
  have eq := sum_fiberwise_of_maps_to (s:=univ) (t:=orbit a) (g:=f)
    (fun t _ => mem_image.mpr ⟨t,mem_univ _,rfl⟩) (fun _ => 1 : ZMod n → ℕ)
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,ZMod.card] at eq
  refine Eq.trans (sum_const_nat (s:=orbit a) (f:=fun b => #{i | f i = b}) ?_).symm eq
  intro b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  apply card_bij' (fun t _ => t-x) (fun t _ => t+x)
  · intro t ht
    have e := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [sub_eq_neg_add,← rot_rot,show rot t a = rot x a from e,rot_rot,neg_add_cancel,rot_zero]⟩
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,by rw [show f (t+x) = rot (t+x) a from rfl,add_comm,← rot_rot,(mem_filter.mp ht).2]⟩
  · exact fun _ _ => sub_add_cancel _ _
  · exact fun _ _ => add_sub_cancel_right _ _

theorem annihilator (a : Word n q) (r : ZMod n) :
    reps a ∣ r.val ↔ ∀ t ∈ stab a, t * (-r) = 0 := by
  have fact : per a * reps a = n := Nat.mul_div_cancel' (per_dvd a)
  have cond : reps a ∣ r.val ↔ (per a : ZMod n) * r = 0 := by
    have e := ZMod.natCast_eq_zero_iff (per a * r.val) n
    rw [Nat.cast_mul,ZMod.natCast_zmod_val] at e
    rw [e]
    exact (Nat.mul_dvd_mul_iff_left (per_pos a)).symm.trans
      (by rw [fact])
  rw [cond]
  constructor
  · intro h t ht
    have d := (per_iff a t.val).mpr (by rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp ht).2)
    obtain ⟨b,hb⟩ := d
    calc
      _ = ((per a * b : ℕ) : ZMod n) * (-r) := by rw [← hb,ZMod.natCast_zmod_val]
      _ = 0 := by rw [Nat.cast_mul,mul_neg,mul_right_comm,h,zero_mul,neg_zero]
  · intro e
    simpa using e (per a) (mem_filter.mpr ⟨mem_univ _,(per_iff _ _).mp dvd_rfl⟩)

theorem stab_sum (a : Word n q) (r : ZMod n) :
    ∑ t ∈ stab a, chi (t * (-r)) = if reps a ∣ r.val then (#(stab a):ℂ) else 0 := by
  split_ifs with h
  · rw [sum_congr rfl (fun i hi => congrArg chi ((annihilator a r).mp h i hi))]
    simp
  rw [annihilator] at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  have add (u v : ZMod n) (hu : u ∈ stab a) (hv : v ∈ stab a) : u+v ∈ stab a :=
    mem_filter.mpr ⟨mem_univ _,by rw [← rot_rot,(mem_filter.mp hv).2,(mem_filter.mp hu).2]⟩
  have nx : -x ∈ stab a := by
    have e := congrArg (rot (-x)) (mem_filter.mp hx).2
    rw [rot_rot,neg_add_cancel,rot_zero] at e
    exact mem_filter.mpr ⟨mem_univ _,e.symm⟩
  let f (t : ZMod n) := chi (t*(-r))
  have e : ∑ t ∈ stab a, f (t+x) = ∑ t ∈ stab a, f t :=
    sum_bij' (fun t _ => t+x) (fun t _ => t+(-x)) (fun t ht => add _ _ ht hx)
      (fun t ht => add _ _ ht nx) (by simp) (by simp) (by simp)
  simp only [f,add_mul,chi_add,← sum_mul] at e
  exact (mul_eq_zero.mp (show (∑ t ∈ stab a, chi (t * (-r))) * (chi (x*(-r))-1) = 0 by
    rw [mul_sub,e,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr fun b => hn (chi_inj (b.trans chi_zero.symm)))

def necklaces (q k : ℕ) (r : ZMod n) :=
  #(({a : Word n q | mass a = k ∧ reps a ∣ r.val} : Finset _).image orbit)

def fixed (q k : ℕ) (t : ZMod n) :=
  #{a : Word n q | mass a = k ∧ rot t a = a}

theorem burnside (q k : ℕ) (r : ZMod n) :
    (n:ℂ) * necklaces q k r =
      ∑ t : ZMod n, chi (t * (-r)) * fixed q k t := by
  let S : Finset (Word n q) := {a | mass a = k ∧ reps a ∣ r.val}
  have me (a : Word n q) : a ∈ S ↔ mass a = k ∧ reps a ∣ r.val := by simp [S]
  have se : (n:ℂ) * necklaces q k r = ∑ a ∈ S, (#(stab a):ℂ) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=S) (t:=S.image orbit) (g:=orbit)
      (fun a ha => mem_image_of_mem _ ha) (fun a => (#(stab a):ℂ)))
    have eq (b : Finset (Word n q)) (hb : b ∈ S.image orbit) :
        (∑ a ∈ S with orbit a = b, (#(stab a):ℂ)) = n := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      have e : S.filter (fun c => orbit c = orbit a) = orbit a := by
        ext c
        rw [mem_filter,fiber]
        refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
        obtain ⟨x,_,rfl⟩ := mem_image.mp hc
        rw [me,rot_mass,reps_rot]; exact (me _).mp ha
      rw [e]
      have eq' : ∀ c ∈ orbit a, (#(stab c):ℂ) = #(stab a) := by
        intro c hc
        obtain ⟨x,_,rfl⟩ := mem_image.mp hc
        rw [stab_rot]
      rw [sum_congr rfl eq',sum_const,nsmul_eq_mul,← Nat.cast_mul,orbit_stab]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [se]
  simp only [fixed,← sum_boole,mul_sum]
  rw [sum_comm]
  change ∑ a ∈ S, _ = _
  unfold S
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases e : mass a = k
  · simp only [e,true_and,mul_ite,mul_one,mul_zero,← sum_filter]
    exact (stab_sum a r).symm
  · simp [e]

end Circular
end
set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n] {q : ℕ}

theorem od (x : ZMod n) : addOrderOf x = n / Nat.gcd n x.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe x.val (NeZero.ne n)

theorem per_rot (x : ZMod n) (a : Word n q) :
    rot x a = a ↔ per a ∣ x.val := by rw [per_iff,ZMod.natCast_zmod_val]

variable {b : ℕ} [NeZero b]
def inflate (h : b ∣ n) (u : Word b q) : Word n q := fun i => u (ZMod.castHom h (ZMod b) i)
def cut (b : ℕ) (a : Word n q) : Word b q := fun i => a i.val

theorem cut_inflate (h : b ∣ n) (u : Word b q) : cut b (inflate h u) = u := by
  funext i; simp [cut,inflate]

theorem inflate_cut (h : b ∣ n) (a : Word n q) (e : per a ∣ b) :
    inflate h (cut b a) = a := by
  have p := (per_iff a b).mp e
  have period : Function.Periodic (fun j : ℕ => a (j:ZMod n)) b := by
    intro i
    simp only [Nat.cast_add]; exact congrFun p (i:ZMod n)
  funext i
  have H : ZMod.castHom h (ZMod b) i = (i.val : ZMod b) := by
    simp
  rw [inflate,cut,H,ZMod.val_natCast]
  simpa only [ZMod.natCast_zmod_val] using period.map_mod_nat i.val

theorem fix_inflate (h : b ∣ n) (u : Word b q) (x : ZMod n) (e : b ∣ x.val) :
    rot x (inflate h u) = inflate h u := by
  have H : ZMod.castHom h (ZMod b) x = 0 := by
    simpa only [ZMod.natCast_zmod_val, (ZMod.natCast_eq_zero_iff _ _).mpr e] using
      (map_natCast (ZMod.castHom h (ZMod b)) x.val)
  funext i; rw [rot,inflate,map_add,H,add_zero,inflate]

theorem sum_zmod (f : ZMod n → ℕ) : ∑ i, f i = ∑ j ∈ range n, f j := by
  symm
  exact sum_bij (fun i _ => (i : ZMod n)) (by simp)
    (fun i hi j hj e => by
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] using
        congrArg ZMod.val e)
    (fun i _ => ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩) (by simp)

theorem mass_inflate (h : b ∣ n) (u : Word b q) :
    mass (inflate h u) = n/b * mass u := by
  let f (i : ℕ) := (u (i:ZMod b)).val
  have e (k : ℕ) : ∑ j ∈ range (b*k), f j = k * ∑ j ∈ range b, f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add,Nat.succ_mul,add_comm _ (∑ j ∈ range b, f j),← ih]
      congr 1
      exact sum_congr rfl fun j _ => by simp [f]
  have z := e (n/b)
  rw [Nat.mul_div_cancel' h] at z
  rw [mass,mass,sum_zmod,sum_zmod]
  simpa only [inflate,map_natCast,f] using z

def geometric (q d : ℕ) : ℂ[X] := ∑ b ∈ range q, (X^d)^b

theorem words_poly (q d : ℕ) (b : ℕ) [NeZero b] :
    geometric q d ^ b = ∑ u : Word b q, (X:ℂ[X])^(d*mass u) := by
  have E : geometric q d ^ b = ∏ _i : ZMod b, ∑ j : Fin q, ((X:ℂ[X])^d)^j.val := by
    rw [prod_const,card_univ,ZMod.card,Fin.sum_univ_eq_sum_range (fun j => ((X:ℂ[X])^d)^j),geometric]
  rw [E,Fintype.prod_sum (κ:=fun _ => Fin q)]
  simp only [prod_pow_eq_pow_sum,mass,pow_mul]

def cycles (q : ℕ) (x : ZMod n) := geometric q (addOrderOf x) ^ (n / addOrderOf x)

theorem cycle_count (q k : ℕ) (x : ZMod n) :
    (fixed q k x : ℂ) = (cycles q x).coeff k := by
  let g := Nat.gcd n x.val
  have h : g ∣ n := Nat.gcd_dvd_left _ _
  have : NeZero g := ⟨(Nat.pos_of_dvd_of_pos h (NeZero.pos n)).ne'⟩
  have eq : n / addOrderOf x = g := by rw [od];exact Nat.div_div_self h (NeZero.ne _)
  rw [cycles,eq,words_poly,finsetSum_coeff]
  simp only [coeff_X_pow,sum_boole]
  congr 1
  unfold fixed
  refine card_bij' (fun a _ => cut g a) (fun u _ => inflate h u) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha',hx⟩ := (mem_filter.mp ha).2
    have e : per a ∣ g := Nat.dvd_gcd (per_dvd a) ((per_rot _ _).mp hx)
    exact mem_filter.mpr ⟨mem_univ _,by rw [od, ← mass_inflate h,inflate_cut h a e,ha']⟩
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [mass_inflate, (mem_filter.mp hu).2,od],
      fix_inflate h u x (Nat.gcd_dvd_right _ _)⟩
  · exact fun a ha => inflate_cut h a (Nat.dvd_gcd (per_dvd a) ((per_rot _ _).mp (mem_filter.mp ha).2.2))
  · exact fun u _ => cut_inflate h u

theorem cycles_eq (q : ℕ) (x : ZMod n) :
    cycles q x * lin x X = (1-((X:ℂ[X]) ^ addOrderOf x)^q)^(n / addOrderOf x) := by
  rw [cycles,lin,← mul_pow,geometric,← neg_sub _ 1,mul_neg,geom_sum_mul,neg_sub]

theorem discrepancy (q k : ℕ) (r : ZMod n) :
    (n:ℂ) * ((necklaces q k r : ℂ) - restricted q k r) =
    ∑ t : ZMod n, chi (t * (-r)) * (cycles q t - spectral q t).coeff k := by
  rw [mul_sub,burnside,filtered,← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by rw [cycle_count,coeff_sub,mul_sub]

end Circular
end
open Polynomial Finset
noncomputable section
namespace Circular

def readC (k d A : ℕ) (P : ℂ[X]) : ℂ :=
  ∑ j ∈ range (k+1), (P * X^(d*j)).coeff k * (A.multichoose j : ℂ)

theorem shift_read (k A d : ℕ) (hd : 0 < d) (P : ℂ[X]) :
    readC k d (A+1) (P * (1-X^d)) = readC k d A P := by
  let v (j : ℕ) := (P * X^(d*j)).coeff k
  have E (j : ℕ) : (P * (1-X^d) * X^(d*j)).coeff k = v j - v (j+1) := by
    unfold v
    rw [mul_sub,mul_one,sub_mul,mul_assoc,← pow_add,coeff_sub, Nat.mul_succ, Nat.add_comm (d*j)]
  have z : v (k+1) = 0 := by
    have H := Nat.mul_le_mul_right (k+1) (show 1 ≤ d from hd)
    rw [one_mul] at H
    exact (coeff_mul_X_pow' _ _ _).trans (if_neg (by omega))
  unfold readC
  simp only [E, sub_mul, sum_sub_distrib]
  rw [sum_range_succ (fun j => v (j+1) * _),z,zero_mul,add_zero]
  rw [sum_range_succ']
  conv => rhs; rw [sum_range_succ']
  simp only [Nat.multichoose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib,
    Nat.multichoose_zero_right,Nat.cast_one,mul_one]
  unfold v
  ring

theorem read_mul (k A d : ℕ) (hd : 0 < d) (P : ℂ[X]) :
    readC k d A (P * (1-X^d)^A) = P.coeff k := by
  induction A with
  | zero =>
    rw [pow_zero,mul_one,readC,sum_range_succ']
    simp [Nat.multichoose_zero_succ]
  | succ A ih =>
    rw [pow_succ,← mul_assoc,shift_read _ _ _ hd,ih]

theorem read_mono (k A d l : ℕ) (hd : 0 < d) (c : ℂ) :
    readC k d A (C c * X^l) =
    if l ≤ k ∧ d ∣ k-l then c * A.multichoose ((k-l)/d) else 0 := by
  have iff' (j : ℕ) : k = l + d*j ↔ (l ≤ k ∧ d ∣ k-l) ∧ j = (k-l)/d := by
    constructor
    · rintro rfl
      rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
      exact ⟨⟨by omega,dvd_mul_right _ _⟩,rfl⟩
    · rintro ⟨⟨h,h'⟩,rfl⟩
      rw [Nat.mul_div_cancel' h'];omega
  simp only [readC,mul_assoc,← pow_add,coeff_C_mul_X_pow,iff']
  split_ifs with h
  · have m : (k-l)/d ∈ range (k+1) := mem_range.mpr (by have := Nat.div_le_self (k-l) d;omega)
    simp only [h,true_and,ite_mul,zero_mul,sum_ite_eq',if_pos m]
  · simp [h]

theorem power_expansion (l b : ℕ) :
    (1-(X:ℂ[X])^l)^b = ∑ i ∈ range (b+1),
      C ((-1:ℂ)^i * b.choose i) * X^(l*i) := by
  rw [sub_eq_neg_add,add_pow]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow,map_neg,map_one,map_natCast,one_pow,mul_one,pow_mul,neg_eq_neg_one_mul,mul_pow]
  ring

theorem read_pow (k d A l b : ℕ) (hd : 0 < d) :
    readC k d A ((1-(X:ℂ[X])^l)^b) =
      ∑ i ∈ range (b+1), if l*i ≤ k ∧ d ∣ k-l*i then
        (-1:ℂ)^i * b.choose i * A.multichoose ((k-l*i)/d) else 0 := by
  rw [power_expansion,readC]
  simp only [sum_mul,finsetSum_coeff]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => read_mono k A d (l*i) hd _

def part (A m b a : ℕ) (i : ℕ) : ℤ :=
  (-1:ℤ)^i * b.choose i * A.multichoose (m-a*i)

def binSum (A m b a : ℕ) : ℤ := ∑ i ∈ range (m/a+1), part A m b a i

theorem read_eval {k d A a b : ℕ} (hd : 0 < d) (ha : 0 < a) :
    readC k d A ((1-(X:ℂ[X])^(d*a))^b) =
      if d ∣ k then (binSum A (k/d) b a : ℂ) else 0 := by
  rw [read_pow _ _ _ _ _ hd]
  by_cases hk : d ∣ k
  · obtain ⟨m,rfl⟩ := hk
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd,binSum,Int.cast_sum]
    let f (i : ℕ) : ℂ := if i ≤ m/a then (part A m b a i : ℂ) else 0
    have rhs : ∀ i, (d*a*i ≤ d*m ∧ d ∣ d*m-d*a*i) ↔ i ≤ m/a := by
      intro i
      rw [mul_assoc, ← Nat.mul_sub, and_iff_left (dvd_mul_right _ _),
        Nat.mul_le_mul_left_iff hd, Nat.le_div_iff_mul_le ha,mul_comm i]
    have p : ∀ i, (if d*a*i ≤ d*m ∧ d ∣ d*m-d*a*i then
        (-1:ℂ)^i * b.choose i * A.multichoose ((d*m-d*a*i)/d) else 0) = f i := by
      intro i
      simp only [rhs i]
      simp only [f,part,mul_assoc d,← Nat.mul_sub,Nat.mul_div_cancel_left _ hd,
        Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    simp only [p]
    let z := range (b + m/a + 1)
    calc
      _ = ∑ i ∈ z, f i := by
        apply sum_subset (range_mono (Nat.succ_le_succ (Nat.le_add_right _ _)))
        intro i _ hi
        have h : b < i := by simp at hi;omega
        simp [f,part,Nat.choose_eq_zero_of_lt h]
      _ = ∑ i ∈ range (m/a+1), f i := by
        symm
        apply sum_subset (range_mono (Nat.succ_le_succ (Nat.le_add_left _ _)))
        intro i _ hi
        exact if_neg (by simp at hi;omega)
      _ = _ := sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [if_neg hk]
    refine sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨h,e⟩
    exact hk (by simpa only [Nat.sub_add_cancel h] using dvd_add e (show d ∣ d*a*i by rw [mul_assoc];exact dvd_mul_right _ _))

end Circular
end
set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n] {q : ℕ}

def block (n k q d : ℕ) : ℤ :=
  let A := n/d
  let h := d.gcd q
  binSum A (k/d) A q - binSum A (k/d) (A*h) (q/h)

theorem lin_shift (x : ZMod n) (hq : 0 < q) :
    lin (x*(q : ZMod n)) (X^q) =
    (1-(X:ℂ[X])^(addOrderOf x*(q/(addOrderOf x).gcd q)))^
      (n / addOrderOf x * (addOrderOf x).gcd q) := by
  let d := addOrderOf x
  let h := d.gcd q
  have hd : h ∣ d := Nat.gcd_dvd_left _ _
  have hh : h ∣ q := Nat.gcd_dvd_right _ _
  have he : addOrderOf (x*(q : ZMod n)) = d/h := by
    rw [mul_comm,← nsmul_eq_mul,addOrderOf_nsmul' _ hq.ne']
  have ha : q*(d/h) = d*(q/h) := by
    calc
      _ = h*(q/h)*(d/h) := by rw [Nat.mul_div_cancel' hh]
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel' hd]
  have hb : n/(d/h) = n/d*h := by
    have e : d/h ∣ n := (Nat.div_dvd_of_dvd hd).trans (odvd x)
    apply Nat.mul_left_cancel (Nat.div_pos (Nat.le_of_dvd (addOrderOf_pos x) hd)
      (Nat.pos_of_dvd_of_pos hh hq))
    rw [Nat.mul_div_cancel' e, mul_comm (n/d),← mul_assoc,Nat.div_mul_cancel hd,Nat.mul_div_cancel' (odvd x)]
  rw [lin,he,← pow_mul,ha,hb]

theorem block_coeff {k : ℕ} (hq : 0 < q) (x : ZMod n) :
    (cycles q x - spectral q x).coeff k =
    if addOrderOf x ∣ k then (block n k q (addOrderOf x) : ℂ) else 0 := by
  have hd := addOrderOf_pos x
  have ha := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right (addOrderOf x) q))
    (Nat.gcd_pos_of_pos_right _ hq)
  have f := cycles_eq q x
  have s := spectrum q x
  rw [lin_shift x hq] at s
  rw [← pow_mul] at f
  unfold lin at f s
  rw [coeff_sub,← read_mul k (n/addOrderOf x) _ hd (cycles q x), f,read_eval hd hq,
      ← read_mul k (n/addOrderOf x) _ hd (spectral q x),s,read_eval hd ha]
  split <;> simp [block]

theorem eq_counts {k : ℕ} (hq : 0 < q) (r : ZMod n)
    (hz : ∀ d : ℕ, d ∣ Nat.gcd n k → block n k q d = 0) :
    necklaces q k r = restricted q k r := by
  have h := discrepancy q k r
  have zero : ∀ x : ZMod n, (cycles q x - spectral q x).coeff k = 0 := by
    intro x
    rw [block_coeff hq]
    split_ifs with a
    · rw [hz _ (Nat.dvd_gcd (odvd x) a),Int.cast_zero]
    · rfl
  simp only [zero,mul_zero,sum_const_zero] at h
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  exact Nat.cast_injective (R:=ℂ) (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn))

theorem coprime_zero {d n k q : ℕ} (h : d.gcd q = 1) : block n k q d = 0 := by
  simp [block,h]

theorem coprime_case {k : ℕ} (hq : 0 < q) (r : ZMod n)
    (h : Nat.gcd (n.gcd k) q = 1) : necklaces q k r = restricted q k r := by
  apply eq_counts hq
  intro d hd
  exact coprime_zero (Nat.eq_one_of_dvd_one (h ▸
    Nat.dvd_gcd ((Nat.gcd_dvd_left d q).trans hd) (Nat.gcd_dvd_right d q) : Nat.gcd d q ∣ 1))

theorem at666 (r : ZMod 666) : necklaces 111 259 r = restricted 111 259 r := by
  apply eq_counts (by decide)
  intro d hd
  change d ∣ 37 at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hd with rfl | rfl
  · exact coprime_zero (by decide)
  · simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

theorem at5061 (r : ZMod 5061) : necklaces 964 2169 r = restricted 964 2169 r := by
  apply eq_counts (by decide)
  intro d hd
  change d ∣ 3 * 241 at hd
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 241)).mp hy with rfl | rfl
  · exact coprime_zero (by decide)
  · simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · exact coprime_zero (by decide)
  · simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

theorem reconstruct (q k : ℕ) (x : ZMod n) :
    ∑ r : ZMod n, chi (x*r) * ((n:ℂ) * ((necklaces q k r : ℂ) - restricted q k r))
      = (n:ℂ) * (cycles q x - spectral q x).coeff k := by
  simp only [discrepancy,mul_sum,← mul_assoc,← chi_add,mul_neg,← sub_eq_add_neg,← sub_mul]
  rw [sum_comm]
  simp only [← sum_mul]
  have e (y : ZMod n) : ∑ r : ZMod n, chi ((x-y)*r) = if x=y then (n:ℂ) else 0 := by
    simpa only [mul_comm _ (x-y),sub_eq_zero] using orth (x-y)
  simp only [e,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

theorem all_residues {k : ℕ} (hq : 0 < q) :
    (∀ r : ZMod n, necklaces q k r = restricted q k r) ↔
      ∀ d : ℕ, d ∣ Nat.gcd n k → block n k q d = 0 := by
  refine ⟨?_,fun h r => eq_counts hq r h⟩
  intro H d hd
  have dn := hd.trans (Nat.gcd_dvd_left _ _)
  have dk := hd.trans (Nat.gcd_dvd_right _ _)
  let x := ((n/d : ℕ) : ZMod n)
  have e : addOrderOf x = d := by
    rw [show x = _ from rfl, ZMod.addOrderOf_coe _ (NeZero.ne _),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd dn),Nat.div_div_self dn (NeZero.ne _)]
  have he := reconstruct q k x
  simp only [H, sub_self,mul_zero,sum_const_zero,block_coeff hq,e,if_pos dk] at he
  exact Int.cast_injective (α:=ℂ)
    (((mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))).trans Int.cast_zero.symm)

theorem bin_short {A m b a : ℕ} (hm : m < a) :
    binSum A m b a = A.multichoose m := by
  simp [binSum,Nat.div_eq_of_lt hm,part]

theorem short_case {k : ℕ} (h : k < q) (r : ZMod n) :
    necklaces q k r = restricted q k r := by
  apply eq_counts (by omega)
  intro d hd
  have hn := Nat.pos_of_dvd_of_pos (hd.trans (Nat.gcd_dvd_left _ _)) (NeZero.pos _)
  have he : k/d < q/d.gcd q := by
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    exact h.trans_le <| calc
      q = q/d.gcd q * d.gcd q := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
  simp only [block,bin_short ((Nat.div_le_self k d).trans_lt h),bin_short he,sub_self]

theorem at15 (r : ZMod 15) : necklaces 6 15 r = restricted 6 15 r := by
  apply eq_counts (by decide)
  intro d hd
  change d ∣ 3 * 5 at hd
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hy with rfl | rfl
  · exact coprime_zero (by decide)
  · exact coprime_zero (by decide)
  · simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

theorem counterexample :
    ∃ n k q : ℕ, ∃ _ : NeZero n, 100 < k ∧ q < k ∧ 3 ≤ q ∧ k < n ∧
        1 < Nat.gcd (n.gcd k) q ∧ ∀ r : ZMod n, necklaces q k r = restricted q k r :=
  ⟨666,259,111,inferInstance,by decide,by decide,by decide,by decide,by decide,at666⟩

end Circular
end
set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n] {q : ℕ}

def ram (r d : ℕ) : ℤ :=
  (if d ∣ r then (d:ℤ) else 0) -
    ∑ i ∈ d.properDivisors.attach, ram r i.val
termination_by d
decreasing_by exact (Nat.mem_properDivisors.mp i.property).2

theorem ram_rec (r d : ℕ) : ram r d =
    (if d ∣ r then (d:ℤ) else 0) - ∑ i ∈ d.properDivisors, ram r i := by
  rw [ram,Finset.sum_attach]

@[simp] theorem ram_one (r : ℕ) : ram r 1 = 1 := by rw [ram_rec];simp

theorem ram_prime {p : ℕ} (h : Nat.Prime p) (r : ℕ) :
    ram r p = (if p ∣ r then (p:ℤ) else 0) - 1 := by
  rw [ram_rec,h.properDivisors,sum_singleton,ram_one]

theorem ram_ne {p : ℕ} (h : Nat.Prime p) (r : ℕ) : ram r p ≠ 0 := by
  have := h.one_lt
  rw [ram_prime h];split <;> omega

theorem annih {d : ℕ} (h : d ∣ n) (x : ZMod n) :
    addOrderOf x ∣ d ↔ n/d ∣ x.val := by
  have p := Nat.pos_of_dvd_of_pos h (NeZero.pos n)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
  have e := ZMod.natCast_eq_zero_iff (d*x.val) n
  rw [Nat.cast_mul,ZMod.natCast_zmod_val] at e
  rw [e]
  exact ((Nat.mul_dvd_mul_iff_left p).symm.trans (by rw [Nat.mul_div_cancel' h])).symm

theorem root_sum {d : ℕ} (h : d ∣ n) (r : ZMod n) :
    (∑ t : ZMod n with addOrderOf t ∣ d, chi (t * (-r))) =
      if d ∣ r.val then (d:ℂ) else 0 := by
  let a := n/d
  have ha : a*d = n := Nat.div_mul_cancel h
  have pa : 0 < a := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) h)
    (Nat.pos_of_dvd_of_pos h (NeZero.pos n))
  let z := chi ((a:ZMod n)*(-r))
  have ze : z = 1 ↔ d ∣ r.val := by
    have e := ZMod.natCast_eq_zero_iff (a*r.val) n
    rw [Nat.cast_mul,ZMod.natCast_zmod_val] at e
    unfold z
    rw [← chi_zero (n:=n),chi_inj.eq_iff,mul_neg,neg_eq_zero,e]
    exact ((Nat.mul_dvd_mul_iff_left pa).symm.trans (by rw [ha])).symm
  have zd : z^d = 1 := by
    rw [show z = _ from rfl,← chi_mul,mul_right_comm,← Nat.cast_mul,ha]
    simp
  have e : ∑ j ∈ range d, z^j = if d ∣ r.val then (d:ℂ) else 0 := by
    split_ifs with hh
    · simp [ze.mpr hh]
    · have eq := geom_sum_mul z d
      rw [zd,sub_self] at eq
      exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (mt ze.mp hh))
  refine Eq.trans ?_ e
  symm
  refine sum_bij (fun i _ => ((a*i:ℕ):ZMod n)) ?_ ?_ ?_ ?_
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,(annih h _).mpr ?_⟩
    rw [ZMod.val_natCast]
    exact Nat.dvd_mod_iff (show a ∣ n from ⟨d,ha.symm⟩) |>.mpr (dvd_mul_right _ _)
  · intro i hi j hj eq
    rw [ZMod.natCast_eq_natCast_iff] at eq
    exact (Nat.ModEq.mul_left_cancel' pa.ne' (show a*i ≡ a*j [MOD a*d] by rw [ha];exact eq)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro t ht
    obtain ⟨i,hi⟩ := (annih h t).mp (mem_filter.mp ht).2
    exact ⟨i,mem_range.mpr ((Nat.mul_lt_mul_left pa).mp (by rw [ha,← hi];exact t.val_lt)),
      by rw [show a*i = t.val from hi.symm,ZMod.natCast_zmod_val]⟩
  · intro i _
    unfold z
    rw [← chi_mul,Nat.cast_mul,mul_right_comm]

def freqSum (r : ZMod n) (d : ℕ) := ∑ t : ZMod n with addOrderOf t = d, chi (t * (-r))
theorem grouped {d : ℕ} (h : d ∣ n) (r : ZMod n) :
    (∑ e ∈ d.divisors, freqSum r e) = if d ∣ r.val then (d:ℂ) else 0 := by
  have hd := (Nat.pos_of_dvd_of_pos h (NeZero.pos n)).ne'
  let s := univ.filter (fun t : ZMod n => addOrderOf t ∣ d)
  have f : ∀ t ∈ s, addOrderOf t ∈ d.divisors :=
    fun t ht => Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hd⟩
  rw [← root_sum h,← sum_fiberwise_of_maps_to f]
  refine sum_congr rfl fun e he => ?_
  have eq : s.filter (fun t => addOrderOf t = e) = univ.filter (fun t : ZMod n => addOrderOf t = e) := by
    ext x; simp only [s,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun a => by rw [a];exact (Nat.mem_divisors.mp he).1
  rw [eq];rfl

theorem freqSum_eq {d : ℕ} (h : d ∣ n) (r : ZMod n) : freqSum r d = (ram r.val d : ℂ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have e := grouped h r
    rw [← Nat.cons_self_properDivisors (Nat.pos_of_dvd_of_pos h (NeZero.pos n)).ne', sum_cons] at e
    rw [ram_rec,Int.cast_sub,Int.cast_sum,apply_ite ((↑) : ℤ → ℂ),Int.cast_natCast,Int.cast_zero]
    apply eq_sub_of_add_eq
    refine Eq.trans ?_ e
    congr 1
    exact sum_congr rfl fun i hi => (ih i (Nat.mem_properDivisors.mp hi).2
      ((Nat.mem_properDivisors.mp hi).1.trans h)).symm

theorem ram_gcd {d g : ℕ} (h : d ∣ g) (r : ℕ) :
    ram (g.gcd r) d = ram r d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have e : d ∣ g.gcd r ↔ d ∣ r := ⟨fun a => a.trans (Nat.gcd_dvd_right _ _),Nat.dvd_gcd h⟩
    rw [ram_rec,ram_rec r]
    simp only [e]
    congr 1
    exact sum_congr rfl fun i hi => ih i (Nat.mem_properDivisors.mp hi).2
      ((Nat.mem_properDivisors.mp hi).1.trans h)

def arith (n k q r : ℕ) :=
  ∑ d ∈ (n.gcd k).divisors, ram r d * block n k q d

theorem formula (k : ℕ) (hq : 0 < q) (r : ZMod n) :
    (n:ℤ) * ((necklaces q k r : ℤ) - restricted q k r) = arith n k q r.val := by
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,discrepancy]
  simp only [block_coeff hq,mul_ite,mul_zero,← sum_filter]
  let g := n.gcd k
  let s := univ.filter (fun t : ZMod n => addOrderOf t ∣ k)
  have f : ∀ t ∈ s, addOrderOf t ∈ g.divisors :=
    fun t ht => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (odvd t) (mem_filter.mp ht).2,
       (Nat.gcd_pos_of_pos_left k (NeZero.pos n)).ne'⟩
  rw [← sum_fiberwise_of_maps_to f, arith,Int.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  have dn := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left _ _)
  have dk := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right _ _)
  have e : s.filter (fun t => addOrderOf t = d) = univ.filter (fun t : ZMod n => addOrderOf t = d) := by
    ext x; simp only [s,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun a => by rw [a];exact dk
  rw [e,Int.cast_mul,← freqSum_eq dn r,freqSum,sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

theorem decide_equality (k : ℕ) (hq : 0 < q) (r : ZMod n) :
    necklaces q k r = restricted q k r ↔ arith n k q r.val = 0 := by
  rw [← formula k hq r, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.mpr (NeZero.ne n)),
      sub_eq_zero,Int.ofNat_inj]

theorem boundary (k : ℕ) (hq : 0 < q) (r : ZMod n) :
    necklaces q k r = restricted q k r ↔
      arith n k q (Nat.gcd (n.gcd k) r.val) = 0 := by
  rw [decide_equality k hq r]
  have e : arith n k q (Nat.gcd (n.gcd k) r.val) = arith n k q r.val :=
    sum_congr rfl fun _ hd => by rw [ram_gcd (Nat.mem_divisors.mp hd).1]
  rw [e]

end Circular
end

namespace Separation
def words (x y : ℕ) := (x+y).choose x

theorem swap (x y : ℕ) : words x y = words y x := by
  unfold words
  rw [Nat.add_comm y x, Nat.choose_symm_add]

theorem grow (x y : ℕ) :
    words x (y+1) * (y+1) = words x y * (x+y+1) := by
  have h := Nat.choose_mul_succ_eq (x+y) x
  rw [show x+y+1-x = y+1 by omega] at h
  unfold words
  rw [← Nat.add_assoc]
  exact h.symm

theorem triple {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    3 * words x y ≤ words (x+1) (y+1) := by
  have step : 3 * ((x+1)*(y+1)) ≤ (x+y+2)*(x+y+1) := by
    have hh : 1 ≤ x*y := Nat.mul_pos hx hy
    rcases le_total x y with h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have pos : 0 < (x+1)*(y+1) := Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos y)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = words x y * (3*((x+1)*(y+1))) := by ring
    _ ≤ words x y * ((x+y+2)*(x+y+1)) := Nat.mul_le_mul_left _ step
    _ = _ := by
      rw [← Nat.mul_assoc (words (x+1) (y+1)), swap (x+1), grow, swap (y+1)]
      rw [Nat.mul_right_comm (words x (y+1)), grow]
      ring

theorem mono {x y s t : ℕ} (h : x ≤ s) (k : y ≤ t) :
    words x y ≤ words s t := by
  calc
    _ ≤ words x t := Nat.choose_le_choose x (by omega : x + y ≤ x + t)
    _ ≤ _ := by
      rw [swap x, swap s]
      exact Nat.choose_le_choose t (by omega : t + x ≤ t + s)

def block (a b i : ℕ) : ℤ := words (a*i) (b*i)

theorem ratio {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : 0 < i) :
    3 * block a b i ≤ block a b (i+1) := by
  have h := triple (Nat.mul_pos ha hi) (Nat.mul_pos hb hi)
  have h' := h.trans (mono (s := a*(i+1)) (t := b*(i+1))
    (by rw [Nat.mul_add, Nat.mul_one]; omega) (by rw [Nat.mul_add, Nat.mul_one]; omega))
  unfold block
  exact_mod_cast h'

def partialSum (a b : ℕ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => partialSum a b c i + c (i+1) * block a b (i+1)

theorem tailBound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d : ℤ} (hd : 0 < d)
    (c : ℕ → ℤ) (hc : ∀ i : ℕ, 0 < i → (i : ℤ) * c i ≤ d) (k : ℕ) :
    ((k : ℤ)+1) * partialSum a b c k < d * block a b (k+1) := by
  induction k with
  | zero =>
    simp only [partialSum, mul_zero]
    exact mul_pos hd (by unfold block words; exact_mod_cast Nat.choose_pos (by omega : a*1 ≤ a*1+b*1))
  | succ k ih =>
    have p : 0 < block a b (k+1) := by
      unfold block words
      exact_mod_cast Nat.choose_pos (by omega : a*(k+1) ≤ a*(k+1)+b*(k+1))
    have step := mul_le_mul_of_nonneg_left (ratio ha hb (Nat.succ_pos k)) hd.le
    have h := mul_le_mul_of_nonneg_right (hc (k+1) (Nat.succ_pos k)) p.le
    rw [partialSum]
    push_cast at *
    cases k with
    | zero =>
      simp only [Nat.cast_zero, partialSum] at *
      nlinarith [mul_pos hd p]
    | succ k =>
      have lower : (2 : ℤ) ≤ (↑(k+1 : ℕ) : ℤ)+1 := by omega
      by_cases hs : 0 ≤ partialSum a b c (k+1) + c (k+1+1) * block a b (k+1+1)
      · linarith [mul_le_mul_of_nonneg_right lower hs]
      · have hk : 0 ≤ (↑(k+1 : ℕ) : ℤ)+1+1 := by omega
        linarith [mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hs), mul_pos hd p]

theorem separate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d : ℤ} (hd : 0 < d)
    (c : ℕ → ℤ) (hc : ∀ i : ℕ, 0 < i → (i : ℤ) * c i ≤ d)
    (k : ℕ) (lead : ((k : ℤ)+1) * c (k+1) = -d) :
    partialSum a b c (k+1) < 0 := by
  have h := tailBound ha hb hd c hc k
  rw [partialSum]
  have z : ((k : ℤ)+1) * (partialSum a b c k + c (k+1)*block a b (k+1)) < 0 := by
    rw [mul_add, ← mul_assoc, lead]
    linarith
  exact neg_of_mul_neg_right z (by omega)

end Separation

namespace Super
noncomputable section
abbrev Mask (N a : ℕ) := {s : Finset (ZMod N) // s.card = a}

def tri (a : ℕ) : ℤ := a.choose 2

theorem twice (a : ℕ) : 2 * tri a = (a : ℤ) * (a-1) := by
  cases a with
  | zero => simp [tri]
  | succ a =>
    have e := Nat.descFactorial_eq_factorial_mul_choose (a+1) 2
    simp [Nat.descFactorial_succ,Nat.factorial] at e
    unfold tri
    push_cast
    rw [add_sub_cancel_right]
    exact_mod_cast e.symm.trans (Nat.mul_comm _ _)

variable {N a : ℕ}

def wt (x : Mask N a) : ℤ :=
  (∑ i ∈ x.val, (i.val : ℤ)) - tri a

def relabel (e : Equiv.Perm (ZMod N)) : Equiv.Perm (Mask N a) where
  toFun x := ⟨x.val.map e.toEmbedding, by simp [x.property]⟩
  invFun x := ⟨x.val.map e.symm.toEmbedding, by simp [x.property]⟩
  left_inv x := by
    apply Subtype.ext
    ext z
    simp
  right_inv x := by
    apply Subtype.ext
    ext z
    simp

def move (u : ℤ) (hu : IsUnit (u : ZMod N)) (b : ℤ) : Equiv.Perm (Mask N a) :=
  relabel ((Units.mulLeft hu.unit).trans (Equiv.addRight (b : ZMod N)))
end
end Super

namespace Super
noncomputable section
variable {N a : ℕ} [NeZero N] (u : ℤ) (hu : IsUnit (u : ZMod N))

theorem move_shift (x : Mask N a) (b : ℤ) :
    (N : ℤ) ∣ wt (move u hu b x) - (u * wt x + (u-1)*tri a + a*b) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  unfold wt
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast,Int.cast_sum,
    ZMod.natCast_zmod_val]
  let e := (Units.mulLeft hu.unit).trans (Equiv.addRight (b : ZMod N))
  change _ = (∑ i ∈ x.val.map e.toEmbedding, i) - _
  rw [Finset.sum_map]
  have he (z : ZMod N) : e.toEmbedding z = (u : ZMod N)*z + b := rfl
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,x.property,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem adjust (x : Mask N a) (j w : ℤ) (h : u-1=2*w) :
    (N : ℤ) ∣ wt (move u hu (j-w*(a-1)) x) - (u * wt x + a*j) := by
  have eq : u * wt x + (u-1)*tri a + a*(j-w*(a-1)) = u * wt x + a*j := by
    rw [h, mul_comm 2 w, mul_assoc w 2 _,twice]
    ring
  simpa only [eq] using move_shift u hu x (j-w*(a-1))
end
end Super

namespace Super
noncomputable section
def Code : List ℕ → Type
  | [] => Unit
  | a::l => Code l × Mask (a+l.sum) a

def inv : (l : List ℕ) → Code l → ℤ
  | [],_ => 0
  | a::l,x => inv l x.1 + wt (N:=a+l.sum) x.2

def common : List ℕ → ℕ
  | [] => 0
  | a::l => a.gcd (common l)

theorem splitShift {a b : ℕ} {v : ℤ} (h : (a.gcd b : ℤ) ∣ v) :
    ∃ z y : ℤ, v = a*z+y ∧ (b : ℤ) ∣ y := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨a.gcdA b*w,b*(a.gcdB b*w),?_,dvd_mul_right _ _⟩
  rw [Nat.gcd_eq_gcd_ab]; ring

theorem glue {a m : ℕ} {u z l x y i j s : ℤ}
    (tail : y - (u*x+s) = m*l)
    (head : ((a+m : ℕ) : ℤ) ∣ j - (u*i + a*(z+l))) :
    ((a+m : ℕ) : ℤ) ∣ (y+j) - (u*(x+i) + (a*z+s)) := by
  obtain ⟨w,hw⟩ := head
  refine ⟨w+l,?_⟩
  rw [mul_add _ w l, ← hw, Nat.cast_add]
  rw [show y = m*l+(u*x+s) by omega]
  ring

def Good (u : ℤ) (n : ℕ) := ∀ j : ℕ, 0 < j → j ≤ n → IsUnit (u : ZMod j)
end
end Super

namespace Super
noncomputable section
theorem affine (l : List ℕ) (u w : ℤ) (odd : u-1=2*w)
    (pos : ∀ a ∈ l, 0 < a) (good : Good u l.sum)
    (v : ℤ) (hv : (common l : ℤ) ∣ v) :
    ∃ f : Equiv.Perm (Code l), ∀ x,
      (l.sum : ℤ) ∣ inv l (f x) - (u * inv l x + v) := by
  induction l generalizing v with
  | nil =>
    simp [common] at hv
    exact ⟨Equiv.refl _,fun _ => by simp [hv,inv]⟩
  | cons a l ih =>
    have pa := pos a (by simp)
    rw [List.sum_cons] at good
    have hu := good (a+l.sum) (by omega) le_rfl
    have _ : NeZero (a+l.sum) := ⟨by omega⟩
    rw [common] at hv
    obtain ⟨z,s,rfl,hs⟩ := splitShift hv
    obtain ⟨f,hf⟩ := ih (fun b hb => pos b (by simp [hb]))
      (fun j hj h => good j hj (by omega)) s hs
    choose carry hc using hf
    let perm : Equiv.Perm (Code l × Mask (a+l.sum) a) :=
      Equiv.prodShear f (fun x => move u hu (z+carry x-w*(a-1)))
    refine ⟨perm,?_⟩
    intro x
    rcases (show Code l × Mask (a+l.sum) a from x) with ⟨t,m⟩
    exact glue (hc t) (adjust u hu m (z+carry t) w odd)
end
end Super

namespace Super
noncomputable section
def off (l : List ℕ) := (l.map tri).sum

theorem tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + (a : ℤ)*b := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [twice,mul_add,mul_add,twice,twice,Nat.cast_add]
  ring

theorem common_dvd (l : List ℕ) {a : ℕ} (h : a ∈ l) : common l ∣ a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [common]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih e)

theorem off_dvd (l : List ℕ) {d : ℕ} (h : ∀ a ∈ l, d ∣ a) :
    (d : ℤ) ∣ tri l.sum - off l := by
  induction l with
  | nil => simp [tri,off]
  | cons a l ih =>
    have e : (d : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (h a (by simp))
    have f := ih (fun b hb => h b (by simp [hb]))
    rw [List.sum_cons, tri_add,show off (a::l) = tri a + off l by simp [off]]
    rw [show tri a + tri l.sum + ↑a*↑l.sum - (tri a + off l) =
        tri l.sum - off l + ↑a*↑l.sum by ring]
    exact dvd_add f (dvd_mul_of_dvd_left e _)

theorem sum_dvd (l : List ℕ) {d : ℕ} (h : ∀ a ∈ l, d ∣ a) :
    d ∣ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact dvd_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
end
end Super

namespace Super
noncomputable section
def fibre (l : List ℕ) (h r : ℤ) := {x : Code l //
  ((inv l x + h : ℤ) : ZMod l.sum) = (r : ZMod l.sum)}

theorem coded (l : List ℕ) (u w : ℤ) (odd : u-1=2*w)
    (pos : ∀ a ∈ l, 0 < a) (good : Good u l.sum) (pn : 0 < l.sum)
    (h j r s : ℤ) (dv : (common l : ℤ) ∣ (s-j)-u*(r-h)) :
    Nonempty (fibre l h r ≃ fibre l j s) := by
  obtain ⟨f,hf⟩ := affine l u w odd pos good _ dv
  refine ⟨Equiv.subtypeEquiv f ?_⟩
  intro x
  have eq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l.sum).mpr (hf x)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub] at eq ⊢
  rw [← eq, ← sub_eq_zero, ← sub_eq_zero (a:=_ + (j : ZMod l.sum))]
  have e : (u : ZMod l.sum) * ↑(inv l x) + (↑s - ↑j - (u : ZMod l.sum) * (↑r - ↑h)) + ↑j - ↑s =
      (u : ZMod l.sum) * (↑(inv l x) + ↑h - ↑r) := by ring
  rw [e]
  exact ((good l.sum pn le_rfl).mul_right_eq_zero).symm
end
end Super

namespace Super
noncomputable section
theorem liftUnit {N d R S : ℕ} (hd : 0 < d) (dN : d ∣ N) (hn : 0 < N)
    (same : R.gcd d = S.gcd d) :
    ∃ u w : ℤ, Good u N ∧ u-1=2*w ∧ (d : ℤ) ∣ (S : ℤ) - u * R := by
  let f := R.gcd d
  have pf : 0 < f := Nat.gcd_pos_of_pos_right _ hd
  have fd : f ∣ d := Nat.gcd_dvd_right _ _
  have fR : f ∣ R := Nat.gcd_dvd_left _ _
  have fS : f ∣ S := by unfold f; rw [same]; exact Nat.gcd_dvd_left _ _
  have cr : (R/f).Coprime (d/f) := Nat.coprime_div_gcd_div_gcd pf
  have cs : (S/f).Coprime (d/f) := by
    unfold f; rw [same]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd)
  let A := ZMod.unitOfCoprime _ cr
  let B := ZMod.unitOfCoprime _ cs
  let M := 2*N.factorial
  have hm : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have _ : NeZero M := ⟨hm.ne'⟩
  have dm : d/f ∣ M := (Nat.div_dvd_of_dvd fd).trans
    (dN.trans ((Nat.dvd_factorial hn le_rfl).trans (dvd_mul_left _ _)))
  obtain ⟨z,hz⟩ := ZMod.unitsMap_surjective dm (B*A⁻¹)
  let u := (z.val).val
  have cop : u.Coprime M := (ZMod.isUnit_iff_coprime u M).mp (by
    unfold u; rw [ZMod.natCast_zmod_val]; exact z.isUnit)
  have od := Nat.coprime_two_right.mp (cop.of_dvd_right (show 2 ∣ M from dvd_mul_right _ _))
  obtain ⟨w,hw⟩ := od
  refine ⟨u,w,?_,by omega,?_⟩
  · intro j hj he
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr
      (cop.of_dvd_right ((Nat.dvd_factorial hj he).trans (dvd_mul_left _ _)))
  have eq : (u : ZMod (d/f)) * ↑(R/f : ℕ) = ↑(S/f : ℕ) := by
    have hu : (u : ZMod (d/f)) = ↑(ZMod.unitsMap dm z) := by
      rw [ZMod.unitsMap_val,← ZMod.cast_natCast dm u]
      unfold u
      rw [ZMod.natCast_zmod_val]
    rw [hu,hz]
    change (B : ZMod (d/f)) * ↑(A⁻¹) * ↑A = ↑B
    rw [mul_assoc,Units.inv_mul,mul_one]
  have dvd : ((d/f : ℕ) : ℤ) ∣ (↑(S/f : ℕ) : ℤ) - (u : ℤ)*↑(R/f : ℕ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp only [Int.cast_mul,Int.cast_natCast];exact eq)
  have dd := mul_dvd_mul_left (f : ℤ) dvd
  rw [← Nat.cast_mul,Nat.mul_div_cancel' fd,mul_sub,← Nat.cast_mul,Nat.mul_div_cancel' fS,
    mul_left_comm (f : ℤ),← Nat.cast_mul,Nat.mul_div_cancel' fR] at dd
  exact dd
end
end Super

namespace Super
noncomputable section
def key (d m : ℕ) (r : ℤ) := ((↑(r - tri m) : ZMod d).val).gcd d

theorem transfer (l b b' : List ℕ) (r s : ℤ) (d : ℕ)
    (pn : 0 < l.sum) (pos : ∀ a ∈ l, 0 < a) (pd : 0 < d) (dn : d ∣ l.sum)
    (cd : common l ∣ d) (hb : ∀ a ∈ b, a ∈ l) (hb' : ∀ a ∈ b', a ∈ l)
    (he : key d b.sum r = key d b'.sum s) :
    Nonempty (fibre l (off b) r ≃ fibre l (off b') s) := by
  let R := (↑(r-tri b.sum) : ZMod d).val
  let S := (↑(s-tri b'.sum) : ZMod d).val
  have _ : NeZero d := ⟨pd.ne'⟩
  obtain ⟨u,w,gu,od,dv⟩ := liftUnit (R:=R) (S:=S) pd dn pn he
  apply coded l u w od pos gu pn
  have dr : (d : ℤ) ∣ r-tri b.sum-R := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp
    (by rw [Int.cast_natCast];exact ZMod.natCast_zmod_val _)
  have ds : (d : ℤ) ∣ s-tri b'.sum-S := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp
    (by rw [Int.cast_natCast];exact ZMod.natCast_zmod_val _)
  have co := Int.natCast_dvd_natCast.mpr cd
  have f := off_dvd b (fun a h => common_dvd l (hb a h))
  have g := off_dvd b' (fun a h => common_dvd l (hb' a h))
  have v := dvd_sub (dvd_add (dvd_add (co.trans dv) (co.trans ds)) g)
    (dvd_mul_of_dvd_right (dvd_add (co.trans dr) f) u)
  convert v using 1
  all_goals first | rfl | ring
end
end Super

namespace Super
noncomputable section
theorem odd_tri {d n : ℕ} (dv : d ∣ n) (h : Odd n) :
    (d : ℤ) ∣ tri n := by
  obtain ⟨k,hk⟩ := h
  have t : tri n = (n : ℤ)*k := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [twice, hk]
    push_cast
    ring
  rw [t]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dv) _

theorem swap_odd (l b a : List ℕ) (r : ℤ)
    (pn : 0 < l.sum) (pos : ∀ i ∈ l, 0 < i)
    (hl : l.sum = b.sum + a.sum)
    (hb : ∀ i ∈ b, i ∈ l) (ha : ∀ i ∈ a, i ∈ l)
    (ob : Odd b.sum) (oa : Odd a.sum) :
    Nonempty (fibre l (off b) r ≃ fibre l (off a) r) := by
  let d := b.sum.gcd a.sum
  have db : d ∣ b.sum := Nat.gcd_dvd_left _ _
  have da : d ∣ a.sum := Nat.gcd_dvd_right _ _
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (by obtain ⟨k,hk⟩ := ob; omega)
  have dn : d ∣ l.sum := by rw [hl]; exact dvd_add db da
  have cd : common l ∣ d := Nat.dvd_gcd
    (sum_dvd b (fun i h => common_dvd l (hb i h)))
    (sum_dvd a (fun i h => common_dvd l (ha i h)))
  apply transfer l b a r r d pn pos dp dn cd hb ha
  have z : ((r - tri b.sum : ℤ) : ZMod d) = ((r - tri a.sum : ℤ) : ZMod d) := by
    rw [Int.cast_sub,Int.cast_sub,(ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (odd_tri db ob),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (odd_tri da oa)]
  unfold key
  rw [z]
end
end Super

/- The alternating walk below is adapted from Valley.lean, iis:2612.01467. -/
namespace Super
noncomputable section

variable {A B C : Type}
open Sum

inductive Walk (e : A ⊕ C ≃ B ⊕ C) : A ⊕ C → B ⊕ C → Prop
  | edge {x y} : e x = y → Walk e x y
  | next {x y c} : e x = inr c → Walk e (inr c) y → Walk e x y

theorem rev {e : A ⊕ C ≃ B ⊕ C} {x y} (p : Walk e x y) : Walk e.symm y x := by
  induction p with
  | edge a => exact .edge (e.symm_apply_eq.mpr a.symm)
  | @next x y c a _ ih =>
    have glue {z} (q : Walk e.symm z (inr c)) : Walk e.symm z x := by
      generalize h : (inr c : A ⊕ C) = t at q
      induction q with
      | edge b => exact .next (b.trans h.symm) (.edge (e.symm_apply_eq.mpr a.symm))
      | next b _ ih' => exact .next b (ih' h)
    exact glue ih

theorem determinacy {e : A ⊕ C ≃ B ⊕ C} {x y y'} (p : Walk e x y)
    (q : Walk e x y') (hy : ∀ c, y ≠ inr c) (hy' : ∀ c, y' ≠ inr c) : y = y' := by
  induction p with
  | edge a =>
    cases q with
    | edge b => exact a.symm.trans b
    | next b _ => exact (hy _ (a.symm.trans b)).elim
  | next a _ ih =>
    cases q with
    | edge b => exact (hy' _ (b.symm.trans a)).elim
    | next b rest =>
      cases inr.inj (a.symm.trans b)
      exact ih rest hy

theorem terminates [Finite (A ⊕ C)] (e : A ⊕ C ≃ B ⊕ C) (a : A) :
    ∃ b, Walk e (inl a) (inl b) := by
  let Bad := fun x => ¬∃ b, Walk e x (inl b)
  have extend (x : Subtype Bad) : ∃ c, e x.val = inr c ∧ Bad (inr c) := by
    cases t : e x.val with
    | inl b => exact (x.property ⟨b,.edge t⟩).elim
    | inr c =>
      refine ⟨c,rfl,?_⟩
      rintro ⟨b,p⟩
      exact x.property ⟨b,.next t p⟩
  let f : Subtype Bad → Subtype Bad := fun x => ⟨inr (extend x).choose,(extend x).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro x y he
    have hc := inr.inj (congrArg Subtype.val he)
    exact Subtype.ext (e.injective ((extend x).choose_spec.1.trans
      ((congrArg inr hc).trans (extend y).choose_spec.1.symm)))
  by_contra fail
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨inl a,fail⟩
  have := congrArg Subtype.val hv
  contradiction

end
end Super

namespace Super
noncomputable section


variable {A B C D : Type} [Finite (A ⊕ C)] [Finite (B ⊕ C)]
open Sum

def trace (e : A ⊕ C ≃ B ⊕ C) : A ≃ B where
  toFun a := (terminates e a).choose
  invFun b := (terminates e.symm b).choose
  left_inv a := by
    have p := rev (terminates e a).choose_spec
    exact inl.inj (determinacy (terminates e.symm _).choose_spec p (by simp) (by simp))
  right_inv b := by
    have p := rev (terminates e.symm b).choose_spec
    exact inl.inj (determinacy (terminates e _).choose_spec p (by simp) (by simp))

theorem trace_iff (e : A ⊕ C ≃ B ⊕ C) (a : A) (b : B) :
    trace e a = b ↔ Walk e (inl a) (inl b) := by
  constructor
  · rintro rfl; exact (terminates e a).choose_spec
  · intro p; exact inl.inj (determinacy (terminates e a).choose_spec p (by simp) (by simp))

def cancel (e : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : A ≃ B :=
  trace (e.trans (Equiv.sumCongr (Equiv.refl B) g.symm))

end
end Super

namespace Super
noncomputable section
variable {I : Type} (rank : I → ℕ) (K : I → I → Type)
    (A B : I → Type)

abbrev Higher (F : I → Type) (i : I) :=
  Σ j : {t : I // rank t < rank i}, K i j.val × F j.val

theorem triangular
    [∀ i, Finite (A i ⊕ Higher rank K A i)]
    [∀ i, Finite (B i ⊕ Higher rank K A i)]
    (globalMap : ∀ i, (A i ⊕ Higher rank K A i) ≃ (B i ⊕ Higher rank K B i))
    (i : I) : Nonempty (A i ≃ B i) := by
  suffices h : ∀ n : ℕ, ∀ j, rank j = n → Nonempty (A j ≃ B j) from h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have e (k : {t : I // rank t < rank j}) : A k.val ≃ B k.val :=
      Classical.choice (ih (rank k.val) (by rw [← hj]; exact k.property) k.val rfl)
    exact ⟨cancel (globalMap j) (Equiv.sigmaCongrRight fun k =>
      Equiv.prodCongr (Equiv.refl _) (e k))⟩

def sdes (down left right : Bool) :=
  (down && !right) || (!down && left)

theorem signed_comparison (down left right : Bool) :
    sdes down left right =
    (if left == right then (if left then !down else down) else left) := by
  cases down <;> cases left <;> cases right <;> rfl
end
end Super
set_option linter.unusedSectionVars false
open Polynomial Finset Circular
noncomputable section
namespace Young
variable {n : ℕ} [NeZero n]

theorem phase0 {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : IsPrimitiveRoot z d) :
    (∏ i ∈ range d, (-(z^i))) = -1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have eq := congrArg (Polynomial.eval (0:ℂ)) (Polynomial.X_pow_sub_one_eq_prod hd hz)
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C,zero_pow hd.ne',zero_sub] at eq
  refine Eq.trans ?_ eq.symm
  refine prod_bij (fun i _ => z^i) ?_ ?_ ?_ (by simp)
  · intro i _
    rw [mem_nthRootsFinset hd, ← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  · exact fun _ hi _ hj e => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  · intro b hb
    obtain ⟨i,hi,e⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hd _).mp hb)
    exact ⟨i,mem_range.mpr hi,e⟩

theorem phase (x : ZMod n) (i : ℕ) :
    chi (x*((((addOrderOf x)*i).choose 2:ℕ):ZMod n)) =
      (-1:ℂ)^i * (-1:ℂ)^(addOrderOf x*i) := by
  let d := addOrderOf x
  let z := chi x
  have hz : IsPrimitiveRoot z d := by unfold z d; rw [← chi_order]; exact IsPrimitiveRoot.orderOf _
  have f := repeat_prod (fun j => -(z^j)) d (by intro j; rw [pow_add,hz.pow_eq_one,mul_one]) i
  rw [phase0 (addOrderOf_pos x) hz] at f
  simp only [← neg_one_mul (z ^ _),prod_mul_distrib,prod_const,card_range] at f
  rw [prod_pow_eq_pow_sum _ (fun j => j) z,sum_range_id,← Nat.choose_two_right] at f
  rw [chi_mul,← f,mul_right_comm ((-1:ℂ)^(d*i)),← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  
theorem binary (x : ZMod n) :
    spectral 2 x = (1-(-(X:ℂ[X]))^(addOrderOf x))^(n/addOrderOf x) := by
  change spectral 2 x = lin x (-X)
  rw [Circular.expand,← product]
  apply prod_congr rfl
  intro j _
  simp [Fin.sum_univ_two]

theorem row_spectrum (x : ZMod n) (m : ℕ) :
    (spectral 2 x).coeff m = if addOrderOf x ∣ m then
      chi (x*((m.choose 2:ℕ):ZMod n)) * (n/addOrderOf x).choose (m/addOrderOf x) else 0 := by
  let d := addOrderOf x
  let a := n/d
  have hd := addOrderOf_pos x
  have z : spectral 2 x =
      ∑ i ∈ range (a+1), C (chi (x*(((d*i).choose 2:ℕ):ZMod n)) * a.choose i) * X^(d*i) := by
    rw [binary,sub_eq_neg_add,add_pow]
    refine sum_congr rfl fun i _ => ?_
    change (-(-X)^d : ℂ[X])^i * _ * _ = _
    rw [one_pow,mul_one,neg_eq_neg_one_mul,mul_pow,← pow_mul,
      neg_eq_neg_one_mul (X:ℂ[X]),mul_pow, phase x i]
    simp only [map_mul,map_pow,map_one,map_neg,map_natCast]
    unfold a d;ring
  rw [z,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hm : d ∣ m
  · obtain ⟨j,rfl⟩ := hm
    simp only [d, Nat.mul_right_inj hd.ne',Nat.mul_div_cancel_left _ hd,if_pos (dvd_mul_right _ _),
      sum_ite_eq,mem_range]
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by unfold a d at h;omega : n/addOrderOf x < j), Nat.cast_zero,mul_zero]
  · rw [if_neg hm]
    exact sum_eq_zero fun i _ => if_neg fun e => hm ⟨i,e⟩

def row (m : ℕ) (u : ZMod n) := restricted 2 m (u + ((m.choose 2:ℕ):ZMod n))

theorem row_formula (m : ℕ) (u : ZMod n) : (n:ℤ)*row m u =
    ∑ d ∈ (n.gcd m).divisors, ram u.val d * (↑((n/d).choose (m/d)) : ℤ) := by
  apply Int.cast_injective (α:=ℂ)
  rw [row,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,filtered,Int.cast_sum]
  let g := n.gcd m
  let s := univ.filter (fun t : ZMod n => addOrderOf t ∣ m)
  have f : ∀ t ∈ s, addOrderOf t ∈ g.divisors :=
    fun t ht => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (odvd t) (mem_filter.mp ht).2,
       (Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne'⟩
  simp only [row_spectrum,mul_ite,mul_zero,← sum_filter]
  rw [← sum_fiberwise_of_maps_to f]
  refine sum_congr rfl fun d hd => ?_
  have dn := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left _ _)
  have dm := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right _ _)
  have e : s.filter (fun t => addOrderOf t = d) = univ.filter (fun t : ZMod n => addOrderOf t = d) := by
    ext x; simp only [s,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun a => by rw [a];exact dm
  rw [e,Int.cast_mul,Int.cast_natCast,← freqSum_eq dn u,freqSum,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2,← mul_assoc,← chi_add,← mul_add,neg_add,neg_add_cancel_right]

theorem ram_max {d : ℕ} (h : d ∣ n) (r : ZMod n) : ram r.val d ≤ ram 0 d := by
  have e : (ram r.val d : ℂ).re ≤ (ram (0:ZMod n).val d : ℂ).re := by
    rw [← freqSum_eq h,← freqSum_eq h,freqSum,freqSum,Complex.re_sum,Complex.re_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [neg_zero,mul_zero,chi_zero,Complex.one_re]
    let z := i*(-r)
    exact (Complex.re_le_norm _).trans (le_of_eq
      ((IsPrimitiveRoot.orderOf (chi z)).norm'_eq_one (by rw [chi_order];exact (addOrderOf_pos z).ne')))
  simpa only [ZMod.val_zero,Complex.intCast_re,Int.cast_le] using e

theorem ram_sum {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∑ i ∈ d.divisors, ram r i = if d ∣ r then (d:ℤ) else 0 := by
  rw [← Nat.cons_self_properDivisors hd.ne',sum_cons,ram_rec]
  ring

theorem delta_bound {d : ℕ} (h : d ∣ n) (r s : ZMod n) :
    ram r.val d - ram s.val d ≤ d := by
  have hd := Nat.pos_of_dvd_of_pos h (NeZero.pos n)
  have pos (i : ℕ) (hi : i ∈ d.divisors) : 0 ≤ ram 0 i - ram s.val i :=
    sub_nonneg.mpr (ram_max ((Nat.mem_divisors.mp hi).1.trans h) s)
  have b := single_le_sum pos (Nat.mem_divisors.mpr ⟨dvd_refl d,hd.ne'⟩)
  rw [sum_sub_distrib,ram_sum hd,ram_sum hd,if_pos (dvd_zero _)] at b
  have := ram_max h r
  split_ifs at b <;> omega

theorem scale_div {g l u : ℕ} (hg : g ∣ u) (hp : 0 < g) (hl : l ∣ g) :
    u/(g/l) = u/g*l := by
  have lp := Nat.pos_of_dvd_of_pos hl hp
  apply Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hp hl) lp)
  rw [mul_assoc,Nat.mul_div_cancel' hl,Nat.div_mul_cancel hg]

theorem cancel_bound {g h m : ℕ} (hg : 0 < g) (gn : g ∣ n) (gm : g ∣ m)
    (pm : 0 < m) (mn : m < n) (hg' : h ∣ g) (v : ℕ → ℤ)
    (low : ∀ i, i ∣ g → i < h → v i = 0) (lead : v h = -(h:ℤ))
    (lim : ∀ i, i ∣ g → v i ≤ i) :
    (∑ i ∈ g.divisors, v i * ((n/i).choose (m/i):ℤ)) < 0 := by
  let c (i : ℕ) := if i ∣ g then v (g/i) else 0
  let a := m/g
  let b := (n-m)/g
  have pa : 0 < a := Nat.div_pos (Nat.le_of_dvd pm gm) hg
  have pb : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_sub gn gm)) hg
  have cl (i : ℕ) (_hi : 0 < i) : (i:ℤ)*c i ≤ g := by
    unfold c
    split_ifs with h
    · have he := mul_le_mul_of_nonneg_left (lim _ (Nat.div_dvd_of_dvd h)) (Int.natCast_nonneg i)
      rwa [← Nat.cast_mul,Nat.mul_div_cancel' h] at he
    · simp
  have hp := Nat.pos_of_dvd_of_pos hg' hg
  have ll := Nat.div_pos (Nat.le_of_dvd hg hg') hp
  have neg : Separation.partialSum a b c (g/h) < 0 := by
    have e : ((g/h:ℕ):ℤ)*c (g/h) = -(g:ℤ) := by
      rw [show c (g/h) = _ from if_pos (Nat.div_dvd_of_dvd hg'),Nat.div_div_self hg' hg.ne',lead,mul_neg,
          ← Nat.cast_mul,Nat.div_mul_cancel hg']
    generalize g/h = L at e ll ⊢
    cases L with
    | zero => omega
    | succ k =>
      rw [Nat.cast_succ] at e
      exact Separation.separate pa pb (by omega : 0 < (g:ℤ)) c cl k e
  have rep (l : ℕ) : Separation.partialSum a b c l =
      ∑ i ∈ range (l+1), c i * Separation.block a b i := by
    induction l with
    | zero => simp [Separation.partialSum,c,hg.ne']
    | succ j ih => rw [Separation.partialSum,ih,sum_range_succ _ (j+1)]
  have eq : ∑ i ∈ g.divisors, c i * Separation.block a b i =
      ∑ i ∈ range (g/h+1), c i * Separation.block a b i := by
    let z := g.divisors ∪ range (g/h+1)
    trans ∑ i ∈ z, c i * Separation.block a b i
    · apply sum_subset subset_union_left
      intro i _ hi
      have ni : ¬ i ∣ g := fun e => hi (Nat.mem_divisors.mpr ⟨e,hg.ne'⟩)
      simp [c,ni]
    · symm
      apply sum_subset subset_union_right
      intro i hi ho
      have ig := (Nat.mem_divisors.mp ((mem_union.mp hi).resolve_right ho)).1
      have hi' : g/i < h := by
        have hp' := Nat.pos_of_dvd_of_pos ig hg
        apply (Nat.div_lt_iff_lt_mul hp').mpr
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hp).mp (by simp at ho;omega)
      simp [c,ig,low _ (Nat.div_dvd_of_dvd ig) hi']
  have tot : a+b = n/g := by
    apply Nat.mul_left_cancel hg
    unfold a b
    rw [mul_add,Nat.mul_div_cancel' gm,Nat.mul_div_cancel' (Nat.dvd_sub gn gm),Nat.mul_div_cancel' gn,
      Nat.add_sub_of_le mn.le]
  rw [rep,← eq] at neg
  rw [← Nat.sum_div_divisors]
  refine lt_of_eq_of_lt (sum_congr rfl ?_) neg
  intro i hi
  have ig := (Nat.mem_divisors.mp hi).1
  simp only [c,if_pos ig,scale_div gn hg ig,scale_div gm hg ig,Separation.block,Separation.words,
    ← add_mul,tot,a]

theorem compare_row {m h : ℕ} (pm : 0 < m) (mn : m < n) (r s : ZMod n)
    (hg : h ∣ n.gcd m) (hr : ¬ h ∣ r.val) (hs : h ∣ s.val)
    (prev : ∀ i, i ∣ n.gcd m → i < h → (i ∣ r.val ↔ i ∣ s.val)) :
    row m r < row m s := by
  let g := n.gcd m
  have E (i : ℕ) (ig : i ∣ g) (ih : i < h) : ram r.val i = ram s.val i := by
    have e : i.gcd r.val = i.gcd s.val := by
      have step (u v : ℕ) (f : ∀ j, j ∣ g → j < h → (j ∣ u ↔ j ∣ v)) :
          i.gcd u ∣ i.gcd v :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((f _ ((Nat.gcd_dvd_left _ _).trans ig)
          ((Nat.gcd_le_left _ (Nat.pos_of_dvd_of_pos ig (Nat.gcd_pos_of_pos_left m (NeZero.pos n)))).trans_lt ih)).mp
          (Nat.gcd_dvd_right _ _))
      exact Nat.dvd_antisymm (step _ _ prev) (step _ _ fun j a b => (prev j a b).symm)
    rw [← ram_gcd (dvd_refl i) r.val,← ram_gcd (dvd_refl i) s.val,e]
  have C : ram r.val h - ram s.val h = -(h:ℤ) := by
    have e := sum_congr (s₁:=h.properDivisors) rfl (fun i hi =>
      E i ((Nat.mem_properDivisors.mp hi).1.trans hg) (Nat.mem_properDivisors.mp hi).2)
    rw [ram_rec,ram_rec s.val,if_neg hr,if_pos hs,e]
    ring
  have z := cancel_bound (Nat.gcd_pos_of_pos_left m (NeZero.pos n)) (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) pm mn hg (fun i => ram r.val i - ram s.val i)
    (fun i ig ih => sub_eq_zero.mpr (E i ig ih)) C
    (fun i ig => delta_bound (ig.trans (Nat.gcd_dvd_left _ _)) r s)
  simp only [sub_mul,sum_sub_distrib,← row_formula] at z
  exact_mod_cast (lt_of_mul_lt_mul_left (sub_neg.mp z) (Int.natCast_nonneg n))

theorem key_of_row {m : ℕ} (pm : 0 < m) (mn : m < n) {r s : ZMod n}
    (eq : row m r = row m s) : (n.gcd m).gcd r.val = (n.gcd m).gcd s.val := by
  let g := n.gcd m
  have H (i : ℕ) (ig : i ∣ g) : i ∣ r.val ↔ i ∣ s.val := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have e (j : ℕ) (jg : j ∣ g) (ji : j < i) := ih j ji jg
      exact ⟨fun h => by
        by_contra f
        exact (compare_row pm mn s r ig f h (fun j a b => (e j a b).symm)).ne eq.symm,
        fun h => by
        by_contra f
        exact (compare_row pm mn r s ig f h e).ne eq⟩
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((H _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((H _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))

theorem row_of_key {m : ℕ} {r s : ZMod n}
    (h : (n.gcd m).gcd r.val = (n.gcd m).gcd s.val) : row m r = row m s := by
  apply (Nat.cast_injective (R:=ℤ))
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
  rw [row_formula,row_formula]
  apply sum_congr rfl
  intro i hi
  have e := (Nat.mem_divisors.mp hi).1
  rw [← ram_gcd e r.val,← ram_gcd e s.val,h]

theorem row_swap {m : ℕ} (hm : m ≤ n) (r : ZMod n) : row (n-m) r = row m r := by
  apply (Nat.cast_injective (R:=ℤ))
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
  have g : n.gcd (n-m) = n.gcd m := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_sub_iff_right hm
        (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  rw [row_formula,row_formula,g]
  refine sum_congr rfl fun d hi => ?_
  have h := (Nat.mem_divisors.mp hi).1
  have hn := h.trans (Nat.gcd_dvd_left _ _)
  have he := h.trans (Nat.gcd_dvd_right _ _)
  have hd := Nat.pos_of_dvd_of_pos hn (NeZero.pos n)
  have e : (n-m)/d = n/d - m/d := by
    apply Nat.div_eq_of_eq_mul_right hd
    rw [Nat.mul_sub,Nat.mul_div_cancel' hn,Nat.mul_div_cancel' he]
  rw [e,Nat.choose_symm (Nat.div_le_div_right hm)]

theorem row_iff {m j : ℕ} (pm : 0 < m) (mn : m < n) (hj : j = m ∨ j = n-m)
    (r s : ZMod n) :
    row m r = row j s ↔ (n.gcd m).gcd r.val = (n.gcd m).gcd s.val := by
  have e : row j s = row m s := by rcases hj with rfl|rfl; rfl;exact row_swap mn.le s
  rw [e]
  exact ⟨key_of_row pm mn,row_of_key⟩

end Young
end
open Finset
namespace Foata
abbrev Letter := ℕ × Bool
def high (x y : Letter) := if x.2 then (!y.2 || decide (x.1 ≥ y.1)) else (!y.2 && decide (x.1 < y.1))
def bit (a : Bool) : ℕ := if a then 1 else 0
theorem cross (x z y : Letter) (h : high x y ≠ high z y) :
    high x z = high x y ∧ high z x = high z y := by
  rcases x with ⟨i,_|_⟩ <;> rcases z with ⟨j,_|_⟩ <;> rcases y with ⟨k,_|_⟩ <;>
    simp [high] at h ⊢ <;> omega
def carry (p : Letter → Bool) (x : Letter) : List Letter → List Letter
  | [] => [x]
  | z::t => if p z = p x then x :: carry p z t else z :: carry p x t

theorem carry_perm (p : Letter → Bool) (x : Letter) (t : List Letter) :
    (carry p x t).Perm (x::t) := by
  induction t generalizing x with
  | nil => simp [carry]
  | cons z t ih =>
    rw [carry]
    split
    · exact (ih z).cons x
    · exact ((ih x).cons z).trans (List.Perm.swap _ _ _)

def endColor (p : Letter → Bool) (x : Letter) : List Letter → Bool
  | [] => p x
  | z::t => endColor p z t

theorem carry_end (p : Letter → Bool) (x b : Letter) (t : List Letter) :
    endColor p b (carry p x t) = p x := by
  induction t generalizing x b with
  | nil => rfl
  | cons z t ih =>
    rw [carry]
    split_ifs with h
    · rw [endColor,ih,h]
    · rw [endColor,ih]

theorem carry_inj (p : Letter → Bool) {x z : Letter} {s t : List Letter}
    (h : carry p x s = carry p z t) : x = z ∧ s=t := by
  have e : p x = p z := by rw [← carry_end p x x s,h,carry_end]
  have len := (carry_perm p x s).length_eq.symm.trans ((congrArg List.length h).trans (carry_perm p z t).length_eq)
  induction s generalizing x z t with
  | nil => cases t with
    | nil => simpa [carry] using h
    | cons => simp at len
  | cons u s ih =>
    cases t with
    | nil => simp at len
    | cons v t =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [carry,carry] at h
      split_ifs at h with a b b <;> obtain ⟨f,g⟩ := List.cons.inj h
      · obtain ⟨rfl,rfl⟩ := ih g (by rw [a,b,e]) (by simp [len])
        exact ⟨f,rfl⟩
      · exact (b (by rw [← f,e])).elim
      · exact (a (by rw [f,← e])).elim
      · obtain ⟨rfl,rfl⟩ := ih g e (by simp [len])
        exact ⟨rfl,by rw [f]⟩

def larger (y : Letter) (w : List Letter) := (w.map (fun x => bit (high x y))).sum
@[simp] theorem larger_cons (y x : Letter) (w : List Letter) :
    larger y (x::w) = bit (high x y) + larger y w := by simp [larger]
theorem larger_perm {s t : List Letter} (y : Letter) (e : s.Perm t) :
    larger y s = larger y t := (e.map _).sum_eq

def inv : List Letter → ℕ
  | [] => 0
  | x::t => larger x t + inv t

theorem inv_cons (x : Letter) (t : List Letter) : inv (x::t) = larger x t + inv t := rfl
theorem carry_inv (y x : Letter) (s : List Letter) :
    inv (carry (fun a => high a y) x s) + larger y (x::s) =
    inv (x::s) + (s.length+1) * bit (high x y) := by
  induction s generalizing x with
  | nil => simp [inv,carry,larger]
  | cons u s ih =>
    rw [carry]
    split_ifs with h
    · have e := ih u
      rw [inv,larger_perm x (carry_perm _ u s),inv_cons x (u::s),larger_cons y x,List.length_cons]
      rw [h] at e
      rw [Nat.add_mul _ 1,one_mul]
      omega
    · have e := ih x
      obtain ⟨p,q⟩ := cross u x y h
      rw [inv,larger_perm u (carry_perm _ x s),inv_cons x (u::s),inv_cons u s,List.length_cons]
      rw [Nat.add_mul _ 1,one_mul]
      rw [inv_cons x s] at e
      simp only [larger_cons,p,q] at *
      omega

def twist (y : Letter) : List Letter → List Letter
  | [] => []
  | x::s => carry (fun a => high a y) x s

theorem twist_perm (y : Letter) (w : List Letter) : (twist y w).Perm w := by
  cases w with
  | nil => exact List.Perm.refl _
  | cons => exact carry_perm _ _ _

theorem twist_inj (y : Letter) : Function.Injective (twist y) := by
  intro s t e
  have len := (twist_perm y s).length_eq.symm.trans ((congrArg List.length e).trans (twist_perm y t).length_eq)
  cases s <;> cases t
  · rfl
  · simp at len
  · simp at len
  · exact List.cons.injEq _ _ _ _ |>.mpr (carry_inj _ e)

def foata : List Letter → List Letter
  | [] => []
  | y::s => y :: twist y (foata s)

theorem preserves (s : List Letter) : (foata s).Perm s := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons y s ih => exact ((twist_perm y _).trans ih).cons y

theorem injective : Function.Injective foata := by
  intro s t e
  induction s generalizing t with
  | nil => cases t <;> simp_all [foata]
  | cons y s ih =>
    cases t with
    | nil => simp [foata] at e
    | cons z t =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      rw [ih (twist_inj _ h)]

def edge (y : Letter) : List Letter → ℕ
  | [] => 0
  | x::s => (s.length+1) * bit (high x y)
def maj : List Letter → ℕ
  | [] => 0
  | y::s => maj s + edge y s

theorem transports (s : List Letter) : inv (foata s) = maj s := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    have step (w : List Letter) : larger y (twist y w) + inv (twist y w) = inv w + edge y w := by
      rw [larger_perm y (twist_perm y w),Nat.add_comm]
      cases w with
      | nil => rfl
      | cons x s => exact carry_inv y x s
    have e : edge y (foata s) = edge y s := by
      cases s with
      | nil => rfl
      | cons x t => simp only [foata,edge,(twist_perm x _).length_eq,(preserves t).length_eq]
    rw [foata,inv,step,e,ih,maj]

def words (w : List Letter) := w.permutations.toFinset

@[simp] theorem mem_words {x w : List Letter} : x ∈ words w ↔ x.Perm w := by
  simp [words,List.mem_permutations]

theorem whole (w : List Letter) : (words w).image foata = words w := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact mem_words.mpr ((preserves x).trans (mem_words.mp hx))
  · rw [Finset.card_image_of_injective _ injective]

theorem transform {M : Type} [AddCommMonoid M] (w : List Letter) (f : ℕ → M) :
    ∑ x ∈ words w, f (maj x) = ∑ x ∈ words w, f (inv x) := by
  conv => rhs; rw [← whole w, Finset.sum_image injective.injOn]
  simp only [transports]

end Foata
open Finset
namespace Foata

def keep (c : Letter) (w : List Letter) := w.filter (fun x => x != c)

def pick (c : Letter) : List Letter → Finset ℕ
  | [] => ∅
  | x::s => if x=c then insert s.length (pick c s) else pick c s

theorem pick_sub (c : Letter) (w : List Letter) : pick c w ⊆ range w.length := by
  induction w with
  | nil => simp [pick]
  | cons x s ih =>
    rw [pick,List.length_cons,range_add_one]
    split
    · exact Finset.insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

theorem pick_lt (c : Letter) (w : List Letter) : w.length ∉ pick c w :=
  fun h => (Nat.lt_irrefl _ (mem_range.mp (pick_sub c w h)))

theorem pick_card (c : Letter) (w : List Letter) : #(pick c w) = w.count c := by
  induction w with
  | nil => simp [pick]
  | cons x s ih =>
    by_cases h : x=c
    · subst x; simp [pick,pick_lt,ih]
    · simp [pick,h,ih]

theorem keep_len (c : Letter) (w : List Letter) : (keep c w).length + w.count c = w.length := by
  induction w with
  | nil => simp [keep]
  | cons x s ih =>
    by_cases h : x=c
    · subst x; simp [keep] at *; omega
    · simp [keep,h] at *; omega

theorem keep_perm {c : Letter} {s t : List Letter} (e : s.Perm t) :
    (keep c s).Perm (keep c t) := e.filter _

theorem rebuild {c : Letter} {s t : List Letter} (e : (keep c s).Perm (keep c t))
    (h : s.count c = t.count c) : s.Perm t := by
  rw [List.perm_iff_count]
  intro y
  by_cases a : y=c
  · rwa [a]
  · have H := e.count_eq y
    have z : (fun x => x != c) y = true := by simp [a]
    unfold keep at H
    rw [List.count_filter (p:=fun x => x != c) z,List.count_filter (p:=fun x => x != c) z] at H
    exact H

theorem unique_parts {c : Letter} {s t : List Letter} (e : keep c s = keep c t)
    (h : pick c s = pick c t) : s=t := by
  have b := congrArg List.length e
  have g := congrArg Finset.card h
  rw [pick_card,pick_card] at g
  have len := (keep_len c s).symm.trans (by rw [b,g,keep_len])
  clear b g
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons x s ih =>
    cases t with
    | nil => simp at len
    | cons y t =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      by_cases hx : x=c <;> by_cases hy : y=c
      · subst x y
        have hp : pick c s = pick c t := by
          have a := congrArg (fun z => Finset.erase z t.length) h
          have m : t.length ∉ pick c s := len ▸ pick_lt c s
          simpa only [pick,if_true,len,Finset.erase_insert m,Finset.erase_insert (pick_lt c t)] using a
        exact congrArg (List.cons c) (ih (by simpa [keep] using e) hp len)
      · have j := pick_lt c t
        simp [pick,hx,hy,len] at h
        exact (j (by rw [← h];simp)).elim
      · have j := pick_lt c s
        simp [pick,hx,hy,← len] at h
        exact (j (by rw [h];simp)).elim
      · simp [keep,hx,hy] at e
        simp [pick,hx,hy] at h
        rw [e.1,ih e.2 h len]

theorem reconstruct (c : Letter) (n : ℕ) (u : List Letter) (a : Finset ℕ)
    (hu : c ∉ u) (hs : a ⊆ range n) (hl : u.length + #a = n) :
    ∃ w, keep c w = u ∧ pick c w = a ∧ w.length = n := by
  induction n generalizing u a with
  | zero =>
    have : a = ∅ := by simpa using hs
    subst a; simp at hl
    exact ⟨[],by simp [keep,hl],rfl,rfl⟩
  | succ n ih =>
    by_cases h : n ∈ a
    · have sub : a.erase n ⊆ range n := by
        intro j hj
        have b := mem_range.mp (hs (mem_of_mem_erase hj))
        exact mem_range.mpr (by have := (mem_erase.mp hj).1;omega)
      obtain ⟨w,hw,ha,hn⟩ := ih u _ hu sub (by rw [card_erase_of_mem h];have := card_pos.mpr ⟨_,h⟩;omega)
      exact ⟨c::w,by simpa [keep] using hw,by simp [pick,ha,hn,h],by simp [hn]⟩
    · have sub : a ⊆ range n := by
        intro j hj
        have b := mem_range.mp (hs hj)
        exact mem_range.mpr (by have : j ≠ n := fun e => h (e ▸ hj);omega)
      cases u with
      | nil =>
        have e := card_le_card sub
        rw [card_range] at e
        simp at hl; omega
      | cons x u =>
        simp only [List.mem_cons,not_or] at hu
        rw [List.length_cons] at hl
        obtain ⟨w,hw,ha,hn⟩ := ih u _ hu.2 sub (by omega)
        have ne := Ne.symm hu.1
        exact ⟨x::w,by simp [keep,ne,← hw],by simp [pick,ha,ne],by simp [hn]⟩

def low (c : Letter) (w : List Letter) := ∀ y ∈ w, y ≠ c → high c y = false ∧ high y c = true

theorem lowest (w : List Letter) (h : w ≠ []) : ∃ c ∈ w, low c w := by
  induction w with
  | nil => contradiction
  | cons x s ih =>
    by_cases b : s=[]
    · exact ⟨x,by simp,by simp [low,b]⟩
    obtain ⟨z,hz,hmin⟩ := ih b
    have comp (a b : Letter) (ne : a ≠ b) : high a b = false ∧ high b a = true ∨
        high b a = false ∧ high a b = true := by
      rcases a with ⟨i,_|_⟩ <;> rcases b with ⟨j,_|_⟩ <;> simp [high] at * <;> omega
    by_cases xb : x=z
    · subst x; exact ⟨z,by simp,fun y hy ne => hmin y ((List.mem_cons.mp hy).resolve_left ne) ne⟩
    rcases comp x z xb with e|e
    · refine ⟨x,by simp,?_⟩
      intro y hy ne
      by_cases yz : y=z
      · rwa [yz]
      have f := hmin y ((List.mem_cons.mp hy).resolve_left ne) yz
      clear hmin ih hy hz h b
      rcases x with ⟨i,_|_⟩ <;> rcases z with ⟨j,_|_⟩ <;> rcases y with ⟨k,_|_⟩ <;>
        simp [high] at * <;> omega
    · refine ⟨z,by simp [hz],?_⟩
      intro y hy ne
      rcases List.mem_cons.mp hy with rfl|a
      · exact e
      · exact hmin y a ne

theorem step_low (c : Letter) (w : List Letter) (h : low c w) :
    larger c w + (if c.2 then 0 else w.count c) = w.length := by
  induction w with
  | nil => simp [larger]
  | cons y s ih =>
    specialize ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases e : y=c
    · subst y; cases e : c.2 <;> simp [high,e,bit] at ih ⊢ <;> omega
    · simp [bit,(h y (by simp) e).2,e]; omega

theorem step_keep (c y : Letter) (w : List Letter) (h : high c y = false) :
    larger y (keep c w) = larger y w := by
  induction w with
  | nil => rfl
  | cons x s ih =>
    by_cases e : x=c
    · subst x; simpa [keep,h,bit] using ih
    · simp [keep,e] at ih ⊢;exact ih

def neg (w : List Letter) := w.countP Prod.snd
@[simp] theorem neg_cons (x : Letter) (w : List Letter) : neg (x::w) = bit x.2 + neg w := by
  simp [neg,bit,List.countP_cons,add_comm]
theorem neg_keep (c : Letter) (w : List Letter) :
    neg w = (if c.2 then w.count c else 0) + neg (keep c w) := by
  induction w with
  | nil => simp [keep]
  | cons y s ih =>
    by_cases h : y=c
    · subst y; cases e : c.2 <;> simp [keep,e,bit] at ih ⊢ <;> omega
    · simp [keep,h] at ih ⊢;omega

theorem inv_keep (c : Letter) (w : List Letter) (h : low c w) :
    (inv w : ℤ) = inv (keep c w) + ((∑ i ∈ pick c w, (i : ℤ)) - Super.tri (w.count c)) +
      (if c.2 then Super.tri (w.count c) else 0) := by
  induction w with
  | nil => simp [inv,keep,Super.tri,pick]
  | cons y s ih =>
    have l : low c s := fun z hz => h z (List.mem_cons_of_mem _ hz)
    specialize ih l
    by_cases e : y=c
    · subst y
      have f := step_low c s l
      rw [inv_cons,show keep c (c::s) = keep c s by simp [keep],pick,if_pos rfl,
        sum_insert (pick_lt _ _),List.count_cons_self,Super.tri_add]
      have g : Super.tri 1 = 0 := rfl
      rw [g]
      cases a : c.2 <;> simp only [a,if_true,Bool.false_eq_true,if_false] at f ih ⊢ <;> omega
    · rw [inv_cons,show keep c (y::s) = y::keep c s by simp [keep,e],inv_cons,
        step_keep _ _ _ (h y (by simp) e).1,pick,if_neg e,show (y::s).count c = s.count c by simp [e]]
      omega

abbrev Bag (w : List Letter) := {v : List Letter // v.Perm w}
noncomputable section
open Super (Mask)
def castSet {n : ℕ} (a : Finset ℕ) : Finset (ZMod n) := a.image Nat.cast
theorem cast_inj {n : ℕ} {a : Finset ℕ} (h : a ⊆ range n) :
    Set.InjOn (Nat.cast : ℕ → ZMod n) a := by
  intro i hi j hj e
  simpa only [ZMod.val_natCast_of_lt (mem_range.mp (h hi)),ZMod.val_natCast_of_lt (mem_range.mp (h hj))] using congrArg ZMod.val e
theorem val_cast {n : ℕ} {a : Finset ℕ} (h : a ⊆ range n) :
    (castSet (n:=n) a).image ZMod.val = a := by
  rw [castSet,image_image]
  exact image_congr (g:=id) (fun i hi => ZMod.val_natCast_of_lt (mem_range.mp (h hi))) |>.trans image_id

variable {w : List Letter} {n a : ℕ}
def mask (c : Letter) (len : w.length = n) (cnt : w.count c = a) (x : Bag w) : Mask n a :=
  ⟨castSet (pick c x.val),by
    have sub := pick_sub c x.val
    rw [x.property.length_eq,len] at sub
    rw [castSet,card_image_iff.mpr (cast_inj sub),pick_card,x.property.count_eq,cnt]⟩
theorem wt_mask (c : Letter) (len : w.length = n) (cnt : w.count c = a) (x : Bag w) :
    Super.wt (mask c len cnt x) = (∑ i ∈ pick c x.val, (i : ℤ)) - Super.tri a := by
  have sub := pick_sub c x.val
  rw [x.property.length_eq,len] at sub
  unfold Super.wt mask castSet
  rw [sum_image (cast_inj sub)]
  exact congrArg (· - Super.tri a) (sum_congr rfl fun i hi => by rw [ZMod.val_natCast_of_lt (mem_range.mp (sub hi))])

def parts (c : Letter) (len : w.length = n) (cnt : w.count c = a) [NeZero n] :
    Bag w ≃ Bag (keep c w) × Mask n a :=
  Equiv.ofBijective (fun x : Bag w => (⟨keep c x.val,keep_perm x.property⟩,mask c len cnt x)) (by
    constructor
    · intro x y he
      have sub (v : Bag w) : pick c v.val ⊆ range n := by
        rw [← len,← v.property.length_eq];exact pick_sub _ _
      apply Subtype.ext
      apply unique_parts (c:=c) (congrArg (fun z => z.1.val) he)
      have hh : castSet (n:=n) (pick c x.val) = castSet (pick c y.val) :=
        congrArg (fun z => z.2.val) he
      rw [← val_cast (sub x),hh,val_cast (sub y)]
    · rintro ⟨y,z⟩
      have h : c ∉ y.val := fun e => by
        have := y.property.mem_iff.mp e
        simp [keep] at this
      have hs : z.val.image ZMod.val ⊆ range n := by
        intro j hj
        obtain ⟨x,_,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr x.val_lt
      have card := (card_image_of_injective z.val (ZMod.val_injective n)).trans z.property
      obtain ⟨v,hv,hp,_⟩ := reconstruct c n y.val _ h hs (by
        rw [card,y.property.length_eq,← cnt,keep_len,len])
      have perm : v.Perm w := rebuild (c:=c) (by rw [hv]; exact y.property)
        (by rw [← pick_card,hp,card,cnt])
      refine ⟨⟨v,perm⟩,Prod.ext (Subtype.ext hv) (Subtype.ext ?_)⟩
      change castSet (n:=n) (pick c v) = z.val
      rw [hp,castSet,image_image]
      simpa using (image_congr (s:=z.val) (f:=fun i => (i.val : ZMod n)) (g:=id)
        fun x _ => ZMod.natCast_zmod_val x))

end
end Foata
open Finset
namespace Foata
noncomputable section
open Super (Mask)

theorem encode (w : List Letter) :
    ∃ l b : List ℕ, l.sum = w.length ∧ b.sum = neg w ∧ (∀ a ∈ l, 0 < a) ∧
    (∀ a ∈ b, a ∈ l) ∧ ∃ e : Bag w ≃ Super.Code l, ∀ v,
    (inv v.val : ℤ) = Super.inv l (e v) + Super.off b := by
  by_cases hw : w=[]
  · subst w
    let e : Bag [] ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨[],List.Perm.refl _⟩
      left_inv := fun v => Subtype.ext (List.Perm.eq_nil v.property).symm
      right_inv := fun _ => rfl }
    refine ⟨[],[],rfl,rfl,by simp,by simp,e,?_⟩
    intro v
    change (inv v.val : ℤ) = 0 + 0
    rw [List.Perm.eq_nil v.property];rfl
  obtain ⟨c,hc,hl⟩ := lowest w hw
  have pos := List.count_pos_iff.mpr hc
  have len := keep_len c w
  have lt : (keep c w).length < w.length := by omega
  obtain ⟨l,b,sl,sb,pl,bl,e,he⟩ := encode (keep c w)
  let a := w.count c
  have eq : w.length = a+l.sum := by unfold a;omega
  have _ : NeZero (a+l.sum) := ⟨by unfold a;omega⟩
  let f := (parts c eq rfl).trans (Equiv.prodCongr e (Equiv.refl _))
  let t := if c.2 then a::b else b
  refine ⟨a::l,t,eq.symm,?_,?_,?_,f,?_⟩
  · rw [neg_keep c w,← sb]
    cases h : c.2 <;> simp [t,h,a]
  · simpa [a] using And.intro pos pl
  · intro j hj
    unfold t at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl|u
      · simp
      · exact List.mem_cons_of_mem _ (bl j u)
    · exact List.mem_cons_of_mem _ (bl j hj)
  · intro v
    let y : Bag (keep c w) := ⟨keep c v.val, keep_perm v.property⟩
    change (inv v.val : ℤ) = (Super.inv l (e y) + Super.wt (mask c eq rfl v)) + Super.off t
    have lowv : low c v.val := fun z hz => hl z (v.property.mem_iff.mp hz)
    have h := he y
    change (inv (keep c v.val) : ℤ) = _ at h
    rw [inv_keep c v.val lowv,h,wt_mask,v.property.count_eq]
    cases hc2 : c.2 <;> simp [t,hc2,Super.off,a] <;> ring
termination_by w.length

instance bagFin (w : List Letter) : Fintype (Bag w) :=
  Fintype.ofFinset (words w) (fun _ => mem_words)

def hit (n : ℕ) (r : ℤ) (i : ℕ) : ℤ := if (i : ZMod n) = (r : ZMod n) then 1 else 0
abbrev Slice (w : List Letter) (n : ℕ) (r : ℤ) :=
  {v : Bag w // (inv v.val : ZMod n) = (r : ZMod n)}

theorem sum_hit (w : List Letter) (n : ℕ) (r : ℤ) :
    ∑ v ∈ words w, hit n r (maj v) = (Fintype.card (Slice w n r) : ℤ) := by
  rw [transform w (hit n r),sum_subtype (F:=bagFin w) (p:=fun v : List Letter => v.Perm w) (words w) (fun _ => mem_words)]
  simp [hit,Slice,Fintype.card_subtype]

theorem bag_equal (w : List Letter) (n : ℕ) (len : w.length = n) (pn : 0 < n)
    (r s : ℤ) (ke : Super.key (n.gcd (neg w)) (neg w) r = Super.key (n.gcd (neg w)) (neg w) s) :
    ∑ v ∈ words w, hit n r (maj v) = ∑ v ∈ words w, hit n s (maj v) := by
  rw [sum_hit,sum_hit]
  obtain ⟨l,b,sl,sb,pos,sub,e,he⟩ := encode w
  have eq := sl.trans len
  rw [← eq] at pn ke ⊢
  rw [← sb] at ke
  have d := Nat.dvd_gcd (Super.sum_dvd l (fun _ => Super.common_dvd l))
    (Super.sum_dvd b (fun a h => Super.common_dvd l (sub a h)))
  obtain ⟨f⟩ := Super.transfer l b b r s _ pn pos (Nat.gcd_pos_of_pos_left _ pn)
    (Nat.gcd_dvd_left _ _) d sub sub ke
  let toCode (u : ℤ) : Slice w l.sum u ≃ Super.fibre l (Super.off b) u := by
    refine Equiv.subtypeEquiv e ?_
    intro v
    rw [← he,Int.cast_natCast]
  rw [Fintype.card_congr (((toCode r).trans f).trans (toCode s).symm)]
end
end Foata

open Finset Foata
namespace Walks
noncomputable section
abbrev Level := ℕ → ℤ
def inc (z : Level) (i : ℕ) : Level := fun a => z a + if a=i then 1 else 0
def sw (i : ℕ) (z : Level) : Level := fun a => z (Equiv.swap i (i+1) a)
theorem sw_inc (z : Level) (i a : ℕ) :
    sw i (inc z a) = inc (sw i z) (Equiv.swap i (i+1) a) := by
  funext k
  simp [sw,inc,Equiv.swap_apply_eq_iff]
theorem comm (z : Level) (i j : ℕ) : inc (inc z i) j = inc (inc z j) i := by
  funext k;unfold inc; omega

variable {P : Type} (h : ℕ) (step : P → Bool → Bool → P) (W : Level → P → ℤ)
def go : ℕ → Level → ℕ → P → ℤ
  | 0,z,_,p => W z p
  | k+1,z,a,p => ∑ b : Bool, ∑ j ∈ range h,
    go k (inc z j) j (step p (decide (a<j)) b)

def Anti (i : ℕ) := ∀ z p, W z p + W (sw i z) p = 0

theorem splitTwo {i : ℕ} (hi : i+1 < h) (f : ℕ → ℤ) :
    ∑ j ∈ range h, f j = f i + f (i+1) + ∑ j ∈ ((range h).erase i).erase (i+1), f j := by
  have a : i ∈ range h := mem_range.mpr (by omega)
  have b : i+1 ∈ (range h).erase i := mem_erase.mpr ⟨by omega,mem_range.mpr hi⟩
  have e := add_sum_erase _ f a
  have g := add_sum_erase _ f b
  omega

theorem symmetry (k i : ℕ) (hi : i+1 < h) (hw : Anti W i) :
    (∀ z a p, a ≠ i → go h step W k z a p + go h step W k (sw i z) a p = 0) ∧
    (∀ z p, go h step W k (inc z i) i p - go h step W k (inc z i) (i+1) p +
      (go h step W k (inc (sw i z) i) i p - go h step W k (inc (sw i z) i) (i+1) p) = 0) := by
  induction k with
  | zero => exact ⟨fun z _ p _ => hw z p, fun _ _ => by simp [go]⟩
  | succ k ih =>
    constructor
    · intro z a p ha
      rw [go,go,← sum_add_distrib]
      apply sum_eq_zero
      intro b _
      rw [← sum_add_distrib,splitTwo h hi]
      have tail : ∀ j ∈ ((range h).erase i).erase (i+1), ∀ q,
          go h step W k (inc z j) j q + go h step W k (inc (sw i z) j) j q = 0 := by
        intro j hj q
        have u := (mem_erase.mp hj).1
        have v := (mem_erase.mp (mem_erase.mp hj).2).1
        simpa only [sw_inc,Equiv.swap_apply_of_ne_of_ne v u] using ih.1 (inc z j) j q v
      rw [sum_eq_zero (fun j hj => tail j hj _)]
      have e : decide (a < i+1) = decide (a < i) := by simp; omega
      rw [e]
      let q := step p (decide (a < i)) b
      have l := ih.1 (inc z i) (i+1) q (by omega)
      have r := ih.1 (inc z (i+1)) (i+1) q (by omega)
      simp only [sw_inc,Equiv.swap_apply_left,Equiv.swap_apply_right] at l r
      have u := ih.2 z q
      unfold q at *
      omega
    · intro z p
      simp only [go,← sum_sub_distrib,← sum_add_distrib]
      apply sum_eq_zero
      intro b _
      rw [sum_eq_single (i+1)]
      · have d (q : P) := ih.1 (inc (inc z i) (i+1)) (i+1) q (by omega)
        simp only [sw_inc,Equiv.swap_apply_left,Equiv.swap_apply_right,
          comm (sw i z) (i+1) i] at d
        have f := d (step p (decide (i < i+1)) b)
        have g := d (step p (decide (i+1 < i+1)) b)
        omega
      · intro j _ hj
        have eq : decide (i < j) = decide (i+1 < j) := by simp;omega
        rw [eq];ring
      · simp [hi]

def init : Level := fun i => -(i : ℤ)
def lev : List Letter → Level
  | [] => init
  | x::w => inc (lev w) x.1
def top : List Letter → ℕ
  | [] => 0
  | x::_ => x.1
def ok (h : ℕ) (z : Level) := ∀ i, i+1 < h → z (i+1) < z i
def ballot (h : ℕ) : List Letter → Prop
  | [] => True
  | x::w => ballot h w ∧ ok h (lev (x::w))
theorem safe (w : List Letter) (b : ballot h w) : ok h (lev w) := by
  cases w with
  | nil => intro i _;simp [lev,init]
  | cons => exact b.2
theorem wall {z : Level} {a : ℕ} (u : ok h z) (v : ¬ ok h (inc z a)) :
    ∃ i, i+1 < h ∧ a ≠ i ∧ sw i (inc z a) = inc z a := by
  unfold ok at v
  push Not at v
  obtain ⟨i,hi,he⟩ := v
  have t := u i hi
  have e : a=i+1 := by
    by_contra hh
    simp [inc,Ne.symm hh] at he
    split at he <;> omega
  subst a
  refine ⟨i,hi,by omega,?_⟩
  have eq : inc z (i+1) (i+1) = inc z (i+1) i := by
    simp [inc] at he ⊢;omega
  funext k
  by_cases a : k=i
  · subst k;simp [sw,eq]
  by_cases b : k=i+1
  · subst k;simp [sw,eq]
  simp [sw,Equiv.swap_apply_of_ne_of_ne a b]

def pool (h : ℕ) : ℕ → Finset (List Letter)
  | 0 => {[]}
  | k+1 => (univ ×ˢ (range h ×ˢ pool h k)).image
      (fun p : Bool × ℕ × List Letter => p.2.2 ++ [(p.2.1,p.1)])
theorem pool_mem {h n : ℕ} {w : List Letter} :
    w ∈ pool h n ↔ w.length = n ∧ ∀ x ∈ w, x.1 < h := by
  induction n generalizing w with
  | zero => simp [pool];rintro rfl;simp
  | succ n ih =>
    induction w using List.reverseRecOn with
    | nil => simp [pool]
    | append_singleton w x _ =>
      rcases x with ⟨i,b⟩
      have e : (∀ x ∈ w ++ [(i,b)],x.1 < h) ↔ (∀ x ∈ w,x.1 < h) ∧ i<h := by
        constructor
        · intro H;exact ⟨fun x hx => H x (List.mem_append_left _ hx),H (i,b) (by simp)⟩
        · rintro ⟨H,hi⟩ x hx
          rcases List.mem_append.mp hx with g|g
          · exact H x g
          · rw [List.mem_singleton.mp g];exact hi
      rw [e]
      simp [pool,ih];tauto
theorem pool_step (k : ℕ) (g : List Letter → ℤ) :
    ∑ w ∈ pool h (k+1), g w = ∑ b : Bool, ∑ i ∈ range h, ∑ w ∈ pool h k, g (w ++ [(i,b)]) := by
  have inj : Function.Injective (fun p : Bool × ℕ × List Letter => p.2.2 ++ [(p.2.1,p.1)]) := by
    rintro ⟨b,i,w⟩ ⟨c,j,v⟩ e
    have := congrArg List.reverse e
    simp at this
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := this
    rfl
  rw [pool,sum_image inj.injOn];simp only [sum_product]

structure Data where
  len : ℕ
  sign : Bool
  num : ℕ
  index : ℕ

def info (w : List Letter) : Data := ⟨w.length, (w.headD (0,false)).2, neg w, maj w⟩
def update (p : Data) (d b : Bool) : Data :=
  ⟨p.len+1,b,bit b+p.num,p.index + p.len * bit (Super.sdes d p.sign b)⟩
theorem info_cons (w : List Letter) (i : ℕ) (b : Bool) :
    info ((i,b)::w) = update (info w) (decide (top w < i)) b := by
  cases w with
  | nil => simp [info,maj,edge,update]
  | cons x w =>
    rcases x with ⟨j,_|_⟩ <;> cases b <;>
      simp [info,maj,edge,top,update,high,Super.sdes,ge_iff_le] <;> first | rfl | (by_cases e : j < i <;> simp [e,show i ≤ j ↔ ¬ (j < i) by omega])

open scoped Classical
theorem all_paths (W : Level → Data → ℤ) (k : ℕ) (u : List Letter) :
    ∑ w ∈ pool h k, W (lev (w ++ u)) (info (w ++ u)) =
    go h update W k (lev u) (top u) (info u) := by
  induction k generalizing u with
  | zero => simp [pool,go]
  | succ k ih =>
    rw [pool_step,go]
    simp only [List.append_assoc,List.singleton_append,ih,lev,top,info_cons]
theorem good_paths (W : Level → Data → ℤ) (ha : ∀ i, i+1<h → Anti W i)
    (k : ℕ) (u : List Letter) (hu : ballot h u) :
    ∑ w ∈ pool h k, (if ballot h (w ++ u) then W (lev (w ++ u)) (info (w ++ u)) else 0) =
    go h update W k (lev u) (top u) (info u) := by
  induction k generalizing u with
  | zero => simp [pool,go,hu]
  | succ k ih =>
    rw [pool_step,go]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    simp only [List.append_assoc,List.singleton_append]
    by_cases v : ok h (inc (lev u) a)
    · rw [ih ((a,b)::u) ⟨hu,v⟩,lev,top,info_cons]
    · obtain ⟨i,hi,ne,eq⟩ := wall h (safe h u hu) v
      have e := (symmetry h update W k i hi (ha i hi)).1 (inc (lev u) a) a
        (update (info u) (decide (top u < a)) b) ne
      rw [eq] at e
      have fail (w : List Letter) : ¬ ballot h (w ++ (a,b)::u) := by
        induction w with
        | nil => exact fun g => v g.2
        | cons _ _ ih => exact fun g => ih g.1
      rw [sum_eq_zero (fun w _ => if_neg (fail w))]
      omega

theorem reflection (W : Level → Data → ℤ) (ha : ∀ i, i+1<h → Anti W i) (n : ℕ) :
    ∑ w ∈ pool h n, (if ballot h w then W (lev w) (info w) else 0) =
    ∑ w ∈ pool h n, W (lev w) (info w) := by
  simpa using (good_paths h W ha n [] trivial).trans (all_paths h W n []).symm

def agrees (z : Level) (t : Fin h → ℤ) := ∀ j : Fin h, z j = t j
def alt (t : Fin h → ℤ) (z : Level) : ℤ := ∑ e : Equiv.Perm (Fin h),
  if (∀ j : Fin h, z j = t (e j)) then (Equiv.Perm.sign e : ℤ) else 0
theorem alt_sw (t : Fin h → ℤ) (i : ℕ) (hi : i+1<h) (z : Level) :
    alt h t (sw i z) = -alt h t z := by
  let a : Fin h := ⟨i,by omega⟩
  let b : Fin h := ⟨i+1,hi⟩
  have ne : a ≠ b := by simp [a,b]
  let p := Equiv.swap a b
  have val (j : Fin h) : sw i z j = z (p j) := by
    by_cases e : j=a
    · subst j;simp [sw,p,a,b]
    by_cases f : j=b
    · subst j;simp [sw,p,a,b]
    have u : j.val ≠ i := fun x => e (Fin.ext x)
    have v : j.val ≠ i+1 := fun x => f (Fin.ext x)
    simp [sw,p,Equiv.swap_apply_of_ne_of_ne u v,Equiv.swap_apply_of_ne_of_ne e f]
  unfold alt
  rw [← Equiv.sum_comp (Equiv.mulRight p),← sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have eq : (∀ j : Fin h, sw i z j = t (e (p j))) ↔ (∀ j : Fin h, z j = t (e j)) := by
    simp only [val]
    exact (p.surjective.forall (p:=fun j => z j.val = t (e j))).symm
  simp only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,eq,map_mul]
  simp [p,Equiv.Perm.sign_swap ne];split <;> simp

theorem ordered {z : Level} (g : ok h z) : StrictAnti (fun i : Fin h => z i) := by
  intro i j hij
  change z j.val < z i.val
  have lt : i.val < j.val := hij
  have f : ∀ a, i.val < a → a < h → z a < z i.val := by
    intro a
    induction a with
    | zero => omega
    | succ a ih =>
      intro e ha
      have l := g a ha
      by_cases v : i.val=a
      · rwa [v]
      · exact lt_trans l (ih (by omega) (by omega))
  exact f _ lt j.isLt

theorem alt_ok (t : Fin h → ℤ) (ht : StrictAnti t) {z : Level} (g : ok h z) :
    alt h t z = if agrees h z t then 1 else 0 := by
  unfold alt
  rw [sum_eq_single 1]
  · by_cases he : agrees h z t
    · unfold agrees at *;simp [he]
    · unfold agrees at *;simp [he]
  · intro e _ ne
    apply if_neg
    intro ee
    have mono : StrictMono e := by
      intro i j l
      exact ht.lt_iff_gt.mp (by rw [← ee,← ee]; exact ordered h g l)
    have ge (f : Equiv.Perm (Fin h)) (m : StrictMono f) (j : Fin h) : j ≤ f j := by
      cases h with
      | zero => exact Fin.elim0 j
      | succ h =>
       induction j using Fin.induction with
       | zero => exact Fin.zero_le _
       | succ i ih => exact (show (i.castSucc : Fin (h+1)) < f i.succ from
          lt_of_le_of_lt ih (m (Fin.castSucc_lt_succ)))
    apply ne
    apply Equiv.ext
    intro j
    apply le_antisymm _ (ge e mono j)
    have inv : StrictMono e.symm := by
      intro a b l
      exact mono.lt_iff_lt.mp (by simpa)
    simpa using ge e.symm inv (e j)
  · simp

theorem lev_count (w : List Letter) (i : ℕ) :
    lev w i = ((w.map Prod.fst).count i : ℤ) - i := by
  induction w with
  | nil => simp [lev,init]
  | cons x w ih =>
    rw [lev,inc,ih]
    by_cases e : i=x.1
    · simp [e];omega
    · simp [e,Ne.symm e]
theorem lev_perm {w v : List Letter} (hv : v.Perm w) : lev v = lev w := by
  funext i;rw [lev_count,lev_count,(hv.map _).count_eq]
theorem neg_perm {w v : List Letter} (hv : v.Perm w) : neg v = neg w := hv.countP_eq _
theorem group (n : ℕ) (g : List Letter → ℤ) (H : ∀ w ∈ pool h n, ∑ v ∈ words w, g v = 0) :
    ∑ w ∈ pool h n, g w = 0 := by
  let S := (pool h n).image words
  rw [← sum_fiberwise_of_maps_to (t:=S) (g:=words) (fun w hw => mem_image_of_mem _ hw)]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hC
  have eq : {v ∈ pool h n | words v = words w} = words w := by
    ext v
    rw [mem_filter]
    constructor
    · rintro ⟨_,e⟩
      rw [← e];exact mem_words.mpr (List.Perm.refl _)
    · intro hv
      have p := mem_words.mp hv
      obtain ⟨len,bd⟩ := pool_mem.mp hw
      refine ⟨pool_mem.mpr ⟨p.length_eq.trans len,fun x hx => bd x (p.mem_iff.mp hx)⟩,?_⟩
      ext t
      simp only [mem_words]
      exact ⟨fun a => a.trans p,fun a => a.trans p.symm⟩
  rw [eq];exact H w hw

def weight (n m : ℕ) (r : ℤ) (p : Data) : ℤ := if p.num=m then hit n r p.index else 0
def count (n : ℕ) (t : Fin h → ℤ) (m : ℕ) (r : ℤ) :=
  ∑ w ∈ pool h n, if ballot h w ∧ agrees h (lev w) t then weight n m r (info w) else 0

theorem alternating (n : ℕ) (t : Fin h → ℤ) (ht : StrictAnti t) (m : ℕ) (r : ℤ) :
    count h n t m r = ∑ w ∈ pool h n, alt h t (lev w) * weight n m r (info w) := by
  let W := fun z p => alt h t z * weight n m r p
  have a : ∀ i, i+1<h → Anti W i := by
    intro i hi z p
    simp [W,alt_sw h t i hi]
  refine Eq.trans ?_ (reflection h W a n)
  unfold count
  apply sum_congr rfl
  intro w _
  by_cases b : ballot h w
  · simp [W,b,alt_ok h t ht (safe h w b),ite_mul]
  · simp [b]

theorem same (n : ℕ) (pn : 0 < n) (t : Fin h → ℤ) (ht : StrictAnti t) (m : ℕ) (r s : ℤ)
    (key : Super.key (n.gcd m) m r = Super.key (n.gcd m) m s) :
    count h n t m r = count h n t m s := by
  rw [alternating h n t ht,alternating h n t ht,← sub_eq_zero,← sum_sub_distrib]
  apply group
  intro w hw
  have f (v : List Letter) (hv : v ∈ words w) := mem_words.mp hv
  by_cases e : neg w = m
  · subst m
    have d := bag_equal w n (pool_mem.mp hw).1 pn r s key
    rw [← sub_eq_zero,← sum_sub_distrib] at d
    refine Eq.trans ?_ ((congrArg (alt h t (lev w) * ·) d).trans (mul_zero _))
    rw [mul_sum]
    exact sum_congr rfl fun v hv => by
      simp only [lev_perm (f v hv),weight,info,neg_perm (f v hv),if_true,mul_sub]
  · exact sum_eq_zero fun v hv => by simp [weight,info,neg_perm (f v hv),e]

def flip (w : List Letter) := w.map fun x => (x.1,!x.2)
@[simp] theorem flip_twice (w : List Letter) : flip (flip w) = w := by simp [flip,Function.comp_def]
@[simp] theorem flip_len (w : List Letter) : (flip w).length = w.length := by simp [flip]
@[simp] theorem flip_lev (w : List Letter) : lev (flip w) = lev w := by
  funext i;rw [lev_count,lev_count];simp [flip,Function.comp_def]
@[simp] theorem flip_ballot (w : List Letter) : ballot h (flip w) ↔ ballot h w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [show flip (x::w) = (x.1,!x.2)::flip w from rfl,ballot,ih,ballot,lev,lev,flip_lev]
theorem flip_neg (w : List Letter) : neg (flip w) + neg w = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change neg ((x.1,!x.2)::flip w) + _ = _
    cases e : x.2 <;> simp [e,bit] <;> omega
theorem flip_index (w : List Letter) : (maj (flip w) : ℤ) + maj w = Super.tri w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : edge (x.1,!x.2) (flip w) + edge x w = w.length := by
      cases w with
      | nil => rfl
      | cons y w =>
        rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> by_cases b : j < i <;>
          simp [edge,flip,high,bit,b,show i ≤ j ↔ ¬ (j < i) by omega]
    change (maj ((x.1,!x.2)::flip w) : ℤ) + _ = _
    simp only [maj,List.length_cons,Super.tri_add,show Super.tri 1 = 0 by rfl,Nat.cast_one,mul_one];omega 
theorem flip_count (n : ℕ) (t : Fin h → ℤ) (m : ℕ) (hm : m ≤ n) (r : ℤ) :
    count h n t (n-m) r = count h n t m (Super.tri n-r) := by
  have inv : Function.Involutive flip := flip_twice
  have eq : (pool h n).image flip = pool h n := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ inv.injective])
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨e,b⟩ := pool_mem.mp hu
    refine pool_mem.mpr ⟨by simpa using e,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact b y hy
  unfold count
  conv => lhs;rw [← eq,sum_image inv.injective.injOn]
  refine sum_congr rfl fun w hw => ?_
  have len := (pool_mem.mp hw).1
  have num : neg (flip w) = n-m ↔ neg w = m := by have := flip_neg w;omega
  have z : ((maj (flip w)) : ZMod n) = ↑(Super.tri n) - (maj w : ZMod n) := by
    rw [eq_sub_iff_add_eq,← Int.cast_natCast,← Int.cast_natCast (maj w),← Int.cast_add,flip_index,len]
  have eq' : (maj (flip w) : ZMod n) = ↑r ↔ (maj w : ZMod n) = ↑(Super.tri n-r) := by
    rw [z,Int.cast_sub,sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm]
    exact eq_comm
  simp only [flip_ballot,flip_lev,weight,info,num,hit,eq'];rfl

theorem key_cast {n d : ℕ} [NeZero n] (hd : d ∣ n) (m : ℕ) (r : ℤ) :
    Super.key d m r = d.gcd ((↑(r - Super.tri m) : ZMod n).val) := by
  let x := r - Super.tri m
  have e : (x : ZMod d) = (((x : ZMod n).val : ℕ) : ZMod d) := by
    rw [← ZMod.cast_natCast hd, ZMod.natCast_zmod_val,ZMod.cast_intCast hd]
  unfold Super.key
  change (x : ZMod d).val.gcd d = _
  rw [e,ZMod.val_natCast,← Nat.gcd_rec]
theorem key_neg {d : ℕ} [NeZero d] (u : ZMod d) : (-u).val.gcd d = u.val.gcd d := by
  by_cases hu : u=0
  · simp [hu]
  have _ : NeZero u := ⟨hu⟩
  rw [ZMod.val_neg_of_ne_zero]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_sub_iff_right u.val_lt.le (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
theorem key_flip {n m : ℕ} [NeZero n] (hm : m ≤ n) (s : ℤ) :
    Super.key (n.gcd m) m (Super.tri n-s) = Super.key (n.gcd m) (n-m) s := by
  let d := n.gcd m
  have _ : NeZero d := ⟨(Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne'⟩
  have tr := Super.tri_add m (n-m)
  rw [Nat.add_sub_of_le hm] at tr
  have e : (↑(Super.tri n-s-Super.tri m) : ZMod d) = - ↑(s-Super.tri (n-m)) := by
    have q : (m : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
    rw [tr];push_cast;rw [q];ring
  unfold Super.key
  rw [e,key_neg]

theorem sufficient {n m j : ℕ} [NeZero n] (hm : m ≤ n) (hj : j=m ∨ j=n-m)
    (r s : ℤ) (key : Super.key (n.gcd m) m r = Super.key (n.gcd m) j s)
    (t : Fin h → ℤ) (ht : StrictAnti t) : count h n t m r = count h n t j s := by
  rcases hj with rfl|rfl
  · exact same h n (NeZero.pos n) t ht _ _ _ key
  · rw [flip_count h n t m hm]
    apply same h n (NeZero.pos n) t ht
    rwa [key_flip hm]
end
end Walks

open Finset Foata Circular
namespace Two
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n]
def digits (s : Finset (ZMod n)) : Word n 2 := fun i => if i ∈ s then 1 else 0
def ones (v : Word n 2) : Finset (ZMod n) := univ.filter fun i => v i = 1
theorem recover (v : Word n 2) : digits (ones v) = v := by
  funext i
  simp [digits,ones]
  generalize v i = x
  fin_cases x <;> decide
theorem back (s : Finset (ZMod n)) : ones (digits s) = s := by
  ext i; simp [digits,ones]
theorem mass_digits (s : Finset (ZMod n)) : mass (digits s) = #s := by
  have e (i : ZMod n) : (digits s i).val = if i ∈ s then 1 else 0 := by
    unfold digits;split <;> rfl
  simp [mass,e]
theorem moment_digits (s : Finset (ZMod n)) : moment (digits s) = ∑ i ∈ s, i := by
  have e (i : ZMod n) : i * ((digits s i).val : ZMod n) = if i ∈ s then i else 0 := by
    unfold digits;split <;> simp
  simp only [moment,e,← sum_filter,filter_mem_eq_inter,univ_inter]
theorem wt_cast {a : ℕ} (x : Super.Mask n a) :
    (↑(Super.wt x) : ZMod n) = moment (digits x.val) - ↑(Super.tri a) := by
  simp [Super.wt,moment_digits]

def pair (c d : Letter) (n a : ℕ) := List.replicate a c ++ List.replicate (n-a) d
theorem pair_perm {c d : Letter} (ne : c ≠ d) {a n : ℕ} (le : a ≤ n) (w : List Letter) :
    w.Perm (pair c d n a) ↔ w.length = n ∧ w.count c = a ∧ ∀ x ∈ w, x=c ∨ x=d := by
  have no : (List.replicate (n-a) d).count c = 0 := List.count_eq_zero_of_not_mem (by simp [List.mem_replicate,ne])
  constructor
  · intro p
    have q := p.count_eq c
    have l := p.length_eq
    simp [pair,no] at q l
    refine ⟨by omega,q,fun x hx => ?_⟩
    have := p.mem_iff.mp hx
    simp [pair,List.mem_replicate] at this
    tauto
  · rintro ⟨len,ct,uni⟩
    have k : keep c w = List.replicate (n-a) d := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by have := keep_len c w;omega,?_⟩
      intro x hx
      obtain ⟨hh,hc⟩ := List.mem_filter.mp hx
      exact (uni x hh).resolve_left (by simpa using hc)
    apply rebuild (c:=c)
    · rw [k]
      simp [keep,pair,Ne.symm ne]
    · simp [ct,pair,no]

theorem inv_rep (d : Letter) (m : ℕ) :
    (Foata.inv (List.replicate m d) : ℤ) = if d.2 then Super.tri m else 0 := by
  induction m with
  | zero => cases e : d.2 <;> rfl
  | succ m ih =>
    have l : low d (List.replicate m d) := by simp [low,List.mem_replicate]
    have e := step_low d _ l
    rw [List.replicate_succ,inv_cons,Nat.cast_add,ih,Super.tri_add]
    cases a : d.2 <;> simp [a,show Super.tri 1 = 0 by rfl] at e ⊢ <;> omega

theorem pair_formula {c d : Letter} (ne : c ≠ d) (cp : c.2 = false)
    (lo : high c d = false) (hi : high d c = true)
    {a : ℕ} (le : a ≤ n) (r : ℤ) :
    ∑ w ∈ words (pair c d n a), hit n r (maj w) =
    (Young.row a ((↑(r - if d.2 then Super.tri (n-a) else 0) : ZMod n)) : ℤ) := by
  let w := pair c d n a
  have fact := (pair_perm ne le w).mp (List.Perm.refl _)
  have ke : keep c w = List.replicate (n-a) d := by
    simp [keep,w,pair,Ne.symm ne]
  have un (v : Bag w) : keep c v.val = List.replicate (n-a) d := by
    have e := keep_perm (c:=c) v.property
    rw [ke] at e
    exact List.perm_replicate.mp e
  have lw (v : Bag w) : low c v.val := by
    intro x hx ex
    rw [(fact.2.2 x (v.property.mem_iff.mp hx)).resolve_left ex]
    exact ⟨lo,hi⟩
  let M := mask c fact.1 fact.2.1
  let D := fun v : Bag w => digits (M v).val
  have ma (v : Bag w) : mass (D v) = a := (mass_digits _).trans (M v).property
  have test (v : Bag w) :
      (Foata.inv v.val : ZMod n) = ↑r ↔
      moment (D v) = ↑(r - if d.2 then Super.tri (n-a) else 0) + ↑(a.choose 2) := by
    have e : (Foata.inv v.val : ℤ) =
        (if d.2 then Super.tri (n-a) else 0) + Super.wt (M v) := by
      rw [inv_keep c v.val (lw v),cp,un,inv_rep,v.property.count_eq,fact.2.1]
      unfold M;rw [wt_mask];simp
    rw [← Int.cast_natCast,e,Int.cast_add,wt_cast,Int.cast_sub,show Super.tri a = (a.choose 2 : ℤ) by rfl,Int.cast_natCast]
    unfold D
    rw [← sub_eq_zero,← sub_eq_zero (a:=moment _)]
    ring_nf
  rw [transform, sum_subtype (F:=bagFin w) (words w) (fun _ => mem_words)]
  unfold hit Young.row restricted
  rw [sum_boole]
  congr 1
  apply card_bij (fun v _ => D v)
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,ma v,(test v).mp (mem_filter.mp hv).2⟩
  · intro u _ v _ e
    apply (parts c fact.1 fact.2.1).injective
    refine Prod.ext (Subtype.ext ((un u).trans (un v).symm)) (Subtype.ext ?_)
    change (M u).val = (M v).val
    rw [← back (M u).val,← back (M v).val];exact congrArg ones e
  · intro v hv
    obtain ⟨_,me,mo⟩ := mem_filter.mp hv
    let x : Super.Mask n a := ⟨ones v,by rw [← mass_digits,recover,me]⟩
    obtain ⟨u,hu⟩ := (parts c fact.1 fact.2.1).surjective (⟨keep c w,List.Perm.refl _⟩,x)
    have h : M u = x := congrArg Prod.snd hu
    have e : D u = v := by unfold D;rw [h];exact recover v
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,(test u).mpr (by rw [e];exact mo)⟩,e⟩

open Walks
def plus : Letter := (0,false)
def minus : Letter := (0,true)
def bot : Letter := (1,false)

theorem one_shape (w : List Letter) (hw : ∀ x ∈ w, x.1 < 1) :
    ballot 1 w ∧ lev w 0 = w.length ∧ w.count plus + neg w = w.length := by
  induction w with
  | nil => simp [ballot,lev,init,neg]
  | cons x w ih =>
    obtain ⟨hb,hl,hc⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have z := hw x (by simp)
    rcases x with ⟨i,b⟩
    change i < 1 at z
    have e : i = 0 := by omega
    subst i
    refine ⟨⟨hb,fun j hj => by omega⟩,by simp [lev,inc,hl],?_⟩
    cases b <;> simp [plus,bit] at hc ⊢ <;> omega
theorem line_formula {m : ℕ} (hm : m ≤ n) (r : ℤ) :
    count 1 n (fun _ => n) m r = (Young.row m (↑(r - Super.tri m) : ZMod n) : ℤ) := by
  have P := pair_formula (c:=plus) (d:=minus) (by decide) rfl rfl rfl
    (Nat.sub_le n m) r
  simp only [show minus.2 = true by rfl,if_true,Nat.sub_sub_self hm,Young.row_swap hm] at P
  refine Eq.trans ?_ P
  have eq : {w ∈ pool 1 n | neg w = m} = words (pair plus minus n (n-m)) := by
    ext w
    rw [mem_filter,pool_mem,mem_words,pair_perm (by decide) (Nat.sub_le n m)]
    have uv : (∀ x ∈ w,x.1 < 1) ↔ (∀ x ∈ w,x=plus ∨ x=minus) := by
      apply forall_congr';rintro ⟨i,_|_⟩ <;> simp [plus,minus]
    constructor
    · rintro ⟨⟨len,hw⟩,ne⟩
      exact ⟨len,by have := (one_shape w hw).2.2;omega,uv.mp hw⟩
    · rintro ⟨len,ct,hw⟩
      exact ⟨⟨len,uv.mpr hw⟩,by have := (one_shape w (uv.mpr hw)).2.2;omega⟩
  rw [← eq,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨len,b⟩ := pool_mem.mp hw
  obtain ⟨hb,hl,_⟩ := one_shape w b
  have u : agrees 1 (lev w) (fun _ => n) := by
    intro i;fin_cases i;simpa [len] using hl
  simp [hb,u,weight,info]

theorem line_iff {m j : ℕ} (pm : 0 < m) (mn : m < n) (hj : j=m ∨ j=n-m) (r s : ℤ) :
    count 1 n (fun _ => n) m r = count 1 n (fun _ => n) j s ↔
      Super.key (n.gcd m) m r = Super.key (n.gcd m) j s := by
  have jn : j ≤ n := by omega
  rw [line_formula mn.le,line_formula jn,key_cast (Nat.gcd_dvd_left _ _),
    key_cast (Nat.gcd_dvd_left _ _)]
  exact (Int.natCast_inj).trans (Young.row_iff pm mn hj _ _)
theorem two_shape (w : List Letter) (hw : ∀ x ∈ w, x.1 < 2) (z : neg w = 0) :
    (∀ x ∈ w, x=bot ∨ x=plus) ∧ lev w 0 = w.count plus ∧
    lev w 1 = (w.count bot : ℤ) - 1 ∧ w.count plus + w.count bot = w.length := by
  induction w with
  | nil => simp [lev,init]
  | cons x w ih =>
    rw [neg_cons] at z
    obtain ⟨hb,hl,hc,ct⟩ := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (by omega)
    have z' := hw x (by simp)
    have a : x=bot ∨ x=plus := by
      rcases x with ⟨i,_|_⟩ <;> simp [bot,plus,bit] at z' z ⊢; omega
    refine ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl|e;exact a;exact hb y e,?_⟩
    rcases a with rfl|rfl <;> simp [lev,inc,hl,hc,bot,plus] at * <;> omega

theorem positive_sum (a : ℕ) (ha : a ≤ n) (r : ℤ)
    (test : Level → Prop) [DecidablePred test]
    (crit : ∀ w ∈ pool 2 n, neg w=0 → (test (lev w) ↔ w.count bot=a)) :
    ∑ w ∈ pool 2 n, (if test (lev w) then weight n 0 r (info w) else 0) =
      (Young.row a (↑r : ZMod n) : ℤ) := by
  have P := pair_formula (c:=bot) (d:=plus) (by decide) rfl rfl rfl ha r
  have eq : {w ∈ pool 2 n | test (lev w) ∧ neg w=0} = words (pair bot plus n a) := by
    ext w
    rw [mem_filter,mem_words,pair_perm (by decide) ha]
    constructor
    · rintro ⟨hw,h,z⟩
      exact ⟨(pool_mem.mp hw).1,(crit w hw z).mp h,(two_shape w (pool_mem.mp hw).2 z).1⟩
    · rintro ⟨len,ct,all⟩
      have hw : w ∈ pool 2 n := pool_mem.mpr ⟨len,by
        intro x hx;rcases all x hx with rfl|rfl <;> decide⟩
      have z : neg w = 0 := by
        unfold neg
        rw [List.countP_eq_zero]
        intro x hx
        rcases all x hx with rfl|rfl <;> decide
      exact ⟨hw,(crit w hw z).mpr ct,z⟩
  have pp : plus.2 = false := rfl
  simp only [pp,Bool.false_eq_true,if_false,sub_zero] at P
  rw [← eq,sum_filter] at P
  refine Eq.trans ?_ P
  refine sum_congr rfl fun w _ => ?_
  simp only [weight,info,ite_and];rfl

theorem diff (a : ℕ) (ha : a < n) (r : ℤ) :
    ∑ w ∈ pool 2 n, (if ballot 2 w then
        ((if lev w 1 = a then weight n 0 r (info w) else 0) -
         (if lev w 0 = a then weight n 0 r (info w) else 0)) else 0) =
      (Young.row (a+1) (↑r : ZMod n) : ℤ) - Young.row a (↑r : ZMod n) := by
  let W := fun (z : Level) (p : Data) =>
    (if z 1 = a then weight n 0 r p else 0) - (if z 0 = a then weight n 0 r p else 0)
  have anti : ∀ i, i+1<2 → Anti W i := by
    intro i hi z p
    have e : i=0 := by omega
    subst i
    simp [W,sw]
  refine Eq.trans (reflection 2 W anti n) ?_
  have h1 := positive_sum (n:=n) (a+1) ha r (fun z => z 1 = a) (by
    intro w hw hz
    have e := (two_shape w (pool_mem.mp hw).2 hz).2.2.1
    omega)
  have h0 := positive_sum (n:=n) (n-a) (Nat.sub_le _ _) r (fun z => z 0 = a) (by
    intro w hw hz
    obtain ⟨_,l,_,s⟩ := two_shape w (pool_mem.mp hw).2 hz
    have len := (pool_mem.mp hw).1
    omega)
  rw [Young.row_swap ha.le] at h0
  unfold W
  rw [sum_sub_distrib]
  exact congrArg₂ (· - ·) h1 h0

def profile (h n m : ℕ) (r : ℤ) (j : ℕ) (s : ℤ) :=
  ∀ t : Fin h → ℤ, StrictAnti t → count h n t m r = count h n t j s

omit [NeZero n] in
theorem weighted (r s : ℤ) (H : profile 2 n 0 r 0 s) (f : (Fin 2 → ℤ) → ℤ) :
    ∑ w ∈ pool 2 n, (if ballot 2 w then f (fun j => lev w j) * weight n 0 r (info w) else 0) =
    ∑ w ∈ pool 2 n, (if ballot 2 w then f (fun j => lev w j) * weight n 0 s (info w) else 0) := by
  let L : List Letter → Fin 2 → ℤ := fun w j => lev w j
  let S := (pool 2 n).image L
  have sub : ∀ w ∈ pool 2 n, L w ∈ S := fun w hw => mem_image_of_mem L hw
  rw [← sum_fiberwise_of_maps_to sub,← sum_fiberwise_of_maps_to sub (fun w =>
    if ballot 2 w then f (L w) * weight n 0 s (info w) else 0)]
  refine sum_congr rfl fun t _ => ?_
  have reduce (u : ℤ) :
      ∑ w ∈ pool 2 n with L w = t, (if ballot 2 w then f (L w) * weight n 0 u (info w) else 0) =
      f t * count 2 n t 0 u := by
    rw [sum_filter,count,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    have e : agrees 2 (lev w) t ↔ L w=t := ⟨fun g => funext g,fun g => congrFun g⟩
    by_cases q : L w=t <;> simp [e,q,mul_ite]
  refine Eq.trans (reduce r) (Eq.trans ?_ (reduce s).symm)
  by_cases ht : StrictAnti t
  · rw [H t ht]
  · have z (u : ℤ) : count 2 n t 0 u = 0 := by
      refine sum_eq_zero fun w _ => if_neg ?_
      rintro ⟨hb,he⟩
      have et : L w = t := funext he
      exact ht (et ▸ (show StrictAnti (L w) from ordered 2 (safe 2 w hb)))
    rw [z,z]

theorem differentials (r s : ℤ) (H : profile 2 n 0 r 0 s) (a : ℕ) (ha : a<n) :
    (Young.row (a+1) (↑r : ZMod n) : ℤ) - Young.row a (↑r : ZMod n) =
    (Young.row (a+1) (↑s : ZMod n) : ℤ) - Young.row a (↑s : ZMod n) := by
  rw [← diff a ha r,← diff a ha s]
  simpa only [sub_mul,ite_mul,one_mul,zero_mul,Fin.val_one,Fin.val_zero] using
    weighted r s H (fun t => (if t 1 = a then 1 else 0) - (if t 0 = a then 1 else 0))

theorem row_zero (r : ℤ) :
    (Young.row 0 (↑r : ZMod n) : ℤ) = hit n r 0 := by
  have P := pair_formula (c:=bot) (d:=plus) (by decide) rfl rfl rfl (Nat.zero_le n) r
  have e : words (pair bot plus n 0) = {List.replicate n plus} := by
    ext x;rw [mem_words,mem_singleton];simp [pair,List.perm_replicate]
  have z : Foata.inv (List.replicate n plus) = 0 := by
    have := inv_rep plus n
    simpa [plus] using this
  rw [transform,e,sum_singleton,z] at P
  simpa [plus] using P.symm

theorem plain {r s : ℤ} (H : profile 2 n 0 r 0 s)
    (R : count 1 n (fun _ => n) 0 r = count 1 n (fun _ => n) 0 s) :
    Super.key n 0 r = Super.key n 0 s := by
  have z : (Young.row 0 (↑r : ZMod n) : ℤ) = Young.row 0 (↑s : ZMod n) := by
    rw [line_formula (Nat.zero_le _),line_formula (Nat.zero_le _)] at R
    simpa [show Super.tri 0=0 by rfl] using R
  have eq (a : ℕ) (ha : a ≤ n) : Young.row a (↑r : ZMod n) = Young.row a (↑s : ZMod n) := by
    induction a with
    | zero => exact_mod_cast z
    | succ a ih =>
      have d := differentials r s H a ha
      rw [ih (by omega)] at d
      omega
  rw [row_zero,row_zero] at z
  have dir (x y : ℤ) (he : hit n x 0 = hit n y 0)
      (g : ∀ a ≤ n, Young.row a (↑x : ZMod n) = Young.row a (↑y : ZMod n)) :
      n.gcd (x : ZMod n).val ∣ n.gcd (y : ZMod n).val := by
    by_cases v : (x : ZMod n) = 0
    · have u : (y : ZMod n) = 0 := by
        by_contra f
        simp [hit,v,Ne.symm f] at he
      rw [v,u]
    let a := n.gcd (x : ZMod n).val
    have hp : 0 < a := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
    have hv : 0 < (x : ZMod n).val := Nat.pos_of_ne_zero (by simpa using v)
    have ha := lt_of_le_of_lt (Nat.le_of_dvd hv (Nat.gcd_dvd_right n _)) (ZMod.val_lt (x : ZMod n))
    have q := Young.key_of_row hp ha (g a ha.le)
    rw [Nat.gcd_eq_right (Nat.gcd_dvd_left _ _),Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)] at q
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (q.symm ▸ Nat.gcd_dvd_right a (y : ZMod n).val)
  rw [key_cast (dvd_refl n),key_cast (dvd_refl n),show Super.tri 0=0 by rfl,sub_zero,sub_zero]
  exact Nat.dvd_antisymm (dir r s z eq) (dir s r z.symm fun a ha => (eq a ha).symm)

def norm (n m : ℕ) (r : ℤ) := if m = 0 then r else Super.tri n-r
theorem normalize {m : ℕ} (u : m=0 ∨ m=n) (r : ℤ) :
    (∀ h t, count h n t m r = count h n t 0 (norm n m r)) ∧
    Super.key n m r = Super.key n 0 (norm n m r) := by
  rcases u with rfl|e
  · simp [norm]
  · subst m
    have ne := NeZero.ne n
    simp only [norm,ne,if_false]
    constructor
    · intro h t
      simpa using flip_count h n t 0 (Nat.zero_le n) r
    · simpa using (key_flip (Nat.zero_le n) r).symm

theorem necessary {m j : ℕ} (hm : m ≤ n) (hj : j=m ∨ j=n-m) (r s : ℤ)
    (l : profile 1 n m r j s) (b : profile 2 n m r j s) :
    Super.key (n.gcd m) m r = Super.key (n.gcd m) j s := by
  have ht : StrictAnti (fun _ : Fin 1 => (n : ℤ)) := by
    intro x y he;have := Subsingleton.elim x y;exact (ne_of_lt he this).elim
  have e := l _ ht
  by_cases z : m=0 ∨ m=n
  · have d : n.gcd m=n := by rcases z with rfl|rfl <;> simp
    have zj : j=0 ∨ j=n := by omega
    obtain ⟨f,k⟩ := normalize z r
    obtain ⟨g,i⟩ := normalize zj s
    rw [d,k,i]
    apply plain
    · intro t hu
      rw [← f,← g]; exact b t hu
    · rw [← f,← g];exact e
  exact (line_iff (by omega) (by omega) hj _ _).mp e

theorem classification {m j : ℕ} (hm : m ≤ n) (hj : j=m ∨ j=n-m) (r s : ℤ) :
    (Super.key (n.gcd m) m r = Super.key (n.gcd m) j s ↔ ∀ h, profile h n m r j s) ∧
    ((∀ h, profile h n m r j s) ↔ profile 1 n m r j s ∧ profile 2 n m r j s) := by
  have f := fun k h => sufficient h hm hj r s k
  exact ⟨⟨f,fun e => necessary hm hj r s (e 1) (e 2)⟩,
    ⟨fun e => ⟨e 1,e 2⟩,fun e => f (necessary hm hj r s e.1 e.2)⟩⟩

def selected (h n : ℕ) (t : Fin h → ℤ) (m : ℕ) (r : ZMod n) :=
  (pool h n).filter fun w => ballot h w ∧ agrees h (lev w) t ∧ neg w=m ∧ (maj w : ZMod n)=r

abbrev Tableaux (h n : ℕ) (t : Fin h → ℤ) (m : ℕ) (r : ZMod n) :=
  ↥(selected h n t m r)

omit [NeZero n] in
theorem cardinal (h : ℕ) (t : Fin h → ℤ) (m : ℕ) (r : ℤ) :
    (Fintype.card (Tableaux h n t m (r : ZMod n)) : ℤ) = count h n t m r := by
  rw [Fintype.card_coe,selected,← sum_boole]
  refine sum_congr rfl fun w _ => ?_
  simp only [weight,info,hit,ite_and];rfl

theorem match_iff {m j : ℕ} (hm : m ≤ n) (hj : j=m ∨ j=n-m) (r s : ℤ) :
    Super.key (n.gcd m) m r = Super.key (n.gcd m) j s ↔
    ∀ h (t : Fin h → ℤ), StrictAnti t →
      Nonempty (Tableaux h n t m (r : ZMod n) ≃ Tableaux h n t j (s : ZMod n)) := by
  rw [(classification hm hj r s).1]
  constructor
  · intro eq h t ht
    have e := eq h t ht
    rw [← cardinal,← cardinal] at e
    exact ⟨Fintype.equivOfCardEq (Int.natCast_inj.mp e)⟩
  · intro f h t ht
    obtain ⟨e⟩ := f h t ht
    rw [← cardinal,← cardinal,Fintype.card_congr e]

abbrev Full (h n : ℕ) (t : Fin h → ℤ) (m : ℕ) := Σ r : ZMod n, Tableaux h n t m r

private theorem mult_dvd {d : ℕ} [NeZero d] (a b : ZMod d) :
    a.val.gcd d ∣ (b*a).val.gcd d := by
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
  rw [ZMod.val_mul]
  have e := Nat.gcd_dvd_right a.val d
  exact (Nat.dvd_mod_iff e).mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)

theorem unit_key {d : ℕ} [NeZero d] (a b : ZMod d) (hb : IsUnit b) :
    a.val.gcd d = (b*a).val.gcd d := by
  apply Nat.dvd_antisymm (mult_dvd a b)
  have f := mult_dvd (b*a) (↑(hb.unit⁻¹))
  rw [← mul_assoc,show (↑(hb.unit⁻¹) : ZMod d)*b=1 from hb.unit.inv_val,one_mul] at f
  exact f

def moves (n m j : ℕ) (u B : ℤ) := ∀ h (t : Fin h → ℤ), StrictAnti t →
    ∃ e : Full h n t m ≃ Full h n t j, ∀ x, (e x).1 = (u : ZMod n)*x.1 + B

theorem sliceEquiv {A : Type} (P : A → Type) (a : A) :
    Nonempty (P a ≃ {x : Sigma P // x.1=a}) := by
  let f : P a → {x : Sigma P // x.1=a} := fun y => ⟨⟨a,y⟩,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y he
    simpa [f] using he
  · rintro ⟨⟨b,y⟩,e⟩
    change b=a at e
    subst b
    exact ⟨y,rfl⟩

theorem affine_iff {m j : ℕ} (hm : m ≤ n) (hj : j=m ∨ j=n-m)
    (u B : ℤ) (hu : IsUnit (u : ZMod n)) :
    moves n m j u B ↔ ((n.gcd m : ℕ) : ℤ) ∣ u * Super.tri m + B - Super.tri j := by
  let d := n.gcd m
  have _ : NeZero d := ⟨(Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne'⟩
  let p := (Units.mulLeft hu.unit).trans (Equiv.addRight (B : ZMod n))
  constructor
  · intro H
    have e : Super.key d m (Super.tri m) = Super.key d j (u * Super.tri m+B) := by
      apply (match_iff hm hj _ _).mpr
      intro h t ht
      obtain ⟨g,hg⟩ := H h t ht
      obtain ⟨f⟩ := sliceEquiv (Tableaux h n t m) (↑(Super.tri m))
      obtain ⟨k⟩ := sliceEquiv (Tableaux h n t j) (↑(u*Super.tri m+B))
      refine ⟨(f.trans (Equiv.subtypeEquiv g ?_)).trans k.symm⟩
      intro x
      rw [hg,Int.cast_add,Int.cast_mul]
      exact (p.injective.eq_iff).symm
    let x := (↑(u * Super.tri m + B - Super.tri j) : ZMod d)
    have h : d=x.val.gcd d := by simpa [Super.key,x] using e
    have dv : d ∣ x.val := dvd_trans (dvd_of_eq h) (Nat.gcd_dvd_left x.val d)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    show x=0
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dv
  · intro dv h t ht
    have hu' : IsUnit (u : ZMod d) := by
      simpa using hu.map (ZMod.castHom (show d ∣ n from Nat.gcd_dvd_left _ _) (ZMod d))
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr dv
    have good (r : ℤ) : Super.key d m r = Super.key d j (u*r+B) := by
      have e : (↑(u*r+B-Super.tri j) : ZMod d) = (u : ZMod d)*↑(r-Super.tri m) := by
        rw [← sub_eq_zero,← z]
        push_cast;ring
      unfold Super.key
      rw [e];exact unit_key _ _ hu'
    have pairwise (x : ZMod n) : Nonempty (Tableaux h n t m x ≃ Tableaux h n t j (p x)) := by
      have e := (match_iff hm hj (x.val : ℤ) (u*x.val+B)).mp (good x.val) h t ht
      rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at e
      exact e
    exact ⟨Equiv.sigmaCongr p (fun x => Classical.choice (pairwise x)),fun _ => rfl⟩
end
end Two
#print axioms Young.row_formula
#print axioms Young.compare_row
#print axioms Super.affine
#print axioms Super.transfer
#print axioms Foata.transports
#print axioms Foata.encode
#print axioms Foata.bag_equal
#print axioms Walks.reflection
#print axioms Walks.sufficient
#print axioms Two.line_formula
#print axioms Two.line_iff
#print axioms Two.diff
#print axioms Two.necessary
#print axioms Two.classification
#print axioms Two.match_iff
#print axioms Two.affine_iff
