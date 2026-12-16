import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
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

namespace Qary
open Polynomial
noncomputable section
def factorialPoly (b : ℕ) (s : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => (C (b : ℤ) * X + C (s * i)) * factorialPoly b s i

theorem factorialDegree {b : ℕ} (hb : 0 < b) (s : ℤ) (i : ℕ) :
    factorialPoly b s i ≠ 0 ∧ (factorialPoly b s i).natDegree = i := by
  induction i with
  | zero => simp [factorialPoly]
  | succ i ih =>
    have u : (C (b : ℤ) * X + C (s * i)).natDegree = 1 := by
      have g := natDegree_C_mul_X (b : ℤ) (by omega)
      exact (natDegree_add_eq_left_of_natDegree_lt (by rw [g, natDegree_C]; decide)).trans g
    have v : C (b : ℤ) * X + C (s * i) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at u; contradiction
    rw [factorialPoly]
    exact ⟨mul_ne_zero v ih.1, by rw [natDegree_mul v ih.1,u,ih.2,Nat.add_comm]⟩

theorem falling (b t i : ℕ) :
    eval (t : ℤ) (factorialPoly b (-1) i) = ((b*t).descFactorial i : ℤ) := by
  induction i with
  | zero => simp [factorialPoly]
  | succ i ih =>
    rw [factorialPoly,eval_mul,eval_add,eval_mul,eval_C,eval_C,eval_X,ih,Nat.descFactorial_succ]
    by_cases h : i ≤ b*t
    · rw [Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp

theorem rising (b t j : ℕ) :
    eval (t : ℤ) (factorialPoly b 1 j) = ((b*t).ascFactorial j : ℤ) := by
  induction j with
  | zero => simp [factorialPoly]
  | succ j ih =>
    rw [factorialPoly,eval_mul,eval_add,eval_mul,eval_C,eval_C,eval_X,ih,Nat.ascFactorial_succ]
    simp

end
end Qary

namespace Qary
open Polynomial
noncomputable section
structure Row where
  d : ℕ
  h : ℕ
  i : ℕ
  j : ℕ
deriving DecidableEq

def term (g : ℕ) (u : Row) : ℤ[X] :=
  factorialPoly (u.h*(g/u.d)) (-1) u.i * factorialPoly (g/u.d) 1 u.j

def count (g t : ℕ) (u : Row) : ℕ :=
  (u.h*(g/u.d)*t).choose u.i * ((g/u.d)*t+u.j-1).choose u.j

def scale (i k : ℕ) := k.factorial / i.factorial

def weight (c : ℕ → ℤ) (u : Row) :=
  c u.d * (if u.h = 1 then 1 else -1) * (-1)^u.i

def piece (g k : ℕ) (c : ℕ → ℤ) (u : Row) :=
  C (weight c u * (scale u.i k : ℤ) * (scale u.j k : ℤ)) * term g u

theorem scale_mul {i k : ℕ} (h : i ≤ k) : scale i k * i.factorial = k.factorial :=
  Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)

theorem scale_pos {i k : ℕ} (h : i ≤ k) : 0 < scale i k := by
  by_contra! e
  have z := scale_mul h
  rw [show scale i k = 0 by omega, zero_mul] at z
  exact Nat.factorial_ne_zero k z.symm

theorem asc_eq {n : ℕ} (h : 0 < n) (j : ℕ) :
    n.ascFactorial j = j.factorial * (n+j-1).choose j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.ascFactorial_eq_factorial_mul_choose,show m.succ+j-1=m+j by omega]

theorem eval_piece {g k t : ℕ} (c : ℕ → ℤ) (u : Row)
    (ht : 0 < t) (hd : 0 < g/u.d) (hi : u.i ≤ k) (hj : u.j ≤ k) :
    eval (t : ℤ) (piece g k c u) =
      (k.factorial : ℤ)^2 * (weight c u * (count g t u : ℤ)) := by
  unfold piece term count
  rw [eval_mul,eval_C,eval_mul,falling,rising,Nat.descFactorial_eq_factorial_mul_choose,
    asc_eq (Nat.mul_pos hd ht)]
  have fi := congrArg (Nat.cast : ℕ → ℤ) (scale_mul hi)
  have fj := congrArg (Nat.cast : ℕ → ℤ) (scale_mul hj)
  rw [Nat.cast_mul] at fi fj
  simp only [Nat.cast_mul]
  rw [sq,show (k.factorial : ℤ)*k.factorial =
      ((scale u.i k : ℤ) * u.i.factorial) * ((scale u.j k : ℤ) * u.j.factorial) by rw [fi,fj]]
  ring

end
end Qary

namespace Qary
open Polynomial
noncomputable section
def valid (g k q : ℕ) (u : Row) : Prop :=
  0 < u.d ∧ u.d ∣ g ∧ 1 < Nat.gcd u.d q ∧
  (u.h = 1 ∨ u.h = Nat.gcd u.d q) ∧ 0 < u.i ∧
  u.d * ((q / u.h) * u.i + u.j) = k

def box (g k q : ℕ) : Finset Row :=
  (Finset.range (g+1)).biUnion fun d =>
  (Finset.range (q+1)).biUnion fun h =>
  (Finset.range (k+1)).biUnion fun i =>
  (Finset.range (k+1)).image fun j => ⟨d,h,i,j⟩

open Classical in
def rows (g k q : ℕ) := (box g k q).filter (valid g k q)

variable {g k q : ℕ} {u : Row}

theorem hs (hq : 0 < q) (e : valid g k q u) :
    0 < u.h ∧ u.h ∣ u.d ∧ u.h ∣ q ∧ 0 < q/u.h := by
  have a : 0 < u.h ∧ u.h ∣ u.d ∧ u.h ∣ q := by
    rcases e.2.2.2.1 with h|h
    · simp [h]
    · rw [h]; exact ⟨by have := e.2.2.1; omega, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  exact ⟨a.1,a.2.1,a.2.2,Nat.div_pos (Nat.le_of_dvd hq a.2.2) a.1⟩

theorem bounds (hg : 0 < g) (hq : 0 < q) (e : valid g k q u) :
    0 < g/u.d ∧ u.i ≤ k ∧ u.j ≤ k := by
  have h := (hs hq e).2.2.2
  have f := Nat.le_mul_of_pos_left u.i h
  have b := Nat.le_mul_of_pos_left (q/u.h*u.i + u.j) e.1
  rw [e.2.2.2.2.2] at b
  exact ⟨Nat.div_pos (Nat.le_of_dvd hg e.2.1) e.1,by omega,by omega⟩

theorem mem_rows (hg : 0 < g) (hq : 0 < q) :
    u ∈ rows g k q ↔ valid g k q u := by
  classical
  rw [rows,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro e
  have b := bounds hg hq e
  simp only [box,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
  exact ⟨u.d,Nat.lt_succ_of_le (Nat.le_of_dvd hg e.2.1),
    u.h,Nat.lt_succ_of_le (Nat.le_of_dvd hq (hs hq e).2.2.1),
    u.i,Nat.lt_succ_of_le b.2.1,u.j,Nat.lt_succ_of_le b.2.2,rfl⟩
end
end Qary

namespace Qary
open Polynomial
noncomputable section
def lead (p k q : ℕ) : Row := ⟨p,p,1,(k-q)/p⟩
variable {p g k q : ℕ}

theorem lead_valid (hp : 1 < p) (pg : p ∣ g) (pq : p ∣ q)
    (pk : p ∣ k) (h : q ≤ k) : valid g k q (lead p k q) := by
  simp only [valid,lead,Nat.gcd_eq_left pq]
  refine ⟨by omega,pg,hp,Or.inr trivial,by decide,?_⟩
  rw [mul_one,mul_add,Nat.mul_div_cancel' pq,Nat.mul_div_cancel' (Nat.dvd_sub pk pq)]
  omega

theorem maximal {u : Row} (hq : p < q) (hk : q < k) (hp : 1 < p)
    (pq : p ∣ q) (pk : p ∣ k) (e : valid g k q u)
    (le : p ≤ u.d) (big : (k-q)/p < u.i+u.j) : u = lead p k q := by
  have b := hs (by omega) e
  have df := Nat.mul_div_cancel' (Nat.dvd_sub pk pq)
  have pd : 0 < (k-q)/p := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at df; omega)
  have ih := e.2.2.2.2.1
  have eq := e.2.2.2.2.2
  have mh := Nat.le_of_dvd e.1 b.2.1
  have qle : q ≤ u.d*(q/u.h) := by
    calc
      _ = u.h * (q/u.h) := (Nat.mul_div_cancel' b.2.2.1).symm
      _ ≤ _ := Nat.mul_le_mul_right _ mh
  have ge : (q/u.h) + (k-q)/p ≤ q/u.h*u.i + u.j := by
    have := Nat.le_mul_of_pos_left (u.i-1) b.2.2.2
    rw [Nat.mul_sub_left_distrib,mul_one] at this
    have := Nat.le_mul_of_pos_right (q/u.h) ih
    omega
  have upper := Nat.mul_le_mul_left u.d ge
  rw [mul_add,eq] at upper
  have lower := Nat.mul_le_mul_right ((k-q)/p) le
  have de : u.d = p := by
    apply Nat.mul_right_cancel pd
    omega
  have he : u.h = u.d := by
    apply Nat.mul_right_cancel b.2.2.2
    rw [Nat.mul_div_cancel' b.2.2.1]
    omega
  have a2 : 1 < q/u.h := by
    by_contra! h
    have one : q/u.h=1 := by have := b.2.2.2; omega
    have hq' := Nat.mul_div_cancel' b.2.2.1
    rw [one,mul_one,he,de] at hq'
    omega
  have same : (q/u.h)+(k-q)/p = q/u.h*u.i+u.j := by
    apply Nat.mul_left_cancel e.1
    rw [mul_add,eq]
    omega
  have aa := Nat.mul_le_mul_right (u.i-1) (show 2 ≤ q/u.h from a2)
  rw [Nat.mul_sub_left_distrib,mul_one] at aa
  rw [Nat.mul_sub_left_distrib,mul_one] at aa
  have io : u.i = 1 := by omega
  rw [io,mul_one] at same
  have jo : u.j = (k-q)/p := by omega
  cases u
  simp only [lead,Row.mk.injEq]
  exact ⟨de,he.trans de,io,jo⟩
end
end Qary

namespace Qary
open Polynomial
noncomputable section
variable {p g k q : ℕ} {u : Row} {c : ℕ → ℤ}

theorem degree_term (hg : 0 < g) (hq : 0 < q) (e : valid g k q u) :
    (term g u).natDegree = u.i + u.j := by
  have b := bounds hg hq e
  have f := factorialDegree (Nat.mul_pos (hs hq e).1 b.1) (-1) u.i
  have r := factorialDegree b.1 1 u.j
  rw [term,natDegree_mul f.1 r.1,f.2,r.2]

theorem min_le (e : valid g k q u) : (Nat.gcd g q).minFac ≤ u.d :=
  (Nat.minFac_le_of_dvd e.2.2.1 (Nat.dvd_gcd
    ((Nat.gcd_dvd_left u.d q).trans e.2.1) (Nat.gcd_dvd_right u.d q))).trans
      (Nat.le_of_dvd e.1 (Nat.gcd_dvd_left u.d q))

def total (g k q : ℕ) (c : ℕ → ℤ) := ∑ u ∈ rows g k q, piece g k c u

theorem composite_degree (hg : 0 < g) (hgk : g ∣ k) (hp : 1 < p)
    (pm : p = (Nat.gcd g q).minFac) (hq : p < q) (hk : q < k) (hc : c p ≠ 0) :
    (total g k q c).natDegree = (k-q)/p+1 := by
  have dv := Nat.minFac_dvd (Nat.gcd g q)
  rw [← pm] at dv
  have pg := dv.trans (Nat.gcd_dvd_left _ _)
  have pq := dv.trans (Nat.gcd_dvd_right _ _)
  have pk := pg.trans hgk
  have vl := lead_valid hp pg pq pk hk.le
  have mr := (mem_rows hg (by omega)).mpr vl
  have b := bounds hg (by omega) vl
  have h : weight c (lead p k q) ≠ 0 := by
    simp [weight,lead,show p ≠ 1 by omega,hc]
  have dp : (piece g k c (lead p k q)).natDegree = (k-q)/p+1 := by
    unfold piece
    have si := scale_pos b.2.1
    have sj := scale_pos b.2.2
    rw [natDegree_C_mul (by exact mul_ne_zero (mul_ne_zero h (by positivity)) (by positivity)),
      degree_term hg (by omega) vl]
    simp [lead, Nat.add_comm]
  have rest : (∑ u ∈ (rows g k q).erase (lead p k q), piece g k c u).natDegree ≤ (k-q)/p := by
    apply natDegree_sum_le_of_forall_le
    intro u hu
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
    have e := (mem_rows hg (by omega)).mp mem
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [degree_term hg (by omega) e]
    exact le_of_not_gt fun big => ne (maximal hq hk hp pq pk e (pm ▸ min_le e) big)
  unfold total
  rw [← Finset.add_sum_erase _ _ mr,natDegree_add_eq_left_of_natDegree_lt (by omega),dp]
end
end Qary

namespace Qary
open Polynomial
noncomputable section
theorem factorialLC {b : ℕ} (hb : 0 < b) (s : ℤ) (i : ℕ) :
    (factorialPoly b s i).leadingCoeff = (b : ℤ)^i := by
  induction i with
  | zero => simp [factorialPoly]
  | succ i ih =>
    have g := natDegree_C_mul_X (b : ℤ) (by omega)
    rw [factorialPoly,leadingCoeff_mul,leadingCoeff_add_of_degree_lt'
      (degree_lt_degree (by rw [g, natDegree_C]; decide)),leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_X,ih,pow_succ]
    ring

def pair (b p m : ℕ) :=
  factorialPoly b 1 m - C ((-1 : ℤ)^m) * factorialPoly ((p-1)*b) (-1) m

theorem pair_degree {b m p : ℕ} (hb : 0 < b) (hm : 0 < m) (hp : 2 < p) :
    (pair b p m).natDegree = m := by
  have gt : b < (p-1)*b := by
    have := (Nat.mul_lt_mul_right hb).mpr (show 1 < p-1 by omega)
    simpa using this
  have v := factorialDegree hb 1 m
  have h : 0 < (p-1)*b := by omega
  have w := factorialDegree h (-1) m
  have df : (C ((-1 : ℤ)^m) * factorialPoly ((p-1)*b) (-1) m).natDegree = m := by
    rw [natDegree_C_mul (by simp),w.2]
  have z : ((b : ℤ)^m) ≠ (-1 : ℤ)^m * (((p-1)*b : ℕ) : ℤ)^m := by
    intro he
    have e := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,
      Int.natAbs_natCast] at e
    exact (pow_lt_pow_left₀ gt (Nat.zero_le _) hm.ne').ne e
  apply le_antisymm
  · exact (natDegree_sub_le _ _).trans (max_le v.2.le df.le)
  · apply le_natDegree_of_ne_zero
    unfold pair
    rw [coeff_sub,sub_ne_zero]
    have a := coeff_natDegree (p:=factorialPoly b 1 m)
    have f := coeff_natDegree (p:=C ((-1 : ℤ)^m) * factorialPoly ((p-1)*b) (-1) m)
    rw [v.2,factorialLC hb] at a
    rw [df,leadingCoeff_mul,leadingCoeff_C,factorialLC h] at f
    rwa [a,f]

def primeTerm (g k q : ℕ) (c : ℕ → ℤ) :=
  C (c q * (scale (k/q) k : ℤ) * (k.factorial : ℤ)) * pair (g/q) q (k/q)

def tailRows (g k q : ℕ) :=
  (rows g k q).filter fun u => u.d ≠ q ∨ u.h = 1

def primeTotal (g k q : ℕ) (c : ℕ → ℤ) :=
  primeTerm g k q c + ∑ u ∈ tailRows g k q, piece g k c u
end
end Qary

namespace Qary
open Polynomial
noncomputable section
variable {g k q : ℕ} {c : ℕ → ℤ}
theorem prime_degree (hg : 0 < g) (hgk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (pm : q = (Nat.gcd g q).minFac) (hc : c q ≠ 0) :
    (primeTotal g k q c).natDegree = k/q := by
  have dv := Nat.minFac_dvd (Nat.gcd g q)
  rw [← pm] at dv
  have qg := dv.trans (Nat.gcd_dvd_left _ _)
  have m := Nat.div_pos hk.le (show 0 < q by omega)
  have dp : (primeTerm g k q c).natDegree = k/q := by
    have si := scale_pos (Nat.div_le_self k q)
    have sk := Nat.factorial_pos k
    unfold primeTerm
    rw [natDegree_C_mul (by exact mul_ne_zero (mul_ne_zero hc (by positivity)) (by positivity)),
      pair_degree (Nat.div_pos (Nat.le_of_dvd hg qg) (by omega)) m hq]
  have rest : (∑ u ∈ tailRows g k q, piece g k c u).natDegree ≤ k/q-1 := by
    apply natDegree_sum_le_of_forall_le
    intro u hu
    obtain ⟨mem,or⟩ := Finset.mem_filter.mp hu
    have e := (mem_rows hg (by omega)).mp mem
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [degree_term hg (by omega) e]
    have nd : q ≤ u.d := pm ▸ min_le e
    have hi := e.2.2.2.2.1
    have he := e.2.2.2.2.2
    have ha := Nat.le_mul_of_pos_left u.i (hs (by omega) e).2.2.2
    have ll : q*(u.i+u.j) < k := by
      rw [← he]
      rcases or with h|h
      · exact lt_of_lt_of_le ((Nat.mul_lt_mul_right (show 0 < u.i+u.j by omega)).mpr
          (by omega)) (Nat.mul_le_mul_left u.d (by omega))
      · rw [h,Nat.div_one]
        have := (Nat.mul_lt_mul_right hi).mpr (show 1 < q by omega)
        rw [one_mul] at this
        exact lt_of_lt_of_le ((Nat.mul_lt_mul_left (show 0 < q by omega)).mpr (by omega))
          (Nat.mul_le_mul_right _ nd)
    have qk : q ∣ k := by
      exact qg.trans hgk
    have := (Nat.mul_lt_mul_left (show 0 < q by omega)).mp (show q*(u.i+u.j) < q*(k/q) by
      rw [Nat.mul_div_cancel' qk]; exact ll)
    omega
  unfold primeTotal
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),dp]
end
end Qary

namespace Qary
open Polynomial
noncomputable section
variable {g k t q : ℕ} (c : ℕ → ℤ)

def contribution (g t : ℕ) (c : ℕ → ℤ) (u : Row) :=
  weight c u * (count g t u : ℤ)

def direct (g k q t : ℕ) (c : ℕ → ℤ) :=
  c q * ((((g/q)*t+k/q-1).choose (k/q) : ℤ) -
    (-1)^(k/q) * ((((q-1)*(g/q))*t).choose (k/q) : ℤ))

theorem eval_direct (ht : 0 < t) (b : 0 < g/q) :
    eval (t : ℤ) (primeTerm g k q c) =
    (k.factorial : ℤ)^2 * direct g k q t c := by
  unfold primeTerm direct pair
  rw [eval_mul,eval_C,eval_sub,eval_mul,eval_C,rising,falling,
    asc_eq (Nat.mul_pos b ht),Nat.descFactorial_eq_factorial_mul_choose]
  have fi := congrArg (Nat.cast : ℕ → ℤ) (scale_mul (Nat.div_le_self k q))
  rw [Nat.cast_mul] at fi
  simp only [Nat.cast_mul]
  rw [sq,show (k.factorial : ℤ)*k.factorial =
      ((scale (k/q) k : ℤ) * (k/q).factorial) * k.factorial by rw [fi]]
  ring

theorem eval_rows (hg : 0 < g) (hq : 0 < q) (ht : 0 < t) {s : Finset Row}
    (hs : s ⊆ rows g k q) :
    eval (t : ℤ) (∑ u ∈ s, piece g k c u) =
    (k.factorial : ℤ)^2 * ∑ u ∈ s, contribution g t c u := by
  rw [eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have b := bounds hg hq ((mem_rows hg hq).mp (hs hu))
  exact eval_piece c u ht b.1 b.2.1 b.2.2

def poly (g k q : ℕ) (c : ℕ → ℤ) :=
  if q = (Nat.gcd g q).minFac then primeTotal g k q c else total g k q c

def gap (g k q t : ℕ) (c : ℕ → ℤ) :=
  if q = (Nat.gcd g q).minFac then
    direct g k q t c + ∑ u ∈ tailRows g k q, contribution g t c u
  else ∑ u ∈ rows g k q, contribution g t c u

theorem bridge (hg : 0 < g) (hq : 2 < q) (ht : 0 < t) :
    eval (t : ℤ) (poly g k q c) = (k.factorial : ℤ)^2 * gap g k q t c := by
  unfold poly gap
  split_ifs with pm
  · have dv := Nat.minFac_dvd (Nat.gcd g q)
    rw [← pm] at dv
    have qg := dv.trans (Nat.gcd_dvd_left _ _)
    rw [primeTotal,eval_add,eval_direct c ht (Nat.div_pos (Nat.le_of_dvd hg qg) (by omega)),
      eval_rows c hg (by omega) ht (show tailRows g k q ⊆ rows g k q from Finset.filter_subset _ _),
      mul_add]
  · exact eval_rows c hg (by omega) ht (Finset.Subset.refl _)
end
end Qary

namespace Qary
open Polynomial
noncomputable section
def order (g k q : ℕ) := (k-q)/(Nat.gcd g q).minFac + 1

variable {g k t q : ℕ} {c : ℕ → ℤ}

theorem exact_degree (hg : 0 < g) (hgk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (common : 1 < Nat.gcd g q) (hc : c (Nat.gcd g q).minFac ≠ 0) :
    (poly g k q c).natDegree = order g k q := by
  have hp := (Nat.minFac_prime common.ne').one_lt
  have h := (Nat.minFac_dvd (Nat.gcd g q)).trans (Nat.gcd_dvd_right _ _)
  have he := Nat.le_of_dvd (show 0 < q by omega) h
  unfold poly order
  split_ifs with pm
  · rw [← pm] at hc ⊢
    rw [prime_degree hg hgk hq hk pm hc]
    have qk : q ∣ k := by
      have dv := Nat.minFac_dvd (Nat.gcd g q)
      rw [← pm] at dv
      exact (dv.trans (Nat.gcd_dvd_left _ _)).trans hgk
    apply Nat.mul_left_cancel (show 0 < q by omega)
    rw [Nat.mul_div_cancel' qk,mul_add,Nat.mul_div_cancel' (Nat.dvd_sub qk (dvd_refl q)),mul_one]
    omega
  · exact composite_degree hg hgk hp rfl (by omega) hk hc

theorem anchor {P : ℤ[X]} (h : P ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ P.natDegree + 1 ∧ eval (-(a : ℤ)) P ≠ 0 := by
  by_contra! no
  apply h
  apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f:=fun i : Fin (P.natDegree + 1) => -((i.val+1 : ℕ) : ℤ))
  · intro i j e
    apply Fin.ext
    simp only [neg_inj, Nat.cast_inj, Nat.add_right_cancel_iff] at e
    exact e
  · intro i
    apply no <;> omega
  · simp

theorem root_divisor (P : ℤ[X]) (a t : ℕ) (e : eval (t : ℤ) P = 0) :
    t+a ∣ (eval (-(a : ℤ)) P).natAbs := by
  obtain ⟨Q,h⟩ := (dvd_iff_isRoot (a:=(t : ℤ)) (p:=P)).mpr e
  rw [h,eval_mul,eval_sub,eval_X,eval_C,Int.natAbs_mul,
    show -(a : ℤ) - (t : ℤ) = -((t+a : ℕ) : ℤ) by omega,Int.natAbs_neg,
    Int.natAbs_natCast]
  exact dvd_mul_right _ _
end
end Qary

namespace Qary
open Polynomial
noncomputable section
variable {g k t q : ℕ} {c : ℕ → ℤ}

theorem gap_iff (hg : 0 < g) (hq : 2 < q) (ht : 0 < t) :
    gap g k q t c = 0 ↔ eval (t : ℤ) (poly g k q c) = 0 := by
  have fk := Nat.factorial_pos k
  rw [bridge c hg hq ht, mul_eq_zero, or_iff_right (by positivity)]

theorem criterion (hg : 0 < g) (hgk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (common : 1 < Nat.gcd g q) (hc : c (Nat.gcd g q).minFac ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ order g k q + 1 ∧
      0 < (eval (-(a : ℤ)) (poly g k q c)).natAbs ∧
      ∀ t : ℕ, 0 < t → (gap g k q t c = 0 ↔
        t+a ∣ (eval (-(a : ℤ)) (poly g k q c)).natAbs ∧
        eval (t : ℤ) (poly g k q c) = 0) := by
  have hd := exact_degree hg hgk hq hk common hc
  have nz : poly g k q c ≠ 0 := by
    intro e
    rw [e,natDegree_zero,order] at hd
    exact (Nat.succ_ne_zero _ hd.symm)
  obtain ⟨a,ap,al,an⟩ := anchor nz
  rw [hd] at al
  refine ⟨a,ap,al,Int.natAbs_pos.mpr an,?_⟩
  intro t ht
  rw [gap_iff hg hq ht]
  exact ⟨fun e => ⟨root_divisor _ _ _ e,e⟩,And.right⟩

theorem finite_lengths (hg : 0 < g) (hgk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (common : 1 < Nat.gcd g q) (hc : c (Nat.gcd g q).minFac ≠ 0) :
    ∃ B : ℕ, ∀ t : ℕ, B < t → gap g k q t c ≠ 0 := by
  obtain ⟨a,_,_,hp,h⟩ := criterion hg hgk hq hk common hc
  refine ⟨(eval (-(a : ℤ)) (poly g k q c)).natAbs,?_⟩
  intro t ht he
  have b := Nat.le_of_dvd hp (((h t (by omega)).mp he).1)
  omega
end
end Qary

set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n] {q : ℕ}

open Qary
variable {k g d h t : ℕ}

def lane (g k q d h : ℕ) := (rows g k q).filter fun u => u.d = d ∧ u.h = h

theorem lane_sum (hg : 0 < g) (hq : 0 < q) (dg : d ∣ g) (dk : d ∣ k)
    (dh : 1 < d.gcd q) (hh : h = 1 ∨ h = d.gcd q) (t : ℕ) (c : ℕ → ℤ) :
    ∑ u ∈ lane g k q d h, contribution g t c u =
    c d * (if h=1 then 1 else -1) *
      (binSum (g/d*t) (k/d) (h*(g/d*t)) (q/h) - ((g/d*t).multichoose (k/d) : ℤ)) := by
  have hd := Nat.pos_of_dvd_of_pos dg hg
  have hhq : h ∣ q := by rcases hh with rfl|rfl;exact one_dvd _; exact Nat.gcd_dvd_right _ _
  have ha := Nat.div_pos (Nat.le_of_dvd hq hhq) (Nat.pos_of_dvd_of_pos hhq hq)
  let m := k/d
  let a := q/h
  let u (i : ℕ) : Row := ⟨d,h,i+1,m-a*(i+1)⟩
  have E : part (g/d*t) (k/d) (h*(g/d*t)) (q/h) 0 = (g/d*t).multichoose (k/d) := by
    simp [part]
  rw [binSum,sum_range_succ',E,add_sub_cancel_right,mul_sum]
  symm
  refine sum_bij' (fun i _ => u i) (fun v _ => v.i-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have le : a*(i+1) ≤ m := by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le ha).mp (mem_range.mp hi)
    refine mem_filter.mpr ⟨(mem_rows hg hq).mpr ⟨hd,dg,dh,hh,Nat.succ_pos _,?_⟩,rfl,rfl⟩
    change d * (a*(i+1)+(m-a*(i+1))) = k
    rw [Nat.add_sub_of_le le];exact Nat.mul_div_cancel' dk
  · intro v hv
    obtain ⟨hv,rd,rh⟩ := mem_filter.mp hv
    obtain ⟨_,_,_,_,hp,eq⟩ := (mem_rows hg hq).mp hv
    rw [rd,rh] at eq
    have e := Nat.div_eq_of_eq_mul_right hd eq.symm
    rw [mem_range,e]
    have b : v.i ≤ (q/h*v.i+v.j)/(q/h) :=
      (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm];omega)
    omega
  · intro i _;rfl
  · rintro ⟨dd,hh',i,j⟩ hv
    obtain ⟨hv,rd,rh⟩ := mem_filter.mp hv
    change dd = d at rd
    change hh' = h at rh
    subst dd hh'
    obtain ⟨_,_,_,_,hp,eq⟩ := (mem_rows hg hq).mp hv
    change 0 < i at hp
    have e : m = a*i+j := Nat.div_eq_of_eq_mul_right hd eq.symm
    simp only [u,Nat.sub_add_cancel hp,e,Nat.add_sub_cancel_left]
  · intro i _
    simp only [u,contribution,weight,count,part,Nat.multichoose_eq,Nat.cast_mul,m,a,
       mul_assoc]

theorem full_rows (hg : 0 < g) (hq : 0 < q) (gk : g ∣ k) (t : ℕ) (c : ℕ → ℤ) :
    ∑ u ∈ rows g k q, contribution g t c u =
    ∑ d ∈ g.divisors, c d * block (g*t) k q d := by
  have f : ∀ u ∈ rows g k q, u.d ∈ g.divisors :=
    fun u hu => Nat.mem_divisors.mpr ⟨((mem_rows hg hq).mp hu).2.1,hg.ne'⟩
  rw [← sum_fiberwise_of_maps_to f]
  refine sum_congr rfl fun d he => ?_
  have dg := (Nat.mem_divisors.mp he).1
  have dk := dg.trans gk
  let s := (rows g k q).filter fun u => u.d = d
  by_cases h : 1 < d.gcd q
  · have eq : s.filter (fun u => ¬u.h=1) = lane g k q d (d.gcd q) := by
      ext u
      simp only [s,mem_filter,lane]
      refine ⟨?_,fun ⟨a,b,c'⟩ => ⟨⟨a,b⟩,by omega⟩⟩
      rintro ⟨⟨a,b⟩,c'⟩
      have hh := ((mem_rows hg hq).mp a).2.2.2.1.resolve_left c'
      exact ⟨a,b,by rw [hh,b]⟩
    rw [← sum_filter_add_sum_filter_not s (fun v => v.h = 1),eq]
    have ea : s.filter (fun u => u.h = 1) = lane g k q d 1 := filter_filter _ _ _
    rw [ea,lane_sum hg hq dg dk h (.inl rfl),lane_sum hg hq dg dk h (.inr rfl)]
    have gm : g*t/d = g/d*t := by rw [mul_comm g, Nat.mul_div_assoc _ dg,mul_comm]
    simp only [block,gm,if_true,if_neg (ne_of_gt h),one_mul,Nat.div_one,
      mul_comm (d.gcd q) (g/d*t)]
    ring
  · have e : d.gcd q = 1 := by have := Nat.gcd_pos_of_pos_right d hq;omega
    rw [coprime_zero e,mul_zero]
    apply sum_eq_zero
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have H := ((mem_rows hg hq).mp a).2.2.1
    rw [b] at H
    exact (h H).elim

theorem bin_one (m A q : ℕ) (hq : 0 < q) :
    binSum A m (q*A) 1 = (-1:ℤ)^m * ((q-1)*A).choose m := by
  have h : (1-(X:ℂ[X])^(1*1))^(q*A) =
      (1-X)^((q-1)*A) * (1-X^1)^A := by
    rw [one_mul,pow_one,← pow_add,← Nat.succ_mul,show (q-1).succ = q by omega]
  have z := read_eval (k:=m) (A:=A) (b:=q*A) (d:=1) (a:=1) (by decide) (by decide)
  rw [h,read_mul _ _ _ (by decide), if_pos (one_dvd _),Nat.div_one] at z
  apply Int.cast_injective (α:=ℂ)
  rw [← z,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  have exp := power_expansion 1 ((q-1)*A)
  rw [pow_one] at exp
  rw [exp,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,one_mul,sum_ite_eq,mem_range]
  split_ifs with h'
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : (q-1)*A < m),Nat.cast_zero,mul_zero]

theorem from_rows (hg : 0 < g) (hq : 2 < q) (gk : g ∣ k) (t : ℕ) (c : ℕ → ℤ) :
    Qary.gap g k q t c = ∑ u ∈ rows g k q, contribution g t c u := by
  unfold Qary.gap
  split_ifs with h
  · have qg : q ∣ g := by
      have e := Nat.minFac_dvd (Nat.gcd g q)
      rw [← h] at e
      exact e.trans (Nat.gcd_dvd_left _ _)
    have qp : 0 < q := by omega
    let P (u : Row) := u.d ≠ q ∨ u.h = 1
    have eq : (rows g k q).filter (fun u => ¬(u.d ≠ q ∨ u.h = 1)) = lane g k q q q := by
      ext u
      simp only [mem_filter,lane,not_or,not_not]
      refine ⟨?_,fun ⟨a,b,c'⟩ => ⟨a,b,by omega⟩⟩
      rintro ⟨a,b,c'⟩
      have hh := ((mem_rows hg qp).mp a).2.2.2.1.resolve_left c'
      exact ⟨a,b,by rw [hh,b,Nat.gcd_self]⟩
    rw [← sum_filter_add_sum_filter_not (rows g k q) (fun u => u.d ≠ q ∨ u.h = 1),eq]
    rw [lane_sum hg qp qg (qg.trans gk) (by rw [Nat.gcd_self];omega) (.inr (Nat.gcd_self q).symm)]
    rw [add_comm]
    congr 1
    unfold direct
    rw [if_neg (by omega : q ≠ 1),Nat.div_self qp,bin_one _ _ _ qp,Nat.multichoose_eq,
        mul_assoc (q-1)]
    ring
  · rfl

theorem to_gap (k : ℕ) (hq : 2 < q) (r : ZMod n) :
    necklaces q k r = restricted q k r ↔
      Qary.gap (n.gcd k) k q (n/(n.gcd k)) (ram (Nat.gcd (n.gcd k) r.val)) = 0 := by
  have hn := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  have gk := Nat.gcd_dvd_right n k
  rw [from_rows hn hq gk, full_rows hn (by omega) gk,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact boundary k (by omega) r

theorem decision {k : ℕ} (hq : 2 < q) (r : ZMod n) :
    necklaces q k r = restricted q k r ↔
      eval ((n/(n.gcd k):ℕ):ℤ) (Qary.poly (n.gcd k) k q (ram (Nat.gcd (n.gcd k) r.val))) = 0 := by
  have hn := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  have ht := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n k)) hn
  rw [to_gap k hq r,Qary.gap_iff hn hq ht]

theorem fp_zero (b : ℕ) (s : ℤ) {i : ℕ} (hi : 0 < i) :
    eval 0 (factorialPoly b s i) = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    induction i with
    | zero => simp [factorialPoly]
    | succ i ih =>
      rw [factorialPoly,eval_mul,ih (Nat.succ_pos _),mul_zero]

theorem origin (hg : 0 < g) (hq : 0 < q) (hk : q ≤ k) (c : ℕ → ℤ) :
    eval 0 (Qary.poly g k q c) = 0 := by
  have E (u : Row) (hu : u ∈ rows g k q) : eval 0 (piece g k c u) = 0 := by
    have e := ((mem_rows hg hq).mp hu).2.2.2.2.1
    rw [piece,term,eval_mul,eval_mul,fp_zero _ _ e,zero_mul,mul_zero]
  unfold Qary.poly
  split
  · have hm := Nat.div_pos hk hq
    rw [primeTotal,eval_add,primeTerm,eval_mul,pair,eval_sub,fp_zero _ _ hm,
      eval_mul,fp_zero _ _ hm,mul_zero,sub_zero,mul_zero,zero_add,eval_finsetSum]
    exact sum_eq_zero fun u hu => E u (mem_filter.mp hu).1
  · rw [total,eval_finsetSum]
    exact sum_eq_zero E

theorem finite_table {e : ℕ} (hg : 0 < g) (gk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (common : 1 < g.gcd q) :
    ∃ T : Finset ℕ, #T ≤ (k-q)/(g.gcd q).minFac ∧
      ∀ (n : ℕ) [NeZero n] (r : ZMod n), n.gcd k = g → g.gcd r.val = e →
        (necklaces q k r = restricted q k r ↔ n ∈ T) := by
  let P := Qary.poly g k q (ram e)
  have hc := ram_ne (Nat.minFac_prime common.ne') e
  have deg : P.natDegree = (k-q)/(g.gcd q).minFac + 1 := exact_degree hg gk hq hk common hc
  have hn : P ≠ 0 := by intro h;rw [h,natDegree_zero] at deg;exact Nat.succ_ne_zero _ deg.symm
  have z : (0 : ℤ) ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (origin hg (by omega) hk.le _))
  let s := (P.roots.toFinset.erase 0).filter fun a => 0 < a
  refine ⟨s.image (fun a => g*a.toNat),?_,?_⟩
  · refine card_image_le.trans (card_filter_le _ _ |>.trans ?_)
    rw [card_erase_of_mem z]
    have b := P.roots.toFinset_card_le
    have ee := Polynomial.card_roots' P
    exact (Nat.sub_le_sub_right (b.trans ee) 1).trans (by rw [deg,Nat.add_sub_cancel])
  · intro n inst r h1 h2
    have gn : g ∣ n := h1 ▸ Nat.gcd_dvd_left n k
    have ht := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) gn) hg
    rw [decision hq r,h1,h2]
    constructor
    · intro he
      refine mem_image.mpr ⟨((n/g:ℕ):ℤ),mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,
        Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)⟩,by omega⟩,?_⟩
      simp only [Int.toNat_natCast,Nat.mul_div_cancel' gn]
    · intro he
      obtain ⟨a,ha,ha'⟩ := mem_image.mp he
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      have hh := (mem_roots hn).mp (Multiset.mem_toFinset.mp (mem_erase.mp ha).2)
      rw [Nat.div_eq_of_eq_mul_right hg ha'.symm,Int.toNat_of_nonneg hp.le]
      exact hh

theorem bin_diag {a : ℕ} (ha : 0 < a) (A b : ℕ) :
    binSum A a b a = (A.multichoose a : ℤ) - b := by
  rw [binSum,Nat.div_self ha,sum_range_succ,sum_range_succ]
  simp [part,sub_eq_add_neg]

theorem exact_at (hq : 0 < q) (r : ZMod n) :
    (necklaces q q r : ℤ) - restricted q q r =
      (if n.gcd q ∣ r.val then ((n.gcd q):ℤ) else 0) - 1 := by
  let G := n.gcd q
  have gp : 0 < G := Nat.gcd_pos_of_pos_right _ hq
  have h (d : ℕ) (hd : d ∈ G.divisors) :
      block n q q d = (n:ℤ) - (if d=1 then (n:ℤ) else 0) := by
    have dg := (Nat.mem_divisors.mp hd).1
    have dn := dg.trans (Nat.gcd_dvd_left _ _)
    have dq := dg.trans (Nat.gcd_dvd_right _ _)
    have dp := Nat.pos_of_dvd_of_pos dq hq
    have a := Nat.div_pos (Nat.le_of_dvd hq dq) dp
    split_ifs with e
    · subst d; simp [block]
    have lt : q/d < q := Nat.div_lt_self hq (by omega)
    simp only [block,Nat.gcd_eq_left dq,Nat.div_mul_cancel dn,bin_short lt,bin_diag a]
    ring
  have ram_sum : ∑ d ∈ G.divisors, ram r.val d = if G ∣ r.val then (G:ℤ) else 0 := by
    rw [← Nat.cons_self_properDivisors gp.ne',sum_cons,ram_rec]
    ring
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne n))
  rw [formula q hq r,arith]
  change ∑ d ∈ G.divisors, _ = _ * ((if G ∣ r.val then (G:ℤ) else 0) - 1)
  rw [sum_congr rfl (fun d hd => congrArg ((ram r.val d) * ·) (h d hd))]
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',
    if_pos (show 1 ∈ G.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,gp.ne'⟩),ram_one,one_mul]
  rw [← sum_mul,ram_sum]
  split <;> ring

theorem at_boundary (hq : 0 < q) (r : ZMod n) :
    necklaces q q r = restricted q q r ↔ n.gcd q = 1 := by
  rw [← Int.ofNat_inj,← sub_eq_zero,exact_at hq r]
  split_ifs with h
  · omega
  · have ne : n.gcd q ≠ 1 := fun e => h (by rw [e];exact one_dvd _)
    omega

theorem exact_listing {e : ℕ} (hg : 0 < g) (gk : g ∣ k) (hq : 2 < q) (hk : q < k)
    (common : 1 < g.gcd q) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ Qary.order g k q + 1 ∧
      0 < (eval (-(a : ℤ)) (Qary.poly g k q (ram e))).natAbs ∧
      ∀ (n : ℕ) [NeZero n] (r : ZMod n), n.gcd k = g → g.gcd r.val = e →
        (necklaces q k r = restricted q k r ↔
          n/g + a ∣ (eval (-(a : ℤ)) (Qary.poly g k q (ram e))).natAbs ∧
          eval ((n/g:ℕ):ℤ) (Qary.poly g k q (ram e)) = 0) := by
  obtain ⟨a,lo,hi,nz,h⟩ := criterion hg gk hq hk common (ram_ne (Nat.minFac_prime common.ne') e)
  refine ⟨a,lo,hi,nz,?_⟩
  intro n inst r h1 h2
  have gn : g ∣ n := h1 ▸ Nat.gcd_dvd_left n k
  rw [to_gap k hq r,h1,h2]
  exact h _ (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) gn) hg)

end Circular
end
set_option linter.unusedSectionVars false
open Polynomial Finset
noncomputable section
namespace Circular
variable {n : ℕ} [NeZero n] {q : ℕ}

theorem at6 (r : ZMod 6) : necklaces 3 6 r = restricted 3 6 r ↔ 2 ∣ r.val := by
  rw [decide_equality 6 (by decide : 0 < 3)]
  have l : ∀ i : Fin 6, arith 6 6 3 i.val = 0 ↔ 2 ∣ i.val := by
    intro i
    have d : Nat.divisors 6 = {1,2,3,6} := by decide +kernel
    have p : Nat.properDivisors 6 = {1,2,3} := by decide +kernel
    simp [arith,Nat.gcd_self,d,ram_rec _ 6,p,ram_prime Nat.prime_two,ram_prime Nat.prime_three]
    simp only [block,binSum,part,Nat.multichoose_eq,Nat.choose_eq_descFactorial_div_factorial]
    fin_cases i <;> decide +kernel
  exact l ⟨r.val,r.val_lt⟩

end Circular
end
#print axioms Circular.spectrum
#print axioms Circular.burnside
#print axioms Circular.cycle_count
#print axioms Circular.block_coeff
#print axioms Circular.formula
#print axioms Circular.short_case
#print axioms Circular.coprime_case
#print axioms Circular.at_boundary
#print axioms Circular.decision
#print axioms Circular.exact_listing
#print axioms Circular.finite_table
#print axioms Circular.all_residues
#print axioms Circular.at6
#print axioms Circular.at666
#print axioms Circular.at5061
#print axioms Circular.counterexample
