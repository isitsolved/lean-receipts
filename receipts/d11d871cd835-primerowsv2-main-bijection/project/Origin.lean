import Digits
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
noncomputable section
namespace Rows
open Finset Wheel
variable {p : ℕ} [Fact p.Prime]
abbrev Vec (p : ℕ) (α : Type) := ZMod p → α
def turn {n : ℕ} {α : Type} (t : ZMod n) (x : Vec n α) : Vec n α := fun i => x (t+i)
def Cyc {n : ℕ} {α : Type} (x y : Vec n α) := ∃ t, turn t x = y
def Flat {n : ℕ} {α : Type} (x : Vec n α) := ∀ i, x i = x 0
section
variable {n : ℕ} {α : Type} (x y z : Vec n α)
@[simp] theorem turn0 : turn 0 x = x := by ext; simp [turn]
theorem turnadd (s t : ZMod n) : turn s (turn t x) = turn (t+s) x := by
  funext i; simp [turn,add_assoc]
theorem turns {R : Type} [AddCommMonoid R] [NeZero n] (t : ZMod n) (a : Vec n R) :
    ∑ i, turn t a i = ∑ i, a i := Equiv.sum_comp (Equiv.addLeft t) a
theorem sumN {R : Type} [AddCommMonoid R] [NeZero n] (f : Vec n R) :
    ∑ i ∈ range n, f i = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i)]
  refine Eq.trans ?_ ((ZMod.finEquiv n).toEquiv.sum_comp f)
  apply sum_congr rfl
  intro i _
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ => rfl
theorem cyc_refl : Cyc x x := ⟨0,turn0 x⟩
theorem Cyc.symm {x y : Vec n α} (e : Cyc x y) : Cyc y x := by
  obtain ⟨t,rfl⟩ := e
  exact ⟨-t, by rw [turnadd, add_neg_cancel, turn0]⟩
theorem Cyc.trans {x y z : Vec n α} (e : Cyc x y) (f : Cyc y z) : Cyc x z := by
  obtain ⟨t,rfl⟩ := e
  obtain ⟨s,rfl⟩ := f
  exact ⟨t+s,(turnadd x s t).symm⟩
theorem Cyc.eq_of_flat {x y : Vec n α} (e : Cyc x y) (h : Flat x) : x = y := by
  obtain ⟨t,rfl⟩ := e
  funext i
  exact (h i).trans (h (t+i)).symm
end

abbrev Dig (p : ℕ) := Vec p (ZMod p)
def stream (w : Dig p) : Seq p := fun i => w i
def cf (w : Dig p) := jet (stream w)
theorem cyclic (w : Dig p) (i : ℕ) : stream w (i+p) = stream w i := by simp [stream]
theorem high (w : Dig p) : cf w (p-1) = ∑ i, w i := by
  unfold cf jet level
  rw [topDigit]
  simpa only [zero_add,stream] using sumN w
theorem coeff_turn (w : Dig p) (t : ZMod p) (i : ℕ) :
    cf (turn t w) i = level (stream w) i t.val := by
  have e : stream (turn t w) = fun j => stream w (t.val+j) := by
    funext j
    simp [stream, turn]
  unfold cf jet
  rw [e, rotateLevel, Nat.add_zero]
theorem inj_cf {w v : Dig p} (h : cf w = cf v) : w = v := by
  have e := (jetsEquiv (p:=p)).1 h
  funext i
  simpa [stream] using congrFun e i.val

def Normal (w : Dig p) (j : ℕ) :=
  j+1 < p ∧ cf w j = 0 ∧ cf w (j+1) ≠ 0 ∧ ∀ i, j+1 < i → cf w i = 0
theorem levelRaise (w : Seq p) {k i : ℕ} (h : level w k = 0) (hi : k ≤ i) :
    level w i = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold level at h ⊢
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]
theorem normalizeLow (w : Dig p) (h : ¬ Flat w) : ∃ t j, Normal (turn t w) j := by
  have nc : ∃ i, stream w i ≠ stream w 0 := by
    unfold Flat at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i.val,by simpa [stream]⟩
  obtain ⟨j,hj,hz,hn,t,ht,_⟩ := topExists (stream w) (cyclic w) nc
  refine ⟨t,j,hj,(coeff_turn w t j).trans ht,?_,?_⟩
  · rw [coeff_turn, fixed _ _ hz]
    intro he
    exact hn (funext fun i => (fixed _ _ hz i).trans he)
  · intro i hi
    rw [coeff_turn,levelRaise _ hz hi]
    rfl

def Front (p : ℕ) := {a : Seq p // ∀ i, p-2 ≤ i → a i = 0}
def nilF : Front p := ⟨0,fun _ _ => rfl⟩
def front (w : Dig p) (j : ℕ) : Front p :=
  ⟨fun i => if i < p-2 then if i < j then cf w i else cf w (i+1) else 0,
    fun _ hi => if_neg (not_lt.mpr hi)⟩
theorem front_end {j : ℕ} {w : Dig p} (h : Normal w j) (i : ℕ) (hi : j < i) :
    (front w j).val i = 0 := by
  simp only [front]
  split
  · rw [if_neg (by omega), h.2.2.2 _ (by omega)]
  · rfl
theorem front_live {j : ℕ} {w : Dig p} (h : Normal w j) (hj : j < p-2) :
    (front w j).val j ≠ 0 := by
  simpa [front,hj] using h.2.2.1
theorem front_zero {j : ℕ} {w : Dig p} (h : Normal w j) (hz : (∑ i, w i) = 0) :
    front w j ≠ nilF := by
  have hj : j < p-2 := by
    have := h.1
    by_contra hn
    have he : j+1=p-1 := by omega
    exact h.2.2.1 (by rw [he,high,hz])
  intro he
  exact front_live h hj (by rw [he]; rfl)
theorem recover_index {j k : ℕ} {w v : Dig p} (h : Normal w j) (g : Normal v k)
    (s : (∑ i,w i) = ∑ i,v i) (e : front w j = front v k) : j = k := by
  have aux {a b : ℕ} {u t : Dig p} (ha : Normal u a) (hb : Normal t b)
      (hs : (∑ i,u i) = ∑ i,t i) (eq : front u a = front t b) : a ≤ b := by
    by_contra! hlt
    have := ha.1
    by_cases h' : a < p-2
    · exact front_live ha h' (by rw [eq]; exact front_end hb a hlt)
    · apply ha.2.2.1
      rw [show a+1=p-1 by omega, high, hs, ← high]
      exact hb.2.2.2 _ (by omega)
  exact le_antisymm (aux h g s e) (aux g h s.symm e.symm)
theorem recover_normal {j k : ℕ} {w v : Dig p} (h : Normal w j) (g : Normal v k)
    (s : (∑ i,w i) = ∑ i,v i) (e : front w j = front v k) : w = v := by
  obtain rfl := recover_index h g s e
  have hj := h.1
  apply inj_cf
  funext i
  have eq (a : ℕ) := congrArg (fun c : Front p => c.val a) e
  by_cases hi : i < j
  · simpa [front,hi,show i < p-2 by omega] using eq i
  by_cases hj' : i = j
  · rw [hj', h.2.1,g.2.1]
  by_cases he : i = p-1
  · rw [he,high,high,s]
  by_cases gt : j+1 < i
  · rw [h.2.2.2 i gt,g.2.2.2 i gt]
  have lt : j < p-2 := by omega
  rw [show i=j+1 by omega]
  simpa [front,lt] using eq j

def padded (u : Front p) (i : ℕ) : ZMod p := if i=p-1 then 1 else u.val i
def showF (u : Front p) : Dig p := fun i => decode (padded u) i.val 0
theorem showF_stream (u : Front p) (i : ℕ) :
    stream (showF u) i = decode (padded u) i 0 := by
  have hp := (Fact.out : p.Prime).pos
  have h : ∀ i ≥ p, padded u i = 0 := by
    intro i hi
    rw [padded,if_neg (by omega), u.property i (by omega)]
  have per := unpackPeriodic _ h
  have e (x k : ℕ) : decode (padded u) (x+p*k) 0 = decode (padded u) x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
  unfold stream showF
  rw [ZMod.val_natCast]
  simpa only [Nat.mod_add_div] using (e (i%p) (i/p)).symm
theorem showF_cf (u : Front p) : cf (showF u) = padded u := by
  unfold cf
  rw [funext (showF_stream u)]
  funext i
  exact triangleWrite (padded u) 0 i
theorem showF_sum (u : Front p) : ∑ i,showF u i = 1 := by
  rw [← high, showF_cf, padded, if_pos rfl]
theorem showF_unique (u v : Front p) (t : ZMod p)
    (e : turn t (showF u) = showF v) : t = 0 ∧ u = v := by
  have hp := (Fact.out : p.Prime).two_le
  have r (w : Front p) : cf (showF w) (p-2) = 0 := by
    rw [showF_cf,padded,if_neg (by omega), w.property _ le_rfl]
  have ht := r v
  rw [← e, coeff_turn, affine _ _ (by rw [show p-2+2=p by omega]; exact vanish _ (cyclic _)),
    ZMod.natCast_zmod_val] at ht
  change cf (showF u) (p-2) + t * cf (showF u) (p-2+1) = 0 at ht
  rw [r, show p-2+1=p-1 by omega, high, showF_sum, zero_add,mul_one] at ht
  rw [ht,turn0] at e
  refine ⟨ht, Subtype.ext ?_⟩
  funext i
  by_cases h : i < p-2
  · have eq := congrFun (congrArg cf e) i
    rw [showF_cf,showF_cf,padded,padded,if_neg (by omega),if_neg (by omega)] at eq
    exact eq
  · rw [u.property _ (by omega),v.property _ (by omega)]

section
variable {α : Type} {n : ℕ}

theorem orbit_free {x : Vec p α} (hx : ¬ Flat x) {t : ZMod p}
    (ht : turn t x = x) : t = 0 := by
  by_contra hn
  apply hx
  have move (n : ℕ) (i : ZMod p) : x (n*t+i) = x i := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc,ih]
      exact congrFun ht i
  intro i
  have e := move (i/t).val 0
  rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hn, add_zero] at e

def chooseOrigin (x : Vec n α) : Vec n α :=
  Classical.choose (show ∃ y, Cyc x y from ⟨x,cyc_refl x⟩)
theorem origin_spec (x : Vec n α) : Cyc x (chooseOrigin x) :=
  Classical.choose_spec (show ∃ y, Cyc x y from ⟨x,cyc_refl x⟩)
theorem origin_eq {x y : Vec n α} (h : Cyc x y) : chooseOrigin x = chooseOrigin y := by
  have e : Cyc x = Cyc y := funext fun _ => propext ⟨h.symm.trans,h.trans⟩
  unfold chooseOrigin
  generalize_proofs a b
  congr

def originCode (t : ZMod p) (x : Vec p α) := turn t (chooseOrigin x)
theorem readOrigin {s t : ZMod p} {x y : Vec p α} (h : ¬ Flat x)
    (e : originCode s x = originCode t y) : s = t ∧ Cyc x y := by
  have hxy : Cyc x y := by
    have a : Cyc x (originCode s x) := (origin_spec x).trans ⟨s,rfl⟩
    rw [e] at a
    exact a.trans ((origin_spec y).trans ⟨t,rfl⟩).symm
  unfold originCode at e
  rw [← origin_eq hxy] at e
  have hx : ¬ Flat (chooseOrigin x) := fun f => h (by rwa [← (origin_spec x).symm.eq_of_flat f])
  have ee := congrArg (turn (-t)) e
  rw [turnadd,turnadd,add_neg_cancel,turn0] at ee
  exact ⟨sub_eq_zero.mp (orbit_free hx (by rwa [sub_eq_add_neg])), hxy⟩

abbrev W (p d : ℕ) := Vec p (ZMod d)
def total {d : ℕ} (x : W p d) := ∑ i,x i
theorem total_turn {d : ℕ} (t : ZMod p) (x : W p d) : total (turn t x) = total x := turns t x
theorem total_flat {d : ℕ} {x : W p d} (h : Flat x) : total x = p*x 0 := by
  unfold total
  rw [sum_congr rfl (fun i _ => h i),sum_const,card_univ,ZMod.card,nsmul_eq_mul]
theorem total_cyc {d : ℕ} {x y : W p d} (h : Cyc x y) : total x = total y := by
  obtain ⟨t,rfl⟩ := h
  exact (total_turn t _).symm

variable {d : ℕ} [NeZero d]
def adj (x : W p d) (q : ZMod d) : W p d :=
  fun i => x i + if i=0 then q-total x else 0
theorem adj_total (x : W p d) (q : ZMod d) : total (adj x q) = q := by
  simp [adj, total, sum_add_distrib]
theorem adj_other (x : W p d) (q : ZMod d) {i : ZMod p} (h : i ≠ 0) :
    adj x q i = x i := by simp [adj,h]

theorem total_ext {x y : W p d} (s : total x = total y)
    (e : ∀ i, i ≠ 0 → x i = y i) : x = y := by
  funext i
  by_cases hi : i = 0
  · subst i
    have m : (0 : ZMod p) ∈ univ := mem_univ _
    unfold total at s
    rw [← add_sum_erase _ _ m, ← add_sum_erase _ y m] at s
    exact add_right_cancel (s.trans (congrArg (fun z => y 0 + z)
      (sum_congr rfl fun j hj => (e j (mem_erase.mp hj).1).symm)))
  · exact e i hi

def down {a b : ℕ} (h : a ∣ b) := ZMod.castHom h (ZMod a)
def lo (x : ZMod (p*d)) := down (dvd_mul_right p d) x
def hi (x : ZMod (p*d)) : ZMod d := ↑(x.val/p)
def joinD (a : ZMod p) (b : ZMod d) : ZMod (p*d) := a.val + (p : ZMod (p*d))*b.val
theorem lo_join (a : ZMod p) (b : ZMod d) : lo (joinD a b) = a := by
  simp [lo,joinD]
theorem join_bound (a : ZMod p) (b : ZMod d) : a.val + p*b.val < p*d := by
  have e := Nat.mul_le_mul_left p (show b.val+1 ≤ d from b.val_lt)
  have := a.val_lt
  rw [Nat.mul_add,mul_one] at e
  omega
theorem hi_join (a : ZMod p) (b : ZMod d) : hi (joinD a b) = b := by
  unfold hi joinD
  rw [← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast_of_lt (join_bound a b),
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt a.val_lt,
    zero_add,ZMod.natCast_zmod_val]
theorem lo_val (x : ZMod (p*d)) : lo x = (x.val : ZMod p) := by
  have e := map_natCast (down (dvd_mul_right p d)) x.val
  rwa [ZMod.natCast_zmod_val] at e
theorem join_split (x : ZMod (p*d)) : joinD (lo x) (hi x) = x := by
  have h := Nat.div_lt_of_lt_mul x.val_lt
  unfold joinD hi
  rw [lo_val,ZMod.val_natCast,ZMod.val_natCast_of_lt h,← Nat.cast_mul,← Nat.cast_add,
    Nat.mod_add_div,ZMod.natCast_zmod_val]
end

section
variable {a b : ℕ} [NeZero a] [NeZero b]
def up (a : ℕ) {b : ℕ} (x : ZMod b) : ZMod (a*b) := a*(x.val : ZMod (a*b))
theorem up_nat (x : ℕ) : up a (x : ZMod b) = (a : ZMod (a*b)) * x := by
  unfold up
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left'
  rw [ZMod.val_natCast]
  exact Nat.mod_modEq _ _
theorem up_inj : Function.Injective (up a (b:=b)) := by
  intro x y he
  unfold up at he
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at he
  have t := Nat.ModEq.mul_left_cancel' (NeZero.ne a) he
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at t
  exact t
def upH (a b : ℕ) [NeZero a] [NeZero b] : ZMod b →+ ZMod (a*b) where
  toFun := up a
  map_zero' := by simp [up]
  map_add' x y := by
    have e := up_nat (a:=a) (b:=b) (x.val+y.val)
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_add,mul_add] at e
    exact e
theorem up_eq (x : ZMod b) : upH a b x = up a x := rfl
theorem up_sum {ι : Type} (s : Finset ι) (f : ι → ZMod b) :
    up a (∑ i ∈ s,f i) = ∑ i ∈ s, up a (f i) := map_sum (upH a b) f s
end

section
variable {d : ℕ} [NeZero d]
def low (x : W p (p*d)) : Dig p := fun i => lo (x i)
def upper (x : W p (p*d)) : W p d := fun i => hi (x i)
theorem low_total (x : W p (p*d)) :
    total (low x) = lo (total x) := by simp [low,total,lo,map_sum]
theorem split_val (x : W p (p*d)) (i : ZMod p) :
    x i = ((low x i).val : ZMod (p*d)) + up p (upper x i) :=
  (join_split (x i)).symm
theorem high_const (x : W p (p*d)) (hc : Flat (low x)) (h : total x = 0) :
    total (upper x) = -((low x 0).val : ZMod d) := by
  have e : up p (total (upper x) + ((low x 0).val : ZMod d)) = 0 := by
    change upH p d _ = _
    rw [map_add, up_eq, up_eq, up_nat, add_comm, ← h]
    unfold total
    rw [up_sum]
    conv => rhs; arg 2; ext i; rw [split_val x i,hc i]
    rw [sum_add_distrib, sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact eq_neg_iff_add_eq_zero.mpr (up_inj (a:=p) (e.trans (by simp [up])))
theorem upper_low_eq {x y : W p (p*d)} (h : low x = low y) (hu : upper x = upper y) :
    x = y := by
  funext i
  rw [split_val x i,split_val y i,h,hu]
def assemble (a : Front p) (v : W p d) : W p (p*d) :=
  adj (fun i => joinD (showF a i) (v i)) 1
theorem assemble_total (a : Front p) (v : W p d) : total (assemble a v) = 1 :=
  adj_total _ _
theorem assemble_low (a : Front p) (v : W p d) : low (assemble a v) = showF a := by
  apply total_ext
  · rw [low_total,assemble_total,lo,map_one]
    exact (showF_sum a).symm
  · intro i hi'
    unfold low assemble
    rw [adj_other _ _ hi', lo_join]
theorem assemble_read {a b : Front p} {v w : W p d}
    (e : Cyc (assemble a v) (assemble b w)) :
    a = b ∧ ∀ i, i ≠ 0 → v i = w i := by
  obtain ⟨t,ht⟩ := e
  have r : turn t (low (assemble a v)) = low (assemble b w) := congrArg low ht
  rw [assemble_low,assemble_low] at r
  obtain ⟨rfl,he⟩ := showF_unique a b t r
  rw [turn0] at ht
  refine ⟨he, fun i hi' => ?_⟩
  have q := congrFun ht i
  unfold assemble at q
  rw [adj_other _ _ hi',adj_other _ _ hi'] at q
  simpa only [hi_join] using congrArg hi q
end

section
variable {d : ℕ} [NeZero d]

def Fits (x : W p d) : Prop :=
  ∀ (h : p ∣ d), Flat (fun i => down h (x i)) → total x = 0 ∧ (Flat x → ∀ i, x i = 0)
structure Engine (p d : ℕ) [Fact p.Prime] where
  code : W p d → W p d
  hits (x) : total (code x) = 1
  read {x y} : Fits x → Fits y → total x = total y → Cyc (code x) (code y) → Cyc x y
  rigid {x} : Fits x → Flat (code x) → Flat x

theorem no_flat_one (hd : p ∣ d) {x : W p d} (e : total x = 1) : ¬ Flat x := by
  intro h
  rw [total_flat h] at e
  have he := congrArg (down hd) e
  rw [map_mul,map_one,map_natCast,ZMod.natCast_self,zero_mul] at he
  exact zero_ne_one he

def addAll (a : ZMod d) (x : W p d) : W p d := fun i => x i + a
theorem tot_add (a : ZMod d) (x : W p d) : total (addAll a x) = total x + p*a := by
  simp [total,addAll,sum_add_distrib,card_univ,ZMod.card,nsmul_eq_mul]
theorem cyc_add {a : ZMod d} {x y : W p d} (e : Cyc (addAll a x) (addAll a y)) :
    Cyc x y := by
  obtain ⟨t,ht⟩ := e
  exact ⟨t,funext fun i => add_right_cancel (congrFun ht i)⟩
def easyEngine (hd : ¬p ∣ d) : Engine p d :=
  let u := ((ZMod.isUnit_iff_coprime p d).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd)).unit
  { code := fun x => addAll (↑u⁻¹*(1-total x)) x
    hits := by
      intro x
      rw [tot_add]
      change total x + (u : ZMod d)*(↑u⁻¹*(1-total x)) = 1
      rw [← mul_assoc,Units.mul_inv,one_mul,add_comm,sub_add_cancel]
    read := by
      intro x y _ _ h e
      rw [h] at e
      exact cyc_add e
    rigid := by
      intro x _ h i
      exact add_right_cancel (h i) }

def Child (x : W p (p*d)) := Flat (low x)
theorem child_z {x : W p (p*d)} (h : Fits x) (a : Child x) :
    total x = 0 ∧ (Flat x → ∀ i,x i = 0) := h (dvd_mul_right _ _) a
theorem child_s {x : W p (p*d)} (h : Fits x) (a : Child x) :
    total (upper x) = -((low x 0).val : ZMod d) :=
  high_const x a (child_z h a).1

theorem child_ok {x : W p (p*d)} (h : Fits x) (a : Child x) : Fits (upper x) := by
  intro hd he
  have s := total_flat he
  have q : total (fun i => down hd (upper x i)) = down hd (total (upper x)) :=
    (map_sum _ _ _).symm
  rw [q,child_s h a,map_neg,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul] at s
  have z := neg_eq_zero.mp s
  refine ⟨by rw [child_s h a,z,ZMod.val_zero,Nat.cast_zero,neg_zero],?_⟩
  intro hf i
  have f : Flat x := by
    intro j
    rw [split_val x j,split_val x 0,show low x j = _ from a j,hf j]
  unfold upper
  rw [(child_z h a).2 f i]
  simp [hi]

def tail (eng : Engine p d) (x : W p (p*d)) :=
  originCode (low x 0) (eng.code (upper x))
theorem tail_sum (eng : Engine p d) (x : W p (p*d)) : total (tail eng x) = 1 := by
  unfold tail originCode
  rw [total_turn,← total_cyc (origin_spec _), eng.hits]
theorem tail_flat (eng : Engine p d) {x : W p (p*d)} (h : Fits x) (a : Child x)
    (e : Flat (eng.code (upper x))) : ∀ i, x i = 0 := by
  have f := eng.rigid (child_ok h a) e
  apply (child_z h a).2
  intro j
  rw [split_val x j,split_val x 0,show low x j = _ from a j, f j]

theorem tail_read (eng : Engine p d) {x y : W p (p*d)} (hx : Fits x) (hy : Fits y)
    (a : Child x) (b : Child y) (e : tail eng x = tail eng y) : Cyc x y := by
  have rel (z : W p (p*d)) : Cyc (eng.code (upper z)) (tail eng z) :=
    (origin_spec _).trans ⟨_,rfl⟩
  by_cases f : Flat (eng.code (upper x))
  · have eq := ((rel x).trans (e.symm ▸ (rel y).symm : Cyc (tail eng x) _)).eq_of_flat f
    have z := tail_flat eng hy b (by rwa [← eq])
    rw [show x = y from funext fun i => (tail_flat eng hx a f i).trans (z i).symm]
    exact cyc_refl _
  obtain ⟨l,c⟩ := readOrigin f e
  have s : total (upper x) = total (upper y) := by rw [child_s hx a,child_s hy b,l]
  obtain ⟨t,ht⟩ := eng.read (child_ok hx a) (child_ok hy b) s c
  refine ⟨t,upper_low_eq ?_ ht⟩
  funext i
  exact (a (t+i)).trans (l.trans (b i).symm)
end

section
variable {d : ℕ} [NeZero d]
def liveTurn (x : W p (p*d)) (h : ¬ Child x) := (normalizeLow (low x) h).choose
def liveIndex (x : W p (p*d)) (h : ¬ Child x) := (normalizeLow (low x) h).choose_spec.choose
def orient (x : W p (p*d)) (h : ¬ Child x) := turn (liveTurn x h) x
theorem live (x : W p (p*d)) (h : ¬ Child x) :
    Normal (low (orient x h)) (liveIndex x h) :=
  (normalizeLow (low x) h).choose_spec.choose_spec
theorem orient_total (x : W p (p*d)) (h : ¬ Child x) : total (orient x h) = total x :=
  total_turn _ _
def liveFront (x : W p (p*d)) (h : ¬ Child x) :=
  front (low (orient x h)) (liveIndex x h)
theorem live_ne {x : W p (p*d)} (h : ¬ Child x) (q : total x = 0) :
    liveFront x h ≠ nilF := by
  apply front_zero (live x h)
  change total (low (orient x h)) = 0
  rw [low_total,orient_total,q,lo,map_zero]

def liftEngine (eng : Engine p d) : Engine p (p*d) := by
  classical
  refine { code := fun x => if a : Child x then assemble nilF (tail eng x)
               else assemble (liveFront x a) (upper (orient x a))
           hits := ?_
           read := ?_
           rigid := ?_ }
  · intro x
    split <;> apply assemble_total
  · intro x y hx hy s e
    by_cases a : Child x <;> by_cases b : Child y
    · rw [dif_pos a, dif_pos b] at e
      exact tail_read eng hx hy a b (total_ext ((tail_sum eng x).trans
        (tail_sum eng y).symm) (assemble_read e).2)
    · rw [dif_pos a, dif_neg b] at e
      exact (live_ne b (s ▸ (child_z hx a).1) (assemble_read e).1.symm).elim
    · rw [dif_neg a, dif_pos b] at e
      exact (live_ne a (s.trans (child_z hy b).1) (assemble_read e).1).elim
    · rw [dif_neg a, dif_neg b] at e
      obtain ⟨eq,r⟩ := assemble_read e
      have so : total (orient x a) = total (orient y b) := by rw [orient_total,orient_total,s]
      have sl : total (low (orient x a)) = total (low (orient y b)) := by
        rw [low_total,low_total,so]
      have l := recover_normal (live x a) (live y b) sl eq
      have m : orient x a = orient y b := by
        apply total_ext so
        intro i hi
        rw [split_val (orient x a) i, split_val (orient y b) i,l,r i hi]
      have c : Cyc x (orient x a) := ⟨_,rfl⟩
      rw [m] at c
      exact c.trans (Cyc.symm ⟨_,rfl⟩)
  · intro x h g
    split at g <;> exact (no_flat_one (dvd_mul_right _ _) (assemble_total _ _) g).elim

def engine (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 0 < d) : Engine p d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    let _ : NeZero d := ⟨hd.ne'⟩
    by_cases h : p ∣ d
    · have eq := Nat.mul_div_cancel' h
      have hb : 0 < d/p := Nat.div_pos (Nat.le_of_dvd hd h) (Fact.out : p.Prime).pos
      let _ : NeZero (d/p) := ⟨hb.ne'⟩
      have lt : d/p < d := Nat.div_lt_self hd (Fact.out : p.Prime).one_lt
      exact Eq.mp (congrArg (fun i => Engine p i) eq) (liftEngine (ih _ lt hb))
    · exact easyEngine h
end

section
variable {d m : ℕ} [NeZero d] [NeZero m]

theorem total_lo_const (h : p ∣ d) (v : W p d) (f : Flat (fun i => down h (v i))) :
    ∃ c : ZMod d, total v = p*c := by
  have e := total_flat f
  change (∑ i,down h (v i)) = _ at e
  rw [← map_sum,ZMod.natCast_self,zero_mul] at e
  have z : ((total v).val : ZMod p) = 0 := by
    rw [← map_natCast (down h),ZMod.natCast_zmod_val]
    exact e
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp z
  exact ⟨k,by rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]⟩

def refDigit (f : ZMod d →+ ZMod m) (σ : ZMod (p*m)) (s : ZMod d) : ZMod d := by
  classical
  exact if h : ∃ c, σ = up p (f c) then h.choose else ↑(s.val/p)

def aligned (f : ZMod d →+ ZMod m) (σ : ZMod (p*m)) (v : W p d) :=
  addAll (-refDigit f σ (total v)) v

theorem project_up (a : ZMod m) :
    down (dvd_mul_left m p) (up p a) = (p : ZMod m)*a := by
  simp [up]
theorem smul_f (f : ZMod d →+ ZMod m) (x : ZMod d) (t : ℕ) :
    f ((t : ZMod d)*x) = (t : ZMod m)* f x := by rw [← nsmul_eq_mul, map_nsmul,nsmul_eq_mul]

theorem fits_aligned (f : ZMod d →+ ZMod m) (hf : Function.Injective f)
    (σ : ZMod (p*m)) (v : W p d)
    (h : down (dvd_mul_left m p) σ = f (total v))
    (hc : Flat v → σ = up p (f (v 0))) : Fits (aligned f σ v) := by
  intro hd he
  have hl : Flat (fun i => down hd (v i)) := by
    intro i
    have e := he i
    simp only [aligned,addAll,map_add] at e
    exact add_right_cancel e
  have heq : total v = (p : ZMod d) * refDigit f σ (total v) := by
    unfold refDigit
    split
    · rename_i hq
      apply hf
      rw [← h,smul_f,← project_up]
      exact congrArg (down (dvd_mul_left m p)) hq.choose_spec
    · obtain ⟨c,hc'⟩ := total_lo_const hd v hl
      have z : p ∣ (total v).val := by
        have q : down hd (total v) = 0 := by rw [hc', map_mul,map_natCast,ZMod.natCast_self,zero_mul]
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (down hd), ZMod.natCast_zmod_val]
        exact q
      rw [← Nat.cast_mul,Nat.mul_div_cancel' z,ZMod.natCast_zmod_val]
  constructor
  · rw [aligned,tot_add,mul_neg,← heq,add_neg_cancel]
  · intro g i
    have fv : Flat v := fun j => add_right_cancel (g j)
    have hq : ∃ c, σ = up p (f c) := ⟨v 0,hc fv⟩
    have eq := hf (up_inj (a:=p) (hq.choose_spec.symm.trans (hc fv)))
    rw [aligned,addAll,refDigit,dif_pos hq,eq,fv i,add_neg_cancel]

structure Bridge (f : ZMod d →+ ZMod m) (σ : ZMod (p*m)) (v z : W p d) : Prop where
  proj : down (dvd_mul_left m p) σ = f (total v)
  fixed : Flat v → σ = up p (f (v 0))
  image : z = (engine p d (NeZero.pos _)).code (aligned f σ v)

theorem bridge_sum {f : ZMod d →+ ZMod m} {σ : ZMod (p*m)} {v z : W p d}
    (b : Bridge f σ v z) : total z = 1 := by rw [b.image]; apply Engine.hits

theorem bridge_flat {f : ZMod d →+ ZMod m} (hf : Function.Injective f)
    {σ : ZMod (p*m)} {v z : W p d} (b : Bridge f σ v z) (hz : Flat z) : Flat v := by
  rw [b.image] at hz
  have e := Engine.rigid _ (fits_aligned f hf σ v b.proj b.fixed) hz
  exact fun i => add_right_cancel (e i)

theorem bridge_read {f : ZMod d →+ ZMod m} (hf : Function.Injective f)
    {σ : ZMod (p*m)} {v w z z' : W p d}
    (b : Bridge f σ v z) (c : Bridge f σ w z') (e : Cyc z z') : Cyc v w := by
  have eq := hf (b.proj.symm.trans c.proj)
  rw [b.image,c.image] at e
  have s : total (aligned f σ v) = total (aligned f σ w) := by
    rw [aligned,aligned,tot_add,tot_add,eq]
  have r := Engine.read _ (fits_aligned f hf σ v b.proj b.fixed)
    (fits_aligned f hf σ w c.proj c.fixed) s e
  unfold aligned at r
  rw [eq] at r
  exact cyc_add r
end

end Rows
end

