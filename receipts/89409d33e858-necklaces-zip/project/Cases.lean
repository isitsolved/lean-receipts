import Fourier
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
set_option linter.unusedSectionVars false
namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

theorem shifted (A : Sub n k) (r : ℕ) :
    admissible A (r : ZMod n) ↔ r ≡ k.choose 2 [MOD freq A] := by
  rw [admiss_iff,mul_sub,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  have e : ∀ a b, a ≡ b [MOD n] ↔ a ≡ b [MOD per A * freq A] := by
    intro a b; rw [pf]
  rw [e]
  exact ⟨Nat.ModEq.mul_left_cancel' (per_pos A).ne',Nat.ModEq.mul_left' _⟩

theorem twice (m : ℕ) : 2 * m.choose 2 = m * (m-1) := by
  have e := Nat.descFactorial_eq_factorial_mul_choose m 2
  rw [Nat.factorial_two] at e
  rw [← e]
  simp [Nat.descFactorial_succ,mul_comm]
theorem twiceDvd {m d : ℕ} (a : d ∣ m) : d ∣ 2 * m.choose 2 := by
  rw [twice]; exact dvd_mul_of_dvd_left a _
theorem twiceR {m d r : ℕ} (a : d ∣ m) (b : r ≡ m.choose 2 [MOD d]) : d ∣ 2 * r :=
  ((b.mul_left 2).dvd_iff (dvd_refl _)).mpr (twiceDvd a)

theorem oddT {m d : ℕ} (a : d ∣ m) (b : ¬2 ∣ m) : d ∣ m.choose 2 := by
  rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),twice,mul_comm 2 d]
  exact Nat.mul_dvd_mul a (by omega)

theorem evenT {m d : ℕ} (b : 2*d ∣ m) : d ∣ m.choose 2 := by
  rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),twice]
  exact dvd_mul_of_dvd_left b _

theorem sameV {d m : ℕ} (a : d ∣ m) (b : ¬d ∣ m.choose 2) :
    m ≠ 0 ∧ m.factorization 2 = d.factorization 2 := by
  have hm : m ≠ 0 := by intro e; subst m; simp at b
  refine ⟨hm,?_⟩
  obtain ⟨u,rfl⟩ := a
  obtain ⟨hd,hu⟩ := mul_ne_zero_iff.mp hm
  have odd : ¬2 ∣ u := fun h => b (evenT (by rw [mul_comm 2 d]; exact Nat.mul_dvd_mul (dvd_refl _) h))
  rw [Nat.factorization_mul hd hu,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def ABC (n k : ℕ) := Odd n ∨ Odd k ∨ k = 0 ∨ n.factorization 2 < k.factorization 2
def conditions (n k r : ℕ) := ABC n k ∨
    (r ≠ 0 ∧ r.factorization 2 + 2 ≤ k.factorization 2) ∨
    (k = n ∧ Even n ∧ r ≠ 0 ∧ r ≠ n/2)

theorem v_le {d m : ℕ} (a : d ∣ m) (hm : m ≠ 0) : d.factorization 2 ≤ m.factorization 2 :=
  (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hm a) hm).mpr a 2

theorem plain (A : Sub n k) (p : ABC n k) : freq A ∣ k.choose 2 := by
  rcases p with hn|hk|hk|p
  · have odd : ¬2 ∣ freq A := fun h => (Nat.not_even_iff_odd.mpr hn)
      (even_iff_two_dvd.mpr (h.trans (freq_dvd A)))
    exact (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd]))).dvd_of_dvd_mul_left
      (twiceDvd (freq_weight A))
  · exact oddT (freq_weight A) (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hk)
  · subst k; simp
  · by_contra h
    rw [(sameV (freq_weight A) h).2] at p
    exact (not_lt_of_ge (v_le (freq_dvd A) (NeZero.ne _))) p

theorem full (A : Sub n n) : freq A = n := by
  have u (B : Sub n n) := Finset.eq_univ_of_card B.val (by rw [ZMod.card,B.property])
  have e : rot (1 : ZMod n) A = A := Subtype.ext ((u _).trans (u _).symm)
  have f : per A ∣ 1 := (per_iff A 1).mp (by simpa)
  rw [freq,Nat.eq_one_of_dvd_one f,Nat.div_one]

theorem unshift {r : ℕ} (A : Sub n k) (hr : r < n) (p : conditions n k r) :
    admissible A (r : ZMod n) ↔ freq A ∣ r := by
  rw [shifted]
  by_cases a : freq A ∣ k.choose 2
  · exact ⟨fun e => (e.dvd_iff (dvd_refl _)).mpr a, fun b =>
      (Nat.modEq_zero_iff_dvd.mpr b).trans (Nat.modEq_zero_iff_dvd.mpr a).symm⟩
  suffices q : ¬freq A ∣ 2*r from
    iff_of_false (fun h => q (twiceR (freq_weight A) h)) (fun h => q (dvd_mul_of_dvd_right h _))
  intro e
  rcases p with u|⟨b,c⟩|⟨hk,_,b,c⟩
  · exact a (plain A u)
  · have t := v_le e (mul_ne_zero (by decide : 2 ≠ 0) b)
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) b,Finsupp.add_apply,Nat.prime_two.factorization_self,
      ← (sameV (freq_weight A) a).2] at t
    omega
  · subst k; rw [full] at e
    obtain ⟨j,hj⟩ := e
    have lj : j < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left n h
      omega
    interval_cases j <;> simp at hj <;> omega

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

theorem oddShift {m : ℕ} (a : 2 ∣ m) : 1 ≡ m.choose 2 [MOD 2] ↔ m % 4 = 2 := by
  obtain ⟨j,rfl⟩ := a
  have t := twice (2*j)
  rw [mul_assoc] at t
  have z := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) t
  rw [z]
  unfold Nat.ModEq
  by_cases hj : j = 0
  · subst j; decide
  · rw [Nat.mul_mod]
    have q : (2*j-1)%2=1 := by omega
    rw [q,mul_one,Nat.mod_mod]
    omega

theorem one_iff (A : Sub n k) : admissible A 1 ↔
    freq A = 1 ∨ (freq A = 2 ∧ Even n ∧ k%4 = 2) := by
  have p := shifted A 1
  rw [Nat.cast_one] at p
  rw [p]
  constructor
  · intro h
    have q := twiceR (freq_weight A) h
    rw [mul_one,Nat.dvd_prime Nat.prime_two] at q
    rcases q with u|u
    · exact Or.inl u
    · have a := freq_weight A
      have b := freq_dvd A
      rw [u] at a b h
      exact Or.inr ⟨u,even_iff_two_dvd.mpr b,(oddShift a).mp h⟩
  · rintro (e|⟨e,_,m⟩)
    · rw [e]; simp [Nat.ModEq,Nat.mod_one]
    · rw [e]; exact (oddShift (by omega)).mpr m

abbrev N (n k : ℕ) [NeZero n] := {A : Sub n k // rep A = A}
abbrev Nr (n k r : ℕ) [NeZero n] := {A : Sub n k // rep A = A ∧ freq A ∣ r}
abbrev L (n k : ℕ) [NeZero n] := {A : Sub n k // rep A = A ∧ freq A = 1}

def problem64 (M : Matching ζ n k) {r : ℕ} (hr : r < n) (p : conditions n k r) :
    Fiber k (r : ZMod n) ≃ Nr n k r :=
  (bij M r).trans (Equiv.subtypeEquivRight fun A => and_congr_right' (unshift A hr p))
def problem62 (M : Matching ζ n k) (p : ABC n k) : Fiber k (0 : ZMod n) ≃ N n k :=
  (bij M 0).trans (Equiv.subtypeEquivRight fun A => by
    have e := (unshift A (NeZero.pos n) (Or.inl p)).mpr (dvd_zero _)
    rw [Nat.cast_zero] at e
    exact and_iff_left e)
def problem22 (M : Matching ζ n k) (p : Odd n) : Fiber k (0 : ZMod n) ≃ N n k :=
  problem62 M (Or.inl p)

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}
variable {m l : ℕ} [NeZero m]

def reduce (e : n = 2*m) := ZMod.castHom (show m ∣ n by rw [e]; exact dvd_mul_left _ _) (ZMod m)
def pull (e : n = 2*m) (s : Finset (ZMod m)) := Finset.univ.filter fun a : ZMod n => reduce e a ∈ s
@[simp] theorem mem_pull (e : n = 2*m) (s : Finset (ZMod m)) (a : ZMod n) :
    a ∈ pull e s ↔ reduce e a ∈ s := by simp [pull]
theorem reduce_val (e : n = 2*m) (a : ZMod n) :
    (reduce e a).val = a.val % m := by
  have p := map_natCast (reduce e) a.val
  rw [ZMod.natCast_zmod_val] at p
  rw [p,ZMod.val_natCast]

theorem pull_card (e : n = 2*m) (s : Finset (ZMod m)) :
    (pull e s).card = 2 * s.card := by
  let f : ZMod n → ZMod m × Fin 2 := fun a => (reduce e a,
    ⟨a.val / m,(Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by have := a.val_lt; omega)⟩)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [ZMod.card,Fintype.card_prod,ZMod.card,Fintype.card_fin,mul_comm,e]⟩
    intro a b h
    have u := congrArg (fun p => (Prod.fst p).val) h
    have v := congrArg (fun p => (Prod.snd p).val) h
    simp only [f,reduce_val] at u v
    apply ZMod.val_injective
    have z := Nat.mod_add_div a.val m
    rw [u,v,Nat.mod_add_div] at z
    exact z.symm
  have w : (pull e s).card = (s ×ˢ (Finset.univ : Finset (Fin 2))).card := by
    refine Finset.card_bij (fun a _ => f a) ?_ (fun _ _ _ _ h => hf.1 h) ?_
    · intro a ha; exact Finset.mem_product.mpr ⟨(mem_pull _ _ _).mp ha,Finset.mem_univ _⟩
    · intro b hb
      obtain ⟨a,rfl⟩ := hf.2 b
      exact ⟨a,(mem_pull _ _ _).mpr (Finset.mem_product.mp hb).1,rfl⟩
  rw [w,Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}
variable {m l : ℕ} [NeZero m]

def twin (e : n = 2*m) (g : k = 2*l) (B : Sub m l) : Sub n k :=
  ⟨pull e B.val, by rw [pull_card,B.property,g]⟩
theorem twin_inj (e : n = 2*m) (g : k = 2*l) : Function.Injective (twin e g) := by
  intro B D eq
  apply Subtype.ext; ext b
  obtain ⟨a,rfl⟩ : ∃ a, reduce e a = b := ZMod.castHom_surjective _ b
  rw [← mem_pull,← mem_pull]
  exact Iff.of_eq (congrArg (fun A => a ∈ A.val) eq)
theorem rot_twin (e : n = 2*m) (g : k = 2*l) (B : Sub m l) (t : ZMod n) :
    rot t (twin e g B) = twin e g (rot (reduce e t) B) := by
  apply Subtype.ext; ext a
  simp only [mem_rot,twin,mem_pull]
  constructor
  · rintro ⟨b,hb,rfl⟩; exact ⟨_,hb,(map_add _ _ _).symm⟩
  · rintro ⟨b,hb,eq⟩; exact ⟨a-t,by rw [map_sub,← eq,add_sub_cancel_right]; exact hb,sub_add_cancel _ _⟩
theorem twin_per (e : n = 2*m) (g : k = 2*l) (B : Sub m l) :
    per (twin e g B) = per B := by
  have p (j : ℕ) : per (twin e g B) ∣ j ↔ per B ∣ j := by
    rw [← per_iff,← per_iff,rot_twin,map_natCast,(twin_inj _ _).eq_iff]
  exact Nat.dvd_antisymm ((p _).mpr (dvd_refl _)) ((p _).mp (dvd_refl _))
theorem twin_freq (e : n = 2*m) (g : k = 2*l) (B : Sub m l) :
    freq (twin e g B) = 2 * freq B := by
  apply Nat.eq_of_mul_eq_mul_left (per_pos (twin e g B))
  rw [pf,twin_per,mul_left_comm,pf,e]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}
variable {m l : ℕ} [NeZero m]

theorem twin_onto (e : n = 2*m) (g : k = 2*l) {A : Sub n k} (h : freq A = 2) :
    ∃ B : Sub m l, twin e g B = A := by
  let s := A.val.image (reduce e)
  have p : per A = m := by
    have q := pf A; rw [h] at q; omega
  have v : pull e s = A.val := by
    ext a
    rw [mem_pull,show s = _ from rfl,Finset.mem_image]
    constructor
    · rintro ⟨b,hb,hba⟩
      have z : reduce e (a-b) = 0 := by rw [map_sub,hba,sub_self]
      have f : rot (a-b) A = A := by
        have u := reduce_val e (a-b)
        rw [z,ZMod.val_zero] at u
        have q := (per_iff A (a-b).val).mpr (by rw [p]; exact Nat.dvd_of_mod_eq_zero u.symm)
        rwa [ZMod.natCast_zmod_val] at q
      have ha := (mem_rot (a-b) a A).mpr ⟨b,hb,add_sub_cancel _ _⟩
      rwa [f] at ha
    · intro ha; exact ⟨a,ha,rfl⟩
  have c := pull_card e s
  rw [v,A.property,g] at c
  exact ⟨⟨s,by omega⟩,Subtype.ext v⟩

abbrev D (n k : ℕ) [NeZero n] := {A : Sub n k // rep A = A ∧ freq A = 2}
def doubleL (e : n = 2*m) (g : k = 2*l) (B : L m l) : D n k :=
  ⟨rep (twin e g B.val),rep_rep _,by rw [freq_rep,twin_freq,B.property.2,mul_one]⟩
theorem doubleL_bij (e : n = 2*m) (g : k = 2*l) : Function.Bijective (doubleL e g) := by
  constructor
  · intro B C h
    have a : rep (twin e g B.val) = rep (twin e g C.val) := congrArg Subtype.val h
    have u := offset_spec (twin e g B.val)
    rw [a] at u
    let t := offset (twin e g B.val) - offset (twin e g C.val)
    have z : rot t (twin e g C.val) = twin e g B.val := by
      calc
        _ = rot t (rot (offset (twin e g C.val)) (rep (twin e g C.val))) := congrArg _ (offset_spec _).symm
        _ = _ := by rw [← rot_add,show t = _ from rfl,sub_add_cancel,u]
    rw [rot_twin,(twin_inj _ _).eq_iff] at z
    have v := congrArg rep z
    rw [rep_rot,C.property.1,B.property.1] at v
    exact Subtype.ext v.symm
  · intro A
    obtain ⟨B,h⟩ := twin_onto e g A.property.2
    have z := twin_freq e g B
    rw [h,A.property.2] at z
    refine ⟨⟨rep B,rep_rep B,by rw [freq_rep]; omega⟩,?_⟩
    apply Subtype.ext
    change rep (twin e g (rep B)) = A.val
    obtain ⟨a,ha⟩ : ∃ a, reduce e a = offset B := ZMod.castHom_surjective _ _
    have q := rep_rot (twin e g (rep B)) a
    rw [rot_twin,ha,offset_spec,h,A.property.1] at q
    exact q.symm

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}
variable {m l : ℕ} [NeZero m]

def ordinary (M : Matching ζ n k) (p : ¬(Even n ∧ k%4 = 2)) :
    Fiber k (1 : ZMod n) ≃ L n k :=
  (bij M 1).trans (Equiv.subtypeEquivRight fun A => by rw [one_iff]; simp [p])

def splitOne (p : Even n ∧ k%4 = 2) : Orbits k (1 : ZMod n) ≃ L n k ⊕ D n k := by
  let P := fun A : Sub n k => rep A = A ∧ admissible A 1
  let Q := fun A : Sub n k => freq A = 1
  refine (Equiv.sumCompl (fun A : Subtype P => Q A.val)).symm.trans (Equiv.sumCongr ?_ ?_)
  · refine (Equiv.subtypeSubtypeEquivSubtypeInter P Q).trans (Equiv.subtypeEquivRight ?_)
    intro A
    simp only [P,Q,one_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Or.inl h.2⟩,h.2⟩⟩
  · refine (Equiv.subtypeSubtypeEquivSubtypeInter P (fun A => ¬Q A)).trans (Equiv.subtypeEquivRight ?_)
    intro A
    simp only [P,Q,one_iff]
    exact ⟨fun h => ⟨h.1.1,(h.1.2.resolve_left h.2).1⟩,fun h =>
      ⟨⟨h.1,Or.inr ⟨h.2,p⟩⟩,by rw [h.2]; decide⟩⟩

def exceptional (M : Matching ζ n k) (e : n = 2*m) (g : k = 2*l) (p : k%4 = 2) :
    Fiber k (1 : ZMod n) ≃ L n k ⊕ L m l :=
  ((bij M 1).trans (splitOne ⟨⟨m,by omega⟩,p⟩)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective _ (doubleL_bij e g)).symm)

def Lplus (n k : ℕ) [NeZero n] : Type :=
  if hp : Even n ∧ k%4 = 2 then
    (letI : NeZero (n/2) := ⟨by have := NeZero.pos n; have := even_iff_two_dvd.mp hp.1; omega⟩
     L n k ⊕ L (n/2) (k/2))
  else L n k
def problem63 (M : Matching ζ n k) (hn : 2 ≤ n) : Fiber k (1 : ZMod n) ≃ Lplus n k := by
  unfold Lplus
  split
  · rename_i p
    have := even_iff_two_dvd.mp p.1
    letI : NeZero (n/2) := ⟨by omega⟩
    exact exceptional (m := n/2) (l := k/2) M (by omega) (by have := p.2; omega) p.2
  · exact ordinary M (by assumption)

end
end Necklace
