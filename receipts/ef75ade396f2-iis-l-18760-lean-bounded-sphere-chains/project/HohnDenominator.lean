import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

namespace HohnDenominator
open Finset

/-- The denominator of a sum cannot acquire a prime absent from all summands. -/
private theorem avoids_sum {I : Type*} (S : Finset I) (a : I → ℚ)
    {p : ℕ} (hp : p.Prime) (h : ∀ i ∈ S, ¬p ∣ (a i).den) :
    ¬p ∣ (∑ i ∈ S, a i).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x S hx ih =>
    rw [sum_insert hx]
    intro hbad
    rcases hp.dvd_mul.mp (hbad.trans (Rat.add_den_dvd _ _)) with h₁ | h₂
    · exact h x (mem_insert_self ..) h₁
    · exact ih (fun i hi => h i (mem_insert_of_mem hi)) h₂

private theorem div_den_dvd (a : ℤ) (r : ℕ) : ((a:ℚ) / r).den ∣ r := by
  have h := Rat.den_dvd a (r:ℤ)
  rw [Rat.divInt_eq_div] at h
  exact_mod_cast h

/-- An integral representation for each selector yields a bounded denominator:
for a potential denominator prime choose one prime-free radius from each frame. -/
theorem denominator_dvd {I : Type*} [Fintype I] (r : I → Fin 4 → ℕ)
    (prim : ∀ i p, Nat.Prime p → ∃ j, ¬p ∣ r i j) (z : ℚ) (D : ℕ) (hD : 0<D)
    (rep : ∀ s : I → Fin 4, ∃ c : I → ℤ, (D:ℚ)*z = ∑ i, (c i:ℚ) / (r i (s i))) :
    z.den ∣ D := by
  classical
  have whole : ((D:ℚ)*z).den = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    choose s hs using fun i => prim i p hp
    obtain ⟨c,hc⟩ := rep s
    rw [hc] at hd
    exact avoids_sum univ (fun i => (c i:ℚ)/(r i (s i))) hp
      (fun i _ h => hs i (h.trans (div_den_dvd _ _))) hd
  let a := ((D:ℚ)*z).num
  have ha : (a:ℚ) = (D:ℚ)*z := Rat.coe_int_num_of_den_eq_one whole
  have hz : z = (a:ℚ) / D := by apply (eq_div_iff (by positivity : (D:ℚ)≠0)).mpr; linarith
  rw [hz]
  exact div_den_dvd _ _

/-- Clear all denominators of a finite family of rational certificates once.
The resulting bound depends only on the certificates, uniformly in the radii. -/
theorem uniform_bound {I : Type*} [Fintype I] (C : (I → Fin 4) → I → ℚ) :
    ∃ D : ℕ, 0<D ∧ ∀ (r : I → Fin 4 → ℕ) (z : ℚ),
      (∀ i p, Nat.Prime p → ∃ j, ¬p ∣ r i j) →
      (∀ s : I → Fin 4, z = ∑ i, C s i / (r i (s i))) → z.den ∣ D := by
  classical
  let D := ∏ x : (I → Fin 4) × I, (C x.1 x.2).den
  have pos : 0<D := prod_pos (fun x _ => Rat.den_pos _)
  refine ⟨D,pos,?_⟩
  intro r z prim rep
  apply denominator_dvd r prim z D pos
  intro s
  have clear (i : I) : ∃ a : ℤ, (D:ℚ) * C s i = a := by
    have hd : (C s i).den ∣ D := dvd_prod_of_mem (fun x : (I → Fin 4) × I => (C x.1 x.2).den) (mem_univ (s,i))
    obtain ⟨k,hk⟩ := hd
    refine ⟨(k:ℤ)*(C s i).num,?_⟩
    have he := Rat.num_div_den (C s i)
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    nth_rw 2 [← he]
    field_simp
  choose a ha using clear
  refine ⟨a,?_⟩
  rw [rep s,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc,ha]

/-- A row in every transversal span has uniformly bounded denominators on all
vectors whose frame evaluations are reciprocals of primitive natural radii. -/
theorem linear_form_bound {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Fin 4 → J → ℚ) (v : J → ℚ)
    (span : ∀ s : I → Fin 4, ∃ c : I → ℚ, ∀ j, v j = ∑ i, c i * A i (s i) j) :
    ∃ D : ℕ, 0<D ∧ ∀ (r : I → Fin 4 → ℕ) (x : J → ℚ),
      (∀ i p, Nat.Prime p → ∃ t, ¬p ∣ r i t) →
      (∀ i t, (∑ j, A i t j*x j) = 1 / r i t) → (∑ j, v j*x j).den ∣ D := by
  classical
  choose C hC using span
  obtain ⟨D,hD,good⟩ := uniform_bound C
  refine ⟨D,hD,?_⟩
  intro r x prim vals
  apply good r _ prim
  intro s
  calc
    ∑ j, v j*x j = ∑ j, ∑ i, C s i*(A i (s i) j*x j) := by
      simp_rw [hC s,sum_mul,mul_assoc]
    _ = ∑ i, ∑ j, C s i*(A i (s i) j*x j) := sum_comm
    _ = ∑ i, C s i / r i (s i) := by simp_rw [← mul_sum,vals,mul_one_div]

#print axioms uniform_bound
#print axioms linear_form_bound
end HohnDenominator
