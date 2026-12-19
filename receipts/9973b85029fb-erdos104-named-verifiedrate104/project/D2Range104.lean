import D2Strip104

/-! Explicit prices for arbitrary large sample size. The omission price
must be fixed before the matching width B. The sample dimension depends
on B, the required sparse-plane degree then depends on that dimension. -/
namespace Erdos104C4.Bridge.Strip
open Finset Erdos104.Sampling UnitCircleNetwork
noncomputable section
open scoped Classical

structure Limits (γ δ ε η B : ℝ) where
  d : ℕ
  n : ℕ
  r : ℕ
  size : 1200 ≤ (δ/2)^2*d
  large : 32 ≤ (δ/2)*d
  pos : 0<r
  samples : ∀ N:ℕ, n≤N →
    (((d:ℝ)^2 + 2*d)^2*((3/γ)/N) + (d:ℝ)^2*(↑(N/r):ℝ)*((3/γ)/N)) ≤ 1/4
  bounds : ∀ N:ℕ, n≤N → ∀ W R S:ℝ, 0<S → W≤B*S → R≤η*N^2*S →
    (d:ℝ)^2*W + 2*(d:ℝ)^3*((3/γ)/N)^2*R ≤
      ((δ/2)^2*(d:ℝ)^3/256)*(ε*S*δ^2/5)

theorem sample_size {x k : ℝ} (hk : 0<k) :
    ∃ n r:ℕ, 0<n ∧ 0<r ∧ ∀ N:ℕ,n≤N →
      (x^2+2*x)^2*(k/N)+x^2*(↑(N/r):ℝ)*(k/N) ≤ 1/4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (8*(x^2+2*x)^2*k)
  obtain ⟨r,hr⟩ := exists_nat_gt (8*x^2*k)
  have pn : 0<(n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have pr : 0<(r:ℝ) := lt_of_le_of_lt (by positivity) hr
  refine ⟨n,r,by exact_mod_cast pn,by exact_mod_cast pr,?_⟩
  intro N nn
  have pN : 0<(N:ℝ) := pn.trans_le (Nat.cast_le.mpr nn)
  have frac : (↑(N/r):ℝ) ≤ (N:ℝ)/r := by
    rw [le_div_iff₀ pr]
    exact_mod_cast Nat.div_mul_le_self N r
  have a : (x^2+2*x)^2*(k/N) ≤ 1/8 := by
    rw [←mul_div_assoc,div_le_iff₀ pN]
    linarith only [hn,show (n:ℝ)≤N from Nat.cast_le.mpr nn]
  have b : x^2*(↑(N/r):ℝ)*(k/N) ≤ 1/8 := by
    calc
      _ ≤ x^2*((N:ℝ)/r)*(k/N) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left frac (sq_nonneg _)) (by positivity)
      _ = x^2*k/r := by field_simp
      _ ≤ 1/8 := by rw [div_le_iff₀ pr];linarith only [hr]
  linarith only [a,b]

theorem limits {γ δ ε : ℝ} (hg : 0<γ) (hd : 0<δ) (he : 0<ε) :
    ∃ η : ℝ, 0<η ∧ ∀ B:ℝ, 0<B → Nonempty (Limits γ δ ε η B) := by
  let k := 3/γ
  let a := (δ/2)^2/512*(ε*δ^2/5)
  have pk : 0<k := by unfold k;positivity
  have pa : 0<a := by unfold a;positivity
  let η := a/(2*k^2)
  refine ⟨η,by unfold η;positivity,?_⟩
  intro B hB
  obtain ⟨d,ed⟩ := exists_nat_gt (1200/(δ/2)^2+32/(δ/2)+B/a)
  have size : 1200 ≤ (δ/2)^2*d := by
    rw [mul_comm,←div_le_iff₀ (by positivity : 0<(δ/2)^2)]
    linarith only [ed,show 0<B/a by positivity,show 0<32/(δ/2) by positivity]
  have large : 32 ≤ (δ/2)*d := by
    rw [mul_comm,←div_le_iff₀ (by positivity : 0<δ/2)]
    linarith only [ed,show 0<B/a by positivity,show 0<1200/(δ/2)^2 by positivity]
  have alt : B ≤ (d:ℝ)*a := by
    rw [←div_le_iff₀ pa]
    linarith only [ed,show 0<32/(δ/2) by positivity,show 0<1200/(δ/2)^2 by positivity]
  obtain ⟨n,r,pn,pr,s⟩ := sample_size (x:=(d:ℝ)) pk
  refine ⟨⟨d,n,r,size,large,pr,s,?_⟩⟩
  intro N hn W R S ps w u
  have pN : 0<(N:ℝ) := Nat.cast_pos.mpr (pn.trans_le hn)
  calc
    _ ≤ (d:ℝ)^2*(d*a*S)+2*(d:ℝ)^3*(k/N)^2*(η*N^2*S) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (w.trans (mul_le_mul_of_nonneg_right alt ps.le)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left u (by positivity))
    _ = _ := by
      have z : (k/N)^2*(η*N^2*S)=a*S/2 := by unfold η;field_simp
      rw [mul_assoc (2*(d:ℝ)^3),z]
      unfold a
      ring

theorem fromCount {R : Type} [Fintype R] {P : R→Prop} {n : ℕ}
    (cap : (univ.filter P).card ≤ n) : AtMost P n := by
  have c : Fintype.card {x // P x} ≤ n := by
    rw [Fintype.card_subtype]
    exact cap
  exact ⟨fun x => Fin.castLE c (Fintype.equivFin _ x),
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext (congrArg (fun k : Fin n => k.val) h))⟩

end
end Erdos104C4.Bridge.Strip
#print axioms Erdos104C4.Bridge.Strip.limits
