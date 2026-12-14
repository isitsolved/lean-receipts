import FirstTrace

/-! §§3,6. Galois descent of signed powers and the integer traces needed
on short intervals. No p-adic assertions are used. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

def zSum (K : Type) [Field K] (A : ℤ[X]) (n : ℤ) :=
  ((A.map (Int.castRingHom K)).roots.map (fun z => z^n)).sum

lemma zSum_map {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (f : K →+* L) (A : ℤ[X]) (n : ℤ) : f (zSum K A n) = zSum L A n := by
  have he : (A.map (Int.castRingHom K)).map f = A.map (Int.castRingHom L) := by
    rw [Polynomial.map_map,RingHom.ext_int (f.comp _) (Int.castRingHom L)]
  unfold zSum
  rw [map_multiset_sum,← he,(IsAlgClosed.splits _).roots_map,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_zpow₀]

theorem zSum_rational (A : ℤ[X]) (n : ℤ) : ∃ r : ℚ, zSum ℂ A n = (r:ℂ) := by
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsGalois ℚ K := IsAlgClosure.isGalois ℚ K
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have h : zSum K A n ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro f
    exact zSum_map f.toAlgHom.toRingHom A n
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  rw [← zSum_map K.val.toRingHom A n,← hr]
  change K.val (r:K) = (r:ℂ)
  rw [map_ratCast]

theorem ordinary_integer (ha : A.Monic) (n : ℕ) :
    ∃ a : ℤ, powerTrace (cpoly A).roots n = (a:ℂ) := by
  obtain ⟨r,hr⟩ := zSum_rational A (n:ℤ)
  have hx : powerTrace (cpoly A).roots n = (r:ℂ) := by
    simpa only [cpoly,powerTrace,zSum,zpow_natCast] using hr
  have hi : IsIntegral ℤ (r:ℂ) := by
    rw [← hx,powerTrace]
    apply IsIntegral.multiset_sum
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact (integral_root ha hx).pow n
  obtain ⟨a,ha'⟩ := integral_rat hi
  exact ⟨a,by rw [hx,← ha',Rat.cast_intCast]⟩

theorem reciprocal_integer (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {n : ℕ} (hn : k*n < N) :
    ∃ a : ℤ, inverseTrace (cpoly A).roots n = (a:ℂ) := by
  obtain ⟨r,hx⟩ := zSum_rational A (-(n:ℤ))
  have h : inverseTrace (cpoly A).roots n = (r:ℂ) := by
    simpa only [cpoly,inverseTrace,zSum,zpow_neg,zpow_natCast,← inv_pow] using hx
  obtain ⟨a,ha'⟩ := inverse_trace_integer hr ha hn h
  exact ⟨a,by rw [h,← ha',Rat.cast_intCast]⟩

open scoped Classical
def sint (A : ℤ[X]) (n : ℕ) := if h : ∃ a : ℤ, powerTrace (cpoly A).roots n = (a:ℂ)
  then h.choose else (0:ℤ)
def tint (A : ℤ[X]) (n : ℕ) := if h : ∃ a : ℤ, inverseTrace (cpoly A).roots n = (a:ℂ)
  then h.choose else (0:ℤ)
def dint (A : ℤ[X]) (n : ℕ) := sint A n - tint A n
def yint (A : ℤ[X]) (n : ℕ) := (n:ℤ)*(2*sint A n - dint A n)

lemma sint_eq (ha : A.Monic) (n : ℕ) :
    powerTrace (cpoly A).roots n = (sint A n:ℂ) := by
  rw [sint,dif_pos (ordinary_integer ha n)]
  exact (ordinary_integer ha n).choose_spec

lemma tint_eq (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {n : ℕ} (hn : k*n < N) :
    inverseTrace (cpoly A).roots n = (tint A n:ℂ) := by
  rw [tint,dif_pos (reciprocal_integer hr ha hn)]
  exact (reciprocal_integer hr ha hn).choose_spec

theorem window_congruence (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {l : ℕ} (hl : l.Prime) (hne : l ≠ p) (hn : k*l < N) :
    (l:ℤ) ∣ dint A l - dint A 1 := by
  apply difference_at_prime hr ha hl hne (fun i _ => sint_eq ha.monic i)
  intro i hi
  apply tint_eq hr ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · simpa using (box hr).1
  · exact hn

#print axioms zSum_rational
#print axioms ordinary_integer
#print axioms reciprocal_integer
#print axioms window_congruence
end Trinomial.FiniteApplication
