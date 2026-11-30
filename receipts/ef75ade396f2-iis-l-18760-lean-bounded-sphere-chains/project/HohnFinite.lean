import HohnCommon

namespace HohnFinite
open Finset

/-- Every radius divides twice the square of the product of the other three. -/
private theorem last_dvd (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (sphere : (1/(a:ℚ)+1/b+1/c+1/d)^2 = 3*((1/(a:ℚ))^2+(1/(b:ℚ))^2+(1/(c:ℚ))^2+(1/(d:ℚ))^2)) :
    d ∣ 2*(a*b*c)^2 := by
  have pol : ((b:ℤ)*c*d + a*c*d + a*b*d + a*b*c)^2 =
      3*((b*c*d)^2+(a*c*d)^2+(a*b*d)^2+(a*b*c)^2) := by
    have az : (a:ℚ)≠0 := by positivity
    have bz : (b:ℚ)≠0 := by positivity
    have cz : (c:ℚ)≠0 := by positivity
    have dz : (d:ℚ)≠0 := by positivity
    field_simp at sphere
    exact_mod_cast (by linear_combination sphere :
      ((b:ℚ)*c*d + a*c*d + a*b*d + a*b*c)^2 =
      3*((b*c*d)^2+(a*c*d)^2+(a*b*d)^2+(a*b*c)^2))
  have hz : (d:ℤ) ∣ 2*((a:ℤ)*b*c)^2 := by
    let A : ℤ := (b:ℤ)*c + a*c + a*b
    let G : ℤ := (a:ℤ)*b*c
    let Q : ℤ := ((b:ℤ)*c)^2 + (a*c)^2 + (a*b)^2
    refine ⟨d*(A^2-3*Q)+2*A*G,?_⟩
    dsimp [A,G,Q]
    linear_combination -pol
  exact_mod_cast hz

/-- Eliminating the fourth curvature bounds one curvature by the other two. -/
private theorem cut {x y z w : ℚ}
    (eq : (x+y+z+w)^2=3*(x^2+y^2+z^2+w^2)) (hz : 0≤z) (hw : 0≤w) :
    x ≤ 2*(z+w) := by
  by_contra! hn
  have hx : 0<x := by linarith
  nlinarith only [eq,sq_nonneg (2*y-(x+z+w)),sq_nonneg (z-w),
    mul_pos hx (sub_pos.mpr hn)]

private theorem bound4 (M a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hm : a≤M)
    (eq : (1/(a:ℚ)+1/b+1/c+1/d)^2 = 3*((1/(a:ℚ))^2+(1/(b:ℚ))^2+(1/(c:ℚ))^2+(1/(d:ℚ))^2)) :
    d ≤ max (4*M) (2*(4*M)^6) := by
  by_cases small : d≤4*M
  · exact le_max_of_le_left small
  have aq : 0<(a:ℚ) := by positivity
  have dq : 0<(d:ℚ) := by positivity
  have ad : 4*(a:ℚ)<d := by exact_mod_cast (show 4*a<d by omega)
  have hD : 1/(d:ℚ) < 1/(4*a) := one_div_lt_one_div_of_lt (by positivity) ad
  have calcB (z : ℕ) (hp : 0<z) (hz : 1/(a:ℚ) ≤ 2*(1/(z:ℚ)+1/d)) : z ≤ 4*M := by
    by_contra! hbig
    have az : 4*(a:ℚ) < z := by exact_mod_cast (show 4*a<z by omega)
    have hz' := one_div_lt_one_div_of_lt (by positivity : 0 < 4*(a:ℚ)) az
    have hEq : 4*(1/(4*(a:ℚ))) = 1/a := by field_simp
    linarith
  have C : c ≤ 4*M := calcB c hc (cut eq (by positivity) (by positivity))
  have h2 : (1/(a:ℚ)+1/c+1/b+1/d)^2 = 3*((1/(a:ℚ))^2+(1/(c:ℚ))^2+(1/(b:ℚ))^2+(1/(d:ℚ))^2) := by linear_combination eq
  have B : b ≤ 4*M := calcB b hb (cut h2 (by positivity) (by positivity))
  apply le_max_of_le_right
  calc
    d ≤ 2*(a*b*c)^2 := Nat.le_of_dvd (by positivity) (last_dvd a b c d ha hb hc hd eq)
    _ ≤ 2*((4*M)*(4*M)*(4*M))^2 := by gcongr; omega
    _ = 2*(4*M)^6 := by ring

/-- A positive sphere quadruple with one bounded radius has four bounded radii. -/
theorem seeded_bound {M : ℕ} {r : Fin 4 → ℕ} (pos : ∀ j, 0<r j)
    (eq : (∑ j, 1/(r j:ℚ))^2 = 3 * ∑ j, (1/(r j:ℚ))^2)
    (seed : ∃ i, r i≤M) : ∀ j, r j ≤ max (4*M) (2*(4*M)^6) := by
  obtain ⟨i,hi⟩ := seed
  intro j
  by_cases h : i=j
  · subst j; exact le_max_of_le_left (by omega)
  have perms : ∀ i j : Fin 4, i ≠ j → ∃ e : Equiv.Perm (Fin 4), e 0=i ∧ e 3=j := by decide
  obtain ⟨e,h0,h3⟩ := perms i j h
  have hper : (∑ t, 1/(r (e t):ℚ))^2 = 3*∑ t, (1/(r (e t):ℚ))^2 := by
    rw [Equiv.sum_comp e (fun t => 1/(r t:ℚ)),Equiv.sum_comp e (fun t => (1/(r t:ℚ))^2)]
    exact eq
  simp only [Fin.sum_univ_four] at hper
  rw [← h3]
  apply bound4 _ _ _ _ _ (pos _) (pos _) (pos _) (pos _) (h0 ▸ hi)
  convert hper using 1

#print axioms seeded_bound
end HohnFinite

namespace HohnGraph
open Finset

/-- Uniform numerical bound on every seed of which one radius is at most M. -/
def seedBound (M : ℕ) : ℕ := max (4*M) (2*(4*M)^6)

theorem valid_seed_bound {M : ℕ} {r : Radii} (valid : SourceValid r)
    (h : ∃ j, r j≤M) : ∀ j, r j ≤ seedBound M := HohnFinite.seeded_bound valid.pos valid.descartes h

/-- In every component the seed product clears the curvature of every
reachable radius, since all symbolic rows are integral. -/
theorem realized_dvd {start next : Radii} (f : Frame) (pos : ∀ i, 0<next i)
    (hf : ∀ i, dotQ (f i) (curvature start) = curvature next i) :
    ∀ i, next i ∣ ∏ j, start j := by
  intro i
  let P := ∏ j, start j
  have hden (j : Fin 4) : start j ∣ P := dvd_prod_of_mem _ (mem_univ j)
  let z := ∑ j, f i j * (P / start j : ℕ)
  have integral : (P:ℚ) / (next i : ℚ) = (z:ℚ) := by
    calc
      _ = (P:ℚ) * curvature next i := by simp [curvature,div_eq_mul_inv]
      _ = (P:ℚ) * ∑ j, (f i j:ℚ) * (1/(start j:ℚ)) := by rw [←hf i]; rfl
      _ = (z:ℚ) := by
        simp only [z,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [Rat.natCast_div _ _ (hden j)]
        ring
  apply (Rat.den_div_natCast_eq_one_iff P (next i) (by have := pos i; omega)).mp
  rw [integral]; simp

/-- Pigeonhole bound for any bounded collection of distinct labelled rows. -/
theorem radii_length_bound {n B : ℕ} (r : Fin n → Radii) (inj : Function.Injective r)
    (small : ∀ i j, r i j ≤ B) : n ≤ (B+1)^4 := by
  let g (i : Fin n) (j : Fin 4) : Fin (B+1) := ⟨r i j, Nat.lt_succ_of_le (small i j)⟩
  have hg : Function.Injective g := by
    intro i j h
    apply inj
    funext t
    exact congrArg Fin.val (congrFun h t)
  simpa using Fintype.card_le_of_injective g hg

/-- Uniform size limit for a path with some bounded starting radius. -/
theorem seeded_length_bound {M n : ℕ} {start : Radii} (hs : SourceValid start)
    (seed : ∃ i, start i≤M) (r : Fin n → Radii) (distinct : Function.Injective r)
    (pos : ∀ i j, 0 < r i j) (f : Fin n → Frame)
    (eval : ∀ i j, dotQ (f i j) (curvature start) = curvature (r i) j) :
    n ≤ ((seedBound M)^4+1)^4 := by
  apply radii_length_bound r distinct
  intro i j
  have hpos : 0 < ∏ t, start t := prod_pos (fun t _ => hs.pos t)
  have hdiv := realized_dvd (f i) (pos i) (eval i) j
  refine (Nat.le_of_dvd hpos hdiv).trans ?_
  have h := prod_le_prod' (fun t (_ : t ∈ univ) => valid_seed_bound hs seed t)
  simpa using h

#print axioms seeded_length_bound
#print axioms valid_seed_bound
#print axioms realized_dvd
#print axioms radii_length_bound
end HohnGraph
