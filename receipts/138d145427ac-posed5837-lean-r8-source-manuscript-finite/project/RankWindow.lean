import FiniteRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! §8. The rank argument via second differences. The second difference
kills both affine columns. This permits two by two determinants instead of
four by four determinants, saving one factor of J in the smallness test. -/
noncomputable section
namespace Trinomial.RankWindow
variable {J : ℕ} {D Y S : ℕ → ℤ} {Q L δ u : ℤ} {a b d t B ε : ℝ}

def Affine (J : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ r s : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ J → f n = r*n+s

def d2 (X : ℕ → ℤ) (n : ℕ) : ℤ := X (n+2) - 2*X (n+1) + X n

lemma affine_of_d2 {f : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n+2 ≤ J → f (n+2) - 2*f (n+1) + f n = 0) : Affine J f := by
  refine ⟨f 2 - f 1,2*f 1 - f 2,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn he
    by_cases hl : n ≤ 2
    · rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl <;> norm_num <;> ring
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have h1 := ih m (by omega) (by omega) (by omega)
    have h2 := ih (m+1) (by omega) (by omega) (by omega)
    have h3 := h m (by omega) he
    push_cast at *
    linarith

lemma witness (hn : ¬ Affine J (fun n => (D n:ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m+2 ≤ J ∧ d2 D m ≠ 0 := by
  by_contra! h
  apply hn
  apply affine_of_d2
  intro n h1 h2
  have := h n h1 h2
  unfold d2 at this
  exact_mod_cast this

lemma d2_dvd {X : ℕ → ℤ} {r s : ℤ}
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ X n - (r*n+s))
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n+2 ≤ J) : Q ∣ d2 X n := by
  have hz := dvd_add (dvd_sub (h (n+2) (by omega) h2)
    (dvd_mul_of_dvd_right (h (n+1) (by omega) (by omega)) 2)) (h n h1 (by omega))
  convert! hz using 1
  unfold d2
  push_cast
  ring

/-- The modular information of (6) suffices for both determinant columns. -/
theorem congruences (hc : IsCoprime Q L)
    (hs : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ S n - δ)
    (hd : ∀ n : ℕ, 1 ≤ n → n ≤ J → Q ∣ L*D n - u)
    (hy : ∀ n : ℕ, 1 ≤ n → n ≤ J → Y n = n*(2*S n-D n)) :
    ∀ n, 1 ≤ n → n+2 ≤ J → Q ∣ d2 D n ∧ Q ∣ d2 Y n := by
  have hd' (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ J) : Q ∣ D n - D 1 := by
    apply hc.dvd_of_dvd_mul_left
    rw [show L*(D n-D 1) = (L*D n-u)-(L*D 1-u) by ring]
    exact dvd_sub (hd n h1 h2) (hd 1 le_rfl (by omega))
  intro n h1 h2
  refine ⟨d2_dvd (r:=0) (s:=D 1) (J:=J) (by simpa using hd') h1 h2,
    d2_dvd (r:=2*δ-D 1) (s:=0) (J:=J) ?_ h1 h2⟩
  intro i hi hi'
  rw [hy i hi hi',show (i:ℤ)*(2*S i-D i)-((2*δ-D 1)*i+0) =
    i*(2*(S i-δ)-(D i-D 1)) by ring]
  exact dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right (hs i hi hi') 2) (hd' i hi hi')) _

lemma d2_size (hb : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(D n:ℝ)-t| ≤ B)
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n+2 ≤ J) : |(d2 D n:ℝ)| ≤ 4*B := by
  have hx := abs_le.mp (hb n h1 (by omega))
  have hy := abs_le.mp (hb (n+1) (by omega) (by omega))
  have hz := abs_le.mp (hb (n+2) (by omega) h2)
  unfold d2
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

lemma d2_error
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(Y n:ℝ) - (a*D n+b*n+d)| ≤ ε)
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n+2 ≤ J) : |(d2 Y n:ℝ)-a*d2 D n| ≤ 4*ε := by
  have hx := abs_le.mp (hf n h1 (by omega))
  have hy := abs_le.mp (hf (n+1) (by omega) (by omega))
  have hz := abs_le.mp (hf (n+2) (by omega) h2)
  unfold d2
  push_cast at *
  apply abs_le.mpr
  constructor <;> linarith

lemma divisible_determinant {x y v z : ℤ}
    (h : 32*B*ε < (Q:ℝ)^2) (hx : Q ∣ x) (hy : Q ∣ y) (hv : Q ∣ v) (hz : Q ∣ z)
    (hx' : |(x:ℝ)| ≤ 4*B) (hy' : |(y:ℝ)| ≤ 4*B)
    (hv' : |(v:ℝ)-a*x| ≤ 4*ε) (hz' : |(z:ℝ)-a*y| ≤ 4*ε) : x*z = y*v := by
  have hd : Q^2 ∣ x*z-y*v := by
    rw [sq]
    exact dvd_sub (mul_dvd_mul hx hz) (mul_dvd_mul hy hv)
  have hB : 0 ≤ 4*B := (abs_nonneg _).trans hx'
  have hs : |((x*z-y*v : ℤ):ℝ)| < (Q:ℝ)^2 := by
    push_cast
    rw [show (x:ℝ)*z-y*v = x*((z:ℝ)-a*y)-y*((v:ℝ)-a*x) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hx' hz' (abs_nonneg _) hB)
      (mul_le_mul hy' hv' (abs_nonneg _) hB)).trans_lt ?_
    linarith
  have hs' : |x*z - y*v| < Q^2 := by exact_mod_cast hs
  by_contra hne
  have hn := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
  have ht : |Q^2| ≤ |x*z-y*v| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
    exact_mod_cast hn
  exact hs'.not_ge ((le_abs_self _).trans ht)

theorem rank_relation (hn : ¬ Affine J (fun n => (D n:ℝ)))
    (hc : ∀ n, 1 ≤ n → n+2 ≤ J → Q ∣ d2 D n ∧ Q ∣ d2 Y n)
    (hb : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(D n:ℝ)-t| ≤ B)
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ J → |(Y n:ℝ)-(a*D n+b*n+d)| ≤ ε)
    (h : 32*B*ε < (Q:ℝ)^2) :
    ∃ r : ℝ, Affine J (fun n => (Y n:ℝ)-r*D n) := by
  obtain ⟨m,hm,hm',hm0⟩ := witness hn
  refine ⟨(d2 Y m:ℝ)/d2 D m,affine_of_d2 ?_⟩
  intro n h1 h2
  obtain ⟨hdm,hym⟩ := hc _ hm hm'
  obtain ⟨hdn,hyn⟩ := hc _ h1 h2
  have he := divisible_determinant h hdm hdn hym hyn
    (d2_size hb hm hm') (d2_size hb h1 h2) (d2_error hf hm hm') (d2_error hf h1 h2)
  have hmR : (d2 D m:ℝ) ≠ 0 := by exact_mod_cast hm0
  have he' : (d2 D m:ℝ)*d2 Y n = (d2 D n:ℝ)*d2 Y m := by exact_mod_cast he
  have hz : (d2 Y n:ℝ) = (d2 Y m:ℝ)/d2 D m*d2 D n := by
    field_simp
    linarith
  unfold d2 at hz
  push_cast at hz
  unfold d2
  push_cast
  linarith

#print axioms rank_relation
end Trinomial.RankWindow
