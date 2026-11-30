import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic

namespace HuberTriangle

@[ext] structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
deriving DecidableEq, Inhabited, Repr

def Primitive (t : Triple) : Prop :=
  0 < t.x ∧ t.x < t.y ∧ t.y < t.z ∧ t.x*t.x + t.y*t.y = t.z*t.z ∧ t.x.Coprime t.y

instance (t : Triple) : Decidable (Primitive t) := by unfold Primitive; infer_instance

def Extends (u t : Triple) : Prop := u.x<t.x ∧ u.y<t.y ∧ u.z<t.z

instance (u t : Triple) : Decidable (Extends u t) := by unfold Extends; infer_instance

def perimeter (t : Triple) : ℕ := t.x+t.y+t.z

def area2 (t : Triple) : ℕ := t.x*t.y

/-- Compare perimeters, then areas. Multiplication by two preserves both orders. -/
def Better (t u : Triple) : Prop :=
  perimeter t < perimeter u ∨ perimeter t = perimeter u ∧ area2 t < area2 u

instance (t u : Triple) : Decidable (Better t u) := by unfold Better; infer_instance

def GreedyStep (u v : Triple) : Prop :=
  Primitive v ∧ Extends u v ∧ ∀ t, Primitive t → Extends u t → t = v ∨ Better v t

def parametrized (p q : ℕ) : Triple :=
  let a := p^2-q^2
  let b := 2*p*q
  ⟨min a b, max a b, p^2+q^2⟩

/-- Euclid's parametrization covers every true competitor, independently of
the finite algorithm used to search the parameter space. -/
theorem parametrization {t : Triple} (h : Primitive t) :
    ∃ p q : ℕ, q ≤ p ∧ t = parametrized p q := by
  rcases h with ⟨hx,hxy,hyz,ht,hc⟩
  have ht' : PythagoreanTriple (t.x:ℤ) t.y t.z := by
    unfold PythagoreanTriple
    exact_mod_cast ht
  have hc' : Int.gcd (t.x:ℤ) t.y = 1 := by simpa [Nat.Coprime] using hc
  obtain ⟨m,n,hm,hz,_,_⟩ := PythagoreanTriple.coprime_classification.mp ⟨ht',hc'⟩
  let p := m.natAbs
  let q := n.natAbs
  have pm : (p:ℤ)^2=m^2 := by simp [p]
  have qn : (q:ℤ)^2=n^2 := by simp [q]
  have hd {a : ℕ} (he : (a:ℤ) = m^2-n^2) : a+q^2=p^2 := by
    exact_mod_cast (show (a:ℤ)+(q:ℤ)^2=(p:ℤ)^2 by rw [pm,qn,he]; ring)
  have hp {b : ℕ} (he : (b:ℤ) = 2*m*n) : b=2*p*q := by
    simpa [p,q,Int.natAbs_mul] using congrArg Int.natAbs he
  have zz : t.z = p^2+q^2 := by
    rcases hz with hh|hh
    · exact_mod_cast (show (t.z:ℤ)=(p:ℤ)^2+(q:ℤ)^2 by rwa [pm,qn])
    · have hs : 0 < (t.z:ℤ) := by exact_mod_cast (show 0<t.z by omega)
      nlinarith [sq_nonneg m, sq_nonneg n]
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have ha := hd h1
    have hb := hp h2
    have hge : q ≤ p := by nlinarith
    have hh : p^2-q^2=t.x := by omega
    refine ⟨p,q,hge,?_⟩
    apply Triple.ext
    · change t.x = min (p^2-q^2) (2*p*q)
      rw [hh, ← hb, min_eq_left (Nat.le_of_lt hxy)]
    · change t.y = max (p^2-q^2) (2*p*q)
      rw [hh, ← hb, max_eq_right (Nat.le_of_lt hxy)]
    · exact zz
  · have ha := hd h2
    have hb := hp h1
    have hge : q ≤ p := by nlinarith
    have hh : p^2-q^2=t.y := by omega
    refine ⟨p,q,hge,?_⟩
    apply Triple.ext
    · change t.x = min (p^2-q^2) (2*p*q)
      rw [hh, ← hb, min_eq_right (Nat.le_of_lt hxy)]
    · change t.y = max (p^2-q^2) (2*p*q)
      rw [hh, ← hb, max_eq_left (Nat.le_of_lt hxy)]
    · exact zz

/-- Finite search covers all competing parameters with no larger perimeter. -/
def pairOK (u v : Triple) (p q : ℕ) : Bool :=
  let t := parametrized p q
  decide (Extends u t → Primitive t → t = v ∨ Better v t)

theorem parametrized_perimeter (p q : ℕ) (h : q ≤ p) :
    perimeter (parametrized p q) = (p+q)*(2*p) := by
  change min (p^2-q^2) (2*p*q) + max (p^2-q^2) (2*p*q) + (p^2+q^2) = _
  rw [min_add_max]
  have hsq : q^2 ≤ p^2 := Nat.pow_le_pow_left h _
  have hsub : p^2-q^2+q^2=p^2 := Nat.sub_add_cancel hsq
  nlinarith

def checkPair (u v : Triple) : Bool :=
  decide (perimeter v < 146^2) && (List.range 146).all (fun p =>
    let lo := perimeter u / (2*p) - p
    let hi := min p (perimeter v / (2*p) - p)
    (List.range' lo (hi+1-lo)).all (fun q => pairOK u v p q))

theorem check_sound {u v : Triple} (hv : Primitive v) (he : Extends u v)
    (hh : checkPair u v = true) : GreedyStep u v := by
  refine ⟨hv,he,fun t ht hE => ?_⟩
  by_cases hbig : perimeter v < perimeter t
  · exact Or.inr (Or.inl hbig)
  obtain ⟨p,q,hqp,hform⟩ := parametrization ht
  obtain ⟨hbound,hall⟩ := Bool.and_eq_true_iff.mp hh
  have hbound' : perimeter v < 146^2 := of_decide_eq_true hbound
  have hp : p < 146 := by
    have hz : p*p ≤ t.z := by rw [hform]; change p*p ≤ p^2+q^2; nlinarith
    have hz' : t.z ≤ perimeter t := by unfold perimeter; omega
    by_contra! h
    have := Nat.mul_le_mul h h
    norm_num at hbound'
    omega
  have htpos := ht.1
  have hp0 : 0 < p := by
    by_contra! hz
    have hz' : p = 0 := by omega
    have hq' : q = 0 := by omega
    simp [hform,hz',hq',parametrized] at htpos
  have h2p : 0 < 2*p := by omega
  have ps : perimeter t = (p+q)*(2*p) := by rw [hform,parametrized_perimeter p q hqp]
  have hpu : perimeter u < perimeter t := by
    rcases hE with ⟨h₁,h₂,h₃⟩
    unfold perimeter
    omega
  have hlo : perimeter u / (2*p) < p+q := (Nat.div_lt_iff_lt_mul h2p).mpr (ps ▸ hpu)
  have hhi : p+q ≤ perimeter v / (2*p) :=
    (Nat.le_div_iff_mul_le h2p).mpr (by omega)
  have h₁ := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ q (List.mem_range'_1.mpr (by omega))
  exact of_decide_eq_true h₂ (hform ▸ hE) (hform ▸ ht) |> fun z => hform ▸ z

end HuberTriangle
