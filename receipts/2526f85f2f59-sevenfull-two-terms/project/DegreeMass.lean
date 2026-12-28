import ClassSize

/-!
A necessary-condition framework for the large-parameter classification.
All counts refer to actual vertices of the original graph.
-/
noncomputable section
namespace Prizmic

structure Candidate where
  n : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  R : ℕ
  E : Edges
  domain : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)
  large : 10 ≤ R
  valid : Valid n m E
  budget : dso E ≤ predicted m R

namespace Candidate

variable (G : Candidate)

def sigma : ℤ := 2*(G.m:ℤ) - (G.R:ℤ)*G.n
def has (d : ℕ) := ∃ v < G.n, degree G.E v = d
def count (d : ℕ) := (degreeClass G.n d G.E).length

theorem occurs {v : ℕ} (hv : v < G.n) : G.has (degree G.E v) := ⟨v,hv,rfl⟩

theorem domain_data :
    (2 ≤ G.sigma ∧ G.sigma ≤ G.R ∧ (G.n:ℤ)-G.sigma ≤ 3*G.R ∧
      ((G.n:ℤ)-G.sigma)%4 = 0) ∨
    (G.sigma ≤ -2 ∧ -(G.R:ℤ)+2 ≤ G.sigma ∧ (G.n:ℤ)+G.sigma ≤ 3*G.R+4 ∧
      ((G.n:ℤ)+G.sigma)%4 = 0) := by
  have h := G.domain
  unfold EvenRange OddRange at h
  unfold sigma
  rw [← Nat.cast_mul]
  rcases h with ⟨he,hr⟩|⟨ho,hr⟩
  · left
    rw [hr]
    omega
  · right
    have hpar : G.r*G.n%2 = G.n%2 := by
      rw [Nat.mul_mod, show G.r%2=1 by omega, Nat.one_mul, Nat.mod_mod]
    rw [hr, Nat.add_mul, Nat.one_mul]
    omega

theorem basic :
    G.R%2 = 0 ∧ G.n%2 = 0 ∧ G.n ≤ 4*G.R+2 ∧
    -(G.R:ℤ) < G.sigma ∧ G.sigma ≤ G.R ∧ G.sigma ≠ 0 ∧
    (G.n:ℤ)-G.sigma ≤ 5*G.R ∧ (G.n:ℤ)+G.sigma ≤ 5*G.R ∧
    ((G.n:ℤ)-G.sigma)%4 = 0 := by
  have h := G.domain
  unfold EvenRange OddRange at h
  have hr : G.R%2 = 0 := by omega
  have hp : G.sigma%2 = 0 := by
    have hz : G.R*G.n%2 = 0 := by rw [Nat.mul_mod,hr]; simp
    unfold sigma
    rw [← Nat.cast_mul]
    omega
  have hR := G.large
  have hd := G.domain_data
  omega

theorem positive : 0 < G.n := by
  have h := G.domain
  unfold EvenRange OddRange at h
  omega

theorem size {d : ℕ} (h : G.has d) : 3 ≤ d ∧ d+1 ≤ G.count d := by
  obtain ⟨v,hv,rfl⟩ := h
  exact all_degree_classes_large G.domain G.large G.valid G.budget v hv

theorem count_zero {d : ℕ} (h : ¬G.has d) : G.count d = 0 := by
  by_contra! hn
  have hp : 0 < (degreeClass G.n d G.E).length := Nat.pos_of_ne_zero hn
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hp
  have hl : v < G.n := List.mem_range.mp (List.mem_filter.mp hv).1
  exact h ⟨v,hl,(degreeClass_mem hl).mp hv⟩

private theorem filter_weight (E : Edges) (vs : List ℕ) (d : ℕ) (c : ℤ) :
    (vs.map fun v => if degree E v = d then c else 0).sum =
      c * (low (d+1) E vs).length := by
  induction vs with
  | nil => simp [low]
  | cons v vs ih =>
    by_cases hv : degree E v = d <;> simp [low,hv] at ih ⊢ <;> linarith only [ih]

private theorem plus_weight (f g : ℕ → ℤ) (vs : List ℕ) :
    (vs.map fun v => f v + g v).sum = (vs.map f).sum + (vs.map g).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

def mass (f : ℕ → ℤ) := ((List.range G.n).map fun v => f (degree G.E v)).sum

theorem mass_sum (f g : ℕ → ℤ) :
    G.mass (fun d => f d + g d) = G.mass f + G.mass g :=
  plus_weight (fun v => f (degree G.E v)) (fun v => g (degree G.E v)) _

theorem mass_class (d : ℕ) (c : ℤ) :
    G.mass (fun a => if a=d then c else 0) = c * G.count d :=
  filter_weight G.E _ d c

theorem mass_mono {f g : ℕ → ℤ} (h : ∀ d, G.has d → f d ≤ g d) :
    G.mass f ≤ G.mass g := by
  unfold mass
  have ht : ∀ v ∈ List.range G.n, f (degree G.E v) ≤ g (degree G.E v) :=
    fun _ hv => h _ (G.occurs (List.mem_range.mp hv))
  generalize List.range G.n = vs at ht ⊢
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact add_le_add (ht v (by simp)) (ih (fun x hx => ht x (by simp [hx])))

theorem mass_congr {f g : ℕ → ℤ} (h : ∀ d, G.has d → f d = g d) :
    G.mass f = G.mass g :=
  le_antisymm (G.mass_mono (fun d hd => (h d hd).le)) (G.mass_mono (fun d hd => (h d hd).ge))

theorem mass_linear (a b : ℤ) :
    G.mass (fun d => a*d+b) = a*(2*G.m) + b*G.n := by
  have ht : ∀ vs : List ℕ,
      (vs.map fun v => a * (degree G.E v:ℤ)+b).sum = a*(volume vs G.E:ℤ)+b*vs.length := by
    intro vs
    induction vs with
    | nil => simp [volume]
    | cons v vs ih =>
      simp only [volume,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
        Nat.cast_one] at ih ⊢
      rw [ih]
      ring
  specialize ht (List.range G.n)
  rw [handshake G.valid.2.2.1,G.valid.1,List.length_range,Nat.cast_mul] at ht
  exact ht

theorem mass_one : G.mass (fun _ => 1) = G.n := by simpa using G.mass_linear 0 1

theorem mass_above : G.mass (fun d => (d:ℤ)-G.R) = G.sigma := by
  simpa [sigma,sub_eq_add_neg] using G.mass_linear 1 (-(G.R:ℤ))

theorem mass_below : G.mass (fun d => (G.R:ℤ)-d) = -G.sigma := by
  have h := G.mass_linear (-1) G.R
  rw [G.mass_congr (g:=fun d => (-1:ℤ)*d+G.R) (fun _ _ => by ring),h]
  unfold sigma
  ring

theorem mass_plus : G.mass (fun d => (d:ℤ)+1-G.R) = (G.n:ℤ)+G.sigma := by
  rw [G.mass_congr (g:=fun d => (1:ℤ)*d+(1-G.R)) (fun _ _ => by ring),
    G.mass_linear]
  unfold sigma
  ring

theorem mass_minus : G.mass (fun d => (G.R:ℤ)+1-d) = (G.n:ℤ)-G.sigma := by
  rw [G.mass_congr (g:=fun d => (-1:ℤ)*d+(G.R+1)) (fun _ _ => by ring),
    G.mass_linear]
  unfold sigma
  ring

theorem one_class {f : ℕ → ℤ} (h : ∀ d, G.has d → 0 ≤ f d) {a : ℕ} (ha : G.has a) :
    f a * ((a:ℤ)+1) ≤ G.mass f := by
  have hs : (a:ℤ)+1 ≤ G.count a := by exact_mod_cast (G.size ha).2
  refine le_trans (mul_le_mul_of_nonneg_left hs (h a ha)) ?_
  rw [← G.mass_class]
  apply G.mass_mono
  intro d hd
  split
  · next e => rw [e]
  · exact h _ hd

theorem two_classes {f : ℕ → ℤ} (h : ∀ d, G.has d → 0 ≤ f d) {a b : ℕ}
    (ha : G.has a) (hb : G.has b) (hab : a ≠ b) :
    f a * ((a:ℤ)+1) + f b * ((b:ℤ)+1) ≤ G.mass f := by
  have hs : (a:ℤ)+1 ≤ G.count a := by exact_mod_cast (G.size ha).2
  have ht : (b:ℤ)+1 ≤ G.count b := by exact_mod_cast (G.size hb).2
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hs (h a ha))
    (mul_le_mul_of_nonneg_left ht (h b hb))) ?_
  rw [← G.mass_class,← G.mass_class,← G.mass_sum]
  apply G.mass_mono
  intro d hd
  by_cases h₁ : d=a
  · subst d; simp [hab]
  by_cases h₂ : d=b
  · subst d; simp [h₁]
  simpa [h₁,h₂] using h _ hd

theorem three_classes {f : ℕ → ℤ} (h : ∀ d, G.has d → 0 ≤ f d) {a b c : ℕ}
    (ha : G.has a) (hb : G.has b) (hc : G.has c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a*((a:ℤ)+1) + f b*((b:ℤ)+1) + f c*((c:ℤ)+1) ≤ G.mass f := by
  have hs : (a:ℤ)+1 ≤ G.count a := by exact_mod_cast (G.size ha).2
  have ht : (b:ℤ)+1 ≤ G.count b := by exact_mod_cast (G.size hb).2
  have hu : (c:ℤ)+1 ≤ G.count c := by exact_mod_cast (G.size hc).2
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (h a ha))
    (mul_le_mul_of_nonneg_left ht (h b hb))) (mul_le_mul_of_nonneg_left hu (h c hc))) ?_
  rw [← G.mass_class,← G.mass_class,← G.mass_class,← G.mass_sum,← G.mass_sum]
  apply G.mass_mono
  intro d hd
  by_cases h₁ : d=a
  · subst d; simp [hab,hac]
  by_cases h₂ : d=b
  · subst d; simp [h₁,hbc]
  by_cases h₃ : d=c
  · subst d; simp [h₁,h₂]
  simpa [h₁,h₂,h₃] using h _ hd

theorem four_classes {a b c d : ℕ} (ha : G.has a) (hb : G.has b) (hc : G.has c)
    (hd : G.has d) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a+b+c+d+4 ≤ G.n := by
  have hl : G.count a+G.count b+G.count c+G.count d ≤ G.n := by
    suffices hl : (1:ℤ)*G.count a + 1*G.count b + 1*G.count c + 1*G.count d ≤
        G.mass (fun _ => 1) by rw [G.mass_one] at hl; omega
    rw [← G.mass_class,← G.mass_class,← G.mass_class,← G.mass_class,← G.mass_sum,
      ← G.mass_sum,← G.mass_sum]
    apply G.mass_mono
    intro x hx
    split_ifs <;> omega
  have h₁ := G.size ha
  have h₂ := G.size hb
  have h₃ := G.size hc
  have h₄ := G.size hd
  omega

end Candidate
end Prizmic
end

#print axioms Prizmic.Candidate.four_classes

