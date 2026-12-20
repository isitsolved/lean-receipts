import B26.ColorAction

/-! Identity and adjacent transpositions on the three colors. -/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

def eye : Mat ℂ := fun i j => if i = j then 1 else 0
def s12 : Mat ℂ := fun i j => eye (if i = 0 then 1 else if i = 1 then 0 else 2) j
def s23 : Mat ℂ := fun i j => eye (if i = 0 then 0 else if i = 1 then 2 else 1) j

def coin (a b : Bool) : ℂ := if a && b then -1 else 1

set_option maxHeartbeats 600000 in
lemma eye_minor (a b c d e f : Bool) :
    minor eye (occupancy a b c) (occupancy d e f) =
      if (d,e,f) = (a,b,c) then (1 : ℂ) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, eye]

set_option maxHeartbeats 600000 in
lemma s12_minor (a b c d e f : Bool) :
    minor s12 (occupancy a b c) (occupancy d e f) =
      if (d,e,f) = (b,a,c) then coin a b else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, s12, eye, coin]

set_option maxHeartbeats 600000 in
lemma s23_minor (a b c d e f : Bool) :
    minor s23 (occupancy a b c) (occupancy d e f) =
      if (d,e,f) = (a,c,b) then coin b c else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [minor, occupancy, top, pair, first, second, s23, eye, coin]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma prod_coin (a b : Finset ι) :
    (∏ i, coin (decide (i ∈ a)) (decide (i ∈ b))) = shared a b := by
  have h (i : ι) : coin (decide (i ∈ a)) (decide (i ∈ b)) =
      if i ∈ a then (if i ∈ b then (-1 : ℂ) else 1) else 1 := by
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [coin, ha, hb]
  simp_rw [h]
  rw [← prod_filter]
  simp [shared]

lemma block_select (A : Mat ℂ) (s t v : Config ι) (u : ι → ℂ)
    (h : ∀ i, minor A (site i s) (site i t) =
      if flags ι t i = flags ι v i then u i else 0) :
    block A s t = if t = v then ∏ i, u i else 0 := by
  unfold block
  simp_rw [h]
  by_cases he : t = v
  · simp [he]
  · rw [if_neg he]
    have ht : ¬ ∀ i, flags ι t i = flags ι v i :=
      fun h => he ((flags ι).injective (funext h))
    obtain ⟨i, hi⟩ := not_forall.mp ht
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma block_eye (s t : Config ι) : block eye s t = if t = s then 1 else 0 := by
  simpa using block_select eye s t s (fun _ => 1)
    (fun i => eye_minor _ _ _ _ _ _)

lemma act_eye (u : Vector ι) : act eye u = u := by
  funext s
  simp [act, block_eye]

lemma act12 (u : Vector ι) (a b c : Finset ι) :
    act s12 u (a,b,c) = shared a b * u (b,a,c) := by
  have h (t : Config ι) : block s12 (a,b,c) t =
      if t = (b,a,c) then shared a b else 0 := by
    rw [← prod_coin]
    exact block_select s12 (a,b,c) t (b,a,c) _ (fun i => s12_minor _ _ _ _ _ _)
  simp [act, h]

lemma act23 (u : Vector ι) (a b c : Finset ι) :
    act s23 u (a,b,c) = shared b c * u (a,c,b) := by
  have h (t : Config ι) : block s23 (a,b,c) t =
      if t = (a,c,b) then shared b c else 0 := by
    rw [← prod_coin]
    exact block_select s23 (a,b,c) t (a,c,b) _ (fun i => s23_minor _ _ _ _ _ _)
  simp [act, h]

omit [Fintype ι] in
lemma shared_comm (a b : Finset ι) : shared a b = shared b a := by
  rw [shared_eq, shared_eq, prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by simp [eq_comm]

lemma act12_amp {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y) (z : State ι) :
    act s12 (amp x y z) = ((-1 : ℂ) ^ (p*q)) • amp y x z := by
  funext s
  rcases s with ⟨a,b,c⟩
  rw [act12, Pi.smul_apply, smul_eq_mul, amp, amp]
  dsimp only
  by_cases hb : b.card = p
  · by_cases ha : a.card = q
    · have h := swap12 b a c
      rw [hb, ha, shared_comm b a] at h
      calc
        _ = shuffle b a c * shared a b * (x b * y a * z c) := by ring
        _ = _ := by rw [h]; ring
    · simp [hy _ ha]
  · simp [hx _ hb]

lemma act23_amp {p q : ℕ} (x : State ι) {y z : State ι} (hy : Degree p y) (hz : Degree q z) :
    act s23 (amp x y z) = ((-1 : ℂ) ^ (p*q)) • amp x z y := by
  funext s
  rcases s with ⟨a,b,c⟩
  rw [act23, Pi.smul_apply, smul_eq_mul, amp, amp]
  dsimp only
  by_cases hc : c.card = p
  · by_cases hb : b.card = q
    · have h := swap23 a c b
      rw [hc, hb, shared_comm c b] at h
      calc
        _ = shuffle a c b * shared b c * (x a * y c * z b) := by ring
        _ = _ := by rw [h]; ring
    · simp [hz _ hb]
  · simp [hy _ hc]

theorem evaluate_eye (x y z : State ι) :
    evaluate eye (orbit x y z) = (Fock.sq x : ℂ) * Fock.sq y * Fock.sq z := by
  rw [evaluate_orbit, act_eye, dot_tensor, innerC_self, innerC_self, innerC_self]

lemma evaluate_flip (A : Mat ℂ) (x y z : State ι) :
    evaluate (adj A) (orbit x y z) = conj (evaluate A (orbit x y z)) := by
  rw [evaluate_orbit, evaluate_orbit, dot_adjoint, dot_flip]

lemma evaluate_swap {p : ℕ} {x : State ι} (hx : Degree p x) (y : State ι) (A : Mat ℂ) :
    evaluate (mm A s12) (orbit x x y) =
      (-1 : ℂ) ^ (p*p) * evaluate A (orbit x x y) := by
  rw [evaluate_orbit, act_mul, act12_amp hx hx, act_smul, dot_smul_right, evaluate_orbit]

end
end B26.Color
