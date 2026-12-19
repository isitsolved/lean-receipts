import CapOrient101

/-!
# Uniform small cost support at any 2+2-valued single place

The threshold depends on the target integer only, not on residue data,
the number of places, projection coefficients, or point/record counts.
-/

namespace CapQBound101
open Lean.Grind CapChart101 CapLabels101 CapBinary101 CapVal101 CapWide101
  CapResidue101 CapBall101 CapSlope101 CapHalves101 CapRank101 CapOrient101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]


theorem threshold_split (hn : PositiveRoots R) (ha : Accumulates R)
    {S : Nat} (hS : 0<S) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧
    ∀ {V I : Type} {s : List V} {L : List I} {q : I → Four V} {role : V → Role},
      m₀ ≤ s.length → s.Nodup → Family s L q → (∀ i ∈ L, (q i).Aligned role) →
      Hereditary R s L q role → S*L.length < s.length^2 := by
  have hs := cnt_pos (R := R) hS
  have hs' := cnt_mono (R := R) (by omega : 1≤S)
  rw [cnt_succ,cnt_zero] at hs'
  let r := 1/(128*cnt R S)
  have hu : r*(128*cnt R S)=1 := Field.div_mul_cancel (by grind)
  have hr : 0 < r := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : r≤0)
      (by grind : 0≤128*cnt R S)
    grind
  have hu' : 128*r≤1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hs' (by grind : 0≤128*r)
    grind
  let p := r*r*r
  let γ := (p*p)*((p*p)*(p*p))
  have par := parameters hr hu' (by grind : (1:R)≤1)
    (p := p) (γ := γ) (G := 1+γ) rfl rfl rfl
  obtain ⟨n,hN⟩ := ha _ par.gpos
  obtain ⟨m,hm,hbig⟩ := choose_m ha (threshold_bound par n).1 hr
  refine ⟨16*m,by omega,?_⟩
  intro V I s L q role hsz hd hf hr₁ htest
  apply Classical.byContradiction
  intro hf'
  have h₁ : s.length*s.length ≤ S*L.length := by rw [←Nat.pow_two];omega
  have h₂ : 0 < L.length := by
    by_cases he : L.length=0
    · rw [he,Nat.mul_zero] at h₁
      have := Nat.mul_pos (by omega : 0<s.length) (by omega : 0<s.length)
      omega
    · omega
  have h₃ := cnt_mono (R := R) h₁
  rw [cnt_mul,cnt_mul] at h₃
  have h₄ : 128*r*(cnt R s.length*cnt R s.length)≤cnt R L.length := by
    have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₃ (by grind : 0≤128*r)
    have h₆ := congrArg (fun z => z*cnt R L.length) hu
    grind
  have hu₁ := cnt_mono (R := R) hsz
  rw [cnt_mul,(cnt_constants (R := R)).1] at hu₁
  have hm₁ := cnt_nonneg (R := R) m
  have hl := mul_le (by grind) (by grind) hu₁ hu₁
  have hf₁ : 0 ≤ Fourth (threshold r γ n) := sq_nonneg _
  have he := OrderedRing.mul_le_mul_of_nonneg_right (Std.IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_left hl (by grind : 0≤128*r)) h₄) hf₁
  have hx := exclusion htest hd hr₁
    (linear_of_pair_unique hf.unique hf.ids hf.member hf.distinct) hn hr hu'
    (p := p) (γ := γ) rfl rfl hN h₂ (Std.IsPreorder.le_trans _ _ _ hbig he)
  grind

theorem transfer {M N U B : Nat} (hB : 0<B)
    (h₁ : U^4 ≤ (256^4*8)*N^6*M) (h₂ : (B^4*(256^4*8))*M < N^2) :
    U ≤ N^2/B := by
  rw [Nat.le_div_iff_mul_le hB]
  apply Classical.byContradiction
  intro h
  have h₃ := Nat.pow_lt_pow_left (Nat.lt_of_not_ge h) (by decide : 4≠0)
  rw [Nat.mul_pow] at h₃
  have h₄ := Nat.mul_le_mul_right (B^4) h₁
  have h₅ := Nat.mul_le_mul_left (N^6) (Nat.le_of_lt h₂)
  have h₆ : (N^2)^4 = N^6*N^2 := by rw [←Nat.pow_mul,←Nat.pow_add]
  rw [h₆] at h₃
  rw [show (256^4*8)*N^6*M*B^4=N^6*(B^4*(256^4*8)*M) by grind] at h₄
  omega

open CapAD101

def Projectible {V F : Type} [Field F] (s : List V) (E : List (Quad V))
    (v : Place F) (g : V → V → Nat) :=
  ∀ z ∈ s, ∀ k : Nat, 0 < k → ∀ L : List (Quad V), L.Sublist E → L ≠ [] →
  ∀ q : Quad V → Four V, Family s L q →
    (∀ e ∈ L, Reorder (convert e) (q e) ∧ Two g z k (q e)) →
    ∃ x : V → F, Witness v (Int.ofNat k) s L q x

theorem uniform_Q (hn : PositiveRoots R) (ha : Accumulates R)
    {B : Nat} (hB : 0<B) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧
    ∀ {V F : Type} [Field F] {s : List V} {E : List (Quad V)}
      {v : Place F} {g : V → V → Nat},
    m₀ ≤ s.length → s.Nodup → E.Nodup →
    (∀ e ∈ E, proper e) →
    (∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s) →
    (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) →
    ResidueZero v → Close s g → Projectible s E v g →
    pop E (fun e => 0 < cost .complementary g e) ≤ s.length^2 / B := by
  let C := B^4*(256^4*8)
  have hC := Nat.mul_pos (Nat.pow_pos hB : 0<B^4) (by decide : 0<256^4*8)
  obtain ⟨m₀,h₀,ht⟩ := threshold_split hn ha
    (Nat.mul_pos hC (by decide : 0<4096))
  refine ⟨m₀,h₀,?_⟩
  intro V F _ s E v g hsz hd he hp hm hu hv hc hw
  have hs : 0<s.length := by omega
  obtain ⟨z,hz,k,hk,L,hL,hs₁,q,hf,hgood⟩ := support_ball hc hd hs he hp hm hu
  apply transfer hB hs₁
  by_cases hne : L=[]
  · rw [hne,List.length_nil,Nat.mul_zero]
    exact Nat.pow_pos hs
  obtain ⟨x,hx⟩ := hw z hz k hk L hL hne q hf (fun i h => (hgood i h).2)
  obtain ⟨role,r,hr,hsz',ha',hd'⟩ := thinning R hv hf hx
  have he' := ht hsz hd (hf.sub hr) ha' hd'
  rw [Nat.mul_assoc] at he'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C hsz') he'

end
end CapQBound101

#print axioms CapQBound101.threshold_split
#print axioms CapQBound101.uniform_Q

