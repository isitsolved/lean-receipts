import CapShrinkIX101

/- Finite product descent, avoiding directional derivatives and logarithms. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {s : List β} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w b : R} {n m p : Nat} {f g : β → R}


def fp (s : List β) (f : β → R) := (s.map f).prod

theorem fp_nil (f : β → R) : fp [] f=1 := rfl
theorem fp_cons (i : β) (s : List β) (f : β → R) :
    fp (i::s) f = f i*fp s f := by simp [fp]

theorem fp_A (s r : List β) (f : β → R) :
    fp (s++r) f=fp s f*fp r f := by
  induction s with
  | nil => rw [List.nil_append,fp_nil]; grind
  | cons a s ih => rw [List.cons_append,fp_cons,fp_cons,ih]; grind

theorem fp_K (s : List β) (k : R) : fp s (fun _=>k)=k^s.length := by
  induction s with
  | nil => rw [fp_nil,List.length_nil]; grind
  | cons a s ih => rw [fp_cons,List.length_cons,Semiring.pow_succ,ih]; grind

theorem fp_mul (s : List β) (f g : β → R) :
    fp s (fun i => f i*g i)=fp s f*fp s g := by
  induction s with
  | nil => simp only [fp_nil]; grind
  | cons a s ih => simp only [fp_cons,ih]; grind

theorem fp_congr (h : ∀ i ∈ s, f i=g i) : fp s f=fp s g := by
  unfold fp
  rw [List.map_congr_left h]

def copies (s : List β) : Nat → List β
  | 0 => []
  | n+1 => copies s n ++ s

theorem copy_mem {i : β} (h : i ∈ copies s p) : i ∈ s := by
  induction p with
  | zero => simp [copies] at h
  | succ p ih => exact (List.mem_append.mp h).elim ih id

theorem copies_sum (s : List β) (p : Nat) (f : β → R) :
    fs (copies s p) f = cnt R p*fs s f := by
  induction p with
  | zero => rw [copies,fs_nil,cnt_zero]; grind
  | succ p ih => rw [copies,fsA,ih,cnt_succ]; grind

theorem copies_prod (s : List β) (p : Nat) (f : β → R) :
    fp (copies s p) f = (fp s f)^p := by
  induction p with
  | zero => rw [copies,fp_nil]; grind
  | succ p ih => rw [copies,fp_A,ih,Semiring.pow_succ]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
open Lean.Grind.OrderedRing (mul_nonneg mul_pos mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right mul_lt_mul_of_pos_left mul_lt_mul_of_pos_right)

theorem mul_both {a b c d : R} (ha : 0≤a) (hc : 0≤c) (hab : a≤b) (hcd : c≤d) :
    a*c ≤ b*d := by
  exact Std.le_trans (mul_le_mul_of_nonneg_right hab hc)
    (mul_le_mul_of_nonneg_left hcd (by grind : 0≤b))

theorem pow_pos (ha : 0<a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih ha

theorem pow_nn (ha : 0≤a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ]; exact mul_nonneg ih ha

theorem pow_mono (ha : 0≤a) (hab : a≤b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ]; exact mul_both (pow_nn ha n) ha ih hab

theorem pow_index (ha : 1≤a) (hm : m≤n) : a^m ≤ a^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => grind
  | succ k ih =>
    rw [←Nat.add_assoc,Semiring.pow_succ]
    have := mul_le_mul_of_nonneg_left ha (pow_nn (by grind : 0≤a) (m+k))
    grind

theorem fp_pos (hf : ∀ i ∈ s, 0<f i) : 0<fp s f := by
  induction s with
  | nil => rw [fp_nil]; grind
  | cons a s ih =>
    rw [fp_cons]
    exact mul_pos (hf _ (by simp)) (ih (fun _ hm => hf _ (List.mem_cons_of_mem _ hm)))

theorem fp_nn (hf : ∀ i ∈ s, 0≤f i) : 0≤fp s f := by
  induction s with
  | nil => rw [fp_nil]; grind
  | cons a s ih =>
    rw [fp_cons]
    exact mul_nonneg (hf _ (by simp)) (ih (fun _ hm => hf _ (List.mem_cons_of_mem _ hm)))

theorem fp_le (hf : ∀ i ∈ s, 0≤f i) (h : ∀ i ∈ s, f i≤g i) : fp s f≤fp s g := by
  induction s with
  | nil => rw [fp_nil,fp_nil]; grind
  | cons a s ih =>
    have h' : ∀ i ∈ s, 0≤f i := fun _ hm => hf _ (List.mem_cons_of_mem _ hm)
    rw [fp_cons,fp_cons]
    exact mul_both (hf _ (by simp)) (fp_nn h') (h _ (by simp))
      (ih h' (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))


theorem buckets (hb : 0≤b) (hf : ∀ i ∈ s, 0≤f i ∧ f i≤7) :
    ∃ m : Nat, ∃ r : R, 0≤r ∧ r<7 ∧ fs s f=7*cnt R m+r ∧
      (1+7*b)^m*(1+b*r) ≤ fp s (fun i => 1+b*f i) := by
  induction s with
  | nil =>
    refine ⟨0,0,?_,?_,?_,?_⟩ <;> (try simp only [fp_nil,fs_nil,cnt_zero]) <;> grind
  | cons i s ih =>
    obtain ⟨m,r,hr,hr',hs,hp⟩ := ih (fun _ hm => hf _ (List.mem_cons_of_mem _ hm))
    obtain ⟨hi,hi'⟩ := hf i (by simp)
    have hi0 : 0≤1+b*f i := by have := mul_nonneg hb hi; grind
    have hp0 := pow_nn (by grind : 0≤1+7*b) m
    have gain := mul_le_mul_of_nonneg_left hp hi0
    rw [fs_cons,hs,fp_cons]
    by_cases h : f i+r<7
    · refine ⟨m,f i+r,by grind,h,by grind,?_⟩
      have plus := mul_nonneg (mul_nonneg hb hi) (mul_nonneg hb hr)
      have step : 1+b*(f i+r) ≤ (1+b*f i)*(1+b*r) := by grind
      have := mul_le_mul_of_nonneg_left step hp0
      grind
    · refine ⟨m+1,f i+r-7,by grind,by grind,by rw [cnt_succ]; grind,?_⟩
      have plus := mul_nonneg (mul_nonneg hb (by grind : 0≤7-f i)) (mul_nonneg hb (by grind : 0≤7-r))
      have step : (1+7*b)*(1+b*(f i+r-7)) ≤ (1+b*f i)*(1+b*r) := by grind
      have := mul_le_mul_of_nonneg_left step hp0
      rw [Semiring.pow_succ]
      grind

theorem bucket_price (hb : 0≤b) (hf : ∀ i ∈ s, 0≤f i ∧ f i≤7)
    (heavy : 14*cnt R n < cnt R p*fs s f) :
    ((1+7*b)*(1+7*b))^n ≤ (fp s (fun i => 1+b*f i))^p := by
  have hf' : ∀ i ∈ copies s p, 0≤f i ∧ f i≤7 := fun _ hi => hf _ (copy_mem hi)
  obtain ⟨m,r,hr,hr',hs,hp⟩ := buckets hb hf'
  rw [copies_sum] at hs
  rw [copies_prod] at hp
  have hm : n+n≤m := by
    apply Nat.le_of_not_gt
    intro h
    have := cnt_mono (R:=R) (show m+1≤n+n by omega)
    rw [cnt_succ,cnt_add] at this
    grind
  have le := pow_index (by grind : 1≤1+7*b) hm
  rw [Semiring.pow_add] at le
  have hp0 := pow_nn (by grind : 0≤1+7*b) m
  have := mul_nonneg hp0 (mul_nonneg hb hr)
  rw [CommSemiring.mul_pow]
  grind

theorem positive_scale (h : 16*b=1) : 0<b := by grind

theorem volume_product {old new : β → R} (hb : 16*b=1)
    (hf : ∀ i ∈ s, 0≤f i ∧ f i≤7) (hnew : ∀ i ∈ s, 0<new i)
    (hgain : ∀ i ∈ s, 16*new i=(16-f i)*old i)
    (heavy : 14*cnt R n < cnt R p*fs s f) :
    (fp s new)^p*((1+7*b)*(1+7*b))^n ≤ (fp s old)^p := by
  have hb0 := positive_scale hb
  have ge : ∀ i ∈ s, new i*(1+b*f i) ≤ old i := by
    intro i hi
    have hs : 0<16-f i := by have := hf i hi; grind
    have hold : 0<old i := by
      apply Classical.byContradiction
      intro hn
      have := mul_le_mul_of_nonneg_left (by grind : old i≤0) (by grind : 0≤16-f i)
      have := hnew i hi
      have := hgain i hi
      grind
    have hz : 0 ≤ (b*f i)*(b*f i)*old i :=
      mul_nonneg (sq_pos101 _) (by grind)
    have he : new i=(1-b*f i)*old i := by have := hgain i hi; grind
    rw [he]
    grind
  have pos : ∀ i ∈ s, 0≤new i*(1+b*f i) := by
    intro i hi
    have := mul_nonneg (by grind : 0≤b) (hf i hi).1
    exact mul_nonneg (by have := hnew i hi; grind) (by grind)
  have base := pow_mono (fp_nn pos) (fp_le pos ge) p
  rw [fp_mul,CommSemiring.mul_pow] at base
  have high := bucket_price (b:=b) (by grind) hf heavy
  exact Std.le_trans (mul_le_mul_of_nonneg_left high
    (pow_nn (by have := fp_pos hnew; grind : 0 ≤ fp s new) p)) base


theorem compare_step {A D B E : R} (hb : 16*b=1) (hn : 0<n)
    (h1 : B*((1+7*b)*(1+7*b))^n ≤ A)
    (h2 : 9*D ≤ 16*E) (hB : 0≤B) (hD : 0≤D) :
    (1+b)*B*D^n ≤ A*E^n := by
  have h0 := positive_scale hb
  have hsq : 0≤(1+7*b)*(1+7*b) := sq_pos101 _
  have hmul : 9*b*D ≤ E := by
    have step := mul_le_mul_of_nonneg_left h2 (by grind : 0≤b)
    rw [show b*(16*E)=(16*b)*E by grind,hb] at step
    grind
  have hsmall := pow_mono (mul_nonneg (by grind : 0≤9*b) hD) hmul n
  have bound := mul_both (mul_nonneg hB (pow_nn hsq n))
    (pow_nn (mul_nonneg (by grind : 0≤9*b) hD) n) h1 hsmall
  have gain : 1+b ≤ (1+7*b)*(1+7*b)*(9*b) := by
    have e : 4096*((1+7*b)*(1+7*b)*(9*b)) =
        (16+7*(16*b))*(16+7*(16*b))*(9*(16*b)) := by grind
    rw [hb] at e
    grind
  have future := pow_index (by grind : 1≤(1+7*b)*(1+7*b)*(9*b))
    (show 1≤n by omega)
  rw [show ((1+7*b)*(1+7*b)*(9*b))^1=(1+7*b)*(1+7*b)*(9*b) by grind,
      CommSemiring.mul_pow] at future
  have hh := mul_le_mul_of_nonneg_right (Std.le_trans gain future)
    (mul_nonneg hB (pow_nn hD n))
  rw [CommSemiring.mul_pow (9*b) D n] at bound
  grind

def ArchSize (R : Type) [Field R] [LT R] :=
  ∀ (x y : R), 0<y → ∃ m : Nat, x<cnt R m*y

theorem growth (hb : 0<b) (n : Nat) : 1+cnt R n*b ≤ (1+b)^n := by
  induction n with
  | zero => rw [cnt_zero]; grind
  | succ n ih =>
    have := mul_nonneg (cnt_nonneg (R:=R) n) (sq_pos101 b)
    have := mul_le_mul_of_nonneg_right ih (by grind : 0≤1+b)
    rw [cnt_succ,Semiring.pow_succ]
    grind

/-- The positive lower bound is allowed to depend on every initial
coefficient. No dimension-independent condition number is needed. -/
theorem descent {L : β → Prop} {P Q : β → R} {Good : β → Prop}
    (arch : ArchSize R) (hb : 0<b) (init : ∃ x, L x)
    (pos : ∀ x, L x → 0<Q x)
    (lower : ∃ c : R, 0<c ∧ ∀ x, L x → c*Q x≤P x)
    (step : ∀ x, L x → ¬Good x → ∃ y, L y ∧ (1+b)*P y*Q x ≤ P x*Q y) :
    ∃ x, L x ∧ Good x := by
  obtain ⟨x₀,h₀⟩ := init
  obtain ⟨c,hc,hlo⟩ := lower
  have hQ := pos x₀ h₀
  have ex : ∃ m : Nat, ∃ x, L x ∧ P x < (1+b)^m*c*Q x := by
    obtain ⟨m,hm⟩ := arch (P x₀) (b*(c*Q x₀)) (mul_pos hb (mul_pos hc hQ))
    have h := mul_le_mul_of_nonneg_right (growth hb m) (by have := mul_pos hc hQ; grind : 0≤c*Q x₀)
    have := mul_pos hc hQ
    exact ⟨m,x₀,h₀,by grind⟩
  obtain ⟨m,⟨x,hx,hs⟩,minimal⟩ := leastNat101 ex
  refine ⟨x,hx,?_⟩
  apply Classical.byContradiction
  intro hn
  cases m with
  | zero =>
    have := hlo x hx
    grind
  | succ m =>
    obtain ⟨y,hy,hstep⟩ := step x hx hn
    have hQx := pos x hx
    have hQy := pos y hy
    have hlt := mul_lt_mul_of_pos_right hs hQy
    rw [Semiring.pow_succ] at hlt
    have low : P y < (1+b)^m*c*Q y := by
      apply Classical.byContradiction
      intro h
      have := mul_le_mul_of_nonneg_right (by grind : (1+b)^m*c*Q y ≤ P y)
        (mul_nonneg (by grind : 0 ≤ 1+b) (by grind : 0 ≤ Q x))
      grind
    exact Nat.not_succ_le_self m (minimal m ⟨y,hy,low⟩)

end
end CapProjectionIX101
#print axioms CapProjectionIX101.volume_product
#print axioms CapProjectionIX101.compare_step
#print axioms CapProjectionIX101.descent
