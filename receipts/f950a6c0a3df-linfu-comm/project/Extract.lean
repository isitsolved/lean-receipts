import Joint
namespace LF
theorem two_pow_inj {a b : Nat} (h : a ≠ b) : (2:Rat)^a - 2^b ≠ 0 := by
  have t : 2^a ≠ 2^b := by
    rcases Nat.lt_or_gt_of_ne h with l|l
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) l)
    · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) l)
  have e : ((2^a : Nat):Rat) ≠ ((2^b : Nat):Rat) := fun r => t (Rat.natCast_inj.mp r)
  rw [Rat.natCast_pow,Rat.natCast_pow,show ((2:Nat):Rat)=2 from rfl] at e
  grind

theorem cancel_q {a b c : Rat} (h : a ≠ 0) (e : a*b = a*c) : b=c := by
  have u := Rat.mul_inv_cancel _ h
  have t := congrArg (fun x => a⁻¹*x) e
  simp only [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a,u,Rat.one_mul] at t
  exact t

variable (l r : List W) (p q : W → Nat) (a b : W → Rat)
def pol (x : Rat) := total l (fun w => a w * x ^ p w)
def coeff (i : Nat) := total l (fun w => a w * flag i (p w))
def diff (d : Nat) (w : W) := a w * ((2:Rat)^p w - 2^d)

theorem pol_diff (x : Rat) (d : Nat) :
    pol l p (diff p a d) x = pol l p a (2*x) - 2^d * pol l p a x := by
  have h (k : Nat) : (2*x)^k = 2^k * x^k := by
    induction k with
    | zero => simp [Rat.mul_one]
    | succ k ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind
  induction l with
  | nil => simp [pol,Rat.mul_zero]; grind
  | cons w l ih =>
    simp only [pol,total_cons,h] at ih ⊢
    unfold diff at *; grind only

theorem coeff_diff (i d : Nat) :
    coeff l p (diff p a d) i = ((2:Rat)^i - 2^d) * coeff l p a i := by
  rw [coeff,coeff,← total_mul]
  apply total_congr
  intro w _
  unfold flag diff; split <;> grind

def cutoff (i d : Nat) := ∀ w ∈ l, d ≤ p w → i ≠ p w → a w = 0

theorem extract_aux (i d : Nat) (u : cutoff l p a i d) (v : cutoff r q b i d)
    (e : ∀ x : Rat, x ≠ 0 → pol l p a x = pol r q b x) :
    coeff l p a i = coeff r q b i := by
  induction d generalizing a b with
  | zero =>
    have t (l : List W) (p : W → Nat) (a : W → Rat) (h : cutoff l p a i 0) :
        coeff l p a i = pol l p a 1 := by
      apply total_congr
      intro w hw
      rw [one_pow,flag]; split
      · rfl
      · rename_i k; rw [h w hw (Nat.zero_le _) k,Rat.zero_mul,Rat.zero_mul]
    rw [t _ _ _ u,t _ _ _ v,e 1 (by decide)]
  | succ d ih =>
    by_cases id : i=d
    · apply ih a b _ _ e
      · intro w h k m; exact u w h (by omega) m
      · intro w h k m; exact v w h (by omega) m
    have t (l : List W) (p : W → Nat) (a : W → Rat) (h : cutoff l p a i (d+1)) :
        cutoff l p (diff p a d) i d := by
      intro w hw k m
      rw [diff]
      by_cases y : d=p w
      · rw [y]; grind
      · rw [h w hw (by omega) m,Rat.zero_mul]
    have w := ih _ _ (t _ _ _ u) (t _ _ _ v) (by
      intro x hx
      have nz : 2*x ≠ 0 := by
        intro j
        exact hx (cancel_q (a:=2) (by decide) (by rw [j,Rat.mul_zero]))
      rw [pol_diff,pol_diff,e x hx,e _ nz])
    rw [coeff_diff,coeff_diff] at w
    exact cancel_q (two_pow_inj id) w

theorem extract (i : Nat) (e : ∀ x : Rat, x ≠ 0 → pol l p a x = pol r q b x) :
    coeff l p a i = coeff r q b i := by
  have u (l : List W) (p : W → Nat) (w : W) (hw : w ∈ l) : p w ≤ hi (l.map p) :=
    (hi_le _ _).mp (Nat.le_refl _) (p w) (List.mem_map.mpr ⟨w,hw,rfl⟩)
  apply extract_aux l r p q a b i (hi (l.map p)+hi (r.map q)+1) _ _ e
  · intro w h; have := u l p w h; omega
  · intro w h; have := u r q w h; omega
end LF
