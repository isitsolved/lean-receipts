import B26.TwoHoles

/-! Equality in full determinant coordinates, for every admissible
dimension, particle count and cut. No identification of the paired
sector model with the full Fock space is needed. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem rayleigh_holes {p : ℕ} {g : State ι} (hg : Degree p g) (x : State ι) :
    rayleigh x (holes g) = sq (wedge g x) := by
  have h (y : State ι) : ip y (residual x (holes g)) = ip y (holes (wedge g x)) := by
    rw [← residual_pairing,ip_comm,← volume_left,← wedge_assoc hg,volume_left,ip_comm]
  have e : residual x (holes g) = holes (wedge g x) := by
    let w := residual x (holes g) - holes (wedge g x)
    suffices w = 0 from sub_eq_zero.mp this
    apply (sq_zero_iff _).mp
    change ip w (residual x (holes g) - holes (wedge g x)) = 0
    rw [sub_eq_add_neg,ip_comm,ip_add,← neg_one_smul ℝ,ip_smul,ip_comm _ w,ip_comm _ w,h]
    ring
  rw [rayleigh,e,holes_sq]

omit [Fintype ι] in
lemma wedge_pair_r {p : ℕ} {x : State ι} (hx : Degree p x) (i j : ι) (y : State ι) :
    wedge x (cre i (cre j y)) = cre i (cre j (wedge x y)) := by
  rw [cre_wedge_r hx,cre_wedge_r hx,← Complex.coe_smul,← Complex.coe_smul,cre_scale,smul_smul]
  push_cast
  rw [← mul_pow]
  simp

omit [Fintype ι] in
lemma double_pair (i j : ι) (y : State ι) : cre i (cre j (cre i (cre j y))) = 0 := by
  funext t
  by_cases hi : i ∈ t
  · simp [cre,hi]
  · simp [cre,hi]

def grow (i j : ι) (f : ℕ → State ι) : ℕ → State ι
  | 0 => vacuum
  | k+1 => cre i (cre j (f k)) + f (k+1)

structure Layers (s : Finset ι) (n : ℕ) (f : ℕ → State ι) : Prop where
  base : f 0 = vacuum
  deg : ∀ k, Degree (2*k) (f k)
  outside : ∀ k i, i ∉ s → ann i (f k) = 0
  mass : ∀ k, sq (f k) = (n.choose k : ℝ)
  product : ∀ a b, wedge (f a) (f b) = (((a+b).choose a : ℕ):ℝ) • f (a+b)

lemma grow_mul {s : Finset ι} {n : ℕ} {f : ℕ → State ι} (hf : Layers s n f)
    (i j : ι) (a b : ℕ) : wedge (grow i j f a) (grow i j f b) =
      (((a+b).choose a : ℕ):ℝ) • grow i j f (a+b) := by
  cases a with
  | zero => simp [grow,wedge_empty vac_deg,vacuum]
  | succ a =>
    cases b with
    | zero => rw [show grow i j f 0 = vacuum from rfl,vac_right,Nat.add_zero,Nat.choose_self,Nat.cast_one,one_smul]
    | succ b =>
      simp only [grow,wedge_al,wedge_ar,cre_wedge_l,wedge_pair_r (hf.deg _),double_pair,
        zero_add,hf.product]
      have h (r : ℝ) (x : State ι) : cre i (cre j (r • x)) = r • cre i (cre j x) := by
        rw [← Complex.coe_smul,cre_scale,cre_scale,Complex.coe_smul]
      rw [h,h,show a+(b+1) = a+1+b by omega,← add_assoc,← add_smul,← Nat.cast_add,
        Nat.add_comm ((a+1+b).choose (a+1)) ((a+1+b).choose a),← Nat.choose_succ_succ,smul_add]
      rfl

lemma grow_layers {s : Finset ι} {n : ℕ} {f : ℕ → State ι} (hf : Layers s n f)
    {i j : ι} (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    Layers (insert i (insert j s)) (n+1) (grow i j f) := by
  refine ⟨rfl,?_,?_,?_,grow_mul hf i j⟩
  · rintro (_ | k)
    · exact vac_deg
    · have h := cre_deg (cre_deg (hf.deg k) j) i
      rw [show 2*k+1+1 = 2*(k+1) by omega] at h
      intro t ht
      rw [grow,Pi.add_apply,h t ht,hf.deg (k+1) t ht,zero_add]
  · rintro (_ | k) l hl
    · exact vac_ann _
    · simp only [mem_insert,not_or] at hl
      rw [grow,ann_add,still_empty hl.1 (still_empty hl.2.1 (hf.outside k l hl.2.2)),
        hf.outside (k+1) l hl.2.2,zero_add]
  · rintro (_ | k)
    · simp [grow,vac_sq]
    · have e := orth_sq (hf.outside (k+1) i hi) (cre j (f k)) 1
      rw [one_smul,full_sq (still_empty hij (hf.outside k i hi)),full_sq (hf.outside k j hj)] at e
      rw [grow,e,hf.mass,hf.mass,Nat.choose_succ_succ]; simp

theorem layers_exist {s : Finset ι} {n : ℕ} (h : s.card = 2*n) :
    ∃ f : ℕ → State ι, Layers s n f := by
  induction n generalizing s with
  | zero =>
    let f : ℕ → State ι := fun k => if k = 0 then vacuum else 0
    refine ⟨f,rfl,?_,?_,?_,?_⟩
    · rintro (_|k)
      · exact vac_deg
      · intro t _; simp [f]
    · rintro (_|k) i _
      · exact vac_ann _
      · funext t; simp [f,ann]
    · rintro (_|k)
      · exact vac_sq.trans (by simp)
      · simp [f,sq_eq]
    · rintro (_|a) b
      · change wedge vacuum (f b) = _
        simp [wedge_empty vac_deg,vacuum]
      · funext t; simp [wedge,f]
  | succ n ih =>
    obtain ⟨i,j,t,hij,hi,hj,ht,rfl⟩ := separate (n:=n) (by omega : s.card = 2*n+2)
    obtain ⟨f,hf⟩ := ih ht
    exact ⟨_,grow_layers hf hij hi hj⟩

lemma layer_value {d a b c : ℕ} (he : d = a+b+c) :
    (((c+a).choose c:ℕ):ℝ)^2 * (d.choose (c+a):ℝ) =
      yang a b c * (d.choose a:ℝ) * (d.choose c:ℝ) := by
  have hp : (d.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : a ≤ d)).ne'
  have e := Nat.choose_mul (n:=d) (k:=c+a) (s:=c) (by omega)
  rw [show d-c=a+b by omega,show c+a-c=a by omega] at e
  rw [yang_choose,← he,div_mul_cancel₀ _ hp,show a+c = c+a by omega,Nat.choose_symm_add (a:=c) (b:=a)]
  rw [Nat.choose_symm_add] at e
  have e' := congrArg (Nat.cast : ℕ → ℝ) e
  simp only [Nat.cast_mul] at e'
  linear_combination (((c+a).choose a:ℕ):ℝ) * e'

/-- A nonzero attaining test vector and input in the unrestricted
coordinates used by DensityBound. For an odd cut reserve one full pair. -/
theorem slater_attained {m n K : ℕ} (hd : Fintype.card ι = 2*m)
    (hn : n ≤ m) (hk : K ≤ 2*n) :
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m n K * sq x * sq z := by
  let a := K/2
  let b := (2*n-K)/2
  let c := m-n
  have he : Fintype.card ι = 2*c+2*n := by omega
  rw [← yang_catalogue hn hk]
  by_cases h : K%2 = 0
  · have e : m = a+b+c := by omega
    obtain ⟨f,hf⟩ := layers_exist (s:=(univ : Finset ι)) (n:=m) (by rw [card_univ,hd])
    refine ⟨f a,holes (f c),?_,holes_degree he (hf.deg c),?_,?_,?_⟩
    · convert hf.deg a using 1; omega
    · rw [hf.mass]; exact_mod_cast Nat.choose_pos (by omega : a ≤ m)
    · rw [holes_sq,hf.mass]; exact_mod_cast Nat.choose_pos (by omega : c ≤ m)
    · rw [rayleigh_holes (hf.deg c),hf.product,sq_scale,holes_sq,hf.mass,hf.mass,hf.mass]
      exact layer_value e
  · have e : m-1 = a+b+c := by omega
    obtain ⟨i,j,t,_,hi,_,ht,_⟩ := separate (s:=(univ : Finset ι)) (n:=m-1)
      (by rw [card_univ]; omega)
    obtain ⟨f,hf⟩ := layers_exist ht
    refine ⟨cre i (f a),holes (f c),?_,holes_degree he (hf.deg c),?_,?_,?_⟩
    · convert cre_deg (hf.deg a) i using 1; omega
    · rw [full_sq (hf.outside a i hi),hf.mass]
      exact_mod_cast Nat.choose_pos (by omega : a ≤ m-1)
    · rw [holes_sq,hf.mass]; exact_mod_cast Nat.choose_pos (by omega : c ≤ m-1)
    · have hz : ann i (wedge (f c) (f a)) = 0 := by
        rw [hf.product,← Complex.coe_smul,ann_scale,hf.outside _ i hi,smul_zero]
      rw [rayleigh_holes (hf.deg c),cre_wedge_r (hf.deg c),pow_mul,
        show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_smul,full_sq hz,hf.product,sq_scale,
        holes_sq,full_sq (hf.outside _ i hi),hf.mass,hf.mass,hf.mass]
      exact layer_value e

theorem sharp_two_holes {m n K : ℕ} (hd : Fintype.card ι = 2*m)
    (hn : m = n+1) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m n K * sq x * sq z :=
  ⟨two_holes hd hn hk,slater_attained hd (by omega) hk⟩

end
end B26.Fock
