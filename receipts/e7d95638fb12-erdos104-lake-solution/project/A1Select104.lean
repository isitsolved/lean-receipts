import A0Bridge104


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

/-- The redundant, globally rescaled places of the norm implementation. -/
abbrev Spot (F : Type) [Field F] [Algebra RF F] := Option ℂ × (F →ₐ[RF] AC)
abbrev Allow (F : Type) [Field F] [Algebra RF F] := Spot F →₀ ℕ
abbrev ordAt (p : Spot F) := place (functionPlaces F p)
abbrev height (x : F) := sizeH (ffDiv F) x

def burden (x : F) : Allow F :=
  Finsupp.onFinset ((functionPrincipal F).domain x) (fun p => debt (ordAt p) x) (by
    intro p hn
    by_contra h
    have r : (ordAt p).ord x = 0 := ord_keep (functionPrincipal F) x p h
    by_cases z : x=0
    · exact hn (by simp [debt,z])
    · exact hn (by rw [debt,if_neg z,pole,r];rfl))

omit [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem burden_at (x : F) (p : Spot F) : burden x p = debt (ordAt p) x := rfl

omit [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem deg_burden (x : F) : Finsupp.degree (burden x) = height x := by
  have k : (burden x).support ⊆ (functionPrincipal F).domain x := by
    rw [burden,Finsupp.support_onFinset]
    exact filter_subset _ _
  change (burden x).sum (fun _ a => a) =
    (((functionPrincipal F).domain x).toList.map (fun p => debt (ordAt p) x)).sum
  rw [Finsupp.sum_of_support_subset _ k _ (by intros;rfl),
    ←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

def win (D : Allow F) : Submodule ℂ F where
  carrier := Box ordAt (fun p => -(D p:ℤ))
  zero_mem' := fun p => At.zero _ _
  add_mem' := fun x y => (linear_box (ffDiv F) _).add x y
  smul_mem' := fun c x h => by
    rw [Algebra.smul_def]
    exact (linear_box (ffDiv F) _).scale h (constant_zero F c)

variable {D D' : Allow F} {x y : F}

theorem win_iff : x ∈ win D ↔ burden x ≤ D := by
  refine ⟨fun h p => debt_of_at _ _ (h p),?_⟩
  intro h p
  by_cases z : x=0
  · exact .inl z
  · have u := h p
    rw [burden_at,debt,if_neg z,pole] at u
    exact .inr (show -(D p:ℤ) ≤ (ordAt p).ord x by omega)

theorem cost {x : F} (h : x ∈ win D) : height x ≤ Finsupp.degree D := by
  rw [← deg_burden]
  exact Finsupp.degree_mono (win_iff.mp h)

theorem win_mono (h : D ≤ D') : win D ≤ win D' := by
  intro x hx
  exact win_iff.mpr ((win_iff.mp hx).trans h)

theorem span_le {s : List F} (h : Span (ffDiv F) s x) :
    x ∈ Submodule.span ℂ (↑s.toFinset : Set F) := by
  let B := Submodule.span ℂ (↑s.toFinset : Set F)
  refine h (fun x => x∈B) ⟨B.zero_mem,?_⟩
    (fun x hx => Submodule.subset_span (show x ∈ (↑s.toFinset : Set F) from List.mem_toFinset.mpr hx))
  intro a b c ha hb hc
  obtain ⟨z,rfl⟩ := (constant_iff F c).mp hc
  exact B.sub_mem ha (by rw [←Algebra.smul_def];exact B.smul_mem z hb)

theorem finite_rank (D : Allow F) :
    FiniteDimensional ℂ (win D) ∧ finrank ℂ (win D) ≤ 2*Finsupp.degree D + 1 := by
  let w : Spot F := (none, IsAlgClosed.lift)
  let m := 2*Finsupp.degree D + 1
  have step := Cut.layers (w:=w) (k:=-(D w:ℤ)) (ffResidue F)
    (linear_box (ffDiv F) (fun p => -(D p:ℤ))) (fun _ h => h w) m
  obtain ⟨_,s,hs,_,h⟩ := step
  have sp : win D ≤ Submodule.span ℂ (↑s.toFinset : Set F) := by
    intro x hx
    obtain ⟨y,⟨hy,ho⟩,hz⟩ := h x hx
    have yz : y=0 := by
      by_contra hn
      have q : -(D w:ℤ)+m ≤ (ordAt w).ord y := ho.resolve_left hn
      have h₁ : ((ordAt w).ord y).toNat ≤ height y := by
        simpa only [CapAD101.mass_cons,CapAD101.mass_nil,Nat.add_zero] using
          (credit_le (ffDiv F) (show [w].Nodup by simp) hn)
      have h₂ := cost (show y∈win D from hy)
      have h₃ := Finsupp.le_degree w D
      unfold m at q
      omega
    rw [yz,sub_zero] at hz
    exact span_le hz
  have a : finrank ℂ (Submodule.span ℂ (↑s.toFinset : Set F)) ≤ s.toFinset.card := by
    simpa using (finrank_span_le_card (R:=ℂ) (↑s.toFinset : Set F))
  exact ⟨Submodule.finiteDimensional_of_le sp,(Submodule.finrank_mono sp).trans
    (a.trans ((List.toFinset_card_le s).trans hs))⟩

instance (D : Allow F) : FiniteDimensional ℂ (win D) := (finite_rank D).1

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {D D' : Allow F} {x y : F}

def dim (D : Allow F) := finrank ℂ (win D)

def pass (D : Allow F) (x : F) :=
  win D ⊓ (win D).comap (LinearMap.mulLeft ℂ x)

def loss (D : Allow F) (x : F) := dim D - finrank ℂ (pass D x)

instance (D : Allow F) (x : F) : FiniteDimensional ℂ (pass D x) :=
  Submodule.finiteDimensional_of_le (show pass D x ≤ win D from inf_le_left)

theorem pass_iff : y ∈ pass D x ↔ y∈win D ∧ x*y∈win D := Iff.rfl

theorem loss_eq (D : Allow F) (x : F) :
    loss D x + finrank ℂ (pass D x) = dim D :=
  Nat.sub_add_cancel (Submodule.finrank_mono (show pass D x ≤ win D from inf_le_left))

theorem dim_mono (h : D ≤ D') : dim D ≤ dim D' := Submodule.finrank_mono (win_mono h)

theorem shift_up (D : Allow F) {x : F} (nx : x≠0) (j : ℕ) {y : F} (hy : y∈win D) :
    x^j*y∈win (D + j • burden x) := by
  intro p
  by_cases n : y=0
  · exact .inl (by rw [n,mul_zero])
  have s := (hy p).resolve_left n
  change -(D p:ℤ) ≤ (ordAt p).ord y at s
  obtain ⟨k,c⟩ := power_precise (ordAt p) nx j
  refine .inr ?_
  change -((D+j • burden x) p:ℤ) ≤ (ordAt p).ord (x^j*y)
  rw [(ordAt p).prod _ _ k n,c,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    burden_at,debt,if_neg nx,pole,Nat.cast_add,Nat.cast_mul]
  have h : -(ordAt p).ord x ≤ ↑(-(ordAt p).ord x).toNat := by omega
  linarith only [s,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg j)]

theorem shift_down (D : Allow F) {x : F} (nx : x≠0) (j : ℕ) {y : F}
    (hy : y∈win D) (hp : x^(j+1)*y ∈ win (D + j • burden x)) :
    x*y∈win D := by
  intro p
  by_cases n : y=0
  · exact .inl (by rw [n,mul_zero])
  have s := (hy p).resolve_left n
  change -(D p:ℤ) ≤ (ordAt p).ord y at s
  obtain ⟨k,c⟩ := power_precise (ordAt p) nx (j+1)
  have b := (hp p).resolve_left (mul_ne_zero k n)
  change -((D+j • burden x) p:ℤ) ≤ (ordAt p).ord (x^(j+1)*y) at b
  rw [(ordAt p).prod _ _ k n,c,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    burden_at,debt,if_neg nx,pole,Nat.cast_add,Nat.cast_mul] at b
  refine .inr ?_
  change -(D p:ℤ) ≤ (ordAt p).ord (x*y)
  rw [(ordAt p).prod _ _ nx n]
  by_cases g : 0≤(ordAt p).ord x
  · omega
  rw [Int.ofNat_toNat,max_eq_left (by omega),Nat.cast_add,Nat.cast_one] at b
  linarith only [b]

theorem growth_step (D : Allow F) {x : F} (nx : x≠0) (j : ℕ) :
    dim (D + j • burden x) + loss D x ≤ dim (D + (j+1) • burden x) := by
  let V := win (D + j • burden x)
  let A := LinearMap.mulLeft ℂ (x^(j+1))
  let B := (win D).map A
  have h : Function.Injective A :=
    fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ nx) e
  have a : finrank ℂ B = dim D := (Submodule.equivMapOfInjective A h (win D)).finrank_eq.symm
  have i : B ⊓ V ≤ (pass D x).map A := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hz.1
    exact ⟨y,⟨hy,shift_down D nx j hy hz.2⟩,rfl⟩
  have r : B ⊔ V ≤ win (D + (j+1) • burden x) := by
    refine sup_le ?_ (win_mono (by rw [succ_nsmul,←add_assoc];exact le_self_add))
    rintro z ⟨y,hy,rfl⟩
    exact shift_up D nx (j+1) hy
  have l := (Submodule.finrank_mono i).trans (Submodule.finrank_map_le A (pass D x))
  have e := Submodule.finrank_sup_add_finrank_inf_eq B V
  have u := Submodule.finrank_mono r
  rw [a] at e
  have q := loss_eq D x
  change finrank ℂ V + loss D x ≤ _
  unfold dim at *
  omega

theorem growth (D : Allow F) {x : F} (nx : x≠0) (j : ℕ) :
    dim D + j * loss D x ≤ dim (D + j • burden x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,←add_assoc]
    exact (Nat.add_le_add_right ih _).trans (growth_step D nx j)

end
end Erdos104.A1

#print axioms Erdos104.A1.finite_rank
#print axioms Erdos104.A1.growth

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {D : Allow F} {x y : F}

theorem loss_zero (D : Allow F) (hx : height x=0) : loss D x=0 := by
  obtain ⟨c,rfl⟩ := (constant_iff F x).mp hx
  have eq : pass D (algebraMap ℂ F c)=win D := by
    refine le_antisymm inf_le_left (le_inf le_rfl ?_)
    intro y hy
    change algebraMap ℂ F c*y ∈ win D
    rw [←Algebra.smul_def]
    exact Submodule.smul_mem _ _ hy
  rw [loss,eq,dim,Nat.sub_self]

theorem loss_mul (D : Allow F) (x y : F) :
    loss D (x*y) ≤ loss D x + loss D y := by
  by_cases ny : y=0
  · rw [ny,mul_zero]
    exact Nat.le_add_left _ _
  let A := LinearMap.mulLeft ℂ y
  let B := (pass D y).map A
  have h : Function.Injective A := fun _ _ e => mul_left_cancel₀ ny e
  have a : finrank ℂ B = finrank ℂ (pass D y) :=
    (Submodule.equivMapOfInjective A h (pass D y)).finrank_eq.symm
  have i : B ⊓ pass D x ≤ (pass D (x*y)).map A := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz.1
    exact ⟨w,pass_iff.mpr ⟨hw.1,by rw [mul_assoc];exact hz.2.2⟩,rfl⟩
  have r : B ⊔ pass D x ≤ win D := by
    refine sup_le ?_ inf_le_left
    rintro z ⟨w,hw,rfl⟩
    exact hw.2
  have l := (Submodule.finrank_mono i).trans (Submodule.finrank_map_le A _)
  have e := Submodule.finrank_sup_add_finrank_inf_eq B (pass D x)
  have u := Submodule.finrank_mono r
  rw [a] at e
  have q := loss_eq D x
  have q' := loss_eq D y
  have q'' := loss_eq D (x*y)
  unfold dim at *
  omega

omit [Algebra ℂ F] [IsScalarTower ℂ RF F] in
theorem height_pow {x : F} (nx : x≠0) (j : ℕ) : height (x^j) = j*height x := by
  have e : burden (x^j) = j • burden x := by
    ext p
    obtain ⟨h,b⟩ := power_precise (ordAt p) nx j
    rw [Finsupp.smul_apply,smul_eq_mul,burden_at,burden_at,debt,if_neg h,debt,if_neg nx,
      pole,pole,b,← mul_neg]
    rw [← Int.ofNat_inj,Int.ofNat_toNat,Nat.cast_mul,Int.ofNat_toNat]
    by_cases u : 0 ≤ -(ordAt p).ord x
    · rw [max_eq_left u,max_eq_left (mul_nonneg (by omega) u)]
    · rw [max_eq_right (le_of_not_ge u),mul_zero,max_eq_right (mul_nonpos_of_nonneg_of_nonpos
        (by omega) (le_of_not_ge u))]
  rw [← deg_burden,e,map_nsmul,smul_eq_mul,deg_burden]

theorem loss_pow (D : Allow F) {x : F} (j : ℕ) : loss D (x^j) ≤ j*loss D x := by
  induction j with
  | zero => rw [pow_zero,loss_zero D (sizeH_one _),Nat.zero_mul]
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (loss_mul D _ _).trans (Nat.add_le_add_right ih _)

theorem escape (D : Allow F) (x : F) {j : ℕ} (hj : 2*Finsupp.degree D< j*height x) :
    dim D ≤ j * loss D x := by
  have hx : x≠0 := by
    rintro rfl
    rw [height,sizeH_zero,Nat.mul_zero] at hj
    omega
  have b : pass D (x^j) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro y hy
    change y = 0
    by_contra h
    obtain ⟨u,v⟩ := pass_iff.mp hy
    have t : height (x^j) ≤ height (x^j*y) + height y := by
      have m := (budget (functionPrincipal F)).div (x^j*y) y
      rw [mul_div_cancel_right₀ _ h] at m
      change hh (functionPrincipal F) (x^j) ≤ hh _ (x^j*y) + hh _ y at m
      simp only [hh_nat] at m
      exact_mod_cast m
    rw [height_pow hx] at t
    have tu := cost u
    have tv := cost v
    omega
  have q := loss_eq D (x^j)
  rw [b,finrank_bot,Nat.add_zero] at q
  exact q ▸ loss_pow D j

theorem loss_pos (D : Allow F) (h : 0<height x) : 0<loss D x := by
  have u : 1 ∈ win D := by
    intro p
    exact .inr (show -(D p:ℤ) ≤ (ordAt p).ord 1 by rw [(ordAt p).one];omega)
  have : Nontrivial (win D) := ⟨⟨⟨1,u⟩,0,fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
  have m : 0 < dim D := finrank_pos
  let j := 2*Finsupp.degree D+1
  have e := escape D x (j:=j) ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right j h))
  exact Nat.pos_of_mul_pos_left (m.trans_le e)

theorem loss_lower (D : Allow F) (x : F) (h : 2*loss D x ≤ dim D) :
    dim D * height x ≤ 4 * Finsupp.degree D * loss D x := by
  by_cases z : height x=0
  · simp [z]
  let j := 2*Finsupp.degree D / height x + 1
  have a : 2*Finsupp.degree D < j*height x := by
    rw [show j = _ + 1 from rfl,Nat.add_mul,one_mul]
    have e := Nat.mod_lt (2*Finsupp.degree D) (by omega : 0<height x)
    have f := Nat.mod_add_div (2*Finsupp.degree D) (height x)
    rw [Nat.mul_comm (height x)] at f
    omega
  have v : j*height x ≤ 2*Finsupp.degree D + height x := by
    unfold j
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have b := Nat.mul_le_mul_right (height x) (escape D x a)
  have c := Nat.mul_le_mul_right (loss D x) v
  have k := Nat.mul_le_mul_right (height x) h
  nlinarith only [b,c,k]

end
end Erdos104.A1

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

def Best (D : Allow F) :=
  ∀ D' : Allow F, dim D ≤ dim D' →
    dim D' * Finsupp.degree D ≤ 2 * dim D * Finsupp.degree D'

theorem exists_best (m : ℕ) (z : F) (h : 0 < height z) :
    ∃ D : Allow F, m ≤ dim D ∧ 2 ≤ dim D ∧ Best D := by
  have nz : z≠0 := by
    rintro rfl
    rw [height,sizeH_zero] at h
    omega
  let A : Set ℝ := {a | ∃ D : Allow F, m ≤ dim D ∧ 2 ≤ dim D ∧
    a = (dim D:ℝ) / Finsupp.degree D}
  have nzD (D : Allow F) (hd : 2 ≤ dim D) : 0 < Finsupp.degree D := by
    have e := (finite_rank D).2
    unfold dim at hd
    omega
  have b : BddAbove A := by
    refine ⟨3,?_⟩
    rintro a ⟨D,_,hd,rfl⟩
    have n := nzD D hd
    apply (div_le_iff₀ (by exact_mod_cast n : 0<((Finsupp.degree D:ℕ):ℝ))).mpr
    have e := (finite_rank D).2
    exact_mod_cast (show dim D ≤ 3*Finsupp.degree D by unfold dim;omega)
  have p : 0 < sSup A := by
    let D : Allow F := (m+2) • burden z
    have g := growth 0 nz (m+2)
    rw [zero_add] at g
    have l := Nat.le_mul_of_pos_right (m+2) (loss_pos 0 h)
    have w : m+2 ≤ dim D := by unfold D;omega
    have n := nzD D (by omega)
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast (show 0<dim D by omega) : 0<(dim D:ℝ))
      (by exact_mod_cast n : 0<((Finsupp.degree D:ℕ):ℝ))) (le_csSup b ⟨D,by omega,by omega,rfl⟩)
  have u : A.Nonempty := by
    by_contra e
    rw [Set.not_nonempty_iff_eq_empty.mp e,Real.sSup_empty] at p
    exact lt_irrefl _ p
  obtain ⟨a,⟨D,hD,kD,rfl⟩,lt⟩ := exists_lt_of_lt_csSup u (show sSup A / 2 < sSup A by linarith)
  refine ⟨D,hD,kD,?_⟩
  intro E e
  have hd : (0:ℝ) < Finsupp.degree D := by exact_mod_cast nzD _ kD
  have he : (0:ℝ) < Finsupp.degree E := by exact_mod_cast nzD _ (kD.trans e)
  have l : (dim E:ℝ)/Finsupp.degree E ≤ sSup A := le_csSup b ⟨E,hD.trans e,kD.trans e,rfl⟩
  have hi : (dim E:ℝ)/Finsupp.degree E ≤ 2*dim D/Finsupp.degree D := by
    rw [mul_div_assoc]
    linarith only [lt,l]
  exact_mod_cast (div_le_div_iff₀ he hd).mp hi

theorem Best.upper {D : Allow F} (h : Best D) (x : F) :
    Finsupp.degree D * loss D x ≤ 4 * dim D * height x := by
  by_cases hd : Finsupp.degree D=0
  · simp [hd]
  by_cases z : height x = 0
  · simp [loss_zero D z]
  have nx : x ≠ 0 := by
    rintro rfl
    exact z (sizeH_zero _)
  have g := growth D nx (Finsupp.degree D)
  have k := h _ ((Nat.le_add_right _ _).trans g)
  rw [map_add,map_nsmul,smul_eq_mul,deg_burden] at k
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hd)
  have q := Nat.mul_le_mul_right (Finsupp.degree D) g
  have r := Nat.le_mul_of_pos_right (2 * dim D * Finsupp.degree D) (Nat.pos_of_ne_zero z)
  nlinarith only [q,k,r,Nat.zero_le (dim D*Finsupp.degree D)]

structure Window (D : Allow F) (B L M : ℕ) : Prop where
  pos : 0<M
  wide : 2*L*M ≤ dim D
  upper : ∀ x : F, height x ≤ B → 2*loss D x ≤ M
  lower : ∀ x : F, loss D x ≤ L*M → height x ≤ 48*L*B

theorem window (B L : ℕ) (z : F) (hz : 0 < height z) (bz : height z ≤ B) :
    ∃ D : Allow F, ∃ M : ℕ, Window D B L M := by
  obtain ⟨D,g,e,h⟩ := exists_best (72*L*B) z hz
  have p : 0 < Finsupp.degree D := by
    have t := (finite_rank D).2
    unfold dim at e
    omega
  let n := Finsupp.degree D
  let d := dim D
  let M := 8*d*B/n+1
  have lo : 8*d*B ≤ M*n := by
    have a := Nat.mod_lt (8*d*B) p
    have b := Nat.mod_add_div (8*d*B) n
    rw [Nat.mul_comm n] at b
    unfold M
    rw [Nat.add_mul,one_mul]
    unfold n at *
    omega
  have hi : M*n ≤ 12*d*B := by
    have l := (Nat.le_mul_of_pos_right n (loss_pos D hz)).trans
      ((h.upper z).trans (Nat.mul_le_mul_left _ bz))
    unfold M
    rw [Nat.add_mul,one_mul]
    have a := Nat.div_mul_le_self (8*d*B) n
    change n ≤ 4*d*B at l
    linarith only [a,l]
  have w : 2*L*M ≤ d := by
    have a : d ≤ 3*n := by
      have t := (finite_rank D).2
      unfold d n dim
      omega
    have f := Nat.mul_le_mul_left (2*L) hi
    have r := Nat.mul_le_mul_left (2*L*12) (Nat.mul_le_mul_right B a)
    have t := Nat.mul_le_mul_right n g
    change 72*L*B*n ≤ d*n at t
    apply Nat.le_of_mul_le_mul_right _ p
    change _ * n ≤ d*n
    nlinarith only [f,r,t]
  refine ⟨D,M,⟨Nat.succ_pos _,w,?_,?_⟩⟩
  · intro x hx
    have a : n*loss D x ≤ 4*d*B := (h.upper x).trans (Nat.mul_le_mul_left _ hx)
    apply Nat.le_of_mul_le_mul_right _ p
    change _ * n ≤ M*n
    nlinarith only [a,lo]
  · intro x hx
    have a : d*height x ≤ 4*n*loss D x := loss_lower D x (by
      rw [mul_assoc] at w
      exact (Nat.mul_le_mul_left _ hx).trans w)
    have r := Nat.mul_le_mul_left (4*n) hx
    have t := Nat.mul_le_mul_left (4*L) hi
    apply Nat.le_of_mul_le_mul_left _ (show 0<d by unfold d;omega)
    nlinarith only [a,r,t]

end
end Erdos104.A1


#print axioms Erdos104.A1.window
