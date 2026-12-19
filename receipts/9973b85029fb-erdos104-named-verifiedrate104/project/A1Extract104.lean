import A1Square104

/-! Derivation-based A1 tangent relation extractor. -/

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

omit [Fintype I] [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] in
theorem motion_sum (d : Motion F) (s : Finset I) (x : I → F) :
    d.d (∑ i∈s, x i) = ∑ i∈s, d.d (x i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,d.zero]
  | insert i s hi g => rw [sum_insert hi,sum_insert hi,d.add,g]

def Moving (b : T → win D →ₗ[ℂ] ℂ) (y : T × I → ℂ) :=
  ∀ z : T × I → ℂ, ∃ (d : Motion F) (δ : win D → win D),
    (∀ x, (δ x).val = d.d x.val) ∧
    (∀ t x, d.d (coeff F (b t x))=coeff F (b t (δ x))) ∧
    (∀ i,d.d (coeff F (y i))=coeff F (z i))

theorem moving (b : T → win D →ₗ[ℂ] ℂ) : ∃ y : T × I → ℂ, Moving b y := by
  let e := finBasis ℂ (win D)
  let s := univ.image (fun i => (e i).val)
  let g := univ.image (fun it : Fin (dim D) × T => coeff F (b it.2 (e it.1)))
  obtain ⟨y,f⟩ := vary_all (s∪g) (T × I)
  refine ⟨y,fun z => ?_⟩
  obtain ⟨d,h,k,w⟩ := f z
  choose u hu using fun a:ℂ => (show ∃ c,coeff F c = d.d (coeff F a) from k ⟨a,rfl⟩)
  let δ (x:win D) := ∑ i, u (e.repr x i) • e i
  refine ⟨d,δ,?_,?_,w⟩
  · intro x
    have q := congrArg (win D).subtype (e.sum_repr x)
    change _ = d.d ((win D).subtype x)
    rw [←q,map_sum,motion_sum]
    change (win D).subtype (∑ i, u (e.repr x i) • e i) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_smul, Algebra.smul_def, d.mul,show d.d ((win D).subtype (e i))=0 from
      h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))), mul_zero,add_zero]
    exact congrArg (· * _) (hu _)
  · intro t x
    have hx := congrArg (b t) (e.sum_repr x)
    unfold δ
    rw [←hx,map_sum,map_sum,map_sum,map_sum,motion_sum]
    apply sum_congr rfl
    intro i _
    have ez : d.d (coeff F (b t (e i))) = 0 :=
      h _ (mem_union_right _ (mem_image_of_mem (fun it : Fin (dim D) × T =>
        coeff F (b it.2 (e it.1))) (mem_univ (i,t))))
    simp only [map_smul,smul_eq_mul,map_mul,d.mul,ez,mul_zero,add_zero,hu]

omit [Fintype T] in
theorem slope {b : T → win D →ₗ[ℂ] ℂ} {y z : T × I → ℂ}
    {d : Motion F} {δ : win D → win D}
    (w : ∀ t x, d.d (coeff F (b t x))=coeff F (b t (δ x)))
    (h : ∀ i,d.d (coeff F (y i))=coeff F (z i))
    (x : I → win D) (t : T) (m : ∑ i, y (t,i)*b t (x i) = 0) :
    ∑ i, z (t,i)*b t (x i) + ∑ i, y (t,i)*b t (δ (x i)) = 0 := by
  have q := congrArg (fun a => d.d (coeff F a)) m
  simp only [map_sum,map_zero,map_mul,motion_sum,d.mul,h,w,d.zero,sum_add_distrib] at q
  apply (coeff F).injective
  simp only [map_add,map_sum,map_mul,map_zero]
  exact q

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

variable {s : Finset J}

def tangent (D : Allow F) (U : Submodule F (J → F)) (h : s ↪ I) (c : I → s → F) :
    Submodule ℂ (I → J → win D) where
  carrier := {T | ∀ i, unpack T i - ∑ j:s, c i j • unpack T (h j) ∈ U}
  zero_mem' := fun i => by
    have e (i : I) : unpack (0 : I → J → win D) i = 0 := rfl
    simp only [e,smul_zero,sum_const_zero,sub_zero]
    exact U.zero_mem
  add_mem' := by
    intro Y Z a b i
    have e (i:I) : unpack (Y+Z) i = unpack Y i + unpack Z i := rfl
    simp only [e,smul_add,sum_add_distrib,add_sub_add_comm]
    exact U.add_mem (a i) (b i)
  smul_mem' := by
    intro a Y m i
    have e (j:I) : unpack (a • Y) j = coeff F a • unpack Y j := by
      funext k
      exact Algebra.smul_def _ _
    simp only [e,smul_comm (c i _) (coeff F a),←smul_sum,←smul_sub]
    exact U.smul_mem _ (m i)

omit [Fintype I] [Fintype J] in
theorem derivative_mem {Y : I → J → win D} (h : s ↪ I) (c : I → s → F)
    (rel : ∀ i, ∑ j:s, c i j • unpack Y (h j) = unpack Y i)
    {d : Motion F} {δ : win D → win D} (dd : ∀ x, (δ x).val = d.d x.val) :
    (fun i j => δ (Y i j)) ∈ tangent D (carrier Y) h c := by
  intro i
  let T := fun i j => δ (Y i j)
  have e : unpack T i - ∑ j:s, c i j • unpack T (h j) =
      ∑ j:s, d.d (c i j) • unpack Y (h j) := by
    funext k
    have m := congrArg d.d (congrFun (rel i) k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,motion_sum,d.mul,sum_add_distrib] at m
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unpack,T,dd]
    exact sub_eq_of_eq_add m.symm
  rw [e]
  apply Submodule.sum_mem
  intro j _
  exact (carrier Y).smul_mem _ (Submodule.subset_span (Set.mem_range_self (h j)))

theorem pi_dim (A E : Type) [Fintype A] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] : finrank ℂ (A → E) = Fintype.card A * finrank ℂ E := by
  simp only [finrank_pi_fintype,sum_const,card_univ,smul_eq_mul]

theorem tangent_rank (D : Allow F) (U : Submodule F (J → F)) (h : s ↪ I) (c : I → s → F) :
    finrank ℂ (tangent D U h c) ≤ s.card * (Fintype.card J * dim D) +
      Fintype.card I * finrank ℂ (slim D U) := by
  let V := tangent D U h c
  let A : V →ₗ[ℂ] (s → J → win D) :=
    LinearMap.pi fun j => (LinearMap.proj (h j)).comp V.subtype
  have k (x:A.ker) (i:I) : x.val.val i ∈ slim D U := by
    have e (j:s) : x.val.val (h j) = 0 := congrFun x.property j
    have z (j:s) : unpack x.val.val (h j)=0 := by
      funext j'
      exact congrArg Subtype.val (congrFun (e j) j')
    have m : unpack x.val.val i - ∑ j:s, c i j • unpack x.val.val (h j) ∈ U :=
      x.val.property i
    simp only [z,smul_zero,sum_const_zero,sub_zero] at m
    exact slim_iff.mpr m
  let B : A.ker →ₗ[ℂ] (I → slim D U) := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp (V.subtype.comp A.ker.subtype)).codRestrict _ (fun x => k x i)
  have g : Function.Injective B := fun x y e =>
    Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  have m := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥V) (V₂:=(s → J → win D)) A
  change finrank ℂ V ≤ _
  rw [←m]
  refine (Nat.add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective g)).trans_eq ?_
  rw [pi_dim I ↥(slim D U)]
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,dim]

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

def sample (b : T → win D →ₗ[ℂ] ℂ) (y : T × I → ℂ) :
    (I → win D) →ₗ[ℂ] (T → ℂ) :=
  LinearMap.pi fun t => ∑ i, y (t,i) • ((b t).comp (LinearMap.proj i))

omit [Fintype T] in
theorem sample_at (b : T → win D →ₗ[ℂ] ℂ) (y : T × I → ℂ) (x : I → win D) (t:T) :
    sample b y x t = ∑ i, y (t,i)*b t (x i) := by
  change (∑ i, y (t,i) • ((b t).comp (LinearMap.proj i))) x = _
  rw [LinearMap.sum_apply]
  rfl

variable {s : Finset J} {g : Finset T}

omit [Fintype T] in
theorem tangential {Y : I → J → win D} {h : s ↪ I} {c : I → s → F}
    (rel : ∀ i, ∑ j:s, c i j • unpack Y (h j) = unpack Y i)
    {b : T → win D →ₗ[ℂ] ℂ} {y : T × I → ℂ} (free : Moving b y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample b y).ker)
    (sol : ∀ z : g → s → ℂ, ∃ v : T × I → ℂ, ∀ t:g, ∀ j:s,
        ∑ i, v (t.val,i) * b t.val (Y i j.val) = z t j) :
    g.card * s.card ≤ finrank ℂ (tangent D (carrier Y) h c) := by
  let V := tangent D (carrier Y) h c
  let C (j:s) : V →ₗ[ℂ] (I → win D) :=
    LinearMap.pi fun i => (LinearMap.proj j.val).comp ((LinearMap.proj i).comp V.subtype)
  let L : V →ₗ[ℂ] (g → s → ℂ) := LinearMap.pi fun t =>
    LinearMap.pi fun j => (LinearMap.proj t.val).comp ((sample b y).comp (C j))
  have onto : Function.Surjective L := by
    intro z
    obtain ⟨v,hv⟩ := sol (-z)
    obtain ⟨d,δ,e,hd,hy⟩ := free v
    refine ⟨⟨_,derivative_mem h c rel e⟩,?_⟩
    funext t j
    change sample b y (fun i => δ (Y i j.val)) t.val = z t j
    rw [sample_at]
    have r := slope hd hy (fun i => Y i j.val) t.val (by
      rw [←sample_at]
      exact congrFun (base j.val) t.val)
    rw [hv t j,Pi.neg_apply,Pi.neg_apply] at r
    exact (neg_add_eq_zero.mp r).symm
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  rw [pi_dim ↥g,finrank_pi,Fintype.card_coe,Fintype.card_coe] at le
  exact le

theorem global_rank {Y : I → J → win D} (p : T ↪ Spot F) (hp : ∀ t,D (p t)=0)
    {y : T × I → ℂ} (free : Moving (fun t => atWin (hp t)) y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample (fun t => atWin (hp t)) y).ker) :
    let r := finrank F (carrier Y)
    Fintype.card T * r ≤ r * (r * Finsupp.degree D) +
      (r * (Fintype.card J * dim D) + Fintype.card I * finrank ℂ (slim D (carrier Y))) := by
  obtain ⟨s,h,size,gen,det⟩ := square Y
  obtain ⟨g,cnt,sol⟩ := independent_points det p hp
  have incl (i:I) : unpack Y i ∈ Submodule.span F (Set.range (unpack Y ∘ h)) := by
    rw [gen]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c rel using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (incl i)
  have k := (tangential (h:=h) (c:=c) (Y:=Y) (g:=g) rel free base sol).trans
    (tangent_rank D (carrier Y) h c)
  dsimp only
  rw [←size]
  have a := Nat.mul_le_mul_right s.card cnt
  rw [Nat.add_mul,Nat.mul_comm (s.card * Finsupp.degree D),Nat.add_comm] at a
  exact a.trans (Nat.add_le_add_left k _)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

open UnitCircleNetwork Chords
variable {D : Allow F} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]

theorem budget_contradiction {r u d k M L j a : ℕ}
    (cost : u*(d-M) * r ≤ r*(r*k)+(r*(j*d)+u*a))
    (gap : a+r*M < r*d) (h : r≤j) (l : j≤L) (large : L^2*(k+d)<u) : False := by
  have lo := Nat.mul_le_mul_right r (show d ≤ d-M+M by omega)
  have le : a+1 ≤ (d-M)*r := by nlinarith only [lo,gap]
  have b := Nat.mul_le_mul_left u le
  have c : r*(r*k)+(r*(j*d)) ≤ L^2*(k+d) := by
    rw [mul_add,←mul_assoc,←mul_assoc r j,pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul (h.trans l) (h.trans l)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (h.trans l) l))
  nlinarith only [b,c,cost,large]

theorem extract {M L : ℕ} {Y : I → J → win D} (p : T ↪ Spot F) (hp : ∀ t,D (p t)=0)
    {y : T × I → ℂ} (free : Moving (fun t => atWin (hp t)) y)
    (base : ∀ j, (fun i => Y i j) ∈ (sample (fun t => atWin (hp t)) y).ker)
    (neq : Y ≠ 0) (le : Fintype.card J ≤ L)
    (many : L^2*(Finsupp.degree D + dim D)<Fintype.card I)
    (count : Fintype.card T = Fintype.card I * (dim D-M)) :
    ∃ x ∈ carrier Y, x≠0 ∧ ∀ j, loss D (x j) ≤ L*M := by
  by_contra! bad
  have t : (0 : ℕ) < finrank F (carrier Y) := by
    apply Nat.pos_of_ne_zero
    intro q
    apply neq
    funext i j
    have m : unpack Y i ∈ carrier Y := Submodule.subset_span (Set.mem_range_self i)
    rw [Submodule.finrank_eq_zero.mp q,Submodule.mem_bot] at m
    exact Subtype.ext (congrFun m j)
  have a := slim_rank D (carrier Y) t le bad
  have b := global_rank (Y:=Y) p hp free base
  change Fintype.card T * finrank F (carrier Y) ≤ _ at b
  rw [count] at b
  have h := Submodule.finrank_le (carrier Y)
  rw [finrank_pi] at h
  exact budget_contradiction b a h le many

end
end Erdos104.A1

#print axioms Erdos104.A1.extract
