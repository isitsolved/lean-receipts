import Mathlib.Data.Finsupp.Encodable
import CapOnePlace101
import CapPlacedFrontier101
namespace CapBoundedGerm101
open Filter Classical
noncomputable section

open CapResidueBridge101 (U Θ large)
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
abbrev G (K : Type) := Germ U K

def bd (z : G K) := ∃ f : ℕ → K, (f : G K)=z ∧ ∃ C:ℝ,∀ᶠ j in U,w (f j) ≤ C

theorem bd_coe {f : ℕ → K} :
    bd w (f : G K) ↔ ∃ C:ℝ, ∀ᶠ j in U,w (f j)≤C := by
  constructor
  · rintro ⟨g,e,C,h⟩
    exact ⟨C,((Germ.coe_eq.mp e).and h).mono (fun j hj => (hj.1 : g j=f j) ▸ hj.2)⟩
  exact fun h => ⟨_,rfl,h⟩

def embed : K →+* G K where
  toFun x := ((fun _ : ℕ => x) : G K)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem either (x : G K) : bd w x ∨ bd w x⁻¹ := by
  refine Germ.inductionOn x ?_
  intro f
  by_cases h : ∀ᶠ j in U,w (f j) ≤ 1
  · exact .inl ((bd_coe w).mpr ⟨1,h⟩)
  right
  rw [← Germ.coe_inv]
  refine (bd_coe w).mpr ⟨1,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr h] with j hj
  rw [Pi.inv_apply,map_inv₀]
  exact inv_le_one_of_one_le₀ (le_of_not_ge hj)

variable [CharZero K]
instance instChar : CharZero (G K) := by
  constructor
  intro n m h
  apply Nat.cast_injective (R:=K)
  apply embed.injective
  rwa [map_natCast,map_natCast]

def ring : Subalgebra ℚ (G K) where
  carrier := {x | bd w x}
  add_mem' := by
    rintro _ _ ⟨f,rfl,C,hf⟩ ⟨g,rfl,B,hg⟩
    rw [← Germ.coe_add]
    exact (bd_coe w).mpr ⟨C+B,(hf.and hg).mono fun i h =>
      (w.add_le _ _).trans (add_le_add h.1 h.2)⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,C,hf⟩ ⟨g,rfl,B,hg⟩
    rw [← Germ.coe_mul]
    refine (bd_coe w).mpr ⟨C*B,(hf.and hg).mono fun i h => ?_⟩
    rw [Pi.mul_apply,map_mul]
    exact mul_le_mul h.1 h.2 (w.nonneg _) ((w.nonneg _).trans h.1)
  one_mem' := ⟨1,rfl,w 1,Eventually.of_forall fun _ => le_rfl⟩
  zero_mem' := ⟨0,rfl,w 0,Eventually.of_forall fun _ => le_rfl⟩
  algebraMap_mem' q := by
    rw [←RingHom.map_rat_algebraMap (embed (K:=K))]
    exact ⟨fun _ => algebraMap ℚ K q,rfl,_,Eventually.of_forall fun _ => le_rfl⟩

theorem count (A : Type) [CommRing A] [IsDomain A] [Algebra ℚ A]
    [h : Algebra.FiniteType ℚ A] : Countable (FractionRing A) := by
  obtain ⟨s,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp h
  have : Countable (MvPolynomial s ℚ) := Function.Injective.countable
    (f:=fun x : MvPolynomial s ℚ => AddMonoidAlgebra.coeff x)
    (fun _ _ h => congrArg AddMonoidAlgebra.ofCoeff h)
  have : Countable A := hf.countable
  let g (p : A × A) := algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2
  apply Function.Surjective.countable (f:=g)
  intro z
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective A z
  exact ⟨(a,b),e⟩

theorem largest {S : Set (G K)} (hs : S.Finite) (h : S.Nonempty) (hn : ∀x∈S,x≠0) :
    ∃ t∈S,∀x∈S,x/t∈ring w := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact h.elim (fun _ e => False.elim e)
  | @insert x S _ _ ih =>
    have nx := hn x (Set.mem_insert _ _)
    by_cases h' : S.Nonempty
    · obtain ⟨t,ht,hh⟩ := ih h' fun _ ha => hn _ (Set.mem_insert_of_mem _ ha)
      have nt := hn t (Set.mem_insert_of_mem _ ht)
      rcases either w (x/t) with hx|hx
      · refine ⟨t,Set.mem_insert_of_mem _ ht,?_⟩
        rintro a (rfl|ha)
        · exact hx
        exact hh a ha
      rw [inv_div] at hx
      refine ⟨x,Set.mem_insert _ _,?_⟩
      rintro a (rfl|ha)
      · rw [div_self nx];exact (ring w).one_mem
      rw [←div_mul_div_cancel₀ nt]
      exact (ring w).mul_mem (hh a ha) hx
    refine ⟨x,Set.mem_insert _ _,?_⟩
    rintro a (rfl|ha)
    · rw [div_self nx];exact (ring w).one_mem
    exact (h' ⟨a,ha⟩).elim

open CapVal101 CapScaleVal101 WithZero
open CapBoundedCone101 (first Units)

def tiny (x : G K) := ¬bd w x⁻¹

theorem tiny.nz {w : AbsoluteValue K ℝ} {x : G K} (h : tiny w x) : x ≠ 0 := by
  rintro rfl
  exact h (by rw [inv_zero];exact (ring w).zero_mem)

omit [CharZero K] in
theorem tiny.bounded {w : AbsoluteValue K ℝ} {x : G K} (h : tiny w x) : bd w x :=
  (either w x).resolve_right h

structure Center {F : Type} [Field F] (v : Place F) (f : F →+* G K)
    (S : Set (G K)) : Prop where
  covers : ∀ x∈S,∃ a,f a=x
  small : ∀ a, f a∈S → bd w (f a) → At v a 0
  vanishes : ∀ a, f a∈S → tiny w (f a) → At v a 1
  units : ∀ N, Units (first v) N
  active : ∃ π, π≠0 ∧ At v π 1

theorem units {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (v : Valuation (FractionRing A) ℤᵐ⁰)
    (h : ∀ a,v (algebraMap A (FractionRing A) a) ≤ 1) (N : ℕ) :
    Units (first (place v)) N := by
  intro n hn _ h'
  let ι := algebraMap A (FractionRing A)
  let a := algebraMap ℚ A (n : ℚ)
  let b := algebraMap ℚ A (n : ℚ)⁻¹
  have ab : a*b=1 := by
    unfold a b
    rw [←map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),map_one]
  have prod : v (ι a)*v (ι b)=1 := by rw [←map_mul,←map_mul,ab,map_one,map_one]
  have high : 1≤v (ι a) := by
    calc
      1 = v (ι a)*v (ι b) := prod.symm
      _ ≤ v (ι a)*1 := mul_le_mul_right (h b) _
      _ = _ := mul_one _
  have eq : CapWide101.cnt (FractionRing A) n=ι a := by
    unfold a
    rw [map_natCast,map_natCast]
    clear *-; induction n with
    | zero => rw [CapWide101.cnt_zero,Nat.cast_zero]
    | succ n ih => rw [CapWide101.cnt_succ,ih,Nat.cast_succ]
  change At (place v) _ 1 at h'
  rw [eq] at h'
  have nz : ι a≠0 := by
    intro h0
    rw [h0,map_zero] at high
    exact one_ne_zero (le_antisymm high zero_le)
  have hb := h'.resolve_left nz
  rw [(ord_zero_iff _ nz).mpr (le_antisymm (h a) high)] at hb
  omega

theorem centered {S : Set (G K)} (hs : S.Finite) (hn : ∃x∈S,tiny w x) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F)
      (v : Place F) (f : F →+* G K), Center w v f S := by
  let T := {x∈S | tiny w x}
  have ht : T.Finite := hs.subset fun _ h => h.1
  obtain ⟨t,⟨hs₀,h₀⟩,hmax⟩ := largest w ht (by simpa [T,Set.Nonempty] using hn)
    (fun _ h => h.2.nz)
  let V := S ∪ (fun x => x⁻¹) '' S
  let P := (V ∩ (ring w : Set (G K))) ∪ (fun x => x/t) '' T
  have hp : P.Finite :=
    ((hs.union (hs.image _)).inter_of_left _).union (ht.image _)
  let A := Algebra.adjoin ℚ P
  have small : A ≤ ring w := by
    apply Algebra.adjoin_le
    rintro x (h|⟨y,hy,rfl⟩)
    · exact h.2
    exact hmax y hy
  have incl {x} (hx : x∈V) (hb : bd w x) : x∈A :=
    Algebra.subset_adjoin (s:=P) (.inl ⟨hx,hb⟩)
  have gen : Algebra.FiniteType ℚ A :=
    A.fg_iff_finiteType.mp ⟨hp.toFinset,by rw [Set.Finite.coe_toFinset]⟩
  let b : A := ⟨t,incl (.inl hs₀) h₀.bounded⟩
  have bn : b≠0 := fun h => h₀.nz (congrArg Subtype.val h)
  have bu : ¬ IsUnit b := by
    intro h
    obtain ⟨u,hu⟩ := h.exists_right_inv
    have eq : t*u.val=1 := congrArg Subtype.val hu
    have he : u.val=t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm,eq])
    exact h₀ (he ▸ (small u.property : bd w u.val))
  obtain ⟨v,hv,hi⟩ := CapOnePlace101.affine bn bu
  let F := FractionRing A
  let g := algebraMap A F
  let f : F →+* G K := IsFractionRing.lift (show Function.Injective A.val.toRingHom from Subtype.val_injective)
  have eq (a : A) : f (g a)=a := IsFractionRing.lift_algebraMap _ a
  have le (a : A) : At (place v) (g a) 0 := by
    by_cases ha : g a=0
    · exact .inl ha
    have := (log_le_iff_le_exp (v.ne_zero_iff.mpr ha) (a:=(0:ℤ))).mpr
      (by rw [exp_zero];exact hi a)
    exact .inr (by rw [ord_place];omega)
  have lt : At (place v) (g b) 1 := by
    have nz : g b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr bn
    have := (log_lt_iff_lt_exp (v.ne_zero_iff.mpr nz) (a:=(0:ℤ))).mpr
      (by rw [exp_zero];exact hv)
    exact .inr (by rw [ord_place];omega)
  refine ⟨F,inferInstance,inferInstance,count A,place v,f,?_,?_,?_,units v hi,
    g b,(map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr bn,lt⟩
  · intro x hx
    rcases either w x with h|h
    · exact ⟨g ⟨x,incl (.inl hx) h⟩,eq _⟩
    refine ⟨(g ⟨x⁻¹,incl (.inr ⟨x,hx,rfl⟩) h⟩)⁻¹,?_⟩
    rw [map_inv₀,eq];exact inv_inv _
  · intro a ha hb
    let c : A := ⟨f a,incl (.inl ha) hb⟩
    exact f.injective (eq c) ▸ le c
  intro a ha ht'
  let c : A := ⟨f a/t,Algebra.subset_adjoin (s:=P) (.inr ⟨f a,⟨ha,ht'⟩,rfl⟩)⟩
  have hc : g c*g b=a := by
    apply f.injective
    rw [map_mul,eq,eq]
    exact div_mul_cancel₀ _ h₀.nz
  rw [←hc]
  exact (le c).mul lt


end
end CapBoundedGerm101
#print axioms CapBoundedGerm101.bd_coe
#print axioms CapBoundedGerm101.either
#print axioms CapBoundedGerm101.count
#print axioms CapBoundedGerm101.largest
#print axioms CapBoundedGerm101.units
#print axioms CapBoundedGerm101.centered
