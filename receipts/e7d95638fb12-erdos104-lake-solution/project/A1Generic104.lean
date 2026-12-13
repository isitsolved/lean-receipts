import A1Select104
import Fixed104
import Mathlib.Analysis.Real.Cardinality

/-! Generic algebraic variation and dimension bounds. -/

namespace Erdos104.A1
open Finset A0 CapScaleVal101 CapVal101 WithZero Erdos104Valuation Module CapWindowIX101
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra ℂ F] [Algebra RF F]
    [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Minimal coordinate chart for arbitrary finite dimensional domains. -/
def Detect {E : Type} [AddCommGroup E] [Module F E]
    (f : J → E →ₗ[F] F) (s : Finset J) : Prop :=
  ∀ x : E, (∀ j ∈ s, f j x = 0) → x=0

structure Pivot {E : Type} [AddCommGroup E] [Module F E] (f : J → E →ₗ[F] F)
    (s : Finset J) : Prop where
  detect : Detect f s
  unit : ∀ i ∈ s, ∃ x : E, f i x=1 ∧ ∀ j∈s, j≠i → f j x=0

omit [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] in
theorem pivots {E : Type} [AddCommGroup E] [Module F E]
    (f : J → E →ₗ[F] F) (good : Detect f univ) : ∃ s, Pivot f s := by
  let B := univ.filter fun s : Finset J => Detect f s
  obtain ⟨s,hs,hm⟩ := exists_min_image B Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  have b := (mem_filter.mp hs).2
  refine ⟨s,b,?_⟩
  intro i hi
  have e : ¬ Detect f (s.erase i) := by
    intro a
    exact (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,a⟩))
  unfold Detect at e
  push Not at e
  obtain ⟨x,t,n⟩ := e
  have m : f i x≠0 := by
    intro q
    refine n (b x ?_)
    intro j hj
    by_cases z : j=i
    · exact z.symm ▸ q
    exact t _ (mem_erase.mpr ⟨z,hj⟩)
  refine ⟨(f i x)⁻¹ • x, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ m],?_⟩
  intro j hj nj
  rw [map_smul,t _ (mem_erase.mpr ⟨nj,hj⟩),smul_zero]

omit [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F] [Fintype J] in
theorem Pivot.size {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {f : J → E →ₗ[F] F} {s : Finset J} (p : Pivot f s) :
    s.card = finrank F E := by
  let L : E →ₗ[F] (s → F) := LinearMap.pi (fun i => f i.val)
  have a : Function.Injective L := by
    intro x y e
    apply sub_eq_zero.mp
    exact p.detect _ (fun j hj => by rw [map_sub,sub_eq_zero];exact congrFun e ⟨j,hj⟩)
  have b : Function.Surjective L := by
    choose x g t using fun i:s => p.unit i.val i.property
    intro y
    refine ⟨∑ i:s, y i • x i,?_⟩
    ext i
    change f i.val _ = _
    rw [map_sum,sum_eq_single i]
    · rw [map_smul,g,smul_eq_mul,mul_one]
    · intro j _ n
      rw [map_smul,t j _ i.property (fun eq => n (Subtype.ext eq.symm)),smul_zero]
    · intro h;exact (h (mem_univ _)).elim
  simpa only [finrank_pi,Fintype.card_coe] using
    (LinearEquiv.ofBijective L ⟨a,b⟩).finrank_eq.symm

variable {D : Allow F} {B L M : ℕ}

def slim (D : Allow F) (U : Submodule F (J → F)) : Submodule ℂ (J → win D) :=
  (U.restrictScalars ℂ).comap (LinearMap.pi (fun i:J =>
    (win D).subtype.comp (LinearMap.proj i)))

omit [Fintype J] in
theorem slim_iff {U : Submodule F (J → F)} {w : J → win D} :
    w ∈ slim D U ↔ (fun i => (w i : F)) ∈ U := Iff.rfl

theorem slim_rank (D : Allow F) (U : Submodule F (J → F))
    (ne : 0 < finrank F U) (le : Fintype.card J ≤ L)
    (avoid : ∀ x∈U, x≠0 → ∃ j, L*M < loss D (x j)) :
    finrank ℂ (slim D U) + finrank F U * M < finrank F U * dim D := by
  let f : J → U →ₗ[F] F := fun i => (LinearMap.proj i).comp U.subtype
  obtain ⟨s,p⟩ := pivots f (by
    intro x h
    exact Subtype.ext (funext fun i => h i (mem_univ _)))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.card by rw [p.size];exact ne)
  obtain ⟨x,hx,h⟩ := p.unit i hi
  have nz : x.val ≠ 0 := by
    intro e
    exact one_ne_zero (hx.symm.trans (congrFun e i))
  obtain ⟨j,big⟩ := avoid x.val x.property nz
  let T : slim D U →ₗ[ℂ] (s.erase i → win D) :=
    LinearMap.pi (fun k => (LinearMap.proj k.val).comp (slim D U).subtype)
  have r := LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=↥(slim D U)) (V₂:=(s.erase i → win D)) T
  have a : finrank ℂ T.range ≤ (s.card-1)*dim D := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,card_erase_of_mem hi,smul_eq_mul]
    rfl
  have same (w : T.ker) : (fun k => (w.val.val k:F)) = (w.val.val i:F) • x.val := by
    let y : U := ⟨(fun k => (w.val.val k:F)),slim_iff.mp w.val.property⟩
    have t : y-(w.val.val i:F) • x=0 := by
      apply p.detect
      intro k hk
      rw [map_sub,map_smul,smul_eq_mul]
      by_cases e : k=i
      · subst k
        rw [hx,mul_one]
        exact sub_self _
      rw [h k hk e,mul_zero,sub_zero]
      exact congrArg Subtype.val (congrFun w.property ⟨k,mem_erase.mpr ⟨e,hk⟩⟩)
    exact congrArg Subtype.val (sub_eq_zero.mp t)
  let G : T.ker →ₗ[ℂ] F :=
    (win D).subtype.comp ((LinearMap.proj i).comp ((slim D U).subtype.comp T.ker.subtype))
  have gm (w) : G w ∈ pass D (x.val j) := by
    refine pass_iff.mpr ⟨(w.val.val i).property,?_⟩
    change x.val j*(w.val.val i:F) ∈ win D
    rw [mul_comm]
    have e : (w.val.val j:F) = (w.val.val i:F)*x.val j := congrFun (same w) j
    rw [←e]
    exact (w.val.val j).property
  have gi : Function.Injective (G.codRestrict _ gm) := by
    intro w z e
    have t : (w.val.val i:F)=(z.val.val i:F) := congrArg (fun z : pass D (x.val j) => (z:F)) e
    have u := same w
    rw [t,←same z] at u
    exact Subtype.ext (Subtype.ext (funext (fun k => Subtype.ext (congrFun u k))))
  have c := LinearMap.finrank_le_finrank_of_injective gi
  have m := loss_eq D (x.val j)
  have l := Nat.mul_le_mul_right M ((card_le_univ s).trans le)
  rw [←p.size]
  have d : (s.card-1)*dim D + dim D = s.card*dim D := by
    rw [←Nat.succ_mul,show (s.card-1).succ=s.card by have := card_pos.mpr ⟨i,hi⟩;omega]
  omega

end
end Erdos104.A1


namespace Erdos104.A1
open Finset UnitCircleNetwork Chords Chords.Jets
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

/-- A finite family of fixed scalars for the tangent proof of the
direct-sum transfer. Constants in an arbitrary subfield can move. -/
def Frozen (d : Motion F) (s : Finset F) := ∀ x ∈ s, d.d x=0

def Based (B : Base F) (s : Finset F) := ∀ x ∈ s, B.mem x

def Captured (B : Base F) (s : Finset F) (x : F) :=
  ∃ t : Finset F, Based B t ∧ ∀ d : Motion F, Frozen d s → Frozen d t → d.d x=0

variable {B : Base F} {s t : Finset F} {d : Motion F} {x y : F}

theorem Frozen.union (a : Frozen d s) (b : Frozen d t) : Frozen d (s∪t) :=
  fun z hz => (mem_union.mp hz).elim (a z) (b z)

theorem Frozen.mono (a : Frozen d t) (b : s ⊆ t) : Frozen d s :=
  fun z hz => a z (b hz)

theorem Based.union (a : Based B s) (b : Based B t) : Based B (s∪t) :=
  fun z hz => (mem_union.mp hz).elim (a z) (b z)

theorem captured_of (B : Base F) (s : Finset F) {x : F}
    (h : ∀ d : Motion F, Frozen d s → d.d x=0) : Captured B s x :=
  ⟨∅,fun _ hz => False.elim (notMem_empty _ hz),fun d a _ => h d a⟩

theorem Captured.combine (a : Captured B s x) (b : Captured B s y) {z : F}
    (h : ∀ d : Motion F, d.d x=0 → d.d y=0 → d.d z=0) : Captured B s z := by
  obtain ⟨u,p,f⟩ := a
  obtain ⟨v,q,g⟩ := b
  exact ⟨u∪v,p.union q,fun d r k =>
    h d (f d r (k.mono subset_union_left)) (g d r (k.mono subset_union_right))⟩

def region (B : Base F) (s : Finset F) : Base F where
  mem := Captured B s
  zero := captured_of B s fun d _ => d.zero
  one := captured_of B s fun d _ => d.one
  add a b := Captured.combine a b fun d h g => by rw [d.add,h,g,zero_add]
  sub a b := Captured.combine a b fun d h g => by rw [d.sub,h,g,sub_zero]
  mul a b := Captured.combine a b fun d h g => by rw [d.mul,h,g,zero_mul,mul_zero,zero_add]

theorem fromBase : InBase B (region B s) := by
  intro z h
  exact ⟨{z},fun _ e => (mem_singleton.mp e).symm ▸ h,fun _ _ a => a z (mem_singleton_self _)⟩

theorem fromOld (h : x∈s) : (region B s).mem x :=
  captured_of B s fun _ k => k x h

theorem captured_list {l : List F} (h : ∀ x∈l, (region B s).mem x) :
    ∃ t : Finset F, Based B t ∧
      ∀ d : Motion F, Frozen d s → Frozen d t → ∀ x∈l, d.d x=0 := by
  induction l with
  | nil => exact ⟨∅,by simp [Based],by simp⟩
  | cons x l ih =>
    obtain ⟨t,ht,f⟩ := h x List.mem_cons_self
    obtain ⟨u,hu,g⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    refine ⟨t∪u,ht.union hu,?_⟩
    intro d a b z m
    rcases List.mem_cons.mp m with rfl | m
    · exact f d a (b.mono subset_union_left)
    · exact g d a (b.mono subset_union_right) _ m

theorem capture_dep (ch : Jets.CharZero F) (e : Dep (region B s) 0 x) :
    Captured B s x := by
  obtain ⟨l,h,m,w⟩ := e
  obtain ⟨t,ht,b⟩ := captured_list (B:=B) (s:=s) (l:=l)
    (fun z k => Extension.coeff (h z k))
  refine ⟨t,ht,?_⟩
  intro d a q
  have k : Dep (constants d) 0 x := ⟨l,fun z i => .coeff (b d a q z i),m,w⟩
  exact k.kill ch (fun e => e) d.zero

def restricted (B : Base F) (d : Motion F) (z : F × F) := B.mem z.1 ∧ d.d z.1=z.2

theorem restrictedOk (B : Base F) (d : Motion F) :
    Extension.Within (ambient F) (restricted B d) := by
  refine ⟨⟨⟨B.one,d.one⟩,?_,?_,?_⟩,fun _ => ⟨trivial,trivial⟩⟩
  · intro a b x y h g
    exact ⟨B.sub h.1 g.1,(d.sub a b).trans (congrArg₂ (·-·) h.2 g.2)⟩
  · intro a b x y h g
    exact ⟨B.mul h.1 g.1,(d.mul a b).trans
      (congrArg₂ (·+·) (congrArg (· * b) h.2) (congrArg (a * ·) g.2))⟩
  · intro a x y h g
    exact h.2.symm.trans g.2

theorem extend_killing (B : Base F) (s : Finset F) (ch : Jets.CharZero F) :
    ∃ t : Finset F, Based B t ∧ ∀ d : Motion F, Frozen d t →
      ∃ e : Motion F, Frozen e s ∧ ∀ z, B.mem z → e.d z = d.d z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Based],fun d _ => ⟨d,by simp [Frozen],fun _ _ => rfl⟩⟩
  | insert x s _ ih =>
    obtain ⟨u,g,f⟩ := ih
    by_cases dep : Dep (region B s) 0 x
    · obtain ⟨v,h,q⟩ := capture_dep ch dep
      refine ⟨u∪v,g.union h,?_⟩
      intro d a
      obtain ⟨e,b,r⟩ := f d (a.mono subset_union_left)
      have w := q e b (fun z hz => (r z (h z hz)).trans (a z (mem_union_right _ hz)))
      exact ⟨e,fun z hz => (mem_insert.mp hz).elim (fun eq => eq.symm ▸ w) (b z),r⟩
    refine ⟨u,g,?_⟩
    intro d a
    obtain ⟨e,b,r⟩ := f d a
    let t := restrictedOk (region B s) e
    have fr : ¬Dep t.toValid.domain 0 x :=
      fun h => dep (Extension.monotone (fun z => (Exists.choose_spec z).1) h)
    obtain ⟨G,k,w,n⟩ := t.freeExtension (x:=x) (h:=0) trivial trivial fr
    obtain ⟨p,l⟩ := k.toValid.finish ch
    have eq (z) (hz : (region B s).mem z) : p.d z=e.d z := l z _ (w ⟨hz,rfl⟩)
    refine ⟨p,?_,fun z h => (eq _ (fromBase h)).trans (r z h)⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | v
    · exact l _ _ n
    exact (eq z (fromOld v)).trans (b z v)

end
end Erdos104.A1


namespace Erdos104.A1
open Finset UnitCircleNetwork Chords Chords.Jets
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

open T4.QE

theorem complexBig : Large ℂ := by
  intro P h
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have c : (⋃ n, {x : ℂ | P n x}).Countable := by
    refine Set.countable_iUnion ?_
    intro n
    obtain ⟨_,f,g⟩ := h n
    exact (Set.finite_coe_iff.mp (Finite.of_injective f g)).countable
  by_contra! e
  exact Set.not_countable_univ (c.mono (fun x _ => by
    obtain ⟨n,t⟩ := e x
    exact Set.mem_iUnion.mpr ⟨n,t⟩))

variable [_root_.Algebra ℂ F]

abbrev coeff (F : Type) [Field F] [_root_.Algebra ℂ F] := algebraMap ℂ F

def scalars (F : Type) [Field F] [_root_.Algebra ℂ F] : Base F where
  mem z := ∃ c, coeff F c=z
  zero := ⟨0,map_zero _⟩
  one := ⟨1,map_one _⟩
  add := by rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩;exact ⟨_,map_add _ b c⟩
  sub := by rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩;exact ⟨_,map_sub _ b c⟩
  mul := by rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩;exact ⟨_,map_mul _ b c⟩

theorem scalars_inv : (scalars F).inverses := by
  rintro _ ⟨c,rfl⟩ h
  exact ⟨_,⟨c⁻¹,rfl⟩,by rw [map_inv₀,mul_inv_cancel₀ h]⟩

theorem avoid (s : Finset F) :
    ∃ c : ℂ, ¬Dep (Scalars.span (fun x : s => x.val)) 0 (coeff F c) := by
  let a := fun x : s => x.val
  have g (l : List F) : T4.Atoms.Small
      (fun c : ℂ => Active l ∧ horner (coeff F c) l=0) := by
    obtain ⟨n,f,h⟩ := Scalars.smallZeros l
    refine ⟨n,fun x => f ⟨_,x.property⟩,?_⟩
    intro x y e
    exact Subtype.ext ((coeff F).injective (congrArg Subtype.val (h e)))
  have ex : Exhaust ↥s := ⟨univ.toList,fun _ => by simp⟩
  obtain ⟨x,t⟩ := complexBig.out (Expr.counted ex).lists (fun l => g (l.map (Expr.run a)))
  refine ⟨x,?_⟩
  rintro ⟨l,m,h,w⟩
  have rep : ∃ p : List (Expr ↥s), p.map (Expr.run a)=l := by
    clear h w
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons c l ih =>
      obtain ⟨q,rfl⟩ := ih m.tail
      obtain ⟨p,e⟩ := Extension.coeff (m _ List.mem_cons_self)
      exact ⟨p::q,by rw [List.map_cons];exact congrArg (· :: q.map (Expr.run a)) e⟩
  obtain ⟨p,rfl⟩ := rep
  exact t p ⟨h,w⟩

theorem vary (s : Finset F) :
    ∃ z : ℂ, ∃ d : Motion F, Frozen d s ∧ d.preserves (scalars F) ∧ d.d (coeff F z)=1 := by
  let : _root_.CharZero F := charZero_of_injective_algebraMap (coeff F).injective
  have ch : Jets.CharZero F := Jets.charZero
  obtain ⟨t,b,q⟩ := extend_killing (scalars F) s ch
  let a := fun x : t => x.val
  have inc : InBase (Scalars.span a) (scalars F) := by
    rintro _ ⟨p,rfl⟩
    induction p with
    | zero => exact (scalars F).zero
    | one => exact (scalars F).one
    | var i => exact b _ i.property
    | add _ _ h g => exact (scalars F).add h g
    | sub _ _ h g => exact (scalars F).sub h g
    | mul _ _ h g => exact (scalars F).mul h g
  obtain ⟨z,h⟩ := avoid t
  obtain ⟨G,r,g,u⟩ := Extension.start inc ⟨z,rfl⟩ h
  obtain ⟨J,m,v,l⟩ := r.total ch scalars_inv
  obtain ⟨d,k⟩ := m.toValid.finish ch
  have f : Frozen d t := by
    intro x hx
    exact k _ _ (v (g ⟨⟨.var ⟨x,hx⟩,rfl⟩,rfl⟩))
  obtain ⟨e,c,w⟩ := q d f
  refine ⟨z,e,c,?_,(w _ ⟨z,rfl⟩).trans (k _ _ (v u))⟩
  intro x hx
  obtain ⟨y,g⟩ := l _ hx
  rw [w x hx,k _ _ g]
  exact (m.inside g).2

end
end Erdos104.A1


namespace Erdos104.A1
open Finset UnitCircleNetwork Chords Chords.Jets
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

variable [Algebra ℂ F]

def augment (d e : Motion F) (c : F) : Motion F where
  d x := d.d x + c*e.d x
  one := by rw [d.one,e.one,mul_zero,zero_add]
  sub x y := by rw [d.sub,e.sub];ring
  mul x y := by rw [d.mul,e.mul];ring

variable {I : Type}

theorem vary_finite (s : Finset F) (l : Finset I) :
    ∃ y : I → ℂ, ∀ z : I → ℂ, ∃ d : Motion F,
      Frozen d s ∧ d.preserves (scalars F) ∧ ∀ i∈l, d.d (coeff F (y i)) = coeff F (z i) := by
  induction l using Finset.induction_on with
  | empty =>
    obtain ⟨_,d,m,n,_⟩ := vary s
    exact ⟨fun _ => 0,fun _ => ⟨d,m,n,by simp⟩⟩
  | insert i l hi ih =>
    obtain ⟨y,b⟩ := ih
    obtain ⟨x,e,ef,ep,ed⟩ := vary (s∪l.image (fun j => coeff F (y j)))
    refine ⟨Function.update y i x,?_⟩
    intro z
    obtain ⟨d,df,dp,dd⟩ := b z
    let c := coeff F (z i) - d.d (coeff F x)
    have m : (scalars F).mem c := (scalars F).sub ⟨_,rfl⟩ (dp ⟨_,rfl⟩)
    refine ⟨augment d e c,?_,?_,?_⟩
    · intro a h
      simp only [augment,df a h,ef a (mem_union_left _ h),mul_zero,zero_add]
    · intro a h
      exact (scalars F).add (dp h) ((scalars F).mul m (ep h))
    intro j hj'
    rcases mem_insert.mp hj' with rfl|hj
    · simp only [Function.update_self,augment,ed,mul_one,c]
      ring
    have ne : j≠i := by rintro rfl;exact hi hj
    have k := ef _ (mem_union_right s (mem_image_of_mem (fun k => coeff F (y k)) hj))
    simp only [Function.update_of_ne ne,augment,k,mul_zero,add_zero,dd j hj]

theorem vary_all (s : Finset F) (I : Type) [Fintype I] :
    ∃ y : I → ℂ, ∀ z : I → ℂ, ∃ d : Motion F,
      Frozen d s ∧ d.preserves (scalars F) ∧ ∀ i, d.d (coeff F (y i)) = coeff F (z i) := by
  simpa only [mem_univ,forall_true_left] using vary_finite s (univ : Finset I)

end
end Erdos104.A1

#print axioms Erdos104.A1.slim_rank
#print axioms Erdos104.A1.vary_all
