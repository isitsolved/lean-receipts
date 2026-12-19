import A2Lift104
import Fixed104
import CommonDirections104
import A0Standard104

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable {L:Type} [Field L] {f:Duo α F} {g:Duo E F}

def transfer (w:F→L) (f:Duo α F) : Duo α L :=
    fun t i j => mapVec w (f t i j)

theorem passes.map {p q:ℕ→F×F} (v:passes k p q) (w:F→+*L) :
    passes k (mapVec w ∘ p) (mapVec w ∘ q) := by
  intro i hi
  have u := congrArg w (v i hi)
  simp only [map_sum,map_mul,map_sub,apply_ite (⇑w),map_one,map_zero] at u
  exact u

theorem Raw.map (q:Raw V A s P C f g k) (w:F→+*L) :
    Raw V A s (mapVec w ∘ P) (mapVec w ∘ C) (transfer w f) (transfer w g) k := by
  refine ⟨fun t i hi => congrArg (mapVec w) (q.vert t i hi),
    fun t e he => congrArg (mapVec w) (q.edge t e he),
    fun t e he i hi => (q.conv t e he i hi).map w,?_⟩
  intro e he
  obtain ⟨i,hi,j,hj,b,hb,d,hd,ne⟩ := q.full e he
  refine ⟨i,hi,j,hj,b,hb,d,hd,?_⟩
  have nz := w.injective.ne ne
  simp only [change,map_mul,map_add,map_sub] at nz
  exact nz

theorem physical_map (a:Physical A s V P C) (w:F→+*L) :
    Physical A s V (mapVec w ∘ P) (mapVec w ∘ C) := by
  have nx : Function.Injective (mapVec w) :=
    fun _ _ h => Prod.ext (w.injective (congrArg Prod.fst h)) (w.injective (congrArg Prod.snd h))
  refine ⟨fun _ u _ v h => a.vertices u v (nx h),fun _ u _ v h => a.centers u v (nx h),?_⟩
  intro e he i hi
  have t := congrArg w (a.hit e he i hi)
  simp only [map_mul,map_sub,map_one] at t
  exact t

variable [Algebra RF F] [FiniteDimensional RF F] [Algebra RF L] [FiniteDimensional RF L]

theorem Chassis.map (a:Chassis A s V P C B) (w:F→+*L)
    (small:∀x:F,height x≤B → height (w x)≤h) :
    Chassis A s V (mapVec w ∘ P) (mapVec w ∘ C) h := by
  refine ⟨physical_map a.phys w,?_,fun i hi =>
    ⟨small _ (a.points _ hi).1,small _ (a.points i hi).2⟩,
    fun e he => ⟨small _ (a.centers _ he).1,small _ (a.centers e he).2⟩⟩
  intro e he i hi j hj ne
  have r := w.injective.ne (a.good e he i hi j hj ne)
  simp only [chord,map_mul,map_sub,map_ofNat] at r
  exact r

end
end Erdos104.A2

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]
    {K:IntermediateField RF AC} [FiniteDimensional RF K]

theorem scaled (w:F→ₐ[RF]K) :
    ∃ a b:ℕ,0<a ∧ 0<b ∧ ∀x:F,a*height (w x)=b*height x := by
  let : Algebra F K := w.toRingHom.toAlgebra
  have : IsScalarTower RF F K := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => (w.commutes x).symm))
  obtain ⟨b,pos,z⟩ := CapAuxScale101.scale_exists F K
  exact ⟨CapAuxScale101.fac F,b,Nat.factorial_pos _,pos,z⟩

theorem Lifted.pull {a b:ℕ} (w:F→ₐ[RF]K)
    (pa:0<a) (pb:0<b) (sc:∀x:F,a*height (w x)=b*height x)
    (v:Lifted V A s (mapVec w ∘ P) (mapVec w ∘ C) k (h*(b*B/a))) :
    Lifted V A s P C k (h*B) := by
  obtain ⟨L,inst,t,c,d,f,g,pc,pd,z,q,e,i⟩ := v
  refine ⟨L,inst,t.comp w,a*c,d*b,f,g,Nat.mul_pos pa pc,Nat.mul_pos pd pb,?_,q,?_,?_⟩
  · intro x
    rw [AlgHom.comp_apply,mul_assoc,z,mul_left_comm,sc,←mul_assoc]
  all_goals
    have r : a*(d*(h*(b*B/a))) ≤ d*b*(h*B) := by
      calc
        _ = d*h*(a*(b*B/a)) := by ring
        _ ≤ d*h*(b*B) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ = _ := by ring
    intro t i₀ hi j hj
    simp only [mul_assoc a c]
    first
    | exact ⟨(Nat.mul_le_mul_left _ (e t i₀ hi j hj).1).trans r,
        (Nat.mul_le_mul_left _ (e t i₀ hi j hj).2).trans r⟩
    | exact ⟨(Nat.mul_le_mul_left _ (i t i₀ hi j hj).1).trans r,
        (Nat.mul_le_mul_left _ (i t i₀ hi j hj).2).trans r⟩

end
end Erdos104.A2

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

set_option maxHeartbeats 1600000 in
theorem jet_lift (D k:ℕ) (pos:0<k) :
    ∃ H:ℕ,∀ {F α E:Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
      [DecidableEq α] {V:Finset α} {A:Finset E} {s:E→Finset α}
      {P:α→F×F} {C:E→F×F} {f:Duo α F} {g:Duo E F} {B:ℕ},
      Data V A s D → (∀ e∈A,(s e).card=3) →
      Chassis A s V P C B → Raw V A s P C f g (k+1) →
      ∀ z:F,0<height z → height z≤B → Lifted V A s P C (k+1) (H*B) := by
  obtain ⟨n,r,t⟩ := Erdos104.A2.scale D k
  obtain ⟨m,spec⟩ := Erdos104.FlexSpec.specialize (Fin 2×Fin n) (n+1+k+4)
  refine ⟨CapAuxLink101.rate m (r+1) (n+1),?_⟩
  intro F α E _ _ _ _ V A s P C f g B data tri chassis q z hz bz
  let v : F→ₐ[RF]AC := IsAlgClosed.lift
  let K := v.fieldRange
  let w : F→ₐ[RF]K := v.equivFieldRange.toAlgHom
  have : FiniteDimensional RF K := FiniteDimensional.of_injective
    v.equivFieldRange.symm.toLinearEquiv.toLinearMap v.equivFieldRange.symm.injective
  obtain ⟨a,b,pa,pb,sc⟩ := scaled w
  have cap (x:F) (h:height x≤B) : height (w x)≤b*B/a := by
    apply (Nat.le_div_iff_mul_le pa).mpr
    rw [mul_comm,sc]
    exact Nat.mul_le_mul_left _ h
  have nz : 0<height (w z) := pos_of_mul_pos_right ((sc z).symm ▸
    (Nat.mul_pos pb hz) : 0<a*height (w z)) (Nat.zero_le _)
  apply Lifted.pull w pa pb sc
  exact (q.map w.toRingHom).up pos t data tri (chassis.map w.toRingHom cap)
    (w z) nz (cap z bz) (spec K)

end
end Erdos104.A2

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

def swap (s:ℂ≃+*ℂ) := Option.map s

structure Over (f:RF≃+*RF) (s:ℂ≃+*ℂ) : Prop where
  fixed : f RatFunc.X=RatFunc.X
  base : ∀ x:ℂ,f (RatFunc.C x)=RatFunc.C (s x)

theorem Over.moves {f:RF≃+*RF} {s:ℂ≃+*ℂ} (h:Over f s) (p:Option ℂ) (x:RF) :
    rational ℂ (swap s p) (f x)=rational ℂ p x := by
  have a (v:Polynomial ℂ) :
      rational ℂ (swap s p) (f (algebraMap (Polynomial ℂ) RF v)) =
      rational ℂ p (algebraMap (Polynomial ℂ) RF v) := by
    by_cases nz : algebraMap (Polynomial ℂ) RF v=0
    · rw [nz,map_zero,map_zero,map_zero]
    refine poly_induct (algebraMap (Polynomial ℂ) RF)
      (fun u => rational ℂ (swap s p) (f u)=rational ℂ p u) ?_ ?_ ?_ _ nz
    · intro c hc
      rw [RatFunc.algebraMap_C,h.base,rational_const hc,
        rational_const ((map_ne_zero_iff _ s.injective).mpr hc)]
    · intro b _
      rw [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_sub,h.base,h.fixed]
      cases p with
      | none => exact (rational_linear_inf _).trans (rational_linear_inf _).symm
      | some j =>
        change rational ℂ (some (s j)) _=_
        by_cases eq:j=b
        · subst j;rw [rational_linear_same,rational_linear_same]
        rw [rational_linear_other (s.injective.ne eq),rational_linear_other eq]
    intro x y a b _ _
    rw [map_mul,map_mul,map_mul,a,b]
  induction x using RatFunc.induction_on with
  | f v w _ => rw [map_div₀,map_div₀,map_div₀,a,a]

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

open Filter

theorem constants (p:Option ℂ) (σ:K→ₐ[RF]AC) (n m:ℕ) (ne:n≠m) :
    tower (rational ℂ) AC K (p,σ) ((n:K)-m)=1 := by
  rw [←map_natCast (algebraMap RF K) n,←map_natCast (algebraMap RF K) m,←map_sub,
    tower_base,←map_natCast (RatFunc.C:ℂ→+*RF) n,←map_natCast (RatFunc.C:ℂ→+*RF) m,
    ←map_sub,rational_const (sub_ne_zero.mpr (by exact_mod_cast ne)),one_pow]

omit [Algebra RF K] [FiniteDimensional RF K] in
theorem generic (v:Valuation K ℤᵐ⁰) (x:K) (c:∀ n m:ℕ,n≠m→v ((n:K)-m)=1) :
    ∀ᶠ n:ℕ in cofinite, x-n≠0 ∧ (debt (place v) x:ℤ)= -(place v).ord (x-n) := by
  have e : ∀ᶠ n:ℕ in cofinite,1≤v (x-n) := by
    have h : {n:ℕ | ¬1≤v (x-n)}.Subsingleton := by
      intro n hn m hm
      by_contra neq
      have G := v.map_sub_lt (lt_of_not_ge (show ¬1≤v (x-m) from hm))
        (lt_of_not_ge (show ¬1≤v (x-n) from hn))
      rw [sub_sub_sub_cancel_left,c n m neq] at G
      exact lt_irrefl _ G
    exact h.finite
  filter_upwards [e] with n hn
  have r : v n ≤ 1 := by
    by_cases he:n=0
    · simp [he]
    simpa using (c n 0 he).le
  have nz : x-n≠0 := v.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hn))
  refine ⟨nz,?_⟩
  rw [ord_place,neg_neg]
  rcases le_or_gt (v x) 1 with small|large
  · rw [le_antisymm (v.map_sub_le small r) hn,log_one]
    by_cases a:x=0
    · simp [a,debt]
    have h := (log_le_log (v.ne_zero_iff.mpr a) one_ne_zero).mpr small
    rw [log_one] at h
    simp [debt,a,pole,ord_place,Int.toNat_eq_zero.mpr h]
  have a := v.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans large))
  have h := (log_le_log one_ne_zero (v.ne_zero_iff.mpr a)).mpr large.le
  rw [log_one] at h
  rw [v.map_sub_eq_of_lt_left (r.trans_lt large)]
  simp [debt,a,pole,ord_place,Int.toNat_of_nonneg h]

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

open Filter
theorem norm_price (x:K) (p:Option ℂ) :
    ∀ᶠ n:ℕ in cofinite, (∑ σ:K→ₐ[RF]AC,(D K x p σ:ℤ)) =
      -(fac K:ℤ)*(place (rational ℂ p)).ord (Algebra.norm RF (x-n)) := by
  let w := rational ℂ
  let v := tower w AC K
  have a : ∀ᶠ n:ℕ in cofinite, ∀ σ:K→ₐ[RF]AC,x-n≠0 ∧
      (D K x p σ:ℤ)= -(place (v (p,σ))).ord (x-n) :=
    eventually_all.mpr fun σ => generic _ _ (constants p σ)
  filter_upwards [a] with n h
  rw [sum_congr rfl (fun i _=> (h i).2),sum_neg_distrib,neg_mul]
  exact congrArg Neg.neg (pull_sum (w p) (prolongRing w AC p).valuation
    (h IsAlgClosed.lift).1)

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

variable {f:RF≃+*RF} {s:ℂ≃+*ℂ}

theorem Over.fiber (h:Over f s) (w:K≃+*L)
    (compatibility:∀x:RF,algebraMap RF L (f x) = w (algebraMap RF K x))
    (x:K) (p:Option ℂ) :
    fac L * (∑ σ:K→ₐ[RF]AC,D K x p σ) =
    fac K * (∑ σ:L→ₐ[RF]AC,D L (w x) (swap s p) σ) := by
  obtain ⟨n,a,b⟩ := ((norm_price x p).and (norm_price (w x) (swap s p))).exists
  have g := Algebra.norm_eq_of_equiv_equiv f w (RingHom.ext compatibility) (x-n)
  have eq : f (Algebra.norm RF (x-n)) = Algebra.norm RF (w x-n) := by
    rw [g,f.apply_symm_apply,map_sub,map_natCast]
  rw [←eq,ord_place,h.moves] at b
  rw [ord_place] at a
  apply Int.ofNat_inj.mp
  push_cast
  rw [a,b]
  ring

def perm (s:ℂ≃+*ℂ) : Option ℂ ≃ Option ℂ where
  toFun := swap s
  invFun := swap s.symm
  left_inv p := by cases p <;> simp [swap]
  right_inv p := by cases p <;> simp [swap]

theorem Over.scale (h:Over f s) (w:K≃+*L)
    (compatibility:∀x:RF,algebraMap RF L (f x) = w (algebraMap RF K x))
    (x:K) :
    fac L * sizeH (ffDiv K) x = fac K * sizeH (ffDiv L) (w x) := by
  let u := CapAuxScale101.base K x ∪ (CapAuxScale101.base L (w x)).map (perm s).symm.toEmbedding
  have incl : CapAuxScale101.base L (w x) ⊆ u.map (perm s).toEmbedding := by
    intro p hp
    refine mem_map.mpr ⟨(perm s).symm p,mem_union_right _
      (mem_map.mpr ⟨p,hp,rfl⟩),(perm s).apply_symm_apply p⟩
  rw [local_sum (s:=u) _ subset_union_left,local_sum _ incl,sum_map,
    Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl (fun p _ => h.fiber w compatibility x p)

theorem Over.height (h:Over f s) (w:K≃+*K)
    (compatibility:∀x:RF,algebraMap RF K (f x) = w (algebraMap RF K x))
    (x:K) :
    sizeH (ffDiv K) (w x) = sizeH (ffDiv K) x :=
  (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (h.scale w compatibility x)).symm

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

section
variable {B:Type} [Field B] [Algebra RF B]
def between (T:Subfield B) (h:∀r:RF,algebraMap RF B r∈T) : IntermediateField RF B where
  carrier := T
  mul_mem' := T.mul_mem
  add_mem' := T.add_mem
  one_mem' := T.one_mem
  zero_mem' := T.zero_mem
  algebraMap_mem' := h
  inv_mem' _ := T.inv_mem

variable (ψ:K→+*B) (σ:RF≃+*RF)
    (semi:∀r:RF,ψ (algebraMap RF K r)=algebraMap RF B (σ r))

def part (semi:∀r:RF,ψ (algebraMap RF K r)=algebraMap RF B (σ r)) :
    IntermediateField RF B :=
  between ψ.fieldRange fun r => ⟨algebraMap RF K (σ.symm r),by rw [semi,σ.apply_symm_apply]⟩

theorem compact (semi:∀r:RF,ψ (algebraMap RF K r)=algebraMap RF B (σ r)) :
    FiniteDimensional RF (part ψ σ semi) := by
  let t : K →ₛₗ[σ.toRingHom] (part ψ σ semi) := {
    toFun := fun x => ⟨ψ x,⟨x,rfl⟩⟩
    map_add' := fun x y => Subtype.ext (map_add ψ x y)
    map_smul' := by
      intro a x
      simp only [Algebra.smul_def]
      apply Subtype.ext
      change ψ (algebraMap RF K a*x) = algebraMap RF B (σ a)*ψ x
      rw [map_mul,semi] }
  apply Module.Finite.of_surjective t
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩
end

section
variable [Algebra RF ℂ] {σ:RF≃+*RF}

theorem stable_sup (d:∀r:RF,star (algebraMap RF ℂ r)=algebraMap RF ℂ (σ r))
    (p q:IntermediateField RF ℂ)
    (l:∀x:ℂ,x∈p → star x∈q) (r:∀x:ℂ,x∈q → star x∈p) :
    ∀x:ℂ,x∈(p⊔q) → star x∈(p⊔q) := by
  let W := p⊔q
  let T := W.toSubfield.comap (starRingEnd ℂ)
  have w (u:RF) : algebraMap RF ℂ u∈T := by
    change star (algebraMap RF ℂ u)∈W
    rw [d]
    exact W.algebraMap_mem _
  have h : W≤between T w := by
    apply sup_le
    · intro x hx
      exact (show q≤W from le_sup_right) (l _ hx)
    intro x hx
    exact (show p≤W from le_sup_left) (r _ hx)
  exact fun _ t=>h t
end

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

variable {σ:RF≃+*RF} {s:ℂ≃+*ℂ}
theorem paired [Algebra RF ℂ] (h:Over σ s)
    (d:∀r:RF,star (algebraMap RF ℂ r)=algebraMap RF ℂ (σ r))
    (ψ:K→ₐ[RF]ℂ) :
    ∃ (L:Type) (_:Field L) (_:Algebra RF L) (_:FiniteDimensional RF L)
      (g:K→ₐ[RF]L) (τ:L≃+*L) (e:L→+*ℂ),
      (∀x:K,e (g x)=ψ x) ∧ (∀x:L,e (τ x)=star (e x)) ∧
      (∀x:L,τ (τ x)=x) ∧ (∀x:L,sizeH (ffDiv L) (τ x)=sizeH (ffDiv L) x) := by
  let p := ψ.fieldRange
  let φ := (starRingEnd ℂ).comp ψ.toRingHom
  have r (u:RF) : φ (algebraMap RF K u)=algebraMap RF ℂ (σ u) := by
    change star (ψ (algebraMap RF K u))=_
    rw [ψ.commutes,d]
  let q := part φ σ r
  have : FiniteDimensional RF q := compact φ σ r
  have : FiniteDimensional RF p :=
    FiniteDimensional.of_injective ψ.equivFieldRange.symm.toLinearEquiv.toLinearMap
      ψ.equivFieldRange.symm.injective
  let W := p⊔q
  have m : ∀x:ℂ,x∈W→star x∈W := by
    refine stable_sup d p q ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    rintro _ ⟨x,rfl⟩
    change star (star (ψ x))∈p
    rw [star_star]
    exact ⟨x,rfl⟩
  let τ : W ≃+* W := {
    toFun := fun x=>⟨star x.val,m _ x.property⟩
    invFun := fun x=>⟨star x.val,m _ x.property⟩
    left_inv := fun x=>Subtype.ext (star_star x.val)
    right_inv := fun x=>Subtype.ext (star_star x.val)
    map_add' := fun x y=>Subtype.ext (star_add x.val y.val)
    map_mul' := fun x y=>Subtype.ext (map_mul (starRingEnd ℂ) x.val y.val) }
  let g := (IntermediateField.inclusion (show p≤W from le_sup_left)).comp
    ψ.equivFieldRange.toAlgHom
  refine ⟨↥W,inferInstance,inferInstance,IntermediateField.finiteDimensional_sup p q,
    g,τ,W.val.toRingHom,fun _=>rfl,fun _=>rfl,fun x=>Subtype.ext (star_star x.val),?_⟩
  exact h.height τ (fun u=>Subtype.ext (d u).symm)

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

omit [FiniteDimensional RF K] in
theorem lift_special [Algebra RF ℂ] (v:K→ₐ[RF]ℂ) (w:K→ₐ[RF]L) :
    ∃ ψ:L→ₐ[RF]ℂ,∀x:K,ψ (w x)=v x := by
  let : Algebra K L := w.toRingHom.toAlgebra
  let : Algebra K ℂ := v.toRingHom.toAlgebra
  have : IsScalarTower RF K L := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => (w.commutes x).symm))
  have : IsScalarTower RF K ℂ := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => (v.commutes x).symm))
  have : FiniteDimensional K L := FiniteDimensional.right RF K L
  let g : L→ₐ[K]ℂ := IsAlgClosed.lift
  exact ⟨g.restrictScalars RF,fun x=>g.commutes x⟩

theorem scales (w:K→ₐ[RF]L) :
    ∃ a b:ℕ,0<a ∧ 0<b ∧ ∀x:K,a*sizeH (ffDiv L) (w x)=b*sizeH (ffDiv K) x := by
  let : Algebra K L := w.toRingHom.toAlgebra
  have : IsScalarTower RF K L := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext (fun x => (w.commutes x).symm))
  obtain ⟨b,pos,z⟩ := CapAuxScale101.scale_exists K L
  exact ⟨CapAuxScale101.fac K,b,Nat.factorial_pos _,pos,z⟩

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101 CapAuxScale101 CapVal101 Finset Module WithZero
open scoped Classical
noncomputable section
variable {K L:Type} [Field K] [Field L] [Algebra RF K] [Algebra RF L]
  [FiniteDimensional RF K] [FiniteDimensional RF L]

structure Eligible (v:K→+*ℂ) : Prop where
  witness : ∃ (σ:RF≃+*RF) (s:ℂ≃+*ℂ),Over σ s ∧
    ∀r:RF,star (v (algebraMap RF K r)) = v (algebraMap RF K (σ r))

omit [FiniteDimensional RF K] in
theorem Eligible.grow (v:K→+*ℂ) (h:Eligible v) (w:K→ₐ[RF]L) :
    ∃ (Z:Type) (_:Field Z) (_:Algebra RF Z) (_:FiniteDimensional RF Z)
      (g:L→ₐ[RF]Z) (τ:Z≃+*Z) (e:Z→+*ℂ),
      (∀x:K,e (g (w x))=v x) ∧ (∀x:Z,e (τ x)=star (e x)) ∧
      (∀x:Z,τ (τ x)=x) ∧ (∀x:Z,sizeH (ffDiv Z) (τ x)=sizeH (ffDiv Z) x) := by
  let : Algebra RF ℂ := (v.comp (algebraMap RF K)).toAlgebra
  let p : K→ₐ[RF]ℂ := { v with commutes' := fun _=>rfl }
  obtain ⟨ψ,same⟩ := lift_special p w
  obtain ⟨σ,s,z,d⟩ := h.witness
  obtain ⟨Z,r,a,u,g,t,e,f,m⟩ := paired z d ψ
  exact ⟨Z,r,a,u,g,t,e,fun x=>(f _).trans (same x),m⟩

end
end Erdos104.Reflection

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable [Algebra RF F] [FiniteDimensional RF F]
    {L:Type} [Field L] [Algebra RF L] [FiniteDimensional RF L]
    {f:Duo α F} {a b c d:ℕ}

theorem Rate.grow (z:Rate V f k a b) (w:F→ₐ[RF]L)
    (sc:∀x:F,c*height (w x)=d*height x) :
    Rate V (transfer w f) k (a*c) (d*b) := by
  intro t i hi m hm
  have step (x:F) (q:a*height x≤b) : a*c*height (w x)≤d*b := by
    rw [mul_assoc,sc,mul_left_comm]
    exact Nat.mul_le_mul_left _ q
  exact ⟨step _ (z t i hi m hm).1,step _ (z t i hi m hm).2⟩

structure Delivery (V:Finset α) (A:Finset E) (s:E→Finset α) (P:α→F×F) (C:E→F×F)
    (v:F→+*ℂ) (k M:ℕ) where
  L : Type
  [field : Field L]
  [alg : Algebra RF L]
  [dim : FiniteDimensional RF L]
  w : F→ₐ[RF]L
  a : ℕ
  b : ℕ
  pa : 0<a
  pb : 0<b
  sc : ∀x:F,a*height (w x)=b*height x
  τ : L≃+*L
  ev : L→+*ℂ
  same : ∀x:F,ev (w x)=v x
  conjugate : ∀x:L,ev (τ x)=Star.star (ev x)
  flip : ∀x:L,τ (τ x)=x
  fees : ∀x:L,height (τ x)=height x
  vert : Duo α L
  edge : Duo E L
  raw : Raw V A s (mapVec w ∘ P) (mapVec w ∘ C) vert edge k
  low : Rate V vert k a (b*M)
  center : Rate A edge k a (b*M)

attribute [instance] Delivery.field Delivery.alg Delivery.dim

theorem Lifted.deliver {v:F→+*ℂ} (h:Lifted V A s P C k B) (r:Reflection.Eligible v) :
    Nonempty (Delivery V A s P C v k B) := by
  obtain ⟨K,inst,g,a,b,f,t,pa,pb,sc,q,vf,vt⟩ := h
  obtain ⟨W,fw,aw,dw,w,τ,e,same,m,flip,z⟩ := r.grow v g
  obtain ⟨c,d,pc,pd,sc'⟩ := Reflection.scales w
  refine ⟨⟨W,w.comp g,a*c,d*b,Nat.mul_pos pa pc,Nat.mul_pos pd pb,?_,τ,e,same,m,flip,z,
    transfer w f,transfer w t,q.map w.toRingHom,?_,?_⟩⟩
  · intro x
    rw [AlgHom.comp_apply,mul_assoc,sc',mul_left_comm,sc,←mul_assoc]
  · rw [mul_assoc d b B]
    exact vf.grow w sc'
  rw [mul_assoc d b B]
  exact vt.grow w sc'

end
end Erdos104.A2

namespace Erdos104.A2
open Finset A0 A1 CapScaleVal101 CapVal101
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {α E : Type} {V : Finset α} {A : Finset E}
    {s : E→Finset α} {P : α→F×F} {C : E→F×F} {D B h k : ℕ}

variable {a:F} {o:F×F} {f:Duo α F} {g:Duo E F}

theorem passes.place {p q:ℕ→F×F} (h:passes k p q) (na:a≠0) (o:F×F) :
    passes k (placeAt a o ∘ p) (placeAt a o ∘ q) := by
  intro i hi
  rw [←h i hi]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,placeAt,turn,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  rw [←sub_div,←sub_mul]
  field_simp

theorem change_place {p q:ℕ→F×F} (na:a≠0) (o:F×F) :
    change (placeAt a o ∘ p) (placeAt a o ∘ q)=change p q := by
  simp only [change,Function.comp_apply,placeAt,turn,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  simp only [←sub_div,←sub_mul]
  field_simp

theorem Raw.place (h:Raw V A s P C f g k) (na:a≠0) (o:F×F) :
    Raw V A s (placeAt a o ∘ P) (placeAt a o ∘ C)
      (fun t i => placeAt a o ∘ f t i) (fun t e => placeAt a o ∘ g t e) k := by
  refine ⟨fun t i hi => congrArg (placeAt a o) (h.vert t i hi),
    fun t e he => congrArg (placeAt a o) (h.edge t e he),
    fun t e he i hi => (h.conv t e he i hi).place na o,?_⟩
  intro e he
  obtain ⟨i,hi,j,hj,b,hb,d,hd,ne⟩ := h.full e he
  refine ⟨i,hi,j,hj,b,hb,d,hd,?_⟩
  simpa only [change_place na o] using ne

def RealAt (v:F→+*ℂ) (x:F×F) := v x.2=Star.star (v x.1)

theorem RealAt.place {v:F→+*ℂ} {p c x:F×F} (vo:RealAt v o) (vp:RealAt v p)
    (vc:RealAt v c) (vx:RealAt v x) (hit:unit p c) :
    RealAt v (placeAt (p.1-c.1) o x) := by
  have r : (p.2-c.2)⁻¹=p.1-c.1 := (eq_inv_of_mul_eq_one_left hit).symm
  simp only [RealAt,placeAt,turn,Prod.fst_sub,Prod.snd_sub,map_mul,map_sub,map_div₀,
    star_sub,star_div₀] at *
  rw [←vo,←vx,←vp,←vc,div_eq_mul_inv,div_eq_mul_inv,←map_sub v p.2 c.2,←map_inv₀,r,map_sub]

end
end Erdos104.A2

namespace Erdos104.Reflection
open CapScaleVal101
open scoped Classical
noncomputable section

structure Core (t : ℂ) where
  s : Set ℂ
  real : ∀x∈s, Star.star x=x
  trans : Transcendental (IntermediateField.adjoin ℚ s) t
  fills : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (insert t s)) ℂ

theorem core {t:ℂ} (h:Transcendental ℚ t) (r:Star.star t=t) : Nonempty (Core t) := by
  let x : ℝ:=t.re
  have e : algebraMap ℝ ℂ x=t := by
    have i:=congrArg Complex.im r
    change -t.im=t.im at i
    apply Complex.ext
    · exact Complex.ofReal_re _
    · change ((x:ℂ).im)=_
      rw [Complex.ofReal_im]
      linarith
  have u : Transcendental ℚ x := by
    intro z
    apply h
    rw [←e]
    exact z.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have a : AlgebraicIndepOn ℚ id {x} := by
    rw [AlgebraicIndepOn,algebraicIndependent_unique_type_iff]
    simpa using u
  obtain ⟨S,s,b⟩ := exists_isTranscendenceBasis_superset a
  let T : S→ℂ := fun i=>algebraMap ℝ ℂ i.val
  let I : S := ⟨x,s rfl⟩
  have b' : IsTranscendenceBasis ℚ T := b.algebraMap_comp (A:=ℂ)
  let Y : Set S := {I}ᶜ
  have eq : insert t (T '' Y) = Set.range T := by
    rw [←e]
    change insert (T I) _ = _
    exact Set.insert_image_compl_eq_range T I
  refine ⟨⟨T '' Y,?_,?_,?_⟩⟩
  · rintro _ ⟨i,_,rfl⟩
    change Star.star (i.val:ℂ)=_
    exact Complex.conj_ofReal i.val
  · rw [IntermediateField.transcendental_adjoin_iff,←e]
    exact b'.1.transcendental_adjoin (i:=I) (s:=Y) (by simp [Y])
  rw [eq]
  exact b'.isAlgebraic_field

variable {t:ℂ}
def Core.K (c:Core t) := IntermediateField.adjoin ℚ c.s
def Core.L (c:Core t) := algebraicClosure c.K ℂ

theorem Core.fixed (c:Core t) (x:c.K) : Star.star (x:ℂ)=x := by
  exact IntermediateField.adjoin_induction ℚ (p:=fun x _=>Star.star x=x)
    c.real (by simp) (fun _ _ _ _ h k=>by rw [star_add,h,k])
    (fun _ _ h=>by rw [star_inv₀,h]) (fun _ _ _ _ h k=>by rw [star_mul,h,k,mul_comm]) x.property

theorem Core.stable (c:Core t) (x:c.L) : Star.star (x:ℂ)∈c.L := by
  let g:ℂ→ₐ[c.K]ℂ := { (starRingEnd ℂ) with commutes' := c.fixed }
  exact (map_mem_algebraicClosure_iff g).mpr x.property

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101
open scoped Classical
noncomputable section

variable {t:ℂ}

theorem Core.algebraic (c:Core t) (F:Type) [Field F] [Algebra F ℂ]
    (x:∃u:F, algebraMap F ℂ u=t) (y:∀z∈c.s, ∃u:F,algebraMap F ℂ u=z) :
    Algebra.IsAlgebraic F ℂ := by
  let A := IntermediateField.adjoin ℚ (insert t c.s)
  have h : ∀z∈A,∃u:F,algebraMap F ℂ u=z := by
    intro z hz
    refine IntermediateField.adjoin_induction ℚ
      (p:=fun z _ => ∃u:F,algebraMap F ℂ u=z) ?_ ?_ ?_ ?_ ?_ hz
    · intro z hz
      rcases hz with rfl|g
      · exact x
      exact y z g
    · intro q
      exact ⟨q,by simp⟩
    · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,map_add _ _ _⟩
    · rintro _ _ ⟨a,rfl⟩;exact ⟨a⁻¹,map_inv₀ _ _⟩
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨a*b,map_mul _ _ _⟩
  choose f m using fun z:A=>h _ z.property
  have q:= (algebraMap F ℂ).injective
  let j:A→+*F:= {
    toFun:=f
    map_zero':=q (by rw [m,map_zero];rfl)
    map_one':=q (by rw [m,map_one];rfl)
    map_mul':=fun a b=>q (by rw [m,map_mul,m,m];rfl)
    map_add':=fun a b=>q (by rw [m,map_add,m,m];rfl) }
  let : Algebra A F := j.toAlgebra
  have : IsScalarTower A F ℂ := IsScalarTower.of_algebraMap_eq (fun z=>(m z).symm)
  exact ⟨fun z=>(c.fills.1 z).tower_top F⟩

theorem Core.inc (c:Core t) {z:ℂ} (h:z∈c.s) : z∈c.L := by
  exact c.L.algebraMap_mem (⟨_,IntermediateField.subset_adjoin ℚ c.s h⟩:c.K)

open Cardinal in
theorem Core.large (c:Core t) : Nonempty (ℂ ≃+* c.L) := by
  let F:=IntermediateField.adjoin c.L ({t}:Set ℂ)
  have u : Algebra.IsAlgebraic F ℂ := by
    apply c.algebraic
    · exact ⟨⟨_,IntermediateField.subset_adjoin c.L _ rfl⟩,rfl⟩
    intro z hz
    exact ⟨algebraMap c.L F (⟨z,c.inc hz⟩:c.L),rfl⟩
  have v : IsTranscendenceBasis c.L ![t] := by
    apply (algebraicIndependent_iff_transcendental.mpr c.trans.algebraicClosure).isTranscendenceBasis_iff_isAlgebraic.mpr
    have a : Set.range ![t]=({t}:Set ℂ) := by ext z;simp
    rw [a,← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact u
  have q:=IsAlgClosed.cardinal_le_max_transcendence_basis' _ v
  have p : #ℂ = #c.L := by
    apply le_antisymm
    · exact q.trans (max_le (max_le le_rfl ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk _))) (aleph0_le_mk _))
    exact mk_le_of_injective (Subtype.val_injective (p:=fun a=>a∈c.L))
  have : IsAlgClosed c.L := (show IsAlgClosed (algebraicClosure c.K ℂ) from IsAlgClosure.isAlgClosed c.K)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [mk_complex];exact aleph0_lt_continuum) (Cardinal.eq.mp p)

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101
open scoped Classical
noncomputable section

theorem reflect {F:Type} [Field F] (v:F→+*ℂ) (h:∀x:F,∃y:F,v y=Star.star (v x)) :
    ∃f:F≃+*F,∀x:F,v (f x)=Star.star (v x) := by
  choose f m using h
  have invol : Function.Involutive f := fun x=> v.injective (by rw [m,m,star_star])
  exact ⟨{ toFun := f
           invFun := f
           left_inv := invol
           right_inv := invol
           map_mul' := fun a b=> v.injective (by rw [m,map_mul,map_mul,m,m,star_mul,mul_comm])
           map_add' := fun a b=> v.injective (by rw [m,map_add,map_add,m,m,star_add]) },m⟩

theorem rat_reflect (v:RF→+*ℂ) (s:ℂ≃+*ℂ) (c:∀z:ℂ,v (RatFunc.C (s z))=Star.star (v (RatFunc.C z)))
    (r:Star.star (v RatFunc.X)=v RatFunc.X) :
    ∃f:RF≃+*RF,Over f s ∧ ∀x:RF,Star.star (v x)=v (f x) := by
  have p (g:Polynomial ℂ) : ∃y:RF, v y=Star.star (v (algebraMap (Polynomial ℂ) RF g)) := by
    induction g using Polynomial.induction_on' with
    | add a b i j =>
      obtain ⟨x,hx⟩:=i
      obtain ⟨y,hy⟩:=j
      exact ⟨x+y,by rw [map_add,hx,hy,map_add,map_add,star_add]⟩
    | monomial n a =>
      refine ⟨RatFunc.X ^ n * RatFunc.C (s a),?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,c,map_mul,
        map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_mul,map_pow,star_mul,star_pow,r]
  have g (x:RF) : ∃y:RF, v y=Star.star (v x) := by
    induction x using RatFunc.induction_on with
    | f a b _ =>
      obtain ⟨u,i⟩:=p a
      obtain ⟨w,j⟩:=p b
      exact ⟨u/w,by rw [map_div₀,i,j,map_div₀,star_div₀]⟩
  obtain ⟨f,z⟩ := reflect v g
  exact ⟨f,⟨v.injective ((z _).trans r),fun a=>v.injective ((z _).trans (c a).symm)⟩,
    fun x=>(z x).symm⟩

end
end Erdos104.Reflection

namespace Erdos104.Reflection
open CapScaleVal101
open scoped Classical
noncomputable section

theorem parameter {t:ℂ} (h:Transcendental ℚ t) (r:Star.star t=t) :
    ∃ v:RF→+*ℂ, v RatFunc.X=t ∧ @Algebra.IsAlgebraic RF ℂ _ _ v.toAlgebra ∧
      ∃ (f:RF≃+*RF) (s:ℂ≃+*ℂ),Over f s ∧ ∀x:RF,Star.star (v x)=v (f x) := by
  obtain ⟨c⟩:=core h r
  obtain ⟨i⟩:=c.large
  let a : ℂ→+*ℂ:=(algebraMap c.L ℂ).comp i.toRingHom
  let g : Polynomial ℂ→+*ℂ := (Polynomial.aeval (R:=c.L) t).toRingHom.comp
    (Polynomial.mapRingHom i.toRingHom)
  have m : Function.Injective g := (transcendental_iff_injective.mp c.trans.algebraicClosure).comp
    (Polynomial.map_injective i.toRingHom i.injective)
  have ok : nonZeroDivisors (Polynomial ℂ) ≤ (nonZeroDivisors ℂ).comap g := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff g m).mpr (nonZeroDivisors.ne_zero hx))
  let v : RF→+*ℂ := RatFunc.liftRingHom g ok
  have p : v RatFunc.X=t := by
    change (RatFunc.liftRingHom g ok) _=_
    rw [← RatFunc.algebraMap_X,RatFunc.liftRingHom_algebraMap]
    change Polynomial.aeval (R:=c.L) t (Polynomial.map i.toRingHom Polynomial.X) = _
    rw [Polynomial.map_X, Polynomial.aeval_X]
  have q (z:ℂ) : v (RatFunc.C z) = a z := by
    change (RatFunc.liftRingHom g ok) _=_
    rw [← RatFunc.algebraMap_C,RatFunc.liftRingHom_algebraMap]
    change Polynomial.aeval (R:=c.L) t (Polynomial.map i.toRingHom (Polynomial.C z)) = _
    rw [Polynomial.map_C,Polynomial.aeval_C]
    rfl
  have l (z:ℂ) (hz:z∈c.L) : ∃y:ℂ,a y=z := by
    refine ⟨i.symm (⟨z,hz⟩:c.L),?_⟩
    change (i (i.symm _)).val=z
    rw [i.apply_symm_apply]
  obtain ⟨s,u⟩:=reflect a (fun x=>l (Star.star (a x)) (c.stable (i x)))
  refine ⟨v,p,?_,?_⟩
  · let : Algebra RF ℂ := v.toAlgebra
    refine c.algebraic RF ⟨RatFunc.X,p⟩ ?_
    intro z hz
    obtain ⟨y,d⟩:=l _ (c.inc hz)
    exact ⟨RatFunc.C y,(q _).trans d⟩
  obtain ⟨f,w,z⟩:=rat_reflect v s (fun x=>by rw [q,q,u]) (by rw [p,r])
  exact ⟨f,s,w,z⟩

end
end Erdos104.Reflection

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

def ground (B:Subalgebra ℚ ℂ) : Base ℂ where
  mem := (·∈B)
  zero := B.zero_mem
  one := B.one_mem
  add := B.add_mem
  sub := B.sub_mem
  mul := B.mul_mem

private theorem code {B:Subalgebra ℚ ℂ} {l:List ℂ} (m:Coeff (ground B) 0 l) :
    ∃ p:Polynomial B, (∀ x:ℂ, Polynomial.aeval x p=horner x l) ∧
      (Active l → p≠0) := by
  induction l with
  | nil =>
    exact ⟨0,fun x=> by simp [horner],fun ⟨a,h,_⟩=>by contradiction⟩
  | cons a l ih =>
    have ha : a∈B := Extension.coeff (m a List.mem_cons_self)
    let s:B:=⟨a,ha⟩
    obtain ⟨p,w,z⟩:=ih m.tail
    refine ⟨Polynomial.C s + Polynomial.X * p,?_,?_⟩
    · intro x
      rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,w,horner]
      rfl
    intro g h
    have t := congrArg (Polynomial.eval (0:B)) h
    simp at t
    rw [t,map_zero,zero_add] at h
    have r : a=0 := congrArg Subtype.val t
    exact z (by
      obtain ⟨b,m,n⟩:=g
      exact ⟨_,(List.mem_cons.mp m).resolve_left (fun e=>n (e.trans r)),n⟩)
      ((mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero)

theorem choose_dir {B:Subalgebra ℚ ℂ} {x:ℂ} (tr:Transcendental B x) :
    ∃ D:Motion ℂ, (∀z:ℂ,z∈B → D.d z=0) ∧ D.d x=1 := by
  have ch : Jets.CharZero ℂ := by
    have e (n:ℕ) : natElem ℂ n = (n:ℂ) := by
      induction n with
      | zero => simp [natElem]
      | succ n ih => simp [natElem,ih]
    exact fun n hn => by rw [e];exact_mod_cast hn.ne'
  have u : ¬Dep (ground B) 0 x := by
    rintro ⟨l,z,t,h⟩
    obtain ⟨p,b,c⟩ := code z
    exact c t ((transcendental_iff_injective.mp tr) (by rw [b,h,map_zero]))
  obtain ⟨D,k,m⟩ := Extension.variation ch _ _ u
  exact ⟨D,fun _ f=>k f,m⟩

def space : Submodule ℂ (ℂ→ℂ) where
  carrier := {d | d 1 = 0 ∧ (∀ x y, d (x-y)=d x-d y) ∧ ∀ x y, d (x*y)=d x*y+x*d y}
  add_mem' := by
    rintro d e ⟨d1,ds,dm⟩ ⟨e1,es,em⟩
    simp only [Set.mem_ofPred,Pi.add_apply,d1,e1,ds,es,dm,em]
    constructor
    · simp
    constructor <;> intros <;> ring
  zero_mem' := by simp
  smul_mem' := by
    rintro c d ⟨d1,ds,dm⟩
    simp only [Set.mem_ofPred,Pi.smul_apply,smul_eq_mul,d1,ds,dm]
    constructor
    · simp
    constructor <;> intros <;> ring

def motion (d:space) : Motion ℂ :=
  ⟨d.val,d.property.1,d.property.2.1,d.property.2.2⟩
def value (x:ℂ) : space →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp space.subtype

theorem pair_dir {x y:ℂ} (h:AlgebraicIndependent ℚ ![x,y]) :
    ∃ a b:space,value x a * value y b - value y a * value x b ≠ 0 := by
  obtain ⟨D,_,d⟩ := choose_dir
    (h.transcendental_adjoin (i:=0) (s:=∅) (by simp))
  obtain ⟨E,b,e⟩ := choose_dir
    (h.transcendental_adjoin (i:=1) (s:={0}) (by decide))
  have t : E.d x=0 := b x (Algebra.subset_adjoin ⟨0,rfl,rfl⟩)
  refine ⟨⟨D.d,D.one,D.sub,D.mul⟩,⟨E.d,E.one,E.sub,E.mul⟩,?_⟩
  change D.d x * E.d y - D.d y * E.d x ≠0
  change D.d x=1 at d
  change E.d y=1 at e
  simp [d,e,t]

end
end Erdos104.M1

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

def deriv (d:space) : ℂ→+ℂ := ⟨⟨d.val,(motion d).zero⟩,(motion d).add⟩

def power (d:space) (x:ℂ) : ℕ→ℂ
| 0 => x
| n+1 => deriv d (power d x n) / ((n:ℂ)+1)

theorem power_next (d:space) (x:ℂ) (n:ℕ) :
    deriv d (power d x n)=((n:ℂ)+1)*power d x (n+1) := by
  rw [power]
  have p : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem power_sub (d:space) (x y:ℂ) (n:ℕ) :
    power d (x-y) n = power d x n-power d y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,power,power,ih,map_sub,sub_div]

def cov (d:space) (x y:ℂ) (n:ℕ) :=
  ∑j∈range (n+1),power d x j * power d y (n-j)

theorem cov_next (d:space) (x y:ℂ) (n:ℕ) :
    deriv d (cov d x y n)=((n:ℂ)+1)*cov d x y (n+1) := by
  let S (j:ℕ) := power d x j * power d y (n+1-j)
  have r : ((n:ℂ)+1)*cov d x y (n+1) =
      (∑ j∈range (n+2), (j:ℂ)*S j) +
      (∑ j∈range (n+2), ((n:ℂ)+1-j)*S j) := by
    rw [←sum_add_distrib,cov,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold S
    ring
  have p (a b:ℂ) : deriv d (a*b)=deriv d a*b+a*deriv d b := (motion d).mul _ _
  rw [r,sum_range_succ' (fun j=> (j:ℂ)*S j),
    sum_range_succ (fun j=> ((n:ℂ)+1-j)*S j)]
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ,sub_self]
  rw [←sum_add_distrib,cov,map_sum]
  apply sum_congr rfl
  intro j hj
  have k : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [p,power_next,power_next]
  unfold S
  rw [Nat.add_sub_add_right, show n+1-j=n-j+1 by omega, Nat.cast_sub k]
  ring

def jet (d:space) (x:ℂ × ℂ) (n:ℕ) : ℂ × ℂ :=
  (power d x.1 n,power d x.2 n)

theorem conv {x y:ℂ × ℂ} (p:unit x y) (d:space) (k:ℕ) : passes k (jet d x) (jet d y) := by
  intro n _
  simp only [jet,←power_sub]
  change cov d (x.1-y.1) (x.2-y.2) n = _
  induction n with
  | zero => simpa [cov,power,unit] using p
  | succ n ih =>
    have e := cov_next d (x.1-y.1) (x.2-y.2) n
    have z : deriv d 1=0 := (motion d).one
    have r : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [ih (by omega)] at e
    have s : deriv d (if n=0 then 1 else 0)=0 := by split <;> simp [z]
    rw [s,eq_comm,mul_eq_zero] at e
    simpa using e.resolve_left r

theorem derivative (d:space) (x y:ℂ × ℂ) :
    change (jet d x) (jet d y) = value (chord x y) d := by
  change _ = (motion d).d (chord x y)
  have r (x:ℂ) : deriv d x=(motion d).d x := rfl
  simp [change,jet,power,chord,Motion.mul,Motion.sub,r]

end
end Erdos104.M1

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ}

def Shape (A:Finset E) (s:E→Finset α) (P:α→ℂ × ℂ) :=
  ∀ e∈A, ∃i∈s e,∃j∈s e,∃l∈s e,∃d∈s e,
    AlgebraicIndependent ℚ ![chord (P i) (P j),chord (P l) (P d)]

theorem jets (ph:Physical A s V P C) (g:Shape A s P) :
    ∃ (f:Duo α ℂ) (t:Duo E ℂ),∀k:ℕ, Raw V A s P C f t k := by
  have u (e:A) := g e.val e.property
  choose i hi j hj l hl r hr z using u
  let a (e:A) := value (chord (P (i e)) (P (j e)))
  let b (e:A) := value (chord (P (l e)) (P (r e)))
  obtain ⟨v,w,_,hit⟩:=Erdos104M0.from_local_directions univ (∅:Finset A)
    a b a (by simp) (fun e _=>pair_dir (z e))
  let dir := ![v,w]
  refine ⟨fun t i => jet (dir t) (P i), fun t e => jet (dir t) (C e), fun k =>
    ⟨fun _ _ _ => rfl,fun _ _ _=>rfl,fun _ e he j hj=>conv (ph.hit _ he j hj) _ _,?_⟩⟩
  intro e he
  let E:A:=⟨e,he⟩
  refine ⟨_,hi E,_,hj E,_,hl E,_,hr E,?_⟩
  simp only [derivative]
  rw [mul_comm (value _ (dir 1))]
  exact sub_ne_zero.mp (hit E (mem_univ _))

end
end Erdos104.M1

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ}

open CapScaleVal101

def coords (V:Finset α) (f:Duo α ℂ) (k:ℕ) : Finset ℂ :=
  univ.biUnion fun t:Fin 2 => V.biUnion fun i =>
    (range k).biUnion fun j => {(f t i j).1,(f t i j).2}

theorem inside (V:Finset α) (f:Duo α ℂ) (k:ℕ)
    {F:Type} [Field F] (v:F→+*ℂ) (h:∀x∈coords V f k, ∃y:F,v y=x) :
    ∃ g:Duo α F,∀t,∀i∈V,∀j<k, mapVec v (g t i j)=f t i j := by
  have z (x:ℂ):∃y:F,x∈coords V f k → v y=x := by
    by_cases p:x∈coords V f k
    · obtain ⟨y,q⟩:=h x p
      exact ⟨y,fun _=>q⟩
    exact ⟨0,fun t=>(p t).elim⟩
  choose r q using z
  refine ⟨fun t i j=>mapVec r (f t i j),?_⟩
  intro t i hi j hj
  have g (p:ℂ) (m:p=(f t i j).1 ∨ p=(f t i j).2) : v (r p)=p := by
    apply q p
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
      ⟨j,mem_range.mpr hj,by simpa using m⟩⟩⟩
  exact Prod.ext (g _ (Or.inl rfl)) (g _ (Or.inr rfl))

def sharp (s:E→Finset α) (A:Finset E) {F:Type} [Field F] (P:α→F×F) :=
  ∀e∈A,∀i∈s e,∀j∈s e,i≠j → chord (P i) (P j) ≠ 4

section 
variable {F:Type} [Field F] {p c:ℕ→ℂ × ℂ} {q r:ℕ→F×F}

theorem recover (v:F→+*ℂ) {k:ℕ} (x:∀j<k,mapVec v (q j)=p j)
    (y:∀j<k,mapVec v (r j)=c j) (h:passes k p c) : passes k q r := by
  intro i hi
  apply v.injective
  rw [map_sum,apply_ite v,map_one,map_zero,←h _ hi]
  apply sum_congr rfl
  intro j hj
  rw [←x j (by simp at hj;omega),←x (i-j) (by omega),
    ←y j (by simp at hj;omega),←y (i-j) (by omega),map_mul,map_sub,map_sub]
  rfl

theorem alter (v:F→+*ℂ) {k:ℕ} (k0:1<k) (x:∀j<k,mapVec v (q j)=p j)
    (y:∀j<k,mapVec v (r j)=c j) : v (change q r)=change p c := by
  have k1:=Nat.zero_lt_of_lt k0
  simp only [change,←x 1 k0,←y 1 k0,←x 0 k1,←y 0 k1,map_add,map_mul,map_sub,mapVec]

theorem raw_transfer (v:F→+*ℂ) {k:ℕ} (k0:1<k)
    {f:Duo α ℂ} {t:Duo E ℂ} {g:Duo α F} {w:Duo E F}
    (ground:∀ e∈A,s e⊆V)
    (u:∀a,∀i∈V,∀j<k,mapVec v (g a i j)=f a i j)
    (b:∀a,∀i∈A,∀j<k,mapVec v (w a i j)=t a i j)
    (raw:Raw V A s P C f t k) :
    Raw V A s (fun i=>g 0 i 0) (fun i=>w 0 i 0) g w k := by
  have inj {x y:F×F} (h:mapVec v x=mapVec v y) : x=y :=
    Prod.ext (v.injective (congrArg Prod.fst h)) (v.injective (congrArg Prod.snd h))
  have k1:=Nat.zero_lt_of_lt k0
  refine ⟨fun a i hi=>inj (by rw [u a i hi 0 k1,u 0 i hi 0 k1,
    raw.vert a i hi,raw.vert 0 i hi]),fun a i hi=>inj (by rw [b a i hi 0 k1,b 0 i hi 0 k1,
    raw.edge a i hi,raw.edge 0 i hi]),fun a i hi j hj=>recover v
    (u a j (ground i hi hj)) (b a i hi) (raw.conv a i hi j hj),?_⟩
  intro e he
  obtain ⟨i,hi,j,hj,l,hl,d,hd,ne⟩:=raw.full e he
  refine ⟨i,hi,j,hj,l,hl,d,hd,?_⟩
  intro eq
  apply ne
  have m:=congrArg v eq
  rw [map_mul,map_mul,
    alter v k0 (u 0 i (ground _ he hi)) (u 0 j (ground _ he hj)),
    alter v k0 (u 1 i (ground _ he hi)) (u 1 j (ground _ he hj)),
    alter v k0 (u 0 l (ground _ he hl)) (u 0 d (ground _ he hd)),
    alter v k0 (u 1 l (ground _ he hl)) (u 1 d (ground _ he hd))] at m
  exact m
end

end
end Erdos104.M1

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ}

open CapScaleVal101

theorem Shape.chord (shape:Shape A s P) (use:A.Nonempty) (ground:∀e∈A,s e⊆V)
    (real:∀i∈V,(P i).2=Star.star (P i).1) :
    ∃ i∈V,∃j∈V, Transcendental ℚ (chord (P i) (P j)) ∧ 
      Star.star (chord (P i) (P j)) = chord (P i) (P j) := by
  obtain ⟨e,he⟩:=use
  obtain ⟨i,hi,j,hj,_,_,_,_,t⟩:=shape e he
  replace hi:=ground e he hi
  replace hj:=ground e he hj
  refine ⟨i,hi,j,hj,t.transcendental 0,?_⟩
  rw [A0.chord,real _ hi,real _ hj,star_mul,star_sub,star_sub,star_star,star_star]

section
variable {F:Type} [Field F] {P':α→F×F} {C':E→F×F} {v:F→+*ℂ}

theorem physical (h:Physical A s V P C) (ground:∀e∈A,s e⊆V) (a:sharp s A P) 
    (x:∀i∈V,mapVec v (P' i)=P i) (y:∀e∈A,mapVec v (C' e)=C e) :
    Physical A s V P' C' ∧ sharp s A P' := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i hi j hj e
    apply h.vertices hi hj
    rw [←x _ hi,←x _ hj,e]
  · intro i hi j hj e
    apply h.centers hi hj
    rw [←y _ hi,←y _ hj,e]
  · intro e he i hi
    have k:=h.hit _ he _ hi
    rw [←x _ (ground e he hi),←y _ he] at k
    apply v.injective
    rw [map_mul,map_sub,map_sub,map_one]
    exact k
  intro e he i hi j hj n q
  apply a e he i hi j hj n
  rw [←x _ (ground e he hi),←x _ (ground e he hj)]
  simpa only [mapVec,chord,map_mul,map_sub,map_ofNat] using congrArg v q

variable [Algebra RF F] [Algebra ℂ F] [IsScalarTower ℂ RF F]
theorem different {p q:F×F} (hit:v (algebraMap RF F RatFunc.X)=chord (mapVec v p) (mapVec v q)) :
    ¬∃c:ℂ,algebraMap ℂ F c=chord p q := by
  have e : algebraMap RF F RatFunc.X=chord p q := by
    apply v.injective
    rw [hit]
    simp [mapVec,chord]
  rintro ⟨c,h⟩
  rw [← e, IsScalarTower.algebraMap_apply ℂ RF F] at h
  exact RatFunc.transcendental_X (show IsAlgebraic ℂ (RatFunc.X:RF) from by
    rw [←(algebraMap RF F).injective h];exact isAlgebraic_algebraMap _)
end

end
end Erdos104.M1

namespace Erdos104.M1
open A0 A2 Finset UnitCircleNetwork.Chords UnitCircleNetwork.Chords.Jets
open scoped Classical
noncomputable section

variable {α E:Type} {A:Finset E} {V:Finset α} {s:E→Finset α}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ}

open CapScaleVal101

def Witness (V:Finset α) (A:Finset E) (s:E→Finset α)
    (P:α→ℂ × ℂ) (C:E→ℂ × ℂ) (k:ℕ) :=
  ∃ (F:Type) (_:Field F) (_:Algebra RF F) (_:FiniteDimensional RF F)
    (_:Algebra ℂ F) (_:IsScalarTower ℂ RF F)
    (v:F→+*ℂ) (p:α→F×F) (c:E→F×F) (f:Duo α F) (g:Duo E F),
      Reflection.Eligible v ∧ (∀i∈V,mapVec v (p i)=P i) ∧ (∀e∈A,mapVec v (c e)=C e) ∧
      Physical A s V p c ∧ sharp s A p ∧ Raw V A s p c f g k ∧ 
      ∃i∈V,∃j∈V, ¬∃z:ℂ, algebraMap ℂ F z = chord (p i) (p j)

set_option maxHeartbeats 1800000 in
theorem realize (h:Physical A s V P C) (a:sharp s A P) (shape:Shape A s P) (use:A.Nonempty)
    (ground:∀e∈A,s e⊆V) (real:∀i∈V,(P i).2=Star.star (P i).1) {k:ℕ} (pos:1<k) :
    Witness V A s P C k := by
  obtain ⟨i,hi,j,hj,tr,realT⟩:=shape.chord use ground real
  obtain ⟨ρ,x,alg,r⟩:=Reflection.parameter tr realT
  obtain ⟨f,g,m⟩:=jets h shape
  let : Algebra RF ℂ:=ρ.toAlgebra
  have : Algebra.IsAlgebraic RF ℂ:=alg
  let T := coords V f k ∪ coords A g k
  let L := IntermediateField.adjoin RF (T:Set ℂ)
  have fin:FiniteDimensional RF L := IntermediateField.finiteDimensional_adjoin 
    (fun z _=>(alg.1 z).isIntegral)
  let v:L→+*ℂ := L.val.toRingHom
  have d (y:ℂ) (hy:y∈T) : ∃z:L,v z=y :=
    ⟨⟨_,IntermediateField.subset_adjoin RF (T:Set ℂ) hy⟩,rfl⟩
  obtain ⟨b,u⟩:=inside V f k v (fun y hy=>d y (mem_union_left _ hy))
  obtain ⟨w,l⟩:=inside A g k v (fun y hy=>d y (mem_union_right _ hy))
  let p := fun i=>b 0 i 0
  let c := fun e=>w 0 e 0
  have vp : ∀i∈V,mapVec v (p i)=P i :=
    fun i h=>(u 0 i h 0 (by omega)).trans ((m k).vert 0 i h)
  have vc : ∀e∈A,mapVec v (c e)=C e :=
    fun e h=>(l 0 e h 0 (by omega)).trans ((m k).edge 0 e h)
  obtain ⟨ph,n⟩:=physical h ground a vp vc
  let C₀:Algebra ℂ L := Algebra.compHom L (algebraMap ℂ RF)
  have tow : IsScalarTower ℂ RF L := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨L,_,_,fin,C₀,tow,v,p,c,b,w,⟨r⟩,vp,vc,ph,n,raw_transfer v pos ground u l (m k),
    i,hi,j,hj,different (v:=v) ?_⟩
  rw [vp i hi,vp j hj]
  exact x

end
end Erdos104.M1

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {L:Type} [Field L] [Algebra RF L] [FiniteDimensional RF L]

def ceiling (V:Finset α) (P:α→F×F) :=
  V.sup fun i=>max (height (P i).1) (height (P i).2)

theorem ceiling_short (V:Finset α) (P:α→F×F) {i:α} (hi:i∈V) (le:ceiling V P≤B) :
    short B (P i) := by
  have e : max (height (P i).1) (height (P i).2)≤ceiling V P :=
    le_sup (f:=fun j=>max (height (P j).1) (height (P j).2)) hi
  exact max_le_iff.mp (e.trans le)

theorem ceiling_fee (V:Finset α) (P:α→F×F) (w:F→ₐ[RF]L)
    (eq:∀x:F,a*height (w x)=b*height x)
    (m:∀i∈V,short D (mapVec w (P i))) :
    b*ceiling V P≤a*D := by
  have z (i:α) (hi:i∈V) : b*max (height (P i).1) (height (P i).2)≤a*D := by
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _),←eq,←eq]
    exact max_le (Nat.mul_le_mul_left _ (m i hi).1) (Nat.mul_le_mul_left _ (m i hi).2)
  by_cases t:V.Nonempty
  · obtain ⟨i,hi,e⟩:=exists_mem_eq_sup V t (fun i=>max (height (P i).1) (height (P i).2))
    rw [ceiling,e]
    exact z i hi
  simp [ceiling,not_nonempty_iff_eq_empty.mp t]

def original (V:Finset α) (A:Finset E) (P:α→F×F) (C:E→F×F) (z:F) :=
  max (max (ceiling V P) (ceiling A C)) (height z)

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

theorem pairbound {x:F×F} {r:ℝ}
    (m:mass (budget (functionPrincipal F)) x ≤ r) : height x.1+height x.2 ≤⌊r⌋₊ := by
  change hh (functionPrincipal F) x.1 + hh (functionPrincipal F) x.2 ≤ r at m
  rw [hh_nat,hh_nat,← Nat.cast_add] at m
  exact Nat.le_floor m

theorem price_inv (z:F) : height (z⁻¹) = height z := by
  have h:=hh_inv (functionPrincipal F) z
  rw [hh_nat,hh_nat] at h
  exact Nat.cast_injective (R:=ℝ) h

theorem price_div (z w:F) : height (z/w)≤height z+height w := by
  rw [div_eq_mul_inv,←price_inv w]
  exact sizeH_mul _ _ _

variable {u:F} {o x y:F×F}

theorem angle (hx:(x.1-y.1)=1)
    (i:short B (placeAt u o x)) (j:short B (placeAt u o y)) :
    height u ≤ 2*B := by
  have e : (placeAt u o x).1 - (placeAt u o y).1 = u⁻¹ := by
    simp only [placeAt,turn,Prod.fst_sub,sub_sub_sub_cancel_right,←sub_div,hx,one_div]
  rw [←price_inv,←e,two_mul]
  exact (sizeH_sub _ _ _).trans (Nat.add_le_add i.1 j.1)

theorem move_back (nz:u≠0) (hu:height u≤2*B)
    (i:short B (placeAt u o x)) (j:short B (placeAt u o 0)) : short (4*B) x := by
  have e : (placeAt u o x)-(placeAt u o 0)=turn u x := by simp [placeAt,turn]
  have k:=i.minus j
  rw [e] at k
  constructor
  · calc
      _ = height ((x.1/u)*u) := by rw [div_mul_cancel₀ _ nz]
      _ ≤ height (x.1/u)+height u := sizeH_mul _ _ _
      _ ≤ _ := (Nat.add_le_add k.1 hu).trans (by omega)
  calc
    _ = height ((x.2*u)/u) := by rw [mul_div_cancel_right₀ _ nz]
    _ ≤ height (x.2*u)+height u := price_div _ _
    _ ≤ _ := (Nat.add_le_add k.2 hu).trans (by omega)

theorem move_forth (hu:height u≤2*B) (j:short B (placeAt u o 0))
    (i:short D x) : short (D+3*B) (placeAt u o x) := by
  have e : (placeAt u o 0)= -turn u o := by simp [placeAt,turn]
  rw [e] at j
  have m (w:F) : height w ≤ height (-w) := by
    have h := (budget (functionPrincipal F)).sub 0 (-w)
    change hh (functionPrincipal F) (0- -w)≤hh (functionPrincipal F) 0+hh (functionPrincipal F) (-w) at h
    rw [zero_sub,neg_neg,show hh (functionPrincipal F) 0=0 by simp [hh,localPole,ν],
      zero_add,hh_nat,hh_nat] at h
    exact Nat.cast_le.mp h
  constructor
  · apply (sizeH_sub _ _ _).trans
    exact (Nat.add_le_add ((price_div _ _).trans (Nat.add_le_add i.1 hu))
      ((m _).trans j.1)).trans (by omega)
  apply (sizeH_sub _ _ _).trans
  exact (Nat.add_le_add ((sizeH_mul _ _ _).trans (Nat.add_le_add i.2 hu))
    ((m _).trans j.2)).trans (by omega)

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {L:Type} [Field L] [Algebra RF L] [FiniteDimensional RF L]

theorem support_bound {v:F} (nz:v≠0) {o:F×F} {i:α} {y:E}
    (hi:i∈V) (hy:y∈A) (zero:P i=0) (one:jump P C y i=1)
    (p:∀i∈V,short B (placeAt v o (P i)))
    (c:∀y∈A,short B (placeAt v o (C y))) :
    height v≤2*B ∧ short B (placeAt v o 0) ∧ (∀i∈V,short (4*B) (P i)) ∧
      ∀j∈A,short (4*B) (C j) := by
  have h:=angle (x:=P i) (y:=C y) one (p _ hi) (c _ hy)
  have z:=p i hi
  rw [zero] at z
  exact ⟨h,z,fun _ k=>move_back nz h (p _ k) z,fun _ k=>move_back nz h (c _ k) z⟩

theorem cross (w:F→ₐ[RF]L) (eq:∀x:F,a*height (w x)=b*height x)
    {i j:α} (hi:i∈V) (hj:j∈V)
    (p:∀i∈V, short (4*B) (mapVec w (P i))) (c:∀y∈A,short (4*B) (mapVec w (C y))) :
    b*original V A P C (chord (P i) (P j)) ≤ a*(16*B) := by
  have q:=ceiling_fee _ _ w eq p
  have t:=ceiling_fee _ _ w eq c
  have r : a*(4*B)≤a*(16*B) := Nat.mul_le_mul_left _ (by omega)
  rw [original,mul_max_of_nonneg _ _ (Nat.zero_le _),mul_max_of_nonneg _ _ (Nat.zero_le _),
      max_le_iff,max_le_iff,←eq]
  refine ⟨⟨q.trans r,t.trans r⟩,Nat.mul_le_mul_left _ ?_⟩
  have e: w (chord (P i) (P j))=chord (mapVec w (P i)) (mapVec w (P j)) :=
    by simp [chord,mapVec]
  rw [e]
  have z:=(p _ hi).minus (p _ hj)
  exact (sizeH_mul _ _ _).trans ((Nat.add_le_add z.1 z.2).trans (by omega))

theorem send {p:Duo α F} {v:F} {o:F×F} {T:ℕ}
    (u:0<a) (l:Rate V p k a (b*(h*T))) (pay:b*T≤a*(16*B))
    (hv:height v≤2*B) (j:short B (placeAt v o 0)) :
    Rate V (fun t i=>placeAt v o ∘ p t i) k 1 ((16*h+3)*B) := by
  have g (x:F) (r:a*height x≤b*(h*T)) : height x≤16*h*B := by
    apply Nat.le_of_mul_le_mul_left _ u
    calc
      _ ≤ _ := r
      _ = h*(b*T) := by ring
      _ ≤ h*(a*(16*B)) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  intro t i hi m hm
  have r:=l t i hi m hm
  have s:=move_forth (x:=p t i m) hv j ⟨g _ r.1,g _ r.2⟩
  rw [add_mul,one_mul,one_mul]
  exact s

theorem density [DecidableEq α] (d:Design A s V γ) (p:0<D) (m:1≤(D:ℝ)*γ) :
    Data V A s D := by
  refine ⟨p,d.ground,fun _ e=>(d.three _ e).le,d.unique,?_⟩
  intro i hi
  have g:=d.dense _ hi
  have k : (V.card:ℝ) ≤ D*(starAt A s i).card := by
    calc
      _ ≤ ((D:ℝ)*γ)*V.card := le_mul_of_one_le_left (by positivity) m
      _ = D*(γ*V.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)
  exact_mod_cast k

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ}

def pose (a:ℂ) (b:ℂ × ℂ) (p:ℂ × ℂ) := (p.1/a + b.1, p.2*a + b.2)

structure Align (V:Finset α) (A:Finset E) (X:α→ℂ × ℂ) (Y:E→ℂ × ℂ)
    (P:α→F×F) (C:E→F×F) (v:F→+*ℂ) : Prop where
  rv : ∀ i∈V, RealAt v (P i)
  re : ∀ e∈A, RealAt v (C e)
  move : ∃a:ℂ, ∃b:ℂ × ℂ,a≠0 ∧ (∀ i∈V,mapVec v (P i) = pose a b (X i)) ∧
    (∀ e∈A,mapVec v (C e) = pose a b (Y e))

theorem beginAt (x:∀i∈V,mapVec v (P i)=X i) (y:∀e∈A,mapVec v (C e)=Y e)
    (r:∀i∈V,(X i).2=Star.star (X i).1) (t:∀e∈A,(Y e).2=Star.star (Y e).1) :
    Align V A X Y P C v := by
  refine ⟨?_,?_,1,0,one_ne_zero,fun i hi=>by rw [x _ hi];simp [pose],
    fun e he=>by rw [y _ he];simp [pose]⟩
  · intro i hi
    have q:=r i hi
    rw [←x _ hi] at q
    exact q
  intro i hi
  have q:=t i hi
  rw [←y _ hi] at q
  exact q

theorem Align.place (g:Align V A X Y P C v) {u o p c}
    (nz:u≠0) (vo:RealAt v o) (x:RealAt v p) (y:RealAt v c)
    (e:u=p.1-c.1) (hit:unit p c) :
    Align V A X Y (placeAt u o ∘ P) (placeAt u o ∘ C) v := by
  subst u
  refine ⟨fun _ h=> RealAt.place vo x y (g.rv _ h) hit,
    fun _ h=> RealAt.place vo x y (g.re _ h) hit,?_⟩
  obtain ⟨a,b,na,k,l⟩:=g.move
  let u:=p.1-c.1
  let z:=placeAt (v u) (mapVec v o) b
  have m (t:F×F) (s:ℂ × ℂ) (f:mapVec v t=pose a b s) :
      mapVec v (placeAt u o t) = pose (a*v u) z s := by
    have j : mapVec v (placeAt u o t)=placeAt (v u) (mapVec v o) (mapVec v t) :=
      by simp [placeAt,turn,mapVec]
    rw [j,f]
    apply Prod.ext <;> simp only [pose,z,placeAt,turn,Prod.fst_sub,Prod.snd_sub,add_div,div_div,add_mul] <;> ring
  exact ⟨a*v u,z,mul_ne_zero na ((map_ne_zero_iff v v.injective).mpr nz),
    fun _ i=>m _ _ (k _ i),fun _ e=>m _ _ (l _ e)⟩

theorem Align.transfer {L:Type} [Field L] (g:Align V A X Y P C v)
    (w:F→+*L) (e:L→+*ℂ) (same:∀x:F,e (w x)=v x) :
    Align V A X Y (mapVec w ∘ P) (mapVec w ∘ C) e := by
  have m (t:F×F) (h:RealAt v t) : RealAt e (mapVec w t) := by
    simpa only [RealAt,mapVec,same] using h
  obtain ⟨a,b,na,j,k⟩:=g.move
  refine ⟨fun _ h=>m _ (g.rv _ h),fun _ h=>m _ (g.re _ h),a,b,na,?_,?_⟩
  · intro i hi;simpa only [Function.comp_apply,mapVec,same] using j i hi
  intro i hi;simpa only [Function.comp_apply,mapVec,same] using k i hi

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ} {f:Duo α F} {g:Duo E F}

structure Frame (V:Finset α) (A:Finset E) (s:E→Finset α)
    (X:α→ℂ × ℂ) (Y:E→ℂ × ℂ) (k H:ℕ) (γ:ℝ) where
  K : Type
  [field : Field K]
  [alg : Algebra RF K]
  [dim : FiniteDimensional RF K]
  v : K→+*ℂ
  τ : K≃+*K
  conj : ∀x:K,v (τ x)=Star.star (v x)
  flip : ∀x:K,τ (τ x)=x
  fees : ∀x:K,height (τ x)=height x
  p : α→K×K
  c : E→K×K
  f : Duo α K
  g : Duo E K
  phys : Physical A s V p c
  match_ : Align V A X Y p c v
  raw : Raw V A s p c f g k
  m : Spot K → ℤ
  Z : Finset (Spot K)
  S : ℝ
  pos : 0<S
  med : Median (functionPlaces K) m p c A s
  cov : Covers (functionPlaces K) Z p c A s
  scale : A0.scale (functionPlaces K) Z m p c A s=S
  shift : ∑x∈Z, |(m x:ℝ)|≤S
  B : ℕ
  bpos : 0<B
  bound : (B:ℝ)≤200*(factor γ*S)
  vp : ∀i∈V, height (p i).1+height (p i).2≤B
  vc : ∀e∈A, height (c e).1+height (c e).2≤B
  low : Rate V f k 1 (H*B)
  center : Rate A g k 1 (H*B)

attribute [instance] Frame.field Frame.alg Frame.dim

variable [Algebra ℂ F] [IsScalarTower ℂ RF F] [DecidableEq α]

def outlay (h:ℕ) := 16*h+3

omit [DecidableEq α] [FiniteDimensional RF F] in
theorem retained {L:Type} [Field L] [Algebra RF L] [Algebra ℂ L] [IsScalarTower ℂ RF L]
    (w:F→ₐ[RF]L) {x y:F×F} (non:¬∃z:ℂ,algebraMap ℂ F z=chord x y) :
    ¬∃z:ℂ,algebraMap ℂ L z=chord (mapVec w x) (mapVec w y) := by
  rintro ⟨z,hz⟩
  apply non
  refine ⟨z,w.injective ?_⟩
  change w (algebraMap ℂ F z)=w (chord x y)
  rw [IsScalarTower.algebraMap_apply ℂ RF F,w.commutes,←IsScalarTower.algebraMap_apply ℂ RF L,hz]
  simp [chord,mapVec]

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ}
    [Algebra ℂ F] [IsScalarTower ℂ RF F] [DecidableEq α]

set_option maxHeartbeats 2400000 in
theorem back (data:Design A s V γ) (old:Physical A s V P C)
    (match0:Align V A X Y P C v) {i j z:α} {e:E} (hi:i∈V) (hj:j∈V)
    (hz:z∈V) (he:e∈A) (zero:P z=0) (one:jump P C e z=1)
    (non:¬∃c:ℂ,algebraMap ℂ F c=chord (P i) (P j))
    (d:Delivery V A s P C v k (h*original V A P C (chord (P i) (P j)))) :
    Nonempty (Frame V A s X Y k (outlay h) γ) := by
  let w:=d.w
  let Q:=mapVec w ∘ P
  let R:=mapVec w ∘ C
  let : Algebra ℂ d.L := Algebra.compHom d.L (algebraMap ℂ RF)
  have : IsScalarTower ℂ RF d.L := IsScalarTower.of_algebraMap_eq' rfl
  have ph : Physical A s V Q R:=physical_map old w.toRingHom
  have mt : Align V A X Y Q R d.ev:=match0.transfer w.toRingHom d.ev d.same
  have keep := retained w non
  obtain ⟨e',he',u,hu,y,hy,m,nz,t,med,cov,p,g,r,l,b⟩:=standard ph data hi hj keep
  let a:=jump Q R e' u
  let o:=Q y
  let J:=placeAt a o
  let Z:=sites (functionPrincipal d.L) Q R A s
  let S:=A0.scale (functionPlaces d.L) Z m (J ∘ Q) (J ∘ R) A s
  let B:=⌊200*(factor γ*S)⌋₊
  change 1≤2*(factor γ*S) at g
  have bp:0<B:=Nat.le_floor (by push_cast;linarith)
  have bl:(B:ℝ)≤200*(factor γ*S):=Nat.floor_le (by linarith)
  have lv (i) (hi:i∈V) : height (J (Q i)).1+height (J (Q i)).2≤B :=
    pairbound ((l i hi).trans (show factor γ*S ≤ 200*(factor γ*S) by linarith))
  have lc (e) (he:e∈A) : height (J (R e)).1+height (J (R e)).2≤B :=
    pairbound (b e he)
  have z0:Q z=0:=by simp [Q,zero,mapVec]
  have z1:jump Q R e z=1:=by
    simpa only [jump,Q,R,Function.comp_apply,mapVec,map_sub,map_one] using congrArg w one
  obtain ⟨hw,jo,pp,cc⟩:=support_bound (o:=o) nz hz he z0 z1 
    (fun i hi=>by have h:=lv i hi;exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩) (fun i hi=>by have h:=lc i hi;exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩)
  have pay:=cross (P:=P) (C:=C) w d.sc hi hj pp cc
  have al:=mt.place nz (mt.rv y hy) (mt.rv _ (data.ground _ he' hu)) (mt.re _ he') rfl (ph.hit _ he' _ hu)
  exact ⟨⟨d.L,d.ev,d.τ,d.conjugate,d.flip,d.fees,J ∘ Q,J ∘ R,
    (fun t i=>J ∘ d.vert t i),(fun t e=>J ∘ d.edge t e),t,al,d.raw.place nz o,m,Z,S,p,
    med,cov,rfl,r,B,bp,bl,lv,lc,send d.pa d.low pay hw jo,send d.pa d.center pay hw jo⟩⟩

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

variable {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ} {v:F→+*ℂ} [DecidableEq α]

def lifting (D k h:ℕ) :=
  ∀ {F α E:Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    [DecidableEq α] {V:Finset α} {A:Finset E} {s:E→Finset α}
    {P:α→F×F} {C:E→F×F} {f:Duo α F} {g:Duo E F} {B:ℕ},
    Data V A s D → (∀ e∈A,(s e).card=3) →
    Chassis A s V P C B → Raw V A s P C f g k →
    ∀ z:F,0<height z → height z≤B → Lifted V A s P C k (h*B)

theorem anchor [Algebra ℂ F] [IsScalarTower ℂ RF F]
    (up:lifting D k h) (dat:Data V A s D) (d:Design A s V γ)
    (ph:Physical A s V P C) (mt:Align V A X Y P C v)
    (ad:Reflection.Eligible v) (g:∀e∈A,∀i∈s e,∀j∈s e,i≠j→chord (P i) (P j)≠4)
    {f:Duo α F} {b:Duo E F} (raw:Raw V A s P C f b k)
    {i j:α} (hi:i∈V) (hj:j∈V)
    (non:¬∃c:ℂ,algebraMap ℂ F c=chord (P i) (P j)) :
    Nonempty (Frame V A s X Y k (outlay h) γ) := by
  obtain ⟨e,he⟩:=d.links
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<(s e).card by rw [d.three _ he];decide)
  have hv:=d.ground _ he hz
  let a:=jump P C e z
  have nz:a≠0:=(ph.hit _ he _ hz).nz
  let J:=placeAt a (P z)
  let Q:=J ∘ P
  let R:=J ∘ C
  let u:=chord (Q i) (Q j)
  let B:=original V A Q R u
  have orig : Physical A s V Q R := (ph.rotate nz).shift (turn a (P z))
  have ch : Chassis A s V Q R B := by
    refine ⟨orig,?_,fun _ l=>ceiling_short _ _ l (le_trans (le_max_left _ _) (le_max_left _ _)),
      fun _ l=>ceiling_short _ _ l (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    intro r hr x hx y hy ne
    rw [show chord (Q x) (Q y)=chord (P x) (P y) from chord_same nz _ _ _]
    exact g r hr x hx y hy ne
  have no : ¬∃c:ℂ,algebraMap ℂ F c=u := by
    rw [show u=chord (P i) (P j) from chord_same nz _ _ _]
    exact non
  have pu:0<height u:=Nat.pos_of_ne_zero (fun e=>no ((constant_iff F u).mp e))
  obtain ⟨l⟩:=(up dat d.three ch (raw.place nz (P z)) u pu (le_max_right _ _)).deliver ad
  have q:=mt.place nz (mt.rv _ hv) (mt.rv _ hv) (mt.re _ he) rfl (ph.hit _ he _ hz)
  refine back d orig q hi hj hv he ?_ ?_ no l
  · exact sub_self _
  exact (jump_eq a (P z) P C e z).trans (div_self nz)

end
end Erdos104.Anchor

namespace Erdos104.Anchor
open A0 A1 A2 CapScaleVal101 CapVal101 Erdos104Valuation Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Algebra RF F] [FiniteDimensional RF F]
    {α E : Type} {V : Finset α} {A : Finset E} {s : E→Finset α}
    {P : α→F×F} {C : E→F×F} {D B k a b h : ℕ} {γ : ℝ}

theorem finish (γ:ℝ) (pos:0<γ) (k:ℕ) (pk:1<k) : 
    ∃ H:ℕ,0<H ∧ ∀{α E:Type} [DecidableEq α] {V:Finset α}
      {A:Finset E} {s:E→Finset α} {X:α→ℂ × ℂ} {Y:E→ℂ × ℂ},
      Design A s V γ → Physical A s V X Y → M1.sharp s A X → M1.Shape A s X →
      (∀i∈V,(X i).2=Star.star (X i).1) → (∀e∈A,(Y e).2=Star.star (Y e).1) →
      Nonempty (Frame V A s X Y k H γ) := by
  obtain ⟨D,l⟩:=exists_nat_gt (1/γ)
  have pd:0<D:=by exact_mod_cast ((div_pos one_pos pos).trans l)
  have u:1≤(D:ℝ)*γ := ((div_lt_iff₀ pos).mp l).le
  obtain _|k:=k
  · omega
  obtain ⟨h,t⟩ := jet_lift D k (by omega)
  refine ⟨outlay h,by unfold outlay;omega,?_⟩
  intro α E _ V A s X Y d ph sh g r y
  obtain ⟨F,i,a,j,c,m,v,p,q,f,b,ad,fv,fe,pl,off,raw,x,hx,z,hz,no⟩ :=
    M1.realize ph sh g d.links d.ground r pk
  exact anchor (h:=h) t (density d pd u) d pl (beginAt fv fe r y) ad off raw hx hz no

end
end Erdos104.Anchor
