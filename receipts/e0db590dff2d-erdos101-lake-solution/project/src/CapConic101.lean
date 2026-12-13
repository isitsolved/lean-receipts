import CapImplicit101
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

namespace CapConic101
open CapImplicit101 MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {F:Type} [Field F]
abbrev Six (F:Type) := Fin 6 → F

def form (c:Six F) (x y:F) :=
  c 0+c 1*x+c 2*y+c 3*x*x+c 4*x*y+c 5*y*y

def poly (c:Six ℝ) : Poly :=
  C (c 0)+C (c 1)*X false+C (c 2)*X true+C (c 3)*X false*X false+
    C (c 4)*X false*X true+C (c 5)*X true*X true

theorem eval_poly (c:Six ℝ) (x y:ℝ) : ev (poly c) x y=form c x y := by
  simp only [ev,poly,map_add,map_mul,eval_C,eval_X]
  rfl

theorem degree (c:Six ℝ) : (poly c).totalDegree≤2 := by
  have l (a:ℝ) (j:Bool) : (C a*X j).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have q (a:ℝ) (i j:Bool) : (C a*X i*X j).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (l a i) (show (X j:Poly).totalDegree≤1 by simp))
  have plus {P Q:Poly} (h:P.totalDegree≤2) (g:Q.totalDegree≤2) :=
    (totalDegree_add P Q).trans (max_le h g)
  exact plus (plus (plus (plus (plus (by simp) ((l _ _).trans (by decide)))
    ((l _ _).trans (by decide))) (q _ _ _)) (q _ _ _)) (q _ _ _)

theorem poly_ne {c:Six ℝ} (hc:c≠0) : poly c≠0 := by
  intro he
  have h (x y:ℝ) : form c x y=0 := by rw [←eval_poly,he];exact map_zero _
  have h₀:=h 0 0
  have h₁:=h 1 0
  have h₂:=h 0 1
  have h₃:=h (-1) 0
  have h₄:=h 1 1
  have h₅:=h 0 (-1)
  unfold form at h₀ h₁ h₂ h₃ h₄ h₅
  apply hc
  funext i
  change c i=0
  fin_cases i
  · change c 0=0
    linear_combination h₀
  · change c 1=0
    linear_combination (h₁-h₃)/2
  · change c 2=0
    linear_combination (h₂-h₅)/2
  · change c 3=0
    linear_combination (h₁+h₃)/2 - h₀
  · change c 4=0
    linear_combination h₄-h₁-h₂+h₀
  · change c 5=0
    linear_combination (h₂+h₅)/2 - h₀

def mult (m b n d:ℝ) : Six ℝ :=
  ![b*d, m*d+n*b,-b-d,m*n,-m-n,1]

theorem mult_eval (m b n d x y:ℝ) :
    form (mult m b n d) x y=(y-m*x-b)*(y-n*x-d) := by
  simp [form,mult]
  ring

def frame (x y:Fin 5→ℝ) : Six ℝ →ₗ[ℝ] (Fin 5→ℝ) where
  toFun c := fun i=>form c (x i) (y i)
  map_add' := by intro u v;funext i;simp [form];ring
  map_smul' := by intro r u;funext i;simp [form];ring

def Arc (x y:Fin 5→ℝ) :=
  ∀i j k:Fin 5,i≠j→i≠k→j≠k→∀a b:ℝ,y i=a*x i+b→y j=a*x j+b→y k≠a*x k+b

theorem pair (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y)
    (i:Fin 5) (j k:Fin 4) (hjk:j≠k) :
    ∃m b:ℝ,y i-m*x i-b≠0 ∧ y (i.succAbove j)-m*x (i.succAbove j)-b=0 ∧
      y (i.succAbove k)-m*x (i.succAbove k)-b=0 := by
  have hne : i.succAbove j ≠ i.succAbove k :=
    fun h=>hjk (Fin.succAbove_right_injective h)
  let m := (y (i.succAbove j)-y (i.succAbove k))/(x (i.succAbove j)-x (i.succAbove k))
  let b := y (i.succAbove j)-m*x (i.succAbove j)
  have l : y (i.succAbove j)=m*x (i.succAbove j)+b := by unfold b;ring
  have r : y (i.succAbove k)=m*x (i.succAbove k)+b := by
    have e : m*(x (i.succAbove j)-x (i.succAbove k))=y (i.succAbove j)-y (i.succAbove k) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hx.ne hne))
    linear_combination l + e
  have o := ha _ _ i hne (i.succAbove_ne j) (i.succAbove_ne k) m b l r
  exact ⟨m,b,fun h=>o (by linear_combination h),by linear_combination l,by linear_combination r⟩

theorem interpolate (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y) :
    Function.Surjective (frame x y) := by
  intro f
  have single (i:Fin 5) : ∃w:Six ℝ,frame x y w=Pi.single i (f i) := by
    obtain ⟨m,b,l,l₀,l₁⟩:=pair x y hx ha i 0 1 (by decide)
    obtain ⟨n,d,r,r₂,r₃⟩:=pair x y hx ha i 2 3 (by decide)
    let w:=mult m b n d
    have e (j:Fin 5) : frame x y w j=(y j-m*x j-b)*(y j-n*x j-d) := mult_eval _ _ _ _ _ _
    refine ⟨(f i/frame x y w i) • w,?_⟩
    rw [map_smul]
    funext j
    rw [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases h:j=i
    · subst j
      rw [if_pos rfl,div_mul_cancel₀ _ (by rw [e];exact mul_ne_zero l r)]
    rw [if_neg h,e j]
    obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq h
    fin_cases k
    · change _ * ((y (i.succAbove 0)-m*x (i.succAbove 0)-b)*_) = _
      rw [l₀,zero_mul,mul_zero]
    · change _ * ((y (i.succAbove 1)-m*x (i.succAbove 1)-b)*_) = _
      rw [l₁,zero_mul,mul_zero]
    · change _ * (_*(y (i.succAbove 2)-n*x (i.succAbove 2)-d)) = _
      rw [r₂,mul_zero,mul_zero]
    · change _ * (_*(y (i.succAbove 3)-n*x (i.succAbove 3)-d)) = _
      rw [r₃,mul_zero,mul_zero]
  choose w hw using single
  refine ⟨∑i,w i,?_⟩
  rw [map_sum]
  funext j
  simp [hw,Finset.sum_apply,Pi.single_apply]

theorem determine (x y:Fin 5→ℝ) (hx:Function.Injective x) (ha:Arc x y) :
    ∃ f:Poly,f≠0 ∧ f.totalDegree≤2 ∧ ∀ c:Six ℝ,c≠0 →
      (∀i,form c (x i) (y i)=0) → ∀a b,form c a b=0 → ev f a b=0 := by
  have rank := (frame x y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (interpolate x y hx ha),finrank_top,Module.finrank_pi,
    Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at rank
  have one : Module.finrank ℝ (frame x y).ker=1 := by omega
  have : Nontrivial (frame x y).ker := Module.finrank_pos_iff.mp (by rw [one]; decide)
  obtain ⟨u,hu⟩:=exists_ne (0:(frame x y).ker)
  have hu₀ : u.val≠0 := fun e => hu (Subtype.ext e)
  refine ⟨poly u.val,poly_ne hu₀,degree _,?_⟩
  intro c hc he a b h
  let w : (frame x y).ker := ⟨c,LinearMap.mem_ker.mpr (funext he)⟩
  have hw : w≠0 := fun e=>hc (congrArg Subtype.val e)
  obtain ⟨s,hs⟩:=(finrank_eq_one_iff_of_nonzero' w hw).mp one u
  have eq : s • c=u.val := congrArg Subtype.val hs
  rw [eval_poly,←eq]
  simp only [form,Pi.smul_apply,smul_eq_mul] at *
  linear_combination s*h
end
end CapConic101
#print axioms CapConic101.interpolate
#print axioms CapConic101.determine
