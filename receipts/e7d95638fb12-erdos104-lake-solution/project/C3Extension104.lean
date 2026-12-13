import C3Transfer104
import OrderDet104
import C3Fraction104
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Extension of the coefficient field only. Adjoining an independent
Gauss variable first avoids a special case for the trivial absolute value. -/
namespace Erdos104C3
open UniformSpace Polynomial
noncomputable section

universe u
variable {K : Type u} [Field K] {g : Gauge K}

theorem Gauge.coefExtension (g : Gauge K) (cl : g.clean) :
    ∃ (F : Type u) (_ : Field F) (v : Gauge F) (f : K →+* F),
      (∀ x, v.v (f x) = g.v x) ∧ ∀ x : F, ∃ y, y*y=x := by
  let L := FractionRing K[X]
  obtain ⟨G,h⟩ := (g.poly (-1)).extend L
  let j := algebraMap K[X] L
  let : NormedField L := G.v.toNormedField
  have embed (p : K[X]) : ‖j p‖ = (g.poly (-1)).v p := h p
  let T := Completion L
  have nt : ∃ x : T, 1 < ‖x‖ := by
    refine ⟨↑(j X),?_⟩
    rw [Completion.norm_coe,embed,g.xval,←Real.exp_zero,Real.exp_lt_exp]
    norm_num
  let : NontriviallyNormedField T := ⟨nt⟩
  let : IsUltrametricDist T := by
    apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
    intro n
    have i : (n:T) = ↑(j (n:K[X])) := by
      exact (map_natCast (Completion.coeRingHom.comp j) n).symm
    rw [i,Completion.norm_coe,embed]
    exact (cl.poly _).nat n
  let F := AlgebraicClosure T
  let : NormedField F := spectralNorm.normedField T F
  let v : Gauge F := ⟨NormedField.toAbsoluteValue F,isNonarchimedean_spectralNorm (K:=T) (L:=F)⟩
  let f : K →+* F := (algebraMap T F).comp
    (Completion.coeRingHom.comp (j.comp C))
  refine ⟨F,inferInstance,v,f,?_,?_⟩
  · intro x
    change spectralNorm T F (algebraMap T F (↑(j (C x)))) = _
    rw [spectralNorm_extends,Completion.norm_coe,embed,g.const]
  intro x
  obtain ⟨y,r⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  exact ⟨y,by rwa [sq] at r⟩

open Erdos104.OrderDet

def constants (v : LocalOrder K) :=
  ∀ m n : ℕ, m ≠ n → ((m:K)-n) ≠ 0 ∧ v.ord ((m:K)-n) = 0

open scoped Classical

def size (v : LocalOrder K) (x : K) : ℝ :=
  if x=0 then 0 else Real.exp (-(v.ord x:ℝ))

theorem size_nonneg (v : LocalOrder K) (x : K) : 0 ≤ size v x := by
  unfold size
  split <;> positivity

theorem size_eq (v : LocalOrder K) (x : K) : size v x = 0 ↔ x = 0 := by
  simp [size,Real.exp_ne_zero]

theorem size_mul (v : LocalOrder K) (x y : K) : size v (x*y) = size v x * size v y := by
  obtain rfl|hx := eq_or_ne x 0
  · simp [size]
  obtain rfl|hy := eq_or_ne y 0
  · simp [size]
  simp only [size,if_neg hx,if_neg hy,if_neg (mul_ne_zero hx hy),v.mul hx hy,
    Int.cast_add,neg_add,Real.exp_add]

theorem size_ultra (v : LocalOrder K) : IsNonarchimedean (size v) := by
  intro x y
  obtain rfl|hx := eq_or_ne x 0
  · rw [zero_add];exact le_max_right _ _
  obtain rfl|hy := eq_or_ne y 0
  · rw [add_zero];exact le_max_left _ _
  by_cases hz : x+y=0
  · rw [(size_eq v _).mpr hz]
    exact (size_nonneg _ _).trans (le_max_left _ _)
  simp only [size,if_neg hx,if_neg hy,if_neg hz,le_max_iff,Real.exp_le_exp,
    neg_le_neg_iff,Int.cast_le]
  exact min_le_iff.mp (v.add hx hy hz)

def ofOrder (v : LocalOrder K) : Gauge K where
  v := ⟨⟨size v,size_mul v⟩,size_nonneg v,size_eq v,
    fun x y => (size_ultra v x y).trans (max_le (le_add_of_nonneg_right (size_nonneg _ _))
      (le_add_of_nonneg_left (size_nonneg _ _)))⟩
  ultra := size_ultra v

theorem ofOrder_iff {v : LocalOrder K} {a : ℝ} {x : K} :
    (ofOrder v).high a x ↔ v.filter.high a x := by
  change size v x ≤ _ ↔ x=0 ∨ _
  by_cases h : x=0
  · simp [size,h,(Real.exp_pos _).le]
  rw [size,if_neg h,Real.exp_le_exp,neg_le_neg_iff,or_iff_right h]

theorem constants.coefficients {v : LocalOrder K} (h : constants v) :
    ∃ (F : Type u) (_ : Field F) (w : Gauge F) (f : K →+* F),
      w.clean ∧ (∀ x : F, ∃ y, y*y=x) ∧
      ∀ (a : ℝ) (x : K), w.high a (f x) ↔ v.filter.high a x := by
  have c : (ofOrder v).clean := by
    intro m n t
    obtain ⟨ne,p⟩ := h m n t
    change size v ((m:K)-n) = 1
    simp [size,ne,p]
  obtain ⟨F,inst,w,f,k,s⟩ := (ofOrder v).coefExtension c
  refine ⟨F,inst,w,f,?_,s,?_⟩
  · intro m n t
    rw [←map_natCast f m,←map_natCast f n,←map_sub,k]
    exact c m n t
  intro a x
  rw [←ofOrder_iff,Gauge.high,Gauge.high,k]

def Convolution (k : ℕ) (p c : ℕ → K × K) : Prop :=
  ∀ i < k, (∑ j ∈ Finset.range (i+1),
    ((p j).1-(c j).1)*((p (i-j)).2-(c (i-j)).2)) = if i=0 then 1 else 0

end
end Erdos104C3
