import PathMinimum
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum

open PowerSeries Finset

noncomputable section
namespace ASMPath
set_option maxHeartbeats 3200000

/-! The color polynomial and the ordinary generating series of indexed embeddings. -/

instance : Fintype Color :=
  ⟨{.ab,.ac,.db,.dc},by intro c; cases c <;> simp⟩

instance (N w) : Fintype (Coloring N w) := by
  classical
  unfold Coloring
  infer_instance

/-- Four nonnegative coordinates, including the empty type at negative mass. -/
def Extras (m : ℤ) := {x : V // Valid m x}

def extraEquiv (k : ℕ) : Extras k ≃ {f : Fin 4 → ℕ // ∑ i, f i = k} where
  toFun x := ⟨![x.val.a.toNat,x.val.b.toNat,x.val.c.toNat,x.val.d.toNat],by
    have h := x.property
    simp [Fin.sum_univ_four]
    simp only [Valid,mass] at h
    omega⟩
  invFun f := ⟨⟨f.val 0,f.val 1,f.val 2,f.val 3⟩,by
    have h := f.property
    rw [Fin.sum_univ_four] at h
    simp only [Valid,mass]
    omega⟩
  left_inv := by
    intro x
    have h := x.property
    simp only [Valid] at h
    apply Subtype.ext
    apply ASMPath.ext <;> simp <;> omega
  right_inv := by
    intro f
    apply Subtype.ext
    funext i
    revert i
    simp [Fin.forall_fin_succ]

def extraSym (k : ℕ) : Extras k ≃ Sym (Fin 4) k :=
  (extraEquiv k).trans (Sym.equivNatSumOfFintype (Fin 4) k).symm

theorem extras_empty {m : ℤ} (h : m < 0) : IsEmpty (Extras m) := by
  constructor
  intro x
  have hx := x.property
  simp only [Valid,mass] at hx
  omega

instance (m : ℤ) : Fintype (Extras m) := by
  by_cases h : m < 0
  · exact ⟨∅,fun x => False.elim ((extras_empty h).false x)⟩
  · rw [show m = (m.toNat:ℤ) by omega]
    exact Fintype.ofEquiv _ (extraSym m.toNat).symm

theorem extras_card (k : ℕ) : Fintype.card (Extras k) = (3+k).choose 3 := by
  rw [Fintype.card_congr (extraSym k),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show 4+k-1 = 3+k by omega,← Nat.choose_symm (show k ≤ 3+k by omega)]
  simp

def pathsEquiv (N m w) : Indexed N m w ≃ Σ c : Coloring N w, Extras (m - cost c) :=
  (Equiv.ofBijective encode ⟨fun _ _ => encode_injective _ _,encode_surjective⟩).symm.trans
    { toFun := fun t => ⟨t.val.1,⟨t.val.2,t.property⟩⟩
      invFun := fun t => ⟨(t.1,t.2.val),t.2.property⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }

instance (N m w) : Fintype (Indexed N m w) :=
  Fintype.ofEquiv _ (pathsEquiv N m w).symm

theorem count_indexed (N : ℕ) (w : ℕ → Bool) (m : ℕ) :
    Fintype.card (Indexed N m w) = ∑ c : Coloring N w,
      if (cost c).toNat ≤ m then (3 + (m - (cost c).toNat)).choose 3 else 0 := by
  rw [Fintype.card_congr (pathsEquiv N m w),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  have hc := cost_nonneg c
  split
  · rw [show (m:ℤ) - cost c = ((m - (cost c).toNat:ℕ):ℤ) by omega,extras_card]
  · exact Fintype.card_eq_zero_iff.mpr (extras_empty (by omega))

def weightPolynomial (N : ℕ) (w : ℕ → Bool) : ℤ⟦X⟧ :=
  ∑ c : Coloring N w, X ^ (cost c).toNat

def embeddingSeries (N : ℕ) (w : ℕ → Bool) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m : ℕ => (Fintype.card (Indexed N m w) : ℤ)

/-- The coefficient of degree m counts embeddings at order m+2. -/
theorem embedding_series (N : ℕ) (w : ℕ → Bool) :
    embeddingSeries N w = weightPolynomial N w * (invOneSubPow ℤ 4).val := by
  apply PowerSeries.ext
  intro m
  unfold embeddingSeries weightPolynomial
  rw [coeff_mk,count_indexed,Finset.sum_mul,map_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [coeff_X_pow_mul',invOneSubPow_val_succ_eq_mk_add_choose ℤ 3,coeff_mk]
  split <;> simp

theorem generating_function (N : ℕ) (w : ℕ → Bool) :
    embeddingSeries N w * (1-X)^4 = weightPolynomial N w := by
  rw [embedding_series,← invOneSubPow_inv_eq_one_sub_pow ℤ 4,mul_assoc,
    Units.val_inv,mul_one]

#print axioms count_indexed
#print axioms generating_function

end ASMPath

