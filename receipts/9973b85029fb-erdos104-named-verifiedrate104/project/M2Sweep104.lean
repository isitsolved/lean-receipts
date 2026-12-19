import M2Labels104
import Erdos104Sweep

/-!
# Genuine-sample bridge (draft; depends on the pinned Mathlib build)

Erdos104Sweep is the assembled Sweep+ExactInput file, not the old
partial sweep and not the separate RawBatch (already contained).
A test family only sees the three *ordered* point slots. Budget is
the one remaining geometric zero-count hypothesis at this boundary.
-/
namespace Erdos104.M2
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4.QE.Concrete
open scoped Classical
noncomputable section

abbrev Point104 := EuclideanSpace ℝ (Fin 2)
abbrev Tests104 := ℕ → Point104 → Point104 → Point104 → Prop

def accept (T : Tests104) (j : ℕ) (x y z o : Point104) :=
  dist x o = 1 ∧ dist y o = 1 ∧ dist z o = 1 ∧ T j x y z

def Budget (T : Tests104) :=
  ∀ D₀ : ℕ, 0 < D₀ → ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Finset Point104, P.card = n →
    ∀ H : P→P→P→Prop, ∀ J : Realization ℂ H,
    T4.QE.Table J slice n → Extract.Actual plane J →
      ∃ s : Finset (Row P), s ⊆ Sweep.records H ∧
        (2*D₀)*((Sweep.records H) \ s).card ≤ n^2 ∧
        ∀ e∈s, T j e.1.val e.2.1.val e.2.2.val

theorem physical_cell {P : Finset Point104} {H : P→P→P→Prop} {n D i : ℕ}
    (J : Realization ℂ H) (tb : T4.QE.Table J slice n) (a : Extract.Actual plane J)
    (s : Finset (Row P)) (sub : s ⊆ Sweep.records H)
    (cp : P.card = n) (dense : n^2 ≤ D*s.card)
    (hd : 0<D) (hi : span D i ≤ n) (T : Tests104) (j : ℕ)
    (ok : ∀ e∈s,T j e.1.val e.2.1.val e.2.2.val) :
    ∃ q∈keys (2*span D i), Compressed D i q ∧ Realized q (accept T j) := by
  classical
  have keep (t : Row P) (ht : t∈s) : H t.1 t.2.1 t.2.2 :=
    (Finset.mem_filter.mp (sub ht)).2
  have lo : 128*D ≤ span D i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hk : 0 < span D i := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hd) lo
  obtain ⟨U,cap,w,inc,low,c,role⟩ := Sweep.disjoint_cell J a s keep cp dense hk lo hi
  let C : Row P → Point104 := fun t => Function.invFun plane (J.c t.1 t.2.1 t.2.2)
  have phys (t : Row P) (ht : t∈w.toList) :
      J.c t.1 t.2.1 t.2.2 = plane (C t) ∧
      accept T j t.1.val t.2.1.val t.2.2.val (C t) := by
    have mem := inc (Finset.mem_toList.mp ht)
    obtain ⟨o,hc,x,y,z⟩ := a.2.2.2 _ _ _ (keep _ mem)
    have eq : C t = o.val.center := by
      unfold C
      rw [hc]
      exact Function.leftInverse_invFun plane_injective _
    rw [eq]
    exact ⟨hc,(EuclideanGeometry.mem_sphere.mp x).trans o.property.1,
      (EuclideanGeometry.mem_sphere.mp y).trans o.property.1,
      (EuclideanGeometry.mem_sphere.mp z).trans o.property.1,ok t mem⟩
  have lat : Rows H := ⟨tb.lat.x,tb.lat.y,tb.lat.z⟩
  refine from_cell lat U.toList w.toList U.nodup_toList w.nodup_toList hd
    (by rwa [Finset.length_toList]) (by rwa [Finset.length_toList]) c ?_
    (accept T j) (fun x => x.val) C (fun _ _ e => Subtype.ext e) ?_
    (fun t ht => (phys t ht).2)
  · intro e he
    obtain ⟨colors,mem,x,y,z⟩ := role e (Finset.mem_toList.mp he)
    exact ⟨mem,colors,Finset.mem_toList.mpr x,Finset.mem_toList.mpr y,Finset.mem_toList.mpr z⟩
  · intro e he t ht eq
    have ce := (phys e he).1.trans ((congrArg plane eq).trans (phys t ht).1.symm)
    obtain ⟨x,y,z⟩ := J.distinct _ _ _ _ _ _
      (keep _ (inc (Finset.mem_toList.mp he))) (keep _ (inc (Finset.mem_toList.mp ht))) ce
    exact Prod.ext x (Prod.ext y z)

/-- Fix the parent loss *before* the pattern scale and the finite
tests. The ambient n may grow with the tests even at fixed i. -/
theorem physical_stages (bad : ¬ Extract.target) (T : Tests104) (loss : Budget T) :
    ∃ D : ℕ, 0<D ∧ ∀ i j : ℕ,
      ∃ q∈keys (2*span D i), Compressed D i q ∧ Realized q (accept T j) := by
  classical
  obtain ⟨D₀,hd,h⟩ := Extract.actualDense bad
  have hD : 0 < 2*D₀ := Nat.mul_pos (by decide) hd
  refine ⟨2*D₀,hD,fun i j => ?_⟩
  obtain ⟨N,large⟩ := loss D₀ hd j
  obtain ⟨n,gt,P,cp,H,J,tb,a,l,nd,full,_,dense⟩ := h (max N (span (2*D₀) i))
  have hn := Nat.le_of_lt gt
  have lo := Nat.le_trans (Nat.le_max_left _ _) hn
  have hi := Nat.le_trans (Nat.le_max_right _ _) hn
  obtain ⟨s,sub,count,ok⟩ := large n lo P cp H J tb a
  rw [← Sweep.records_eq H l nd full] at dense
  have cover : (Sweep.records H).card ≤ s.card + ((Sweep.records H) \ s).card :=
    Nat.le_of_eq ((Finset.card_sdiff_add_card_eq_card sub).symm.trans (Nat.add_comm _ _))
  exact physical_cell J tb a s sub cp (Nat.le_of_lt (survivors_one dense cover count)) hD hi T j ok

/-- The outer scale index i and the inner avoidance stage j must
not be exchanged. No identification of realizations for different j. -/
theorem physical_patterns (bad : ¬ Extract.target) (T : Tests104) (loss : Budget T)
    (mono : ∀ k l, k≤l → ∀ x y z, T l x y z → T k x y z) :
    ∃ D : ℕ, 0<D ∧ ∀ i : ℕ, ∃ q, Compressed D i q ∧
      ∀ j : ℕ, Realized q (accept T j) := by
  obtain ⟨D,h,g⟩ := physical_stages bad T loss
  refine ⟨D,h,fun i => nested (accept T) (g i) ?_⟩
  rintro k l kl x y z o ⟨a,b,c,d⟩
  exact ⟨a,b,c,mono k l kl x y z d⟩

end
end Erdos104.M2
