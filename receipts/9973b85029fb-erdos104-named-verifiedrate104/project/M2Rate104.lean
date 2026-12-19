import M2Bridge104
import M2Sweep104
import M2Pairs104

/-!
# Unconditional two-curve input on each replacement realization (draft)

All field hypotheses refer to the one concrete complex field. The
physical replacement need not preserve the old curve coefficients.
-/
namespace Erdos104.M2
open Finset Erdos104Expander UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {D : ℕ} {q : ℕ→Key} {c : ℕ→ℕ→Fin 3}
    {X : ℕ→ℕ→Pt ℂ} {C : ℕ→Row ℕ→Pt ℂ}

theorem from_fraction {t a m : ℕ} {ε : ℝ} (he : 0<ε) (ht : 1/ε ≤ (t:ℝ))
    (u : t*a ≤ m^2) : (a:ℝ) ≤ ε*(m:ℝ)^2 := by
  have n : (t:ℝ)*a ≤ (m:ℝ)^2 := by exact_mod_cast u
  have p : 1 ≤ ε*t := (div_le_iff₀' he).mp ht
  calc
    (a:ℝ) = 1*(a:ℝ) := (one_mul _).symm
    _ ≤ (ε*t)*a := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)
    _ = ε*((t:ℝ)*(a:ℝ)) := mul_assoc _ _ _
    _ ≤ ε*(m:ℝ)^2 := mul_le_mul_of_nonneg_left n he.le

set_option exponentiation.threshold 2048 in
theorem physical_sparse (hd : 0<D) (h : ∀ i, Compressed D i (q i))
    (tags : ∀ i, ∀e∈edges (q i), Tags (c i) e)
    (rep : ∀ i, Backing (q i) Triple (X i) (C i))
    (real : ∀ i j, j < (q i).1 → (X i j).2=Concrete.slice.star (X i j).1) :
    TwoSparse q c X := by
  intro r s ne d k ε he
  obtain ⟨M,o⟩ := QE.unconditional Concrete.closed Concrete.large Concrete.nonreal (max d k)
  obtain ⟨t,ht⟩ := exists_nat_gt (1/ε)
  refine ⟨(t*M)^512,?_⟩
  intro i hi A ha B hb
  obtain ⟨f,pf,nf,fa⟩ := ha
  obtain ⟨g,pg,ng,gb⟩ := hb
  let L := bearing (edges (q i)) supp (points (q i)) A ∩
    bearing (edges (q i)) supp (points (q i)) B
  have pos : 0 < (q i).1 := Nat.lt_of_lt_of_le (Nat.succ_pos _) ((h i).large hd)
  have large : (t*M)^512 ≤ (q i).1 := by simpa only [points,Finset.card_range] using hi
  have u := bearing_trace o (h i).toProper pos (rep i) (real i)
    t large (c i) r s ne f g pf nf pg ng L.toList L.nodup_toList
  have b : t*L.toList.length ≤ (q i).1^2 := by
    apply u
    intro e hv
    have mem : e ∈ L := Finset.mem_toList.mp hv
    obtain ⟨ea,eb⟩ := Finset.mem_inter.mp mem
    obtain ⟨e1,x,hx⟩ := Finset.mem_filter.mp ea
    obtain ⟨_,y,hy⟩ := Finset.mem_filter.mp eb
    have em : e∈edges (q i) := (Finset.mem_filter.mp e1).1
    obtain ⟨x1,x2⟩ := Finset.mem_inter.mp hx
    obtain ⟨y1,y2⟩ := Finset.mem_inter.mp hy
    rw [fa] at x2
    rw [gb] at y2
    exact ⟨mem_edges.mp em,tags _ _ em,
      ⟨x,(mem_supp e x).mp x1,(Finset.mem_filter.mp x2).2⟩,
      ⟨y,(mem_supp e y).mp y1,(Finset.mem_filter.mp y2).2⟩⟩
  rw [Finset.length_toList] at b
  simpa only [L, points, Finset.card_range] using from_fraction he ht.le b

theorem physical_select (hd : 0<D) (h : ∀ i, Compressed D i (q i))
    (tags : ∀ i, ∀e∈edges (q i), Tags (c i) e)
    (rep : ∀ i, Backing (q i) Triple (X i) (C i))
    (real : ∀ i j, j < (q i).1 → (X i j).2=Concrete.slice.star (X i j).1) :
    ∃ γ p idx W K, (∀ n,idx n < idx (n+1)) ∧ Selected q c X γ p idx W K := by
  obtain ⟨γ,p,j,U,A,z⟩ := select_fixed hd h tags (physical_sparse hd h tags rep real)
  obtain ⟨f,_,_,inc,g⟩ := z.increasing h
  exact ⟨γ,p,j ∘ f,U ∘ f,A ∘ f,inc,g⟩

end
end Erdos104.M2
