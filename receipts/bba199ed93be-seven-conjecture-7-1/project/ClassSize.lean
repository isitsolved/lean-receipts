import InternalPairs
import ResidualCharge

/-!
In both ranges of Conjecture 35, for R ≥ 10, every nonempty
degree class of every candidate graph has at least d+1 vertices.
No restriction is placed on the number of distinct degrees.
-/

noncomputable section
namespace Prizmic

def degreeClass (n d : ℕ) (E : Edges) : List ℕ := low (d+1) E (List.range n)

theorem degreeClass_mem {n d v : ℕ} {E : Edges} (hv : v < n) :
    v ∈ degreeClass n d E ↔ degree E v = d := by
  simpa [degreeClass] using low_mem (R:=d+1) (E:=E) hv

theorem degreeClass_volume (n d : ℕ) (E : Edges) :
    volume (degreeClass n d E) E = d*(degreeClass n d E).length := by
  simpa [degreeClass] using low_volume (d+1) E (List.range n)

theorem class_reserve (R d n : ℕ) (E es : Edges)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (boundary (degreeClass n d E) es : ℝ)*stepCost R d ≤
      aggregate R (d-1) (es.map fun p => (degree E p.1, degree E p.2)) := by
  induction es with
  | nil => simp [boundary,aggregate]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hxy,hy⟩ : x < y ∧ y < n := he (x,y) (by simp)
    have hx := Nat.lt_trans hxy hy
    specialize ih (fun q hq => he q (by simp [hq]))
    rw [boundary, Nat.cast_add, add_mul, List.map_cons]
    apply add_le_add _ ih
    simp only [degreeClass_mem hx, degreeClass_mem hy]
    split
    · simpa using reserve_nonneg R (d-1) (degree E x) (degree E y)
    · next h => simpa using reserve_at_class R h

theorem below_average {n m R : ℕ} {E : Edges} (hv : Valid n m E)
    (ha : 2*m < (R+1)*n) : ∃ v < n, degree E v ≤ R := by
  by_contra! h
  have hvol : ∀ vs : List ℕ, (∀ v ∈ vs, v < n) → (R+1)*vs.length ≤ volume vs E := by
    intro vs
    induction vs with
    | nil => simp [volume]
    | cons v vs ih =>
      intro hvs
      specialize ih (fun y hy => hvs y (by simp [hy]))
      have hv' := h v (hvs v (by simp))
      simp only [volume,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
      omega
  specialize hvol (List.range n) (fun _ hm => List.mem_range.mp hm)
  rw [handshake hv.2.2.1,hv.1,List.length_range] at hvol
  omega

theorem large_degree_class {n m R d : ℕ} {E : Edges} (hR : 10 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R)
    (hm : n < m) (ha : 2*m < (R+1)*n) (hpos : 0 < (degreeClass n d E).length) :
    d+1 ≤ (degreeClass n d E).length := by
  obtain ⟨x,hx,hxd⟩ := below_average hv ha
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos hpos
  have hyn : y < n := List.mem_range.mp (List.mem_filter.mp hy).1
  have hyd := (degreeClass_mem hyn).mp hy
  have hd : 1 ≤ d := by
    have := minimum_degree hR hv hc hm hyn
    omega
  have hu := aggregate_small hR hv hc (hv.2.2.2 x hx y hyn) hxd hyd hd
  by_contra! hs
  have hn : (degreeClass n d E).Nodup := List.Pairwise.filter _ List.nodup_range
  have hb := boundary_small_set hv hn (degreeClass_volume n d E) hpos (by omega)
  have hb' : (d:ℝ) ≤ (boundary (degreeClass n d E) E : ℝ) := by exact_mod_cast hb
  have hl := (mul_le_mul_of_nonneg_right hb' (step_nonneg R d)).trans
    (class_reserve R d n E E hv.2.2.1)
  exact hu.not_ge hl

theorem range_average {n m R r s : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)) :
    n < m ∧ 2*m < (R+1)*n := by
  have hr : 5 ≤ r := by
    unfold EvenRange OddRange at h
    omega
  have h₁ := Nat.mul_le_mul_right n hr
  rcases h with ⟨he,rfl⟩ | ⟨ho,rfl⟩
  · unfold EvenRange at he
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · unfold OddRange at ho
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
    omega

theorem all_degree_classes_large {n m R r s : ℕ} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hR : 10 ≤ R) (hv : Valid n m E) (hc : dso E ≤ predicted m R) :
    ∀ v < n, 3 ≤ degree E v ∧
      degree E v+1 ≤ (degreeClass n (degree E v) E).length := by
  obtain ⟨hm,ha⟩ := range_average h
  intro v hvl
  exact ⟨minimum_degree hR hv hc hm hvl,
    large_degree_class hR hv hc hm ha
      (List.length_pos_of_mem ((degreeClass_mem hvl).mpr rfl))⟩

end Prizmic
end

#print axioms Prizmic.large_degree_class
#print axioms Prizmic.all_degree_classes_large
