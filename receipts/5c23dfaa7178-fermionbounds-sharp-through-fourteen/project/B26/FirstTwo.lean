import B26.Ordering

/-!
The first two nonzero terms of the descending contraction sum when
contraction by the entire odd form vanishes. Compare the second array
with the antisymmetrization of single creations from the first array.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q k r : ℕ} {x y : State ι} {D : ℝ}

lemma cut_pull (hy : Degree (k+1) y) (hk : Even k) (x u : State ι) :
    ∑ i, ip u (ann i (rightCut (ann i y) x)) =
      ((k+1:ℕ):ℝ) * ip u (rightCut y x) := by
  have e (i : ι) : wedge (ann i y) (cre i u) = wedge (cre i (ann i y)) u := by
    rw [cre_wedge_r (ann_deg hy i),hk.neg_one_pow,one_smul,cre_wedge_l]
  simp_rw [← adjoint, cut_adjoint, e]
  rw [← ip_sum,← wedge_lsum,number hy,wedge_singleL,ip_smul]

lemma double_cre (k : ℕ) (U : ι → State ι) (hu : ∀ i, Degree k (U i))
    (h0 : ∀ u, ∑ i, ip u (ann i (U i)) = 0) :
    ∑ i, ∑ j, Fock.sq ((-1:ℝ) • cre i (U j) + cre j (U i)) =
      2 * ((Fintype.card ι:ℝ)-k-1) * ∑ i, Fock.sq (U i) := by
  have cross (i j : ι) : ip (cre i (U j)) (cre j (U i)) =
      (if i=j then Fock.sq (U j) else 0) - ip (ann j (U j)) (ann i (U i)) := by
    have e := congrArg (fun z => ip z (U j)) (car_index i j (U i))
    simp only [ip_add,adjoint,ip_comm (ann i (cre j (U i))) (U j),
      ip_comm (ann i (U i))] at e
    rw [adjoint]
    split
    next h => subst i; rw [if_pos rfl] at e; unfold Fock.sq; linarith only [e]
    next h => rw [if_neg h] at e; simp only [ip,Pi.zero_apply,map_zero,zero_mul,
      Complex.zero_re,sum_const_zero] at *; linarith only [e]
  have s1 : ∑ i, ∑ j, ip (cre i (U j)) (cre j (U i)) = ∑ i, Fock.sq (U i) := by
    rw [sum_comm]
    simp_rw [cross,sum_sub_distrib,h0]
    simp
  have s2 : ∑ i, ∑ j, Fock.sq (cre j (U i)) =
      ((Fintype.card ι:ℝ)-k) * ∑ i, Fock.sq (U i) := by
    simp_rw [fun i => cre_trace (hu i), mul_sum]
  have s3 : ∑ i, ∑ j, Fock.sq (cre i (U j)) =
      ((Fintype.card ι:ℝ)-k) * ∑ i, Fock.sq (U i) := by rw [sum_comm]; exact s2
  simp only [sq_expand, sum_add_distrib, ← sum_mul, ← mul_sum, s1,s2,s3]
  ring

lemma double_join (hy : Degree (k+1) y) (hk : Even k) (hne : k ≠ 0) (x : State ι) :
    ∑ i, ∑ j, ip ((-1:ℝ) • cre i (rightCut (ann j y) x) +
      cre j (rightCut (ann i y) x)) (rightCut (ann j (ann i y)) x) =
      -(2*k) * cutOverlap x y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hd : Odd d := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hk; omega
  let L (i j : ι) := ip (cre j (rightCut (ann i y) x)) (rightCut (ann j (ann i y)) x)
  have e (i j : ι) : ip (cre i (rightCut (ann j y) x)) (rightCut (ann j (ann i y)) x) =
      -L j i := by
    unfold L
    rw [cut_adjoint,cut_adjoint,eq_neg_of_add_eq_zero_left (ann_anti j i y),
      ← neg_one_smul ℝ, wedge_singleL, ip_smul, neg_one_mul]
  have row (i : ι) : ∑ j, L i j = -((d+1:ℕ):ℝ) * Fock.sq (rightCut (ann i y) x) := by
    unfold L
    simp_rw [cut_adjoint,fun j => cre_wedge_r (ann_deg (ann_deg hy i) j) j, hd.neg_one_pow, ip_smul, ← cre_wedge_l, ← mul_sum]
    rw [← ip_sum, ← wedge_lsum, number (ann_deg hy i), wedge_singleL, ip_smul,
      ← cut_adjoint, ← mul_assoc, neg_one_mul]
    rfl
  have tot : ∑ i, ∑ j, L i j = -((d+1:ℕ):ℝ) * cutOverlap x y := by
    simp_rw [row, cutOverlap, mul_sum]
  have rev : ∑ i, ∑ j, L j i = -((d+1:ℕ):ℝ) * cutOverlap x y := by rw [sum_comm]; exact tot
  simp only [ip_add,ip_smul,e,neg_one_mul,neg_neg]
  change ∑ i, ∑ j, (L j i + L i j) = _
  simp only [sum_add_distrib,tot,rev]
  ring

theorem first_two (hy : Degree (k+1) y) (hx : Degree p x) (hk : Even k)
    (hp : k ≤ p) (hd : Fintype.card ι = k+1+p+r) (hz : rightCut y x = 0) :
    2*(k:ℝ)^2 * cutOverlap x y ≤ (r+2*(k:ℝ)) * ordered 2 y y x x := by
  by_cases hne : k = 0
  · subst k
    simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (ordered_nn 2 y x)
  let U (i : ι) := rightCut (ann i y) x
  let W (i j : ι) := (-1:ℝ) • cre i (U j) + cre j (U i)
  let V (i j : ι) := rightCut (ann j (ann i y)) x
  have hu (i : ι) : Degree (p-k) (U i) :=
    rightCut_degree (ann_deg hy i) (by rw [Nat.add_sub_of_le hp]; exact hx)
  have h0 (u : State ι) : ∑ i, ip u (ann i (U i)) = 0 := by
    unfold U
    rw [cut_pull hy hk, hz]
    simp [ip]
  have hww : ∑ i, ∑ j, Fock.sq (W i j) = 2 * ((r:ℝ)+2*k) * cutOverlap x y := by
    unfold W
    rw [double_cre _ U hu h0,hd,Nat.cast_sub hp]
    have e : ((k+1+p+r:ℕ):ℝ) - (p-k) - 1 = r+2*(k:ℝ) := by push_cast; ring
    rw [e]
    rfl
  have hwv : ∑ i, ∑ j, ip (W i j) (V i j) = -(2*k) * cutOverlap x y := double_join hy hk hne x
  have hvv : ∑ i, ∑ j, Fock.sq (V i j) = ordered 2 y y x x := by
    simp only [ordered, ← cut_adjoint, Fock.sq, V]
  let t := (r:ℝ) + 2*k
  have hnn : 0 ≤ ∑ i, ∑ j, Fock.sq ((k:ℝ) • W i j + t • V i j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nn _
  have hmul (i j : ι) : ip (W i j) (t • V i j) = t * ip (W i j) (V i j) := by
    rw [ip_comm,ip_smul,ip_comm]
  simp only [sq_expand,sq_scale,hmul,sum_add_distrib,← sum_mul,← mul_sum,hww,hwv,hvv] at hnn
  have hkpos : 0 < k := Nat.pos_of_ne_zero hne
  have hpos : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ hpos
  unfold t at *
  linarith only [hnn]

theorem Worst.first_two (h : Worst (k+1) p r y x D) (hk : Even k) (hp : k ≤ p) :
    2*(k:ℝ)^2 * cutOverlap x y ≤ (r+2*(k:ℝ)) * ordered 2 y y x x :=
  Color.first_two h.dx h.dy hk hp h.dim (h.orthogonal (Nat.odd_iff.mp hk.add_one))

end
end B26.Color
