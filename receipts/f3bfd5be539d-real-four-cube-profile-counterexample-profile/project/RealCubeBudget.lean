import RealCubeParity

namespace RealCube
noncomputable section
open scoped Classical

def beta (n : ℕ) := [0,2,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8][n]?.getD 0
def fee (b t : ℕ) := if t=0 then 0 else price 4 t + 1 - b

private theorem beta_table : ∀ n : Fin 17, 7 ≤ (n:ℕ) → 2 ≤ beta n ∧ beta n ≤ 8 := by decide +kernel
private theorem prod_table : ∀ n : Fin 17, ∀ x y : Fin 8, (n:ℕ) ≤ x.val*y.val → beta n ≤ (x:ℕ)+y := by decide +kernel
private theorem fee_table : ∀ b : Fin 9, ∀ i j : Fin 17, (i:ℕ)+j ≤ 16 →
    fee b (i+j : ℕ) ≤ fee b i + fee b j := by decide +kernel
private theorem price_positive : ∀ i : Fin 17, 0 < (i:ℕ) → 16 ≤ price 4 i := by decide +kernel

theorem beta_product {r x y : ℕ} (hr : 7≤r) (rr : r≤16) (hxy : r≤x*y) : beta r ≤ x+y := by
  have upper := (beta_table ⟨r,by omega⟩ hr).2
  change beta r ≤ 8 at upper
  by_cases small : x+y<8
  · exact prod_table ⟨r,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ hxy
  · omega

theorem sum_fee {α : Type} (T : Finset α) (n : α → ℕ) {b : ℕ} (bh : b ≤ 8)
    (bound : ∑ i∈T,n i ≤ 16) : fee b (∑ i∈T,n i) ≤ ∑ i∈T,fee b (n i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [fee]
  | @insert i T hn ih =>
    rw [Finset.sum_insert hn] at bound ⊢
    rw [Finset.sum_insert hn]
    have sub := ih (by omega)
    have step := fee_table ⟨b,by omega⟩ ⟨n i,by omega⟩ ⟨∑ j∈T,n j,by omega⟩ bound
    change fee b (n i+ ∑ j∈T,n j) ≤ fee b (n i) + fee b (∑ j∈T,n j) at step
    omega

private theorem local_cost {r s t x y : ℕ} (hr : 7≤r) (rr : r≤16)
    (ns : s≤16) (nt : t≤16) (prod : r≤x*y) (xs : price 4 s ≤ x) (yt : price 4 t ≤ y) :
    beta r + (fee (beta r) s + fee (beta r) t) ≤ x+y := by
  have β := beta_table ⟨r,by omega⟩ hr
  change 2 ≤ beta r ∧ beta r ≤ 8 at β
  have px : x≠0 := fun e => by rw [e,Nat.zero_mul] at prod; omega
  have py : y≠0 := fun e => by rw [e,Nat.mul_zero] at prod; omega
  by_cases zs : s=0 <;> by_cases zt : t=0
  · simpa [zs,zt,fee] using beta_product hr rr prod
  · have pt := price_positive ⟨t,by omega⟩ (show 0<t by omega)
    change 16≤price 4 t at pt
    simp [fee,zs,zt]; omega
  · have ps := price_positive ⟨s,by omega⟩ (show 0<s by omega)
    change 16≤price 4 s at ps
    simp [fee,zs,zt]; omega
  · have ps := price_positive ⟨s,by omega⟩ (show 0<s by omega)
    have pt := price_positive ⟨t,by omega⟩ (show 0<t by omega)
    change 16≤price 4 s at ps; change 16≤price 4 t at pt
    simp only [fee,if_neg zs,if_neg zt]; omega

theorem sum_flip (f : Mask 4 → ℕ) : ∑ p, f (flip p) = ∑ p,f p := by
  have hh (p : Mask 4) : flip (flip p) = p := by funext i; simp [flip]
  exact Finset.sum_nbij' flip flip (by simp) (by simp) (fun p _ => hh p) (fun p _ => hh p) (fun _ _ => rfl)

theorem sum_colors (S : Host) (h : ℝ) : ∑ p : Mask 4,(colorCell S h p).card = S.card :=
  (Finset.card_eq_sum_card_fiberwise (f := color 4 h) (fun _ _ => Finset.mem_univ _)).symm

/-- The parity bound holds even when the real anchors occupy several lattice cosets. -/
theorem parity_budget (S A B : Host) {h : ℝ} (hh : 0<h)
    (units : expansion 4 h A ⊆ S) (doubles : expansion 4 (2*h) B ⊆ S)
    (lo : 7 ≤ A.card) (hi : A.card ≤ 16) (nonempty : 0<B.card) (few : B.card≤16) :
    price 4 B.card + 1 + 7*beta A.card ≤ S.card := by
  let n (p : Mask 4) := (colorCell B h p).card
  let v (p : Mask 4) := (colorCell S h p).card
  let f (p : Mask 4) := fee (beta A.card) (n p)
  have nbound (p) : n p ≤ 16 := (Finset.card_le_card (Finset.filter_subset _ _)).trans few
  have localBound (p : Mask 4) : beta A.card + (f p + f (flip p)) ≤ v p + v (flip p) := by
    exact local_cost lo hi (nbound _) (nbound _) (color_pair_capacity hh units p)
      (color_cost hh doubles (by omega) p) (color_cost hh doubles (by omega) _)
  have agg := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => localBound p)
  simp only [Finset.sum_add_distrib,sum_flip f,sum_flip v,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at agg
  have maskCard : Fintype.card (Mask 4) = 16 := by decide +kernel
  rw [maskCard] at agg
  have sumV : ∑ p,v p = S.card := sum_colors S h
  have sumN : ∑ p,n p = B.card := sum_colors B h
  rw [sumV] at agg
  have betaC := (beta_table ⟨A.card,by omega⟩ lo).2
  change beta A.card ≤ 8 at betaC
  have totalFee := sum_fee Finset.univ n betaC (sumN.trans_le few)
  rw [sumN] at totalFee
  change fee (beta A.card) B.card ≤ ∑ p,f p at totalFee
  rw [fee, if_neg (Nat.ne_of_gt nonempty)] at totalFee
  have pos := price_positive ⟨B.card,by omega⟩ nonempty
  change 16≤price 4 B.card at pos
  change 16*beta A.card + ((∑ p,f p)+(∑ p,f p)) ≤ S.card+S.card at agg
  omega

end
end RealCube
