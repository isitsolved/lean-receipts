import K0Windows104
import K0Live104
import K0Algebra104
/-! A positive diameter subset has a positive restriction to a
full fine state on some endpoint. No conditioning on an actual
diameter event is invoked for the untouched third role. -/
namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet
open scoped Classical
noncomputable section
variable {X Y K : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {U : Ultrafilter ℕ}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {p q : ∀ n, X n → K n} {r s : ∀ n, Y n → K n}
    {H : Set (Space (ProdSeq X Y))} {a t C : ℝ}

def fine (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ) (a t : ℝ)
    (p q : ∀ n, X n → K n) (x : Space X) : CellKey K :=
  (label U v m h .strict (a+t) p x, label U v (-m) h .strict (-a+t) q x)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem fine_eq (i : CellKey K) :
    fiber (fine U v m h a t p q) i = fiber (label U v m h .strict (a+t) p) i.1 ∩
      fiber (label U v (-m) h .strict (-a+t) q) i.2 := by
  rcases i with ⟨i,j⟩
  ext x; simp [fiber,fine]

theorem fine_good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (i : CellKey K) : Good U μ (fiber (fine U v m h a t p q) i) := by
  rw [fine_eq]
  exact (good_fiber free pos _).inter (good_fiber free pos _)

theorem fine_product (test : TwoDisks U μ v m (-m) h p q)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (i : CellKey K) :
    mass U μ (fiber (fine U v m h a t p q) i) =
      mass U μ (fiber (label U v m h .strict (a+t) p) i.1) *
      mass U μ (fiber (label U v (-m) h .strict (-a+t) q) i.2) := by
  rw [fine_eq]
  exact test.classes free pos _ _

theorem part_positive {I : Type} {f : Space X → I} {i : I}
    (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (a : Good U μ (fiber f i)) (hp : 0 < mass U σ (H ∩ leftPart Y f i)) :
    0 < mass U μ (fiber f i) := by
  have b := hp.trans_le ((mono U σ Set.inter_subset_right).trans (dom.mass_le hc.le _))
  unfold leftPart at b
  rw [(first U μ ν).mass_eq a] at b
  exact pos_of_mul_pos_right b hc.le

theorem part_positive' {I : Type} {f : Space Y → I} {i : I}
    (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (a : Good U ν (fiber f i)) (hp : 0 < mass U σ (H ∩ rightPart X f i)) :
    0 < mass U ν (fiber f i) := by
  have b := hp.trans_le ((mono U σ Set.inter_subset_right).trans (dom.mass_le hc.le _))
  unfold rightPart at b
  rw [(second U μ ν).mass_eq a] at b
  exact pos_of_mul_pos_right b hc.le

theorem fine_left (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 2) (hH : Good U σ H)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a)
    {i : Set (Space K)} (hp : 0 < mass U σ (H ∩ leftPart Y (label U v m h .strict (a+t) p) i)) :
    ∃ j, 0 < mass U μ (fiber (fine U v m h a t p q) (i,j)) ∧
      0 < mass U σ (H ∩ leftPart Y (fine U v m h a t p q) (i,j)) := by
  have b := hH.inter (leftPart_good dom hc (good_fiber free pos) i (f:=label U v m h .strict (a+t) p))
  have u := spread_left (p:=label U v (-m) h .strict (-a+t) q) dom hc free
    (good_fiber free pos) b hp (fun y x k z l =>
      col_rigid pos lt inc y x k.1 z l.1 (Eq.trans k.2 (Eq.symm l.2)))
  obtain ⟨j,_,g⟩ := u
  have e : 0 < mass U σ (H ∩ leftPart Y (fine U v m h a t p q) (i,j)) := by
    unfold leftPart
    rw [fine_eq, Set.preimage_inter, ← Set.inter_assoc]
    exact g
  exact ⟨j,part_positive dom hc (fine_good free pos _) e,e⟩

theorem fine_right (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (lt : t < 2) (hH : Good U σ H)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a)
    {i : Set (Space K)} (hp : 0 < mass U σ (H ∩ rightPart X (label U v m h .strict (a+t) r) i)) :
    ∃ j, 0 < mass U ν (fiber (fine U v m h a t r s) (i,j)) ∧
      0 < mass U σ (H ∩ rightPart X (fine U v m h a t r s) (i,j)) := by
  have b := hH.inter (rightPart_good dom hc (good_fiber free pos) i (g:=label U v m h .strict (a+t) r))
  have u := spread_right (q:=label U v (-m) h .strict (-a+t) s) dom hc free
    (good_fiber free pos) b hp (fun x y k z l =>
      row_rigid pos lt inc x y k.1 z l.1 (Eq.trans k.2 (Eq.symm l.2)))
  obtain ⟨j,_,g⟩ := u
  have e : 0 < mass U σ (H ∩ rightPart X (fine U v m h a t r s) (i,j)) := by
    unfold rightPart
    rw [fine_eq, Set.preimage_inter, ← Set.inter_assoc]
    exact g
  exact ⟨j,part_positive' dom hc (fine_good free pos _) e,e⟩

theorem diameter_fine (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬ (v n).inside 0 2)
    (lt : t < 1) (hH : Good U σ H) (hp : 0 < mass U σ H)
    (inc : H ⊆ event U (nearFour v h p q r s) ∩ Twin U v m h p q r s a) :
    (∃ i, 0 < mass U μ (fiber (fine U v m h a t p q) i) ∧
      0 < mass U σ (H ∩ leftPart Y (fine U v m h a t p q) i)) ∨
    (∃ i, 0 < mass U ν (fiber (fine U v m h a t r s) i) ∧
      0 < mass U σ (H ∩ rightPart X (fine U v m h a t r s) i)) := by
  have lt' : t < 2 := by linarith only [lt]
  rcases diameter_end dom hc free pos two lt hH hp inc with ⟨i,_,k⟩|⟨i,_,k⟩
  · obtain ⟨j,g⟩ := fine_left dom hc free pos lt' hH inc k
    exact Or.inl ⟨(i,j),g⟩
  · obtain ⟨j,g⟩ := fine_right dom hc free pos lt' hH inc k
    exact Or.inr ⟨(i,j),g⟩

end
end Erdos104.Sandwich
