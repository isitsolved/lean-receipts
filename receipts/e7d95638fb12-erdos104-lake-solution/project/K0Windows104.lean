import K0Depths104
/-! Finite approximation by genuine closed-class windows, under the
actual pair law. Depth and both closed disks are part of each key. -/

namespace Erdos104.Sandwich
open Filter Topology Erdos104.Sampling Erdos104.OrderDet Finset
open scoped Classical
noncomputable section
variable {X Y K : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] {U : Ultrafilter ℕ}
    {μ : ∀ n, Law (X n)} {ν : ∀ n, Law (Y n)} {σ : ∀ n, Law (ProdSeq X Y n)}
    {I J : Type} {f : Space X → I} {g : Space Y → I}
    {p : Space X → J} {q : Space Y → J}

theorem Matched.cross (a : Matched U μ ν f g) (b : Matched U μ ν p q) :
    Matched U μ ν (fun x => (f x,p x)) (fun y => (g y,q y)) := by
  constructor
  · rintro ⟨i,j⟩
    have e : fiber (fun x => (f x,p x)) (i,j) = fiber f i ∩ fiber p j := by
      ext x; simp [fiber]
    rw [e]
    exact (a.left _).inter (b.left _)
  · rintro ⟨i,j⟩
    have e : fiber (fun x => (g x,q x)) (i,j) = fiber g i ∩ fiber q j := by
      ext x; simp [fiber]
    rw [e]
    exact (a.right _).inter (b.right _)
  · have e : links (fun x => (f x,p x)) (fun y => (g y,q y)) = links f g ∩ links p q := by
      ext x; simp [links]
    rw [e]
    exact a.joint.inter b.joint

theorem Matched.cover (a : Matched U μ ν f g)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    {H : Set (Space (ProdSeq X Y))} (good : Good U σ H) (incl : H ⊆ links f g)
    {η : ℝ} (hp : 0 < η) :
    ∃ T : Finset I, mass U σ H ≤ (∑ i ∈ T, mass U σ (H ∩ boxes f g i)) + C*η := by
  obtain ⟨T,_,_,loss,_⟩ := finite_match a.left a.right a.joint hp
  let B := fun i => H ∩ boxes f g i
  have gB (i) : Good U σ (B i) :=
    good.inter (dom.good hc (good_rect (a.left i) (a.right i)))
  have dB (i j) (ne : i ≠ j) : Disjoint (B i) (B j) :=
    (boxes_disjoint f g i j ne).mono Set.inter_subset_right Set.inter_subset_right
  obtain ⟨b,t⟩ := disjoint_sum gB dB T
  have s : H \ pieces B T ⊆ links f g \ pieces (boxes f g) T := by
    rintro x ⟨hx,n⟩
    refine ⟨incl hx,?_⟩
    rintro ⟨i,k,l⟩
    exact n ⟨i,k,hx,l⟩
  have r := (dom.mass_le hc.le _).trans (mul_le_mul_of_nonneg_left
    ((mono U _ s).trans loss) hc.le)
  have z : pieces B T ⊆ H := by
    rintro x ⟨_,_,e,_⟩
    exact e
  rw [good.subtract b z,t] at r
  exact ⟨T,by change mass U σ H ≤ (∑ i ∈ T, mass U σ (B i))+C*η; linarith only [r]⟩

variable [∀ n, Field (K n)] {v : ∀ n, LocalOrder (K n)} {m h : ℕ → ℝ}
    {z w : ∀ n, X n → K n} {r s : ∀ n, Y n → K n}

abbrev CellKey (K : ℕ → Type) := Set (Space K) × Set (Space K)
abbrev WindowKey (K : ℕ → Type) := Σ _a : ℝ, CellKey K

def states (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (z w : ∀ n, X n → K n) (a : ℝ) (x : Space X) : CellKey K :=
  (label U v m h .closed a z x, label U v (fun n => -m n) h .closed (-a) w x)

def Window (U : Ultrafilter ℕ) (v : ∀ n, LocalOrder (K n)) (m h : ℕ → ℝ)
    (z w : ∀ n, X n → K n) (r s : ∀ n, Y n → K n) (i : WindowKey K) :=
  (event U (nearFour v h z w r s) ∩ Twin U v m h z w r s i.1) ∩
    boxes (states U v m h z w i.1) (states U v m h r s i.1) i.2

theorem matched_states (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (a : ℝ) : Matched U μ ν (states U v m h z w a) (states U v m h r s a) :=
  (matched_labels free pos).cross (matched_labels free pos)

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] in
theorem twin_links (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (a : ℝ) : Twin U v m h z w r s a ⊆ links (states U v m h z w a) (states U v m h r s a) := by
  rintro x ⟨i,j⟩
  apply Prod.ext
  · change x ∈ links (label U v m h .closed a z) (label U v m h .closed a r)
    rw [links_label pos]
    exact i.1
  · change x ∈ links (label U v (fun n => -m n) h .closed (-a) w)
      (label U v (fun n => -m n) h .closed (-a) s)
    rw [links_label pos]
    exact j.1

theorem Window.good (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (i : WindowKey K) : Good U σ (Window U v m h z w r s i) := by
  have b := matched_states (μ:=μ) (ν:=ν) (v:=v) (m:=m) (z:=z) (w:=w)
    (r:=r) (s:=s) free pos i.1
  exact ((good_internal _ _ _).inter (twin_good free pos v m σ z w r s i.1)).inter
    (dom.good hc (good_rect (b.left _) (b.right _)))

omit [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)] in
theorem Window.disjoint (pos : ∀ᶠ n in U.toFilter, 0 < h n) (σ : ∀ n, Law (ProdSeq X Y n))
    (i j : WindowKey K) (ne : i ≠ j) : Disjoint (Window U v m h z w r s i)
    (Window U v m h z w r s j) := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,t⟩
  by_cases h : a = b
  · subst b
    have n : u ≠ t := fun e => ne (e ▸ rfl)
    exact (boxes_disjoint _ _ u t n).mono Set.inter_subset_right Set.inter_subset_right
  · exact (twin_disjoint pos v m σ z w r s a b h).mono
      (fun _ x => x.1.2) (fun _ x => x.1.2)

theorem depth_windows (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    {η : ℝ} (hp : 0 < η) (a : ℝ) :
    ∃ T : Finset (CellKey K),
      mass U σ (event U (nearFour v h z w r s) ∩ Twin U v m h z w r s a) ≤
      (∑ i ∈ T, mass U σ (Window U v m h z w r s ⟨a,i⟩)) + C*η := by
  have b := matched_states (μ:=μ) (ν:=ν) (v:=v) (m:=m) (z:=z) (w:=w)
    (r:=r) (s:=s) free pos a
  exact b.cover dom hc ((good_internal _ _ _).inter (twin_good free pos v m σ z w r s a))
    (Set.inter_subset_right.trans (twin_links pos a)) hp

theorem diameter_windows (left : TwoDisks U μ v m (fun n => -m n) h z w)
    (right : TwoDisks U ν v m (fun n => -m n) h r s)
    (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    (two : ∀ᶠ n in U.toFilter, ¬(v n).inside 0 2)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    (tight : ∀ η : ℝ, 0 < η → ∃ R, ∀ᶠ n in U.toFilter, (σ n).mass (tailZ v m h z r R n) ≤ η)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ L : Finset (WindowKey K),
      (∀ i ∈ L, 0 < mass U σ (Window U v m h z w r s i)) ∧
      val U σ (nearFour v h z w r s) < (∑ i ∈ L, mass U σ (Window U v m h z w r s i)) + ε := by
  let η := ε/(4*(C+1))
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨_,b⟩ := tight η hp
  obtain ⟨T,_,l⟩ := diameter_depths left right free pos two dom hc.le hp b
  let δ := ε/(4*C*(T.card+1))
  have dp : 0 < δ := by unfold δ; positivity
  choose A k using depth_windows (z:=z) (w:=w) (r:=r) (s:=s) (v:=v) (m:=m) free pos dom hc dp
  refine ⟨(T.sigma (α:=fun _ => CellKey K) A).filter
    (fun i => 0 < mass U σ (Window U v m h z w r s i)), fun _ j => (mem_filter.mp j).2,?_⟩
  rw [sum_filter_of_ne (fun _ _ n => lt_of_le_of_ne (nn _ _ _) (Ne.symm n))]
  have j := Finset.sum_le_sum (s:=T) fun a _ => k a
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at j
  rw [sum_sigma]
  have r₁ : (C+1)*η = ε/4 := by unfold η; field_simp
  have r₂ : (T.card+1:ℝ)*(C*δ) = ε/4 := by unfold δ; field_simp
  have r₃ : 0 < C*δ := mul_pos hc dp
  linarith only [l,j,r₁,r₂,r₃,ep]

theorem Window.positive (free : U.toFilter ≤ atTop) (pos : ∀ᶠ n in U.toFilter, 0 < h n)
    {C : ℝ} (dom : Dominates U σ (pairLaw μ ν) C) (hc : 0 < C)
    {i : WindowKey K} (hW : 0 < mass U σ (Window U v m h z w r s i)) :
    0 < mass U μ (fiber (states U v m h z w i.1) i.2) ∧
    0 < mass U ν (fiber (states U v m h r s i.1) i.2) := by
  have b := matched_states (μ:=μ) (ν:=ν) (v:=v) (m:=m) (z:=z) (w:=w)
    (r:=r) (s:=s) free pos i.1
  have t := hW.trans_le ((mono U σ Set.inter_subset_right).trans (dom.mass_le hc.le _))
  unfold boxes at t
  rw [mass_rect (b.left _) (b.right _)] at t
  have l := pos_of_mul_pos_right t hc.le
  exact ⟨pos_of_mul_pos_left l (nn _ _ _),pos_of_mul_pos_right l (nn _ _ _)⟩

end
end Erdos104.Sandwich
