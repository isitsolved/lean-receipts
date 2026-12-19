import G3Trap104
import OrderDet104
import C4Sparse104

/-! The C1 determinant coin: choose a nonsingular matrix with as many anchor
rows as possible. Multilinearity permits any simultaneous subtractions of
best anchors, with no integral basis at any place. -/

open Finset Matrix Erdos104.OrderDet Erdos104.Sampling
namespace Erdos104C4

noncomputable section
open scoped Classical

variable {F K X ι : Type} [Field F] [Field K] [Fintype ι] [DecidableEq ι]

private theorem fill_one (M : Matrix ι ι F) (nz : M.det ≠ 0) (i : ι)
    (g : X → ι → F) (hits : ∀ v : ι → F, v ≠ 0 → ∃ x, g x ⬝ᵥ v ≠ 0) :
    ∃ x, (M.updateRow i (g x)).det ≠ 0 := by
  obtain ⟨v,hv,p⟩ := witness M i
  obtain ⟨x,hx⟩ := hits v hv
  refine ⟨x,fun k => hx ?_⟩
  let N := M.updateRow i (g x)
  have same (j) (ne : j ≠ i) : N j = M j := updateRow_ne ne
  have dep : dependent N i := by
    obtain ⟨u,hu,f⟩ := exists_vecMul_eq_zero_iff.mpr k
    refine ⟨u,?_,f⟩
    intro h
    have eq : u ᵥ* M = u ᵥ* N := by
      funext j
      apply sum_congr rfl
      intro z _
      by_cases zi : z = i
      · simp [zi,h]
      · dsimp only
        rw [same _ zi]
    exact hu (vecMul_injective_of_isUnit ((M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr nz))
      (eq.trans (f.trans (zero_vecMul M).symm)))
  simpa only [N,updateRow_self] using p N same dep

theorem fill_det (g : X → ι → F)
    (hits : ∀ v : ι → F, v ≠ 0 → ∃ x, g x ⬝ᵥ v ≠ 0) :
    ∃ a : ι → X, (Matrix.of fun i => g (a i)).det ≠ 0 := by
  have fill (s : Finset ι) :
      ∃ M : Matrix ι ι F, M.det ≠ 0 ∧ ∀ i ∈ s, ∃ x, M i = g x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨M,nz,r⟩ := ih
      obtain ⟨x,z⟩ := fill_one M nz i g hits
      refine ⟨_,z,?_⟩
      intro j hj
      by_cases h : j=i
      · subst j
        exact ⟨x,updateRow_self⟩
      · rw [updateRow_ne h]
        exact r j ((mem_insert.mp hj).resolve_left h)
  obtain ⟨M,z,r⟩ := fill univ
  choose a e using fun i => r i (mem_univ _)
  have eq : (Matrix.of fun i => g (a i)) = M := funext fun i => (e i).symm
  exact ⟨a,eq.symm ▸ z⟩

def valid (U V : (ι → K) → Prop) (s : Finset ι) (M : Matrix ι ι K) :=
  (∀ i ∈ s, U (M i)) ∧ ∀ i ∉ s, V (M i)

theorem maximize (U V : (ι → K) → Prop) (M : Matrix ι ι K)
    (nz : M.det ≠ 0) (h : ∀ i, V (M i)) :
    ∃ s : Finset ι, ∃ A : Matrix ι ι K, A.det ≠ 0 ∧ valid U V s A ∧
      ∀ t : Finset ι, s.card < t.card → ∀ B, valid U V t B → B.det = 0 := by
  let P (m : ℕ) := ∃ s : Finset ι, s.card=m ∧
    ∃ A : Matrix ι ι K, A.det ≠ 0 ∧ valid U V s A
  have first : P 0 := ⟨∅,rfl,M,nz,by simp [valid,h]⟩
  obtain ⟨s,c,A,g,a⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card ι)) first
  refine ⟨s,A,g,a,?_⟩
  intro t lt B hb
  rw [c] at lt
  by_contra z
  exact Nat.findGreatest_is_greatest lt (card_le_univ t) ⟨t,rfl,B,z,hb⟩

def eraseRows (A : Matrix ι ι K) (g : ι → ι → K) (s : Finset ι) :=
  Matrix.of (fun i => if i ∈ s then A i - g i else A i)

theorem erased (U V : (ι → K) → Prop) (s t : Finset ι)
    (big : ∀ u : Finset ι, s.card < u.card → ∀ B, valid U V u B → B.det = 0)
    (g : ι → ι → K) (T : Finset ι) (good : ∀ i ∈ T, U (g i))
    (A : Matrix ι ι K) (ok : valid U V t A) (le : s.card ≤ t.card)
    (disj : ∀ i ∈ T, i ∉ t) : (eraseRows A g T).det = A.det := by
  induction T using Finset.induction_on generalizing t A with
  | empty => simp [eraseRows]; rfl
  | @insert i T hi ih =>
    let B := A.updateRow i (g i)
    have gi := good _ (mem_insert_self _ _)
    have gi' (j) (hj : j ∈ T) := good _ (mem_insert_of_mem hj)
    have di := disj _ (mem_insert_self _ _)
    have di' (j) (hj : j ∈ T) := disj _ (mem_insert_of_mem hj)
    have bb : valid U V (insert i t) B := by
      constructor
      · intro j hj
        by_cases e : j=i
        · subst j
          simpa only [B, updateRow_self] using gi
        · dsimp only [B]
          rw [updateRow_ne e]
          exact ok.1 _ ((mem_insert.mp hj).resolve_left e)
      · intro j hj
        have h := not_or.mp (mt mem_insert.mpr hj)
        dsimp only [B]
        rw [updateRow_ne h.1]
        exact ok.2 _ h.2
    have gt : s.card < (insert i t).card := by rw [card_insert_of_notMem di]; omega
    have zero := big _ gt B bb
    have eq : eraseRows B g T = (eraseRows A g T).updateRow i (g i) := by
      funext j
      by_cases e : j=i
      · subst j
        rw [updateRow_self]
        change (if i ∈ T then _ else B i) = _
        rw [if_neg hi]
        exact updateRow_self
      · rw [updateRow_ne e]
        change (if j ∈ T then B j - g j else B j) = _
        dsimp only [B]
        rw [updateRow_ne e]
        rfl
    have bz := ih (insert i t) gi' B bb gt.le (by
      intro j hj
      exact fun h => (mem_insert.mp h).elim (fun e => hi (e ▸ hj)) (di' _ hj))
    rw [eq,zero] at bz
    have af : eraseRows A g (insert i T) = (eraseRows A g T).updateRow i
        ((eraseRows A g T) i + (-1:K) • g i) := by
      funext j
      by_cases e : j=i
      · subst j
        rw [updateRow_self]
        funext b
        simp [eraseRows,hi,sub_eq_add_neg]
      · rw [updateRow_ne e]
        funext b
        simp [eraseRows,e]
    rw [af,det_updateRow_add,det_updateRow_smul,updateRow_eq_self,bz,mul_zero,add_zero]
    exact ih _ gi' A ok le di'

variable {P : Type*}

omit [Fintype ι] in
private theorem heterogeneous (v : Filtration K) (t : ι → ℝ)
    (f : ι → K) (s : Finset ι) (high : ∀ i ∈ s, v.high (t i) (f i)) :
    v.high (∑ i ∈ s, t i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using v.one
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact v.mul (high _ (mem_insert_self _ _)) (ih (fun _ h => high _ (mem_insert_of_mem h)))

theorem det_fee (v : LocalOrder K) (M : Matrix ι ι K) (u : ι → ℝ)
    (h : ∀ i j, v.filter.high (u i) (M i j)) :
    v.filter.high (∑ i, u i) M.det := by
  rw [det_apply']
  refine v.filter.sum _ _ fun σ _ => v.filter.signed ?_ _
  rw [← Equiv.sum_comp σ u]
  exact heterogeneous _ _ _ _ (fun i _ => h (σ i) i)

/-- Per-row local receipt, optionally after one anchor subtraction. -/
def mark (v : LocalOrder K) (U : (ι → K) → Prop) (r : ι → K) (u : ℝ) : Prop :=
  (∀ j, v.filter.high u (r j)) ∨ ∃ a, U a ∧ ∀ j, v.filter.high u (r j - a j)

theorem impossible (S : Finset P) (v : P → LocalOrder K)
    {Y : Type} [Fintype Y] (A : Y → ι → K)
    (n : 0 < Fintype.card ι) (few : 2*Fintype.card Y ≤ Fintype.card ι)
    (V : (ι → K) → Prop) {H : ℝ} (hn : 0 ≤ H)
    (formula : ∀ {s} {B : Matrix ι ι K}, valid (Set.range A) V s B → B.det ≠ 0 →
      (∑ p ∈ S, ((v p).ord B.det : ℝ)) ≤ 0)
    (anchors : ∀ y, ∃ u : P → ℝ, -H ≤ (∑ p ∈ S, u p) ∧
      ∀ p ∈ S, ∀ j, (v p).filter.high (u p) (A y j))
    (targets : ∀ r, V r → ∃ u : P → ℝ, H < (∑ p ∈ S, u p) ∧
      ∀ p ∈ S, mark (v p) (Set.range A) r (u p))
    (M : Matrix ι ι K) (top : ∀ i, V (M i)) : M.det = 0 := by
  by_contra hm
  obtain ⟨s,B,hb,ok,big⟩ := maximize (Set.range A) V M hm top
  choose y hy using fun a : ↥s => ok.1 a a.property
  have inj : Function.Injective y := by
    intro a b he
    have eq : B a = B b := (hy a).symm.trans ((congrArg A he).trans (hy b))
    exact Subtype.ext (by_contra fun ne => hb (det_zero_of_row_eq ne eq))
  have cy := Fintype.card_le_of_injective y inj
  rw [Fintype.card_coe] at cy
  have cs := card_add_card_compl s
  have pos : sᶜ.Nonempty := card_pos.mp (by omega)
  have le : (s.card : ℝ) ≤ sᶜ.card := Nat.cast_le.mpr (by omega)
  have row (i : ι) : ∃ u : P → ℝ,
      (i ∈ s → -H ≤ ∑ p ∈ S, u p) ∧ (i ∉ s → H < ∑ p ∈ S, u p) ∧
      ∀ p ∈ S, (∀ j, (v p).filter.high (u p) (B i j)) ∨
        (i ∉ s ∧ ∃ a, a ∈ Set.range A ∧ ∀ j, (v p).filter.high (u p) (B i j - a j)) := by
    by_cases h : i ∈ s
    · obtain ⟨j,e⟩ := ok.1 i h
      obtain ⟨u,k,r⟩ := anchors j
      exact ⟨u,fun _ => k,fun z => False.elim (z h),fun p b => .inl (e ▸ r _ b)⟩
    · obtain ⟨u,k,r⟩ := targets _ (ok.2 i h)
      exact ⟨u,fun z => False.elim (h z),fun _ => k,fun p b =>
        (r p b).imp id (fun g => ⟨h,g⟩)⟩
  choose u l r e using row
  have gain : 0 < ∑ i, ∑ p ∈ S, u i p := by
    have h₁ := sum_le_sum (s:=s) (fun i hi => l i hi)
    have h₂ := sum_lt_sum_of_nonempty pos (fun i hi => r i (mem_compl.mp hi))
    rw [sum_const,nsmul_eq_mul] at h₁ h₂
    rw [←sum_add_sum_compl s]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right le hn]
  have bound (p) (hp : p ∈ S) : (∑ i, u i p) ≤ (v p).ord B.det := by
    let T := univ.filter (fun i => ¬∀ j, (v p).filter.high (u i p) (B i j))
    have useA (i) (hi : i ∈ T) := (e i p hp).resolve_left (mem_filter.mp hi).2
    have rule (i) : ∃ a, i ∈ T → a ∈ Set.range A ∧
        ∀ j, (v p).filter.high (u i p) (B i j - a j) := by
      by_cases h : i ∈ T
      · exact (useA i h).2.imp fun _ t _ => t
      · exact ⟨0,fun k => False.elim (h k)⟩
    choose g hg using rule
    have localPay (i j) :
        (v p).filter.high (u i p) (eraseRows B g T i j) := by
      by_cases z : i ∈ T
      · simp only [eraseRows,of_apply,if_pos z,Pi.sub_apply]
        exact (hg i z).2 j
      · simp only [eraseRows,of_apply,if_neg z]
        exact (not_not.mp fun q => z (mem_filter.mpr ⟨mem_univ _,q⟩)) j
    have x := det_fee (v p) _ _ localPay
    rw [erased _ _ _ _ big g T (fun i h => (hg i h).1) B ok le_rfl
      (fun i h => (useA i h).1)] at x
    exact Or.resolve_left x hb
  rw [sum_comm] at gain
  exact gain.not_ge ((sum_le_sum bound).trans (formula ok hb))

end
end Erdos104C4
