import D1Bank104

/-! Produce a single relation with a controlled simultaneous coefficient
height. A maximal set of actual rows is completed only by coordinate rows. -/
namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset Matrix
noncomputable section
open scoped Classical
variable {K X Y ι : Type} [Field K] {P : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E : ℝ} {f g : P → ℝ}

def coord (K ι : Type) [Field K] [DecidableEq ι] (i j : ι) :=
  if j=i then (1:K) else 0

theorem expansion [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (i : ι) (x : ι → K) :
    (M.updateRow i x).det = ∑ j, (M.updateRow i (coord K ι j)).det * x j := by
  have e (s : Finset ι) : (M.updateRow i (∑ j ∈ s, x j • coord K ι j)).det =
      ∑ j ∈ s, (M.updateRow i (coord K ι j)).det * x j := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,sum_empty]
      exact det_eq_zero_of_row_eq_zero i (by simp)
    | @insert j s h ih =>
      rw [sum_insert h,sum_insert h,det_updateRow_add,det_updateRow_smul,ih,mul_comm (x j)]
  have z : (∑ j, x j • coord K ι j) = x := by
    funext i
    simp [Finset.sum_apply,coord,mul_ite]
  specialize e univ
  rwa [z] at e

theorem relation [Fintype ι] [DecidableEq ι] {U : (ι → K) → Prop}
    (no : ∀ A : Matrix ι ι K, (∀ i, U (A i)) → A.det = 0)
    (pos : 0 ≤ B) (fees : ∀ u, U u → Priced S v B u) :
    ∃ c : ι → K, c ≠ 0 ∧ Priced S v (Fintype.card ι * B) c ∧
      ∀ u, U u → (∑ j, c j * u j) = 0 := by
  have ident (j : ι) : coord K ι j = (1 : Matrix ι ι K) j := by
    funext k
    simp only [coord,one_apply,eq_comm]
  obtain ⟨s,M,nz,ok,big⟩ := maximize U (Set.range (coord K ι)) 1 (by simp)
    (fun i => ⟨i,ident i⟩)
  obtain ⟨i,hi⟩ : ∃ i, i∉s := by
    by_contra! all
    exact nz (no _ fun i => ok.1 i (all i))
  let c := fun j => (M.updateRow i (coord K ι j)).det
  have cost (a : ι) : Priced S v B (M a) := by
    by_cases h : a∈s
    · exact fees _ (ok.1 _ h)
    obtain ⟨j,e⟩ := ok.2 _ h
    refine ⟨_,(Pool.none S).weaken pos,?_⟩
    intro p k
    rw [←e]
    simp only [coord,neg_zero]
    split
    · exact (v p).filter.one
    exact (v p).filter.zero _
  choose e ep paid using cost
  let h (p : P) := ∑ j, e j p
  have hp : Pool S (Fintype.card ι * B) h := by
    constructor
    · intro p; exact sum_nonneg fun j _ => (ep j).pos p
    · intro p z; exact sum_eq_zero fun j _ => (ep j).free p z
    unfold h
    rw [sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun j _ => (ep j).cost)
  refine ⟨c,?_,⟨h,hp,?_⟩,?_⟩
  · intro a
    have e0 := expansion M i (M i)
    rw [updateRow_eq_self] at e0
    apply nz
    rw [e0]
    exact sum_eq_zero fun j _ => by rw [show (M.updateRow i (coord K ι j)).det = 0
      from congrFun a j,zero_mul]
  · intro p j
    rw [show -h p = ∑ a, -(e a p) by rw [sum_neg_distrib]]
    apply det_fee
    intro a k
    by_cases ai : a=i
    · subst a
      rw [updateRow_self]
      apply (v p).filter.down (neg_nonpos.mpr ((ep i).pos p))
      unfold coord
      split
      · exact (v p).filter.one
      exact (v p).filter.zero _
    rw [updateRow_ne ai]
    exact paid _ _ _
  intro u hu
  unfold c
  rw [←expansion]
  apply big (insert i s) (by rw [card_insert_of_notMem hi];omega)
  constructor
  · intro j h
    by_cases ji : j=i
    · subst j; rwa [updateRow_self]
    rw [updateRow_ne ji]
    exact ok.1 j ((mem_insert.mp h).resolve_left ji)
  intro j h
  obtain ⟨e,f⟩ := not_or.mp (mt mem_insert.mpr h)
  rw [updateRow_ne e]
  exact ok.2 _ f

end
end Erdos104D1
#print axioms Erdos104D1.relation
