import RealCubeNeighbors

namespace RealCube
noncomputable section
open scoped Classical

def adj (h : ℝ) (a b : Point 4) : ℕ := if neighbor h a b then 1 else 0
def pairs {α β : Type} (A : Finset α) (B : Finset β) (f : α → β → ℕ) :=
  ∑ a ∈ A, ∑ b ∈ B,f a b

theorem pairs_swap {α : Type} (A B : Finset α) {f : α → α → ℕ} (hs : ∀ a b,f a b=f b a) :
    pairs A B f = pairs B A f := by
  unfold pairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl (fun a _ => hs a b)

theorem pairs_split {α : Type} [DecidableEq α] (L R : Finset α) (f : α → α → ℕ) (hd : Disjoint L R) :
    pairs (L ∪ R) (L ∪ R) f = pairs L L f + pairs L R f + pairs R L f + pairs R R f := by
  simp only [pairs,Finset.sum_union hd,Finset.sum_add_distrib]
  omega

theorem adj_symm (h : ℝ) (a b : Point 4) : adj h a b = adj h b a := by
  simp only [adj,neighbor_comm h a b]

theorem cut_matching {h : ℝ} (hh : 0<h) (L R : Finset (Point 4)) (i : Fin 4)
    (sep : ∀ a ∈ L, ∀ b ∈ R, coords 4 a i < coords 4 b i) :
    pairs L R (adj h) ≤ min L.card R.card := by
  have row (a) (ha : a ∈ L) : (R.filter (neighbor h a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    obtain ⟨hb,ab⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,ac⟩ := Finset.mem_filter.mp hc
    obtain ⟨b1,br⟩ := neighbor_across hh ab (sep a ha b hb)
    obtain ⟨c1,cr⟩ := neighbor_across hh ac (sep a ha c hc)
    apply coords_inj; funext j
    by_cases e : j=i
    · subst j; exact b1.trans c1.symm
    · exact (br j e).trans (cr j e).symm
  have col (b) (hb : b ∈ R) : (L.filter (neighbor h b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha c hc
    obtain ⟨ha,ba⟩ := Finset.mem_filter.mp ha
    obtain ⟨hc,bc⟩ := Finset.mem_filter.mp hc
    obtain ⟨a1,ar⟩ := neighbor_across hh ((neighbor_comm ..).mp ba) (sep a ha b hb)
    obtain ⟨c1,cr⟩ := neighbor_across hh ((neighbor_comm ..).mp bc) (sep c hc b hb)
    apply coords_inj; funext j
    by_cases e : j=i
    · subst j; linarith
    · exact (ar j e).symm.trans (cr j e)
  apply le_min
  · calc
      _ = ∑ a ∈ L,(R.filter (neighbor h a)).card := by simp [pairs,adj,Finset.sum_boole]
      _ ≤ ∑ _a ∈ L,1 := Finset.sum_le_sum row
      _ = _ := by simp
  · rw [pairs_swap L R (adj_symm h)]
    calc
      _ = ∑ b ∈ R,(L.filter (neighbor h b)).card := by simp [pairs,adj,Finset.sum_boole]
      _ ≤ ∑ _b ∈ R,1 := Finset.sum_le_sum col
      _ = _ := by simp

def edgeMax (n : ℕ) : ℕ := [0,0,1,2,4,5,7][n]?.getD 0
private theorem table_edge : ∀ a b : Fin 7, 0 < (a:ℕ) → 0 < (b:ℕ) → (a:ℕ)+b ≤ 6 →
    edgeMax a + edgeMax b + min (a:ℕ) b ≤ edgeMax (a+b : ℕ) := by decide +kernel

theorem small_edge_bound {h : ℝ} (hh : 0<h) (A : Finset (Point 4)) (hn : A.card ≤ 6) :
    pairs A A (adj h) ≤ 2 * edgeMax A.card := by
  classical
  generalize hk : A.card = k at *
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hs : k ≤ 1
    · have eqsame := Finset.card_le_one.mp (hk.trans_le hs)
      have zero : pairs A A (adj h) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b hb
        simp [adj, neighbor, eqsame a ha b hb]
      omega
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
    have he : ∃ i,coords 4 x i ≠ coords 4 y i := by
      by_contra! neg
      exact ne (coords_inj 4 (funext neg))
    obtain ⟨i,hi⟩ := he
    let t := min (coords 4 x i) (coords 4 y i)
    let L := A.filter (fun p => coords 4 p i ≤ t)
    let R := A.filter (fun p => t < coords 4 p i)
    have nl : L.Nonempty ∧ R.Nonempty := by
      rcases lt_or_gt_of_ne hi with lt|gt
      · exact ⟨⟨x,Finset.mem_filter.mpr ⟨hx,by simp [t,min_eq_left lt.le]⟩⟩,
          ⟨y,Finset.mem_filter.mpr ⟨hy,by simpa [t,min_eq_left lt.le] using lt⟩⟩⟩
      · exact ⟨⟨y,Finset.mem_filter.mpr ⟨hy,by simp [t,min_eq_right gt.le]⟩⟩,
          ⟨x,Finset.mem_filter.mpr ⟨hx,by simpa [t,min_eq_right gt.le] using gt⟩⟩⟩
    have sep (a) (ha : a ∈ L) (b) (hb : b ∈ R) :=
      lt_of_le_of_lt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hd : Disjoint L R := Finset.disjoint_left.mpr (fun _ ha hb => (lt_irrefl _ (sep _ ha _ hb)))
    have hu : L ∪ R = A := by
      ext p; have := le_or_gt (coords 4 p i) t; simp [L,R]; tauto
    have c := Finset.card_union_of_disjoint hd
    rw [hu,hk] at c
    have lp := Finset.card_pos.mpr nl.1
    have rp := Finset.card_pos.mpr nl.2
    have bl := ih L.card (by omega) L rfl (by omega)
    have br := ih R.card (by omega) R rfl (by omega)
    have bc := cut_matching hh L R i sep
    have bs := pairs_split L R (adj h) hd
    rw [hu,pairs_swap R L (adj_symm h)] at bs
    have be := table_edge ⟨L.card,by omega⟩ ⟨R.card,by omega⟩ lp rp (by change L.card+R.card ≤ 6; omega)
    change edgeMax L.card + edgeMax R.card + min L.card R.card ≤ edgeMax (L.card+R.card) at be
    rw [← c] at be
    omega

end
end RealCube
