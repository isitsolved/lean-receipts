import RealCubeEdges

namespace RealCube
noncomputable section
open scoped Classical

abbrev Cube := Point 4 × ℝ
def corners (c : Cube) := vertices 4 c.2 c.1
def overlap (c e : Cube) := (corners c ∩ corners e).card
def inc (p : Point 4) (c : Cube) : ℕ := if p ∈ corners c then 1 else 0

private theorem sum_hits (S : Finset (Point 4)) (c : Cube) (hc : corners c ⊆ S) :
    ∑ p ∈ S, inc p c = (corners c).card := by
  have eq' : S.filter (fun p => p∈corners c) = corners c := by ext x; simp; exact fun h => hc h
  simpa only [inc,Finset.sum_boole,eq',Nat.cast_id]

private theorem overlap_hits (S : Finset (Point 4)) (c e : Cube) (hc : corners c ⊆ S) :
    ∑ p ∈ S, inc p c * inc p e = overlap c e := by
  have eq' : S.filter (fun p => p∈corners c ∩ corners e) = corners c ∩ corners e := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨hc (Finset.mem_inter.mp h).1,h⟩⟩
  calc
    _ = ∑ p ∈ S,if p∈corners c ∩ corners e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases ha : p∈corners c <;> by_cases hb : p∈corners e <;> simp [inc,ha,hb]
    _ = _ := by rw [Finset.sum_boole,eq']; rfl

theorem incidence_lower (S : Finset (Point 4)) (C : Finset Cube)
    (hs : S.card ≤ 81) (hc : C.card=18) (sup : supported S C) :
    1044 ≤ pairs C C overlap := by
  let deg p := ∑ c ∈ C,inc p c
  have mass : ∑ p ∈ S,deg p = 288 := by
    dsimp only [deg]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ C,16 := by
        apply Finset.sum_congr rfl
        intro c hm
        exact (sum_hits S c (sup c hm).2).trans (vertices_card 4 (sup c hm).1 c.1)
      _ = _ := by simp [hc]
  have squares : ∑ p ∈ S, deg p * deg p = pairs C C overlap := by
    simp only [deg,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => by simpa only [Nat.mul_comm (inc _ c)] using overlap_hits S c e (sup c hm).2)
  have quadratic (x : ℕ) : 7*x ≤ x*x+12 := by
    by_cases small : x≤3
    · interval_cases x <;> decide
    · have hx : 4≤x := by omega
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
      nlinarith [Nat.zero_le (y*y)]
  have agg := Finset.sum_le_sum (s := S) (fun p _ => quadratic (deg p))
  rw [← Finset.mul_sum,mass,Finset.sum_add_distrib,squares] at agg
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at agg
  change 7*288 ≤ pairs C C overlap+S.card*12 at agg
  omega

def sideGroup (C : Finset Cube) (h : ℝ) := C.filter (fun c => c.2=h)
def bases (C : Finset Cube) (h : ℝ) := (sideGroup C h).image Prod.fst

theorem bases_inj (C : Finset Cube) (h : ℝ) : Set.InjOn (fun c : Cube => c.1) (↑(sideGroup C h) : Set Cube) := by
  intro a ha b hb he
  exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem bases_card (C : Finset Cube) (h : ℝ) : (bases C h).card = (sideGroup C h).card :=
  Finset.card_image_of_injOn (bases_inj C h)

theorem pairs_of_bases (C : Finset Cube) (h : ℝ) :
    pairs (sideGroup C h) (sideGroup C h) overlap = pairs (bases C h) (bases C h) (weight h) := by
  unfold pairs bases
  rw [Finset.sum_image (bases_inj C h)]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_image (bases_inj C h)]
  apply Finset.sum_congr rfl
  intro e he
  simp only [overlap,corners,weight,(Finset.mem_filter.mp hc).2,(Finset.mem_filter.mp he).2]

theorem small_weight_sum (h : ℝ) (hh : 0<h) (A : Finset (Point 4)) (hn : A.card≤6) :
    pairs A A (weight h) ≤ 4*A.card*A.card+12*A.card+8*edgeMax A.card := by
  have entry (a b : Point 4) : weight h a b ≤
      4+(if a=b then 12 else 0)+4*adj h a b := by
    by_cases eq : a=b
    · subst b
      have hw : weight h a a = 16 := by simpa [weight] using vertices_card 4 hh a
      simp [hw]
    · by_cases edge : neighbor h a b
      · simpa [adj,edge,eq] using weight_eight hh eq
      · have w : weight h a b ≤ 4 := by
          by_contra! bad; exact edge ⟨eq,bad⟩
        simpa [adj,edge,eq] using w
  have point_sum (a) (ha : a ∈ A) : ∑ b ∈ A,weight h a b ≤
      4*A.card + 12 + 4*∑ b∈A,adj h a b := by
    have step := Finset.sum_le_sum (s:=A) (fun b _ => entry a b)
    simpa [Finset.sum_add_distrib,← Finset.mul_sum,ha,Nat.mul_comm] using step
  have agg := Finset.sum_le_sum point_sum
  have bound : pairs A A (weight h) ≤ (4*A.card+12)*A.card + 4*pairs A A (adj h) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at agg
    unfold pairs
    convert agg using 1 <;> ring
  have ed := small_edge_bound hh A hn
  nlinarith

end
end RealCube
