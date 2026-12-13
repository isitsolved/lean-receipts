import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CapBits101
import CapCanvas101

namespace CapWindowCount101
open CapCanvas101 CapSquare101 CapSite101 CapLoad101 CapBits101
noncomputable section
variable {V I R : Type}

def hits (l : List V) (pos : V→Site) (z : Site) :=
  (CapBinary101.choose l (fun x => pos x=z)).length

theorem hits_cons (x:V) (l:List V) (pos:V→Site) (z:Site) :
    hits (x::l) pos z = (if pos x=z then 1 else 0) + hits l pos z := by
  by_cases h : pos x=z <;> simp [hits,CapBinary101.choose,h,Nat.add_comm]

theorem hit_count (s : Finset Site) (l : List V) (pos : V→Site) :
    (∑ z ∈ s, hits l pos z) = (l.filter (fun x => decide (pos x∈s))).length := by
  induction l with
  | nil => simp [hits,CapBinary101.choose]
  | cons x l ih =>
    simp only [hits_cons,Finset.sum_add_distrib,ih]
    by_cases h : pos x∈s
    · rw [Finset.sum_eq_single_of_mem (pos x) h (f:=fun z => if pos x=z then (1:ℕ) else 0)]
      · simp [h,Nat.add_comm]
      intro z _ hz; exact if_neg (Ne.symm hz)
    have hi : (∑ z ∈ s, if pos x=z then (1:ℕ) else 0) = 0 :=
      Finset.sum_eq_zero (by intro z hz; exact if_neg (fun he : pos x=z => h (he.symm ▸ hz)))
    rw [hi]; simp [h]

theorem hit_le (s : Finset Site) (l : List V) (pos : V→Site) :
    (∑ z ∈ s, hits l pos z) ≤ l.length := by
  rw [hit_count]
  exact List.filter_sublist.length_le

def shiftAt (z : Site) (t : ℕ×ℕ) := plus (t.1,t.2) z
def window (n : ℕ) (z : Site) :=
  ((Finset.range n) ×ˢ (Finset.range n)).image (shiftAt z)

theorem window_sum (n : ℕ) (z : Site) (f : Site→ℕ) :
    (∑ a ∈ window n z, f a) =
      ∑ i ∈ Finset.range n, ∑ r ∈ Finset.range n, f (plus (i,r) z) := by
  unfold window
  rw [Finset.sum_image, Finset.sum_product]
  · rfl
  intro x _ y _ h
  simp only [shiftAt,plus,Prod.ext_iff] at h
  exact Prod.ext (by omega) (by omega)

theorem column (B:Board V I) (z:Site) (i n:ℕ) :
    (∑ r ∈ Finset.range n, localSize B 0 (plus (i,r) z)) ≤ B.lines.length := by
  let u := fun r:ℕ => plus (i,r) z
  have h := hit_le ((Finset.range n).image u) B.lines (fun v => B.tick v (i+z.1))
  rw [Finset.sum_image] at h
  · exact h
  intro x _ y _ hxy
  simp only [u,plus,Prod.ext_iff] at hxy
  omega

variable [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem upper (F:Series V I R) (j k:ℕ) (hk:k<3) (z:Site) :
    (∑ i ∈ Finset.range (F.S j), ∑ r ∈ Finset.range (F.S j),
      localSize (F.B j) k (plus (i,r) z)) ≤ F.K*(F.S j*F.S j) := by
  have h := F.finite j
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · refine le_trans (Finset.sum_le_sum (fun i _ => column (F.B j) z i (F.S j))) ?_
    rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    exact le_trans (Nat.mul_le_mul_left _ h.lines) (by rw [Nat.mul_left_comm])
  · rw [←window_sum _ _ (localSize (F.B j) 1)]
    exact le_trans (hit_le _ (F.B j).marks (F.B j).mark) h.marks
  rw [←window_sum _ _ (localSize (F.B j) 2)]
  exact le_trans (hit_le _ (F.B j).pairs (F.B j).cross) h.pairs

theorem mark_total (B:Board V I) {n K:ℕ} (h : Bounds B n K) :
    (∑ a ∈ window n zero, localSize B 1 a) = B.marks.length := by
  change (∑ a ∈ window n zero, hits B.marks B.mark a) = _
  rw [hit_count]
  refine congrArg List.length (List.filter_eq_self.mpr ?_)
  intro e he
  apply decide_eq_true
  obtain ⟨⟨_,_⟩,_,_⟩ := h.inside e he
  refine Finset.mem_image.mpr ⟨((B.mark e).1.toNat,(B.mark e).2.toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
  apply Prod.ext <;> simp only [shiftAt,plus,zero] <;> omega

theorem lower (F:Series V I R) :
    ∃ N:ℕ, ∀ j:ℕ, F.S j*F.S j ≤ (2*F.K)*
      (∑ i ∈ Finset.range (F.S j), ∑ r ∈ Finset.range (F.S j),
        min N (localSize (F.B j) 1 (i,r))) := by
  obtain ⟨N,hN⟩ := F.ui (2*F.K)
  refine ⟨N,fun j => ?_⟩
  let s := window (F.S j) zero
  let f := fun a:Site => min N (localSize (F.B j) 1 a)
  have ht := hN j s.toList s.nodup_toList
  rw [Finset.sum_map_toList] at ht
  change (2*F.K)*(∑ a ∈ s, burden (F.B j) N a) ≤ F.S j*F.S j at ht
  have hq : (F.B j).marks.length ≤ (∑ a ∈ s, f a) + ∑ a ∈ s, burden (F.B j) N a := by
    rw [←mark_total _ (F.finite j), ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    change ((F.B j).marksAt a).length ≤ min N ((F.B j).marksAt a).length + burden (F.B j) N a
    unfold burden
    split <;> omega
  have hw : (∑ a ∈ s, f a) =
      ∑ i ∈ Finset.range (F.S j), ∑ r ∈ Finset.range (F.S j),
        min N (localSize (F.B j) 1 (i,r)) := by
    simpa only [s,f,plus,zero,Int.add_zero] using window_sum (F.S j) zero f
  rw [←hw]
  have hl := le_trans (F.finite j).dense (Nat.mul_le_mul_left F.K hq)
  rw [Nat.mul_add] at hl
  rw [Nat.mul_assoc 2 F.K] at ht ⊢
  omega

end
end CapWindowCount101

