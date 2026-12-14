import Walk
namespace FL

theorem ones (H : Nat) : sums (List.replicate H 1) = full H := by
  have aux (n a : Nat) :
      sumsFrom a (List.replicate n 1) = List.range' (a+1) n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,sumsFrom,ih]
      rfl
  exact aux H 0

def ordinary (g p : Seq) : Nat := (List.range p.length).countP
  (fun i => decide (val p i = val g i))

theorem ordinary_iff {p g : Seq} (hp : Path g p) (hg : Strict g)
    {i : Nat} (hi : i < p.length) :
    chain g p i = true ↔ val p i = val g i := by
  simp only [chain,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  have size := hp.size
  constructor
  · rintro ⟨j,hj,ij,t,d⟩
    have slack (k : Nat) (ik : i ≤ k) (hk : k < g.length) :
        val g i + (k-i) ≤ val g k := by
      induction k with
      | zero => have e : i = 0 := by omega
                rw [e]; omega
      | succ k ih =>
        by_cases e : i = k+1
        · rw [e]; omega
        have a := ih (by omega) (by omega)
        have u := hg.inc (show k < k+1 by omega) hk
        omega
    have lower := slack j ij (by omega)
    have upper := hp.below i hi
    omega
  · intro e; exact ⟨i,hi,Nat.le_refl _,e,by simp⟩

theorem ordinary_return {b s : Seq} {H : Nat} (hb : Boundary b) (h : Bounded b s)
    (e : ∀ a ∈ b, a ≤ H) (strict : Strict (sample b (widths s))) :
    returns (sums (List.replicate H 1)) b s =
      ordinary (sample b (widths s)) (floors s) := by
  rw [ones,full_paths hb h e,blockReturn,ordinary]
  apply List.countP_congr
  intro i hi
  rw [decide_eq_true_eq,ordinary_iff (data_of hb h).ok strict (List.mem_range.mp hi)]

theorem classes {c b : Seq} (hc : Positive c) (hb : Boundary b)
    (F : Restriction) (i j : Nat) :
    (joint (sums c) b F i j).length = (joint (sums c) b F j i).length :=
  distribution (palette hc) hb F i j

end FL
