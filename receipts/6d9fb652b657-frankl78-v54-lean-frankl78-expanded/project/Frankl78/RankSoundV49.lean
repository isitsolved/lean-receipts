import Frankl78.RankTestV49
namespace Frankl78.Rank49
set_option maxHeartbeats 2000000

theorem every_at {f : Nat → Bool} {n i : Nat} (h : every f n = true) (hi : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases he : i=n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem greedy_cut (W M s t p c : Nat) :
    ∃ l, l ≤ p ∧ rankCutV26 W M s t p c l = greedy W M s t p c := by
  induction p generalizing c with
  | zero => exact ⟨0,le_rfl,by simp [rankCutV26,greedy]⟩
  | succ p ih =>
    rw [greedy]
    let v := rankCountV26 W M s t (p+1)
    by_cases hv : c ≤ v
    · refine ⟨p+1,le_rfl,?_⟩
      dsimp only
      rw [if_pos hv]
      unfold rankCutV26
      rw [Finset.sum_eq_zero,add_zero]
      intro i hi
      have := Finset.mem_range.mp hi
      rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    obtain ⟨l,hl,he⟩ := ih (c-v)
    refine ⟨l,by omega,?_⟩
    dsimp only
    rw [if_neg hv]
    unfold rankCutV26 at he ⊢
    rw [Finset.sum_range_succ]
    have hp : positiveRankCountV26 W M s t (p+1) = v := by
      simp [positiveRankCountV26,v]
    rw [hp]
    change _ = (p+1)*v + greedy W M s t p (c-v)
    have h1 : l*c = l*(c-v)+l*v := by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have h2 : (p+1-l)*v + l*v = (p+1)*v := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega

theorem fold_bound (L : List Nat) (f : Nat → Nat) (b : Nat) :
    L.foldr (fun x a => min (f x) a) b ≤ b ∧
    ∀ l ∈ L, L.foldr (fun x a => min (f x) a) b ≤ f l := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    refine ⟨(min_le_right _ _).trans ih.1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih.2 i hm)

theorem cap_le (W M s t p c : Nat) :
    rankCapV26 W M s t p c ≤ p*c ∧
    rankCapV26 W M s t p c ≤ greedy W M s t p c := by
  have hf := fold_bound (List.range (p+1)) (rankCutV26 W M s t p c) (p*c)
  obtain ⟨l,hl,he⟩ := greedy_cut W M s t p c
  exact ⟨hf.1,(hf.2 l (List.mem_range.mpr (by omega))).trans he.le⟩

theorem sound {u : RankOneKeyV26} (h : check u = true) : RankOneCheckV27 u := by
  intro L s p q hlinks hfeas
  let W := u.n-2
  let M := L.val-u.j
  have hw : W = u.n-2 := rfl
  obtain ⟨hs,hs',hp,hq,hp',hq',hpq,_⟩ := hfeas
  unfold check at h
  have e := every_at h L.isLt
  simp only [hlinks,decide_true,Bool.not_true,Bool.false_or] at e
  have e1 := every_at e (show s.val-2 < u.n-2-2 by omega)
  rw [Nat.sub_add_cancel hs] at e1
  have e2 := every_at e1 (show p.val-1 < u.n-2-2 by omega)
  rw [Nat.sub_add_cancel hp] at e2
  have e3 := every_at e2 (show q.val-1 < min (u.n-2-2) (u.n-2+s.val-p.val) by omega)
  rw [Nat.sub_add_cancel hq] at e3
  have h1 := cap_le W M s.val q.val p.val u.a
  have h2 := cap_le W M s.val s.val p.val u.a
  have h3 := cap_le W M s.val p.val q.val u.b
  have h4 := cap_le W M s.val s.val q.val u.b
  change rankOneImaxV26 u L.val +
    (min (rankCapV26 W M s.val q.val p.val u.a) (rankCapV26 W M s.val s.val p.val u.a) +
     min (rankCapV26 W M s.val p.val q.val u.b) (rankCapV26 W M s.val s.val q.val u.b) +
     s.val) < rankOneNeedV27 u
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e3
  rcases e3 with e3|e3
  · omega
  · change rankOneImaxV26 u L.val + upper W M s.val p.val q.val u.a u.b < rankOneNeedV27 u at e3
    unfold upper at e3
    omega

#print axioms sound
end Frankl78.Rank49
