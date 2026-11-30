import CarpetSide
import CarpetAggregation
import CarpetLocal

namespace Carpet

private theorem edge_inj' (N : ℕ) (s : Dir) {i j : ℤ} (h : edge N s i = edge N s j) : i=j := by
  fin_cases s <;> simp [edge] at h <;> omega

private theorem inner_ne {N : ℕ} (hn : 3≤N) (s : Dir) (i : ℤ) :
    edge N s i ≠ edge N (s+2) 0 ∧ edge N s i ≠ edge N (s+2) ((N:ℤ)-1) := by
  fin_cases s <;> simp [edge] <;> omega

theorem lower
    {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks (k+1)) D) :
    2*(blocks (k+1)).card+2 ≤ D.card := by
  classical
  by_contra! small
  let N := 3^(k+1)
  have hn : 3≤N := by
    dsimp [N]
    rw [pow_succ]
    have hh : 0 < (3:ℕ)^k := by positivity
    omega
  have hm := midpoint_budget h
  have bud : (selectedEnds (blocks (k+1)) D).card +
      (∑ p ∈ ports (blocks (k+1)), dup D p) ≤ 2 := by omega
  obtain ⟨⟨b,s⟩, hp, spec, only, nodup, endAll⟩ :=
    separated_ends hn (face_has_defect h) bud
  have atMid := (Finset.mem_filter.mp hp).2.1
  have castN : (N:ℤ)=(3:ℤ)^(k+1) := by simp [N]
  have bM (i : ℤ) (hi : 0 ≤ i) (hI : i < (N:ℤ)) : edge N s i ∈ blocks (k+1) :=
    edge_mem (k+1) s _ hi (by rwa [←castN])
  have sel (i : ℕ) (hi : i<N) (hs : (edge N s i,Loc.mid s) ∈ D) : edge N s i=b := by
    have he : (edge N s i,s) ∈ selectedEnds (blocks (k+1)) D := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bM i (by positivity) (by exact_mod_cast hi), Finset.mem_univ _⟩, hs, nbr_edge_out (k+1) s i⟩
    exact congrArg Prod.fst (only _ he (Or.inl ⟨⟨i,hi⟩,rfl⟩))
  have inner (i : ℤ) (hi : 0 ≤ i) (hI : i < (N:ℤ))
      (hHole : i=1 ∨ i=(3:ℤ)^(k+1)-2) : (edge N s i,Loc.mid (s+2)) ∉ D := by
    intro hx
    have he : (edge N s i,s+2) ∈ selectedEnds (blocks (k+1)) D := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨bM i hi hI,Finset.mem_univ _⟩, hx, nbr_edge_hole k s i hHole⟩
    have hc := endHits_card_eq_two (endAll _ he)
    exact hc.elim (inner_ne hn s i).1 (inner_ne hn s i).2
  change b=edge N s 0 ∨ b=edge N s ((N:ℤ)-1) at spec
  have lastN : ((N-1:ℕ):ℤ)=(N:ℤ)-1 := by rw [Nat.cast_sub (by omega : 1≤N)]; simp
  have prevN : ((N-2:ℕ):ℤ)=(N:ℤ)-2 := by rw [Nat.cast_sub (by omega : 2≤N)]; simp
  rcases spec with he | he
  · subst b
    have hpath := (force_far_corner h hn (e:=0) (by simpa using only) nodup).1 rfl
    apply special_local_start h s nodup (by simpa using atMid) _ hpath
      (inner 1 (by omega) (by omega) (Or.inl rfl))
    intro x
    have bad := sel 1 (by omega) (by simpa using x)
    have zz := edge_inj' N s bad
    norm_num at zz
  · subst b
    have unique' : ∀ q∈selectedEnds (blocks (k+1)) D, EndHits N q s →
        q=(edge N s (N-1:ℕ),s) := by rwa [lastN]
    have hpath := (force_far_corner h hn (e:=N-1) unique' nodup).2 rfl
    have eq1 : ((N-1:ℕ):ℤ)=(3:ℤ)^(k+1)-1 := by rwa [←castN]
    have eq2 : ((N-2:ℕ):ℤ)=(3:ℤ)^(k+1)-2 := by rwa [←castN]
    apply special_local_end h s nodup (by simpa only [castN] using atMid) _
      (by rwa [eq2] at hpath) (inner _ (by omega) (by omega) (Or.inr rfl))
    intro x
    have bad := sel (N-2) (by omega) (by rwa [eq2])
    have zz := edge_inj' N s bad
    omega

end Carpet
