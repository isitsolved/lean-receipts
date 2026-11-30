import CarpetGeometry

namespace Carpet
open Finset

private theorem forbid {B : Finset Block} {D : Finset Vertex}
    (U : ∀q ∈ ports B, dup D q=0) {b : Block} (hb : b ∈ B) (s : Dir)
    {i j : Loc} (hi : (b,i) ∈ closed (b,.mid s)) (hj : (b,j) ∈ closed (b,.mid s))
    (hn : i≠j) (sel : (b,i) ∈ D) : (b,j) ∉ D := by
  intro bad
  have cnt := U (b,s) (by simp [ports,hb])
  change (closed (b,.mid s) ∩ D).card - 1 = 0 at cnt
  have small : (closed (b,.mid s) ∩ D).card ≤ 1 := by omega
  have eq := card_le_one.mp small _ (mem_inter.mpr ⟨hi,sel⟩) _ (mem_inter.mpr ⟨hj,bad⟩)
  exact hn (congrArg Prod.snd eq)

/-- A sole side endpoint cannot be followed by a forced opposite corner next to the first hole. -/
theorem special_local_start {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks (k+1)) D) (s : Dir)
    (hdup : ∀q∈ports (blocks (k+1)), dup D q=0)
    (M : (edge (3^(k+1)) s 0, Loc.mid s) ∈ D)
    (M1 : (edge (3^(k+1)) s 1, Loc.mid s) ∉ D)
    (f : (edge (3^(k+1)) s 1, Loc.corner (s+1)) ∈ D)
    (inward_abs : (edge (3^(k+1)) s 1, Loc.mid (s+2)) ∉ D) : False := by
  let A := edge (3^(k+1)) s 0
  let B := edge (3^(k+1)) s 1
  have hn : 3 ≤ (3:ℤ)^(k+1) := by rw [pow_succ]; have := one_le_pow₀ (by decide : (1:ℤ) ≤ 3) (n:=k); omega
  have ha : A ∈ blocks (k+1) := edge_mem _ _ _ (by omega) (by omega)
  have hb : B ∈ blocks (k+1) := edge_mem _ _ _ (by omega) (by omega)
  have na : nbr B (s+3) = A := by fin_cases s <;> simp [B,A,nbr,edge] <;> omega
  have out : ∀ l : Loc, (nbr B s,l) ∉ D := fun l hl => nbr_edge_out _ _ _ (h.1 _ hl)
  have hole : ∀ l : Loc, (nbr B (s+2),l) ∉ D := fun l hl => nbr_edge_hole _ _ _ (by tauto) (h.1 _ hl)
  have noA : (A,Loc.corner (s+1)) ∉ D := forbid hdup ha s (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) M
  have noB : (B,Loc.corner (s)) ∉ D := forbid hdup hb s (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) f
  have nSel : (B,Loc.mid (s+3)) ∈ D := by
    obtain ⟨v,hv⟩ := h.2 B hb (.corner (s))
    obtain ⟨hc,hd⟩ := mem_inter.mp hv
    change (B,Loc.mid s) ∉ D at M1
    fin_cases s <;> simp [closed,Fin.add_def] at hc na noA noB out M1 ⊢ <;>
      rcases hc with h'|h'|h'|h'|h' <;> subst v <;> first | assumption | solve_by_elim | (exfalso; exact noA (na ▸ hd))
  have noBack : (B,Loc.corner (s+3)) ∉ D := forbid hdup hb (s+3) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) nSel
  have noBack' : (B,Loc.corner (s+2)) ∉ D := forbid hdup hb (s+1) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) f
  obtain ⟨v,hv⟩ := h.2 B hb (.mid (s+2))
  obtain ⟨hc,hd⟩ := mem_inter.mp hv
  change (B,Loc.mid (s+2)) ∉ D at inward_abs
  fin_cases s <;> simp [closed,Fin.add_def] at hc noBack noBack' hole inward_abs <;>
    rcases hc with h'|h'|h'|h' <;> subst v <;> solve_by_elim

/-- A sole side endpoint cannot be followed by a forced opposite corner next to the first hole. -/
theorem special_local_end {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks (k+1)) D) (s : Dir)
    (hdup : ∀q∈ports (blocks (k+1)), dup D q=0)
    (M : (edge (3^(k+1)) s ((3:ℤ)^(k+1)-1), Loc.mid s) ∈ D)
    (M1 : (edge (3^(k+1)) s ((3:ℤ)^(k+1)-2), Loc.mid s) ∉ D)
    (f : (edge (3^(k+1)) s ((3:ℤ)^(k+1)-2), Loc.corner (s)) ∈ D)
    (inward_abs : (edge (3^(k+1)) s ((3:ℤ)^(k+1)-2), Loc.mid (s+2)) ∉ D) : False := by
  let A := edge (3^(k+1)) s ((3:ℤ)^(k+1)-1)
  let B := edge (3^(k+1)) s ((3:ℤ)^(k+1)-2)
  have hn : 3 ≤ (3:ℤ)^(k+1) := by rw [pow_succ]; have := one_le_pow₀ (by decide : (1:ℤ) ≤ 3) (n:=k); omega
  have ha : A ∈ blocks (k+1) := edge_mem _ _ _ (by omega) (by omega)
  have hb : B ∈ blocks (k+1) := edge_mem _ _ _ (by omega) (by omega)
  have na : nbr B (s+1) = A := by fin_cases s <;> simp [B,A,nbr,edge] <;> omega
  have out : ∀ l : Loc, (nbr B s,l) ∉ D := fun l hl => nbr_edge_out _ _ _ (h.1 _ hl)
  have hole : ∀ l : Loc, (nbr B (s+2),l) ∉ D := fun l hl => nbr_edge_hole _ _ _ (by tauto) (h.1 _ hl)
  have noA : (A,Loc.corner (s)) ∉ D := forbid hdup ha s (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) M
  have noB : (B,Loc.corner (s+1)) ∉ D := forbid hdup hb s (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) f
  have nSel : (B,Loc.mid (s+1)) ∈ D := by
    obtain ⟨v,hv⟩ := h.2 B hb (.corner (s+1))
    obtain ⟨hc,hd⟩ := mem_inter.mp hv
    change (B,Loc.mid s) ∉ D at M1
    fin_cases s <;> simp [closed,Fin.add_def] at hc na noA noB out M1 ⊢ <;>
      rcases hc with h'|h'|h'|h'|h' <;> subst v <;> first | assumption | solve_by_elim | (exfalso; exact noA (na ▸ hd))
  have noBack : (B,Loc.corner (s+2)) ∉ D := forbid hdup hb (s+1) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) nSel
  have noBack' : (B,Loc.corner (s+3)) ∉ D := forbid hdup hb (s+3) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> simp [closed, Fin.add_def]) (by fin_cases s <;> decide) f
  obtain ⟨v,hv⟩ := h.2 B hb (.mid (s+2))
  obtain ⟨hc,hd⟩ := mem_inter.mp hv
  change (B,Loc.mid (s+2)) ∉ D at inward_abs
  fin_cases s <;> simp [closed,Fin.add_def] at hc noBack noBack' hole inward_abs <;>
    rcases hc with h'|h'|h'|h' <;> subst v <;> solve_by_elim

#print axioms special_local_start
#print axioms special_local_end
end Carpet
