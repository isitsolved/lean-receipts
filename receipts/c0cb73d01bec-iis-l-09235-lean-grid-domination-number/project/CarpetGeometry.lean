import CarpetBasic

namespace Carpet

theorem mem_blocks_succ_iff (k : ℕ) (x y : ℤ) :
    (x,y) ∈ blocks (k+1) ↔ (x/3,y/3) ∈ blocks k ∧ ¬(x%3=1 ∧ y%3=1) := by
  simp only [blocks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
    Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩, h, ⟨i,j⟩, ⟨hh, ⟨⟨hi,hI⟩,hj,hJ⟩⟩, rfl, rfl⟩
    simp only at *
    have ha : (3*a+i)/3=a := by omega
    have hb : (3*b+j)/3=b := by omega
    rw [ha,hb]
    refine ⟨h, ?_⟩
    rintro ⟨h1,h2⟩
    exact hh (Prod.ext (by simpa only using (show i=1 by omega)) (by simpa only using (show j=1 by omega)))
  · rintro ⟨h,hh⟩
    refine ⟨(x/3,y/3),h,(x%3,y%3),⟨?_,⟨⟨by omega,by omega⟩,by omega,by omega⟩⟩,by omega,by omega⟩
    simpa only [ne_eq,Prod.mk.injEq] using hh

theorem block_bounds {k : ℕ} {b : Block} (hb : b ∈ blocks k) :
    0 ≤ b.1 ∧ b.1 < (3:ℤ)^k ∧ 0 ≤ b.2 ∧ b.2 < (3:ℤ)^k := by
  obtain ⟨x,y⟩ := b
  induction k generalizing x y with
  | zero => simp [blocks] at hb; rcases hb with ⟨rfl,rfl⟩; decide
  | succ k ih =>
    obtain ⟨hp,_⟩ := (mem_blocks_succ_iff k x y).mp hb
    have hb := ih _ _ hp
    simp only at hb ⊢
    rw [pow_succ]
    omega

theorem edge_mem (k : ℕ) (s : Dir) (i : ℤ) (hi : 0 ≤ i) (hI : i < (3:ℤ)^k) :
    edge (3^k) s i ∈ blocks k := by
  induction k generalizing i with
  | zero =>
    have : i=0 := by simpa using (show i=0 by simp only [pow_zero] at hI; omega)
    subst i
    fin_cases s <;> decide
  | succ k ih =>
    simp only [pow_succ] at hI
    have h := ih (i/3) (by omega) (by omega)
    fin_cases s <;> simp [edge, pow_succ, mem_blocks_succ_iff] at h ⊢ <;>
      convert h using 1 <;> congr 1 <;> omega

theorem nbr_edge_out (k : ℕ) (s : Dir) (i : ℤ) :
    nbr (edge (3^k) s i) s ∉ blocks k := by
  intro h
  have hb := block_bounds h
  fin_cases s <;> simp [edge,nbr] at hb <;> omega

theorem nbr_edge_forward (N : ℕ) (s : Dir) (i : ℤ) :
    nbr (edge N s i) (s+1) = edge N s (i+1) := by
  fin_cases s <;> simp [edge,nbr] <;> omega

theorem edge_next_side (N : ℕ) (s : Dir) :
    edge N s ((N:ℤ)-1) = edge N (s+1) 0 := by
  fin_cases s <;> simp [edge]

theorem nbr_edge_hole (k : ℕ) (s : Dir) (i : ℤ)
    (hi : i = 1 ∨ i = (3:ℤ)^(k+1)-2) :
    nbr (edge (3^(k+1)) s i) (s+2) ∉ blocks (k+1) := by
  rcases hi with rfl|rfl <;> fin_cases s <;>
    simp [edge,nbr,mem_blocks_succ_iff,pow_succ] <;> omega

end Carpet
