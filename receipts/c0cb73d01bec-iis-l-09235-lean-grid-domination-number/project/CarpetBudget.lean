import CarpetBasic

namespace Carpet
open Finset

/-- The two side midpoints a vertex could cover in the infinite array of rings. -/
private def hitPorts : Vertex → Finset Port
  | (b,.mid s) => {(b,s), (nbr b s,s+2)}
  | (b,.corner s) => {(b,s), (b,s+3)}

@[local simp] private theorem mid_ne_corner (i j : Dir) : Loc.mid i ≠ Loc.corner j := by
  intro he; cases he

@[local simp] private theorem corner_ne_mid (i j : Dir) : Loc.corner i ≠ Loc.mid j := by
  intro he; cases he

private theorem hit_iff (p : Port) (v : Vertex) :
    v ∈ closed (p.1,.mid p.2) ↔ p ∈ hitPorts v := by
  rcases p with ⟨⟨a,b⟩,s⟩
  rcases v with ⟨⟨x,y⟩,j|j⟩ <;> fin_cases s <;> fin_cases j <;>
    norm_num [closed, hitPorts, nbr, Prod.ext_iff, Fin.add_def, Fin.ext_iff] <;> omega

private theorem hits_size (B : Finset Block) (v : Vertex) (hv : v.1 ∈ B) :
    (ports B ∩ hitPorts v).card + (if ∃ s, v.2 = Loc.mid s ∧ nbr v.1 s ∉ B then 1 else 0) = 2 := by
  rcases v with ⟨b,s|s⟩
  · by_cases h : nbr b s ∈ B
    · have hu : (ports B ∩ hitPorts (b,.mid s)) = {(b,s),(nbr b s,s+2)} := by
        apply inter_eq_right.mpr
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact mem_product.mpr ⟨hv,mem_univ _⟩
        · obtain rfl := mem_singleton.mp hu
          exact mem_product.mpr ⟨h,mem_univ _⟩
      rw [hu]
      simp only [Loc.mid.injEq, exists_eq_left', h, not_true_eq_false, if_false, add_zero]
      apply card_pair
      intro he
      have hs : s = s+2 := congrArg Prod.snd he
      fin_cases s <;> contradiction
    · have hu : (ports B ∩ hitPorts (b,.mid s)) = {(b,s)} := by
        ext p
        simp only [mem_inter,hitPorts,mem_insert,mem_singleton,ports, mem_product,mem_univ,and_true]
        constructor
        · rintro ⟨hp, hp'|rfl⟩
          · exact hp'
          · contradiction
        · rintro rfl
          exact ⟨hv, Or.inl rfl⟩
      rw [hu]
      simp [h]
  · have hu : (ports B ∩ hitPorts (b,.corner s)) = {(b,s),(b,s+3)} := by
      apply inter_eq_right.mpr
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_product.mpr ⟨hv,mem_univ _⟩
      · obtain rfl := mem_singleton.mp hu
        exact mem_product.mpr ⟨hv,mem_univ _⟩
    rw [hu]
    fin_cases s <;> simp [Fin.add_def,Fin.ext_iff]


private theorem ends_count {B : Finset Block} {D : Finset Vertex} (h : Dominates B D) :
    (selectedEnds B D).card = ∑ v ∈ D, if ∃ s, v.2 = Loc.mid s ∧ nbr v.1 s ∉ B then 1 else 0 := by
  rw [← card_filter]
  apply card_bij (fun p _ => (p.1,Loc.mid p.2))
  · intro p hp
    obtain ⟨_,hv,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hv,p.2,rfl,hn⟩
  · rintro ⟨b,s⟩ _ ⟨c,t⟩ _ he
    simpa using he
  · rintro ⟨b,l⟩ hv
    obtain ⟨hv,s,hs,hn⟩ := mem_filter.mp hv
    change l = Loc.mid s at hs
    subst l
    have hb := h.1 _ hv
    exact ⟨(b,s),mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_univ _⟩,hv,hn⟩,rfl⟩

/-- Double counting all covered side midpoints records the exact loss at open
ends and at multiply covered midpoints. -/
theorem midpoint_budget {B : Finset Block} {D : Finset Vertex} (h : Dominates B D) :
    2*D.card = 4*B.card + (selectedEnds B D).card + ∑ p ∈ ports B, dup D p := by
  have sumCov : (∑ p ∈ ports B, cov D p) = ∑ v ∈ D, (ports B ∩ hitPorts v).card := by
    unfold cov
    simp_rw [inter_comm (closed _),← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    simp_rw [hit_iff]
  have sumHits := Finset.sum_congr (s₁:=D) (s₂:=D) rfl (fun v hv => hits_size B v (h.1 v hv))
  rw [sum_add_distrib,← ends_count h,← sumCov] at sumHits
  have sumDup : (∑ p ∈ ports B, cov D p) = 4*B.card + ∑ p ∈ ports B, dup D p := by
    have hcov : ∀ p ∈ ports B, cov D p = 1 + dup D p := by
      intro p hp
      have hh := h.2 p.1 (mem_product.mp hp).1 (.mid p.2)
      have hc := card_pos.mpr hh
      change 0 < cov D p at hc
      unfold dup
      omega
    rw [sum_congr rfl hcov, sum_add_distrib]
    simp [ports,mul_comm]
  rw [sumDup] at sumHits
  simp only [sum_const,smul_eq_mul] at sumHits
  omega

#print axioms midpoint_budget
end Carpet
