import CarpetGeometry
import CarpetFaces

namespace Carpet

private theorem arith0 : ∀ s : Dir, s+1+3=s ∧ s+3+1=s ∧ s+1+2=s+3 ∧
    s+3+2=s+1 ∧ s+1+1=s+2 ∧ s+2+1=s+3 ∧ s+2+2=s ∧
    s+2+3=s+1 ∧ s+3+3=s+2 ∧ s+1≠s ∧ s+2≠s ∧ s+3≠s := by decide

private theorem backward (N : ℕ) (s : Dir) (i : ℤ) :
    nbr (edge N s i) (s+3) = edge N s (i-1) := by
  fin_cases s <;> simp [edge,nbr] <;> omega

private theorem out_start (k : ℕ) (s : Dir) :
    nbr (edge (3^k) s 0) (s+3) ∉ blocks k := by
  intro h
  have hb := block_bounds h
  fin_cases s <;> simp [edge,nbr] at hb <;> omega

private theorem out_end (k : ℕ) (s : Dir) :
    nbr (edge (3^k) s ((3:ℤ)^k-1)) (s+1) ∉ blocks k := by
  intro h
  have hb := block_bounds h
  fin_cases s <;> simp [edge,nbr] at hb <;> omega

private theorem no_at {B : Finset Block} {D : Finset Vertex} (h : Dominates B D)
    {b : Block} (hb : b ∉ B) (l : Loc) : (b,l) ∉ D := fun hv => hb (h.1 (b,l) hv)

private theorem corner_cases {B : Finset Block} {D : Finset Vertex} (h : Dominates B D)
    {b : Block} (hb : b ∈ B) (s : Dir) :
    (b,Loc.corner s) ∈ D ∨ (b,Loc.mid s) ∈ D ∨ (b,Loc.mid (s+3)) ∈ D ∨
    (nbr b s,Loc.corner (s+3)) ∈ D ∨ (nbr b (s+3),Loc.corner (s+1)) ∈ D := by
  obtain ⟨v,hv⟩ := h.2 b hb (.corner s)
  obtain ⟨hv,hD⟩ := Finset.mem_inter.mp hv
  simp [closed] at hv
  rcases hv with h|h|h|h|h <;> subst v <;> tauto

private theorem exclusive {D : Finset Vertex} {p : Port} (hu : dup D p = 0)
    {a b : Vertex} (acd : a ∈ closed (p.1,.mid p.2) ∩ D)
    (bcd : b ∈ closed (p.1,.mid p.2) ∩ D) : a=b := by
  have hcard : (closed (p.1,.mid p.2) ∩ D).card ≤ 1 := by
    unfold dup cov at hu; omega
  exact Finset.card_le_one.mp hcard a acd b bcd

private theorem bmem {k : ℕ} (s : Dir) {i : ℕ} (hi : i < 3^k) :
    edge (3^k) s i ∈ blocks k := edge_mem k s i (by positivity) (by exact_mod_cast hi)

private theorem exclusive_side {k : ℕ} {D : Finset Vertex} {s : Dir} {i : ℕ}
    (hu : dup D (edge (3^k) s i,s) = 0) :
    ¬((edge (3^k) s i, Loc.corner s) ∈ D ∧ (edge (3^k) s i,Loc.corner (s+1)) ∈ D) := by
  rintro ⟨ha,hb⟩
  have q := exclusive hu (Finset.mem_inter.mpr ⟨by simp [closed],ha⟩)
    (Finset.mem_inter.mpr ⟨by simp [closed],hb⟩)
  have : s≠s+1 := by fin_cases s <;> decide
  simp [this] at q

private theorem force_first {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks k) D) (s : Dir)
    (M : (edge (3^k) s 0, Loc.mid s) ∉ D)
    (T : (edge (3^k) s 0, Loc.mid (s+3)) ∉ D) :
    (edge (3^k) s 0, Loc.corner s) ∈ D := by
  have q := corner_cases h (edge_mem k s 0 (by omega) (by positivity)) s
  exact q.resolve_right (by simp [M,T,no_at h (nbr_edge_out k s 0),no_at h (out_start k s)])

private theorem force_last {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks k) D) (s : Dir)
    (M : (edge (3^k) s ((3:ℤ)^k-1), Loc.mid s) ∉ D)
    (T : (edge (3^k) s ((3:ℤ)^k-1), Loc.mid (s+1)) ∉ D) :
    (edge (3^k) s ((3:ℤ)^k-1), Loc.corner (s+1)) ∈ D := by
  have hh : 0<(3:ℤ)^k := by positivity
  have q := corner_cases h (edge_mem k s ((3:ℤ)^k-1) (by omega) (by omega)) (s+1)
  obtain ⟨h1,_,_,_,h2,_⟩ := arith0 s
  simp only [h1,h2] at q
  exact q.resolve_right (by simp [M,T,no_at h (nbr_edge_out k s _),no_at h (out_end k s)])

private theorem joint {k : ℕ} {D : Finset Vertex} (h : Dominates (blocks k) D)
    (s : Dir) (i : ℕ) (hi : i+1 < 3^k)
    (M : (edge (3^k) s i, Loc.mid s) ∉ D)
    (M' : (edge (3^k) s (i+1:ℕ), Loc.mid s) ∉ D)
    (U : dup D (edge (3^k) s i,s+1) = 0) :
    (edge (3^k) s i,Loc.corner (s+1)) ∈ D ∨
    (edge (3^k) s (i+1:ℕ),Loc.corner s) ∈ D := by
  by_contra! hc
  have q := corner_cases h (bmem s (by omega : i<3^k)) (s+1)
  have q' := corner_cases h (bmem s hi) s
  obtain ⟨h1,_,h3,_,h5,_⟩ := arith0 s
  have hprev : nbr (edge (3^k) s (i+1:ℕ)) (s+3) = edge (3^k) s i := by
    rw [backward]; congr 1; omega
  have hnext : nbr (edge (3^k) s i) (s+1) = edge (3^k) s (i+1:ℕ) := by
    simpa using nbr_edge_forward (3^k) s i
  simp only [h1,h5,hnext,hprev] at q q'
  simp only [Nat.cast_add, Nat.cast_one] at hc M' q q' ⊢
  have A : (edge (3^k) s i,Loc.mid (s+1)) ∈ D := by
    simpa [hc.1,hc.2,M,no_at h (nbr_edge_out k s _)] using q
  have B : (edge (3^k) s (i+1:ℕ),Loc.mid (s+3)) ∈ D := by
    simpa [hc.1,hc.2,M',no_at h (nbr_edge_out k s _)] using q'
  have eq := exclusive U (Finset.mem_inter.mpr ⟨by simp [closed],A⟩)
    (Finset.mem_inter.mpr ⟨by simp [closed,hnext,h3],B⟩)
  have neq : s+1 ≠ s+3 := by fin_cases s <;> decide
  simp [neq] at eq


private theorem walk_right {A Z : ℕ → Prop} {i j : ℕ} (hij : i≤j)
    (E : ∀ t, i≤t → t<j → ¬(A t ∧ Z t))
    (J : ∀ t, i≤t → t<j → Z t ∨ A (t+1)) (h : A i) : A j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    have h' := ih (fun t hl hr => E t hl (by omega)) (fun t hl hr => J t hl (by omega))
    exact (J j hj (by omega)).resolve_left (fun hz => E j hj (by omega) ⟨h',hz⟩)

private theorem walk_left {A Z : ℕ → Prop} {i j : ℕ} (hij : i≤j)
    (E : ∀ t, i<t → t≤j → ¬(A t ∧ Z t))
    (J : ∀ t, i≤t → t<j → Z t ∨ A (t+1)) (h : Z j) : Z i := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    apply ih (fun t hl hr => E t hl (by omega)) (fun t hl hr => J t hl (by omega))
    exact (J j hj (by omega)).resolve_right (fun ha => E (j+1) (by omega) (by omega) ⟨ha,h⟩)

private theorem outside_sel {B : Finset Block} {D : Finset Vertex} {b : Block} {s : Dir}
    (hb : b ∈ B) (ho : nbr b s ∉ B) (hd : (b,Loc.mid s) ∈ D) :
    (b,s) ∈ selectedEnds B D := by simp [selectedEnds,ports,hb,ho,hd]

private theorem port_mem {B : Finset Block} {b : Block} (hb : b ∈ B) (s : Dir) :
    (b,s) ∈ ports B := by simp [ports,hb]

theorem face_has_defect {k : ℕ} {D : Finset Vertex}
    (h : Dominates (blocks k) D) (s : Dir) :
    (∃ p ∈ selectedEnds (blocks k) D, EndHits (3^k) p s) ∨
    ∃ p ∈ ports (blocks k), 0<dup D p ∧ DupHits (3^k) p s := by
  by_contra! hn
  have he := hn.1
  have hd := hn.2
  let N := 3^k
  have hN : 0<N := by dsimp [N]; positivity
  have lastN : ((N-1:ℕ):ℤ)=(3:ℤ)^k-1 := by rw [Nat.cast_sub (by omega : 1≤N)]; simp [N]
  have sel (i : ℕ) (hi : i<N) : (edge N s i,Loc.mid s) ∉ D := by
    intro hs
    exact he _ (outside_sel (bmem s hi) (nbr_edge_out k s i) hs) (Or.inl ⟨⟨i,hi⟩,rfl⟩)
  have sl : (edge N s 0, Loc.mid (s+3)) ∉ D := by
    intro hs
    exact he _ (outside_sel (edge_mem k s 0 (by omega) (by positivity)) (out_start k s) hs)
      (Or.inr (Or.inl rfl))
  have sr : (edge N s ((3:ℤ)^k-1), Loc.mid (s+1)) ∉ D := by
    intro hs
    have hp : 0 < (3:ℤ)^k := by positivity
    exact he _ (outside_sel (edge_mem k s _ (by omega) (by omega)) (out_end k s) hs)
      (Or.inr (Or.inr (by simp [N])))
  have U (i : ℕ) (hi : i<N) : dup D (edge N s i,s) = 0 := by
    by_contra! hp
    exact hd _ (port_mem (bmem s hi) s) (Nat.pos_of_ne_zero hp) ⟨⟨i,hi⟩,rfl,Or.inl rfl⟩
  have J (i : ℕ) (hi : i+1<N) :
      (edge N s i,Loc.corner (s+1)) ∈ D ∨ (edge N s (i+1:ℕ),Loc.corner s) ∈ D := by
    apply joint h s i hi (sel _ (by omega)) (sel _ hi)
    by_contra! hp
    exact hd _ (port_mem (bmem s (by omega : i<N)) (s+1)) (Nat.pos_of_ne_zero hp)
      ⟨⟨i,by omega⟩,rfl,Or.inr (Or.inl ⟨rfl,hi⟩)⟩
  have hfirst := force_first h s (by simpa using sel 0 hN) sl
  have hend : (edge N s (N-1:ℕ),Loc.corner (s+1)) ∈ D := by
    rw [lastN]
    apply force_last h s _ sr
    have := sel (N-1) (by omega)
    rwa [lastN] at this
  have hfinal : (edge N s (N-1:ℕ),Loc.corner s) ∈ D := by
    apply walk_right (A := fun i : ℕ => (edge N s i,Loc.corner s) ∈ D)
      (Z := fun i : ℕ => (edge N s i,Loc.corner (s+1)) ∈ D) (Nat.zero_le _)
    · exact fun i _ hi => exclusive_side (U i (by omega))
    · exact fun i _ hi => J i (by omega)
    · simpa using hfirst
  exact exclusive_side (U (N-1) (by omega)) ⟨hfinal,hend⟩


private theorem edge_inj (N : ℕ) (s : Dir) {i j : ℤ} (h : edge N s i = edge N s j) : i=j := by
  fin_cases s <;> simp [edge] at h <;> omega

/-- An exceptional end at index e leaves an otherwise unbroken strip along the side. -/
theorem force_far_corner {k e : ℕ} {D : Finset Vertex} {s : Dir}
    (h : Dominates (blocks k) D) (hN : 3≤3^k)
    (only : ∀ q∈selectedEnds (blocks k) D, EndHits (3^k) q s → q=(edge (3^k) s e,s))
    (nodup : ∀q∈ports (blocks k), dup D q=0) :
    (e=0 → (edge (3^k) s 1,Loc.corner (s+1)) ∈ D) ∧
    (e=3^k-1 → (edge (3^k) s (3^k-2:ℕ),Loc.corner s) ∈ D) := by
  let N := 3^k
  have hn : 3≤N := hN
  have hp : 0<(3:ℤ)^k := by positivity
  have lastN : ((N-1:ℕ):ℤ)=(3:ℤ)^k-1 := by rw [Nat.cast_sub (by omega : 1≤N)]; simp [N]
  have sel (i : ℕ) (hi : i<N) (hne : i≠e) : (edge N s i,Loc.mid s) ∉ D := by
    intro hM
    have heq := only _ (outside_sel (bmem s hi) (nbr_edge_out k s i) hM) (Or.inl ⟨⟨i,hi⟩,rfl⟩)
    exact hne (by exact_mod_cast edge_inj N s (congrArg Prod.fst heq))
  have sl : (edge N s 0, Loc.mid (s+3)) ∉ D := by
    intro hs
    have eq := only _ (outside_sel (edge_mem k s 0 (by omega) (by positivity)) (out_start k s) hs)
      (Or.inr (Or.inl rfl))
    have e' : s+3=s := congrArg Prod.snd eq
    fin_cases s <;> contradiction
  have sr : (edge N s ((3:ℤ)^k-1), Loc.mid (s+1)) ∉ D := by
    intro hs
    have eq := only _ (outside_sel (edge_mem k s _ (by omega) (by omega)) (out_end k s) hs)
      (Or.inr (Or.inr (by simp [N])))
    have e' : s+1=s := congrArg Prod.snd eq
    fin_cases s <;> contradiction
  have U (i : ℕ) (hi : i<N) := nodup (edge N s i,s) (port_mem (bmem s hi) s)
  have J (i : ℕ) (hi : i+1<N) (hne : i≠e) (hne' : i+1≠e) :
      (edge N s i,Loc.corner (s+1)) ∈ D ∨ (edge N s (i+1:ℕ),Loc.corner s) ∈ D := by
    apply joint h s i hi (sel _ (by omega) hne) (sel _ hi hne')
    exact nodup _ (port_mem (bmem s (by omega : i<N)) (s+1))
  constructor
  · intro he
    have hend : (edge N s (N-1:ℕ),Loc.corner (s+1)) ∈ D := by
      rw [lastN]
      apply force_last h s _ sr
      have := sel (N-1) (by omega) (by omega)
      rwa [lastN] at this
    have hh : (edge N s (1:ℕ),Loc.corner (s+1)) ∈ D := by
      apply walk_left (A := fun i : ℕ => (edge N s i,Loc.corner s) ∈ D)
        (Z := fun i : ℕ => (edge N s i,Loc.corner (s+1)) ∈ D) (j := N-1) (by omega)
      · exact fun i _ hi => exclusive_side (U i (by omega))
      · exact fun i hl hr => J i (by omega) (by omega) (by omega)
      · exact hend
    simpa using hh
  · intro he
    change e=N-1 at he
    have hfirst := force_first h s (by simpa using sel 0 (by omega) (by omega)) sl
    apply walk_right (A := fun i : ℕ => (edge N s i,Loc.corner s) ∈ D)
      (Z := fun i : ℕ => (edge N s i,Loc.corner (s+1)) ∈ D) (Nat.zero_le _)
    · exact fun i _ hi => exclusive_side (U i (by omega))
    · exact fun i hl hi => J i (by omega) (by omega) (by omega)
    · simpa using hfirst

end Carpet
