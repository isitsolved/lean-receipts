import Erdos104Concentration
import Erdos104Scarcity
import Erdos104CutGraph

/-! The M3 sequence: restriction to actual records, induced expansion, and two vertex-sparse roles. -/

namespace Erdos104Expander
open Finset

/-- All restrictions preserve the original record identifiers and all their data. -/
theorem m3 {I V E : Type} [DecidableEq V] [DecidableEq E]
    (points : I → Finset V) (edges : I → Finset E)
    (support : I → E → Finset V)
    (roleCurves : I → Fin 3 → ℕ → Set (Finset V))
    (ground : ∀ i e, e ∈ edges i → support i e ⊆ points i)
    (three : ∀ i e, e ∈ edges i → (support i e).card = 3)
    (unique : ∀ i e, e ∈ edges i → ∀ f, f ∈ edges i → ∀ x y : V, x ≠ y →
      x ∈ support i e → y ∈ support i e → x ∈ support i f → y ∈ support i f → e = f)
    (quadBound : ∀ i (es : Finset E), es ⊆ edges i → ∀ W : Finset V,
      (internal es (support i) W).card ≤ W.card^2)
    (roleOnce : ∀ i r d A, A ∈ roleCurves i r d → ∀ e ∈ edges i, (support i e ∩ A).card ≤ 1)
    (δ : ℝ) (hδ : 0 < δ)
    (dense : ∀ n : ℕ, ∃ i : I, n+1 ≤ (points i).card ∧ δ * ((points i).card : ℝ)^2 ≤ (edges i).card)
    (twoSparse : ∀ r s : Fin 3, r ≠ s → ∀ d k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ i : I, N ≤ (points i).card → ∀ A : Finset V, A ∈ roleCurves i r d →
        ∀ B : Finset V, B ∈ roleCurves i s k →
          (((bearing (edges i) (support i) (points i) A) ∩
              (bearing (edges i) (support i) (points i) B)).card : ℝ)
            ≤ ε * ((points i).card : ℝ)^2) :
    ∃ γ > 0, ∃ excluded : Fin 3, ∃ idx : ℕ → I, ∃ W : ℕ → Finset V, ∃ K : ℕ → Finset E,
      (∀ n, n ≤ (points (idx n)).card ∧ W n ⊆ points (idx n) ∧
        K n ⊆ edges (idx n) ∧ γ*(n : ℝ)/2 ≤ (W n).card ∧
        γ*((W n).card : ℝ)^2/2 ≤ (K n).card ∧
        (∀ e ∈ K n, support (idx n) e ⊆ W n) ∧
        (∀ v ∈ W n, γ * (((W n).erase v).card : ℝ) ≤ degree (K n) (support (idx n)) (W n) v) ∧
        (∀ U Z : Finset V, Disjoint U Z → U ∪ Z = W n → U.card ≤ Z.card →
          γ * (W n).card * U.card ≤ (graphCut (K n) (support (idx n)) U Z).card)) ∧
      (∀ q : Fin 3, q ≠ excluded → ∀ d : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n, N ≤ n → ∀ A : Finset V, A ∈ roleCurves (idx n) q d →
          (((W n) ∩ A).card : ℝ) ≤ ε * (W n).card) := by
  classical
  let C (i : I) (r : Fin 3) (d : ℕ) : Set (Finset E) :=
    (bearing (edges i) (support i) (points i)) '' roleCurves i r d
  have subC (i : I) (r : Fin 3) (d : ℕ) (A : Finset E) (h : A ∈ C i r d) : A ⊆ edges i := by
    rcases h with ⟨B,_,rfl⟩
    intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).1
  have ds : ∀ n : ℕ, ∃ i : I, n ≤ (points i).card ∧
      δ * ((points i).card : ℝ)^2 ≤ (edges i).card := by
    intro n
    obtain ⟨i,hp,hd⟩ := dense n
    exact ⟨i,(Nat.le_succ n).trans hp,hd⟩
  have ts (r s : Fin 3) (hrs : r ≠ s) (d k : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ N : ℕ, ∀ i : I, N ≤ (points i).card → ∀ A : Finset E, A ∈ C i r d →
        ∀ B : Finset E, B ∈ C i s k → ((A ∩ B).card : ℝ) ≤ ε * ((points i).card : ℝ)^2 := by
    obtain ⟨N,hN⟩ := twoSparse r s hrs d k ε he
    refine ⟨N,?_⟩
    intro i hi A ha B hb
    rcases ha with ⟨A',ha',rfl⟩
    rcases hb with ⟨B',hb',rfl⟩
    exact hN _ hi _ ha' _ hb'
  obtain ⟨γ,hγ,p,idx,kept,hkept,hsparse⟩ :=
    select_sparse_roles (fun i => (points i).card) edges C subC δ hδ ds ts
  have internalFull (n : ℕ) : internal (kept n) (support (idx n)) (points (idx n)) = kept n := by
    apply filter_true_of_mem
    exact fun _ he => ground _ _ ((hkept n).2.1 he)
  have chooseW (n : ℕ) :
      ∃ W : Finset V, W ⊆ points (idx (n+1)) ∧ W.Nonempty ∧
        (γ * (points (idx (n+1))).card / 2) * W.card ≤ (internal (kept (n+1)) (support (idx (n+1))) W).card ∧
        (∀ v ∈ W, γ * ((W.erase v).card : ℝ) ≤ degree (kept (n+1)) (support (idx (n+1))) W v) ∧
        (∀ U Z : Finset V, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
          γ * W.card * U.card ≤ (graphCut (kept (n+1)) (support (idx (n+1))) U Z).card) := by
    apply extract_graph (kept (n+1)) (support (idx (n+1)))
    · exact fun e he => three _ _ ((hkept _).2.1 he)
    · exact fun e he f hf => unique _ _ ((hkept _).2.1 he) _ ((hkept _).2.1 hf)
    · apply card_pos.mp
      have := (hkept (n+1)).1
      omega
    · exact hγ
    · rw [internalFull]
      exact (hkept _).2.2
  choose W hW using chooseW
  let j (n : ℕ) := idx (n+1)
  let K (n : ℕ) := internal (kept (n+1)) (support (j n)) (W n)
  have kSub (n : ℕ) : K n ⊆ kept (n+1) := filter_subset _ _
  have kGround (n : ℕ) (e : E) (he : e ∈ K n) : support (j n) e ⊆ W n :=
    (mem_filter.mp he).2
  have kIn (n : ℕ) {S : Finset V} (hS : S ⊆ W n) :
      internal (K n) (support (j n)) S = internal (kept (n+1)) (support (j n)) S := by
    ext e
    simp only [internal, K, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hS⟩, h.2⟩⟩
  have rel (n : ℕ) : γ*(points (j n)).card/2 ≤ (W n).card := by
    refine size_lower γ _ _ _ (card_pos.mpr (hW n).2.1) (hW n).2.2.1 ?_
    exact_mod_cast quadBound (j n) (kept (n+1)) (hkept (n+1)).2.1 (W n)
  have lowerDeg (n : ℕ) (v : V) (hv : v ∈ W n) :
      γ * (((W n).erase v).card : ℝ) ≤ degree (K n) (support (j n)) (W n) v := by
    unfold degree
    rw [kIn n (Subset.refl _)]
    exact (hW n).2.2.2.1 v hv
  refine ⟨γ,hγ,p,j,W,K,?_,?_⟩
  · intro n
    have hbase : n ≤ (points (j n)).card := (Nat.le_succ n).trans (hkept (n+1)).1
    have hcap : (W n).card ≤ (points (j n)).card := card_le_card (hW n).1
    have hbaseR : (n : ℝ) ≤ (points (j n)).card := by exact_mod_cast hbase
    have hcapR : ((W n).card : ℝ) ≤ (points (j n)).card := by exact_mod_cast hcap
    refine ⟨hbase,(hW n).1,(kSub n).trans (hkept (n+1)).2.1,?_,?_,kGround n,lowerDeg n,?_⟩
    · have hh := mul_le_mul_of_nonneg_left hbaseR hγ.le
      have hrel := rel n
      linarith only [hh,hrel]
    · have hd : (γ * (points (j n)).card / 2) * (W n).card ≤ ((K n).card : ℝ) := (hW n).2.2.1
      calc
        γ*((W n).card : ℝ)^2/2 = (γ*(W n).card/2)*(W n).card := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcapR hγ.le) (by norm_num))
            (Nat.cast_nonneg _)).trans hd
    · intro U Z hd he hsm
      have hU : U ⊆ W n := he ▸ subset_union_left
      have hZ : Z ⊆ W n := he ▸ subset_union_right
      unfold graphCut across
      rw [kIn n hU,kIn n hZ,kIn n (he ▸ Subset.refl _)]
      exact (hW n).2.2.2.2 U Z hd he hsm
  · intro q hqp d ε hε
    have hpos : 0 < ε*(γ/2)^3 := mul_pos hε (pow_pos (by linarith) 3)
    obtain ⟨N,hN⟩ := hsparse q hqp d (ε*(γ/2)^3) hpos
    refine ⟨N,fun n hn A ha => ?_⟩
    have hncard : 2 ≤ (W n).card := by
      have hp : (0 : ℝ) < ((points (j n)).card : ℝ) := by
        exact_mod_cast (show 0 < (points (j n)).card from lt_of_lt_of_le (Nat.succ_pos n) (hkept (n+1)).1)
      have hw : (0 : ℝ) < ((W n).card : ℝ) := by
        exact_mod_cast card_pos.mpr (hW n).2.1
      have hden : (γ * (points (j n)).card / 2) * (W n).card ≤ ((K n).card : ℝ) :=
        (hW n).2.2.1
      have hkpos : (0 : ℝ) < (K n).card := (mul_pos (div_pos (mul_pos hγ hp) (by norm_num)) hw).trans_le hden
      have hk : (K n).Nonempty := card_pos.mp (by exact_mod_cast hkpos)
      obtain ⟨e,he⟩ := hk
      have hx := card_le_card (kGround n e he)
      rw [three _ _ ((kSub n).trans (hkept (n+1)).2.1 he)] at hx
      omega
    refine scarcity_vertices (K n) (support (j n)) (W n) (W n ∩ A) inter_subset_left
      hncard γ ε (points (j n)).card hγ hε.le (rel n) (lowerDeg n) ?_ ?_
    · intro e he
      have he' : e ∈ edges (j n) := (kSub n).trans (hkept (n+1)).2.1 (mem_filter.mp he).1
      apply (card_le_card ?_).trans (roleOnce (j n) q d A ha e he')
      exact fun _ hv => mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp (mem_inter.mp hv).2).2⟩
    · let BA := bearing (edges (j n)) (support (j n)) (points (j n)) A
      have hBA : BA ∈ C (j n) q d := ⟨A,ha,rfl⟩
      have hUpper := hN (n+1) (hn.trans (Nat.le_succ n)) BA hBA
      have hSub : bearing (K n) (support (j n)) (W n) (W n ∩ A) ⊆ kept (n+1) ∩ BA := by
        intro e he
        have hh := mem_filter.mp he
        have hk := (mem_filter.mp hh.1).1
        refine mem_inter.mpr ⟨kSub n hk, ?_⟩
        apply mem_filter.mpr
        have he' : e ∈ edges (j n) := (kSub n).trans (hkept (n+1)).2.1 hk
        refine ⟨mem_filter.mpr ⟨he',ground _ _ he'⟩,?_⟩
        obtain ⟨v,hv⟩ := hh.2
        exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp (mem_inter.mp hv).2).2⟩⟩
      have hle : ((bearing (K n) (support (j n)) (W n) (W n ∩ A)).card : ℝ) ≤
          (kept (n+1) ∩ BA).card := by exact_mod_cast card_le_card hSub
      exact hle.trans hUpper

end Erdos104Expander
#print axioms Erdos104Expander.m3
