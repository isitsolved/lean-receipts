import DecayCopies

namespace DecayClassification

theorem clique_in_part {n g k : ℕ} (hg : 0 < g) (c : Fin n × Fin n → ℕ)
    (c' : Fin (n*g) × Fin (n*g) → ℕ)
    (extends_color : ∀ e ∈ internal n g, c' e = originalColor c e) :
    MonoClique (g*k) c' → MonoClique k c := by
  classical
  rintro ⟨s,hs,color,mono⟩
  let part' : Fin (n*g) → Fin g := part
  obtain ⟨i,_,count⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := s) (t := Finset.univ) (f := part')
    (fun _ _ => Finset.mem_univ _) ⟨⟨0,hg⟩,Finset.mem_univ _⟩
    (by simpa using hs.ge : (Finset.univ : Finset (Fin g)).card * k ≤ s.card)
  let H := s.filter fun e => part' e = i
  have fix {w} (hw : w ∈ H) : part w = i := (Finset.mem_filter.mp hw).2
  have rebuild {w} (hw : w ∈ H) : replica (origin w) i = w := by rw [← fix hw,replica_origin_part]
  have hinj : Set.InjOn origin (H : Set (Fin (n*g))) := by
    intro w hw v hv eq
    have copy := congrArg (fun x => replica x i) eq
    simpa only [rebuild hw,rebuild hv] using copy
  have enough : k ≤ (H.image origin).card := by rw [Finset.card_image_of_injOn hinj]; exact count
  obtain ⟨K,hK,hcard⟩ := Finset.exists_subset_card_eq enough
  refine ⟨K,hcard,color,?_⟩
  intro x hx y hy hxy
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (hK hx)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hK hy)
  have horder : w < v := by
    have h := replica_lt i i hxy
    simpa only [rebuild hw,rebuild hv] using h
  have edge : (w,v) ∈ internal n g := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,horder⟩,(fix hw).trans (fix hv).symm⟩
  exact (extends_color (w,v) edge).symm.trans
    (mono w (Finset.mem_filter.mp hw).1 v (Finset.mem_filter.mp hv).1 horder)

theorem edge_count_large {n B : ℕ} (h : B < n) : B ≤ (edges n).card := by
  let f (i : Fin B) : Fin n × Fin n := (⟨i.val,by omega⟩, ⟨B,h⟩)
  have card : (Finset.univ : Finset (Fin B)).card ≤ (edges n).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · intro i _ j _ eq
      exact Fin.ext (congrArg (fun e : Fin n × Fin n => e.1.val) eq)
  simpa using card

/-- Removing a scale factor may change the size of the forbidden clique. -/
theorem remove_scale (a : ℕ → ℝ) (hA : Admissible a) {γ : ℝ} (hγ : 1 ≤ γ)
    (bad : ¬DecayRamsey (fun i => γ*a i)) : ¬DecayRamsey a := by
  classical
  obtain ⟨_,ha,m,hm⟩ := hA
  obtain ⟨g,hg⟩ := exists_nat_gt γ
  have hg' : 0 < g := by exact_mod_cast (show 0 < (g:ℝ) by linarith)
  unfold DecayRamsey at bad
  push_neg at bad
  obtain ⟨k,hk,old⟩ := bad
  obtain ⟨B,room⟩ := eventual_capacity a m hm
  intro ramsey
  obtain ⟨L,must⟩ := ramsey (g*k) (by nlinarith [Nat.mul_le_mul_right k (show 1 ≤ g by omega)])
  obtain ⟨n,hn,c,bounded,free⟩ := old (max (B+1) L)
  have nn : n ≤ n*g := by nlinarith [Nat.mul_le_mul_left n (show 1 ≤ g by omega)]
  let E := edges (n*g)
  let F := internal n g
  let cap i := ⌊a i * E.card⌋₊
  have reserves := room E.card (edge_count_large (by omega : B < n*g))
  have ok : ∀ i, (F.filter (fun e => originalColor c e = i)).card ≤ cap i := by
    intro i
    have h1 : ((F.filter (fun e => originalColor c e = i)).card : ℝ) ≤
        ((edges n).filter (fun e => c e = i)).card * (g:ℝ) := by exact_mod_cast internal_count g c i
    have h2 := mul_le_mul_of_nonneg_right (bounded i) (show (0:ℝ) ≤ g by positivity)
    have h3 : ((edges n).card : ℝ)*((g:ℝ)*g) ≤ E.card := by exact_mod_cast copy_capacity n g
    have h4 := mul_le_mul_of_nonneg_left h3 (ha i).le
    have h5 := mul_le_mul_of_nonneg_right hg.le
      (mul_nonneg (mul_nonneg (ha i).le (show (0:ℝ) ≤ (edges n).card by positivity)) (show (0:ℝ) ≤ g by positivity))
    apply Nat.le_floor
    dsimp only at h2
    nlinarith
  obtain ⟨c',agrees,newbound⟩ := extend_partial E F (Finset.filter_subset _ _) (originalColor c) cap
    (Finset.range m) ok reserves
  have bound : Bounded a c' := by
    intro i
    exact le_trans (by exact_mod_cast newbound i) (Nat.floor_le (mul_nonneg (ha i).le (by positivity)))
  exact free (clique_in_part hg' c c' agrees (must (n*g) (by omega) c' bound))

#print axioms remove_scale
end DecayClassification
