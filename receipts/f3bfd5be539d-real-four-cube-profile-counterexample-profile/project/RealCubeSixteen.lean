import RealCubeBudget

namespace RealCube
noncomputable section
open scoped Classical

private theorem cost_pair_two {s t x y : ℕ} (hs : s≤2) (ht : t≤2) (hx : 2≤x) (hy : 2≤y)
    (prod : 16≤x*y) (xs : price 4 s≤x) (yt : price 4 t≤y) :
    8 + (fee 7 s + fee 7 t) ≤ x+y := by
  have sum8 := beta_product (r:=16) (by decide) (by decide) prod
  change 8≤x+y at sum8
  interval_cases s <;> interval_cases t <;> norm_num [fee,price] at * <;> omega

private theorem some_singleton (S A B : Host) {h : ℝ} (hh : 0<h)
    (units : expansion 4 h A ⊆ S) (doubles : expansion 4 (2*h) B ⊆ S)
    (ha : A.card=16) (hb : B.card=2) (hs : S.card≤81) :
    ∃ p : Mask 4, (colorCell S h p).card ≤ 1 := by
  by_contra! all
  let n (p : Mask 4) := (colorCell B h p).card
  let v (p : Mask 4) := (colorCell S h p).card
  let f (p : Mask 4) := fee 7 (n p)
  have bound (p) : n p≤2 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hb.le
  have low (p : Mask 4) : 8 + (f p + f (flip p)) ≤ v p + v (flip p) :=
    cost_pair_two (bound p) (bound _) (all _) (all _) (ha ▸ color_pair_capacity hh units p)
      (color_cost hh doubles (by omega) p) (color_cost hh doubles (by omega) _)
  have agg := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => low p)
  simp only [Finset.sum_add_distrib,sum_flip f,sum_flip v,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at agg
  have mask : Fintype.card (Mask 4)=16 := by decide +kernel
  have sumV : ∑ p,v p = S.card := sum_colors S h
  rw [mask,sumV] at agg
  have sumN : ∑ p,n p = 2 := (sum_colors B h).trans hb
  have merged := sum_fee Finset.univ n (by decide : 7≤8) (sumN.trans_le (by decide : 2≤16))
  rw [sumN] at merged
  change 18 ≤ ∑ p,f p at merged
  change 16*8 + ((∑ p,f p)+(∑ p,f p)) ≤ S.card + S.card at agg
  omega

private def top : (d : ℕ) → ℝ → Point d → Point d
  | 0,_,_ => ()
  | d+1,k,x => (x.1+k,top d k x.2)

private theorem top_mem (d : ℕ) (k : ℝ) (x : Point d) : top d k x ∈ vertices d k x := by
  induction d with
  | zero => simp [top,vertices]
  | succ d ih => exact Finset.mem_product.mpr ⟨by simp [top],ih _⟩

private theorem top_coord (d : ℕ) (k : ℝ) (a : Point d) (i : Fin d) :
    coords d (top d k a) i = coords d a i + k := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih => exact Fin.cases rfl (fun j => ih a.2 j) i

private theorem base_mem (d : ℕ) (k : ℝ) (a : Point d) : a ∈ vertices d k a := by
  induction d with
  | zero => simp [vertices]
  | succ d ih => exact Finset.mem_product.mpr ⟨by simp,ih _⟩

/-- Sixteen h-cubes cannot coexist with two 2h-cubes on 81 real points. -/
theorem sixteen_forbids_two (S A B : Host) {h : ℝ} (hh : 0<h)
    (units : expansion 4 h A ⊆ S) (doubles : expansion 4 (2*h) B ⊆ S)
    (ha : A.card=16) (hb : B.card=2) (hs : S.card≤81) : False := by
  obtain ⟨p,hp⟩ := some_singleton S A B hh units doubles ha hb hs
  have cap := fixed_scale_bound 4 (by decide) hh A (by omega)
  rw [ha] at cap
  change 81 ≤ _ at cap
  have eqhost : expansion 4 h A = S := Finset.eq_of_subset_of_card_le units (hs.trans cap)
  obtain ⟨a₀,hm⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  let x := pick 4 h a₀ p
  have mem (a) (ha' : a∈A) : pick 4 h a p ∈ colorCell S h p :=
    Finset.mem_filter.mpr ⟨units (Finset.mem_biUnion.mpr ⟨a,ha',pick_member 4 h a p⟩),pick_color 4 hh a p⟩
  have common (a) (ha' : a∈A) : x∈vertices 4 h a := by
    have eq : x=pick 4 h a p := Finset.card_le_one.mp hp _ (mem a₀ hm) _ (mem a ha')
    rw [eq]; exact pick_member 4 h a p
  have box (y) (hy : y∈S) (i : Fin 4) : |coords 4 y i - coords 4 x i| ≤ h := by
    rw [← eqhost] at hy
    obtain ⟨a,ha',vy⟩ := Finset.mem_biUnion.mp hy
    exact vertex_distance hh vy (common a ha') i
  have anchor (b) (hb' : b∈B) (i : Fin 4) : coords 4 b i = coords 4 x i-h := by
    have lb := (abs_le.mp (box b (doubles (Finset.mem_biUnion.mpr ⟨b,hb',base_mem 4 (2*h) b⟩)) i)).1
    have ub := (abs_le.mp (box _ (doubles (Finset.mem_biUnion.mpr ⟨b,hb',top_mem 4 (2*h) b⟩)) i)).2
    rw [top_coord] at ub
    linarith
  have single : B.card≤1 := Finset.card_le_one.mpr (fun b hb' c hc' => coords_inj 4
    (funext (fun i => (anchor b hb' i).trans (anchor c hc' i).symm)))
  omega

end
end RealCube
