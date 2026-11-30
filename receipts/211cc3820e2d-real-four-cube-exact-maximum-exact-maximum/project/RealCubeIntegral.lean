import RealCubeOutside

namespace RealCube
noncomputable section
open scoped Classical

def bigSides (C : Finset Cube) (h : ℝ) := (C.image Prod.snd).filter (fun k => 2*h<k)

theorem three_big_cost {S : Host} {C : Finset Cube} (sup : supported S C) (hs : S.card≤81)
    {h : ℝ} (hh : 0<h) (hb : 3≤(bigSides C h).card) :
    33 ≤ (S \ expansion 4 h (bases C h)).card := by
  let A := bases C h
  let U := expansion 4 h A
  let V := S \ U
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq hb
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp card
  have point (k) (hk : k ∈ T) : ∃ e∈C,e.2=k ∧ 12≤(corners e \ U).card := by
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp (sub hk)
    obtain ⟨e,he,ev⟩ := Finset.mem_image.mp mem
    refine ⟨e,he,ev,?_⟩
    exact (large_cube_restriction hh (ev ▸ gt : 2*h<e.2) A S e.1
      (anchor_expansion_inside sup h) (sup e he).2 hs).2
  obtain ⟨x,hx,xa,cx⟩ := point a (by rw [eq]; simp)
  obtain ⟨y,hy,yb,cy⟩ := point b (by rw [eq]; simp)
  obtain ⟨z,hz,zc,cz⟩ := point c (by rw [eq]; simp)
  have inc (e) (he : e∈C) : corners e \ U ⊆ V := Finset.sdiff_subset_sdiff (sup e he).2 (by rfl)
  have agg := outside_triple_cost V _ _ _ (inc x hx) (inc y hy) (inc z hz)
  have xy := outside_meet (U:=U) (sup x hx).1 (sup y hy).1 (by rwa [xa,yb])
  have xz := outside_meet (U:=U) (sup x hx).1 (sup z hz).1 (by rwa [xa,zc])
  have yz := outside_meet (U:=U) (sup y hy).1 (sup z hz).1 (by rwa [yb,zc])
  change 33≤V.card
  omega

def maxLarge (r : ℕ) := if r=7 then 3 else if r=8 then 2 else 1

private theorem numeric : ∀ r : Fin 11, 7≤(r:ℕ) →
    52≤price 4 r ∧ 6≤beta r ∧ (r:ℕ)+4+2*maxLarge r≤17 ∧
    ∀ m : Fin 11, price 4 r + price 4 m ≤ 85 → (m:ℕ)≤ maxLarge r := by decide +kernel

theorem bounded_doubles {S : Host} {C : Finset Cube} (sup : supported S C) (hs : S.card≤81)
    {h : ℝ} (hh : 0<h) (lo : 7≤(sideGroup C h).card) (hi : (sideGroup C h).card≤10) :
    (sideGroup C (2*h)).card≤4 := by
  by_contra! neg
  obtain ⟨B,hB,bc⟩ := Finset.exists_subset_card_eq (s:=bases C (2*h)) (n:=5) (by rw [bases_card];omega)
  have cov : expansion 4 (2*h) B ⊆ S := by
    intro p hp
    obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp hp
    exact anchor_expansion_inside sup _ (Finset.mem_biUnion.mpr ⟨b,hB hb,v⟩)
  have cost := parity_budget S (bases C h) B hh (anchor_expansion_inside sup h) cov
    (by rwa [bases_card]) (by rw [bases_card];omega) (by omega) (by omega)
  rw [bc,bases_card] at cost
  have β := (numeric ⟨(sideGroup C h).card,by omega⟩ lo).2.1
  change 6≤beta (sideGroup C h).card at β
  change 44+1+7*beta (sideGroup C h).card ≤ S.card at cost
  omega

theorem integral_cases {S : Host} {C : Finset Cube} (sup : supported S C) (hs : S.card≤81)
    (hc : C.card=18) {h : ℝ} (hh : 0<h) (lo : 7≤(sideGroup C h).card)
    (integral : ∀ c∈C,integralStep h c.2) : False := by
  let A := bases C h
  let U := expansion 4 h A
  let V := S \ U
  let r := (sideGroup C h).card
  have hi : r≤10 := counterexample_side_cap sup hs hc hh
  have ra : A.card=r := bases_card _ _
  have num := numeric ⟨r,by omega⟩ lo
  have lowprice : 52≤price 4 r := num.1
  have totalbound : r+4+2*maxLarge r ≤17 := num.2.2.1
  have cov : U⊆S := anchor_expansion_inside sup h
  have usc := Finset.card_le_card cov
  have cost := fixed_scale_bound 4 (by decide) hh A (by omega)
  rw [ra] at cost
  change price 4 r ≤ U.card at cost
  have total : V.card=S.card-U.card := Finset.card_sdiff_of_subset cov
  have bcap : (bigSides C h).card≤2 := by
    by_contra! many
    have expenses : 33≤V.card := three_big_cost sup hs hh many
    omega
  have groups (k) (hk : k∈bigSides C h) : (sideGroup C k).card≤ maxLarge r := by
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hk
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp mem
    have pos : 0<k := by linarith
    have nonzero : 0<(sideGroup C k).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,ex⟩⟩
    have limit := counterexample_side_cap sup hs hc pos
    have req := outside_large_group S A (bases C k) hh gt cov (anchor_expansion_inside sup k) hs
      (by rw [bases_card];omega) (by rwa [bases_card])
    rw [bases_card] at req
    change price 4 (sideGroup C k).card ≤ V.card+4 at req
    exact num.2.2.2 ⟨(sideGroup C k).card,by omega⟩ (by change price 4 r+price 4 (sideGroup C k).card≤85;omega)
  have sums := Finset.sum_le_sum (s:=bigSides C h) groups
  simp only [Finset.sum_const,nsmul_eq_mul] at sums
  change (∑ k∈bigSides C h,(sideGroup C k).card) ≤ (bigSides C h).card*maxLarge r at sums
  have mult := Nat.mul_le_mul_right (maxLarge r) bcap
  let H := insert h (insert (2*h) (bigSides C h))
  have maps (c) (hc' : c∈C) : c.2 ∈ H := by
    obtain ⟨n,hn⟩ := integral c hc'
    rw [div_eq_iff hh.ne'] at hn
    have pos := (sup c hc').1
    have pn : 0<n := by
      have : 0<(n:ℝ) := (mul_pos_iff_of_pos_right hh).mp (hn ▸ pos)
      exact_mod_cast this
    rcases (show n=1 ∨ n=2 ∨ 2<n by omega) with e|e|e
    · exact Finset.mem_insert.mpr (Or.inl (by simpa [e] using hn))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (by simpa [e] using hn)))
    · have gt : 2*h<c.2 := by rw [hn]; exact mul_lt_mul_of_pos_right (by exact_mod_cast e) hh
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc',gt⟩))
  have count : ∑ k∈H,(sideGroup C k).card = 18 :=
    (Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) maps).symm.trans hc
  have fresh : 2*h ∉ bigSides C h := fun m => (lt_irrefl _) (Finset.mem_filter.mp m).2
  have diff : h≠2*h := by linarith
  have fresh' : h ∉ insert (2*h) (bigSides C h) := by
    intro m
    rcases Finset.mem_insert.mp m with e|e
    · exact diff e
    · have bad : 2*h<h := (Finset.mem_filter.mp e).2
      linarith
  dsimp only [H] at count
  rw [Finset.sum_insert fresh',Finset.sum_insert fresh] at count
  have db := bounded_doubles sup hs hh lo hi
  change r + (_ + _) = 18 at count
  omega

end
end RealCube
