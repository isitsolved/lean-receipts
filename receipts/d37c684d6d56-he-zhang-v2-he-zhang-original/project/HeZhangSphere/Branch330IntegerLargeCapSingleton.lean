import HeZhangSphere.Branch330IntegerLargeCapCut
import HeZhangSphere.Branch411DoubleCutBridge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private rim_same_part_common_neighbor from HeZhangSphere.Branch411DoubleCutBridge
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem strict_middle_of_two_white {s : Face G → Bool} {a : Face G} {v w x : Fin n}
    (vw : v ≠ w) (vx : Touch a.val v x) (wx : Touch a.val w x)
    (vp : Strict s true v) (wp : Strict s true w) : Strict s true x := by
  obtain ⟨L⟩ := link_exists (G := G) x
  have am := List.mem_toFinset.mp a.property
  obtain ⟨i,iv⟩ := L.neighbors v (touch_adj am vx.symm)
  obtain ⟨j,jw⟩ := L.neighbors w (touch_adj am wx.symm)
  have ne : i ≠ j := fun eq => vw (iv.symm.trans (eq ▸ jw))
  intro g xg
  obtain ⟨k,kg⟩ := L.corners g xg
  by_cases ki : k = i
  · have jt : Touch g.val x w :=
      kg ▸ jw ▸ (L.touches k j).mpr (fun eq => ne (ki.symm.trans eq))
    exact wp g (touch_ends jt).2
  · have it : Touch g.val x v := kg ▸ iv ▸ (L.touches k i).mpr ki
    exact vp g (touch_ends it).2

private theorem upper_white_of_added_corner {a : Face G} {h : ℕ}
    (lev : height P r (corner a) = 6*h)
    (s : Face G → Bool) (high : ∀ g, s g = true → 6*h < height P r (corner g)) {v : Fin n}
    (va : v ∈ a.val) (white : P.part v = true)
    (strict : Strict (fun g => decide (g = a ∨ s g = true)) true v) :
    v ∈ highs P r a true := by
  obtain ⟨i,_,_,vi,_⟩ := two_neighbors (List.mem_toFinset.mp a.property) va
  obtain ⟨g,q,gq,vg,_,vq,_⟩ := edge_faces
    (touch_adj (List.mem_toFinset.mp a.property) vi)
  obtain ⟨f,fa,vf⟩ : ∃ f : Face G, f ≠ a ∧ v ∈ f.val := by
    by_cases ga : g = a
    · exact ⟨q,fun e => gq (ga.trans e.symm),vq⟩
    · exact ⟨g,ga,vg⟩
  have outside := high f ((of_decide_eq_true (strict f vf)).resolve_left fa)
  have mod := height_mod P r (corner f)
  simp [phase] at mod
  have rad := height_of_radius P r vf
  simp [phase,white] at rad
  exact (high_mem P r).mpr ⟨va,white,by omega⟩

/-- Starting at a shore supported above the cutoff layer, adding one
regular corner of the cutoff layer can increase its charge by at most one. If two
new white centroids are made strict, their common black rim centroid is
made strict as well. -/
theorem add_single_corner_charge_le {a : Face G} {h : ℕ}
    (lev : height P r (corner a) = 6*h) (regular : 0 < arity P r a)
    (S : Face G → Bool) (high : ∀ g, S g = true → 6*h < height P r (corner g)) :
    charge P (fun g => decide (g = a ∨ S g = true)) true ≤ charge P S true+1 := by
  classical
  let T (g : Face G) := decide (g = a ∨ S g = true)
  let U (v : Fin n) := v ∈ a.val ∧ Strict T true v
  let W := Finset.univ.filter (fun v : Fin n => U v ∧ P.part v = true)
  let B := Finset.univ.filter (fun v : Fin n => U v ∧ P.part v = false)
  have white (v : Fin n) : v ∈ W ↔ U v ∧ P.part v = true := by simp [W]
  have black (v : Fin n) : v ∈ B ↔ U v ∧ P.part v = false := by simp [B]
  have pure (v : Fin n) : Strict S true v ↔ Strict T true v ∧ v ∉ a.val := by
    constructor
    · intro old
      refine ⟨fun g vg => decide_eq_true (.inr (old g vg)),fun va => ?_⟩
      have bad := high a (old a va)
      omega
    · rintro ⟨new,off⟩ g vg
      exact (of_decide_eq_true (new g vg)).resolve_left (fun eq => off (eq ▸ vg))
  have signed (v : Fin n) :
      (if Strict T true v then (if P.part v then (1 : ℤ) else -1) else 0) -
        (if Strict S true v then (if P.part v then (1 : ℤ) else -1) else 0) =
      (if v ∈ W then 1 else 0) - (if v ∈ B then 1 else 0) := by
    by_cases va : v ∈ a.val <;> cases col : P.part v <;>
      by_cases h : Strict T true v <;> simp [white,black,pure,va,col,h,U]
  have delta : charge P T true - charge P S true = (W.card : ℤ) - (B.card : ℤ) := by
    unfold charge
    rw [←Finset.sum_sub_distrib]
    simp_rw [signed,Finset.sum_sub_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have few : W.card ≤ 2 := by
    have subset : W ⊆ (highs P r a true).toFinset := by
      intro v hv
      obtain ⟨⟨va,strict⟩,vw⟩ := (white v).mp hv
      exact List.mem_toFinset.mpr (upper_white_of_added_corner P r lev S high va vw strict)
    have count := Finset.card_le_card subset
    have nodup : (highs P r a true).Nodup := by
      unfold highs
      exact (G.facial _ (List.mem_toFinset.mp a.property)).1.filter _
    rw [List.toFinset_card_of_nodup nodup] at count
    have bounds := caps P r a
    unfold arity at regular
    omega
  have blackIfTwo (two : 1 < W.card) : 0 < B.card := by
    obtain ⟨v,vW,w,wW,vw⟩ := Finset.one_lt_card.mp two
    obtain ⟨⟨va,vp⟩,vWhite⟩ := (white v).mp vW
    obtain ⟨⟨wa,wp⟩,wWhite⟩ := (white w).mp wW
    obtain ⟨x,vx,wx⟩ := rim_same_part_common_neighbor P va wa vWhite wWhite
    have xb : P.part x = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) vx),vWhite]
    exact Finset.card_pos.mpr ⟨x,(black x).mpr
      ⟨⟨(touch_ends vx).2,strict_middle_of_two_white vw vx wx vp wp⟩,xb⟩⟩
  change charge P T true ≤ charge P S true+1
  by_cases two : 1 < W.card
  · have := blackIfTwo two
    omega
  · omega

/-- The special case where the whole next layer is kept. -/
theorem add_single_corner_high_charge_le {a : Face G} {h : ℕ}
    (lev : height P r (corner a) = 6*h) (regular : 0 < arity P r a) :
    charge P (fun g => decide (g = a ∨ 6*(h+1) ≤ height P r (corner g))) true ≤
      charge P (fun g => decide (6*(h+1) ≤ height P r (corner g))) true+1 := by
  have low (g : Face G) (hi : decide (6*(h+1) ≤ height P r (corner g)) = true) :
      6*h < height P r (corner g) := by have := of_decide_eq_true hi; omega
  simpa only [decide_eq_true_eq] using
    add_single_corner_charge_le P r lev regular (fun g => decide (6*(h+1) ≤ height P r (corner g))) low

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.add_single_corner_high_charge_le
#print axioms HeZhang.FacialMap.Sphere.Branch330.add_single_corner_charge_le
