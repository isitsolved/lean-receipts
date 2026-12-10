import HeZhangSphere.Branch222CommonBands
import HeZhangSphere.Branch330FractionalCut

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial occupancyQ flat_occupancy link_exists)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Away from the fractional junction, the repaired upper shore is
determined by the two inward traces. Its possible extra white vertices
are one ordinary ear and at most one moved port from each trace. -/
theorem common_above_nine (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F)
    (stop : EndedRay P r (height P r (corner u)/6)) (sq : r.val.length = 4)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ}
    (above : height P r (corner u)/6+2 ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, let R := highPart p s (!s r) k
      (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) ∧
      3 ∣ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≤ 9 ∧
      boundaryLength (G := G) R ≤ 3*((inwardWhites P r (fun v => (p v : ℚ)) (k+1)).card+1) := by
  classical
  obtain ⟨_,f,H,rep,bands,bin,fixed,lower,upper,middle⟩ := data.potentials
  let d := height P r (corner u)/6
  have cast (v) : ∃ a : ℕ, (a : ℚ) = H v := by
    rcases bands.range P r c proper ij v with old|new
    · exact ⟨level P r v,by simpa [initial] using old.symm⟩
    have pos : 1 ≤ level P r v := by
      by_contra! lt
      have old := fixed v (by omega)
      linarith
    exact ⟨level P r v-1,by rw [Nat.cast_sub pos]; simpa [initial] using new.symm⟩
  choose p eq using cast
  have eqOrLow (v) : F v = H v ∨ F v < (k : ℚ) ∧ H v < (k : ℚ) := by
    by_cases hi : d < level P r v
    · exact Or.inl (upper v hi)
    have max' : (d : ℚ)+2 ≤ k := by exact_mod_cast above
    have hLe : H v ≤ (d : ℚ) := by
      have le : (level P r v : ℚ) ≤ (d : ℚ) := by exact_mod_cast (le_of_not_gt hi)
      rcases bands.range P r c proper ij v with old|new <;> unfold initial at * <;> linarith
    refine Or.inr ⟨?_,by linarith⟩
    rcases eq_or_lt_of_le (le_of_not_gt hi) with mid|lo
    · have ub := (middle v mid).2
      change F v ≤ (d : ℚ)+1 at ub
      linarith
    rw [lower v lo]
    have le : (level P r v : ℚ) ≤ (d : ℚ) := by exact_mod_cast lo.le
    rcases rep.range P r v with old|new <;> unfold Branch411.initial at * <;> linarith
  have Hcut (e : Edge G) (diff : s (left G e) ≠ s (right G e)) :
      H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ) := by
    have agree {v} (atLevel : F v = (k : ℚ)) : H v = (k : ℚ) := by
      rcases eqOrLow v with same|less
      · exact same.symm.trans atLevel
      · linarith [less.1]
    exact ⟨agree (cut e diff).1,agree (cut e diff).2⟩
  have bd : BoundaryAt s p k := fun e diff => ⟨by exact_mod_cast ((eq _).trans (Hcut e diff).1),
    by exact_mod_cast ((eq _).trans (Hcut e diff).2)⟩
  have noRoot : (!s r) ≠ s r := by cases s r <;> decide
  have low (g : Face G) {v} (vg : v ∈ g.val) (opp : s g = !s r) : k ≤ p v := by
    by_contra! lt
    have vLow : H v < (k : ℚ) := by rw [←eq]; exact_mod_cast lt
    exact noRoot (opp.symm.trans (bands.low_shore P r c proper ij Hcut vLow g vg))
  let R := highPart p s (!s r) k
  have faces (g : Face G) : s g = !s r ↔ ∃ v ∈ g.val, R v = true := by
    refine ⟨fun sg => ?_,fun ⟨v,vg,hit⟩ => (of_decide_eq_true hit).2 g vg⟩
    by_contra missing
    have flat (v : Fin n) (vg : v ∈ g.val) : H v = (k : ℚ) := by
      rw [←eq]
      have ge := low g vg sg
      have le : p v ≤ k := le_of_not_gt (fun gt =>
        missing ⟨v,vg,decide_eq_true ⟨gt,sg ▸ strict_off_level bd gt.ne' vg⟩⟩)
      rw [le_antisymm le ge]
    have flatF (v : Fin n) (vg : v ∈ g.val) : F v = (k : ℚ) := by
      rcases eqOrLow v with same|lt
      · exact same.trans (flat v vg)
      · linarith [lt.2,flat v vg]
    have imposs := flat_occupancy P g F k flatF
    rw [unit] at imposs
    norm_num at imposs
  have mono (x y) (xy : y ∈ G.neighbors x) (black : P.part x = false) : p y ≤ p x := by
    let e := undirected (dartOf G xy)
    have l : load P H e = H x - H y := by
      have wb := P.cross _ _ xy
      unfold load src dst
      rw [show e.val.val = edge x y from edge_pair _]
      unfold edge
      split <;> simp [black,wb]
    have le : H y ≤ H x := by rcases bin e with z|z <;> linarith
    rw [←eq,←eq] at le
    exact_mod_cast le
  have ge (v) (pure : Strict s (!s r) v) : k ≤ p v := by
    obtain ⟨L⟩ := link_exists (G := G) v
    exact low (L.face 0) (L.incident 0) (pure _ (L.incident 0))
  let W := plateauWhites P p s (!s r) k
  let E := Branch411.ordinaryEars P r s k
  have subset : W ⊆ E ∪ inwardWhites P r H (k+1) := by
    intro v mem
    obtain ⟨white,vk,pure⟩ := (Finset.mem_filter.mp mem).2
    have val : H v = (k : ℚ) := (eq v).symm.trans (by rw [vk])
    rcases bands.range P r c proper ij v with old|new
    · have level' : level P r v = k := by exact_mod_cast (show (level P r v : ℚ) = k from old.symm.trans val)
      have exposed : ∀ g : Face G, v ∈ g.val → 6*k < height P r (corner g) := by
        intro g vg
        by_contra! small
        by_cases gr : g = r
        · exact noRoot ((pure g vg).symm.trans (congrArg s gr))
        obtain ⟨x,xg,xl⟩ := lower_incident_center P r gr
        have lt : (level P r x : ℚ) < k := by exact_mod_cast (show level P r x < k by unfold level; omega)
        have hlt : H x < (k : ℚ) := by
          rcases bands.range P r c proper ij x with a|a <;> unfold initial at a <;> linarith
        exact noRoot ((pure g vg).symm.trans (bands.low_shore P r c proper ij Hcut hlt g xg))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,pure,level'.le,white⟩,exposed⟩)
    · have level' : level P r v = k+1 := by
        unfold initial at new
        exact_mod_cast (show (level P r v : ℚ) = (k : ℚ)+1 by linarith)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,level',by linarith⟩)
  have caps := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  change (plateauWhites P p s (!s r) k).card ≤
    (Branch411.ordinaryEars P r s k).card+(inwardWhites P r H (k+1)).card at caps
  have ears := stop.ordinary_ear_count P r sq s (show d < k by omega)
  have new := bands.two_moved_whites P r (k+1)
  have width := plateau_charge_bound P p mono bd ge
  rw [zero] at width
  change (boundaryLength (G := G) R : ℤ) ≤ -3*0+3*(plateauWhites P p s (!s r) k).card at width
  have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : k+1 ≤ p y) : R y = true := by
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
    have sg := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨hy,sg ▸ strict_off_level bd (by omega : p y ≠ k) yg⟩
  have total := component_mass_of_order P p mono (k+1) R (fun _ hx => (of_decide_eq_true hx).1) closed
  let z : ℤ := ∑ v : Fin n, if R v then spin P v else 0
  change 3*z = (boundaryLength (G := G) R : ℤ) at total
  have div : 3 ∣ boundaryLength (G := G) R := by
    refine ⟨z.toNat,?_⟩
    omega
  refine ⟨p,faces,div,by change boundaryLength (G := G) R ≤ 9; omega,?_⟩
  have pq : (fun v => (p v : ℚ)) = H := funext eq
  rw [pq]
  change boundaryLength (G := G) R ≤ 3*((inwardWhites P r H (k+1)).card+1)
  omega

theorem common_above_short (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u i j : Face G} {F : Fin n → ℚ} (ij : c i ≠ c j) (data : CommonBands P r u i j F)
    (stop : EndedRay P r (height P r (corner u)/6)) (sq : r.val.length = 4)
    (unit : ∀ g, occupancyQ P F g = 1) {s : Face G → Bool} {k : ℕ}
    (above : height P r (corner u)/6+2 ≤ k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) (hi : ∃ g, s g = true) (lo : ∃ g, s g = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) :
    ∃ p : Fin n → ℕ, let R := highPart p s (!s r) k
      (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) ∧
      (boundaryLength (G := G) R = 6 ∨ boundaryLength (G := G) R = 9) ∧
      (inwardWhites P r (fun v => (p v : ℚ)) (k+1)).Nonempty := by
  obtain ⟨p,faces,div,ub,refined⟩ := common_above_nine P r c proper ij data stop sq unit above cut zero
  obtain ⟨big,other,lb⟩ := high_shores P r sq hi lo zero faces
  have three : boundaryLength (G := G) (highPart p s (!s r) k) ≠ 3 :=
    fun h => noThree ⟨_,h,big,other⟩
  obtain ⟨m,div⟩ := div
  refine ⟨p,faces,by omega,Finset.card_pos.mp ?_⟩
  omega

#print axioms common_above_nine
#print axioms common_above_short
end HeZhang.FacialMap.Sphere.Branch222
