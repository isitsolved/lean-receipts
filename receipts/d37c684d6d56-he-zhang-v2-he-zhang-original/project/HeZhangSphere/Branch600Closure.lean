import HeZhangSphere.Branch600Partners

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

theorem neighbours_face {b w z : Fin n} (bw : w ∈ G.neighbors b) (bz : z ∈ G.neighbors b) :
    ∃ i : Face G, b ∈ i.val ∧ w ∈ i.val ∧ z ∈ i.val := by
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨j,rfl⟩ := L.neighbors _ bw
  obtain ⟨k,rfl⟩ := L.neighbors _ bz
  obtain ⟨i,ij,ik⟩ := (by decide : ∀ j k : Fin 3, ∃ i : Fin 3, i ≠ j ∧ i ≠ k) j k
  exact ⟨L.face i,L.incident i,(touch_ends ((L.touches i j).mpr ij)).2,(touch_ends ((L.touches i k).mpr ik)).2⟩

theorem BalancedLevel.ge_at_pure (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    {v} (pure : Strict s (!s r) v) : k ≤ corrected P r f v := by
  by_contra! lt
  obtain ⟨L⟩ := link_exists (G := G) v
  have eq := (a.layers.low_incident_root P r h.cut lt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
  cases z : s r <;> simp [z] at eq

theorem Moved.black_of_owner {w b} (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (m : Moved P r f b w) (l : level P r w = k+1) (g : Face G) (bg : b ∈ g.val)
    (sg : s g = !s r) (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (owner : c g = c r) {i : Face G} (wi : w ∈ i.val) (si : s i = !s r) : Strict s (!s r) b := by
  obtain ⟨q,_,mv,col⟩ := m.witness
  have same := around_distinct G c pr bg mv.start.onFace (owner.trans (col c pr).symm)
  intro j bj
  by_cases wj : w ∈ j.val
  · exact (m.white_uniform P r a h l j i wj wi).trans si
  · exact (congrArg s (((mv.tips P r j).1.mp ⟨bj,wj⟩).trans same.symm)).trans sg

theorem Moved.flank_high {w b u} (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (m : Moved P r f b w) (l : level P r w = k+1) (pure : Strict s (!s r) w)
    (uw : w ∈ G.neighbors u) (ne : u ≠ b) :
    highPart (corrected P r f) s (!s r) k u = true := by
  classical
  obtain ⟨_,_,mv,_⟩ := m.witness
  have adj := G.symmetric _ _ uw
  have high : corrected P r f u = k+1 := by simp [corrected,m.flank_unchanged P r a.layers adj ne,mv.whiteLegs u adj ne,l]
  obtain ⟨g,_,_,ug,wg,_⟩ := edge_faces uw
  exact decide_eq_true ⟨by omega,pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug⟩

theorem LayerRepair.changed_white {w} (rep : LayerRepair P r f p) (white : P.part w = true)
    (diff : f w ≠ initial P r w) : ∃ b, Moved P r f b w := by
  obtain ⟨b,z,h,m⟩ := rep.changed_pair P r diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have eq := h.resolve_left (fun e => by have := mv.start.black; simp_all)
  exact ⟨b,eq ▸ m⟩

theorem LayerRepair.changed_black {b} (rep : LayerRepair P r f p) (black : P.part b = false)
    (diff : f b ≠ initial P r b) : ∃ w, Moved P r f b w := by
  obtain ⟨v,w,h,m⟩ := rep.changed_pair P r diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have eq := h.resolve_right (fun e => by have := mv.white; simp_all)
  exact ⟨w,eq ▸ m⟩

theorem LayerRepair.band_of_down (rep : LayerRepair P r f p) {v}
    (down : f v = initial P r v-1) (atK : corrected P r f v = k) : level P r v = k+1 := by
  have z := rep.cast_corrected P r v
  rw [atK,down] at z
  change (k : ℚ) = (level P r v : ℚ)-1 at z
  exact_mod_cast (show (level P r v : ℚ) = ↑k+1 by linarith)

theorem old_ear_flank (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6)
    (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {w u : Fin n} (uw : w ∈ G.neighbors u) (m : w ∈ unchanged P r f s k)
    {g : Face G} (wg : w ∈ g.val) (ug : u ∈ g.val) (col : c g = c r) : Strict s (!s r) u := by
  classical
  obtain ⟨wm,keep⟩ := Finset.mem_filter.mp m
  obtain ⟨white,wl,pure⟩ := (Finset.mem_filter.mp wm).2
  have old : level P r w = k := by simpa [corrected,keep] using wl
  have black : P.part u = false := by have z := P.cross _ _ uw; cases b : P.part u <;> simp_all
  have up : level P r u = k+1 := by
    rcases level_step r uw black with eq|eq
    · obtain ⟨_,q,arm,out⟩ := old_fan_at P r h a m uw (eq.trans old)
      have fan := arm.fan P r
      have eq := around_distinct G c pr ug fan.2.1 (col.trans (fan_root_color P r c pr fan).symm)
      exact False.elim (out (eq ▸ wg))
    · omega
  by_cases orig : f u = initial P r u
  · have hi : corrected P r f u = k+1 := by simp [corrected,orig,up]
    exact pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug
  · obtain ⟨z,mv⟩ := a.layers.changed_black P r black orig
    obtain ⟨_,_,step,_⟩ := mv.witness
    obtain ⟨i,_,wi,zi⟩ := neighbours_face uw step.across
    exact mv.black_of_owner P r a h (step.flat.symm.trans up) g ug (pure g wg) c pr col zi (pure i wi)

theorem BalancedLevel.white_stays (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6)
    (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u w : Fin n} (uw : w ∈ G.neighbors u) (white : P.part w = true) (pure : Strict s (!s r) w)
    {g : Face G} (wg : w ∈ g.val) (ug : u ∈ g.val) (col : c g = c r) : Strict s (!s r) u := by
  classical
  have ge := h.ge_at_pure P r a pure
  rcases eq_or_lt_of_le ge with eq|hi
  · by_cases old : f w = initial P r w
    · exact old_ear_flank P r a h sq six c pr uw
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,white,eq.symm,pure⟩,old⟩) wg ug col
    · obtain ⟨b,m⟩ := a.layers.changed_white P r white old
      obtain ⟨q,t,step,owner⟩ := m.witness
      have ne : u ≠ b := by
        rintro rfl
        have same := around_distinct G c pr ug step.start.onFace (col.trans (owner c pr).symm)
        exact ((step.tips P r q).1.mpr rfl).2 (same ▸ wg)
      exact (of_decide_eq_true (m.flank_high P r a h (a.layers.band_of_down P r m.downWhite eq.symm) pure uw ne)).2
  · have black : P.part u = false := by have z := P.cross _ _ uw; cases b : P.part u <;> simp_all
    have mon := a.layers.monotone P r uw black
    exact pure g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.BalancedLevel.white_stays
