import HeZhangSphere.Branch600Bicolored

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

theorem BalancedLevel.one_port (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6)
    {w u v} (uw : w ∈ unchanged P r f s k) (e : Ear P r k u w) (d : Ear P r k v w) : u = v := by
  classical
  have mass := a.layers.plateau_mass P r h.cut (h.zero _)
  rw [six] at mass
  norm_num at mass
  have bound := a.layers.port_width P r sq s k
  have part := Finset.card_sdiff_add_card_eq_card (show unchanged P r f s k ⊆ plateau P r f s k true from Finset.filter_subset _ _)
  have img := a.layers.port_image P r h.cut
  have lower := Finset.card_image_le (s := earPorts P r f s k) (f := Prod.fst)
  rw [img] at lower
  have bij := Finset.card_image_iff.mp (show ((earPorts P r f s k).image Prod.fst).card = _ by rw [img]; omega)
  have m {t} (et : Ear P r k t w) : (w,t) ∈ earPorts P r f s k := Finset.mem_filter.mpr ⟨by simp,uw,et⟩
  exact congrArg Prod.snd (bij (m e) (m d) rfl)

theorem old_fan_at (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    {w b} (uw : w ∈ unchanged P r f s k) (adj : w ∈ G.neighbors b) (lk : level P r b = k) :
    ∃ base q, Arm P r base k q b ∧ w ∉ q.val := by
  classical
  obtain ⟨m,keep⟩ := Finset.mem_filter.mp uw
  obtain ⟨white,wl,pure⟩ := (Finset.mem_filter.mp m).2
  have old : level P r w = k := by simpa [corrected,keep] using wl
  have black : P.part b = false := by have c := P.cross _ _ adj; cases col : P.part b <;> simp_all
  have high (g : Face G) (wg : w ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have gt : ¬height P r (corner g) ≤ 6*k := by
      intro le
      have eq := (a.layers.small_corner P r h.cut le).symm.trans (pure g wg)
      cases z : s r <;> simp [z] at eq
    have rad := height_of_radius P r wg
    have hm := height_mod P r (corner g)
    simp [phase,white] at hm rad; unfold level at old; omega
  obtain ⟨q,bq,qh⟩ := black_has_low_corner P r black
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  unfold level at lk
  have qk : height P r (corner q) = 6*k := by omega
  have out : w ∉ q.val := fun mem => by have := high q mem; omega
  have fan : Fan P r q b := ⟨black,bq,fun g bg gq => by rw [qk]; exact high _ (other_corners_shared adj bq out bg gq)⟩
  obtain ⟨u,j,arm,eq⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j; exact ⟨u,q,arm,out⟩

/-- Across an inward pair the target color specifies the target corner at
the white endpoint; its opposite neighbour is the unique shifted black. -/
theorem Inward.same_white {q t b q' t' b' w} (m : Inward P r q t b w) (m' : Inward P r q' t' b' w)
    (color : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c q = c q') :
    b = b' := by
  obtain ⟨c,pr⟩ := face_three_color G
  have eq := around_distinct G c pr m.target m'.target
    ((m.same_color P r c pr).symm.trans ((color c pr).trans (m'.same_color P r c pr)))
  subst t'
  exact next_white_unique m.target (G.symmetric _ _ m.across) (G.symmetric _ _ m'.across)
    ((m.tips P r t).2.mpr rfl).2 ((m'.tips P r t).2.mpr rfl).2

structure Moved (f : Fin n → ℚ) (b w : Fin n) : Prop where
  witness : ∃ q t, Inward P r q t b w ∧
    (∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c q = c r)
  downBlack : f b = initial P r b - 1
  downWhite : f w = initial P r w - 1

theorem LayerRepair.changed_pair (rep : LayerRepair P r f p) {v} (diff : f v ≠ initial P r v) :
    ∃ b w, (v = b ∨ v = w) ∧ Moved P r f b w := by
  obtain ⟨_,all⟩ := rep.history
  obtain ⟨_,q,t,b,w,tr,m,h,fb,fw⟩ := all v diff
  exact ⟨b,w,h,⟨q,t,m,tr.color P r⟩,fb,fw⟩

theorem Moved.flank_unchanged {b w u} (rep : LayerRepair P r f p) (m : Moved P r f b w)
    (adj : u ∈ G.neighbors w) (ne : u ≠ b) : f u = initial P r u := by
  obtain ⟨q,t,a,ca⟩ := m.witness
  have black : P.part u = false := by simp [P.cross _ _ adj,a.white]
  by_contra diff
  obtain ⟨v,z,h,d⟩ := rep.changed_pair P r diff
  obtain ⟨q',t',a',ca'⟩ := d.witness
  have uv : u = v := h.resolve_right (fun eq => by have := a'.white; simp_all)
  subst v
  have wz : w = z := by
    by_contra n
    have gap := a'.blackLegs w (G.symmetric _ _ adj) n
    have flat := a.whiteLegs u adj ne
    omega
  subst z
  exact ne (a'.same_white P r a (fun c pr => (ca' c pr).trans (ca c pr).symm))

theorem Moved.white_uniform {b w} (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (m : Moved P r f b w) (levelW : level P r w = k+1) :
    ∀ (g t : Face G), w ∈ g.val → w ∈ t.val → s g = s t := by
  classical
  obtain ⟨q,t,mv,_⟩ := m.witness
  have every (g : Face G) (wg : w ∈ g.val) : s g = s t := by
    by_cases same : g = t
    · exact congrArg s same
    obtain ⟨u,tg,tt⟩ := common_edge_at_vertex (List.mem_toFinset.mp g.property) (List.mem_toFinset.mp t.property) wg mv.target
    have ub : u ≠ b := fun eq => ((mv.tips P r t).2.mpr rfl).2 (eq ▸ (touch_ends tt).2)
    have adj := touch_adj (List.mem_toFinset.mp t.property) tt
    have orig := m.flank_unchanged P r a.layers adj ub
    have high : corrected P r f u = k+1 := by simp [corrected,orig,mv.whiteLegs u adj ub,levelW]
    exact strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := t) (touch_ends tt).2 g (touch_ends tg).2
  exact fun g t' wg wt => (every g wg).trans (every t' wt).symm

theorem Moved.pair_pure {w b} (a : Anchored P r p f x y) (h : BalancedLevel P r s f x y k)
    (m : Moved P r f b w) (l : level P r w = k+1) (g : Face G) (bg : b ∈ g.val)
    (sg : s g = !s r) (owner : ∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c g = c r)
    {i : Face G} (bi : b ∈ i.val) (wi : w ∈ i.val) (si : s i = !s r) : Strict s (!s r) b := by
  obtain ⟨q,_,mv,col⟩ := m.witness
  obtain ⟨c,pr⟩ := face_three_color G
  have same := around_distinct G c pr bg mv.start.onFace ((owner c pr).trans (col c pr).symm)
  intro j bj
  by_cases wj : w ∈ j.val
  · exact (m.white_uniform P r a h l j i wj wi).trans si
  · have jq := (mv.tips P r j).1.mp ⟨bj,wj⟩
    exact (congrArg s (jq.trans same.symm)).trans sg

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.Moved.white_uniform
