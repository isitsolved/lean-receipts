import HeZhangSphere.Branch600Closure

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)
variable {p : Face G} {f : Fin n → ℚ} {x y : Fin n} {s : Face G → Bool} {k : Nat}

theorem Moved.white_unique {b w z} (m : Moved P r f b w) (d : Moved P r f b z) : w = z := by
  obtain ⟨q,_,a,co⟩ := m.witness
  obtain ⟨q',_,a',co'⟩ := d.witness
  obtain ⟨c,pr⟩ := face_three_color G
  have eq := around_distinct G c pr a.start.onFace a'.start.onFace ((co c pr).trans (co' c pr).symm)
  subst q'; exact (a.deterministic P r a').2

theorem Moved.black_unique {w b z} (m : Moved P r f b w) (d : Moved P r f z w) : b = z := by
  obtain ⟨_,_,a,co⟩ := m.witness
  obtain ⟨_,_,a',co'⟩ := d.witness
  exact a.same_white P r a' (fun c pr => (co c pr).trans (co' c pr).symm)

theorem BalancedLevel.pure_black_partner (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    {b} (bm : b ∈ plateau P r f s k false) : ∃ w, w ∈ plateau P r f s k true ∧ Moved P r f b w := by
  classical
  obtain ⟨black,atK,pure⟩ := (Finset.mem_filter.mp bm).2
  have diff : f b ≠ initial P r b := by
    intro keep
    have lk : level P r b = k := by simpa [corrected,keep] using atK
    obtain ⟨q,bq,ht⟩ := black_has_low_corner P r black
    have mod := height_mod P r (corner q); simp only [phase] at mod
    unfold level at lk
    have sg := a.layers.small_corner P r h.cut (g := q) (by omega)
    have eq := sg.symm.trans (pure q bq)
    cases z : s r <;> simp [z] at eq
  obtain ⟨w,m⟩ := a.layers.changed_black P r black diff
  obtain ⟨_,_,mv,_⟩ := m.witness
  have lk := mv.flat.symm.trans (a.layers.band_of_down P r m.downBlack atK)
  have fw := a.layers.cast_corrected P r w
  rw [m.downWhite,show initial P r w = (level P r w : ℚ) from rfl,lk] at fw
  have ck : corrected P r f w = k := by exact_mod_cast (by simpa using fw : (corrected P r f w : ℚ) = k)
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces mv.across
  exact ⟨w,Finset.mem_filter.mpr ⟨by simp,mv.white,ck,fun t wt => (m.white_uniform P r a h lk t g wt wg).trans (pure g bg)⟩,m⟩

theorem BalancedLevel.all_white_gates (h : BalancedLevel P r s f x y k) (a : Anchored P r p f x y)
    (sq : r.val.length = 4) (six : boundaryLength (G := G) (highPart (corrected P r f) s (!s r) k) = 6) :
    let S := pureShore s (!s r)
    ((crossings (G := G) S).filter (fun d => P.part d.val.1)).card = 2 := by
  classical
  let S := pureShore s (!s r)
  let W := plateau P r f s k true
  let B := plateau P r f s k false
  let D := (crossings (G := G) S).filter (fun d => P.part d.val.1)
  have common {w u} (wh : P.part w = true) (wp : Strict s (!s r) w) (adj : u ∈ G.neighbors w)
      (out : S u = false) : corrected P r f w = k := by
    apply le_antisymm _ (h.ge_at_pure P r a wp)
    apply le_of_not_gt
    intro gt
    have black : P.part u = false := by simp [P.cross _ _ adj,wh]
    have mon := a.layers.monotone P r (G.symmetric _ _ adj) black
    obtain ⟨g,_,_,wg,ug,_⟩ := edge_faces adj
    have pure : S u = true := decide_eq_true (wp g wg ▸ strict_off_level h.cut (by omega : corrected P r f u ≠ k) (f := g) ug)
    simp [out] at pure
  have inW (d : ↥D) : d.val.val.1 ∈ W := by
    obtain ⟨m,co⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    have wp : Strict s (!s r) d.val.val.1 := of_decide_eq_true i
    exact Finset.mem_filter.mpr ⟨by simp,co,common co wp (adjacent G d.val) o,wp⟩
  choose mate mW mv using fun t : ↥B => h.pure_black_partner P r a t.property
  let function : ↥D ⊕ ↥B → ↥W := Sum.elim (fun d => ⟨d.val.val.1,inW d⟩) (fun b => ⟨mate b,mW b⟩)
  have no {w v} (wm : w ∈ W) (wv : v ∈ G.neighbors w) (out : S v = false) :
      ∀ (c : Face G → ZMod 3) (pr : ∀ e : Edge G, c (left G e) ≠ c (right G e))
        (g : Face G), w ∈ g.val → c g = c r → ¬Touch g.val w v := by
    intro c pr g wg col touch
    have m := (Finset.mem_filter.mp wm).2
    have yes : S v = true := decide_eq_true (h.white_stays P r a sq six c pr (G.symmetric _ _ wv) m.1 m.2.2 wg (touch_ends touch).2 col)
    simp [out] at yes
  have di {d t : ↥D} (eq : d.val.val.1 = t.val.val.1) : d = t := by
    obtain ⟨c,pr⟩ := face_three_color G
    obtain ⟨L⟩ := link_exists (G := G) d.val.val.1
    have cols : Function.Injective (c ∘ L.face) := fun i j e => L.faces (around_distinct G c pr (L.incident i) (L.incident j) e)
    have sur : Function.Surjective (c ∘ L.face) := (Fintype.bijective_iff_injective_and_card _).mpr ⟨cols,by simp⟩ |>.2
    obtain ⟨i,ci⟩ := sur (c r)
    have only (z : ↥D) (e : z.val.val.1 = d.val.val.1) : z.val.val.2 = L.nbr i := by
      have adj := adjacent G z.val
      rw [e] at adj
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have out := (mem_crossings.mp (Finset.mem_filter.mp z.property).1).2
      have forbid := no (inW z) (adjacent G z.val) out c pr (L.face i) (by rw [e]; exact L.incident i) ci
      have ij : i = j := by
        by_contra ne
        apply forbid
        rw [e,←hj]
        exact (L.touches i j).mpr ne
      rw [←hj,ij]
    exact Subtype.ext (Subtype.ext (Prod.ext eq ((only d rfl).trans (only t eq.symm).symm)))
  have dis (d : ↥D) (b : ↥B) : d.val.val.1 ≠ mate b := by
    intro eq
    have out := (mem_crossings.mp (Finset.mem_filter.mp d.property).1).2
    have m := (mv b)
    have w := (Finset.mem_filter.mp (mW b)).2
    have adj := G.symmetric _ _ (adjacent G d.val)
    rw [eq] at adj
    by_cases eb : d.val.val.2 = b.val
    · have bs : S b.val = true := decide_eq_true (Finset.mem_filter.mp b.property).2.2.2
      simp [eb,bs] at out
    · have hi := m.flank_high P r a h (a.layers.band_of_down P r m.downWhite w.2.1) w.2.2 adj eb
      have ds : S d.val.val.2 = true := decide_eq_true (of_decide_eq_true hi).2
      simp [ds] at out
  have inj : Function.Injective function := by
    intro j i same
    have eq := congrArg Subtype.val same
    cases j with
    | inl d =>
      cases i with
      | inl t => exact congrArg Sum.inl (di eq)
      | inr b => exact False.elim (dis _ _ eq)
    | inr b =>
      cases i with
      | inl d => exact False.elim (dis _ _ eq.symm)
      | inr t =>
        change mate b = mate t at eq
        have v := mv b
        rw [eq] at v
        exact congrArg Sum.inr (Subtype.ext (v.black_unique P r (mv t)))
  have onto : Function.Surjective function := by
    intro v
    obtain ⟨wh,ck,wp⟩ := (Finset.mem_filter.mp v.property).2
    have gate {u} (adj : u ∈ G.neighbors v.val) (out : S u = false) : ∃ d, function d = v :=
      ⟨.inl ⟨dartOf G adj,Finset.mem_filter.mpr ⟨mem_crossings.mpr ⟨decide_eq_true wp,out⟩,wh⟩⟩,rfl⟩
    by_cases orig : f v.val = initial P r v.val
    · have lk : level P r v.val = k := by simpa [corrected,orig] using ck
      obtain ⟨_,_,_,q,b,arm,adj,_⟩ := ear_of_pure P r a.layers h.cut wh lk wp
      have root := a.layers.small_corner P r h.cut (arm_height P r arm).le
      apply gate (G.symmetric _ _ adj)
      cases bs : S b
      · rfl
      · have bad := root.symm.trans ((of_decide_eq_true bs : Strict s (!s r) b) q (arm.fan P r).2.1)
        cases sr : s r <;> simp [sr] at bad
    · obtain ⟨b,m⟩ := a.layers.changed_white P r wh orig
      obtain ⟨_,_,step,_⟩ := m.witness
      cases bs : S b
      · exact gate (G.symmetric _ _ step.across) bs
      · have eq := a.layers.cast_corrected P r b
        have lk := step.flat.trans (a.layers.band_of_down P r m.downWhite ck)
        rw [m.downBlack,show initial P r b = (level P r b : ℚ) from rfl,lk] at eq
        have cb : corrected P r f b = k := by exact_mod_cast (by simpa using eq : (corrected P r f b : ℚ) = k)
        let t : ↥B := ⟨b,Finset.mem_filter.mpr ⟨by simp,step.start.black,cb,of_decide_eq_true bs⟩⟩
        exact ⟨.inr t,Subtype.ext ((mv t).white_unique P r m)⟩
  have cnt := Fintype.card_congr (Equiv.ofBijective function ⟨inj,onto⟩)
  simp only [Fintype.card_sum,Fintype.card_coe] at cnt
  have mass := a.layers.plateau_mass P r h.cut (h.zero _)
  rw [six] at mass
  change (↑(6 : Nat) : ℤ) = 3*((W.card : ℤ)-B.card) at mass
  change D.card = 2
  omega

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.BalancedLevel.all_white_gates
