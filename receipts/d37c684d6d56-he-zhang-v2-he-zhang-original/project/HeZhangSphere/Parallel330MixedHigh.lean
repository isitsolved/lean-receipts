import HeZhangSphere.Parallel330MixedEars
import HeZhangSphere.Branch330FractionalBondsUpper

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private inward_nat_mono plateauBlacks count_plateau from HeZhangSphere.Branch330FractionalBondsUpper
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem mixed_inward_value {h z : Fin n → ℚ}
    (ah : InwardBands P r h) (az : InwardBands P r z)
    (disjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v) (v : Fin n) :
    Branch222.combine (initial P r) h z v = initial P r v ∨
      Branch222.combine (initial P r) h z v = initial P r v-1 := by
  rcases disjoint v with same|same
  · simpa [Branch222.combine,same] using az.range P r v
  · simpa [Branch222.combine,same] using ah.range P r v

private theorem mixed_inward_keeps_shift {h z : Fin n → ℚ}
    (disjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {v : Fin n} (shift : h v = initial P r v-1) :
    Branch222.combine (initial P r) h z v = initial P r v-1 := by
  have same := (disjoint v).resolve_left (by linarith)
  simp [Branch222.combine,same,shift]

/-- On a cut at the sum of disjoint inward moves, each corner at or below
the omitted height is on the root shore. Vertices strictly below the cut,
including each lowered pair from the cut band, are strict on that shore. -/
theorem mixed_inward_low_shore {h z F : Fin n → ℚ}
    (ah : InwardBands P r h) (az : InwardBands P r z)
    (disjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    (eq : F = Branch222.combine (initial P r) h z)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    (∀ v, F v < (k : ℚ) → Strict s (s r) v) ∧
    ∀ g : Face G, height P r (corner g) ≤ 6*k → s g = s r := by
  classical
  let mask (v : Fin n) : ℕ := if F v = (k : ℚ) then 1 else 0
  have bd : BoundaryAt s mask 1 := fun e diff => by simp [mask,(cut e diff).1,(cut e diff).2]
  have off {v} (hv : F v ≠ (k : ℚ)) {g : Face G} (vg : v ∈ g.val) : Strict s (s g) v :=
    strict_off_level bd (show mask v ≠ 1 by simp [mask,hv]) vg
  have range (v) : F v = initial P r v ∨ F v = initial P r v-1 := by
    rw [eq]
    exact mixed_inward_value P r ah az disjoint v
  have oldBelow (v : Fin n) (hv : level P r v < k) : F v < (k : ℚ) := by
    have low : (level P r v : ℚ) < k := by exact_mod_cast hv
    rcases range v with fixed|shift <;> unfold initial at * <;> linarith
  have rootStrict (v : Fin n) (hv : level P r v < k) : Strict s (s r) v :=
    short_path_root_side_of_low P r (a := center v) (k := k) (s := s)
      (fun w wh g wg => off (oldBelow w wh).ne wg) (height_path P r _) (by unfold level at hv; omega)
  have rootCorner (g : Face G) (hg : height P r (corner g) ≤ 6*k) : s g = s r := by
    by_cases gr : g = r
    · rw [gr]
    obtain ⟨v,vg,lo⟩ := lower_incident_center P r gr
    exact rootStrict v (by unfold level; omega) g vg
  have shiftedAt (a c : Fin n → ℚ) (bands : InwardBands P r a)
      (disjoint' : ∀ v, a v = initial P r v ∨ c v = initial P r v)
      (formula : F = Branch222.combine (initial P r) a c)
      (v : Fin n) (lv : level P r v = k) (ne : a v ≠ initial P r v) : Strict s (s r) v := by
    rcases bands k with flat|⟨q,t,b,w,mv,lb,lw,values⟩
    · exact False.elim (ne (flat v lv))
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have ab : a b = initial P r b-1 := by simp [values b lb,bw]
    have aw : a w = initial P r w-1 := by simp [values w lw,bw.symm]
    have fb : F b ≠ (k : ℚ) := by rw [formula,mixed_inward_keeps_shift P r disjoint' ab,initial,lb]; simp
    have fw : F w ≠ (k : ℚ) := by rw [formula,mixed_inward_keeps_shift P r disjoint' aw,initial,lw]; simp
    have qh : height P r (corner q) ≤ 6*k := by
      have i := (mv.band P r).1
      have m := height_mod P r (corner q)
      simp [phase] at m
      omega
    have bs : Strict s (s r) b := rootCorner q qh ▸ off fb mv.start.onFace
    by_cases vb : v = b
    · exact vb ▸ bs
    by_cases vw : v = w
    · obtain ⟨g,_,_,bg,wg,_,_⟩ := edge_faces mv.across
      exact vw ▸ (bs g bg ▸ off fw wg)
    exact False.elim (ne (by simp [values v lv,vb,vw]))
  refine ⟨fun v hv => ?_,rootCorner⟩
  by_cases old : level P r v < k
  · exact rootStrict v old
  have lv : level P r v = k := by
    have ge : (k : ℚ) ≤ level P r v := by exact_mod_cast (not_lt.mp old)
    have le : (level P r v : ℚ) < (k : ℚ)+1 := by
      rcases range v with a|a <;> unfold initial at a <;> linarith
    have le' : level P r v < k+1 := by exact_mod_cast le
    omega
  by_cases hMove : h v = initial P r v
  · have ne : z v ≠ initial P r v := by
      intro zMove
      rw [eq,Branch222.combine,hMove,zMove,add_sub_cancel_right,initial,lv] at hv
      exact lt_irrefl _ hv
    exact shiftedAt z h az (fun v => (disjoint v).symm)
      (eq.trans (by funext w; simp [Branch222.combine,add_comm])) v lv ne
  · exact shiftedAt h z ah disjoint eq v lv hMove

/-- A balanced level of two disjoint inward arms has at most one
additional strict white plateau vertex per arm. With no ordinary ears,
width six requires both moves and both white tips are strict. -/
theorem mixed_inward_width {h z F : Fin n → ℚ}
    (ah : InwardBands P r h) (az : InwardBands P r z)
    (disjoint : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    (eq : F = Branch222.combine (initial P r) h z)
    (bin : Binary P F) (fixedZero : ∀ x, level P r x = 0 → F x = 0)
    {s : Face G → Bool} {k : ℕ}
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, (∀ v, (p v : ℚ) = F v) ∧ BoundaryAt s p k ∧
      3 ∣ boundaryLength (G := G) (highPart p s (!s r) k) ∧
      boundaryLength (G := G) (highPart p s (!s r) k) ≤ 3*((Branch411.ordinaryEars P r s k).card+2) ∧
      (Branch411.ordinaryEars P r s k = ∅ →
        boundaryLength (G := G) (highPart p s (!s r) k) = 6 →
        ∃ (a a' d d' : Face G) (b w e v : Fin n),
          Inward P r a a' b w ∧ Inward P r d d' e v ∧ w ≠ v ∧
          level P r b = k+1 ∧ level P r e = k+1 ∧
          p b = k ∧ p w = k ∧ p e = k ∧ p v = k ∧
          h b = initial P r b-1 ∧ h w = initial P r w-1 ∧
          z e = initial P r e-1 ∧ z v = initial P r v-1 ∧
          (∀ x, p x = k → (Strict s (!s r) x ↔ x = w ∨ x = v))) := by
  classical
  have range (v) : F v = initial P r v ∨ F v = initial P r v-1 := by
    rw [eq]
    exact mixed_inward_value P r ah az disjoint v
  have nat (v : Fin n) : ∃ j : ℕ, (j : ℚ) = F v := by
    by_cases e : level P r v = 0
    · exact ⟨0,by simp [fixedZero v e]⟩
    rcases range v with a|a
    · exact ⟨_,a.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact a.symm⟩
  choose p cast using nat
  let R := highPart p s (!s r) k
  let W := plateauWhites P p s (!s r) k
  let B := plateauBlacks P r p s k
  let E := Branch411.ordinaryEars P r s k
  have bd : BoundaryAt s p k := fun e diff => ⟨by exact_mod_cast ((cast _).trans (cut e diff).1),
    by exact_mod_cast ((cast _).trans (cut e diff).2)⟩
  have mono := inward_nat_mono P cast bin
  obtain ⟨low,lowCorner⟩ := mixed_inward_low_shore P r ah az disjoint eq cut
  have ge (v : Fin n) (pure : Strict s (!s r) v) : k ≤ p v := by
    by_contra! lt
    obtain ⟨L⟩ := link_exists (G := G) v
    have lt' : F v < (k : ℚ) := by rw [←cast]; exact_mod_cast lt
    have bad := (low v lt' (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases c : s r <;> simp [c] at bad
  have bound := plateau_charge_bound P p mono bd ge
  rw [zero,mul_zero,zero_add] at bound
  have ordinary {v : Fin n} (vW : v ∈ W) (lv : level P r v = k) : v ∈ E := by
    obtain ⟨white,_,pure⟩ := (Finset.mem_filter.mp vW).2
    unfold E Branch411.ordinaryEars
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,pure,lv.le,white⟩,?_⟩
    change ∀ g : Face G, v ∈ g.val → 6*k < height P r (corner g)
    intro g vg
    by_contra! lo
    have bad := (lowCorner g lo).symm.trans (pure g vg)
    cases c : s r <;> simp [c] at bad
  have moved {v : Fin n} (vW : v ∈ W) (lv : level P r v ≠ k) :
      level P r v = k+1 ∧ F v ≠ initial P r v := by
    have vk := (Finset.mem_filter.mp vW).2.2.1
    have fv : F v = (k : ℚ) := (cast v).symm.trans (by rw [vk])
    rcases range v with a|a
    · have same := a.symm.trans fv
      unfold initial at same
      exact False.elim (lv (by exact_mod_cast same))
    have j : (level P r v : ℚ) = (k : ℚ)+1 := by unfold initial at a; linarith
    exact ⟨by exact_mod_cast j,by linarith⟩
  have classify {t : Fin n → ℚ} (bands : InwardBands P r t) :
      (∀ v, level P r v = k+1 → t v = initial P r v) ∨
      ∃ a a' b w, Inward P r a a' b w ∧ level P r b = k+1 ∧ level P r w = k+1 ∧
        t b = initial P r b-1 ∧ t w = initial P r w-1 ∧
        ∀ v, P.part v = true → level P r v = k+1 → t v ≠ initial P r v → v = w := by
    rcases bands (k+1) with fixed|⟨a,a',b,w,mv,lb,lw,vals⟩
    · exact .inl fixed
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    refine .inr ⟨a,a',b,w,mv,lb,lw,by simp [vals b lb,bw],by simp [vals w lw,bw.symm],?_⟩
    intro v white lv changed
    have vb : v ≠ b := fun e => by simp [e,mv.start.black] at white
    by_contra vw
    exact changed (by simp [vals v lv,vb,vw])
  have limit (HW ZW : Finset (Fin n))
      (fromH : ∀ v, v ∈ W → level P r v = k+1 → h v ≠ initial P r v → v ∈ HW)
      (fromZ : ∀ v, v ∈ W → level P r v = k+1 → z v ≠ initial P r v → v ∈ ZW) :
      W ⊆ E ∪ (HW ∪ ZW) := by
    intro v mv
    by_cases lv : level P r v = k
    · exact Finset.mem_union_left _ (ordinary mv lv)
    obtain ⟨lv,change⟩ := moved mv lv
    apply Finset.mem_union_right
    by_cases stays : h v = initial P r v
    · have adj : z v ≠ initial P r v := by
        intro same
        exact change (by simp [eq,Branch222.combine,stays,same])
      exact Finset.mem_union_right _ (fromZ v mv lv adj)
    · exact Finset.mem_union_left _ (fromH v mv lv stays)
  have div : 3 ∣ boundaryLength (G := G) R := by
    have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (high : k+1 ≤ p y) : R y = true := by
      obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces xy
      have sg := (of_decide_eq_true hx).2 g xg
      exact decide_eq_true ⟨high,sg ▸ strict_off_level bd (by omega : p y ≠ k) yg⟩
    have mass := component_mass_of_order P p mono (k+1) R (fun _ h => (of_decide_eq_true h).1) closed
    let m : ℤ := ∑ v : Fin n, if R v then spin P v else 0
    change 3*m = (boundaryLength (G := G) R : ℤ) at mass
    exact ⟨m.toNat,by change boundaryLength (G := G) R = 3*m.toNat; omega⟩
  have atK {v} (lv : level P r v = k+1) (fv : F v = initial P r v-1) : p v = k := by
    have cp := (cast v).trans fv
    rw [initial,lv,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at cp
    exact_mod_cast cp
  have result (HW ZW : Finset (Fin n)) (sub : W ⊆ E ∪ (HW ∪ ZW)) :
      boundaryLength (G := G) R ≤ 3*(E.card+HW.card+ZW.card) := by
    have c := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    change (boundaryLength (G := G) R : ℤ) ≤ 3*(W.card : ℤ) at bound
    omega
  rcases classify ah with hFlat|⟨a,a',b,w,ha,lb,lw,hb,hw,hTip⟩
  · have noH v (_ : v ∈ W) lv (m : h v ≠ initial P r v) : v ∈ (∅ : Finset (Fin n)) :=
      False.elim (m (hFlat v lv))
    rcases classify az with zFlat|⟨d,d',e,v,hz,le,lv,ze,zv,zTip⟩
    · have lim := result ∅ ∅ (limit ∅ ∅ noH (fun v _ lv m => False.elim (m (zFlat v lv))))
      simp only [Finset.card_empty,add_zero] at lim
      refine ⟨p,cast,bd,div,by change boundaryLength R ≤ 3*(E.card+2); omega,?_⟩
      intro empty six
      change E = ∅ at empty
      change boundaryLength R = 6 at six
      simp [empty,six] at lim
    · have lim := result ∅ {v} (limit ∅ {v} noH
        (fun x xW lx moved => Finset.mem_singleton.mpr (zTip x (Finset.mem_filter.mp xW).2.1 lx moved)))
      simp only [Finset.card_empty,Finset.card_singleton,add_zero] at lim
      refine ⟨p,cast,bd,div,by change boundaryLength R ≤ 3*(E.card+2); omega,?_⟩
      intro empty six
      change E = ∅ at empty
      change boundaryLength R = 6 at six
      simp [empty,six] at lim
  have onlyH x (xW : x ∈ W) lx (m : h x ≠ initial P r x) : x ∈ ({w} : Finset (Fin n)) :=
    Finset.mem_singleton.mpr (hTip x (Finset.mem_filter.mp xW).2.1 lx m)
  rcases classify az with zFlat|⟨d,d',e,v,hz,le,lv,ze,zv,zTip⟩
  · have lim := result {w} ∅ (limit {w} ∅ onlyH (fun v _ lv m => False.elim (m (zFlat v lv))))
    simp only [Finset.card_empty,Finset.card_singleton,add_zero] at lim
    refine ⟨p,cast,bd,div,by change boundaryLength R ≤ 3*(E.card+2); omega,?_⟩
    intro empty six
    change E = ∅ at empty
    change boundaryLength R = 6 at six
    simp [empty,six] at lim
  have sub := limit {w} {v} onlyH
    (fun x xW lx moved => Finset.mem_singleton.mpr (zTip x (Finset.mem_filter.mp xW).2.1 lx moved))
  have lim := result {w} {v} sub
  simp only [Finset.card_singleton] at lim
  refine ⟨p,cast,bd,div,by change boundaryLength R ≤ 3*(E.card+2); omega,fun empty six => ?_⟩
  have wv : w ≠ v := by
    rintro rfl
    rcases disjoint w with h|h <;> linarith
  have sub' : W ⊆ {w,v} := by
    change E = ∅ at empty
    simpa [empty] using sub
  have card : W.card = B.card+2 := count_plateau P r p mono bd ge zero six
  have c := (Finset.card_le_card sub').trans_eq (Finset.card_pair wv)
  have eqW : W = {w,v} := Finset.eq_of_subset_of_card_le sub' (by rw [Finset.card_pair wv]; omega)
  have eqB : B = ∅ := Finset.card_eq_zero.mp (by omega)
  have valH {u} (a : h u = initial P r u-1) : F u = initial P r u-1 := by
    rw [eq]; exact mixed_inward_keeps_shift P r disjoint a
  have valZ {u} (a : z u = initial P r u-1) : F u = initial P r u-1 := by
    rw [eq,show Branch222.combine (initial P r) h z = Branch222.combine (initial P r) z h by
      funext u; simp [Branch222.combine,add_comm]]
    exact mixed_inward_keeps_shift P r (fun v => (disjoint v).symm) a
  refine ⟨a,a',d,d',b,w,e,v,ha,hz,wv,lb,le,atK lb (valH hb),atK lw (valH hw),atK le (valZ ze),
    atK lv (valZ zv),hb,hw,ze,zv,fun x px => ?_⟩
  constructor
  · intro pure
    cases color : P.part x
    · have bx : x ∈ B := Finset.mem_filter.mpr ⟨by simp,color,px,pure⟩
      simp [eqB] at bx
    · have wx : x ∈ W := Finset.mem_filter.mpr ⟨by simp,color,px,pure⟩
      simpa [eqW] using wx
  · intro hit
    have wx : x ∈ W := by simpa [eqW] using hit
    exact (Finset.mem_filter.mp wx).2.2.2

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_inward_low_shore
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_inward_width
