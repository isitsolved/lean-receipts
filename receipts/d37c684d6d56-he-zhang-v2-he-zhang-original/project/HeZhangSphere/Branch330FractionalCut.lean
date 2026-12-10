import HeZhangSphere.Branch330Shore
import HeZhangSphere.Branch330InwardCut
import HeZhangSphere.Branch411Bottom
import HeZhangSphere.Branch222DoubleCut

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem anchor_band {u g : Face G} {x : Fin n}
    (rise : height P r (corner g) = height P r (corner u)+6)
    (xu : x ∈ u.val) (xg : x ∈ g.val) :
    level P r x = height P r (corner u)/6 := by
  have d := height_mod P r (corner u)
  have h := height_of_radius P r xu
  have k := height_of_radius P r xg
  cases c : P.part x <;> simp [phase,c] at d h k <;> unfold level <;> omega

private theorem no_boundary_at_anchor {x : Fin n} {F : Fin n → ℚ} {s : Face G → Bool} {k : ℚ}
    (full : ∀ e, atVertex x e → load P F e = 1)
    (bd : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = k ∧ F (dst G e) = k)
    {e : Edge G} (diff : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
  intro h
  have a := full e h
  obtain ⟨z,w⟩ := bd e diff
  unfold load at a
  simp [z,w] at a

/-- A missed level below the fractional junction is already a constant
level of the outgoing repair. A level above the junction is already a
constant level of the inward repair. The anchor cannot be on the cut. -/
theorem fractional_boundaries {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1) :
    ∃ (u : Face G) (m : ℕ) (f h : Fin n → ℚ), Branch411.Repaired P r m u f ∧
      Binary P h ∧ InwardBands P r h ∧ (∀ v, level P r v ≤ height P r (corner u)/6 → h v = initial P r v) ∧
      level P r x = height P r (corner u)/6 ∧
      ∀ (s : Face G → Bool) (k : ℚ),
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = k ∧ F (dst G e) = k) →
        (k < (level P r x : ℚ) → ∀ e : Edge G, s (left G e) ≠ s (right G e) →
          f (src G e) = k ∧ f (dst G e) = k) ∧
        ((level P r x : ℚ) < k → ∀ e : Edge G, s (left G e) ≠ s (right G e) →
          h (src G e) = k ∧ h (dst G e) = k) := by
  obtain ⟨u,g,m,f,h,rep,ur,stopped,rise,xu,xg,hbin,bands,_,_,low,eq⟩ := data
  have xlevel := anchor_band P r rise xu xg
  have low' (v) (hv : level P r v ≤ level P r x) : h v = initial P r v := low v (by omega)
  have high (v) (hv : level P r x ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  refine ⟨u,m,f,h,rep,hbin,bands,fun v hv => low' v (by omega),xlevel,fun s k bd => ?_⟩
  have val (v : Fin n) (ne : v ≠ x) : F v = f v + h v - initial P r v := by
    simp [eq,anchorPotential,ne]
  have small (v : Fin n) (ne : v ≠ x) (vv : F v = k) (kn : k < (level P r x : ℚ)) : f v = k := by
    rw [val v ne] at vv
    by_cases a : level P r v ≤ level P r x
    · rw [low' v a] at vv; linarith
    rw [high v (by omega)] at vv
    have gt : (level P r x : ℚ)+1 ≤ (level P r v : ℚ) := by
      exact_mod_cast (show level P r x + 1 ≤ level P r v by omega)
    rcases bands.range P r v with eq|eq <;> unfold initial at * <;> linarith
  have big (v : Fin n) (ne : v ≠ x) (vv : F v = k) (kn : (level P r x : ℚ) < k) : h v = k := by
    rw [val v ne] at vv
    by_cases a : level P r x ≤ level P r v
    · rw [high v a] at vv; linarith
    rw [low' v (by omega)] at vv
    have lt : (level P r v : ℚ)+1 ≤ (level P r x : ℚ) := by
      exact_mod_cast (show level P r v + 1 ≤ level P r x by omega)
    rcases rep.range P r v with eq|eq <;> unfold Branch411.initial Branch600.initial at * <;> linarith
  constructor <;> intro kn e diff
  all_goals
    have off := no_boundary_at_anchor P full bd diff
    have ns : src G e ≠ x := fun eq => off (.inl eq)
    have nd : dst G e ≠ x := fun eq => off (.inr eq)
    obtain ⟨sv,dv⟩ := bd e diff
  · exact ⟨small _ ns sv kn,small _ nd dv kn⟩
  · exact ⟨big _ ns sv kn,big _ nd dv kn⟩

/-- A positive balanced missed level below the junction has at most nine
edges on its original high boundary, counting all high components. -/
theorem fractional_width_below {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (sq : r.val.length = 4) {s : Face G → Bool} {j : ℕ}
    (low : j+1 < level P r x) (bd : Branch411.MissedLevel (G := G) F j s)
    (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s (j+1)) ≤
      3*((Branch411.ordinaryEars P r s (j+1)).card+1) ∧
    boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9 := by
  obtain ⟨u,m,f,h,rep,_,_,_,_,cut⟩ := fractional_boundaries P r data full
  have lo : (j : ℚ)+1 < (level P r x : ℚ) := by exact_mod_cast low
  have bd' := (cut s _ bd).1 lo
  exact ⟨rep.width_by_ears P r j s bd' zero,rep.width_nine P r j s sq bd' zero⟩

theorem FractionalBands.positive_height {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) : 0 < level P r x := by
  obtain ⟨u,g,_,_,_,_,ur,_,rise,xu,xg,_,_,_,_,_,_⟩ := data
  have a := anchor_band P r rise xu xg
  have d := height_mod P r (corner u)
  obtain ⟨v,_,lt⟩ := lower_incident_center P r ur
  simp [phase] at d
  omega

/-- Even when the inward changes and anchor are present, the positive
source junction rules out a missed boundary at zero. -/
theorem fractional_no_zero {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (sq : r.val.length = 4) (s : Face G → Bool)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false) :
    ¬∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = 0 ∧ F (dst G e) = 0 := by
  intro bd
  have pos := data.positive_height P r
  obtain ⟨u,m,f,h,rep,_,_,_,xl,cut⟩ := fractional_boundaries P r data full
  have positive : 0 < m := by
    by_contra! hn
    have hm : m = 0 := by omega
    subst m
    cases rep
    simp [root_height] at xl
    omega
  exact (rep.no_zero_cut P r positive sq s yes no) ((cut s 0 bd).1 (by exact_mod_cast pos))

/-- Both repairs and the anchor preserve integrality. The inward moves
are strictly above the positive junction, so no vertex acquires a
negative value. -/
theorem FractionalBands.natural_values {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (v : Fin n) : ∃ j : ℕ, F v = j := by
  have positive := data.positive_height P r
  obtain ⟨u,g,m,f,h,rep,_,_,rise,xu,xg,_,bands,_,_,low,eq⟩ := data
  have xlevel := anchor_band P r rise xu xg
  have cutLevel : height P r (corner g)/6 = level P r x + 1 := by omega
  have old (v) : initial P r v = (level P r v : ℚ) := rfl
  have fx : f x = initial P r x := (rep.invariants P r).2.1 x (by omega)
  have hx : h x = initial P r x := low x (by omega)
  by_cases xv : v = x
  · subst v
    rw [eq,anchorPotential,if_pos rfl,fx,hx,add_sub_cancel_right,old]
    cases c : P.part x
    · exact ⟨level P r x+1,by simp [signed,c]⟩
    · exact ⟨level P r x-1,by rw [Nat.cast_sub (by omega)]; simp [signed,c,sub_eq_add_neg]⟩
  rw [eq,anchorPotential,if_neg xv,add_zero]
  by_cases lower : level P r v ≤ level P r x
  · rw [low v (by omega),add_sub_cancel_right]
    rcases rep.range P r v with h|h
    · exact ⟨level P r v,h⟩
    · exact ⟨level P r v+1,by simpa [Branch411.initial] using h⟩
  have fixed : f v = initial P r v := (rep.invariants P r).2.1 v (by omega)
  rw [fixed,add_comm,add_sub_cancel_right]
  rcases bands.range P r v with hv|hv
  · exact ⟨level P r v,hv⟩
  · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; simpa [initial] using hv⟩

/-- For a balanced cut strictly below the junction every face on the far
shore meets the repaired high region. The positive occupancy of the
final support is used even for faces next to the subsequent anchor. -/
theorem fractional_below_faces {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g : Face G, 0 < occupancyQ P F g)
    {s : Face G → Bool} {j : ℕ} (low : j+1 < level P r x)
    (bd : Branch411.MissedLevel (G := G) F j s) :
    ∃ (u : Face G) (m : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r m u f ∧
      Branch411.MissedLevel (G := G) f j s ∧
      ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, Branch411.repairedHigh r f s (j+1) v = true := by
  classical
  obtain ⟨u,g,m,f,h,rep,_,_,rise,xu,xg,_,bands,_,_,lowBand,eq⟩ := data
  have xl := anchor_band P r rise xu xg
  have jx : (j : ℚ)+1 < (level P r x : ℚ) := by exact_mod_cast low
  have lower {v} (hv : level P r v ≤ level P r x) : h v = initial P r v := lowBand v (by omega)
  have higher {v} (hv : level P r x ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  have anchor : (j : ℚ)+1 ≤ F x ∧ (j : ℚ)+1 < f x := by
    have bound : (j : ℚ)+2 ≤ (level P r x : ℚ) := by
      exact_mod_cast (show j+2 ≤ level P r x by omega)
    have xF : F x = (level P r x : ℚ) + signed P x := by
      simp [eq,anchorPotential,lower le_rfl,higher le_rfl,initial]
    constructor
    · rw [xF]; cases c : P.part x <;> simp [signed,c] <;> linarith
    · simpa [higher le_rfl,initial] using jx
  have values {v} (vx : v ≠ x) :
      (F v < (j : ℚ)+1 → f v < (j : ℚ)+1) ∧
      ((j : ℚ)+1 < F v → (j : ℚ)+1 < f v) ∧
      (F v = (j : ℚ)+1 → f v = (j : ℚ)+1) := by
    have value : F v = f v + h v - initial P r v := by simp [eq,anchorPotential,vx]
    by_cases lowV : level P r v ≤ level P r x
    · rw [value,lower lowV,add_sub_cancel_right]; tauto
    have bound : (level P r x : ℚ)+1 ≤ (level P r v : ℚ) := by
      exact_mod_cast (show level P r x + 1 ≤ level P r v by omega)
    rw [higher (by omega)] at value ⊢
    rcases bands.range P r v with hv|hv <;> unfold initial at * <;> constructor <;>
      first | intros <;> linarith | constructor <;> intros <;> linarith
  have bd' : Branch411.MissedLevel (G := G) f j s := by
    intro e de
    have off := no_boundary_at_anchor P full bd de
    exact ⟨(values (fun e => off (.inl e))).2.2 (bd e de).1,
      (values (fun e => off (.inr e))).2.2 (bd e de).2⟩
  refine ⟨u,m,f,rep,bd',fun g => ⟨?_,?_⟩⟩
  · intro sg
    obtain ⟨v,vg,pure,ne⟩ := occupied_strict P bd g (occ g)
    have notLess : ¬F v < (j : ℚ)+1 := by
      intro lt
      have vn : v ≠ x := fun e => not_lt_of_ge anchor.1 (e ▸ lt)
      have ht := rep.low_shore P r j s bd' v ((values vn).1 lt) g vg
      rw [ht] at sg
      cases s r <;> simp at sg
    have gt : (j : ℚ)+1 < F v := lt_of_le_of_ne (le_of_not_gt notLess) ne.symm
    have vf : (j : ℚ)+1 < f v := by
      by_cases e : v = x
      · exact e ▸ anchor.2
      · exact (values e).2.1 gt
    exact ⟨v,vg,decide_eq_true ⟨by simpa using vf,sg ▸ pure⟩⟩
  · rintro ⟨v,vg,hit⟩
    exact (of_decide_eq_true hit).2 g vg

/-- Above the chosen fractional stop only the other root ray can
contribute an ordinary ear. This also applies when it stops higher up. -/
theorem EndedRay.ordinary_ear_count_at_or_above {j : ℕ} (stop : EndedRay P r j)
    (sq : r.val.length = 4) (s : Face G → Bool) {k : ℕ} (above : j ≤ k) :
    (Branch411.ordinaryEars P r s k).card ≤ 1 := by
  classical
  obtain ⟨d,dr,db,dead,low⟩ := stop
  by_contra! count
  obtain ⟨v,hv,w,hw,vw⟩ := Finset.one_lt_card.mp count
  have origin {x : Fin n} (hx : x ∈ Branch411.ordinaryEars P r s k) :
      ∃ a ∈ r.val, P.part a = false ∧ a ≠ d ∧ Ear P r k a x := by
    obtain ⟨p,b,fan,height,bx,xp⟩ := Branch411.ordinary_ear_fan P r hx
    obtain ⟨a,i,arm,ph⟩ := every_fan_on_arm P r fan
    have rk := arm.base_fan P r
    have eq : i = k := by omega
    subst i
    refine ⟨a,rk.2.1,rk.1,?_,p,b,arm,bx,xp⟩
    rintro rfl
    rcases eq_or_lt_of_le above with rfl|lt
    · obtain ⟨g,xg,gh⟩ := low p b arm x bx xp
      have data := (Finset.mem_filter.mp hx).2
      exact Nat.not_lt_of_ge gh (data g xg)
    · exact dead k lt p b arm
  obtain ⟨a,ar,ab,ad,av⟩ := origin hv
  obtain ⟨c,cr,cb,cd,cw⟩ := origin hw
  have ac : a ≠ c := fun eq => vw (av.unique P r (eq.symm ▸ cw))
  let base := r.val.filter (fun v => !P.part v)
  have member {v} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ base := by simp [base,vr,vb]
  have size := (List.filter_append_perm P.part r.val).length_eq
  have whites := face_whites P r
  simp only [List.length_append] at size
  have baseLength : base.length = 2 := by unfold base; omega
  have cap := packing_length [a,c,d] base (by simp [ac,ad,cd])
    (by simp [member ar ab,member cr cb,member dr db])
  simp [baseLength] at cap

theorem EndedRay.ordinary_ear_count {j : ℕ} (stop : EndedRay P r j)
    (sq : r.val.length = 4) (s : Face G → Bool) {k : ℕ} (above : j < k) :
    (Branch411.ordinaryEars P r s k).card ≤ 1 :=
  stop.ordinary_ear_count_at_or_above P r sq s above.le

/-- Above the fractional junction the picked shore is read from the
inward-repaired distance. Its high part has width at most six and a
multiple of three, with at most one ordinary ear left. -/
theorem fractional_above_six {x : Fin n} {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ g : Face G, 0 < occupancyQ P F g) (sq : r.val.length = 4)
    {s : Face G → Bool} {k : ℕ} (above : level P r x < k)
    (bd : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (zero : charge P s (!s r) = 0) :
    ∃ p : Fin n → ℕ, let R := highPart p s (!s r) k
      (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) ∧
      3 ∣ boundaryLength (G := G) R ∧ boundaryLength (G := G) R ≤ 6 ∧
      (3 < boundaryLength (G := G) R →
        (Branch411.ordinaryEars P r s k).card = 1 ∧
        ∃ (a d : Face G) (b w : Fin n), Inward P r a d b w ∧
          level P r b = k+1 ∧ level P r w = k+1 ∧ p b = k ∧ p w = k ∧
          (∀ v, level P r v = k+1 → (p v : ℚ) =
            initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))) ∧
      Branch600.Binary P (fun v => (p v : ℚ)) ∧ BoundaryAt s p k ∧ EndedRay P r (level P r x) ∧
      InwardBands P r (fun v => (p v : ℚ)) ∧
      ∀ (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
        (a d : Face G) (b w : Fin n), Inward P r a d b w →
        level P r b = k+1 → p b = k → c a ≠ c r := by
  classical
  obtain ⟨u,g,m,f,h,rep,_,ended,rise,xu,xg,bin,bands,uses,color,lowBand,eq⟩ := data
  have xl := anchor_band P r rise xu xg
  have lt : (level P r x : ℚ) < k := by exact_mod_cast above
  have lower {v} (hv : level P r v ≤ level P r x) : h v = initial P r v := lowBand v (by omega)
  have higher {v} (hv : level P r x ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  have fixedZero (v) (z : level P r v = 0) : h v = 0 := by rw [lower (v := v) (by omega),initial,z]; rfl
  have anchor : F x ≤ (k : ℚ) ∧ h x < (k : ℚ) := by
    have bound : (level P r x : ℚ)+1 ≤ k := by
      exact_mod_cast (show level P r x + 1 ≤ k by omega)
    have value : F x = (level P r x : ℚ) + signed P x := by
      simp [eq,anchorPotential,lower le_rfl,higher le_rfl,initial]
    refine ⟨?_,by simpa [lower le_rfl,initial] using lt⟩
    rw [value]; cases c : P.part x <;> simp [signed,c] <;> linarith
  have alternatives (v : Fin n) (vx : v ≠ x) : F v = h v ∨ F v < (k : ℚ) ∧ h v < (k : ℚ) := by
    have val : F v = f v + h v - initial P r v := by simp [eq,anchorPotential,vx]
    by_cases high : level P r x ≤ level P r v
    · exact .inl (by rw [val,higher high,add_comm,add_sub_cancel_right])
    have base : (level P r v : ℚ)+1 ≤ (level P r x : ℚ) := by
      exact_mod_cast (show level P r v + 1 ≤ level P r x by omega)
    rw [lower (by omega),add_sub_cancel_right] at val
    right
    rw [val,lower (by omega)]
    rcases rep.range P r v with hf|hf <;> unfold Branch411.initial Branch600.initial at * <;> constructor <;> linarith
  have compare (v) (vx : v ≠ x) (atK : F v = (k : ℚ)) : h v = (k : ℚ) := by
    rcases alternatives v vx with a|a
    · rw [←a,atK]
    · exact False.elim (a.1.ne atK)
  have inwardCut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ) := by
    intro e de
    have off := no_boundary_at_anchor P full bd de
    exact ⟨compare _ (fun ne => off (.inl ne)) (bd e de).1,compare _ (fun ne => off (.inr ne)) (bd e de).2⟩
  obtain ⟨p,pval,div,wide,flatBound⟩ := bands.width P r bin fixedZero inwardCut zero
  have remaining := ended.ordinary_ear_count P r sq s (by omega : height P r (corner u)/6 < k)
  have bp : BoundaryAt s p k := fun e diff =>
    ⟨by exact_mod_cast ((pval _).trans (inwardCut e diff).1),
     by exact_mod_cast ((pval _).trans (inwardCut e diff).2)⟩
  refine ⟨p,fun q => ⟨?_,?_⟩,div,by omega,?_,by rwa [funext pval],bp,
    xl.symm ▸ ended,by rwa [funext pval],?_⟩
  · intro side
    obtain ⟨v,vq,pure,off⟩ := occupied_strict P bd q (occ q)
    have notLow : ¬F v < (k : ℚ) := by
      intro lo
      have low : h v < (k : ℚ) := by
        by_cases e : v = x
        · exact e ▸ anchor.2
        rcases alternatives v e with a|a
        · exact a ▸ lo
        · exact a.2
      have t := (bands.low_shore P r inwardCut _ low q vq).symm.trans side
      cases c : s r <;> simp [c] at t
    have highF : (k : ℚ) < F v := lt_of_le_of_ne (le_of_not_gt notLow) off.symm
    have vx : v ≠ x := fun e => not_lt_of_ge anchor.1 (e ▸ highF)
    have highH : (k : ℚ) < h v := by
      rcases alternatives v vx with a|a
      · exact a ▸ highF
      · exact False.elim (lt_asymm a.1 highF)
    refine ⟨v,vq,decide_eq_true ⟨?_,side ▸ pure⟩⟩
    rw [←pval] at highH
    exact_mod_cast highH
  · rintro ⟨v,vq,hv⟩
    exact (of_decide_eq_true hv).2 q vq
  · intro many
    have ears : (Branch411.ordinaryEars P r s k).card = 1 := by omega
    refine ⟨ears,?_⟩
    rcases bands (k+1) with fixed|⟨a,d,b,w,mv,lb,lw,values⟩
    · have lim := flatBound fixed
      omega
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have bval : (p b : ℚ) = (k : ℚ) := by
      rw [pval,values b lb,initial,lb]; simp [bw]
    have wval : (p w : ℚ) = (k : ℚ) := by
      rw [pval,values w lw,initial,lw]; simp [bw.symm]
    exact ⟨a,d,b,w,mv,lb,lw,by exact_mod_cast bval,by exact_mod_cast wval,
      fun v h => (pval v).trans (values v h)⟩

  · intro c proper a d b w mv lb bk
    have changed : h b ≠ initial P r b := by
      rw [←pval,bk,initial,lb,Nat.cast_add,Nat.cast_one]
      linarith
    obtain ⟨u,v,i,j,one,cu,hit⟩ := uses c proper b changed
    have eq := Branch222.inward_color_unique P r c proper mv one (.inl rfl) hit
    exact fun ac => color c proper (cu.symm.trans (eq.symm.trans ac))

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_boundaries
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_width_below
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_no_zero

#print axioms HeZhang.FacialMap.Sphere.Branch330.FractionalBands.positive_height
#print axioms HeZhang.FacialMap.Sphere.Branch330.FractionalBands.natural_values
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_below_faces

#print axioms HeZhang.FacialMap.Sphere.Branch330.EndedRay.ordinary_ear_count

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_above_six

#print axioms HeZhang.FacialMap.Sphere.Branch330.EndedRay.ordinary_ear_count_at_or_above
