import HeZhangSphere.Branch600Cut

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

theorem Inward.deterministic {q p t b w z} (a : Inward P r q p b w) (d : Inward P r q t b z) :
    p = t ∧ w = z := by
  have wz := next_white_unique a.start.onFace a.across d.across ((a.tips P r q).1.mpr rfl).2
    ((d.tips P r q).1.mpr rfl).2
  subst z
  obtain ⟨c,proper⟩ := face_three_color G
  exact ⟨around_distinct G c proper a.target d.target
    ((a.same_color P r c proper).symm.trans (d.same_color P r c proper)),rfl⟩

theorem Inward.one_high {q t b oldWhite v y} (a : Inward P r q t b oldWhite)
    (h : HighWedge P r t v) (h' : HighWedge P r t y) : v = y := by
  have pm := List.mem_toFinset.mp t.property
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors pm a.target
  have notLow {x} (touch : Touch t.val oldWhite x) {z} (wh : HighWedge P r t z) : x ≠ z := by
    rintro rfl; exact Nat.lt_asymm wh.high (a.flankLow _ touch)
  by_contra ne
  have nd : [i,j,v,y].Nodup := by
    simp [ij,ne,notLow ti h,notLow ti h',notLow tj h,notLow tj h']
  have mem {x} (touch : Touch t.val oldWhite x) : x ∈ t.val.filter (fun z => !P.part z) := by
    simp [(touch_ends touch).2,P.cross _ _ (touch_adj pm touch),a.white]
  have cap := packing_length _ (t.val.filter (fun z => !P.part z)) nd (by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro (mem ti) ⟨mem tj,by simp [h.onFace,h.black],by simp [h'.onFace,h'.black]⟩)
  have white := face_whites P t
  have s := (List.filter_append_perm P.part t.val).length_eq
  have len := (G.facial _ pm).2
  simp only [List.length_cons,List.length_nil] at cap
  simp only [List.length_append] at s
  omega

theorem Track.height_le {s u q b} (tr : Track P r s u q b) :
    height P r (corner s) ≤ height P r (corner q) := by
  induction tr with
  | start => rfl
  | step _ a _ ih => rw [a.rise]; omega

theorem Track.at_start {s u q b} (tr : Track P r s u q b)
    (eq : height P r (corner s) = height P r (corner q)) : s = q ∧ u = b := by
  cases tr with
  | start => exact ⟨rfl,rfl⟩
  | step old a _ => have := old.height_le P r; have := a.rise; omega

theorem Track.by_height {s u q b} (tr : Track P r s u q b) :
    ∀ {t z}, Track P r s u t z → height P r (corner q) = height P r (corner t) → q = t ∧ b = z := by
  induction tr with
  | start =>
    intro t z tr eq
    exact tr.at_start P r eq
  | @step p q b w y old a h ih =>
    intro t z tr eq
    cases tr with
    | start => have := old.height_le P r; have := a.rise; omega
    | step prior d hz =>
      have hr := a.rise; have hr' := d.rise
      obtain ⟨rfl,rfl⟩ := ih prior (by omega)
      obtain ⟨rfl,rfl⟩ := a.deterministic P r d
      exact ⟨rfl,a.one_high P r h hz⟩

theorem arm_height {base j q b} (arm : Arm P r base j q b) : height P r (corner q) = 6*j := by
  induction arm with
  | start => exact root_height P r
  | step _ step _ ih => rw [step.unitRise,ih]; omega

private theorem prefix_step {base k p u} (arm : Arm P r base k p u) {j} (lt : j < k) :
    ∃ q b t v, Arm P r base j q b ∧ Follows P r q b t v ∧ Fan P r t v := by
  induction arm with
  | start => omega
  | @step k p u q b prior s f ih =>
    by_cases e : j = k
    · subst j; exact ⟨p,u,q,b,prior,s,f⟩
    · exact ih (by omega)

theorem arm_before_terminal {base j p b q z k t v} (arm : Arm P r base j p b)
    (arrival : Arrival P r p b q z) (dead : ∀ x, ¬Fan P r q x) (live : Arm P r base k t v) :
    k ≤ j := by
  by_contra! lt
  obtain ⟨p',b',t',v',prior,step,fan⟩ := prefix_step P r live lt
  obtain ⟨rfl,rfl⟩ := arm.deterministic P r prior
  obtain ⟨w,wt,bw,wp,bt,_⟩ := step.witness
  have zw := next_white_unique (arm.fan P r).2.1 arrival.across bw arrival.leftOld wp
  subst w
  obtain ⟨i,j,ij,bi,zi,bj,zj⟩ := edge_faces bw
  rcases triangle_faces arrival.wedge.1 zi zj (fun e => arrival.leftNew (e ▸ bi))
    (fun e => arrival.leftNew (e ▸ bj)) ij wt with e|e|e
  · exact dead v' (e ▸ fan)
  · exact bt (e ▸ bi)
  · exact bt (e ▸ bj)

/-- An unchanged low white ear with a root port. -/
def Ear (k : Nat) (base w : Fin n) : Prop :=
  ∃ q b, Arm P r base k q b ∧ w ∈ G.neighbors b ∧ w ∉ q.val

theorem Ear.unique {k base v w} (a : Ear P r k base v) (d : Ear P r k base w) : v = w := by
  obtain ⟨q,b,tr,bv,vq⟩ := a
  obtain ⟨t,z,td,zw,wt⟩ := d
  obtain ⟨rfl,rfl⟩ := tr.deterministic P r td
  exact next_white_unique (tr.fan P r).2.1 bv zw vq wt

theorem ear_of_pure {p f s k w} (rep : LayerRepair P r f p)
    (cut : BoundaryAt s (corrected P r f) k) (white : P.part w = true)
    (atK : level P r w = k) (pure : Strict s (!s r) w) :
    ∃ base, base ∈ r.val ∧ P.part base = false ∧ Ear P r k base w := by
  have wh : height P r (center w) = 6*k+4 := by
    have hm := height_mod P r (center w)
    simp [phase,white] at hm
    unfold level at atK; omega
  have high (g : Face G) (wg : w ∈ g.val) : height P r (corner g) = 6*k+6 := by
    have lo : ¬ height P r (corner g) ≤ 6*k := by
      intro le
      have j := (rep.small_corner P r cut le).symm.trans (pure g wg)
      cases sr : s r <;> simp [sr] at j
    have rad := height_of_radius P r wg
    simp [phase,white] at rad; omega
  obtain ⟨q,b,fan,hq,bw,wq⟩ := fan_of_low_white P r white wh high
  obtain ⟨u,j,arm,ht⟩ := every_fan_on_arm P r fan
  have jk : j = k := by omega
  subst j
  have root := arm.base_fan P r
  exact ⟨u,root.2.1,root.1,q,b,arm,bw,wq⟩

/-- A simultaneous hit forces a compensating black plateau vertex. -/
theorem collision {base k s z u q b t w v side}
    (term : ArmEnds P r base s z) (ear : Ear P r k base v)
    (tr : Track P r s u q b) (mv : Inward P r q t b w)
    (band : level P r w = k+1) (vp : Strict side (!side r) v) (wp : Strict side (!side r) w) :
    s = q ∧ u = b ∧ Strict side (!side r) b := by
  obtain ⟨j,p,d,arm,arr,dead⟩ := term
  obtain ⟨g,l,live,lv,vg⟩ := ear
  have h₁ := arm_before_terminal P r arm arr dead live
  have h₂ := arm_height P r arm
  have h₃ := arr.unitRise
  have h₄ := tr.height_le P r
  have h₅ := (mv.band P r).2.1
  have h₆ := height_mod P r (corner q)
  simp only [phase] at h₆
  have jk : j = k := by omega
  subst j
  obtain ⟨rfl,rfl⟩ := arm.deterministic P r live
  have zv := next_white_unique (arm.fan P r).2.1 arr.across lv arr.leftOld vg
  subst v
  obtain ⟨rfl,rfl⟩ := tr.at_start P r (by omega)
  refine ⟨rfl,rfl,fun g bg => ?_⟩
  by_cases wg : w ∈ g.val
  · exact wp g wg
  · have gq := (mv.tips P r g).1.mp ⟨bg,wg⟩
    exact gq ▸ vp _ arr.wedge.1

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.collision
