import HeZhangSphere.Branch411Tip

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Classical
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private def exposed (h : Nat) (w : Fin n) := ∀ g : Face G, w ∈ g.val → 6*h < height P r (corner g)

private theorem ears {W : Finset (Fin n)} (h : Nat) (sq : r.val.length = 4)
    (hw : ∀ w ∈ W, P.part w = true ∧ level P r w ≤ h ∧ exposed P r h w) : W.card ≤ 2 := by
  classical
  let Hit (base w : Fin n) := ∃ p b, Arm P r base h p b ∧ w ∈ G.neighbors b ∧ w ∉ p.val
  let port (base : Fin n) := if u : ∃ w, Hit base w then u.choose else base
  have unique {base w} (hit : Hit base w) : w = port base := by
    have ex : ∃ v, Hit base v := ⟨w,hit⟩
    rw [show port base = ex.choose by simp [port,ex]]
    obtain ⟨p,b,arm,bw,wp⟩ := hit
    obtain ⟨g,d,arm',dv,vg⟩ := ex.choose_spec
    obtain ⟨rfl,rfl⟩ := arm.deterministic P r arm'
    exact next_white_unique (arm.fan P r).2.1 bw dv wp vg
  obtain ⟨i,j,arms⟩ := square_root_two_fans P r sq h
  have sub : W ⊆ {port i,port j} := by
    intro w mem
    obtain ⟨white,le,above⟩ := hw w mem
    have corners {g : Face G} (wg : w ∈ g.val) :
        height P r (center w) = 6*h+4 ∧ height P r (corner g) = 6*h+6 := by
      have rad := height_of_radius P r wg
      have rem := height_mod P r (corner g)
      have gt := above g wg
      simp [phase,white] at rad rem
      unfold level at le; omega
    obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors w).length by rw [G.cubic]; decide)
    obtain ⟨g,_,_,wg,_⟩ := edge_faces hv
    obtain ⟨p,b,fan,ph,bw,wp⟩ := fan_of_low_white P r white (corners wg).1 (fun _ wg => (corners wg).2)
    rcases arms p b fan ph with a|a
    · exact Finset.mem_insert.mpr (Or.inl (unique ⟨p,b,a,bw,wp⟩))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (unique ⟨p,b,a,bw,wp⟩)))
  exact (Finset.card_le_card sub).trans (by by_cases eq : port i = port j <;> simp [eq])

private noncomputable def lowPure (s : Face G → Bool) (b : Bool) (h : Nat) (color : Bool) :
    Finset (Fin n) := by classical exact Finset.univ.filter (fun x =>
      Strict s b x ∧ level P r x ≤ h ∧ P.part x = color)

private theorem exceptional_defect {k t f} (rep : Repaired P r k t f) (j) (s : Face G → Bool)
    (cut : MissedLevel (G := G) f j s) :
    (lowPure P r s (!s r) (j+1) true).card ≤ (lowPure P r s (!s r) (j+1) false).card +
      ((lowPure P r s (!s r) (j+1) true).filter (exposed P r (j+1))).card + 1 := by
  classical
  let W := lowPure P r s (!s r) (j+1) true
  let B := lowPure P r s (!s r) (j+1) false
  let E := W.filter (exposed P r (j+1))
  let X := W \ E
  have wm {w} (m : w ∈ W) : Strict s (!s r) w ∧ level P r w ≤ j+1 ∧ P.part w = true :=
    (Finset.mem_filter.mp m).2
  have bad {w} (m : w ∈ X) : w ∈ W ∧ ∃ g : Face G, w ∈ g.val ∧ height P r (corner g) ≤ 6*(j+1) := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
    refine ⟨a,?_⟩
    by_contra! no
    exact b (Finset.mem_filter.mpr ⟨a,fun g wg => no g wg⟩)
  have conflict {w g} (wW : w ∈ W) (wg : w ∈ (g : Face G).val) (sg : s g = s r) : False := by
    have := (wm wW).1 g wg
    cases e : s r <;> simp_all
  have card := Finset.card_sdiff_add_card_eq_card (show E ⊆ W from Finset.filter_subset _ _)
  change X.card + E.card = W.card at card
  change W.card ≤ B.card + E.card + 1
  rcases rep.low_exception P r j s cut with roots|⟨p,q,u,z,fan,ar,qh,rootU,_,rest⟩
  · have empty : X = ∅ := Finset.eq_empty_of_forall_not_mem (fun w m => by
      obtain ⟨wm,g,wg,gh⟩ := bad m
      exact conflict wm wg (roots g gh))
    simp [empty] at card
    omega
  have tip {w} (m : w ∈ X) : w ∈ q.val := by
    obtain ⟨wm,g,wg,gh⟩ := bad m
    by_cases eq : g = q
    · exact eq ▸ wg
    · exact False.elim (conflict wm wg (rest g gh eq))
  have zX : z ∉ X := by
    intro m
    obtain ⟨g,_,_,ug,zg,_⟩ := edge_faces ar.across
    exact conflict (bad m).1 zg (rootU g ug)
  let whites := (q.val.filter P.part).toFinset
  have sub : insert z X ⊆ whites := by
    intro w m
    rcases Finset.mem_insert.mp m with rfl|h
    · simp [whites,ar.wedge.1,ar.wedge.2.1]
    · simp [whites,tip h,(wm (bad h).1).2.2]
  have sizes := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem zX] at sizes
  have wh := face_whites P q
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have wn : whites.card = (q.val.filter P.part).length :=
    List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
  by_cases small : X.card ≤ 1
  · omega
  obtain ⟨a,am,d,dm,ad⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  have am' := wm (bad am).1
  have dm' := wm (bad dm).1
  obtain ⟨b,bq,bl,pure⟩ := compensate_two P r ar (tip am) (tip dm) ad
    (fun eq => zX (eq ▸ am)) (fun eq => zX (eq ▸ dm)) am'.2.2 dm'.2.2 am'.1 dm'.1
  have rad := height_of_radius P r bq
  simp [phase,bl] at rad
  have low : level P r b ≤ j+1 := by unfold level; omega
  have pos := Finset.card_pos.mpr (show B.Nonempty from ⟨b,Finset.mem_filter.mpr ⟨by simp,pure,low,bl⟩⟩)
  omega

/-- Ordinary white ears on the chosen shore. Their incident corners lie
strictly above the old threshold, including at a terminal ray level. -/
noncomputable def ordinaryEars (s : Face G → Bool) (h : Nat) :=
  (lowPure P r s (!s r) h true).filter (exposed P r h)

theorem ordinary_ear_fan {s h w} (hit : w ∈ ordinaryEars P r s h) :
    ∃ p b, Fan P r p b ∧ height P r (corner p) = 6*h ∧ w ∈ G.neighbors b ∧ w ∉ p.val := by
  obtain ⟨m,ex⟩ := Finset.mem_filter.mp hit
  obtain ⟨_,le,white⟩ := (Finset.mem_filter.mp m).2
  have corners {g : Face G} (wg : w ∈ g.val) :
      height P r (center w) = 6*h+4 ∧ height P r (corner g) = 6*h+6 := by
    have rad := height_of_radius P r wg
    have rem := height_mod P r (corner g)
    have gt := ex g wg
    simp [phase,white] at rad rem
    unfold level at le; omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors w).length by rw [G.cubic]; decide)
  obtain ⟨g,_,_,wg,_⟩ := edge_faces hv
  exact fan_of_low_white P r white (corners wg).1 (fun _ zg => (corners zg).2)

theorem ordinary_ear_budget (s : Face G → Bool) (h : Nat) (sq : r.val.length = 4) :
    (ordinaryEars P r s h).card ≤ 2 := by
  apply ears P r _ sq
  intro w m
  obtain ⟨a,b⟩ := Finset.mem_filter.mp m
  obtain ⟨_,le,wh⟩ := (Finset.mem_filter.mp a).2
  exact ⟨wh,le,b⟩

theorem Repaired.width_by_ears {k t f} (rep : Repaired P r k t f) (j : Nat)
    (s : Face G → Bool) (cut : MissedLevel (G := G) f j s) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s (j+1)) ≤ 3*((ordinaryEars P r s (j+1)).card+1) := by
  classical
  let c := !s r
  let R := highPart (level P r) s c (j+1)
  let mask (x : Fin n) : Nat := if f x = (j : ℚ)+1 then 1 else 0
  have bound : BoundaryAt s mask 1 := fun e d => by simp [mask,(cut e d).1,(cut e d).2]
  have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : j+2 ≤ level P r y) : R y = true := by
    obtain ⟨g,gm,di⟩ := dart_iff.mp xy
    let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
    obtain ⟨xg,yg⟩ := dart_ends di
    have sg := (of_decide_eq_true hx).2 g' xg
    have gt : (j : ℚ)+1 < (level P r y : ℚ) := by exact_mod_cast hy
    have ne : f y ≠ (j : ℚ)+1 := by
      rcases rep.range P r y with a|a <;> unfold initial at a <;> linarith
    have pure := strict_off_level bound (show mask y ≠ 1 by simp [mask,ne]) (f := g') yg
    exact decide_eq_true ⟨hy,sg ▸ pure⟩
  have mass := corrected_charge P r (j+2) R s c (fun _ h => (of_decide_eq_true h).1) closed
  have corr : correction P s c R = ((lowPure P r s c (j+1) false).card : ℤ) -
      (lowPure P r s c (j+1) true).card := by
    have counts (b : Bool) : ((lowPure P r s c (j+1) b).card : ℤ) =
        ∑ x : Fin n, if Strict s c x ∧ level P r x ≤ j+1 ∧ P.part x = b then 1 else 0 := by
      simp [lowPure]
    rw [counts,counts,← Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro x _
    by_cases a : Strict s c x <;> by_cases l : j+1 < level P r x <;> cases b : P.part x <;>
      simp [R,highPart,spin,a,l,b,Nat.le_of_not_gt,not_le.mpr]
  change charge P s c = 0 at zero
  rw [zero,corr] at mass
  have good := exceptional_defect P r rep j s cut
  change (lowPure P r s c (j+1) true).card ≤
    (lowPure P r s c (j+1) false).card + (ordinaryEars P r s (j+1)).card + 1 at good
  change boundaryLength (G := G) R ≤ _
  omega

/-- On every positive level the bound includes all original high components
and applies to either choice of repaired ray. -/
theorem Repaired.width_nine {k t f} (rep : Repaired P r k t f) (j : Nat)
    (s : Face G → Bool) (sq : r.val.length = 4) (cut : MissedLevel (G := G) f j s)
    (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s (j+1)) ≤ 9 := by
  have limit := ordinary_ear_budget P r s (j+1) sq
  have width := rep.width_by_ears P r j s cut zero
  omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.Repaired.width_nine
