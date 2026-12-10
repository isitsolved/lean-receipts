import HeZhangSphere.Takeover330IntegerLow
import HeZhangSphere.Split330IntegerHighCStar
import HeZhangSphere.Branch330IntegerLargeCapCStar

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical BigOperators
open private repaired_natural from HeZhangSphere.Split330IntegerHighComponent
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private no_charge_on_false from HeZhangSphere.Split330IntegerHighExclude

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- A flat dropping B side of a cutoff C star comes from a black fan
on the preceding layer. The black fan determines the C face. -/
theorem CStarFrame.integer_flat_drop_fan {g : Face G}
    (F : CStarFrame P r g A B) (H : IntegerCStarHeights F) {h : ℕ}
    (gh : height P r (corner g) = 6*(h+1))
    (flat : height P r (corner F.bDrop.other) = height P r (corner g)) :
    Fan P r F.aDrop.other F.rim.z ∧ height P r (corner F.aDrop.other) = 6*h := by
  have zg := (touch_ends F.rim.uz).2
  have za := F.aDrop.yOther
  have zb := F.bDrop.xOther
  have rad := height_of_radius P r zg
  have low := F.rim.zLow
  simp [phase,F.rim.zBlack] at rad
  have zHeight : height P r (center F.rim.z)+4 = height P r (corner g) := by omega
  have ag : F.aDrop.other ≠ g := F.aDrop.ne
  have bg : F.bDrop.other ≠ g := F.bDrop.ne
  have ab : F.aDrop.other ≠ F.bDrop.other := by have := H.aDrop; intro eq; rw [eq,flat] at this; omega
  have aLev := H.aDrop
  refine ⟨⟨F.rim.zBlack,za,?_⟩,by omega⟩
  intro u zu ne
  rcases triangle_faces za zg zb ag ab bg.symm zu with eq|eq|eq
  · exact (ne eq).elim
  · rw [eq]; omega
  · rw [eq,flat]; omega

/-- For a retained cutoff C face with its outgoing A port retained,
the incoming crossing and the flat dropping side are the only terms
that can cancel its negative unit. -/
theorem CStarFrame.integer_cutoff_charge_le {g : Face G}
    (F : CStarFrame P r g A B) (H : IntegerCStarHeights F)
    (part : (A ++ B ++ C).Perm G.faces) (s : Face G → Bool) (h : ℕ)
    (gh : height P r (corner g) = 6*h)
    (below : ∀ q : Face G, height P r (corner q) < 6*h → s q = false)
    (above : ∀ q : Face G, 6*h < height P r (corner q) → s q = true)
    (gIn : s g = true) (outA : s F.aOut.other = true) :
    faceHighCharge P s g.val ≤ -1 + (if s F.bIn.other = false then 1 else 0) +
      (if s F.bDrop.other = true then 1 else 0) := by
  rw [F.integer_charge_at_height H part s h gh below]
  have arOrBr : s F.aRise.other = true ∨ s F.bRise.other = true := by
    rcases H.strictRise with ar|br
    · exact .inl (above _ (by omega))
    · exact .inr (above _ (by omega))
  rcases arOrBr with ar|br
  · cases bi : s F.bIn.other <;> cases bd : s F.bDrop.other <;>
      norm_num [shoreMark,gIn,outA,ar,bi,bd]
  · cases ai : s F.aRise.other <;> cases bi : s F.bIn.other <;>
      cases bd : s F.bDrop.other <;> norm_num [shoreMark,gIn,outA,br,ai,bi,bd]

set_option maxHeartbeats 1600000 in
/-- Bound a lower cutoff by its retained C faces. At most two flat
dropping fans can contribute, and an omitted flat side uses one of those
two fans. The entering port can cancel one further unit. -/
theorem PureIntegerCapped.lower_kept_C_charge_bound
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (below : ∀ q : Face G, height P r (corner q) < 6*(i.val+1) → s q = false)
    (above : ∀ q : Face G, 6*(i.val+1) < height P r (corner q) → s q = true)
    (loss : ℕ)
    (lost : loss = 0 ∨ loss = 1 ∧ ∃ g : Face G, g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true ∧
      ∀ F : CStarFrame P r g A B,
        height P r (corner F.bDrop.other) = 6*(i.val+1) ∧ s F.bDrop.other = false) :
    charge P s true ≤ 3 - (loss : ℤ) -
      ((Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
        height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card : ℤ) := by
  classical
  let h := i.val+1
  let Q := d.orientation
  let S := C.toFinset
  let face (l : List (Fin n)) (m : l ∈ S) : Face G :=
    ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by
      have := List.mem_toFinset.mp m
      simp [this]))⟩
  let frame (g : Face G) (gc : g.val ∈ C) : CStarFrame P r g A B :=
    (integer_C_rim P r part ac bc cc qa qb qc ra sq none gc).some.frame part ac bc cc gc |>.some
  let K := S.filter (fun l => ∃ g : Face G, g.val = l ∧ height P r (corner g) = 6*h ∧ s g = true)
  have kept {l : List (Fin n)} (m : l ∈ S) :
      l ∈ K ↔ height P r (corner (face l m)) = 6*h ∧ s (face l m) = true := by
    unfold K
    rw [Finset.mem_filter]
    refine ⟨fun a => ?_,fun a => ⟨m,face l m,rfl,a⟩⟩
    obtain ⟨_,g,eq,gh,sg⟩ := a
    have same : g = face l m := Subtype.ext eq
    exact same ▸ And.intro gh sg
  have keptCount : (Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card ≤ K.card := by
    let X := Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*h ∧ s g = true)
    change X.card ≤ K.card
    rw [←Finset.card_image_of_injective X (show Function.Injective (Subtype.val : Face G → List (Fin n))
      from Subtype.val_injective)]
    apply Finset.card_le_card
    intro l lm
    obtain ⟨g,gm,rfl⟩ := Finset.mem_image.mp lm
    obtain ⟨_,gc,gh,sg⟩ := Finset.mem_filter.mp gm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr gc,g,rfl,gh,sg⟩
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,bh,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have cross {e : Edge G} {g : Face G} (ge : g ∈ sides e) (gh : height P r (corner g) = 6*h)
      (pos : 0 < load P (layerPotential P r h) e)
      (diff : s (tail Q e) ≠ s (head Q e)) : e = p.path.removed i ∨ e = back := by
    have fixed (v : Fin n) (vg : v ∈ g.val) : d.f v = initial P r v := by
      have := integral_corner_rim_level_le P r gh vg
      have tm := height_mod P r (corner t)
      simp [phase] at tm
      apply d.fixed
      unfold h at *
      omega
    have hit : 0 < load P (integerSection d.f h) e := by
      rwa [integer_section_unchanged P r fixed ge]
    exact (ports e).mp ⟨(crosses_iff (Q := Q) e).mpr diff,integer_section_retains P d.binary hit⟩
  have aA : (tail Q (p.path.removed i)).val ∈ A := by
    change (tail Q (p.path.removed i)).val ∈ A
    rw [p.sameRemoved]
    exact (d.route.port i).1
  have outA {g : Face G} (gc : g.val ∈ C) (gh : height P r (corner g) = 6*h)
      (sg : s g = true) : s (frame g gc).aOut.other = true := by
    let F := frame g gc
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨_,⟨et,eh⟩⟩ := F.oriented_ports part gc d.cyclic
    have side : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
    cases ht : s F.aOut.other
    · have dif : s (tail Q F.aOut.edge) ≠ s (head Q F.aOut.edge) := by simp [Q,et,eh,sg,ht]
      rcases cross side gh (main_layer_of_selected P r H.aOutSelected side gh) dif with eq|eq
      · have eqg := et.symm.trans (congrArg (tail Q) eq)
        exact ((main_C_not_AB part gc).1 (eqg ▸ aA)).elim
      · exact (Bool.false_ne_true (bt.symm.trans (eq ▸ (et.symm ▸ sg)))).elim
    · rfl
  let incoming (l : List (Fin n)) := ∃ m : l ∈ S, s (frame (face l m) (List.mem_toFinset.mp m)).bIn.other = false
  let flat (l : List (Fin n)) := ∃ m : l ∈ S,
    s (frame (face l m) (List.mem_toFinset.mp m)).bDrop.other = true
  let I := K.filter incoming
  let Flt := K.filter flat
  have incomingHead {l : List (Fin n)} (lm : l ∈ I) : (head Q back).val = l := by
    obtain ⟨lk,m,off⟩ := Finset.mem_filter.mp lm
    let g := face l m
    let F := frame g (List.mem_toFinset.mp m)
    obtain ⟨gh,sg⟩ := (kept m).mp lk
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨⟨et,eh⟩,_⟩ := F.oriented_ports part (List.mem_toFinset.mp m) d.cyclic
    have side : g ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
    have diff : s (tail Q F.bIn.edge) ≠ s (head Q F.bIn.edge) := by
      change s (tail d.orientation F.bIn.edge) ≠ s (head d.orientation F.bIn.edge)
      rw [et,eh]; exact fun e => Bool.false_ne_true (off.symm.trans (e.trans sg))
    have eq := (cross side gh (main_layer_of_selected P r H.bInSelected side gh) diff).resolve_left
      (fun eq => Bool.false_ne_true (off.symm.trans (et.symm ▸ (eq ▸ outT))))
    exact congrArg Subtype.val (eq ▸ eh)
  have one : I.card ≤ 1 := Finset.card_le_one.mpr (fun a am b bm => (incomingHead am).symm.trans (incomingHead bm))
  obtain ⟨u,v,arms⟩ := square_root_two_fans P r sq i.val
  let Hit (base : Fin n) (l : List (Fin n)) :=
    ∃ (g a : Face G) (z : Fin n), g.val = l ∧ g.val ∈ C ∧ z ∈ g.val ∧ Arm P r base i.val a z
  have unique {base : Fin n} {l l' : List (Fin n)} (a : Hit base l) (b : Hit base l') : l = l' := by
    obtain ⟨g,a,z,rfl,gc,zg,arm⟩ := a
    obtain ⟨g',a',z',rfl,gc',zg',arm'⟩ := b
    have eq := (arm.deterministic P r arm').2
    exact common_vertex_unique (cover_separates cc) gc gc' zg (eq.symm ▸ zg')
  let chosen (base : Fin n) := if ex : ∃ l, Hit base l then ex.choose else []
  have chooseEq {base : Fin n} {l : List (Fin n)} (hit : Hit base l) : l = chosen base := by
    have ex : ∃ l, Hit base l := ⟨l,hit⟩
    simp only [chosen,dif_pos ex]
    exact unique hit ex.choose_spec
  have flatFits {l : List (Fin n)} (m : l ∈ S) (lk : l ∈ K)
      (bd : height P r (corner (frame (face l m) (List.mem_toFinset.mp m)).bDrop.other) = 6*h) :
      l ∈ ({chosen u,chosen v} : Finset (List (Fin n))) := by
    let g := face l m
    let F := frame g (List.mem_toFinset.mp m)
    have gh := ((kept m).mp lk).1
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    obtain ⟨fan,lev⟩ := F.integer_flat_drop_fan H gh (bd.trans gh.symm)
    rcases arms _ _ fan lev with a|a
    · exact Finset.mem_insert.mpr (.inl (chooseEq ⟨g,_,_,rfl,List.mem_toFinset.mp m,
        (touch_ends F.rim.uz).2,a⟩))
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (chooseEq
        ⟨g,_,_,rfl,List.mem_toFinset.mp m,(touch_ends F.rim.uz).2,a⟩)))
  have sub : Flt ⊆ {chosen u,chosen v} := by
    intro l lm
    obtain ⟨lk,m,bd⟩ := Finset.mem_filter.mp lm
    let g := face l m
    let F := frame g (List.mem_toFinset.mp m)
    have gh := ((kept m).mp lk).1
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    apply flatFits m lk
    rcases H.bDrop with flat|drop
    · exact flat.trans gh
    · have lev := drop.trans gh
      have lt : height P r (corner F.bDrop.other) < 6*h := by omega
      exact (Bool.false_ne_true ((below _ lt).symm.trans bd)).elim
  have boundTwo : ({chosen u,chosen v} : Finset (List (Fin n))).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have two : Flt.card+loss ≤ 2 := by
    rcases lost with eq|⟨eq,g,gc,gh,sg,drop⟩
    · simpa [eq] using (Finset.card_le_card sub).trans boundTwo
    · have gm : g.val ∈ S := List.mem_toFinset.mpr gc
      have lk : g.val ∈ K := Finset.mem_filter.mpr ⟨gm,g,rfl,gh,sg⟩
      have drop' (m : g.val ∈ S) :
          height P r (corner (frame (face g.val m) (List.mem_toFinset.mp m)).bDrop.other) = 6*h ∧
          s (frame (face g.val m) (List.mem_toFinset.mp m)).bDrop.other = false := by
        have same : face g.val m = g := Subtype.ext rfl
        have all : ∀ F : CStarFrame P r (face g.val m) A B,
            height P r (corner F.bDrop.other) = 6*h ∧ s F.bDrop.other = false := by
          rw [same]
          exact drop
        exact all _
      have outside : g.val ∉ Flt := by
        intro inside
        obtain ⟨_,m,hit⟩ := Finset.mem_filter.mp inside
        exact Bool.false_ne_true ((drop' m).2.symm.trans hit)
      have both : insert g.val Flt ⊆ ({chosen u,chosen v} : Finset (List (Fin n))) :=
        Finset.insert_subset_iff.mpr ⟨flatFits gm lk (drop' gm).1,sub⟩
      have count := (Finset.card_le_card both).trans boundTwo
      simpa [Finset.card_insert_of_not_mem outside,eq] using count
  have point (l : List (Fin n)) (lm : l ∈ S) :
      faceHighCharge P s l ≤ -(if l ∈ K then (1 : ℤ) else 0) +
        (if l ∈ I then 1 else 0) + (if l ∈ Flt then 1 else 0) := by
    let g := face l lm
    let F := frame g (List.mem_toFinset.mp lm)
    have H := F.integer_heights part ac bc cc qa qb qc ra sq none
    by_cases lk : l ∈ K
    · obtain ⟨gh,sg⟩ := (kept lm).mp lk
      have ieq : l ∈ I ↔ s F.bIn.other = false := by simp [I,lk,incoming,F,g,lm]
      have feq : l ∈ Flt ↔ s F.bDrop.other = true := by simp [Flt,lk,flat,F,g,lm]
      simpa only [lk,if_true,ieq,feq] using
        F.integer_cutoff_charge_le H part s h gh below above sg (outA (List.mem_toFinset.mp lm) gh sg)
    · have li : l ∉ I := fun m => lk (Finset.mem_filter.mp m).1
      have lf : l ∉ Flt := fun m => lk (Finset.mem_filter.mp m).1
      simp only [lk,li,lf,if_false,neg_zero,add_zero]
      cases sg : s g
      · exact le_of_eq (no_charge_on_false sg)
      · have gh : 6*h < height P r (corner g) := by
          have ne : height P r (corner g) ≠ 6*h := fun eq => lk ((kept lm).mpr ⟨eq,sg⟩)
          exact lt_of_le_of_ne (le_of_not_gt (fun low =>
            Bool.false_ne_true ((below g low).symm.trans sg))) ne.symm
        change faceHighCharge P s g.val ≤ 0
        rw [F.integer_charge_above_height H part s h gh above]
        by_cases atNext : height P r (corner g) = 6*(h+1)
        · rw [if_pos atNext]
          cases a : s F.aDrop.other <;> cases b : s F.bDrop.other <;> norm_num [shoreMark,a,b]
        · simp [atNext]
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have tally (U : Finset (List (Fin n))) (sub : U ⊆ S) :
      (∑ l ∈ S, if l ∈ U then (1 : ℤ) else 0) = (U.card : ℤ) := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun l => l ∈ U) = U := by
      ext l
      exact ⟨fun m => (Finset.mem_filter.mp m).2,fun m => Finset.mem_filter.mpr ⟨sub m,m⟩⟩
    simp [eq]
  have bounds := Finset.sum_le_sum point
  have KS : K ⊆ S := Finset.filter_subset _ S
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    tally K KS,tally I ((Finset.filter_subset _ K).trans KS),
    tally Flt ((Finset.filter_subset _ K).trans KS)] at bounds
  rw [high_charge_by_class P s cc,←List.sum_toFinset _ cnd]
  change (∑ l ∈ S, faceHighCharge P s l) ≤ 3 - (loss : ℤ) - _
  omega

theorem PureIntegerCapped.lower_four_kept_C_negative
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (below : ∀ q : Face G, height P r (corner q) < 6*(i.val+1) → s q = false)
    (above : ∀ q : Face G, 6*(i.val+1) < height P r (corner q) → s q = true)
    (many : 4 ≤ (Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card) :
    charge P s true < 0 := by
  have bound := p.lower_kept_C_charge_bound part ac bc cc qa qb qc ra sq none closed lower
    outT outH below above 0 (.inl rfl)
  omega

set_option maxHeartbeats 1000000 in
/-- If a balanced low cut with complete upper shore has a negative
C star, its positive C star is the head of the unique returning
support edge, and uses a kept flat dropping neighbor. -/
theorem PureIntegerCapped.lower_positive_C_of_negative
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (lower : 6*(i.val+1) < height P r (corner t))
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (below : ∀ q : Face G, height P r (corner q) < 6*(i.val+1) → s q = false)
    (above : ∀ q : Face G, 6*(i.val+1) < height P r (corner q) → s q = true)
    (zero : charge P s true = 0)
    (negative : ∃ l ∈ C, faceHighCharge P s l < 0) :
    ∃ (g : Face G) (F : CStarFrame P r g A B),
      g.val ∈ C ∧ height P r (corner g) = 6*(i.val+1) ∧ faceHighCharge P s g.val = 1 ∧
      s g = true ∧ s F.bIn.other = false ∧ s F.aOut.other = true ∧
      s F.aRise.other = true ∧ s F.bDrop.other = true ∧
      height P r (corner F.bDrop.other) = height P r (corner g) ∧
      (∀ e, BondEdge s e ∧ e ∈ supp P d.f ↔ e = p.path.removed i ∨ e = F.bIn.edge) := by
  classical
  let h := i.val+1
  let Q := d.orientation
  have cnd : C.Nodup := (List.nodup_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.1
  have somePos : ∃ l ∈ C, 0 < faceHighCharge P s l := by
    by_contra! no
    obtain ⟨l,lc,neg⟩ := negative
    have sum := Finset.sum_lt_sum
      (s := C.toFinset) (f := faceHighCharge P s) (g := fun _ => (0 : ℤ))
      (fun l m => no l (List.mem_toFinset.mp m)) ⟨l,List.mem_toFinset.mpr lc,neg⟩
    have total := high_charge_by_class P s cc
    rw [←List.sum_toFinset _ cnd,zero] at total
    simp only [Finset.sum_const_zero,←total,lt_irrefl] at sum
  obtain ⟨l,lc,pos⟩ := somePos
  let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc]))⟩
  have sg : s g = true := by
    cases sg : s g
    · have flat := no_charge_on_false (P := P) sg
      change 0 < faceHighCharge P s g.val at pos
      omega
    · rfl
  obtain ⟨rim⟩ := integer_C_rim P r part ac bc cc qa qb qc ra sq none (show g.val ∈ C from lc)
  obtain ⟨F⟩ := rim.frame part ac bc cc lc
  have H := F.integer_heights part ac bc cc qa qb qc ra sq none
  have gh : height P r (corner g) = 6*h := by
    rcases lt_trichotomy (height P r (corner g)) (6*h) with lt|eq|gt
    · exact (Bool.false_ne_true ((below _ lt).symm.trans sg)).elim
    · exact eq
    · change 0 < faceHighCharge P s g.val at pos
      rw [F.integer_charge_above_height H part s h gt above] at pos
      by_cases atNext : height P r (corner g) = 6*(h+1)
      · rw [if_pos atNext] at pos
        cases a : s F.aDrop.other <;> cases b : s F.bDrop.other <;> norm_num [shoreMark,a,b] at pos
      · simp [atNext] at pos
  have sections (j : Fin (d.top+1)) :
      0 < load P (integerSection d.f (j.val+1)) (p.path.removed j) := by
    rw [p.sameRemoved]
    exact (d.route.port j).2.2
  obtain ⟨back,_,bt,_,_,ports⟩ :=
    p.path.missed_ports d.compatible d.binary (repaired_natural d (by omega)) sections closed outT outH
  have cross {e : Edge G} (ge : g ∈ sides e) (ep : 0 < load P (layerPotential P r h) e)
      (diff : s (tail Q e) ≠ s (head Q e)) : e = p.path.removed i ∨ e = back := by
    have hit : 0 < load P (integerSection d.f h) e := by
      rw [old_layer_agrees (d := d) lower]
      exact ep
    exact (ports e).mp ⟨(crosses_iff (Q := Q) e).mpr diff,integer_section_retains P d.binary hit⟩
  obtain ⟨⟨it,ih⟩,⟨ot,oh⟩⟩ := F.oriented_ports part lc d.cyclic
  have outA : s F.aOut.other = true := by
    cases off : s F.aOut.other
    · have side : g ∈ sides F.aOut.edge := by rw [F.aOut.sidesEq]; simp
      have diff : s (tail Q F.aOut.edge) ≠ s (head Q F.aOut.edge) := by simp [Q,ot,oh,sg,off]
      rcases cross side (main_layer_of_selected P r H.aOutSelected side gh) diff with eq|eq
      · have removedA : (tail Q (p.path.removed i)).val ∈ A := by
          change (tail Q (p.path.removed i)).val ∈ A
          rw [p.sameRemoved]
          exact (d.route.port i).1
        have same := ot.symm.trans (congrArg (tail Q) eq)
        exact ((main_C_not_AB part lc).1 (same ▸ removedA)).elim
      · exact (Bool.false_ne_true (bt.symm.trans (eq ▸ (ot.symm ▸ sg)))).elim
    · rfl
  have arOrBr : s F.aRise.other = true ∨ s F.bRise.other = true := by
    rcases H.strictRise with ar|br
    · exact .inl (above _ (by omega))
    · exact .inr (above _ (by omega))
  have formula := F.integer_charge_at_height H part s h gh below
  change 0 < faceHighCharge P s g.val at pos
  have marks : s F.bIn.other = false ∧ s F.aRise.other = true ∧ s F.bDrop.other = true ∧
      faceHighCharge P s g.val = 1 := by
    rcases arOrBr with ar|br
    · cases bi : s F.bIn.other <;> cases bd : s F.bDrop.other <;>
        simp [shoreMark,sg,outA,ar,bi,bd] at formula ⊢ <;> omega
    · cases ai : s F.aRise.other <;> cases bi : s F.bIn.other <;>
        cases bd : s F.bDrop.other <;> simp [shoreMark,sg,outA,br,ai,bi,bd] at formula ⊢ <;> omega
  obtain ⟨bi,ar,bd,value⟩ := marks
  have flat : height P r (corner F.bDrop.other) = height P r (corner g) := by
    rcases H.bDrop with flat|low
    · exact flat
    · exact (Bool.false_ne_true ((below _ (by omega)).symm.trans bd)).elim
  have side : g ∈ sides F.bIn.edge := by rw [F.bIn.sidesEq]; simp
  have diff : s (tail Q F.bIn.edge) ≠ s (head Q F.bIn.edge) := by simp [Q,it,ih,bi,sg]
  have eq := (cross side (main_layer_of_selected P r H.bInSelected side gh) diff).resolve_left
    (fun eq => Bool.false_ne_true (bi.symm.trans (it.symm ▸ (eq ▸ outT))))
  exact ⟨g,F,lc,gh,value,sg,bi,outA,ar,bd,flat,eq.symm ▸ ports⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_flat_drop_fan
#print axioms HeZhang.FacialMap.Sphere.Branch330.CStarFrame.integer_cutoff_charge_le

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_four_kept_C_negative

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_positive_C_of_negative

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_kept_C_charge_bound
