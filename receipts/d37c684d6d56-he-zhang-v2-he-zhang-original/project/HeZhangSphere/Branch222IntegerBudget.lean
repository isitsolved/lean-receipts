import HeZhangSphere.Branch222Integer
import HeZhangSphere.Branch222IntegerSplit
import HeZhangSphere.Branch600Assembly

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)

include part in
theorem double_slots_bound : slots P r 2 A ≤ (saddles P r).card := by
  classical
  let X := A.filter (fun l => faceArity P r l == 2)
  have nd := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
  have sub : X.toFinset ⊆ (saddles P r).image Subtype.val := by
    intro l hl
    obtain ⟨la,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hl)
    have mem := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [la])
    let q : Face G := ⟨l,List.mem_toFinset.mpr mem⟩
    have ar : arity P r q = 2 := by simpa [faceArity,mem,q] using h
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨by simp,ar.ge⟩,rfl⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (nd.filter _)] at le
  simpa [slots,List.countP_eq_length_filter,X] using le

include part ac bc cc in
theorem three_holes_of_landings (ra : r.val ∈ A) {q t u v p g w z}
    (a : Lands P r q u (.integer p w)) (d : Lands P r t v (.integer g z)) (pg : p ≠ g) :
    3 ≤ slots P r 0 A := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  let L := A.filter (fun f => faceArity P r f == 0)
  have hole {i : Face G} (ih : arity P r i = 0) (col : c i = c r) : i.val ∈ L := by
    have ia : i.val ∈ A := by
      by_contra out
      by_cases ib : i.val ∈ B <;> simp [c,classColor,ra,out,ib] at col
      all_goals revert col; decide
    exact List.mem_filter.mpr ⟨ia,by simp [faceArity,List.mem_toFinset.mp i.property,ih]⟩
  obtain ⟨pr,ph,pc⟩ := a.integer_data P r c proper
  obtain ⟨gr,gh,gc⟩ := d.integer_data P r c proper
  have root : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have nd : [p.val,g.val,r.val].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_self,and_true]
    exact ⟨⟨fun e => pg (Subtype.ext e),fun e => pr (Subtype.ext e)⟩,fun e => gr (Subtype.ext e)⟩
  have count := packing_length [p.val,g.val,r.val] L nd
    (by simp [hole ph pc,hole gh gc,hole root rfl])
  simpa [L,slots,List.countP_eq_length_filter] using count

include part ac bc cc qa qb qc
/-- Whenever any integer saddle exists, the initial support already has
the balanced target cardinality. This includes one high-high saddle with
a second fractional critical site. -/
theorem integer_budget (ra : r.val ∈ A) (sq : r.val.length = 4) {q : Face G} (sd : 2 ≤ arity P r q) :
    slots P r 0 C = 0 ∧ (Finset.univ.filter (selected P r)).card = 2*A.length+B.length := by
  classical
  have bound := balanced_peak_inequality P r part ac bc cc qa qb qc ra sq
  have prof := point_profile part ac bc cc qa qb qc P r ra sq
  have pos := Finset.card_pos.mpr (show (saddles P r).Nonempty from ⟨q,Finset.mem_filter.mpr ⟨by simp,sd⟩⟩)
  suffices z : slots P r 0 C = 0 by exact ⟨z,by omega⟩
  by_contra deficit
  have noPeak : (fractionalPeaks P r).card = 0 := by omega
  have land {b} (w : HighWedge P r q b) : ∃ t v, Lands P r q b (.integer t v) := by
    obtain ⟨e,h⟩ := Track.lands P r (Track.start sd w)
    cases e with
    | integer t v => exact ⟨t,v,h⟩
    | fractional v =>
      have hit := Finset.card_pos.mpr (show (fractionalPeaks P r).Nonempty from
        ⟨v,Finset.mem_filter.mpr ⟨by simp,h.peak P r⟩⟩)
      omega
  rcases saddle_wedges P r sd with ⟨b,u,bu,wb,wu⟩|⟨b,u,bu,wb,wu⟩
  · obtain ⟨t,v,h⟩ := land wb
    obtain ⟨t',v',h'⟩ := land wu
    have ne : t ≠ t' := fun eq => distinct_landings P r wb wu bu h h' (congrArg Site.corner eq)
    have many := three_holes_of_landings P r part ac bc cc ra h h' ne
    have cap := double_slots_bound P r part
    omega
  · have crit := fun {t} (h : Critical P r t) => double_wedge_exhausts P r sq sd wb wu bu h
    have low := no_fractional_stop_budget P r sq (fun v h => Site.noConfusion (crit (t := center v) h))
    have sizes := balanced_sizes part ac bc cc qa qb qc
    have size := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
    omega

/-- A single integer saddle, with any fractional critical configuration,
has a corrected binary potential of the target size and unit occupancy. -/
theorem one_integer_construction (ra : r.val ∈ A) (sq : r.val.length = 4) {q : Face G}
    (sd : 2 ≤ arity P r q) (unique : ∀ g, 2 ≤ arity P r g → g = q) :
    ∃ k f, Branch411.Repaired P r k q f ∧ Binary P f ∧ (support P f).card = 2*A.length+B.length ∧
      ∀ g : Face G, occupancyQ P f g = 1 := by
  obtain ⟨v,w⟩ := saddle_has_wedge P r sd
  have cost := (integer_budget P r part ac bc cc qa qb qc ra sq sd).2
  have geom := (balanced_sizes part ac bc cc qa qb qc).2.2
  obtain ⟨k,f,rep,bin,card,unit⟩ := single_saddle_downward P r sq sd w unique (cost.trans geom.symm)
  exact ⟨k,f,rep,bin,card.trans geom,unit⟩

#print axioms integer_budget
#print axioms one_integer_construction
end HeZhang.FacialMap.Sphere.Branch222
