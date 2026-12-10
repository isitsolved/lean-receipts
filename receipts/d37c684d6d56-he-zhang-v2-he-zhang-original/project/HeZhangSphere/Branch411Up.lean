import HeZhangSphere.Branch411UpMatch

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

structure UpRepair (f : Fin n → ℚ) : Prop where
  binary : Binary P f
  size : (supp P f).card = (supp P (Branch600.initial P r)).card
  regular : ∀ g, occupancyQ P f g = if g = r then 0 else 1
  history : ∃ origin : ↥(saddles P r) → Fin n, ∀ x, f x ≠ Branch600.initial P r x →
    ∃ (s : ↥(saddles P r)) (q t : Face G) (b w : Fin n),
      Track P r s.val (origin s) q b ∧ Inward P r q t b w ∧ (x = b ∨ x = w) ∧
      f b = Branch600.initial P r b - 1 ∧ f w = Branch600.initial P r w - 1
  anchors : ∀ e : Edge G, (∃ v, atVertex v e ∧ v ∈ r.val) →
    load P f e = load P (Branch600.initial P r) e

private theorem point_root_zero : arity P r r = 0 := by simp [arity,lows,below,root_height]

/-- Splice the ordinary upward strands into one binary potential. The
record of every modified pair identifies its actual strand and width band. -/
theorem upward_repair {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    (exits : ∀ q, 2 ≤ arity P r q → ∃ b p w, Lands P r q b (.integer p w)) :
    ∃ f, UpRepair P r f := by
  classical
  let S := ↥(saddles P r)
  obtain ⟨m,inj,route⟩ := upward_matching P r part ac bc cc qa qb qc ra sq exits
  choose b w hit using route
  choose f rep hist using fun s : S => (hit s).localized_record P r
  let O (s : S) := visited P r s.val (b s) (m s)
  let F := Branch600.combine P r f
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have endData (s : S) := (hit s).integer_data P r c proper
  have col {s : S} {g} (og : O s g) : c g = c r := by
    rcases og with h|⟨v,tr⟩
    · exact h ▸ (endData s).2.2
    · exact tr.color P r c proper
  have unique {s t : S} {g} (hs : O s g) (ht : O t g) : s = t := by
    rcases hs with hs|⟨v,tr⟩ <;> rcases ht with ht|⟨v',tr'⟩
    · exact inj (hs.symm.trans ht)
    · exact False.elim ((tr'.occupied P r) (hs ▸ (endData s).2.1))
    · exact False.elim ((tr.occupied P r) (ht ▸ (endData t).2.1))
    · exact Subtype.ext (tr.high_unique P r tr')
  have disjoint {e : Edge G} {s t : S} (ds : load P (f s) e ≠ load P (Branch600.initial P r) e)
      (dt : load P (f t) e ≠ load P (Branch600.initial P r) e) : s = t := by
    obtain ⟨g,ge,og⟩ := (rep s).edge e ds
    obtain ⟨h,he,oh⟩ := (rep t).edge e dt
    have gh := around_distinct G c proper (side_contains ge).1 (side_contains he).1 ((col og).trans (col oh).symm)
    exact unique og (gh ▸ oh)
  have bin : Binary P F := by
    intro e
    rw [show load P F e = _ from Branch600.combine_load P r f e]
    by_cases ex : ∃ s : S, load P (f s) e ≠ load P (Branch600.initial P r) e
    · obtain ⟨s,ds⟩ := ex
      rw [Finset.sum_eq_single s]
      · simpa using (rep s).binary e
      · intro t _ ne
        exact sub_eq_zero.mpr (Classical.byContradiction (fun d => ne (disjoint d ds)))
      · simp
    · push_neg at ex
      simp [ex,initial_binary P r e]
  have cost : (supp P F).card = (supp P (Branch600.initial P r)).card := by
    have sum := congrArg (fun z : Edge G → ℚ => ∑ e, z e) (funext (combine_load P r f))
    dsimp only at sum
    rw [Finset.sum_add_distrib,Finset.sum_comm] at sum
    have zero (s : S) : (∑ e, (load P (f s) e - load P (Branch600.initial P r) e)) = 0 := by
      rw [Finset.sum_sub_distrib,Branch222.mass_eq_card P (rep s).binary,Branch222.mass_eq_card P (initial_binary P r)]
      change ((supp P (f s)).card : ℚ) - _ = 0
      rw [(rep s).size]; exact sub_self _
    simp only [zero,Finset.sum_const_zero,add_zero] at sum
    rw [Branch222.mass_eq_card P bin,Branch222.mass_eq_card P (initial_binary P r)] at sum
    exact_mod_cast sum
  let holes := Finset.univ.filter (fun g : Face G => arity P r g = 0)
  let range := Finset.univ.image m
  have hcard : holes.card = (saddles P r).card + 1 := by
    have profile := Branch222.support_balance P r sq
    have budget := (exact_point_profile P r part ac bc cc qa qb qc ra sq).2.2.2
    have size := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
    have noRoot : holes.erase r = Finset.univ.filter (fun q : Face G => q ≠ r ∧ arity P r q = 0) := by
      ext g; simp only [holes,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    have rootIn : r ∈ holes := Finset.mem_filter.mpr ⟨by simp,point_root_zero P r⟩
    have sid : saddles P r = Finset.univ.filter (fun q : Face G => arity P r q = 2) := by
      ext q; simp only [saddles,Finset.mem_filter,Finset.mem_univ,true_and]; have := arity_le_two P r sq q; omega
    rw [←sid,←noRoot,Finset.card_erase_of_mem rootIn] at profile
    have := Finset.card_pos.mpr ⟨r,rootIn⟩
    omega
  have rsize : range.card = (saddles P r).card := by
    simp only [range,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
  have rootNot : r ∉ range := by
    rintro mem
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp mem
    exact (endData s).1 hs
  have sub : insert r range ⊆ holes := by
    intro g hg
    apply Finset.mem_filter.mpr
    refine ⟨by simp,?_⟩
    rcases Finset.mem_insert.mp hg with rfl|hm
    · exact point_root_zero P _
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hm
      exact (endData s).2.1
  have full : insert r range = holes := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_insert_of_not_mem rootNot,hcard,rsize]
  refine ⟨F,bin,cost,?_,?_,?_⟩
  · intro g
    have occ := Branch600.combine_occ P r f g
    have transfer (s : S) : occupancyQ P (f s) g - occupancyQ P (Branch600.initial P r) g =
        (if g = m s then 1 else 0) - (if g = s.val then 1 else 0) := by rw [(rep s).occ,initial_occ]; ring
    simp_rw [transfer] at occ
    rw [Finset.sum_sub_distrib,initial_occ] at occ
    have count {α : Type} [Fintype α] (l : α → Face G) (inj : Function.Injective l) :
        (∑ t, (if g = l t then (1 : ℚ) else 0)) = if g ∈ Finset.univ.image l then 1 else 0 := by
      by_cases ex : ∃ t, l t = g
      · obtain ⟨t,rfl⟩ := ex
        simp [inj.eq_iff,Finset.mem_image_of_mem]
      · push_neg at ex
        simp [Finset.mem_image,ex,fun t => Ne.symm (ex t)]
    rw [count m inj,count (fun s : S => s.val) Subtype.val_injective] at occ
    have sr : Finset.univ.image (fun s : S => s.val) = saddles P r := by
      ext q; simp only [Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨fun ⟨t,e⟩ => e ▸ t.property,fun h => ⟨⟨q,h⟩,rfl⟩⟩
    rw [sr] at occ
    change occupancyQ P F g = arity P r g + ((if g ∈ range then 1 else 0) - (if g ∈ saddles P r then 1 else 0)) at occ
    rw [occ]
    have cap := arity_le_two P r sq g
    have hS : g ∈ saddles P r ↔ 2 ≤ arity P r g := by simp only [saddles,Finset.mem_filter,Finset.mem_univ,true_and]
    have hZ : g ∈ holes ↔ arity P r g = 0 := by simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : g ∈ range
    · have z := hZ.mp (sub (Finset.mem_insert_of_mem h))
      have gr : g ≠ r := fun e => rootNot (e ▸ h)
      simp [h,hS,z,gr]
    · by_cases g0 : arity P r g = 0
      · have gr : g = r := (Finset.mem_insert.mp (full.symm ▸ hZ.mpr g0)).resolve_right h
        subst g
        simp [h,hS,point_root_zero P r]
      · have gr : g ≠ r := fun e => g0 (e ▸ point_root_zero P r)
        rcases (show arity P r g = 1 ∨ arity P r g = 2 by omega) with a|a <;> norm_num [h,hS,a,gr]
  · refine ⟨b,?_⟩
    have agrees {s : S} {x} (different : f s x ≠ Branch600.initial P r x) : F x = f s x := by
      obtain ⟨_,g,xg,og⟩ := (rep s).shift x different
      unfold F Branch600.combine
      rw [Finset.sum_eq_single s]
      · ring
      · intro t _ ts
        apply sub_eq_zero.mpr
        apply Classical.byContradiction
        intro d
        obtain ⟨_,h,xh,oh⟩ := (rep t).shift x d
        have hg := around_distinct G c proper xh xg ((col oh).trans (col og).symm)
        exact ts (unique oh (hg ▸ og))
      · simp
    intro x dx
    have any : ∃ s : S, f s x ≠ Branch600.initial P r x := by
      apply Classical.byContradiction
      intro missing
      have same (s : S) : f s x = Branch600.initial P r x :=
        Classical.byContradiction (fun d => missing ⟨s,d⟩)
      exact dx (by simp [F,Branch600.combine,same])
    obtain ⟨s,ds⟩ := any
    obtain ⟨q,t,B,W,tr,mv,h,fb,fw⟩ := hist s x ds
    exact ⟨s,q,t,B,W,tr,mv,h,(agrees (s := s) (x := B) (by linarith)).trans fb,
      (agrees (s := s) (x := W) (by linarith)).trans fw⟩
  · intro e he
    obtain ⟨x,xe,mem⟩ := he
    rw [show load P F e = _ from Branch600.combine_load P r f e]
    suffices ∀ s : S, load P (f s) e = load P (Branch600.initial P r) e by simp [this]
    intro s
    apply Classical.byContradiction
    intro ne
    obtain ⟨g,ge,og⟩ := (rep s).edge e ne
    have xg : x ∈ g.val := by rcases xe with h|h <;> exact h ▸ (by first | exact (side_contains ge).1 | exact (side_contains ge).2)
    have c0 := col og
    have gr := around_distinct G c proper xg mem c0
    rcases og with h|⟨b,tr⟩
    · exact (endData s).1 (h.symm.trans gr)
    · exact (tr.not_root P r) gr

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.upward_repair
