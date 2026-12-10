import HeZhangSphere.Branch600Local

namespace HeZhang.FacialMap.Sphere.Branch600
open Site Fold
variable {n : Nat} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem root_zero : arity P r r = 0 := by simp [arity,lows,below,root_height]

theorem Track.not_root {q u t v} (tr : Track P r q u t v) : t ≠ r := by
  cases tr with
  | start s _ => intro h; rw [h,root_zero] at s; omega
  | step _ a _ => intro h; have j := a.rise; rw [h,root_height] at j; omega

theorem Track.occupied {q u t v} (tr : Track P r q u t v) : arity P r t ≠ 0 := by
  intro z
  have h := tr.wedge P r
  exact Nat.lt_asymm h.high (zero_arity_centers P r (tr.not_root P r) z _ h.onFace)

theorem Lands.integer_data {q u p w} (land : Lands P r q u (.integer p w))
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) :
    p ≠ r ∧ arity P r p = 0 ∧ c p = c r := by
  cases land with
  | integer track a peak =>
    refine ⟨?_,peak,(a.same_color P r c proper).symm.trans (track.color P r c proper)⟩
    intro h
    have j := a.rise; rw [h,root_height] at j; omega

variable {ι : Type} [Fintype ι]

noncomputable def combine (f : ι → Fin n → ℚ) (x : Fin n) : ℚ :=
  initial P r x + ∑ i, (f i x - initial P r x)

theorem combine_load (f : ι → Fin n → ℚ) (e : Edge G) :
    load P (combine P r f) e = load P (initial P r) e +
      ∑ i, (load P (f i) e - load P (initial P r) e) := by
  cases c : P.part (src G e) <;>
    simp [load,combine,c,Finset.sum_sub_distrib] <;> ring

private theorem occ_add (f g : Fin n → ℚ) (F : Face G) :
    occupancyQ P (fun x => f x + g x) F = occupancyQ P f F + occupancyQ P g F := by
  unfold occupancyQ
  have point (x : Fin n) : signedValue P (fun x => f x+g x) x = signedValue P f x + signedValue P g x := by
    cases c : P.part x <;> simp [signedValue,c,add_comm]
  rw [show signedValue P (fun x => f x+g x) = (fun x => signedValue P f x + signedValue P g x) from funext point]
  exact List.sum_map_add

private theorem occ_sub (f g : Fin n → ℚ) (F : Face G) :
    occupancyQ P (fun x => f x - g x) F = occupancyQ P f F - occupancyQ P g F := by
  have h := occ_add P (fun x => f x-g x) g F
  simp at h
  linarith

theorem combine_occ (f : ι → Fin n → ℚ) (g : Face G) :
    occupancyQ P (combine P r f) g = occupancyQ P (initial P r) g +
      ∑ i, (occupancyQ P (f i) g - occupancyQ P (initial P r) g) := by
  classical
  have sum (s : Finset ι) : occupancyQ P (fun x => ∑ i ∈ s, (f i x-initial P r x)) g =
      ∑ i ∈ s, (occupancyQ P (f i) g - occupancyQ P (initial P r) g) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,occupancyQ]
      rw [show signedValue P (fun _ => 0) = (fun _ => 0) by funext x; simp [signedValue]]
      simp
    | insert i s is ih =>
      simp only [Finset.sum_insert is,occ_add,occ_sub,ih]
  unfold combine
  rw [occ_add,sum]

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 6) (qb : squares B = 0) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)

structure LayerRepair (f : Fin n → ℚ) (p : Face G) : Prop where
  peak : p ≠ r ∧ arity P r p = 0
  binary : Binary P f
  size : (supp P f).card = (supp P (initial P r)).card
  regular : ∀ g, occupancyQ P f g = if g = r ∨ g = p then 0 else 1
  history : ∃ origin : ↥(saddles P r) → Fin n, ∀ x, f x ≠ initial P r x →
    ∃ (s : ↥(saddles P r)) (q t : Face G) (b w : Fin n),
      Track P r s.val (origin s) q b ∧ Inward P r q t b w ∧ (x = b ∨ x = w) ∧
      f b = initial P r b - 1 ∧ f w = initial P r w - 1
  anchors : ∀ e : Edge G, (∃ v, atVertex v e ∧ (v ∈ r.val ∨ v ∈ p.val)) →
    load P f e = load P (initial P r) e

private theorem class_zero_iff (f : Face G) : classColor A B f = 0 ↔ f.val ∈ A := by
  unfold classColor
  split_ifs <;> simp_all [show (2 : ZMod 3) ≠ 0 by decide]

include part ac bc cc qa qb qc ra sq in
theorem repaired_layers : ∃ p : Face G, p.val ∈ A ∧ ∃ f : Fin n → ℚ, LayerRepair P r f p := by
  classical
  let S := ↥(saddles P r)
  obtain ⟨m,inj,route⟩ := saddle_peak_matching P r part ac bc cc qa qb qc ra sq
  choose b w hit using route
  choose f rep hist using fun s : S => (hit s).localized_record P r
  let O (s : S) := visited P r s.val (b s) (m s)
  let F := combine P r f
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have endData (s : S) := (hit s).integer_data P r c proper
  have colR : c r = 0 := by simp [c,classColor,ra]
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
  have disjoint {e : Edge G} {s t : S} (ds : load P (f s) e ≠ load P (initial P r) e)
      (dt : load P (f t) e ≠ load P (initial P r) e) : s = t := by
    obtain ⟨g,ge,og⟩ := (rep s).edge e ds
    obtain ⟨h,he,oh⟩ := (rep t).edge e dt
    have gh := around_distinct G c proper (side_contains ge).1 (side_contains he).1 ((col og).trans (col oh).symm)
    exact unique og (gh ▸ oh)
  have bin : Binary P F := by
    intro e
    rw [show load P F e = _ from combine_load P r f e]
    by_cases ex : ∃ s : S, load P (f s) e ≠ load P (initial P r) e
    · obtain ⟨s,ds⟩ := ex
      rw [Finset.sum_eq_single s]
      · simpa using (rep s).binary e
      · intro t _ ne
        exact sub_eq_zero.mpr (Classical.byContradiction (fun d => ne (disjoint d ds)))
      · simp
    · push_neg at ex
      simp [ex,initial_binary P r e]
  have cost : (supp P F).card = (supp P (initial P r)).card := by
    have sum := congrArg (fun z : Edge G → ℚ => ∑ e, z e) (funext (combine_load P r f))
    dsimp only at sum
    rw [Finset.sum_add_distrib,Finset.sum_comm] at sum
    have zero (s : S) : (∑ e, (load P (f s) e - load P (initial P r) e)) = 0 := by
      rw [Finset.sum_sub_distrib,Branch222.mass_eq_card P (rep s).binary,Branch222.mass_eq_card P (initial_binary P r)]
      change ((supp P (f s)).card : ℚ) - _ = 0
      rw [(rep s).size]; exact sub_self _
    simp only [zero,Finset.sum_const_zero,add_zero] at sum
    rw [Branch222.mass_eq_card P bin,Branch222.mass_eq_card P (initial_binary P r)] at sum
    exact_mod_cast sum
  let holes := Finset.univ.filter (fun g : Face G => arity P r g = 0)
  let range := Finset.univ.image m
  have hcard : holes.card = (saddles P r).card + 2 := by
    have profile := Branch222.support_balance P r sq
    have budget := (peak_quota P r part ac bc cc qa qb qc ra sq).2.2.2
    have cap := quota_geometry part ac bc cc qa qb qc
    have noRoot : holes.erase r = Finset.univ.filter (fun q : Face G => q ≠ r ∧ arity P r q = 0) := by
      ext g; simp only [holes,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
    have rootIn : r ∈ holes := Finset.mem_filter.mpr ⟨by simp,root_zero P r⟩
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
    · exact root_zero P _
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hm
      exact (endData s).2.1
  have one : (holes \ insert r range).card = 1 := by
    rw [Finset.card_sdiff sub,Finset.card_insert_of_not_mem rootNot,hcard,rsize]
    omega
  obtain ⟨p,only⟩ := Finset.card_eq_one.mp one
  have pm : p ∈ holes \ insert r range := by rw [only]; simp
  obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp pm
  have pr : p ≠ r := fun h => hout (Finset.mem_insert.mpr (Or.inl h))
  have zp := (Finset.mem_filter.mp hp).2
  have unused : p ∉ range := fun h => hout (Finset.mem_insert.mpr (Or.inr h))
  have inA : p.val ∈ A := by
    have hz := peak_quota P r part ac bc cc qa qb qc ra sq
    have no {X : List (List (Fin n))} (h : slots P r 0 X = 0) : p.val ∉ X := by
      intro m
      have val : faceArity P r p.val = 0 := by simp [faceArity,List.mem_toFinset.mp p.property,zp]
      have hv := List.countP_eq_zero.mp h _ m
      simp [val] at hv
    have mem := part.mem_iff.mpr (List.mem_toFinset.mp p.property)
    simpa [no hz.1,no hz.2.1] using mem
  refine ⟨p,inA,F,⟨pr,zp⟩,bin,cost,?_,?_,?_⟩
  · intro g
    have occ := combine_occ P r f g
    have transfer (s : S) : occupancyQ P (f s) g - occupancyQ P (initial P r) g =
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
    have eq : (g ∈ holes ∧ g ≠ r ∧ g ∉ range) ↔ g = p := by
      have := Finset.ext_iff.mp only g
      simpa only [Finset.mem_sdiff,Finset.mem_insert,not_or,Finset.mem_singleton] using this
    by_cases h : g ∈ range
    · have z := hZ.mp (sub (Finset.mem_insert_of_mem h))
      have gr : g ≠ r := fun e => rootNot (e ▸ h)
      have gp : g ≠ p := fun e => unused (e ▸ h)
      simp [h,hS,z,gr,gp]
    · by_cases g0 : arity P r g = 0
      · have either : g = r ∨ g = p := by by_cases gr : g = r; exact Or.inl gr; exact Or.inr (eq.mp ⟨hZ.mpr g0,gr,h⟩)
        simp [h,hS,g0,either]
      · have gr : g ≠ r := fun e => g0 (e ▸ root_zero P r)
        have gp : g ≠ p := fun e => g0 (e ▸ zp)
        rcases (show arity P r g = 1 ∨ arity P r g = 2 by omega) with a|a <;> norm_num [h,hS,a,gr,gp]
  · refine ⟨b,?_⟩
    have agrees {s : S} {x} (different : f s x ≠ initial P r x) : F x = f s x := by
      obtain ⟨_,g,xg,og⟩ := (rep s).shift x different
      unfold F combine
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
    have any : ∃ s : S, f s x ≠ initial P r x := by
      by_contra! same
      exact dx (by simp [F,combine,same])
    obtain ⟨s,ds⟩ := any
    obtain ⟨q,t,B,W,tr,mv,h,fb,fw⟩ := hist s x ds
    exact ⟨s,q,t,B,W,tr,mv,h,(agrees (s := s) (x := B) (by linarith)).trans fb,
      (agrees (s := s) (x := W) (by linarith)).trans fw⟩
  · intro e he
    obtain ⟨x,xe,mem⟩ := he
    rw [show load P F e = _ from combine_load P r f e]
    suffices ∀ s : S, load P (f s) e = load P (initial P r) e by simp [this]
    intro s
    apply Classical.byContradiction
    intro ne
    obtain ⟨g,ge,og⟩ := (rep s).edge e ne
    have xg : x ∈ g.val := by rcases xe with h|h <;> exact h ▸ (by first | exact (side_contains ge).1 | exact (side_contains ge).2)
    have c0 := col og
    rcases mem with xr|xp
    · have gr := around_distinct G c proper xg xr c0
      rcases og with h|⟨b,tr⟩
      · exact (endData s).1 (h.symm.trans gr)
      · exact (tr.not_root P r) gr
    · have gp := around_distinct G c proper xg xp (c0.trans (colR.trans ((class_zero_iff (A := A) (B := B) p).mpr inA).symm))
      rcases og with h|⟨b,tr⟩
      · exact unused (Finset.mem_image.mpr ⟨s,by simp,h.symm.trans gp⟩)
      · exact (tr.occupied P r) (gp ▸ zp)

end HeZhang.FacialMap.Sphere.Branch600
#print axioms HeZhang.FacialMap.Sphere.Branch600.repaired_layers
