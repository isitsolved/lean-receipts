import HeZhangSphere.Branch411Join
import HeZhangSphere.Branch411Construction

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- With a second integer saddle, at least one upper wedge of the first
lands at an integer peak. Its two possible fractional tips cannot fit. -/
theorem integer_exit {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t) :
    ∃ b p w, Lands P r q b (.integer p w) := by
  classical
  have mem {i : Face G} (s : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,s⟩
  have sub : ({q,t} : Finset _) ⊆ saddles P r := by
    intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> apply mem <;> assumption
  have two := Finset.card_le_card sub
  rw [Finset.card_pair qt] at two
  have cap := joint_peak_quota P r part ac bc cc qa qb qc ra sq
  rcases saddle_wedges P r qs with ⟨b,u,bu,hb,hu⟩|⟨b,u,bu,lb,lu⟩
  · obtain ⟨e,a⟩ := Track.lands P r (Track.start qs hb)
    obtain ⟨f,d⟩ := Track.lands P r (Track.start qs hu)
    cases e with
    | integer p w => exact ⟨b,p,w,a⟩
    | fractional w =>
      cases f with
      | integer p v => exact ⟨u,p,v,d⟩
      | fractional v =>
        have wv : w ≠ v := by rintro rfl; exact bu (a.unique_origin P r d).2
        have member {i z} (x : Lands P r q i (.fractional z)) : z ∈ fractionalPeaks P r :=
          Finset.mem_filter.mpr ⟨by simp,x.peak P r⟩
        have sub' : ({w,v} : Finset _) ⊆ fractionalPeaks P r := by
          intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact member a
          · exact member d
        have more := Finset.card_le_card sub'
        rw [Finset.card_pair wv] at more
        omega
  · exact False.elim (qt (Site.corner.inj (double_wedge_exhausts P r sq qs lb lu bu (t := corner t) ts)).symm)

/-- Each distinct pair can be spliced including ties of the two heights.
The repaired binary load is exactly one at every face except one A peak. -/
theorem ordered_pair {q t : Face G} (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) (qt : q ≠ t)
    (order : height P r (corner q) ≤ height P r (corner t)) :
    ∃ (F : Fin n → ℚ) (hole : Face G), Binary P F ∧ (support P F).card + 2 = 2*A.length+B.length ∧
      hole.val ∈ A ∧ hole ≠ r ∧ arity P r hole = 0 ∧ (∀ g, occupancyQ P F g = if g = hole then 0 else 1) ∧
      (∀ x, ∃ m : ℕ, F x = (m : ℚ)) ∧ ∀ x ∈ hole.val, ∀ e : Edge G, atVertex x e → load P F e = load P (initial P r) e := by
  classical
  obtain ⟨b,p,w,land⟩ := integer_exit P r part ac bc cc qa qb qc ra sq ts qs qt.symm
  obtain ⟨z,wz⟩ := saddle_has_wedge P r qs
  obtain ⟨k,f,_,_,_,_,rep,_,_⟩ := saddle_wedge_repair P r qs wz
  obtain ⟨F,bin,cost,occ,integral,star⟩ := join_landing P r rep land qs ts qt order
  obtain ⟨pr,p0,_⟩ := land.integer_data P r _ (classColor_proper part ac bc cc)
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have prof := exact_point_profile P r part ac bc cc qa qb qc ra sq
  have size := (quota_lengths G A B C part ac bc cc qa qb qc).2.2
  have reg {g : Face G} (gq : g ≠ q) (gt : g ≠ t) : arity P r g ≤ 1 := by
    by_contra! h
    have mem {i : Face G} (h : 2 ≤ arity P r i) : i ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,h⟩
    have sub : ({g,q,t} : Finset _) ⊆ saddles P r := by
      intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> apply mem <;> assumption
    have enough := Finset.card_le_card sub
    simp [gq,gt,qt] at enough
    have maxS := Branch330.saddle_counts P r sq
    change (saddles P r).card + _ ≤ 2 at maxS
    omega
  have qr : q ≠ r := by rintro rfl; omega
  have tr : t ≠ r := by rintro rfl; omega
  have qp : q ≠ p := by rintro rfl; omega
  have tp : t ≠ p := by rintro rfl; omega
  have q2 : arity P r q = 2 := le_antisymm (arity_le_two P r sq q) qs
  have t2 : arity P r t = 2 := le_antisymm (arity_le_two P r sq t) ts
  have cap (g : Face G) : occupancyQ P F g = 0 ∨ occupancyQ P F g = 1 := by
    rw [occ]
    by_cases gq : g = q
    · subst g; norm_num [qr,qp,qt,q2]
    by_cases gt : g = t
    · subst g; norm_num [tr,tp,gq,t2]
    by_cases gp : g = p
    · subst g; norm_num [pr,gq,gt,p0]
    by_cases gr : g = r
    · subst g; norm_num [gp,gq,gt,r0]
    have regular := reg gq gt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp regular with h|h <;> simp [gr,gp,gq,gt,h]
  have count : Fintype.card (Face G) = G.faces.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
  have total : (∑ g : Face G, occupancyQ P F g) + 1 = Fintype.card (Face G) := by
    simp_rw [occ]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have initialSum := Branch222.support_card_eq_sum P r
    have mass : (∑ g : Face G, arity P r g) + 1 = Fintype.card (Face G) := by omega
    have cast : (∑ g : Face G, (arity P r g : ℚ)) + 1 = Fintype.card (Face G) := by exact_mod_cast mass
    linarith
  let H := Finset.univ.filter (fun g : Face G => occupancyQ P F g = 0)
  have cardH : (H.card : ℚ) = ∑ g : Face G, (1 - occupancyQ P F g) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro g _
    rcases cap g with h|h <;> simp [h]
  rw [Finset.sum_sub_distrib] at cardH
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cardH
  have singleton : H.card = 1 := by exact_mod_cast (show (H.card : ℚ) = 1 by linarith)
  obtain ⟨hole,eh⟩ := Finset.card_eq_one.mp singleton
  have memHole : hole ∈ H := by rw [eh]; simp
  have zero := (Finset.mem_filter.mp memHole).2
  have hr : hole ≠ r := by rintro rfl; simp [occ,r0,pr.symm,qr.symm,tr.symm] at zero
  have hp : hole ≠ p := by rintro rfl; simp [occ,p0,pr,qp.symm,tp.symm] at zero
  have hq : hole ≠ q := by rintro rfl; norm_num [occ,q2,qr,qp,qt] at zero
  have ht : hole ≠ t := by rintro rfl; norm_num [occ,t2,tr,tp,qt.symm] at zero
  have h0 : arity P r hole = 0 := by simpa [occ,hr,hp,hq,ht] using zero
  have member {X : List (List (Fin n))} (hx : hole.val ∈ X) : 0 < slots P r 0 X :=
    List.countP_pos_iff.mpr ⟨hole.val,hx,by simp [faceArity,List.mem_toFinset.mp hole.property,h0]⟩
  have ha : hole.val ∈ A := by
    rcases List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp hole.property)) with ab|c
    · rcases List.mem_append.mp ab with a|b
      · exact a
      · have := member b; omega
    · have := member c; omega
  have sizeF : (support P F).card = (Finset.univ.filter (selected P r)).card :=
    cost.trans (congrArg Finset.card (Branch222.initial_support P r))
  refine ⟨F,hole,bin,by omega,ha,hr,h0,?_,integral,star (classColor A B) (classColor_proper part ac bc cc) hole hr hp (by simp [classColor,ha,ra]) h0⟩
  intro g
  by_cases gh : g = hole
  · simpa [gh] using zero
  · rw [if_neg gh]
    exact (cap g).resolve_left (fun z => gh (Finset.mem_singleton.mp (eh ▸ (Finset.mem_filter.mpr ⟨by simp,z⟩ : g ∈ H))))

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.integer_exit
#print axioms HeZhang.FacialMap.Sphere.Branch411.ordered_pair
