import HeZhangSphere.Branch222IntegerBudget
import HeZhangSphere.Branch222DoubleCut
import HeZhangSphere.Branch222DownwardCap
import HeZhangSphere.Branch411Four
import HeZhangSphere.Branch411Perimeter

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem terminal_step {p q t : Face G} {u z b} (fan : Fan P r p u)
    (arrival : Arrival P r p u q z) (step : Follows P r p u t b) : q = t := by
  obtain ⟨w,wt,uw,wp,ut,_⟩ := step.witness
  obtain rfl := next_white_unique fan.2.1 arrival.across uw arrival.leftOld wp
  obtain ⟨s,g,sg,us,zs,ug,zg⟩ := edge_faces arrival.across
  rcases triangle_faces arrival.wedge.1 zs zg (fun e => arrival.leftNew (e ▸ us))
      (fun e => arrival.leftNew (e ▸ ug)) sg wt with e|e|e
  · exact e.symm
  · exact False.elim (ut (e ▸ us))
  · exact False.elim (ut (e ▸ ug))

private theorem arm_cannot_pass {base q z} (stop : ArmEnds P r base q z)
    {k g b} (a : Arm P r base k g b) : height P r (corner g) < height P r (corner q) := by
  obtain ⟨j,p,u,previous,arrival,dead⟩ := stop
  have prior := arm_height P r previous
  have rise := arrival.unitRise
  have limit : k ≤ j := by
    induction a with
    | start => omega
    | @step h t v l w arm step fan ih =>
      by_contra! gt
      obtain rfl : h = j := by omega
      obtain ⟨rfl,rfl⟩ := arm.deterministic P r previous
      have eq := terminal_step P r (arm.fan P r) arrival step
      exact dead w (eq ▸ fan)
  have ht := arm_height P r a
  omega

/-- A balanced unmodified cut needs two distinct live source rays as
soon as its nonroot side contains any pure vertex. -/
theorem no_pure_after_stop {base0 t z} (stop : ArmEnds P r base0 t z) (baseMem : base0 ∈ r.val)
    (baseBlack : P.part base0 = false) {s : Face G → Bool} {k : ℕ} (sq : r.val.length = 4)
    (late : height P r (corner t) ≤ 6*k) (cut : BoundaryAt s (level P r) k)
    (zero : charge P s (!s r) = 0) {v : Fin n} (pure : Strict s (!s r) v) : False := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have arm (d : ↥W) : ∃ b q, Arm P r b k q d.val.val.2 ∧ d.val.val.1 ∉ q.val := by
    obtain ⟨m,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    exact Branch411.white_gate_arm P r cut (G.symmetric _ _ (adjacent G d.val)) white (of_decide_eq_true i)
      (fun z => by have yes : S d.val.val.2 = true := decide_eq_true z; simp [yes] at o)
  let base (d : ↥W) := (arm d).choose
  have root (d : ↥W) : base d ∈ r.val ∧ P.part (base d) = false := by
    obtain ⟨q,a,_⟩ := (arm d).choose_spec
    exact ⟨(a.base_fan P r).2.1,(a.base_fan P r).1⟩
  have inj : Function.Injective base := by
    intro i j eq
    obtain ⟨q,ai,ni⟩ := (arm i).choose_spec
    obtain ⟨t,aj,nj⟩ := (arm j).choose_spec
    change Arm P r (base i) _ _ _ at ai
    change Arm P r (base j) _ _ _ at aj
    obtain ⟨rfl,tips⟩ := ai.deterministic P r (eq.symm ▸ aj)
    have white := next_white_unique (ai.fan P r).2.1 (G.symmetric _ _ (adjacent G i.val))
      (tips.symm ▸ G.symmetric _ _ (adjacent G j.val)) ni nj
    exact Subtype.ext (Subtype.ext (Prod.ext white tips))
  let B := (r.val.filter (fun v => !P.part v)).toFinset
  have sub : Finset.univ.image base ⊆ B.erase base0 := by
    intro b hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q,ar,_⟩ := (arm d).choose_spec
    change Arm P r (base d) _ _ _ at ar
    have ne : base d ≠ base0 := by
      intro eq
      have below := arm_cannot_pass P r stop (eq ▸ ar)
      rw [arm_height P r ar] at below
      omega
    simp [B,ne,(root d).1,(root d).2]
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have sz : B.card = 2 := by
    rw [show B.card = (r.val.filter (fun v => !P.part v)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,Finset.card_erase_of_mem (show base0 ∈ B by simp [B,baseMem,baseBlack]),sz] at cap
  have mass := three_times_mass P S
  have z : (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) := by
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases m : Strict s (!s r) v <;> cases b : P.part v <;> simp [S,pureShore,spin,m,b]
  rw [z,zero,neg_zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have per (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases b : P.part d.val.1 <;> simp [spin,b]
  simp_rw [per] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  obtain ⟨x,xr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
  have no : ¬Strict s (!s r) x := by
    intro h; have eq := h r xr; cases b : s r <;> simp [b] at eq
  have lb := at_least_three_crossings (G := G) S (show ∃ a, S a = true from ⟨v,decide_eq_true pure⟩)
    (show ∃ a, S a = false from ⟨x,decide_eq_false no⟩)
  change 3 ≤ D.card at lb
  omega

/-- Strictly above the terminal face, every missed positive level of a
downward repair would also be an unmodified level of the point source. -/
theorem no_upper_repair {k t f} (rep : Branch411.Repaired P r k t f) (sd : 2 ≤ arity P r t)
    (sq : r.val.length = 4) (unit : ∀ g : Face G, occupancyQ P f g = 1)
    {s : Face G → Bool} {j : ℕ} (opposite : ∃ g, s g = !s r)
    (high : height P r (corner t) < 6*(j+1)) (cut : Branch411.MissedLevel (G := G) f j s)
    (zero : charge P s (!s r) = 0) : False := by
  classical
  obtain ⟨w,low⟩ := saddle_has_wedge P r sd
  obtain ⟨base,baseMem,baseBlack,stop⟩ := saddle_wedge_on_terminal_arm P r sd low
  have hm := height_mod P r (corner t)
  simp only [phase] at hm
  have unmodified {v} (h : f v = (j : ℚ)+1) : level P r v = j+1 := by
    have rem := rep.range P r v
    have choose : level P r v = j+1 ∨ level P r v = j := by
      rcases rem with a|a
      · left; change f v = (level P r v : ℚ) at a
        exact_mod_cast (a.symm.trans h)
      · right; change f v = (level P r v : ℚ)+1 at a
        exact_mod_cast (show (level P r v : ℚ) = j by linarith)
    have eq := (rep.invariants P r).2.1 v (by omega)
    change f v = (level P r v : ℚ) at eq
    exact_mod_cast (eq.symm.trans h)
  have old : BoundaryAt s (level P r) (j+1) := fun e diff =>
    ⟨unmodified (cut e diff).1,unmodified (cut e diff).2⟩
  obtain ⟨g,side⟩ := opposite
  obtain ⟨v,_,inHigh⟩ := (unit_high_faces P r rep unit cut g).mp side
  exact no_pure_after_stop P r stop baseMem baseBlack sq high.le old zero (of_decide_eq_true inHigh).2

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

/-- For one integer saddle all remaining balanced bonds have positive
threshold at or below the saddle. Their corrected and original high
perimeters agree, and both are exactly six or nine. -/
theorem one_integer_cut (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G} (sd : 2 ≤ arity P r t)
    (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool), Branch411.Repaired P r k t f ∧
        Branch411.MissedLevel (G := G) f j s ∧ 6*(j+1) ≤ height P r (corner t) ∧
        (∀ g, occupancyQ P f g = 1) ∧ (∃ g, s g = !s r) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ b, charge P s b = 0) ∧
        (boundaryLength (G := G) (highShore P r s (j+1)) = 6 ∨ boundaryLength (G := G) (highShore P r s (j+1)) = 9) ∧
        boundaryLength (G := G) (Branch411.repairedHigh r f s (j+1)) = boundaryLength (G := G) (highShore P r s (j+1)) := by
  classical
  obtain ⟨k,f,rep,bin,cost,unit⟩ := one_integer_construction P r part ac bc cc qa qb qc ra sq sd unique
  by_cases done : forcing G (primalEdges G (support P f))
  · let U := support P f
    refine Or.inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [primalEdges,U] using cost,?_,done⟩
    intro e he; obtain ⟨v,_,rfl⟩ := List.mem_map.mp he; exact ⟨v.property,adjacent G v.val⟩
  obtain ⟨_,s,H,yes,no,_,_,bd,zero,_,tally⟩ := unit_missed_bond P part ac bc cc bin unit done
  obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! flat
    obtain ⟨g,sg⟩ := yes; obtain ⟨u,su⟩ := no
    have h := dual_connected G s flat g u; simp [sg,su] at h
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, H = (h : ℚ) := by
    have src := (bd e diff).1
    rcases rep.range P r (Sphere.src G e) with z|z
    · exact ⟨_,src.symm.trans z⟩
    · exact ⟨level P r (Sphere.src G e)+1,by rw [←src,z]; simp [Branch411.initial]⟩
  cases h with
  | zero =>
    have kp : k ≠ 0 := by rintro rfl; cases rep with | root => simp [arity,lows,below,root_height] at sd
    exact False.elim (rep.no_zero_cut P r (by omega) sq s yes no (by simpa using bd))
  | succ j =>
    have cut : Branch411.MissedLevel (G := G) f j s := by simpa [Branch411.MissedLevel] using bd
    have opp : ∃ g, s g = !s r := by cases b : s r <;> simp only [Bool.not_true,Bool.not_false] <;> assumption
    obtain ⟨big,small,lb⟩ := high_shores P r sq yes no (zero _) (unit_high_faces P r rep unit cut)
    let R := Branch411.repairedHigh r f s (j+1)
    by_cases three : boundaryLength (G := G) R = 3
    · exact Or.inl (nontrivial_three_cut part ac bc cc qa qb qc R three big small)
    have high := le_of_not_gt (fun lt => no_upper_repair P r rep sd sq unit opp lt cut (zero _))
    obtain ⟨agree,div⟩ := rep.perimeter P r s (j+1) bd
    have ub := rep.width_nine P r j s sq cut (zero _)
    change boundaryLength (G := G) (Branch411.repairedHigh r f s (j+1)) ≠ 3 at three
    exact Or.inr ⟨j,k,f,s,rep,cut,high,unit,opp,(tally _).1,zero,by omega,agree⟩

/-- For isolated squares, the only surviving matched-bond obstruction
after a single integer repair includes the exceptional low corner where
the downward move meets the missed band. -/
theorem isolated_integer_obstruction (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separated : ¬Disk.AdjacentSquares G) {t : Face G} (sd : 2 ≤ arity P r t)
    (unique : ∀ g, 2 ≤ arity P r g → g = t) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (j k : ℕ) (f : Fin n → ℚ) (s : Face G → Bool) (p q : Face G) (u z : Fin n),
        Branch411.Repaired P r k t f ∧ Branch411.MissedLevel (G := G) f j s ∧
        6*(j+1) ≤ height P r (corner t) ∧ height P r (corner q) = 6*(j+1) ∧
        Fan P r p u ∧ Arrival P r p u q z ∧ s q = !s r ∧
        (∀ g, occupancyQ P f g = 1) ∧ 2 ≤ Branch330.shoreCount s (!s r) A ∧
        (∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → g ≠ q → s g = s r) ∧
        (∀ b, charge P s b = 0) ∧
        (boundaryLength (G := G) (highShore P r s (j+1)) = 6 ∨
          boundaryLength (G := G) (highShore P r s (j+1)) = 9) := by
  rcases one_integer_cut P r part ac bc cc qa qb qc ra sq sd unique with done|
    ⟨j,k,f,s,rep,cut,high,unit,opp,many,zero,width,_⟩
  · exact Or.inl done
  classical
  have noRegular (lo : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r) : False :=
    no_regular_repaired_bond P r part ac bc cc ra sq separated rep unit cut opp (zero _) many lo
  rcases rep.low_exception P r j s cut with lo|⟨p,q,u,z,fan,arr,qh,_,_,rest⟩
  · exact False.elim (noRegular lo)
  have active : s q = !s r := by
    by_contra! h
    have eq : s q = s r := by cases a : s q <;> cases b : s r <;> simp_all
    apply noRegular
    intro g gh
    by_cases gq : g = q
    · exact gq ▸ eq
    · exact rest g gh gq
  exact Or.inr ⟨j,k,f,s,p,q,u,z,rep,cut,high,qh,fan,arr,active,unit,many,rest,zero,width⟩

#print axioms isolated_integer_obstruction
#print axioms one_integer_cut
#print axioms no_pure_after_stop
#print axioms no_upper_repair
end HeZhang.FacialMap.Sphere.Branch222
