import HeZhangSphere.Branch222UnitCut
import HeZhangSphere.Branch222DoubleCut
import HeZhangSphere.Branch411Pure
import HeZhangSphere.Branch411Seam
import HeZhangSphere.Branch600FourCaps

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411 Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem pure_white_unchanged {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {w : Fin n} (white : P.part w = true)
    (pure : Strict s (!s r) w) (atCut : f w = (j : ℚ)+1) : level P r w = j+1 := by
  rcases rep.range P r w with old|raised
  · change f w = (level P r w : ℚ) at old
    exact_mod_cast old.symm.trans atCut
  change f w = (level P r w : ℚ)+1 at raised
  have band : level P r w = j := by exact_mod_cast (show (level P r w : ℚ) = j by linarith)
  have different : f w ≠ Branch411.initial P r w := by unfold Branch411.initial; linarith
  rcases rep.band P r j with unchanged|⟨p,q,u,z,fan,arr,lu,lz,chg⟩
  · exact False.elim (different (unchanged _ band))
  have wu : w ≠ u := fun eq => by simp [eq,fan.1] at white
  have wz : w = z := by
    by_contra no
    have eq := chg w band
    exact different (by simpa [wu,no] using eq)
  subst w
  obtain ⟨g,_,_,ug,zg,_⟩ := edge_faces arr.across
  obtain ⟨v,tp,tg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
    (List.mem_toFinset.mp g.property) fan.2.1 ug
  have uv : v ∈ G.neighbors u := touch_adj (List.mem_toFinset.mp p.property) tp
  have vu : v ≠ u := (unequal G (dartOf G uv)).symm
  have vz : v ≠ z := fun e => arr.leftOld (e ▸ (touch_ends tp).2)
  have vl := (arrival_levels P r fan arr).2.2.1 v (touch_adj (List.mem_toFinset.mp p.property) tp) vz
  have ul := (arrival_levels P r fan arr).1
  have lv : level P r v = j := by omega
  have oldv := chg v lv
  have low : f v < (j : ℚ)+1 := by simpa [vu,vz,lv,Branch411.initial] using (by
    have eq : f v = Branch411.initial P r v := by simpa [vu,vz] using oldv
    rw [eq,Branch411.initial,lv]
    linarith : f v < (j : ℚ)+1)
  have wrong := (rep.low_shore P r j s cut v low g (touch_ends tg).2).symm.trans (pure g zg)
  cases sb : s r <;> simp [sb] at wrong

/-- If all old low corners remain on the root shore, every white gate
of the repaired pure shore is still an actual point-source fan gate. -/
theorem repaired_white_gate {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r)
    {w b : Fin n} (adj : w ∈ G.neighbors b) (white : P.part w = true)
    (inside : Strict s (!s r) w) (outside : ¬Strict s (!s r) b) :
    ∃ base q, Arm P r base (j+1) q b ∧ w ∉ q.val := by
  classical
  obtain ⟨g,_,_,bg,wg,_⟩ := edge_faces adj
  let mask (v : Fin n) : ℕ := if f v = (j : ℚ)+1 then 1 else 0
  have maskCut : BoundaryAt s mask 1 := fun e d => by simp [mask,(cut e d).1,(cut e d).2]
  have bAt : f b = (j : ℚ)+1 := by
    by_contra bad
    exact outside ((inside g wg) ▸ strict_off_level maskCut (show mask b ≠ 1 by simp [mask,bad]) bg)
  have black : P.part b = false := by have c := P.cross _ _ adj; cases h : P.part b <;> simp_all
  have monotone : f w ≤ f b := by
    let e := undirected (dartOf G adj)
    have nn : 0 ≤ load P f e := by rcases (rep.invariants P r).2.2 e with eq|eq <;> simp [eq]
    unfold load src dst at nn
    rw [show e.val.val = edge b w from edge_pair _] at nn
    unfold edge at nn
    split at nn <;> simp [black,white] at nn <;> linarith
  have wAt : f w = (j : ℚ)+1 := by
    apply le_antisymm
    · exact bAt ▸ monotone
    · by_contra! lt
      have t := (rep.low_shore P r j s cut w lt g wg).symm.trans (inside g wg)
      cases h : s r <;> simp [h] at t
  have wk := pure_white_unchanged P r rep cut white inside wAt
  have bk : level P r b = j+1 := by
    have ord := level_step r adj black
    rcases rep.range P r b with z|z
    · change f b = (level P r b : ℚ) at z
      exact_mod_cast z.symm.trans bAt
    · change f b = (level P r b : ℚ)+1 at z
      have eq' : level P r b = j := by exact_mod_cast (show (level P r b : ℚ) = j by linarith)
      omega
  have high (t : Face G) (wt : w ∈ t.val) : height P r (corner t) = 6*(j+1)+6 := by
    have bad : ¬height P r (corner t) ≤ 6*(j+1) := fun h => by
      have eq' := (low t h).symm.trans (inside t wt)
      cases e : s r <;> simp [e] at eq'
    have hm := height_mod P r (corner t)
    have rad := height_of_radius P r wt
    simp [phase,white] at hm rad
    unfold level at wk
    omega
  obtain ⟨q,bq,qh⟩ := black_has_low_corner P r black
  have modq := height_mod P r (corner q)
  simp only [phase] at modq
  have qk : height P r (corner q) = 6*(j+1) := by unfold level at bk; omega
  have wq : w ∉ q.val := fun h => by have := high q h; omega
  have fan : Fan P r q b := ⟨black,bq,fun t bt tq => by
    rw [qk]; exact high t (other_corners_shared adj bq wq bt tq)⟩
  obtain ⟨base,l,arm,ht⟩ := every_fan_on_arm P r fan
  obtain rfl : l = j+1 := by omega
  exact ⟨base,q,arm,wq⟩

theorem repaired_pure_parity {k t f} (rep : Repaired P r k t f) {s j}
    (sq : r.val.length = 4) (cut : MissedLevel (G := G) f j s)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r)
    (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (pureShore s (!s r)) ≤ 4 ∧ Even (boundaryLength (G := G) (pureShore s (!s r))) := by
  classical
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have arm (d : ↥W) : ∃ b q, Arm P r b (j+1) q d.val.val.2 ∧ d.val.val.1 ∉ q.val := by
    obtain ⟨m,white⟩ := Finset.mem_filter.mp d.property
    obtain ⟨i,o⟩ := mem_crossings.mp m
    exact repaired_white_gate P r rep cut low (G.symmetric _ _ (adjacent G d.val)) white (of_decide_eq_true i)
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
  have sub : Finset.univ.image base ⊆ B := by
    intro b hb
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb
    simp [B,(root d).1,(root d).2]
  have total := (List.filter_append_perm P.part r.val).length_eq
  have count := face_whites P r
  simp only [List.length_append] at total
  have sz : B.card = 2 := by
    rw [show B.card = (r.val.filter (fun v => !P.part v)).length from
      List.toFinset_card_of_nodup ((G.facial _ (List.mem_toFinset.mp r.property)).1.filter _)]
    omega
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,sz] at cap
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
  change D.card ≤ 4 ∧ Even D.card
  exact ⟨by omega,⟨W.card,by omega⟩⟩


variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

theorem repaired_pure_avoids {k t f} (rep : Repaired P r k t f) {s j}
    (ra : r.val ∈ A) (cut : MissedLevel (G := G) f j s)
    (low : ∀ g : Face G, height P r (corner g) ≤ 6*(j+1) → s g = s r)
    (balance : charge P s (!s r) = 0) : Disk.avoidsClass (G := G) (pureShore s (!s r)) A := by
  classical
  let S := pureShore s (!s r)
  let vMass (v : Fin n) := if S v then spin P v else 0
  let val (d : Fin n × Fin n) : ℚ := if P.part d.1 then indicator S d.2-indicator S d.1
    else indicator S d.1-indicator S d.2
  let c : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have stay {u v : Fin n} {g : Face G} (ga : g.val ∈ A) (gu : u ∈ g.val) (gv : v ∈ g.val)
      (adj : v ∈ G.neighbors u) (wh : P.part u = true) (inside : S u = true) : S v = true := by
    cases out : S v
    · obtain ⟨base,q,arm,uq⟩ := repaired_white_gate P r rep cut low (G.symmetric _ _ adj) wh (of_decide_eq_true inside)
        (fun pur => by have yes : S v = true := decide_eq_true pur; simp [yes] at out)
      have fan := arm.fan P r
      have col := fan_root_color P r c proper fan
      have eq : c g = c r := by simp [c,classColor,ra,ga]
      have same := around_distinct G c proper gv fan.2.1 (eq.trans col.symm)
      exact False.elim (uq (same ▸ gu))
    · rfl
  have nn {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : 0 ≤ val d := by
    have adj := dart_iff.mpr ⟨g.val,List.mem_toFinset.mp g.property,dg⟩
    have ends := dart_ends dg
    have co := P.cross _ _ adj
    cases b : P.part d.1 <;> cases u : S d.1 <;> cases v : S d.2 <;> try simp [val,indicator,b,u,v]
    · have eq := stay ga ends.2 ends.1 (G.symmetric _ _ adj) (by simp [co,b]) v
      simp [u] at eq
    · have eq := stay ga ends.1 ends.2 adj b u
      simp [v] at eq
  have nd (g : Face G) := (List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property)
  have bd (g : Face G) : (∑ d ∈ (darts g.val).toFinset, val d) = 2*(faceMass P S g.val : ℚ) := by
    rw [List.sum_toFinset _ (nd g),mass_cast]; exact Branch222.boundary_occupancy P _ g
  have faceNN (l : List (Fin n)) (la : l ∈ A) : 0 ≤ faceMass P S l := by
    let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
    have sum := Finset.sum_nonneg (s := (darts g.val).toFinset) (fun d m => nn (g := g) la (List.mem_toFinset.mp m))
    rw [bd] at sum
    exact_mod_cast (show (0 : ℚ) ≤ faceMass P S g.val by linarith)
  have sum : (A.map (faceMass P S)).sum = 0 := by
    have group (ls : List (List (Fin n))) : (ls.map (faceMass P S)).sum = (ls.flatten.map vMass).sum := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp [faceMass,vMass] at ih ⊢; exact ih
    rw [group,(ac.map vMass).sum_eq,←List.sum_toFinset _ (List.nodup_finRange n)]
    rw [show (List.finRange n).toFinset = Finset.univ from by ext; simp]
    rw [show (∑ v : Fin n, vMass v) = -charge P s (!s r) from ?_,balance,neg_zero]
    unfold charge; rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _; by_cases m : Strict s (!s r) v <;> cases co : P.part v <;> simp [vMass,S,pureShore,m,spin,co]
  have allZero {g : Face G} (ga : g.val ∈ A) {d : Fin n × Fin n} (dg : d ∈ darts g.val) : S d.1 = S d.2 := by
    have ndA := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).1
    rw [←List.sum_toFinset _ ndA] at sum
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun l m => faceNN l (List.mem_toFinset.mp m))).mp sum _ (List.mem_toFinset.mpr ga)
    have eq := bd g
    rw [zero] at eq
    have z : (∑ i ∈ (darts g.val).toFinset, val i) = 0 := by simpa using eq
    have dz := (Finset.sum_eq_zero_iff_of_nonneg (fun i m => nn ga (List.mem_toFinset.mp m))).mp z _ (List.mem_toFinset.mpr dg)
    cases co : P.part d.1 <;> cases i : S d.1 <;> cases j : S d.2 <;> simp [val,indicator,co,i,j] at dz ⊢
  intro e hit
  have cross := (Seam.gateEdges_iff e).mp hit
  exact ⟨fun ga => cross (allZero ga ((faceOf_eq G (d := e.val)).mp rfl)),
    fun ga => cross (allZero ga ((faceOf_eq G (d := reverseDart G e.val)).mp rfl)).symm⟩


#print axioms repaired_pure_avoids
#print axioms repaired_pure_parity
#print axioms repaired_white_gate
end HeZhang.FacialMap.Sphere.Branch222
