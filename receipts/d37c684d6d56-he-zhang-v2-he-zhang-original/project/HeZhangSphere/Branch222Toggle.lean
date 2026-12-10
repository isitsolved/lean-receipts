import HeZhangSphere.Branch222RelayWalk
import HeZhangSphere.Branch222Orient

namespace HeZhang.FacialMap.Sphere.Branch222
open Matrix Site Fold Branch600
open scoped BigOperators Matrix
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def toggleWeight (e : Edge G) : ℚ := if selected P r e then -1 else 1

noncomputable def toggle (es : List (Edge G)) (e : Edge G) : ℚ :=
  if e ∈ es then toggleWeight P r e else 0

private theorem sum_toggle (es : List (Edge G)) (nd : es.Nodup) (f : Edge G → ℚ) :
    (∑ e : Edge G, f e * toggle P r es e) = (es.map (fun e => f e * toggleWeight P r e)).sum := by
  classical
  have h (e : Edge G) : f e * toggle P r es e = if e ∈ es.toFinset then f e * toggleWeight P r e else 0 := by
    unfold toggle
    by_cases m : e ∈ es <;> simp [m]
  simp_rw [h]
  rw [←Finset.sum_filter]
  have eq : Finset.univ.filter (· ∈ es.toFinset) = es.toFinset := by ext; simp
  rw [eq,List.sum_toFinset _ nd]

private theorem pair_on_path {c : Face G → ZMod 3} {i j : ZMod 3} {x y vs es}
    (w : RelayWalk P r c i j x y vs es) {e : Edge G} (on : e ∈ es) :
    ∃ a b, c a = i ∧ c b = j ∧ sides e = {a,b} := by
  induction w with
  | nil => simp at on
  | cons side dir _ ih =>
    rcases List.mem_cons.mp on with rfl|on
    · rcases dir with ⟨xc,yc,_⟩|⟨xc,yc,_⟩
      · exact ⟨_,_,xc,yc,side⟩
      · exact ⟨_,_,yc,xc,by simpa [Finset.pair_comm] using side⟩
    · exact ih on

private theorem pair_unique {c : Face G → ZMod 3} {i j k : ZMod 3}
    (ik : i ≠ k) (jk : j ≠ k)
    {e : Edge G}
    (one : ∃ a b, c a = i ∧ c b = j ∧ sides e = {a,b})
    (two : ∃ a b, c a = j ∧ c b = k ∧ sides e = {a,b}) : False := by
  obtain ⟨a,b,ai,bj,es⟩ := one
  obtain ⟨x,y,xj,yk,eq⟩ := two
  have yes : y ∈ ({a,b} : Finset (Face G)) := by rw [←es,eq]; simp
  rcases Finset.mem_insert.mp yes with ax|bx
  · exact ik (ai.symm.trans ((congrArg c ax).symm.trans yk))
  · exact jk (bj.symm.trans ((congrArg c (Finset.mem_singleton.mp bx)).symm.trans yk))

private theorem path_mass {c : Face G → ZMod 3} {i j : ZMod 3} (ij : i ≠ j) {x y vs es}
    (w : RelayWalk P r c i j x y vs es) :
    (es.map (toggleWeight P r)).sum = (if c x = i then (1 : ℚ) else 0) - if c y = i then 1 else 0 := by
  classical
  induction w with
  | nil => simp
  | cons _ dir _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rcases dir with ⟨xi,yj,en⟩|⟨xj,yi,ep⟩
    · simp [toggleWeight,xi,yj,en,ij.symm] <;> ring
    · simp [toggleWeight,xj,yi,ep,ij.symm] <;> ring

private theorem path_face_mass {c : Face G → ZMod 3} {i j : ZMod 3} (ij : i ≠ j) {x y vs es}
    (w : RelayWalk P r c i j x y vs es) (g : Face G) :
    (es.map (fun e => (if g ∈ sides e then (1 : ℚ) else 0) * toggleWeight P r e)).sum =
      (if c g = i then (1 : ℚ) else -1) * ((if x = g then 1 else 0)-(if y = g then 1 else 0)) := by
  classical
  induction w with
  | nil => simp
  | @cons x y z vs es e side dir _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have localChange : (if g ∈ sides e then (1 : ℚ) else 0)*toggleWeight P r e =
        (if c g = i then (1 : ℚ) else -1)*((if x = g then 1 else 0)-(if y = g then 1 else 0)) := by
      have xy : x ≠ y := by
        rintro rfl
        rcases dir with ⟨xi,yj,_⟩|⟨xj,yi,_⟩
        · exact ij (xi.symm.trans yj)
        · exact ij (yi.symm.trans xj)
      rcases dir with ⟨xi,yj,en⟩|⟨xj,yi,ep⟩
      · by_cases gX : g = x
        · subst g; simp [side,toggleWeight,en,xi,xy.symm]
        by_cases gY : g = y
        · subst g; simp [side,toggleWeight,en,yj,ij.symm,xy]
        simp [side,toggleWeight,en,gX,gY,Ne.symm gX,Ne.symm gY]
      · by_cases gX : g = x
        · subst g; simp [side,toggleWeight,ep,xj,ij.symm,xy.symm]
        by_cases gY : g = y
        · subst g; simp [side,toggleWeight,ep,yi,xy]
        simp [side,toggleWeight,ep,gX,gY,Ne.symm gX,Ne.symm gY]
    rw [localChange]
    ring

private theorem path_flux {c : Face G → ZMod 3} {i j : ZMod 3} (eps : ℚ) {x y vs es}
    (w : RelayWalk P r c i j x y vs es) (g : Face G)
    (orient : ∀ e : Edge G, ∀ a b : Face G, c a = i → c b = j → sides e = {a,b} →
      incidence (tail P) (head P) e g = eps*((if a = g then 1 else 0)-(if b = g then 1 else 0))) :
    (es.map (fun e => incidence (tail P) (head P) e g * toggleWeight P r e)).sum =
      eps*((if x = g then 1 else 0)-(if y = g then 1 else 0)) := by
  classical
  induction w with
  | nil => simp
  | cons side dir _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rcases dir with ⟨xi,yj,en⟩|⟨xj,yi,ep⟩
    · rw [orient _ _ _ xi yj side]; simp [toggleWeight,en]; ring
    · rw [orient _ _ _ yi xj (by simpa [Finset.pair_comm] using side)]
      simp [toggleWeight,ep]
      ring

private theorem oriented_step {c : Face G → ZMod 3} {s i j : ZMod 3}
    (colors : ∀ e : Edge G, c (tail P e) - c (head P e) = s) (opp : i-j ≠ j-i) :
    ∀ e : Edge G, ∀ a b : Face G, c a = i → c b = j → sides e = {a,b} →
      ∀ g, incidence (tail P) (head P) e g =
        (if s = i-j then (1 : ℚ) else -1)*((if a = g then 1 else 0)-(if b = g then 1 else 0)) := by
  classical
  intro e a b ai bj sides' g
  have cols := colors e
  have ab : a ≠ b := fun h => opp (by rw [←ai,←bj,h])
  have eq : sides e = {tail P e,head P e} := by cases p : P.part (src G e) <;> simp [sides,tail,head,p,Finset.pair_comm]
  have t : tail P e ∈ ({a,b} : Finset (Face G)) := by rw [←sides',eq]; simp
  have h : head P e ∈ ({a,b} : Finset (Face G)) := by rw [←sides',eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at t h
  rcases t with ta|tb <;> rcases h with ha|hb
  · have bad : c (tail P e)-c (head P e) = 0 := by rw [ta,ha,sub_self]
    have : a = b := by
      have bm : b ∈ ({tail P e,head P e} : Finset (Face G)) := by rw [←eq,sides']; simp
      symm
      simpa [ta,ha] using bm
    exact False.elim (ab this)
  · have ss : s = i-j := by simpa [ta,hb,ai,bj] using cols.symm
    simp [incidence,ta,hb,ss]
  · have ss : s ≠ i-j := (show s = j-i by simpa [tb,ha,ai,bj] using cols.symm) ▸ opp.symm
    simp [incidence,tb,ha,ss]
  · have : b = a := by
      have am : a ∈ ({tail P e,head P e} : Finset (Face G)) := by rw [←eq,sides']; simp
      symm
      simpa [tb,hb] using am
    exact False.elim (ab this.symm)

/-- An oriented degree-zero edge flow integrates to a primal load. -/
theorem integrate_load (F : Edge G → ℚ)
    (closed : ∀ g : Face G, (∑ e : Edge G, incidence (tail P) (head P) e g * F e) = 0) :
    ∃ f : Fin n → ℚ, ∀ e : Edge G, load P f e = F e := by
  classical
  let T (e : Edge G) := if P.part (src G e) then -F e else F e
  have eq : T ∈ LinearMap.ker (incidence (left G) (right G))ᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext g
    change (∑ e : Edge G, incidence (left G) (right G) e g * T e) = 0
    rw [←closed g]
    apply Finset.sum_congr rfl
    intro e _
    unfold T
    cases bp : P.part (src G e) <;> simp [tail,head,bp,incidence] <;> ring
  rw [←exactness] at eq
  obtain ⟨f,h⟩ := eq
  refine ⟨f,fun e => ?_⟩
  have val := congrFun h e
  rw [incidence_apply] at val
  cases xp : P.part (src G e) <;> simp [load,T,xp] at val ⊢
  · exact val
  · linarith

private theorem initial_flux (g : Face G) :
    (∑ e : Edge G, incidence (tail P) (head P) e g * load P (initial P r) e) = 0 := by
  have weight (e : Edge G) : incidence (tail P) (head P) e g * load P (initial P r) e =
      (if selected P r e ∧ tail P e = g then (1 : ℚ) else 0) -
      (if selected P r e ∧ head P e = g then (1 : ℚ) else 0) := by
    unfold initial
    rw [height_load]
    by_cases h : selected P r e <;> simp [incidence,h]
  simp_rw [weight,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (selected_circulation P r g)

private theorem side_load (f : Fin n → ℚ) (g : Face G) :
    (∑ e : Edge G, if g ∈ sides e then load P f e else 0) = 2*occupancyQ P f g := by
  classical
  let weight (d : Fin n × Fin n) :=
    if P.part d.1 then f d.2-f d.1 else f d.1-f d.2
  let term (d : Dart G) := if faceOf G d = g then weight d.val else 0
  have equal (e : Edge G) : weight (reverseDart G e.val).val = weight e.val.val := by
    have cross := P.cross _ _ (adjacent G e.val)
    change P.part (dst G e) = !P.part (src G e) at cross
    change (if P.part (dst G e) then f (src G e)-f (dst G e) else f (dst G e)-f (src G e)) =
      if P.part (src G e) then f (dst G e)-f (src G e) else f (src G e)-f (dst G e)
    rw [cross]
    cases P.part (src G e) <;> rfl
  have draws : (∑ d : Dart G, term d) = Branch411.boundaryLoad P f g := by
    have per (d : Dart G) : term d = if d.val ∈ darts g.val then weight d.val else 0 := by simp [term,faceOf_eq]
    simp_rw [per]
    rw [Finset.sum_coe_sort _ (fun d => if d ∈ darts g.val then weight d else 0),←Finset.sum_filter]
    have same : ((G.faces.flatMap darts).toFinset.filter (· ∈ darts g.val)) = (darts g.val).toFinset := by
      ext d
      simp only [Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,and_iff_right_iff_imp]
      exact fun hd => ⟨g.val,List.mem_toFinset.mp g.property,hd⟩
    rw [same,List.sum_toFinset _ ((List.pairwise_flatMap.mp (darts_nodup G)).1 _ (List.mem_toFinset.mp g.property))]
    rfl
  rw [←boundary_occupancy,←draws,←(orientations G).sum_comp term,Fintype.sum_sum_type,←Finset.sum_add_distrib]
  obtain ⟨col,proper⟩ := face_three_color G
  apply Finset.sum_congr rfl
  intro e _
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg col eq)
  change (if g ∈ sides e then load P f e else 0) =
    (if left G e = g then weight e.val.val else 0) +
      (if right G e = g then weight (reverseDart G e.val).val else 0)
  rw [equal]
  have oriented : weight e.val.val = load P f e := rfl
  rw [oriented]
  simp only [sides,Finset.mem_insert,Finset.mem_singleton]
  by_cases le : g = left G e
  · subst g; simp [ne,ne.symm]
  by_cases ri : g = right G e
  · subst g; simp [ne,ne.symm]
  simp [le,ri,Ne.symm le,Ne.symm ri]

/-- Swap the three supplied walks themselves, preserving the identity of
every toggled edge. -/
theorem cycle_toggle_walks (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {p t : Face G} (r0 : c r = 0) (p1 : c p = 1) (t2 : c t = 2)
    {va vb vc : List (Face G)} {ab bc ca : List (Edge G)}
    (wa : RelayWalk P r c 0 1 r p va ab) (na : va.Nodup)
    (wb : RelayWalk P r c 1 2 p t vb bc) (nb : vb.Nodup)
    (wc : RelayWalk P r c 2 0 t r vc ca) (nc : vc.Nodup) :
    ∃ f : Fin n → ℚ, Binary P f ∧
      (support P f).card = (support P (initial P r)).card + 3 ∧
      (∀ g, occupancyQ P f g = occupancyQ P (initial P r) g +
        (if g = r then 1 else 0) + (if g = p then 1 else 0) + (if g = t then 1 else 0)) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) := by
  classical
  have ea := RelayWalk.edge_nodup P r c 0 1 wa na
  have eb := RelayWalk.edge_nodup P r c 1 2 wb nb
  have ec := RelayWalk.edge_nodup P r c 2 0 wc nc
  obtain ⟨s,_,order⟩ := cyclic_order P c proper
  let eps : ℚ := if s = (0 : ZMod 3)-1 then 1 else -1
  have tags₁ : (0 : ZMod 3)-1 = 1-2 := by decide
  have tags₂ : (0 : ZMod 3)-1 = 2-0 := by decide
  let F (e : Edge G) := load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e
  have flat (g : Face G) : (∑ e : Edge G, incidence (tail P) (head P) e g * F e) = 0 := by
    have h₁ := path_flux P r eps wa g (fun e x y xi yj eq =>
      oriented_step P order (show (0 : ZMod 3)-1 ≠ 1-0 by decide) e x y xi yj eq g)
    have h₂ := path_flux P r eps wb g (by
      intro e x y xi yj eq
      rw [oriented_step P order (show (1 : ZMod 3)-2 ≠ 2-1 by decide) e x y xi yj eq g,←tags₁])
    have h₃ := path_flux P r eps wc g (by
      intro e x y xi yj eq
      rw [oriented_step P order (show (2 : ZMod 3)-0 ≠ 0-2 by decide) e x y xi yj eq g,←tags₂])
    unfold F
    simp_rw [mul_add,Finset.sum_add_distrib,initial_flux P r g,sum_toggle P r ab ea,sum_toggle P r bc eb,sum_toggle P r ca ec,h₁,h₂,h₃]
    ring
  obtain ⟨f,val⟩ := integrate_load P F flat
  have old : Binary P (initial P r) := by intro e; unfold initial; rw [height_load]; split <;> simp
  have bin : Binary P f := by
    intro e
    have ea₁ (ma : e ∈ ab) (mb : e ∈ bc) : False := pair_unique (by decide : (0 : ZMod 3) ≠ 2) (by decide)
      (pair_on_path P r wa ma) (pair_on_path P r wb mb)
    have eb₁ (mb : e ∈ bc) (mc : e ∈ ca) : False := pair_unique (by decide : (1 : ZMod 3) ≠ 0) (by decide)
      (pair_on_path P r wb mb) (pair_on_path P r wc mc)
    have ec₁ (mc : e ∈ ca) (ma : e ∈ ab) : False := pair_unique (by decide : (2 : ZMod 3) ≠ 1) (by decide)
      (pair_on_path P r wc mc) (pair_on_path P r wa ma)
    rw [val]
    by_cases ma : e ∈ ab
    · have mb : e ∉ bc := fun h => ea₁ ma h
      have mc : e ∉ ca := fun h => ec₁ h ma
      unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,ma,mb,mc,sel]
    by_cases mb : e ∈ bc
    · have mc : e ∉ ca := eb₁ mb
      unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,ma,mb,mc,sel]
    by_cases mc : e ∈ ca
    · unfold F initial
      rw [height_load]
      by_cases sel : selected P r e <;> simp [toggle,toggleWeight,ma,mb,mc,sel]
    simpa [F,toggle,ma,mb,mc] using old e
  have mass (e : Edge G) := val e
  have total := congrArg (fun q : Edge G → ℚ => ∑ e, q e) (funext mass)
  dsimp only at total
  have sa : (∑ e : Edge G, toggle P r ab e) = 1 := by
    have h := sum_toggle P r ab ea (fun _ => 1)
    simpa [path_mass P r (by decide : (0 : ZMod 3) ≠ 1) wa,r0,p1] using h
  have sb : (∑ e : Edge G, toggle P r bc e) = 1 := by
    have h := sum_toggle P r bc eb (fun _ => 1)
    simpa [path_mass P r (by decide : (1 : ZMod 3) ≠ 2) wb,p1,t2,show (2 : ZMod 3) ≠ 1 by decide] using h
  have sc : (∑ e : Edge G, toggle P r ca e) = 1 := by
    have h := sum_toggle P r ca ec (fun _ => 1)
    simpa [path_mass P r (by decide : (2 : ZMod 3) ≠ 0) wc,t2,r0,show (0 : ZMod 3) ≠ 2 by decide] using h
  simp only [F,Finset.sum_add_distrib,sa,sb,sc,mass_eq_card P bin,mass_eq_card P old] at total
  have count : ((support P f).card : ℚ) = (support P (initial P r)).card + 3 := by linarith
  have occ (g : Face G) : occupancyQ P f g = occupancyQ P (initial P r) g +
      (if g = r then 1 else 0) + (if g = p then 1 else 0) + (if g = t then 1 else 0) := by
    have newMass := side_load P f g
    have h (e : Edge G) : (if g ∈ sides e then load P f e else 0) =
        (if g ∈ sides e then (1 : ℚ) else 0) * F e := by
      rw [val]; split <;> simp
    have original (e : Edge G) : (if g ∈ sides e then (1 : ℚ) else 0)*load P (initial P r) e =
        if g ∈ sides e then load P (initial P r) e else 0 := by split <;> simp
    simp_rw [h,F,mul_add,Finset.sum_add_distrib,sum_toggle P r _ ea,sum_toggle P r _ eb,sum_toggle P r _ ec,
      path_face_mass P r (by decide : (0 : ZMod 3) ≠ 1) wa g,
      path_face_mass P r (by decide : (1 : ZMod 3) ≠ 2) wb g,
      path_face_mass P r (by decide : (2 : ZMod 3) ≠ 0) wc g,original,side_load] at newMass
    have rp : r ≠ p := fun h => (by decide : (0 : ZMod 3) ≠ 1) (r0.symm.trans ((congrArg c h).trans p1))
    have rt : r ≠ t := fun h => (by decide : (0 : ZMod 3) ≠ 2) (r0.symm.trans ((congrArg c h).trans t2))
    have pt : p ≠ t := fun h => (by decide : (1 : ZMod 3) ≠ 2) (p1.symm.trans ((congrArg c h).trans t2))
    by_cases gr : g = r
    · subst g; simp [r0,rp,rt,rp.symm,rt.symm,show (0 : ZMod 3) ≠ 2 by decide] at newMass ⊢; linarith
    by_cases gp : g = p
    · subst g; simp [p1,gr,Ne.symm gr,pt,pt.symm,show (1 : ZMod 3) ≠ 2 by decide] at newMass ⊢; linarith
    by_cases gt : g = t
    · subst g; simp [t2,gr,gp,Ne.symm gr,Ne.symm gp,show (2 : ZMod 3) ≠ 1 by decide] at newMass ⊢; linarith
    simp [gr,gp,gt,Ne.symm gr,Ne.symm gp,Ne.symm gt] at newMass ⊢
    linarith
  exact ⟨f,bin,by exact_mod_cast count,occ,val⟩

/-- Swapping three simple alternating walks on the different color pairs
produces a binary primal potential and adds exactly three selected edges.
The lists witnessing the three swaps consist of actual edges. -/
theorem cycle_toggle (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {p t : Face G} (r0 : c r = 0) (p1 : c p = 1) (t2 : c t = 2)
    (a : RelayPath P r c 0 1 r p) (b : RelayPath P r c 1 2 p t) (d : RelayPath P r c 2 0 t r) :
    ∃ (f : Fin n → ℚ) (ab bc ca : List (Edge G)), Binary P f ∧
      (support P f).card = (support P (initial P r)).card + 3 ∧
      (∀ g, occupancyQ P f g = occupancyQ P (initial P r) g +
        (if g = r then 1 else 0) + (if g = p then 1 else 0) + (if g = t then 1 else 0)) ∧
      (∀ e, load P f e = load P (initial P r) e + toggle P r ab e + toggle P r bc e + toggle P r ca e) ∧
      (∃ vs, RelayWalk P r c 0 1 r p vs ab ∧ vs.Nodup) ∧
      (∃ vs, RelayWalk P r c 1 2 p t vs bc ∧ vs.Nodup) ∧
      (∃ vs, RelayWalk P r c 2 0 t r vs ca ∧ vs.Nodup) := by
  obtain ⟨va,ab,wa,na⟩ := simple_relay_walk P r c 0 1 a
  obtain ⟨vb,bc,wb,nb⟩ := simple_relay_walk P r c 1 2 b
  obtain ⟨vc,ca,wc,nc⟩ := simple_relay_walk P r c 2 0 d
  obtain ⟨f,bin,count,occ,val⟩ := cycle_toggle_walks P r c proper r0 p1 t2 wa na wb nb wc nc
  exact ⟨f,ab,bc,ca,bin,count,occ,val,⟨va,wa,na⟩,⟨vb,wb,nb⟩,⟨vc,wc,nc⟩⟩

#print axioms cycle_toggle
#print axioms cycle_toggle_walks
#print axioms integrate_load
end HeZhang.FacialMap.Sphere.Branch222
