import HeZhangSphere.Branch330IntegerLargeCapSingleton

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private face_at three_at side_at from HeZhangSphere.Branch330MainPathCaps
open private rim_same_part_common_neighbor from HeZhangSphere.Branch411DoubleCutBridge
open private strict_middle_of_two_white from HeZhangSphere.Branch330IntegerLargeCapSingleton
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem other_than_two_incident {v : Fin n} (a c : Face G) :
    ∃ g : Face G, v ∈ g.val ∧ g ≠ a ∧ g ≠ c := by
  classical
  by_contra! no
  have sub : starFaces (G := G) v ⊆ {a,c} := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases eq : g = a
    · exact .inl eq
    · exact .inr (no g (Finset.mem_filter.mp hg).2 eq)
  have le := Finset.card_le_card sub
  rw [starFaces_card] at le
  have bound := Finset.card_insert_le a ({c} : Finset (Face G))
  simp at bound
  omega

/-- If two cutoff corners C and A share an old selected rim edge, adding
both to a shore supported strictly higher increases its charge by at most one.
The C white contribution, if present, has a separate compensating black
centroid at the old C-to-A edge. -/
theorem add_selected_CA_pair_charge_le
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {a c : Face G} (aA : a.val ∈ A) (cC : c.val ∈ C)
    {h : ℕ} (ah : height P r (corner a) = 6*h)
    (regular : 0 < arity P r a)
    {e : Edge G} (es : sides e = {a,c}) (sel : selected P r e)
    (S : Face G → Bool) (upper : ∀ g, S g = true → 6*h < height P r (corner g)) :
    charge P (fun g => decide ((g = a ∨ g = c) ∨ S g = true)) true ≤ charge P S true+1 := by
  classical
  let T (g : Face G) := decide ((g = a ∨ g = c) ∨ S g = true)
  let Pure (v : Fin n) := Strict T true v
  let W (g : Face G) := Finset.univ.filter (fun v : Fin n => v ∈ g.val ∧ Pure v ∧ P.part v = true)
  let Blacks := Finset.univ.filter (fun v : Fin n => (v ∈ a.val ∨ v ∈ c.val) ∧ Pure v ∧ P.part v = false)
  have white (g : Face G) (v : Fin n) : v ∈ W g ↔ v ∈ g.val ∧ Pure v ∧ P.part v = true := by simp [W]
  have black (v : Fin n) : v ∈ Blacks ↔ (v ∈ a.val ∨ v ∈ c.val) ∧ Pure v ∧ P.part v = false := by simp [Blacks]
  have aSide : a ∈ sides e := by rw [es]; simp
  have cSide : c ∈ sides e := by rw [es]; simp
  have baseLevel := (selected_at_height P r sel aSide).symm.trans ah
  have ch := (selected_at_height P r sel cSide).trans baseLevel
  have highWhite {g : Face G} (gh : height P r (corner g) = 6*h) {v : Fin n} (vw : v ∈ W g) :
      v ∈ highs P r g true := by
    obtain ⟨vg,strict,white⟩ := (white g v).mp vw
    obtain ⟨q,vq,qa,qc⟩ := other_than_two_incident (v := v) a c
    have qH := upper q ((of_decide_eq_true (strict q vq)).resolve_left (fun eq => eq.elim qa qc))
    have qm := height_mod P r (corner q)
    simp [phase] at qm
    have rad := height_of_radius P r vq
    simp [phase,white] at rad
    exact (high_mem P r).mpr ⟨vg,white,by omega⟩
  have cardWhite (g : Face G) (gh : height P r (corner g) = 6*h) :
      (W g).card ≤ (highs P r g true).length := by
    have sub : W g ⊆ (highs P r g true).toFinset :=
      fun _ hin => List.mem_toFinset.mpr (highWhite gh hin)
    have nd : (highs P r g true).Nodup := by
      unfold highs
      exact (G.facial _ (List.mem_toFinset.mp g.property)).1.filter _
    have count := Finset.card_le_card sub
    rwa [List.toFinset_card_of_nodup nd] at count
  have aFew : (W a).card ≤ 2 := by
    have count := cardWhite a ah
    have capsA := caps P r a
    unfold arity at regular
    omega
  have uniqueC {v w : Fin n} (vhi : v ∈ highs P r c true) (whi : w ∈ highs P r c true) :
      v = w := by
    by_contra ne
    obtain ⟨vc,vw,vh⟩ := (high_mem P r).mp vhi
    obtain ⟨wc,ww,wh⟩ := (high_mem P r).mp whi
    have same := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
      vc wc ne vw ww vh wh
    have cA := (main_class_A_iff (B := B)).mp (same.trans (main_class_A_iff.mpr ra))
    exact (main_C_not_AB part cC).1 cA
  have cFew : (W c).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact uniqueC (highWhite ch hx) (highWhite ch hy)
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  obtain ⟨x,y,xBlack,yWhite,xy,ends⟩ :
      ∃ x y : Fin n, P.part x = false ∧ P.part y = true ∧ y ∈ G.neighbors x ∧
        ((src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x)) := by
    have flip := P.cross _ _ adj
    cases co : P.part (src G e)
    · exact ⟨src G e,dst G e,co,by simpa [co] using flip,adj,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨dst G e,src G e,by simpa [co] using flip,co,G.symmetric _ _ adj,.inr ⟨rfl,rfl⟩⟩
  have xAt : atVertex x e := ends.elim (fun e => .inl e.1) (fun e => .inr e.2)
  have yAt : atVertex y e := ends.elim (fun e => .inr e.2) (fun e => .inl e.1)
  have xA := side_at xAt aSide
  have yA := side_at yAt aSide
  have xC := side_at xAt cSide
  have levXY := level_step r xy xBlack
  have apart : level P r x ≠ level P r y := by
    intro eq
    apply sel
    rcases ends with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v,eq]
  have xLev : level P r x = h := by
    rcases ends with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at baseLevel <;> omega
  have yLow : height P r (center y) < 6*h := by
    unfold level at xLev apart levXY
    omega
  have xUp : x ∈ highs P r c false := by
    have hm := height_mod P r (center x)
    simp [phase,xBlack] at hm
    unfold level at xLev
    exact (high_mem P r).mpr ⟨xC,xBlack,by omega⟩
  have cComp (someWhite : 0 < (W c).card) : x ∈ Blacks := by
    obtain ⟨w,wW⟩ := Finset.card_pos.mp someWhite
    obtain ⟨wc,ww,wh⟩ := (high_mem P r).mp (highWhite ch wW)
    have wp := ((white c w).mp wW).2.1
    obtain ⟨u,v,uv,wu,wv⟩ := two_neighbors (List.mem_toFinset.mp c.property) wc
    have high {z : Fin n} (wz : Touch c.val w z) : z ∈ highs P r c false := by
      have adjWZ := touch_adj (List.mem_toFinset.mp c.property) wz
      have zb : P.part z = false := by simp [P.cross _ _ adjWZ,ww]
      have zc := (touch_ends wz).2
      exact (high_mem P r).mpr ⟨zc,zb,white_high_black_high P r (G.symmetric _ _ adjWZ) zb wh zc wc⟩
    have cWhiteLen : (highs P r c true).length = 1 := by
      have sub (z : Fin n) (zHi : z ∈ highs P r c true) : z ∈ [w] :=
        List.mem_singleton.mpr (uniqueC zHi (highWhite ch wW))
      have nd : (highs P r c true).Nodup := by
        unfold highs
        exact (G.facial _ (List.mem_toFinset.mp c.property)).1.filter _
      have upper := packing_length _ [w] nd sub
      have l := List.length_pos_of_mem (highWhite ch wW)
      simp at upper
      omega
    have cBlackLen : (highs P r c false).length = 2 := by
      have balance := (caps P r c).1
      have reg := C_regular_330 P r part ac bc cc qa qb qc ra sq cC
      unfold arity at reg
      omega
    have hits : x = u ∨ x = v := by
      by_contra! no
      have count := packing_length [x,u,v] (highs P r c false)
        (by simp [no.1,no.2,uv]) (by simp [xUp,high wu,high wv])
      simp [cBlackLen] at count
    have wx : Touch c.val w x := hits.elim (fun eq => eq.symm ▸ wu) (fun eq => eq.symm ▸ wv)
    have wa : w ∉ a.val := by
      intro hit
      have ca : c ≠ a := fun eq => (main_C_not_AB part cC).1 (eq.symm ▸ aA)
      obtain ⟨e',we',e's⟩ := incident_dual_edge hit wc ca.symm
      have we : atVertex w e := sides_injective (e's.trans es.symm) ▸ we'
      have nwX : w ≠ x := fun eq => by rw [eq,xBlack] at ww; contradiction
      have nwY : w ≠ y := fun eq => by rw [eq,ch] at wh; omega
      rcases we with u|u <;> rcases ends with ⟨l,r'⟩|⟨l,r'⟩
      · exact nwX (u.symm.trans l)
      · exact nwY (u.symm.trans l)
      · exact nwY (u.symm.trans r')
      · exact nwX (u.symm.trans r')
    obtain ⟨b,bB,xb⟩ := face_at part (fun _ hb => by simp [hb]) bc x
    have ba : b ≠ a := fun eq => main_A_not_B part aA (eq ▸ bB)
    have wb := other_corners_shared (touch_adj (List.mem_toFinset.mp c.property) wx.symm) xA wa xb ba
    have xp : Pure x := by
      intro g xg
      rcases three_at part ac bc cc aA bB cC xA xb xC xg with rfl|rfl|rfl
      · exact decide_eq_true (.inl (.inl rfl))
      · exact wp _ wb
      · exact decide_eq_true (.inl (.inr rfl))
    exact (black x).mpr ⟨Or.inl xA,xp,xBlack⟩
  have aComp (two : 1 < (W a).card) : ∃ z ∈ Blacks, z ≠ x := by
    obtain ⟨u,uW,v,vW,uv⟩ := Finset.one_lt_card.mp two
    obtain ⟨ua,up,uw⟩ := (white a u).mp uW
    obtain ⟨va,vp,vw⟩ := (white a v).mp vW
    obtain ⟨z,uz,vz⟩ := rim_same_part_common_neighbor P ua va uw vw
    have zb : P.part z = false := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) uz),uw]
    have uY : u ≠ y := fun eq => by
      have hei := (high_mem P r).mp (highWhite ah uW) |>.2.2
      simp [eq,ah] at hei
      omega
    have vY : v ≠ y := fun eq => by
      have hei := (high_mem P r).mp (highWhite ah vW) |>.2.2
      simp [eq,ah] at hei
      omega
    have zx : z ≠ x := fun eq => by
      have touch := Disk.facial_induced xy xA yA
      exact (Disk.two_rim_options (eq ▸ uz.symm) (eq ▸ vz.symm) uv touch).elim
        (fun e => uY e.symm) (fun e => vY e.symm)
    exact ⟨z,(black z).mpr ⟨.inl (touch_ends uz).2,strict_middle_of_two_white uv uz vz up vp,zb⟩,zx⟩
  have pure (v : Fin n) : Strict S true v ↔ Pure v ∧ v ∉ a.val ∧ v ∉ c.val := by
    constructor
    · intro old
      refine ⟨fun g vg => decide_eq_true (.inr (old g vg)),fun va => ?_,fun vc => ?_⟩
      · have bad := upper a (old a va)
        omega
      · have bad := upper c (old c vc)
        omega
    · rintro ⟨new,na,nc⟩ g vg
      exact (of_decide_eq_true (new g vg)).resolve_left
        (fun eq => eq.elim (fun e => na (e ▸ vg)) (fun e => nc (e ▸ vg)))
  have signed (v : Fin n) :
      (if Strict T true v then (if P.part v then (1 : ℤ) else -1) else 0) -
        (if Strict S true v then (if P.part v then (1 : ℤ) else -1) else 0) =
      (if v ∈ W a ∪ W c then 1 else 0) - (if v ∈ Blacks then 1 else 0) := by
    change (if Pure v then (if P.part v then (1 : ℤ) else -1) else 0) - _ = _
    by_cases va : v ∈ a.val <;> by_cases vc : v ∈ c.val <;> cases col : P.part v <;>
      by_cases h : Pure v <;> simp [white,black,pure,va,vc,col,h]
  have delta : charge P T true - charge P S true =
      ((W a ∪ W c).card : ℤ) - (Blacks.card : ℤ) := by
    unfold charge
    rw [←Finset.sum_sub_distrib]
    simp_rw [signed,Finset.sum_sub_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have union := Finset.card_union_le (W a) (W c)
  change charge P T true ≤ charge P S true+1
  by_cases two : 1 < (W a).card
  · obtain ⟨z,zB,zx⟩ := aComp two
    by_cases someWhite : 0 < (W c).card
    · have xB := cComp someWhite
      have blackTwo := Finset.one_lt_card.mpr ⟨z,zB,x,xB,zx⟩
      omega
    · have blackOne := Finset.card_pos.mpr ⟨z,zB⟩
      omega
  · by_cases someWhite : 0 < (W c).card
    · have blackOne := Finset.card_pos.mpr ⟨x,cComp someWhite⟩
      omega
    · omega

/-- The special case of a selected C--A pair and a whole next layer. -/
theorem add_selected_CA_pair_high_charge_le
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {a c : Face G} (aA : a.val ∈ A) (cC : c.val ∈ C)
    {h : ℕ} (ah : height P r (corner a) = 6*h)
    (regular : 0 < arity P r a)
    {e : Edge G} (es : sides e = {a,c}) (sel : selected P r e) :
    charge P (fun g => decide ((g = a ∨ g = c) ∨ 6*(h+1) ≤ height P r (corner g))) true ≤
      charge P (fun g => decide (6*(h+1) ≤ height P r (corner g))) true+1 := by
  have low (g : Face G) (hi : decide (6*(h+1) ≤ height P r (corner g)) = true) :
      6*h < height P r (corner g) := by have := of_decide_eq_true hi; omega
  simpa only [decide_eq_true_eq] using
    add_selected_CA_pair_charge_le P r part ac bc cc qa qb qc ra sq aA cC ah regular es sel
      (fun g => decide (6*(h+1) ≤ height P r (corner g))) low

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.add_selected_CA_pair_high_charge_le
#print axioms HeZhang.FacialMap.Sphere.Branch330.add_selected_CA_pair_charge_le
