import HeZhangSphere.Branch330MainPathWedgePre
import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Disk
variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G} {A B C : List (List (Fin n))}

private theorem incident_to_other {e : Edge G} {x : Fin n} (hx : atVertex x e) :
    ∃ y ∈ G.neighbors x,
      (src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x) := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases hx with h|h
  · exact ⟨dst G e,h ▸ adj,.inl ⟨h,rfl⟩⟩
  · exact ⟨src G e,h ▸ G.symmetric _ _ adj,.inr ⟨rfl,h⟩⟩

private theorem positive_layer_between {e : Edge G} {x y : Fin n} {h : ℕ}
    (ends : (src G e = x ∧ dst G e = y) ∨ (src G e = y ∧ dst G e = x))
    (low : level P r x < h) (high : h ≤ level P r y) :
    0 < load P (layerPotential P r h) e := by
  have notLow : ¬h ≤ level P r x := not_le_of_gt low
  rcases ends with ⟨s,t⟩|⟨s,t⟩ <;> rw [layer_load,s,t] <;> simp [notLow,high]

theorem selected_in_at_wedge
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {g : Face G} {b : Fin n} {h : ℕ} (lev : height P r (corner g) = 6*(h+1))
    (reg : arity P r g = 1) (wedge : HighWedge P r g b)
    {e : Edge G} (hit : 0 < load P (layerPotential P r (h+1)) e) (eg : head Q e = g) :
    atVertex b e := by
  have high : h+1 ≤ level P r b := by
    have hi := wedge.high
    unfold level
    omega
  obtain ⟨i,j,ij,bi,bj⟩ := two_neighbors (List.mem_toFinset.mp g.property) wedge.onFace
  have edge {w : Fin n} (tw : Touch g.val b w) :
      ∃ d : Edge G, d.val.val = FacialMap.edge b w ∧ atVertex b d ∧
        0 < load P (layerPotential P r (h+1)) d ∧ g ∈ sides d := by
    have adj := touch_adj (List.mem_toFinset.mp g.property) tw
    let d := undirected (dartOf G adj)
    have pair : d.val.val = FacialMap.edge b w := edge_pair _
    have low : level P r w < h+1 := by
      have lo := wedge.low w tw
      unfold level
      omega
    have ends : (src G d = w ∧ dst G d = b) ∨ (src G d = b ∧ dst G d = w) := by
      unfold src dst
      rw [pair]
      unfold FacialMap.edge
      split <;> simp
    have pos := positive_layer_between ends low high
    rcases ends with ⟨s,t⟩|⟨s,t⟩
    · exact ⟨d,pair,.inr t,pos,Disk.touch_has_side (by rw [s,t]; exact tw.symm)⟩
    · exact ⟨d,pair,.inl s,pos,Disk.touch_has_side (by rw [s,t]; exact tw)⟩
  obtain ⟨e₁,eq₁,be₁,h₁,s₁⟩ := edge bi
  obtain ⟨e₂,eq₂,be₂,h₂,s₂⟩ := edge bj
  have ne : e₁ ≠ e₂ := by
    intro same
    have eq := eq₁.symm.trans ((congrArg (fun d : Edge G => d.val.val) same).trans eq₂)
    apply ij
    unfold FacialMap.edge at eq
    split at eq <;> split at eq <;> simp_all
  have ports := regular_layer_ports P r reg lev
  have splitPorts :
      (∃! d : Edge G, 0 < load P (layerPotential P r (h+1)) d ∧ tail Q d = g) ∧
      (∃! d : Edge G, 0 < load P (layerPotential P r (h+1)) d ∧ head Q d = g) := by
    rcases orient with rfl|rfl
    · exact ports
    · simpa using ports.symm
  have t₁ : tail Q e₁ = g ∨ head Q e₁ = g := by simpa [main_sides Q e₁,eq_comm] using s₁
  have t₂ : tail Q e₂ = g ∨ head Q e₂ = g := by simpa [main_sides Q e₂,eq_comm] using s₂
  rcases t₁ with out₁|in₁
  · rcases t₂ with out₂|in₂
    · exact False.elim (ne (splitPorts.1.unique ⟨h₁,out₁⟩ ⟨h₂,out₂⟩))
    · exact (splitPorts.2.unique ⟨h₂,in₂⟩ ⟨hit,eg⟩) ▸ be₂
  · exact (splitPorts.2.unique ⟨h₁,in₁⟩ ⟨hit,eg⟩) ▸ be₁

private theorem no_short_closed_rim {g : Face G} (six : g.val.length = 6) {x y z w : Fin n}
    (xy : Touch g.val x y) (yz : Touch g.val y z) (zw : Touch g.val z w) (wx : Touch g.val w x)
    (xz : x ≠ z) (yw : y ≠ w) : False := by
  classical
  let S := ({x,y,z,w} : Finset (Fin n))
  let R (v : Fin n) := decide (v ∈ S)
  have closed {u v} (inS : u ∈ S) (edge : Touch g.val u v) : v ∈ S := by
    rcases (show u = x ∨ u = y ∨ u = z ∨ u = w by simpa [S] using inS) with rfl|rfl|rfl|rfl
    · rcases Disk.two_rim_options xy wx.symm yw edge with rfl|rfl <;> simp [S]
    · rcases Disk.two_rim_options xy.symm yz xz edge with rfl|rfl <;> simp [S]
    · rcases Disk.two_rim_options yz.symm zw yw edge with rfl|rfl <;> simp [S]
    · rcases Disk.two_rim_options wx zw.symm xz edge with rfl|rfl <;> simp [S]
  have pure : g ∉ mixedFaces G R := by
    intro member
    obtain ⟨d,hd,a,b⟩ := mixed_iff_exit.mp member
    exact (of_decide_eq_false b) (closed (of_decide_eq_true a) (Or.inl hd))
  have sub : g.val.toFinset ⊆ S := fun v hv => of_decide_eq_true ((pure_same pure
    (List.mem_toFinset.mp hv) (touch_ends xy).1).trans (by simp [R,S]))
  have le := Finset.card_le_card sub
  have limit : S.card ≤ 4 := by
    have := Finset.card_insert_le x ({y,z,w} : Finset _)
    have := Finset.card_insert_le y ({z,w} : Finset _)
    have := Finset.card_insert_le z ({w} : Finset _)
    simp only [Finset.card_singleton] at *
    unfold S
    omega
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp g.property)).1,six] at le
  omega

private theorem rim_crossing_white {g : Face G} {u b v w : Fin n}
    (uB : P.part u = false) (bB : P.part b = false) (ub : u ≠ b)
    (uv : Touch g.val u v) (bv : Touch g.val b v) (wG : w ∈ g.val)
    (wW : P.part w = true) (bw : ¬Touch g.val b w) :
    Touch g.val u w := by
  classical
  have gm := List.mem_toFinset.mp g.property
  have white {x y : Fin n} (xb : P.part x = false) (t : Touch g.val x y) : P.part y = true :=
    by simp [P.cross _ _ (touch_adj gm t),xb]
  obtain ⟨i,j,ij,bi,bj⟩ := two_neighbors gm (touch_ends bv).1
  obtain ⟨t,tv,bt⟩ : ∃ t, t ≠ v ∧ Touch g.val b t := by
    by_cases eq : i = v
    · exact ⟨j,fun jv => ij (eq.trans jv.symm),bj⟩
    · exact ⟨i,eq,bi⟩
  have wt : w ≠ t := fun eq => bw (eq.symm ▸ bt)
  have wv : w ≠ v := fun eq => bw (eq.symm ▸ bv)
  have count := face_whites P g
  have many : 3 ≤ (g.val.filter P.part).length := by
    have le := packing_length [v,t,w] (g.val.filter P.part)
      (by simp [tv.symm,wv.symm,wt.symm])
      (by simp [(touch_ends bv).2,(touch_ends bt).2,wG,white bB bv,white bB bt,wW])
    simpa using le
  have six : g.val.length = 6 := by rcases (G.facial _ gm).2 with h|h <;> omega
  obtain ⟨i,j,ij,ui,uj⟩ := two_neighbors gm (touch_ends uv).1
  obtain ⟨y,yv,uy⟩ : ∃ y, y ≠ v ∧ Touch g.val u y := by
    by_cases eq : i = v
    · exact ⟨j,fun jv => ij (eq.trans jv.symm),uj⟩
    · exact ⟨i,eq,ui⟩
  have yt : y ≠ t := fun eq => no_short_closed_rim six uv bv.symm bt
    (eq ▸ uy).symm ub tv.symm
  have eq : y = w := by
    by_contra yw
    have le := packing_length [v,t,w,y] (g.val.filter P.part)
      (by simp [tv.symm,wv.symm,wt.symm,yv.symm,yt.symm,Ne.symm yw])
      (by simp [(touch_ends bv).2,(touch_ends bt).2,wG,(touch_ends uy).2,
        white bB bv,white bB bt,wW,white uB uy])
    simp at le
    omega
  exact eq ▸ uy

/-- Transport the AB port one layer backwards through the actual A and B
rhombi. In particular the preceding AB arc has the preceding high B wedge
as its head. -/
theorem arrival_inward_preceding_port
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {a d g q : Face G} {u v b x w : Fin n} {h : ℕ}
    (aA : a.val ∈ A) (dA : d.val ∈ A) (gB : g.val ∈ B)
    (ah : height P r (corner a) = 6*h) (reg : arity P r g = 1)
    (fan : Fan P r a u) (arr : Arrival P r a u d v)
    (high : HighWedge P r g b) (prev : Inward P r q g x w)
    {e : Edge G} (pos : 0 < load P (layerPotential P r (h+1)) e)
    (tailD : tail Q e = d) (headG : head Q e = g) (atV : atVertex v e) :
    q.val ∈ B ∧ MainLayerArc P Q r h a q := by
  have lev := positive_arc_layer P r _ pos _ (show g ∈ sides e by rw [main_sides Q e,headG]; simp)
  have atB := selected_in_at_wedge orient lev reg high pos headG
  have gs : g ∈ sides e := by rw [main_sides Q e,headG]; simp
  have vg : v ∈ g.val := by
    obtain ⟨s,t⟩ := side_contains gs
    exact atV.elim (fun u => u ▸ s) (fun u => u ▸ t)
  have dNeG : g ≠ d := fun eq => main_A_not_B part dA (eq ▸ gB)
  have vu := G.symmetric _ _ arr.across
  have ug := other_corners_shared vu arr.wedge.1 arr.leftNew vg dNeG
  have vb : v ≠ b := by
    intro eq
    have col := arr.wedge.2.1
    rw [eq,high.black] at col
    contradiction
  have rim := Disk.face_touch_of_side gs
  have bv : Touch g.val b v := by
    rcases atB with s|t <;> rcases atV with i|j
    · exact (vb (i.symm.trans s)).elim
    · exact s ▸ j ▸ rim
    · exact t ▸ i ▸ rim.symm
    · exact (vb (j.symm.trans t)).elim
  have uB : P.part u = false := fan.1
  have uNeB : u ≠ b := by
    intro eq
    have band := (Branch411.arrival_levels P r fan arr).1
    have bH := high.high
    rw [ah] at band
    rw [eq] at band
    unfold level at band
    omega
  have uv : Touch g.val u v := Disk.facial_induced arr.across ug vg
  have bw : ¬Touch g.val b w := fun touch => Nat.lt_asymm high.high (prev.flankLow _ touch.symm)
  have uw := rim_crossing_white uB high.black uNeB uv bv prev.target prev.white bw
  have notX := ((prev.tips P r g).2.mpr rfl).2
  have wx := G.symmetric _ _ prev.across
  have wg {t : Face G} (wt : w ∈ t.val) (tg : t ≠ g) : x ∈ t.val :=
    other_corners_shared wx prev.target notX wt tg
  obtain ⟨m,l,ml,um,wm,ul,wl⟩ :=
    edge_faces (touch_adj (List.mem_toFinset.mp g.property) uw)
  obtain ⟨t,ut,wt,tg⟩ : ∃ t : Face G, u ∈ t.val ∧ w ∈ t.val ∧ t ≠ g := by
    by_cases eq : m = g
    · exact ⟨l,ul,wl,eq ▸ ml.symm⟩
    · exact ⟨m,um,wm,eq⟩
  have xt := wg wt tg
  have ht := wedge_corners P r prev.start xt
  have rise := prev.rise
  have ta : t = a := by
    by_contra ne
    have up := fan.2.2 t ut ne
    omega
  have xa : x ∈ a.val := ta ▸ xt
  have qColor := prev.same_color P r (classColor A B) (classColor_proper part ac bc cc)
  have qB := (main_class_B_iff part).mp (qColor.trans (main_class_B part gB))
  have aq : a ≠ q := fun eq => main_A_not_B part aA (eq.symm ▸ qB)
  obtain ⟨f,xf,fs⟩ := incident_dual_edge xa prev.start.onFace aq
  have notW := ((prev.tips P r q).1.mpr rfl).2
  obtain ⟨y,xy,ends⟩ := incident_to_other xf
  have yq : y ∈ q.val := by
    obtain ⟨l,m⟩ := side_contains (show q ∈ sides f by rw [fs]; simp)
    exact ends.elim (fun z => z.2 ▸ m) (fun z => z.1 ▸ l)
  have oldLeg := prev.blackLegs y xy (fun eq => notW (eq ▸ yq))
  have xLevel := (prev.band P r).1
  have xh : level P r x = h := by rw [lev] at rise; omega
  have gain := positive_layer_between (P := P) (r := r)
    (ends.elim (fun ⟨s,t⟩ => Or.inr ⟨s,t⟩) (fun ⟨s,t⟩ => Or.inl ⟨s,t⟩))
    (show level P r y < h by omega) (show h ≤ level P r x by omega)
  obtain ⟨fa,fq⟩ := main_oriented_edge Q step fs (main_class_A_iff.mpr aA)
    (by simpa using main_class_B part qB)
  exact ⟨qB,f,gain,fa,fq⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.rim_crossing_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.arrival_inward_preceding_port
#print axioms HeZhang.FacialMap.Sphere.Branch330.selected_in_at_wedge
