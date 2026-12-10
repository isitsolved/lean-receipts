import HeZhangSphere.Branch330MainPathLayerOrder
import HeZhangSphere.RimMatching
import HeZhangSphere.EarProfile
import HeZhangSphere.SixCovered
import HeZhangSphere.Branch222ThirdPort

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G} {A B C : List (List (Fin n))}

set_option maxHeartbeats 580000 in
/-- The A-to-B exit at the next corner of an actual source ray has
an entry edge from the previous A corner. This permits prescribed
main-path ports along a chosen ray. -/
theorem arrival_main_path_step
    (part : (A ++ B ++ C).Perm G.faces)
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {a d : Face G} {b w : Fin n} {h : ℕ}
    (aA : a.val ∈ A) (dA : d.val ∈ A) (dReg : arity P r d = 1)
    (aH : height P r (corner a) = 6*h)
    (fan : Fan P r a b) (ray : Arrival P r a b d w) :
    ∃ (e : Edge G) (g : Face G), g.val ∈ B ∧
      0 < load P (layerPotential P r (h+1)) e ∧ tail Q e = d ∧ head Q e = g ∧
      atVertex w e ∧ MainArc Q a g := by
  classical
  have lev : height P r (corner d) = 6*(h+1) := by rw [ray.unitRise,aH]; omega
  have wOld : level P r w = h := by
    have val := (Branch411.arrival_levels P r fan ray).2.1
    rw [aH] at val
    omega
  obtain ⟨i,j,ij,wi,wj⟩ := two_neighbors (List.mem_toFinset.mp d.property) ray.wedge.1
  have edge {x : Fin n} (tx : Touch d.val w x) :
      ∃ e : Edge G, e.val.val = FacialMap.edge w x ∧ atVertex w e ∧
        0 < load P (layerPotential P r (h+1)) e ∧ d ∈ sides e := by
    have adj := touch_adj (List.mem_toFinset.mp d.property) tx
    let e := undirected (dartOf G adj)
    have pair : e.val.val = FacialMap.edge w x := edge_pair _
    have pos : h+1 ≤ level P r x := by
      have hi := ray.wedge.2.2.2 x tx
      rw [lev] at hi
      unfold level
      omega
    have ends : (src G e = w ∧ dst G e = x) ∨ (src G e = x ∧ dst G e = w) := by
      unfold src dst
      rw [pair]
      unfold FacialMap.edge
      split <;> simp
    have hit : 0 < load P (layerPotential P r (h+1)) e := by
      rw [layer_load]
      have small : ¬h+1 ≤ level P r w := by omega
      rcases ends with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> simp [pos,small]
    rcases ends with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨e,pair,.inl u,hit,Disk.touch_has_side (by rw [u,v]; exact tx)⟩
    · exact ⟨e,pair,.inr v,hit,Disk.touch_has_side (by rw [u,v]; exact tx.symm)⟩
  obtain ⟨e₀,eq₀,at₀,ep₀,side₀⟩ := edge wi
  obtain ⟨e₁,eq₁,at₁,ep₁,side₁⟩ := edge wj
  have edges : e₀ ≠ e₁ := by
    intro same
    have eq := eq₀.symm.trans ((congrArg (fun e : Edge G => e.val.val) same).trans eq₁)
    apply ij
    unfold FacialMap.edge at eq
    split at eq <;> split at eq <;> simp_all
  have ports := regular_layer_ports P r dReg lev
  have inp : ∃! e : Edge G, 0 < load P (layerPotential P r (h+1)) e ∧ head Q e = d := by
    rcases orient with rfl|rfl
    · exact ports.2
    · simpa using ports.1
  have exit : ∃ e : Edge G, atVertex w e ∧ 0 < load P (layerPotential P r (h+1)) e ∧ tail Q e = d := by
    have turn₀ : tail Q e₀ = d ∨ head Q e₀ = d := by simpa [main_sides Q e₀,eq_comm] using side₀
    have turn₁ : tail Q e₁ = d ∨ head Q e₁ = d := by simpa [main_sides Q e₁,eq_comm] using side₁
    rcases turn₀ with out|in'
    · exact ⟨e₀,at₀,ep₀,out⟩
    rcases turn₁ with out|in''
    · exact ⟨e₁,at₁,ep₁,out⟩
    · exact False.elim (edges (inp.unique ⟨ep₀,in'⟩ ⟨ep₁,in''⟩))
  obtain ⟨e,atW,hit,ed⟩ := exit
  let g := head Q e
  have gColor : classColor A B g = 1 := by
    change classColor A B (head Q e) = 1
    rw [step e,ed,(main_class_A_iff (B := B)).mpr dA,zero_add]
  have gB := (main_class_B_iff part).mp gColor
  have dg : d ≠ g := fun eq => main_A_not_B part dA (eq.symm ▸ gB)
  have wg : w ∈ g.val := by
    obtain ⟨left,right⟩ := side_contains (show head Q e ∈ sides e from by rw [main_sides Q e]; simp)
    rcases atW with atW|atW
    · exact atW ▸ left
    · exact atW ▸ right
  have bg : b ∈ g.val :=
    other_corners_shared (G.symmetric _ _ ray.across) ray.wedge.1 ray.leftNew wg dg.symm
  have ag : a ≠ g := fun eq => main_A_not_B part aA (eq.symm ▸ gB)
  obtain ⟨f,_,sidesAG⟩ := incident_dual_edge fan.2.1 bg ag
  have ac : classColor A B a = 0 := (main_class_A_iff (B := B)).mpr aA
  obtain ⟨fa,fg⟩ := main_oriented_edge Q step sidesAG ac (by simpa [ac] using gColor)
  exact ⟨e,g,gB,hit,ed,rfl,atW,f,fa,fg⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.arrival_main_path_step

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {P : Bipartition G} {r : Face G} {A B C : List (List (Fin n))}

/-- The A face incident to an actual full ear is its low-wedge corner,
including when the ray terminates at that face. -/
theorem full_ear_A_wedge (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) {q : Face G} {v : Fin n} {h : ℕ}
    (qa : q.val ∈ A) (vq : v ∈ q.val) (ear : FullEar P r h v) :
    LowWedge P r q v := by
  classical
  obtain ⟨vw,vh,faceHeight⟩ := ear
  refine ⟨vq,vw,by have := faceHeight q vq; omega,?_⟩
  intro u touch
  by_contra low
  have vu := touch_adj (List.mem_toFinset.mp q.property) touch
  have uv := G.symmetric _ _ vu
  have ub : P.part u = false := by simp [P.cross _ _ vu,vw]
  have uq := (touch_ends touch).2
  have uh := height_of_radius P r uq
  have qu := faceHeight q vq
  simp [phase,ub,qu] at uh
  have baseHeight : height P r (center u) + 4 = 6*h := by omega
  obtain ⟨a,ua,al⟩ := black_has_low_corner P r ub
  have aheight : height P r (corner a)+6 = 6*h := by
    have rem := height_mod P r (corner a)
    simp [phase] at rem
    omega
  have va : v ∉ a.val := fun va => by have := faceHeight a va; omega
  have fan : Fan P r a u := ⟨ub,ua,fun g ug ga => by
    have vh := faceHeight g (other_corners_shared uv ua va ug ga)
    omega⟩
  let col := classColor (G := G) A B
  have coloring := classColor_proper part ac bc cc
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨i,ui⟩ := L.neighbors u vu
  let d := L.face i
  have vd : v ∈ d.val := L.incident i
  have ud : u ∉ d.val := by
    intro on
    have mem : L.nbr i ∈ (L.face i).val := ui ▸ on
    exact ((Branch222.neighbor_on_corner L i i).mp mem) rfl
  have colorA := fan_root_color P r col coloring fan
  have matchD := Disk.opposite_corner_color col coloring uv ua va vd ud
  have colorQ : col q = col r := ((main_class_A_iff (B := B)).mpr qa).trans
    ((main_class_A_iff (B := B)).mpr ra).symm
  have eq : d = q := around_distinct G col coloring vd vq (matchD.symm.trans (colorA.trans colorQ.symm))
  exact ud (eq.symm ▸ uq)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.full_ear_A_wedge
