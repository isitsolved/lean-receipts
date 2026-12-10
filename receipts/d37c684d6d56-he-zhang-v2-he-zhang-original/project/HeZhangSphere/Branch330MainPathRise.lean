import HeZhangSphere.Branch330MainPathAssemble
import HeZhangSphere.Branch330MainPathBridge
import HeZhangSphere.Branch330SaddleFreeLayers

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem main_A_not_B (part : (A ++ B ++ C).Perm G.faces) {g : Face G}
    (a : g.val ∈ A) (b : g.val ∈ B) : False :=
  ((List.pairwise_append.mp (List.pairwise_append.mp
    (part.nodup_iff.mpr (faces_nodup G))).1).2.2) _ a _ b rfl

theorem main_C_not_AB (part : (A ++ B ++ C).Perm G.faces) {g : Face G}
    (c : g.val ∈ C) : g.val ∉ A ∧ g.val ∉ B := by
  have dis := (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2
  exact ⟨fun a => dis _ (List.mem_append_left _ a) _ c rfl,
    fun b => dis _ (List.mem_append_right _ b) _ c rfl⟩

theorem main_class_B (part : (A ++ B ++ C).Perm G.faces) {g : Face G} (b : g.val ∈ B) :
    classColor A B g = 1 := by
  have na : g.val ∉ A := fun a => main_A_not_B part a b
  simp [classColor,na,b]

theorem main_class_A_iff {A B : List (List (Fin n))} {g : Face G} :
    classColor A B g = 0 ↔ g.val ∈ A := by
  classical
  unfold classColor
  split_ifs <;> simp_all <;> decide

theorem main_class_B_iff (part : (A ++ B ++ C).Perm G.faces) {g : Face G} :
    classColor A B g = 1 ↔ g.val ∈ B := by
  classical
  refine ⟨?_,main_class_B part⟩
  unfold classColor
  split_ifs <;> simp_all <;> decide

theorem main_class_C_iff (part : (A ++ B ++ C).Perm G.faces) {g : Face G} :
    classColor A B g = 2 ↔ g.val ∈ C := by
  classical
  have mem : g.val ∈ A ∨ g.val ∈ B ∨ g.val ∈ C := by
    simpa [or_assoc] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  refine ⟨?_,fun hc => by
    obtain ⟨na,nb⟩ := main_C_not_AB part hc
    simp [classColor,na,nb]⟩
  unfold classColor
  split_ifs with ha hb
  · exact fun h => ((by decide : (0 : ZMod 3) ≠ 2) h).elim
  · exact fun h => ((by decide : (1 : ZMod 3) ≠ 2) h).elim
  · exact fun _ => mem.resolve_left ha |>.resolve_left hb

theorem main_oriented_edge (Q : Bipartition G) {e : Edge G} {a b : Face G}
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    (ab : sides e = {a,b}) {i : ZMod 3} (ac : classColor A B a = i)
    (bc : classColor A B b = i+1) : tail Q e = a ∧ head Q e = b := by
  have wrong : ∀ i : ZMod 3, i ≠ i+1 ∧ i ≠ (i+1)+1 := by decide
  have inc : tail Q e ∈ sides e ∧ head Q e ∈ sides e := by rw [main_sides Q e]; simp
  rw [ab] at inc
  simp only [Finset.mem_insert, Finset.mem_singleton] at inc
  have h := step e
  rcases inc with ⟨ta|tb,ha|hb⟩
  · rw [ta,ha,ac] at h
    exact ((wrong i).1 h).elim
  · exact ⟨ta,hb⟩
  · rw [tb,ha,ac,bc] at h
    exact ((wrong i).2 h).elim
  · rw [tb,hb,bc] at h
    exact ((wrong (i+1)).1 h).elim

variable (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
include part ac bc cc qa qb qc ra sq free

/-- The non-source hole is the strict maximum of all actual corners,
at least two integer levels above the source. -/
theorem saddle_free_top_level :
    ∃ (p : Face G) (k : ℕ), p.val ∈ B ∧ p ≠ r ∧ 0 < k ∧
      height P r (corner p) = 6*(k+1) ∧
      (∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p)) ∧
      ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1 := by
  classical
  obtain ⟨p,pB,pr,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq
    (fun g => Nat.lt_of_not_ge (free (corner g)))
  have one {g : Face G} (gr : g ≠ r) (gp : g ≠ p) : arity P r g = 1 := by
    rw [slots]; simp [gr,gp]
  have positive {g : Face G} (gr : g ≠ r) : 0 < height P r (corner g) := by
    obtain ⟨v,_,lt⟩ := lower_incident_center P r gr
    omega
  have above (g : Face G) (gp : g ≠ p) : height P r (corner g) < height P r (corner p) := by
    by_cases gr : g = r
    · rw [gr,root_height]; exact positive pr
    have cap := caps P r g
    have unit := one gr gp
    have high : 0 < (highs P r g false).length := by unfold arity at unit; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos high
    obtain ⟨_,_,gt⟩ := (high_mem P r).mp hx
    exact (via_symm (single_peak_region P r slots
      (saddle_free_no_centroid_peak P r part ac bc cc qa qb qc ra sq free) gt)).1
  obtain ⟨x,_⟩ := List.exists_mem_of_length_pos
    (show 0 < r.val.length by omega)
  obtain ⟨fs,fsC,_⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange x))
  let q : Face G := ⟨fs,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [fsC]))⟩
  obtain ⟨qa',qb'⟩ := main_C_not_AB part (g := q) fsC
  have qr : q ≠ r := fun eq => qa' (eq.symm ▸ ra)
  have qp : q ≠ p := fun eq => qb' (eq.symm ▸ pB)
  have qh := positive qr
  have qlt := above q qp
  have qm := height_mod P r (corner q)
  have pm := height_mod P r (corner p)
  simp [phase] at qm pm
  let k := height P r (corner p)/6-1
  exact ⟨p,k,pB,pr,by dsimp [k]; omega,by dsimp [k]; omega,above,slots⟩

omit ac bc cc qa qb qc ra sq free in
private theorem enter_layer {Q : Bipartition G} (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    {b : Face G} (bB : b.val ∈ B) (regular : arity P r b = 1) {i : ℕ}
    (bh : height P r (corner b) = 6*(i+1)) :
    ∃ e : Edge G, (0 < load P (layerPotential P r (i+1)) e ∧
      (tail Q e).val ∈ A) ∧ head Q e = b := by
  have ports := regular_layer_ports P r regular bh
  have incoming : ∃ e : Edge G, 0 < load P (layerPotential P r (i+1)) e ∧ head Q e = b := by
    rcases orient with rfl|rfl
    · exact ports.2.exists
    · obtain ⟨e,h,_⟩ := ports.1
      exact ⟨e,by simpa using h⟩
  obtain ⟨e,pos,h⟩ := incoming
  have c := step e
  rw [h,main_class_B part bB] at c
  have zero : classColor A B (tail Q e) = 0 := by
    have rule : ∀ z : ZMod 3, 1 = z+1 → z = 0 := by decide
    exact rule _ c
  exact ⟨e,⟨pos,main_class_A_iff.mp zero⟩,h⟩

omit part ac bc cc qa qb qc ra sq free in
theorem main_tail_side (Q : Bipartition G) (e : Edge G) : tail Q e ∈ sides e := by
  rw [main_sides Q e]; simp

/-- Prescribed positive AB slots and genuine ascending arcs determine all
opened layers. This keeps the choice of slots independent from the layer construction. -/
noncomputable def saddle_free_link_layers_of_ports {Q : Bipartition G}
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    {p : Face G} {k : ℕ} (kp : 0 < k)
    (ph : height P r (corner p) = 6*(k+1))
    (above : ∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p))
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (removed : Fin k → Edge G)
    (ports : ∀ j : Fin k, (tail Q (removed j)).val ∈ A ∧ (head Q (removed j)).val ∈ B ∧
      0 < load P (layerPotential P r (j.val+1)) (removed j))
    (enter : MainArc Q r (head Q (removed ⟨0,kp⟩)))
    (leave : MainArc Q (tail Q (removed ⟨k-1,by omega⟩)) p)
    (link : ∀ (i : ℕ) (hi : i+1 < k),
      MainArc Q (tail Q (removed ⟨i,by omega⟩)) (head Q (removed ⟨i+1,hi⟩))) :
    LayerLinks P Q r p k := by
  classical
  have pr : p ≠ r := by intro eq; rw [eq,root_height] at ph; omega
  have rOnly (g : Face G) (gh : height P r (corner g) = 0) : g = r := by
    exact Classical.byContradiction (fun ne => by
      obtain ⟨v,_,lt⟩ := lower_incident_center P r ne
      omega)
  have topOnly (g : Face G) (gh : height P r (corner g) = 6*(k+1)) : g = p := by
    exact Classical.byContradiction (fun ne => by have lt := above g ne; omega)
  have ub (g : Face G) : height P r (corner g) ≤ 6*(k+1) := by
    by_cases gp : g = p
    · simp [gp,ph]
    · have := above g gp; omega
  have reg (i : Fin k) (g : Face G) (gg : height P r (corner g) = 6*(i.val+1)) :
      arity P r g = 1 := by
    have gr : g ≠ r := by intro e; rw [e,root_height] at gg; omega
    have gp : g ≠ p := by intro e; rw [e,ph] at gg; have := i.isLt; omega
    simp [slots,gr,gp]
  have opening (j : Fin k) : OrientedOpenedLayer P Q r (j.val+1) (removed j) := by
    let l := Classical.choice (saddle_free_open_layer P r part ac bc cc qa qb qc ra sq free _
      (reg j) _ (ports j).2.2)
    exact Classical.choice (l.oriented orient)
  exact ⟨kp,pr,root_height P r,ph,ub,rOnly,topOnly,removed,opening,enter,leave,link⟩

/-- Open all positive layers using a given upward root port. At every
subsequent layer the removed edge is the unique incoming edge at the
chosen new B entry, and its A tail supplies the next ascending edge. -/
theorem saddle_free_link_layers_from {Q : Bipartition G}
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ d, classColor A B (head Q d) = classColor A B (tail Q d) + 1)
    {p b₀ : Face G} {k : ℕ} (pr : p ≠ r) (kp : 0 < k)
    (ph : height P r (corner p) = 6*(k+1))
    (above : ∀ g : Face G, g ≠ p → height P r (corner g) < height P r (corner p))
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (bB : b₀.val ∈ B) (bh : height P r (corner b₀) = 6) (rb : MainArc Q r b₀) :
    ∃ data : LayerLinks P Q r p k, head Q (data.removed ⟨0,kp⟩) = b₀ ∧
      ∀ j : Fin k, (tail Q (data.removed j)).val ∈ A ∧ (head Q (data.removed j)).val ∈ B ∧
        0 < load P (layerPotential P r (j.val+1)) (data.removed j) := by
  classical
  have reg {i : ℕ} (i0 : 0 < i) (ik : i ≤ k) (g : Face G) (gg : height P r (corner g) = 6*i) :
      arity P r g = 1 := by
    have gr : g ≠ r := by
      intro e; rw [e,root_height] at gg; omega
    have gp : g ≠ p := by
      intro e; rw [e,ph] at gg; omega
    simp [slots,gr,gp]
  have edgeFor {i : ℕ} (ik : i < k) {b : Face G}
      (bB : b.val ∈ B) (bh : height P r (corner b) = 6*(i+1)) :
      ∃ e : Edge G, (0 < load P (layerPotential P r (i+1)) e ∧ (tail Q e).val ∈ A) ∧
        (head Q e).val ∈ B ∧ head Q e = b := by
    obtain ⟨e,ep,eh⟩ := enter_layer P r part orient step bB (reg (by omega) (by omega) b bh) bh
    exact ⟨e,ep,by rw [eh]; exact bB,eh⟩
  let Exit (i : ℕ) := {e : Edge G // (0 < load P (layerPotential P r (i+1)) e ∧
    (tail Q e).val ∈ A) ∧ (head Q e).val ∈ B}
  let output (i : ℕ) (h : i < k) (b : Face G) (col : b.val ∈ B)
      (lev : height P r (corner b) = 6*(i+1)) : Exit i :=
    ⟨Classical.choose (edgeFor h col lev),(Classical.choose_spec (edgeFor h col lev)).1,
      (Classical.choose_spec (edgeFor h col lev)).2.1⟩
  have outputHead (i : ℕ) (h : i < k) (b : Face G) (col : b.val ∈ B)
      (lev : height P r (corner b) = 6*(i+1)) : head Q (output i h b col lev).val = b :=
    (Classical.choose_spec (edgeFor h col lev)).2.2
  have up (i : ℕ) {a : Face G} (aA : a.val ∈ A) (ah : height P r (corner a) = 6*i) :
      ∃ b : Face G, b.val ∈ B ∧ height P r (corner b) = 6*(i+1) ∧ MainArc Q a b := by
    obtain ⟨b,e,bB,ab,bh⟩ := saddle_free_AB_rise P r part ac bc cc qa qb qc ra sq free aA
    have colA : classColor A B a = 0 := main_class_A_iff.mpr aA
    have colB : classColor A B b = (0 : ZMod 3)+1 := by simp [main_class_B part bB]
    obtain ⟨ta,hb⟩ := main_oriented_edge Q step ab colA colB
    exact ⟨b,bB,by omega,e,ta,hb⟩
  have exitHeight {i : ℕ} (e : Exit i) : height P r (corner (tail Q e.val)) = 6*(i+1) :=
    positive_arc_layer P r _ e.property.1.1 _ (main_tail_side Q e.val)
  let after (i : ℕ) (hi : i+1 < k) (exit : Exit i) : Exit (i+1) :=
    let rise := up (i+1) exit.property.1.2 (exitHeight exit)
    output _ hi rise.choose rise.choose_spec.1 rise.choose_spec.2.1
  have afterLink (i : ℕ) (hi : i+1 < k) (exit : Exit i) :
      MainArc Q (tail Q exit.val) (head Q (after i hi exit).val) := by
    dsimp only [after]
    let rise := up (i+1) exit.property.1.2 (exitHeight exit)
    rw [outputHead _ hi rise.choose rise.choose_spec.1 rise.choose_spec.2.1]
    exact rise.choose_spec.2.2
  let walk := Nat.rec (motive := fun i => i < k → Exit i)
    (fun h => output 0 h b₀ bB (by simpa using bh))
    (fun i next h => after i h (next (by omega)))
  let removed (j : Fin k) := (walk j.val j.isLt).val
  have starter : head Q (removed ⟨0,kp⟩) = b₀ := by
    simpa only [removed,walk] using (outputHead 0 kp b₀ bB (by simpa using bh))
  have link (i : ℕ) (hi : i+1 < k) :
      MainArc Q (tail Q (removed ⟨i,by omega⟩)) (head Q (removed ⟨i+1,hi⟩)) := by
    simpa only [removed,walk] using (afterLink i hi (walk i (by omega)))
  let last := walk (k-1) (by omega)
  have goal := up (k-1+1) last.property.1.2 (exitHeight last)
  obtain ⟨target,_,th,reach⟩ := goal
  have tp : target = p := by
    exact Classical.byContradiction (fun ne => by have lt := above target ne; omega)
  have leave : MainArc Q (tail Q (removed ⟨k-1,by omega⟩)) p := tp ▸ reach
  have ports (j : Fin k) : (tail Q (removed j)).val ∈ A ∧ (head Q (removed j)).val ∈ B ∧
      0 < load P (layerPotential P r (j.val+1)) (removed j) := by
    have h := (walk j.val j.isLt).property
    exact ⟨h.1.2,h.2,h.1.1⟩
  have enter : MainArc Q r (head Q (removed ⟨0,kp⟩)) := starter.symm ▸ rb
  let d := saddle_free_link_layers_of_ports P r part ac bc cc qa qb qc ra sq free orient
    kp ph above slots removed ports enter leave link
  exact ⟨d,starter,ports⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_top_level
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_link_layers_of_ports
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_link_layers_from
