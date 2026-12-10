import HeZhangSphere.Branch411DoubleTopSplit
import HeZhangSphere.Branch222TerminalGap

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch330 Branch600 Seam Disk
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem doubleTop_mem_high {s h} (cut : BoundaryAt s (level P r) h) {t x}
    (side : s t = !s r) (xt : x ∈ t.val) (tall : 6*h < height P r (corner t))
    (hi : height P r (corner t) < height P r (center x)) :
    highShore P r s h x = true := by
  have rem := height_mod P r (corner t)
  simp only [phase] at rem
  have lev : h < level P r x := by unfold level; omega
  classical exact decide_eq_true ⟨lev,side ▸ strict_off_level cut lev.ne' xt⟩

private theorem doubleTop_shore_path {s h t} (top : height P r (corner t) = 6*(h+1))
    {x y : {v : Fin n // highShore P r s h v = true}}
    (path : (shoreGraph G (highShore P r s h)).Reachable x y) :
    Via (fun v => height P r (corner t) < height P r v) (center x.val) (center y.val) := by
  classical
  have above (v : {v : Fin n // highShore P r s h v = true}) :
      height P r (corner t) < height P r (center v.val) := by
    have lev := (of_decide_eq_true v.property).1
    have rem := height_mod P r (center v.val)
    cases c : P.part v.val <;> simp only [phase,c,Bool.false_eq_true,if_false,if_true] at rem <;>
      unfold level at lev <;> omega
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact ⟨above _, .refl⟩
  | @cons a b c adj walk ih =>
    exact ⟨above a,(Relation.ReflTransGen.single ⟨Spoke.across adj,above a,above b⟩).trans ih.2⟩

theorem doubleTop_black_crossings {s h} (cut : BoundaryAt s (level P r) h)
    (e : Dart G) (inR : e ∈ crossings (G := G) (highShore P r s h)) :
    P.part e.val.1 = false := by
  have nonneg (e : Edge G) : 0 ≤ load P (initial P r) e := by
    unfold initial; rw [height_load]; split <;> norm_num
  have bc (e : Edge G) (d : s (left G e) ≠ s (right G e)) :
      initial P r (src G e) = (h : ℚ) ∧ initial P r (dst G e) = (h : ℚ) := by
    obtain ⟨le,ri⟩ := cut e d
    simp [initial,le,ri]
  have hi (v : Fin n) : highShore P r s h v = true ↔
      (h : ℚ) < initial P r v ∧ Strict s (!s r) v := by
    have levelEq : h < level P r v ↔ (h : ℚ) < (level P r v : ℚ) := by exact_mod_cast Iff.rfl
    classical simp only [highShore,highPart,decide_eq_true_eq,initial,levelEq]
  exact rational_high_gate P (initial P r) _ s (!s r) nonneg bc _ hi e inR

/-- At the first band under the double saddle, the narrow high wedge on
a nine-edge shore is a singleton and the other component has six gates. -/
theorem doubleTop_shore {s h t x c a b} (cut : BoundaryAt s (level P r) h)
    (top : height P r (corner t) = 6*(h+1)) (side : s t = !s r)
    (narrow : HighWedge P r t x)
    (ct : c ∈ t.val) (white : P.part c = true)
    (cHigh : height P r (corner t) < height P r (center c))
    (ca : Touch t.val c a) (cb : Touch t.val c b) (ab : a ≠ b)
    (nine : boundaryLength (G := G) (highShore P r s h) = 9)
    (outside : ∃ v, highShore P r s h v = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    highShore P r s h x = true ∧
    ∃ T : Fin n → Bool, (∀ v, highShore P r s h v = true ↔ v = x ∨ T v = true) ∧
      T x = false ∧ (∀ v, T v = true → v ∉ G.neighbors x) ∧
      boundaryLength (G := G) T = 6 ∧ (shoreGraph G T).Preconnected := by
  classical
  let R := highShore P r s h
  have lower : 6*h < height P r (corner t) := by omega
  have xc : x ≠ c := fun e => by simp [←e,narrow.black] at white
  have caAdj := touch_adj (List.mem_toFinset.mp t.property) ca
  have cbAdj := touch_adj (List.mem_toFinset.mp t.property) cb
  have aBlack : P.part a = false := by simp [P.cross _ _ caAdj,white]
  have bBlack : P.part b = false := by simp [P.cross _ _ cbAdj,white]
  have aHigh := white_high_black_high P r (G.symmetric _ _ caAdj) aBlack cHigh (touch_ends ca).2 ct
  have bHigh := white_high_black_high P r (G.symmetric _ _ cbAdj) bBlack cHigh (touch_ends cb).2 ct
  have xa : x ≠ a := by
    intro e; subst a
    exact Nat.lt_asymm cHigh (narrow.low c ca.symm)
  have xb : x ≠ b := by
    intro e; subst b
    exact Nat.lt_asymm cHigh (narrow.low c cb.symm)
  have ac : a ≠ c := Ne.symm (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp t.property) ca)))
  have bc : b ≠ c := Ne.symm (unequal G (dartOf G (touch_adj (List.mem_toFinset.mp t.property) cb)))
  have rx : R x = true := doubleTop_mem_high P r cut side narrow.onFace lower narrow.high
  have rc : R c = true := doubleTop_mem_high P r cut side ct lower cHigh
  have ra : R a = true := doubleTop_mem_high P r cut side (touch_ends ca).2 lower aHigh
  have rb : R b = true := doubleTop_mem_high P r cut side (touch_ends cb).2 lower bHigh
  have sz : 4 ≤ (vertices R).card := by
    have sub : ({x,c,a,b} : Finset (Fin n)) ⊆ vertices R := by
      intro v mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp [vertices,rx,rc,ra,rb]
    have count : ({x,c,a,b} : Finset (Fin n)).card = 4 := by
      simp [Finset.card_insert_of_not_mem,xc,xa,xb,ac.symm,bc.symm,ab]
    exact count ▸ Finset.card_le_card sub
  have noPath : ¬(shoreGraph G R).Reachable ⟨x,rx⟩ ⟨c,rc⟩ :=
    fun p => doubleTop_wedge_split P r narrow ct cHigh xc (doubleTop_shore_path P r top p)
  have disc : ¬(shoreGraph G R).Preconnected := fun connected => noPath (connected ⟨x,rx⟩ ⟨c,rc⟩)
  rcases monochrome_nine_components P R (doubleTop_black_crossings P r cut) nine.le outside sz disc with
    three|⟨u,T,shape,ut,iso,six,conn⟩
  · exact False.elim (noThree three)
  have cu : c ≠ u := by
    intro eq; subst u
    have atA := (shape a).mp ra
    exact iso a (atA.resolve_left ac) (touch_adj (List.mem_toFinset.mp t.property) ca)
  have eq : x = u := by
    apply Classical.byContradiction
    intro neq
    obtain ⟨walk⟩ := conn ⟨x,(shape x).mp rx |>.resolve_left neq⟩ ⟨c,(shape c).mp rc |>.resolve_left cu⟩
    have incl (v : {v : Fin n // T v = true}) : R v.val = true := (shape v.val).mpr (.inr v.property)
    let hom : shoreGraph G T →g shoreGraph G R :=
      ⟨fun v => ⟨v.val,incl v⟩,fun adj => adj⟩
    exact noPath ⟨walk.map hom⟩
  subst u
  exact ⟨rx,T,shape,ut,iso,six,conn⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_shore
