import HeZhangSphere.Split222SimultaneousOmission
import HeZhangSphere.Branch222FractionalCutLowTrace
import HeZhangSphere.Sprint222CommonLowInterval
import HeZhangSphere.Branch222FractionalCutObstruction

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private adjacent_old_levels from HeZhangSphere.Sprint222CommonLowInterval

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An upper half-walk whose edges all touch an endpoint removes
old support only at its terminal corner. -/
theorem RelayWalk.selected_at_upper_half_terminal
    {c : Face G → ZMod 3} {j : ZMod 3} (jne : j ≠ 0)
    {p q : Face G} (p0 : c p = 0) {vs es}
    (walk : RelayWalk P r c 0 j p q vs es) (nd : vs.Nodup)
    (ends : ∀ e ∈ es, p ∈ sides e ∨ q ∈ sides e)
    {e : Edge G} (on : e ∈ es) (sel : selected P r e) :
    q ∈ sides e := by
  obtain ⟨k,lt,atK⟩ := List.mem_iff_getElem.mp on
  have hit : es[k]? = some e := (List.getElem?_eq_getElem lt).trans (congrArg some atK)
  obtain ⟨a,b,ha,hb,side,tag⟩ := walk.edge_slot P r hit
  rcases tag with ⟨_,_,un⟩|⟨aj,_,_⟩
  · exact False.elim (un sel)
  rcases ends e on with hp|hq
  · rw [side] at hp
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hp : p = a ∨ p = b) with eq|eq
    · exact False.elim (jne (aj.symm.trans (eq ▸ p0)))
    have hstart : vs[0]? = some p := by cases walk <;> rfl
    obtain ⟨h₀,v₀⟩ := List.getElem?_eq_some_iff.mp hstart
    obtain ⟨h₁,v₁⟩ := List.getElem?_eq_some_iff.mp hb
    have absurd : 0 = k+1 := nd.getElem_inj_iff.mp (v₀.trans (eq.trans v₁.symm))
    omega
  · exact hq

/-- If a bond misses the repaired support, it must cross a removed edge
of the original support. An unchanged level bond contradicts the
two root-color faces required on each shore. -/
theorem square_half_bond_crosses_old {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} {f : Fin n → ℚ} {h : ℚ}
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (ct : ConnectedSide (fun g => s g = true)) (cf : ConnectedSide (fun g => s g = false))
    (flat : ∀ e : Edge G, BondEdge s e → f (src G e) = h ∧ f (dst G e) = h)
    (unit : ∀ g, occupancyQ P f g = 1) (zero : charge P s (!s r) = 0)
    (many : ∀ b, 2 ≤ shoreCount s b A) :
    ∃ e : Edge G, BondEdge s e ∧ selected P r e := by
  by_contra! none
  let lev (v : Fin n) : ℚ := level P r v
  obtain ⟨H,old⟩ := bond_boundary_value s lev yes no ct cf
    (fun e cross => congrArg Nat.cast (not_not.mp (none e cross)))
  obtain ⟨e,cut⟩ : ∃ e : Edge G, BondEdge s e := by
    by_contra! absent
    obtain ⟨a,ha⟩ := yes
    obtain ⟨b,hb⟩ := no
    have same := dual_connected G s (fun e => not_not.mp (absent e)) a b
    simp [ha,hb] at same
  have anchor := (old e cut).1
  have oldBoundary : BoundaryAt s (level P r) (level P r (src G e)) := by
    intro a cross
    obtain ⟨l,u⟩ := old a cross
    exact ⟨Nat.cast_injective (R := ℚ) (l.trans anchor.symm),
      Nat.cast_injective (R := ℚ) (u.trans anchor.symm)⟩
  exact no_unchanged_unit_bond P r part ac bc cc ra sq separated oldBoundary zero flat unit many

/-- Every crossed old selected edge is in or below the shared saddle
layer. The upper half-walks may insert at the peak, but only remove
old support at the saddle. -/
theorem square_half_bond_old_layers {A B C : List (List (Fin n))}
    {q t : Face G} (d : SameHeightHalfRepairCase P r q t)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (qs : 2 ≤ arity P r q) (omission : SquareHalfMatchedOmission P r d A B C) :
    ∃ s : Face G → Bool, ∃ k : ℕ, 0 < k ∧ k ≤ d.layer+1 ∧
      (∃ e : Edge G, BondEdge s e ∧ selected P r e ∧ oldEdgeLayer P r e = k) ∧
      ∀ e : Edge G, BondEdge s e →
        (k-1 ≤ level P r (src G e) ∧ level P r (src G e) ≤ d.layer+1) ∧
        (k-1 ≤ level P r (dst G e) ∧ level P r (dst G e) ≤ d.layer+1) := by
  classical
  obtain ⟨f,ab,ub,ca,uc,M,s,h,_,_,unit,_,⟨va,wa,_,la⟩,⟨⟨vb,wb,nb⟩,hb⟩,
    ⟨vc,wc,_,lc⟩,⟨⟨vd,wd,nd⟩,hd⟩,yes,no,ct,cf,flat,zero,_,many,removed⟩ := omission
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have peak0 : c d.peak = 0 := by
    have root0 : c r = 0 := by simp [c,classColor,ra]
    exact (d.moveQ.same_color P r c proper).symm.trans
      ((saddle_root_color P r c proper qs).trans root0)
  have bound {e : Edge G} (cross : BondEdge s e) (sel : selected P r e) :
      oldEdgeLayer P r e ≤ d.layer+1 := by
    rcases (removed e cross).mp sel with a|b|c'|d'
    · have on := wa.edges_on P r c 0 1 a (show left G e ∈ sides e by simp [sides])
      have hh := (la _ on).1
      rw [selected_at_height P r sel (by simp [sides] : left G e ∈ sides e),d.heightQ] at hh
      exact Nat.le_of_mul_le_mul_left hh (by decide)
    · have on := wb.selected_at_upper_half_terminal P r (by decide) peak0 nb hb b sel
      have hh := d.heightT.symm.trans (selected_at_height P r sel on)
      unfold oldEdgeLayer
      omega
    · have on := wc.edges_on P r c 0 2 c' (show left G e ∈ sides e by simp [sides])
      have hh := (lc _ on).1
      rw [selected_at_height P r sel (by simp [sides] : left G e ∈ sides e),d.heightT] at hh
      exact Nat.le_of_mul_le_mul_left hh (by decide)
    · have on := wd.selected_at_upper_half_terminal P r (by decide) peak0 nd hd d' sel
      have hh := d.heightQ.symm.trans (selected_at_height P r sel on)
      unfold oldEdgeLayer
      omega
  obtain ⟨e,ec,es⟩ := square_half_bond_crosses_old P r part ac bc cc ra sq separated
    yes no ct cf flat unit (zero _) (fun b => (many b).1)
  let hit (k : ℕ) := ∃ a : Edge G, BondEdge s a ∧ selected P r a ∧ oldEdgeLayer P r a = k
  have existsHit : ∃ k, hit k := ⟨_,e,ec,es,rfl⟩
  let k := Nat.find existsHit
  obtain ⟨a,acut,asel,ak⟩ := Nat.find_spec existsHit
  have ka : k ≤ d.layer+1 := by change oldEdgeLayer P r a = k at ak; rw [← ak]; exact bound acut asel
  have least {z : Edge G} (zc : BondEdge s z) (zs : selected P r z) :
      k ≤ oldEdgeLayer P r z := Nat.find_min' existsHit ⟨z,zc,zs,rfl⟩
  have step := adjacent_old_levels P r a
  change max (level P r (src G a)) (level P r (dst G a)) = k at ak
  have aSrc : level P r (src G a) ≤ k :=
    (le_max_left _ _).trans_eq ak
  have aDst : level P r (dst G a) ≤ k :=
    (le_max_right _ _).trans_eq ak
  have aLo : k-1 ≤ level P r (src G a) := by omega
  have pos : 0 < k := by
    change level P r (src G a) ≠ level P r (dst G a) at asel
    omega
  refine ⟨s,k,pos,ka,Nat.find_spec existsHit,?_⟩
  intro z zc
  have srcHi : level P r (src G z) ≤ d.layer+1 := by
    apply le_of_not_gt
    intro hi
    obtain ⟨x,xc,xs,xk⟩ := bond_crosses_intermediate_old_layer P r yes no ct cf (k := d.layer+2) acut zc
      (show level P r (src G a) < d.layer+2 by omega) (show d.layer+2 ≤ level P r (src G z) by omega)
    have limit := bound xc xs
    unfold oldEdgeLayer at limit
    omega
  have srcLo : k-1 ≤ level P r (src G z) := by
    apply le_of_not_gt
    intro lo
    obtain ⟨x,xc,xs,xk⟩ := bond_crosses_intermediate_old_layer P r yes no ct cf (k := k-1) zc acut lo aLo
    have limit := least xc xs
    unfold oldEdgeLayer at limit
    omega
  have zstep := adjacent_old_levels P r z
  refine ⟨⟨srcLo,srcHi⟩,?_,?_⟩
  · apply le_of_not_gt
    intro lo
    have zs : selected P r z := by
      change level P r (src G z) ≠ level P r (dst G z)
      omega
    have limit := least zc zs
    change k ≤ max (level P r (src G z)) (level P r (dst G z)) at limit
    rw [max_eq_left (by omega)] at limit
    omega
  · apply le_of_not_gt
    intro hi
    have zs : selected P r z := by
      change level P r (src G z) ≠ level P r (dst G z)
      omega
    have limit := bound zc zs
    exact (not_le_of_gt hi) ((le_max_right _ _).trans limit)

#print axioms square_half_bond_old_layers
#print axioms RelayWalk.selected_at_upper_half_terminal
#print axioms square_half_bond_crosses_old

end HeZhang.FacialMap.Sphere.Branch222
