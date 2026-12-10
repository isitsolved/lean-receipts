import HeZhangSphere.Branch411NineStartEar
import HeZhangSphere.Branch411DoubleCutRimPorts
import HeZhangSphere.Branch411DoubleCutPrefixes

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

omit part ac bc cc in
private theorem rim_color_ne (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {U : Finset (Edge G)} {g k : Face G}
    (adj : RimAdj P U g k) : c g ≠ c k := by
  rcases adj with ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals cases h : P.part (src G e) <;> simpa [tail,head,h,ne_comm] using proper e

/-- Below the top band a surviving nine-edge cut forces a real
cross-level ribbon between the two source arms. Sweeping this ribbon
toward the source produces adjacent square faces. -/
theorem doubleCut_no_lower_nine (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f z w} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) (wa : LowWedge P r t z) (wb : LowWedge P r t w) (zw : z ≠ w)
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (belowTop : 6*(j+2) < height P r (corner t)) (zero : charge P s (!s r) = 0) :
    boundaryLength (G := G) (highShore P r s (j+1)) ≠ 9 := by
  classical
  intro nine
  have lower : 6*(j+1) < height P r (corner t) := by omega
  obtain ⟨_,q,_,_,v,x,x',_,_,fan,qh,_,opp,_,xx',vx,vx',px,px'⟩ :=
    doubleCut_nine_negative_increment P r part ac bc cc ra sq separate rep saddle wa wb zw unit cut lower zero nine
  let S := restoreRoot r s q
  let R := highShore P r S (j+1)
  let U := Seam.gateEdges G R
  obtain ⟨bound,sameOld⟩ := rep.rollback_exception P r cut qh.le opp
  obtain ⟨top,ears⟩ :=
    doubleCut_rollback_ears P r rep sq saddle wa wb zw cut lower (by omega) zero qh.le opp
  have below : 6*((j+1)+1) < height P r (corner t) := by omega
  obtain ⟨base,base',p,a,b,u,za,zb,bases,first,second,arr,hit,sa,sb,qp,ab,_⟩ :=
    doubleCut_fan_terminal_pair_strict P r bound sq saddle wa wb zw (by omega) below fan qh
  have sa' : S a = !S r := sa.trans top
  have sb' : S b = !S r := sb.trans top
  have degrees := doubleCut_old_rim_degrees P r sq saddle wa wb zw bound below
  let C₀ := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have memA (v : Face G) (same : C₀ v = C₀ r) : v.val ∈ A := by
    by_contra no
    by_cases mem : v.val ∈ B <;> norm_num [C₀,classColor,ra,no,mem] at same
    exact (by decide : (2 : ZMod 3) ≠ 0) same
  have qA := memA q (fan_root_color P r C₀ proper fan)
  have pA := memA p (fan_root_color P r C₀ proper (second.fan P r))
  have colA := arrival_color P r C₀ proper fan arr
  have colB := arrival_color P r C₀ proper (second.fan P r) hit
  have aA := memA a colA
  have bA := memA b colB
  have qB : q ≠ b := by
    intro e
    have h := hit.unitRise
    rw [←e,doubleCut_arm_height P r second,qh] at h
    omega
  have same : C₀ a = C₀ b := colA.trans colB.symm
  have number : U.card = 9 := by
    rw [show U = Seam.gateEdges G R from rfl,Seam.gateEdges_card_eq]
    change boundaryLength (highShore P r (restoreRoot r s q) (j+1)) = 9
    rwa [sameOld]
  obtain ⟨am,an⟩ := arrival_rim_nontri P r bound first arr sa' (degrees a)
  obtain ⟨bm,bn⟩ := arrival_rim_nontri P r bound second hit sb' (degrees b)
  obtain ⟨g,k',ag,gk,kb⟩ := rim_short_arc P number degrees C₀ proper ab same am bm an bn
  obtain ⟨ag',d,du,da,dg⟩ := (rimAdj_iff_sides P).mp ag
  obtain ⟨_,e,eu,eg,ek⟩ := (rimAdj_iff_sides P).mp gk
  obtain ⟨_,e',e'u,e'k,e'b⟩ := (rimAdj_iff_sides P).mp kb
  have ka : k' ≠ a := fun eq => rim_color_ne P C₀ proper kb (eq ▸ same)
  have de : d ≠ e := by
    intro eq
    obtain ⟨g',ag'',shape⟩ := Disk.face_other_on_edge da
    have gg : g = g' := by simpa [shape,Ne.symm ag'] using dg
    have ke : k' ∈ sides d := eq ▸ ek
    have kg : k' = g := by simpa [shape,ka,gg] using ke
    exact ((rimAdj_iff_sides P).mp gk).1 kg.symm
  obtain ⟨_,fromA⟩ := arrival_rim_gates P r bound first arr sa' (degrees a)
  obtain ⟨_,zaD,_,_,_,_⟩ := fromA d du da
  have zag := Disk.end_on_side zaD dg
  obtain ⟨gq,y₀,y₀sel,y₀g⟩ := doubleCut_lip_side_finds_flank P r fan arr ag'.symm zag xx' vx vx'
  have vY : Touch q.val v y₀ := y₀sel.elim (fun e => e.symm ▸ vx) (fun e => e.symm ▸ vx')
  have pureY : Strict s (!s r) y₀ := y₀sel.elim (fun e => e.symm ▸ px) (fun e => e.symm ▸ px')
  obtain ⟨y,E,adj,yq,white,_,ly₀,_,y₀E,yE,yhigh,EU,small⟩ :=
    doubleCut_wing_gate P r part ac bc cc sq rep cut qA qh opp (by omega) fan vY pureY
  have y₀q := (touch_ends vY).2
  obtain ⟨gE,_⟩ := doubleCut_flank_gate_side gq y₀q y₀g adj yq y₀E yE
  have Ed : E ≠ d := fun eq => small a (eq.symm ▸ da) aA
  have Ee : E = e :=
    (rim_two_gates P (degrees g) de du eu EU dg eg gE).resolve_left Ed
  have y₀k := Disk.end_on_side y₀E (Ee ▸ ek)
  have yk := Disk.end_on_side yE (Ee ▸ ek)
  have middle := Disk.facial_induced adj y₀k yk
  obtain ⟨_,fromB⟩ := arrival_rim_gates P r bound second hit sb' (degrees b)
  obtain ⟨w',zbE',wE',_,whigh,zbw⟩ := fromB e' e'u e'b
  have zwk := Disk.facial_induced (touch_adj (List.mem_toFinset.mp b.property) zbw)
    (Disk.end_on_side zbE' e'k) (Disk.end_on_side wE' e'k)
  have y₀b : y₀ ∉ b.val := fun mem =>
    qB (Subtype.ext (common_vertex_unique (cover_separates ac) qA bA y₀q mem))
  have xb : y₀ ≠ zb := fun eq => y₀b (eq.symm ▸ hit.wedge.1)
  have ph := doubleCut_arm_height P r second
  have lzb := (arrival_levels P r (second.fan P r) hit).2.1
  rw [ph] at lzb
  have lzb' : level P r zb = j+1 := by omega
  have yw := doubleCut_wing_same_high P r ac bound qA pA qp (second.fan P r) hit ph
    y₀q yq xb white ly₀ lzb' middle zwk yhigh whigh (rim_width P (degrees k'))
  have yb : y ∈ b.val := yw.symm ▸ (touch_ends zbw).2
  have byTouch : Touch b.val zb y := yw.symm ▸ zbw
  exact separate (ribbon_cross_level_adjacent P r part ac bc cc ra sq bases first second arr hit
    ⟨y₀q,yb,adj,yq,y₀b⟩ vY byTouch)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_no_lower_nine
