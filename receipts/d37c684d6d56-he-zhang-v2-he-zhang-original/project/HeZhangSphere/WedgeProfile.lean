import HeZhangSphere.Branch600Repair
import HeZhangSphere.EarProfile

namespace HeZhang.FacialMap.Sphere
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

noncomputable def levelHighWedges (h : ℕ) : Finset (Face G × Fin n) := by
  classical
  exact Finset.univ.filter (fun x => height P r (corner x.1) = 6*h ∧ HighWedge P r x.1 x.2)

theorem mem_levelHighWedges {h : ℕ} {p : Face G × Fin n} :
    p ∈ levelHighWedges P r h ↔ height P r (corner p.1) = 6*h ∧ HighWedge P r p.1 p.2 := by
  classical
  simp [levelHighWedges]

private theorem at_most_one_opposite_white {p : Face G} {b w z : Fin n}
    (bw : P.part b = false) (bp : b ∈ p.val) (wp : w ∈ p.val) (zp : z ∈ p.val)
    (whiteW : P.part w = true) (whiteZ : P.part z = true)
    (badW : ¬Touch p.val b w) (badZ : ¬Touch p.val b z) : w = z := by
  by_contra diff
  obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp p.property) bp
  have white {v} (t : Touch p.val b v) : P.part v = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp p.property) t),bw]
  have distinct : [i,j,w,z].Nodup := by
    simp [ij,diff,show i ≠ w from fun e => badW (e ▸ ti),
      show j ≠ w from fun e => badW (e ▸ tj),
      show i ≠ z from fun e => badZ (e ▸ ti),show j ≠ z from fun e => badZ (e ▸ tj)]
  have bound := packing_length _ (p.val.filter P.part) distinct (by
    simp [(touch_ends ti).2,(touch_ends tj).2,wp,zp,white ti,white tj,whiteW,whiteZ])
  have count := face_whites P p
  have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
  simp at bound
  omega

private theorem inward_into_wedge_unique {p q a : Face G} {x y w z b : Fin n}
    (ax : Inward P r p a x w) (by' : Inward P r q a y z) (last : HighWedge P r a b) :
    p = q ∧ x = y := by
  have away {f : Face G} {v t : Fin n} (step : Inward P r f a v t) : ¬Touch a.val b t :=
    fun t => Nat.lt_asymm last.high (step.flankLow _ t.symm)
  have wz := at_most_one_opposite_white P last.black last.onFace ax.target by'.target
    ax.white by'.white (away ax) (away by')
  subst z
  have outsideX := ((ax.tips P r a).2.mpr rfl).2
  have outsideY := ((by'.tips P r a).2.mpr rfl).2
  have eq := next_white_unique ax.target (G.symmetric _ _ ax.across)
    (G.symmetric _ _ by'.across) outsideX outsideY
  subst y
  obtain ⟨c,proper⟩ := face_three_color G
  exact ⟨around_distinct G c proper ax.start.onFace by'.start.onFace
    ((ax.same_color P r c proper).trans (by'.same_color P r c proper).symm),rfl⟩

/-- Before the first available peak, the number of narrow high wedges
is nondecreasing. Each injection follows one actual rhombus step. -/
theorem high_wedges_nondecreasing {h : ℕ}
    (noCenter : ∀ x, ¬CenterPeak P r x)
    (noCorner : ∀ q : Face G, height P r (corner q) = 6*(h+1) → arity P r q ≠ 0) :
    (levelHighWedges P r h).card ≤ (levelHighWedges P r (h+1)).card := by
  classical
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(levelHighWedges P r (h+1))
  have forward (p : X) : ∃ (q : Face G) (b w : Fin n),
      Inward P r p.val.1 q p.val.2 w ∧ height P r (corner q) = 6*(h+1) ∧ HighWedge P r q b := by
    obtain ⟨atH,high⟩ := (mem_levelHighWedges P r).mp p.property
    rcases first_step P r high with top|⟨w,_,top|⟨q,move⟩⟩
    · exact False.elim (noCenter _ top)
    · exact False.elim (noCenter _ top)
    have rise := move.rise
    have qH : height P r (corner q) = 6*(h+1) := by omega
    obtain ⟨b,cont⟩ := (move.continues P r).resolve_left (noCorner q qH)
    exact ⟨q,b,w,move,qH,cont⟩
  choose q b w m qH v using forward
  let f (p : X) : Y := ⟨(q p,b p),(mem_levelHighWedges P r).mpr ⟨qH p,v p⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have same : (q x,b x) = (q y,b y) := congrArg Subtype.val eq
    obtain ⟨a,b⟩ := inward_into_wedge_unique P r (m x) ((Prod.mk.inj same).1.symm ▸ m y) (v x)
    exact Subtype.ext (Prod.ext a b)
  simpa only [X,Y,Fintype.card_coe] using Fintype.card_le_of_injective f inj

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.high_wedges_nondecreasing
