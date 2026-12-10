import HeZhangSphere.Branch411DoubleTopHistory
import HeZhangSphere.Branch411Nine

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem doubleTop_same_fan {q : Face G} (qr : q ≠ r) {u v}
    (a : Fan P r q u) (b : Fan P r q v) : u = v := by
  obtain ⟨z,zq,low⟩ := lower_incident_center P r qr
  have white : P.part z = true := by
    cases c : P.part z with
    | false => have := fan_black_high P r a z zq c; omega
    | true => rfl
  have outside {i} (fan : Fan P r q i) : i ∉ G.neighbors z := by
    intro adj
    have := fan_neighbor_high P r fan zq (G.symmetric _ _ adj)
    omega
  exact (opposite_capacity P zq white a.2.1 b.2.1 a.1 b.1 (outside a) (outside b)).2

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
include part ac bc cc qa qb qc

/-- A nine-edge missed cut in the top band certifies that the chosen
ray's previous tip meets the external neighbor of the narrow wedge. -/
theorem doubleTop_missed_hits (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {t z w x y} (sd : 2 ≤ arity P r t)
    (port : DoubleTopPorts P r t z w x y) (aw : LowWedge P r t w) (diff : z ≠ w)
    {k f} (rep : Repaired P r k t f) {l p old u}
    (prefixRep : Repaired P r l p old)
    (fan : Fan P r p u) (arr : Arrival P r p u t z) (actual : f = rhombusPotential old u z)
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (top : height P r (corner t) = 6*(j+2)) (zero : charge P s (!s r) = 0)
    (nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9) : y ∈ p.val := by
  classical
  have lower : 6*(j+1) < height P r (corner t) := by omega
  obtain ⟨q₀,q₀h,q₀s,oldCut,side,same,_,_,_⟩ :=
    doubleCut_nine_restores_charge P r part ac bc cc ra sq separate rep sd arr.wedge aw diff unit cut lower zero nine
  obtain ⟨p',q,u',z',v,a,b,fa,ar,fv,qh,hex,qs,pureV,ab,ta,tb,pa,pb⟩ :=
    doubleCut_nine_negative_increment P r part ac bc cc ra sq separate rep sd arr.wedge aw diff unit cut lower zero nine
  have equal := doubleTop_unique_exception P r rep cut q₀h qh.le q₀s qs
  subst q₀
  have pq := doubleTop_last_exception P r rep cut qh qs top prefixRep fan arr actual
  subst q
  have pr : p ≠ r := fun eq => by rw [eq,root_height] at qh; omega
  have uv := doubleTop_same_fan P r pr fan fv
  subst v
  have flanks (i) (touch : Touch p.val u i) : Strict s (!s r) i := by
    rcases Disk.two_rim_options ta tb ab touch with rfl|rfl <;> assumption
  let S := restoreRoot r s p
  let R := highShore P r S (j+1)
  have noThree : ¬∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧ largeShore T ∧
      largeShore (fun v => !T v) := by
    rintro ⟨T,e,l,b⟩
    exact three_boundary_small part ac bc cc qa qb qc T e ⟨l,b⟩
  have outside : ∃ v, R v = false := by
    obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
    have heightZero : level P r v = 0 := by
      rw [level,incident_height vr]
      cases col : P.part v <;> simp [phase,col]
    exact ⟨v,by simp [R,highShore,highPart,heightZero]⟩
  obtain ⟨c,d,e,ct,cw,ch,td,te,de⟩ := port.wide
  obtain ⟨xHigh,T,shape,xt,iso,_,_⟩ :=
    doubleTop_shore P r oldCut (by omega) side port.narrow ct cw ch td te de (same ▸ nine) outside noThree
  have xIso (v) (adj : v ∈ G.neighbors x) : R v = false := by
    apply Bool.eq_false_iff.mpr
    intro rv
    rcases (shape v).mp rv with eq|tv
    · exact (G.simple x).2 (eq ▸ adj)
    · exact iso _ tv adj
  exact doubleTop_flanks_hit P r sq port arr aw diff rep cut qh qs top fan flanks side xHigh xIso

/-- Every actual repair ending at the given white wedge avoids
nine-edge omissions exactly one band below the saddle. -/
def DoubleTopSafe (t : Face G) (z : Fin n) : Prop :=
  ∀ {k p old u}, Repaired P r k p old → Fan P r p u → Arrival P r p u t z →
    ∀ {s j}, (∀ g, occupancyQ P (rhombusPotential old u z) g ≤ 1) →
      MissedLevel (G := G) (rhombusPotential old u z) j s →
      height P r (corner t) = 6*(j+2) → charge P s (!s r) = 0 →
      boundaryLength (G := G) (highShore P r s (j+1)) ≠ 9

/-- At most one actual incoming ray can support a bad top-band cut.
Choose the other wedge before constructing the repair and its anchor. -/
theorem doubleTop_safe_ray (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {t z w} (sd : 2 ≤ arity P r t)
    (az : LowWedge P r t z) (aw : LowWedge P r t w) (diff : z ≠ w)
    (noLanding : ∀ u p v, ¬Lands P r t u (.integer p v)) :
    DoubleTopSafe P r t z ∨ DoubleTopSafe P r t w := by
  classical
  by_cases late : 6 < height P r (corner t)
  · have highBlack := doubleCut_terminal_high_card P r part ac bc cc qa qb qc ra sq sd az aw diff noLanding
    obtain ⟨x,y,port⟩ := doubleTop_ports P r sq sd az aw diff highBlack
    obtain ⟨p,u,q,v,fan,arr,other,last,_,safe⟩ :=
      one_safe_top_port P r diff az aw late port.narrow.high port.external
    rcases safe with yp|yq
    · left
      intro k p' old u' pre fan' arr' s j unit cut top zero nine
      obtain ⟨rfl,rfl⟩ := doubleTop_same_arrival P r fan' fan arr' arr
      exact yp (doubleTop_missed_hits P r part ac bc cc qa qb qc ra sq separate sd port aw diff
        (Repaired.extend pre fan' arr') pre fan' arr' rfl unit cut top zero nine)
    · right
      intro k q' old v' pre fan' arr' s j unit cut top zero nine
      obtain ⟨rfl,rfl⟩ := doubleTop_same_arrival P r fan' other arr' last
      have port' : DoubleTopPorts P r t w z x y :=
        ⟨port.narrow,port.second,port.first,port.external,port.outside,port.wide⟩
      exact yq (doubleTop_missed_hits P r part ac bc cc qa qb qc ra sq separate sd port' az diff.symm
        (Repaired.extend pre fan' arr') pre fan' arr' rfl unit cut top zero nine)
  · left
    intro k p old u pre fan arr s j unit cut top
    omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_missed_hits
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleTop_safe_ray
