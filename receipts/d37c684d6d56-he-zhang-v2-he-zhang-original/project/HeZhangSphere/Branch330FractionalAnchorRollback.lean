import HeZhangSphere.Branch330FractionalJunction
import HeZhangSphere.Branch411DoubleCutRollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 750000 in
/-- Restoring the low face of a far black anchor produces a level cut
for the inward repair alone. Its high part is the original strict
high part with the isolated anchor removed. -/
theorem fractional_black_anchor_rollback {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v) :
    ∃ (g : Face G) (h : Fin n → ℚ) (q : Fin n → ℕ),
      Binary P h ∧ InwardBands P r h ∧ InwardUses P r g h ∧ EndedRay P r k ∧
      (∀ (c : Face G → ZMod 3), (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c g ≠ c r) ∧
      (∀ v, level P r v ≤ k → h v = initial P r v) ∧
      (∀ v, k < level P r v → h v = F v) ∧ (∀ v, (q v : ℚ) = h v) ∧
      let S := Branch411.restoreRoot r s a
      (∀ e : Edge G, S (left G e) ≠ S (right G e) →
        h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ)) ∧
      highPart q S (!S r) k = (fun v => highPart p s (!s r) k v && decide (v ≠ x)) := by
  classical
  let S := Branch411.restoreRoot r s a
  have rootFar : s r ≠ !s r := by cases sr : s r <;> simp [sr]
  have aFar := far a geometry.fan.2.1
  have pos : 0 < k := junction ▸ data.positive_height P r
  obtain ⟨p',cast',low,u,xu,pureX,small,raised,white,faces⟩ :=
    fractional_junction_shore P r data full occ junction bound
  have eqP : p' = p := funext fun v => Nat.cast_injective (R := ℚ) ((cast' v).trans (cast v).symm)
  subst p'
  obtain ⟨v,g,j,f,h,rep,vr,stop,rise,xv,xg,bin,bands,uses,col,fixed,splice⟩ := data
  have hv : height P r (corner v) = 6*k := by
    have vm := height_mod P r (corner v)
    have a := height_of_radius P r xv
    have b := height_of_radius P r xg
    simp [phase,geometry.fan.1] at vm a b
    unfold level at junction
    omega
  have ha : height P r (corner a) = 6*k := by
    have step := height_of_radius P r geometry.fan.2.1
    have hi := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have modA := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at step modA
    unfold level at junction
    omega
  have va : v = a := by
    by_contra ne
    have vp := geometry.fan.2.2 v xv ne
    omega
  subst v
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := fixed v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (rep.invariants P r).2.1 v (by omega)
  have offX {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [splice,anchorPotential,vx]
    exact ⟨fun l => by rw [eq,hLow l,add_sub_cancel_right],
      fun l => by rw [eq,fHigh l,add_comm,add_sub_cancel_right]⟩
  have flowRoot (v : Fin n) (hf : f v < (k : ℚ)) : Strict s (s r) v := by
    have old : level P r v < k := by
      by_contra! high
      rw [fHigh high,initial] at hf
      exact not_lt_of_ge (by exact_mod_cast high : (k : ℚ) ≤ level P r v) hf
    have vx : v ≠ x := fun eq => by rw [eq,junction] at old; omega
    have value := (offX vx).1 old.le
    have psmall : p v < k := by rw [←value,←cast] at hf; exact_mod_cast hf
    exact low v vx psmall
  obtain ⟨_,w,wa,ww,wl,wOther,isW,blackRoot⟩ := root_below_ray_tip P r rep pos ha flowRoot
  have before {v : Fin n} (vl : level P r v < k) (fv : f v = (k : ℚ)) :
      v = w ∨ Strict s (s r) v := by
    have lim : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases rep.range P r v with j|j <;> unfold Branch411.initial at j <;> linarith
    have near : level P r v+1 = k := by
      have h : k ≤ level P r v+1 := by exact_mod_cast lim
      omega
    have change : f v ≠ initial P r v := by
      rw [fv,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast vl).ne'
    cases ht : P.part v
    · exact .inr (blackRoot v ht near change)
    · exact .inl (isW v ht near change)
  have onA {v} (va : v ∈ a.val) : level P r v ≤ k := by
    have hv := height_of_radius P r va
    cases cv : P.part v <;> simp [phase,cv,ha] at hv <;> unfold level <;> omega
  have valueOnA {v} (va : v ∈ a.val) (vx : v ≠ x) : p v = k := by
    have atMost : p v ≤ k := by
      by_cases old : level P r v = k
      · have hv := (cast v).trans (((offX vx).2 (by omega)).trans (hLow old.le))
        rw [initial,old] at hv
        exact (Nat.cast_injective (R := ℚ) hv).le
      have lt : (level P r v : ℚ)+1 ≤ k := by exact_mod_cast (show level P r v+1 ≤ k from by
        have := onA va
        omega)
      have hv : (p v : ℚ) ≤ k := by
        rw [cast,(offX vx).1 (onA va)]
        rcases rep.range P r v with j|j <;> unfold Branch411.initial at j <;> linarith
      exact_mod_cast hv
    by_contra ne
    exact rootFar ((low v vx (lt_of_le_of_ne atMost ne) a va).symm.trans aFar)
  have cut (e : Edge G) (diff : S (left G e) ≠ S (right G e)) :
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ) := by
    have neq {v} (vx : v ≠ x) (vL : v ∈ (left G e).val) (vR : v ∈ (right G e).val)
        (atK : F v = (k : ℚ)) : h v = (k : ℚ) := by
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans atK
      rcases before (by omega) (((offX vx).1 (by omega)).symm.trans atK) with eq|root
      · subst v
        have wwRoot (q : Face G) (wq : w ∈ q.val) : S q = s r := by
          by_cases qa : q = a
          · simp [S,Branch411.restoreRoot,qa]
          · simpa [S,Branch411.restoreRoot,qa] using wOther q wq qa
        exact False.elim (diff ((wwRoot _ vL).trans (wwRoot _ vR).symm))
      · have bbRoot (q : Face G) (vq : v ∈ q.val) : S q = s r := by
          by_cases qa : q = a
          · simp [S,Branch411.restoreRoot,qa]
          · simpa [S,Branch411.restoreRoot,qa] using root q vq
        exact False.elim (diff ((bbRoot _ vL).trans (bbRoot _ vR).symm))
    have through {b : Face G} (ba : b ≠ a) (farB : s b ≠ s r) {v : Fin n}
        (va : v ∈ a.val) (vb : v ∈ b.val) : h v = (k : ℚ) := by
      by_cases vx : v = x
      · subst v
        rw [hLow junction.le,initial,junction]
      have atK : F v = (k : ℚ) := (cast v).symm.trans (by rw [valueOnA va vx])
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans atK
      rcases before (by omega) (((offX vx).1 (by omega)).symm.trans atK) with rfl|root
      · exact False.elim (farB (wOther _ vb ba))
      · exact False.elim (farB (root _ vb))
    obtain ⟨al,bl⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
    obtain ⟨br,ar⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
    by_cases el : left G e = a
    · have er : right G e ≠ a := by
        intro er
        exact diff (congrArg S (el.trans er.symm))
      have side : s (right G e) ≠ s r := by simpa [S,Branch411.restoreRoot,el,er,ne_comm] using diff
      exact ⟨through er side (el ▸ al) ar,through er side (el ▸ bl) br⟩
    · by_cases er : right G e = a
      · have side : s (left G e) ≠ s r := by simpa [S,Branch411.restoreRoot,el,er] using diff
        exact ⟨through el side (er ▸ ar) al,through el side (er ▸ br) bl⟩
      · have old : s (left G e) ≠ s (right G e) := by simpa [S,Branch411.restoreRoot,el,er] using diff
        have ax : src G e ≠ x := fun ex => old ((far _ (ex ▸ al)).trans (far _ (ex ▸ ar)).symm)
        have bx : dst G e ≠ x := fun ex => old ((far _ (ex ▸ bl)).trans (far _ (ex ▸ br)).symm)
        exact ⟨neq ax al ar (bound e old).1,neq bx bl br (bound e old).2⟩
  have initZero (v : Fin n) (vl : level P r v = 0) : h v = 0 := by rw [hLow (by omega),initial,vl]; rfl
  have nat (v : Fin n) : ∃ d : ℕ, (d : ℚ) = h v := by
    by_cases vz : level P r v = 0
    · exact ⟨0,by simp [initZero v vz]⟩
    rcases bands.range P r v with eq|eq
    · exact ⟨_,eq.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact eq.symm⟩
  choose q val using nat
  have sr : S r = s r := by simp [S,Branch411.restoreRoot]
  have pure {v : Fin n} (va : v ∉ a.val) : Strict S (!S r) v ↔ Strict s (!s r) v := by
    have notA (d : Face G) (vd : v ∈ d.val) : d ≠ a := fun e => va (e ▸ vd)
    constructor <;> intro h d vd <;> simpa [sr,S,Branch411.restoreRoot,notA d vd] using h d vd
  refine ⟨g,h,q,bin,bands,uses,?_,col,fun _ => hLow,?_,val,cut,?_⟩
  · convert stop using 2; omega
  · intro v hi
    have vx : v ≠ x := fun eq => by rw [eq,junction] at hi; omega
    exact ((offX vx).2 hi.le).symm
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,highPart]
  constructor
  · rintro ⟨qHigh,strict⟩
    have va : v ∉ a.val := fun hit => rootFar (by simpa [S,Branch411.restoreRoot,sr] using strict a hit)
    have vx : v ≠ x := fun eq => va (eq ▸ geometry.fan.2.1)
    have hHigh : (k : ℚ) < h v := by rw [←val]; exact_mod_cast qHigh
    have old : k ≤ level P r v := by
      by_contra nonlow
      have smallV := Nat.lt_of_not_ge nonlow
      rw [hLow smallV.le,initial] at hHigh
      exact (not_lt_of_ge (by exact_mod_cast smallV.le : (level P r v : ℚ) ≤ k)) hHigh
    have pHigh : k < p v := by rw [←((offX vx).2 old),←cast] at hHigh; exact_mod_cast hHigh
    exact ⟨⟨pHigh,(pure va).mp strict⟩,vx⟩
  · rintro ⟨⟨pHigh,strict⟩,vx⟩
    have va : v ∉ a.val := fun hit => (ne_of_gt pHigh) (valueOnA hit vx)
    have fV : (k : ℚ) < F v := by rw [←cast]; exact_mod_cast pHigh
    have old : k ≤ level P r v := by
      by_contra nonlow
      have smallV := Nat.lt_of_not_ge nonlow
      have lv : (level P r v : ℚ)+1 ≤ k := by exact_mod_cast (show level P r v+1 ≤ k by omega)
      rw [(offX vx).1 smallV.le] at fV
      rcases rep.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
    rw [(offX vx).2 old,←val] at fV
    exact ⟨by exact_mod_cast fV,(pure va).mpr strict⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_black_anchor_rollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 520000 in
/-- On a separated map a missed black junction cannot have a balanced
rollback. The rollback would be a six-edge inward band with two
distinct ears and hence admit the four-edge reduction. -/
theorem no_balanced_fractional_black_anchor_rollback {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v)
    (width : 6 ≤ boundaryLength (G := G) (fun v => highPart p s (!s r) k v && decide (v ≠ x)))
    (sq : r.val.length = 4)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (separate : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (balance : let S := Branch411.restoreRoot r s a; charge P S (!S r) = 0) : False := by
  classical
  let S := Branch411.restoreRoot r s a
  have pos : 0 < k := junction ▸ data.positive_height P r
  obtain ⟨g,h,q,bin,bands,uses,stop,color,hLow,_,val,cut,high⟩ :=
    fractional_black_anchor_rollback P r geometry data full occ junction bound far cast
  have fixedZero (v : Fin n) (z : level P r v = 0) : h v = 0 := by
    rw [hLow v (by omega),initial,z]; rfl
  obtain ⟨q',val',_,cap,flatCap⟩ := bands.width P r bin fixedZero cut balance
  have eqQ : q' = q := funext fun v => Nat.cast_injective (R := ℚ) ((val' v).trans (val v).symm)
  subst q'
  change boundaryLength (G := G) (highPart q S (!S r) k) ≤
    3*((Branch411.ordinaryEars P r S k).card+1) at cap
  have lower : 6 ≤ boundaryLength (G := G) (highPart q S (!S r) k) := by
    rw [high]
    exact width
  have ears := stop.ordinary_ear_count_at_or_above P r sq S (k := k) le_rfl
  have six : boundaryLength (G := G) (highPart q S (!S r) k) = 6 := by omega
  rcases bands (k+1) with flat|⟨e,d,b,w,mv,lb,lw,values⟩
  · have lim := flatCap flat
    change boundaryLength (G := G) (highPart q S (!S r) k) ≤
      3*(Branch411.ordinaryEars P r S k).card at lim
    omega
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have changed : h b ≠ initial P r b := by
    intro eq
    have move := values b lb
    simp [bw,eq] at move
    linarith
  obtain ⟨u,v,i,j,inw,col,hit⟩ := uses c proper b changed
  have same := Branch222.inward_color_unique P r c proper mv inw (.inl rfl) hit
  have distinct : c e ≠ c r := fun eq => color c proper (col.symm.trans (same.symm.trans eq))
  exact no_six_inward_of_separation P r bands bin val cut balance six sq pos stop le_rfl
    mv lb values c proper distinct separate noThree

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_balanced_fractional_black_anchor_rollback
