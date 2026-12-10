import HeZhangSphere.Branch330IntegerSwitch
import HeZhangSphere.Branch330IntegerLowRoute

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private enter_layer from HeZhangSphere.Branch330MainPathRise
variable {n : ℕ} {G : Map n} (P Q : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

theorem IntegerPeakPair.bridge_at_saddle {t : Face G} (peaks : IntegerPeakPair P r t A B) :
    Via (fun v => height P r (corner t) ≤ height P r v)
      (corner peaks.aPeak) (corner peaks.bPeak) := by
  obtain ⟨x,xW,xa⟩ := peaks.aRim
  obtain ⟨y,yt,yb⟩ := peaks.bRim
  let h := height P r (corner t)
  have weak {a b : Site G} (p : Via (fun x => h < height P r x) a b) :
      Via (fun x => h ≤ height P r x) a b :=
    ⟨p.1.le,p.2.mono (fun _ _ e => ⟨e.1,e.2.1.le,e.2.2.le⟩)⟩
  have across : Via (fun v => h ≤ height P r v) (center x) (center y) :=
    ⟨xa.1.le,(Relation.ReflTransGen.single ⟨Spoke.back xW.onFace,xa.1.le,le_rfl⟩).tail
      ⟨Spoke.out yt,le_rfl,yb.1.le⟩⟩
  have xa' := via_symm (weak xa)
  have before := xa'.2.trans across.2
  exact ⟨xa'.1,before.trans (weak yb).2⟩

/-- One full step of the ordinary upper AB route stays in the B cap:
reverse the old AB arc into the B entry and then rise to a higher B face. -/
theorem IntegerPeakPair.upper_AB_step {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (integer : 2 ≤ arity P r t)
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {q : Face G} {h : ℕ} (qB : q.val ∈ B) (qLev : height P r (corner q) = 6*(h+1))
    (qNotPeak : q ≠ peaks.bPeak)
    (qToB : Via (fun s => height P r (corner t) < height P r s) (corner q) (corner peaks.bPeak)) :
    ∃ (e d : Edge G) (a b : Face G),
      0 < load P (layerPotential P r (h+1)) e ∧ tail Q e = a ∧ head Q e = q ∧
      a.val ∈ A ∧ b.val ∈ B ∧ tail Q d = a ∧ head Q d = b ∧
      height P r (corner b) = 6*(h+2) ∧
      Via (fun s => height P r (corner t) < height P r s) (corner b) (corner peaks.bPeak) := by
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none integer
  have qh := qToB.1
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
  have qt : q ≠ t := fun eq => by rw [eq] at qh; omega
  have qNA : q ≠ peaks.aPeak := fun eq => main_A_not_B part peaks.aColor (eq ▸ qB)
  have reg : arity P r q = 1 := by
    have nz : arity P r q ≠ 0 := by
      intro hz
      rcases (peaks.vacancies q).mp hz with h|h|h
      · exact qr h
      · exact qNA h
      · exact qNotPeak h
    have lt : arity P r q < 2 := Nat.lt_of_not_ge (fun h => qt (unique q h))
    omega
  obtain ⟨e,⟨pos,aA⟩,eq⟩ := enter_layer P r part orient step qB reg qLev
  let a := tail Q e
  have es : sides e = {a,q} := by rw [main_sides Q e,eq]
  have xA := (side_contains (show a ∈ sides e by rw [es]; simp)).1
  have xQ := (side_contains (show q ∈ sides e by rw [es]; simp)).1
  have ah := positive_arc_layer P r (h+1) pos a (by rw [es]; simp)
  have tRem := height_mod P r (corner t)
  simp [phase] at tRem
  have aHigh : height P r (corner t) < height P r (corner a) := by omega
  have xHigh : height P r (corner t) < height P r (center (src G e)) := by
    have xH := height_of_radius P r xQ
    cases color : P.part (src G e) <;> simp [phase,color] at xH <;> omega
  have aToB : Via (fun s => height P r (corner t) < height P r s) (corner a) (corner peaks.bPeak) :=
    ⟨aHigh,((Relation.ReflTransGen.single ⟨Spoke.out xA,aHigh,xHigh⟩).tail
      ⟨Spoke.back xQ,xHigh,qToB.1⟩).trans qToB.2⟩
  obtain ⟨b,d,bB,sides,lev,toB⟩ := peaks.AB_rise_in_B_component P r
    part ac bc cc qa qb qc ra sq none aA aToB
  obtain ⟨da,db⟩ := main_oriented_edge Q step sides (main_class_A_iff.mpr aA)
    (by simpa using main_class_B part bB)
  have levA : height P r (corner a) = 6*(h+1) := ah
  have levB : height P r (corner b) = 6*(h+2) := by
    change height P r (corner b) = height P r (corner a)+6 at lev
    rw [lev,levA]
    omega
  exact ⟨e,d,a,b,pos,rfl,eq,aA,bB,da,db,levB,toB⟩

/-- Any nonpeak strict site in the B component is strictly below its
actual B peak. The rising path cannot terminate at the A peak. -/
theorem IntegerPeakPair.bPeak_strict_bound {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (noCenter : ∀ x, ¬CenterPeak P r x) {s : Site G}
    (path : Via (fun x => height P r (corner t) < height P r x) s (corner peaks.bPeak)) :
    s = corner peaks.bPeak ∨ height P r s < height P r (corner peaks.bPeak) := by
  obtain ⟨p,pr,p0,rise,old⟩ := via_up_to_positive_integer_peak P r noCenter path.1
  rcases ((peaks.vacancies p).mp p0).resolve_left pr with a|b
  · rw [a] at old
    exact (peaks.separate ⟨(via_symm old).1,(via_symm old).2.trans path.2⟩).elim
  · rwa [b] at rise

/-- The ordinary upper route makes a genuine sequence of AB rises from
the first B cap entry to its peak. Each integer band is used exactly once. -/
theorem IntegerPeakPair.upper_AB_route {t : Face G} (peaks : IntegerPeakPair P r t A B)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (integer : 2 ≤ arity P r t)
    (none : ∀ x : Fin n, ¬Critical P r (center x))
    (orient : Q = P ∨ Q = reverseMainOrientation P)
    (step : ∀ e : Edge G, classColor A B (head Q e) = classColor A B (tail Q e)+1)
    {q : Face G} {h k : ℕ} (hp : 0 < h) (qB : q.val ∈ B)
    (qH : height P r (corner q) = 6*h)
    (peakH : height P r (corner peaks.bPeak) = 6*(h+k))
    (qToB : Via (fun s => height P r (corner t) < height P r s) (corner q) (corner peaks.bPeak)) :
    ∃ (entry : Fin (k+1) → Face G) (removed rising : Fin k → Edge G),
      entry 0 = q ∧ entry (Fin.last k) = peaks.bPeak ∧
      (∀ i, (entry i).val ∈ B ∧ height P r (corner (entry i)) = 6*(h+i.val) ∧
        Via (fun s => height P r (corner t) < height P r s) (corner (entry i)) (corner peaks.bPeak)) ∧
      ∀ i : Fin k,
        (tail Q (removed i)).val ∈ A ∧ head Q (removed i) = entry i.castSucc ∧
        0 < load P (layerPotential P r (h+i.val)) (removed i) ∧
        tail Q (rising i) = tail Q (removed i) ∧ head Q (rising i) = entry i.succ := by
  classical
  let Front (i : ℕ) := {g : Face G // g.val ∈ B ∧ height P r (corner g) = 6*(h+i) ∧
    Via (fun s => height P r (corner t) < height P r s) (corner g) (corner peaks.bPeak)}
  let Step (i : ℕ) (q : Front i) :=
    {out : Edge G × Edge G × Front (i+1) //
      (tail Q out.1).val ∈ A ∧ head Q out.1 = q.val ∧
      0 < load P (layerPotential P r (h+i)) out.1 ∧
      tail Q out.2.1 = tail Q out.1 ∧ head Q out.2.1 = out.2.2.val}
  have next (i : ℕ) (hi : i < k) (in' : Front i) : Nonempty (Step i in') := by
    have notPeak : in'.val ≠ peaks.bPeak := by
      intro eq
      have origin := in'.property.2.1
      rw [eq,peakH] at origin
      omega
    have level : h+i-1+1 = h+i := by omega
    have inH : height P r (corner in'.val) = 6*(h+i-1+1) := by
      rw [level]
      exact in'.property.2.1
    obtain ⟨e,d,a,b,ePos,ea,eh,aA,bB,da,dh,lev,toB⟩ := peaks.upper_AB_step P Q r part
      ac bc cc qa qb qc ra sq integer none orient step in'.property.1 inH notPeak in'.property.2.2
    have nextH : height P r (corner b) = 6*(h+(i+1)) := by omega
    exact ⟨⟨(e,d,⟨b,bB,nextH,toB⟩),by rw [ea]; exact aA,eh,
      by simpa only [level] using ePos,da.trans ea.symm,dh⟩⟩
  let advance (i : ℕ) (hi : i < k) (q : Front i) : Step i q := Classical.choice (next i hi q)
  let walk := Nat.rec (motive := fun i => i ≤ k → Front i)
    (fun _ => ⟨q,qB,by simpa using qH,qToB⟩)
    (fun i prev hi => (advance i (by omega) (prev (by omega))).val.2.2)
  let entry (i : Fin (k+1)) := (walk i.val (by have := i.isLt; omega)).val
  let move (i : Fin k) := advance i.val i.isLt (walk i.val i.isLt.le)
  have ends : entry (Fin.last k) = peaks.bPeak := by
    let f := walk k le_rfl
    have rise := peaks.bPeak_strict_bound P r
      (no_fractional_center_peak P r part ac bc cc qa qb qc ra sq none) f.property.2.2
    refine rise.elim Site.corner.inj (fun lt => ?_)
    have height := f.property.2.1
    omega
  have starts : entry 0 = q := by
    simp only [entry,Fin.val_zero,walk,Nat.rec_zero]
  refine ⟨entry,(fun i => (move i).val.1),(fun i => (move i).val.2.1),starts,ends,
    (fun i => (walk i.val (by have := i.isLt; omega)).property),?_⟩
  intro i
  have clause := (move i).property
  exact ⟨clause.1,clause.2.1,clause.2.2.1,clause.2.2.2.1,clause.2.2.2.2⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.bridge_at_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.upper_AB_step
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.bPeak_strict_bound
#print axioms HeZhang.FacialMap.Sphere.Branch330.IntegerPeakPair.upper_AB_route
