import Local
namespace LF
set_option maxHeartbeats 4000000
variable (L : Law) (p : Cfg) (s : W)

theorem addF (L : Law) (p : Cfg) (v : Bool) (F G : Ser) :
    op L p v (fun x => F x + G x) = fun s => op L p v F s + op L p v G s :=
  funext (op_add L p v F G)
theorem subF (L : Law) (p : Cfg) (v : Bool) (F G : Ser) :
    op L p v (fun x => F x - G x) = fun s => op L p v F s - op L p v G s :=
  funext (op_sub L p v F G)
theorem mulF (L : Law) (p : Cfg) (v : Bool) (a : Rat) (F : Ser) :
    op L p v (fun x => a * F x) = fun s => a * op L p v F s :=
  funext (op_scale L p v a F)

theorem comm_step (m : Nat) (hs : good s) (hm : small m s)
    (ih : CommAt L s) (F : Ser) :
    J L p (T L p F) (m::s) = T L p (J L p F) (m::s) + N L p F (m::s) := by
  let t := T L p
  let j := J L p
  have b := dT L p m ih hs hm
  have a := dJ L p m hs hm
  have bt (Y : Ser) := ((b Y).map (L:=L) (p:=p) true).atS
  have bj (Y : Ser) := ((b Y).map (L:=L) (p:=p) false).atS
  have at' (Y : Ser) := ((a Y).map (L:=L) (p:=p) true).atS
  have btt (Y : Ser) := (((b Y).map (L:=L) (p:=p) true).map (L:=L) (p:=p) true).atS
  change D m (j (t F)) s = D m (t (j F)) s +
    L.w * (D m (t (t F)) s + D m (t (t (t F))) s)
  unfold j t
  rw [(a _).atS,(b _).atS,(b _).atS,(b _).atS]
  simp only [dj,dt,J,T,op_nil]
  rw [bj,at',bt,bt]
  unfold dt dj
  simp only [J,T,op_add,op_nil]
  rw [btt]
  have c1 := (ih p F).atS
  have c2 := (ih p (T L p F)).atS
  have c3 := (ih p (T L p (T L p F))).atS
  have c4 := (ih p (D m F)).atS
  have c5 := (ih p unit).atS
  have c6 := ((ih p F).map (L:=L) (p:=p) true).atS
  have c7 := (((ih p F).map (L:=L) (p:=p) true).map (L:=L) (p:=p) true).atS
  have c8 := ((ih p (T L p F)).map (L:=L) (p:=p) true).atS
  have e (v : Bool) : op L p v unit = A L p := funext (op_unit L p v)
  unfold dt flow N corr
  unfold N at c1 c2 c3 c4 c5 c6 c7 c8
  simp only [T,J,addF,mulF,subF,e] at c1 c2 c3 c4 c5 c6 c7 c8 ⊢
  have g := gate_z L p m
  have zw := L.zw
  clear a b bt bj btt at' hs hm ih e
  simp only [c3,c2,c1,c4,c5,c8,c6,c7]
  clear c1 c2 c3 c4 c5 c6 c7 c8
  grind only

theorem comm (hs : good s) : CommAt L s := by
  induction s with
  | nil =>
    intro q F y h
    have e : y = [] := by simpa using h
    subst y; simp [T,J,N,op_nil,Rat.add_zero,Rat.mul_zero]
  | cons m s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    intro q F y w
    cases w with
    | cons _ sub => exact ih h q F _ sub
    | cons_cons _ sub => exact comm_step L q _ m (good.sub h sub) (small.sub hm sub) (CommAt.sub L (ih h) sub) F
end LF
