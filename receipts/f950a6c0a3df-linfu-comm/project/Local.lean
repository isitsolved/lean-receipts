import Deriv
namespace LF
variable {s : W} {F G : Ser}
def Local (s : W) (F G : Ser) : Prop := ∀ y, y.Sublist s → F y = G y
theorem Local.atS (h : Local s F G) : F s = G s := h _ (List.Sublist.refl _)
theorem Local.map (h : Local s F G) (v : Bool) {L : Law} {p : Cfg} :
    Local s (op L p v F) (op L p v G) :=
  fun _ a => op_eq _ _ _ (fun _ b _ => h _ (b.trans a))

variable (L : Law) (p : Cfg)
def N (F : Ser) : Ser := fun s => L.w * (T L p (T L p F) s + T L p (T L p (T L p F)) s)
def flow (F : Ser) : Ser := fun s => T L p F s + T L p (T L p F) s + N L p F s

def CommAt (L : Law) (s : W) :=
  ∀ (p : Cfg) (F : Ser), Local s (J L p (T L p F))
    (fun x => T L p (J L p F) x + N L p F x)

theorem CommAt.sub {s t : W} (h : CommAt L s) (u : t.Sublist s) : CommAt L t :=
  fun p F x w => h p F x (w.trans u)

theorem double_eq (ih : CommAt L s) (F : Ser) :
    double L p true F s = T L p (T L p F) s + N L p F s := by
  rw [N,timesTT,timesTTT,← part_add,← part_mul,← part_add]
  apply part_congr
  intro x y h
  have a := ih (p.extend y) unit x h.sub.1
  have e (q : Cfg) (v : Bool) : op L q v unit = A L q := funext (op_unit L q v)
  simp only [N,J,T,e] at a
  change J L (p.extend y) (A L (p.extend y)) x * F y = _
  rw [show J L (p.extend y) (A L (p.extend y)) x = _ from a]
  grind

variable (m : Nat)
def dt (F : Ser) : Ser := fun s => T L p (D m F) s + flow L p F s + F [] * corr L p m s
def dj (F : Ser) : Ser := fun s =>
    J L p (D m F) s + J L p F s + J L p (T L p F) s + F [] * corr L p m s +
    gate p.c m L.t * (T L p F s + F s - F [] * (A L p s + unit s))

theorem dT (ih : CommAt L s) (hs : good s) (hm : small m s) (F : Ser) :
    Local s (D m (T L p F)) (dt L p m F) := by
  intro x hx
  rw [T,deriv L p m (hs.sub hx) (hm.sub hx),double_eq L p (ih.sub L hx),
    dt,flow,T,if_pos rfl]
  grind

theorem dJ (hs : good s) (hm : small m s) (F : Ser) :
    Local s (D m (J L p F)) (dj L p m F) := by
  intro x hx
  have a : double L p false F x = J L p (T L p F) x := (timesJT ..).symm
  rw [J,deriv L p m (hs.sub hx) (hm.sub hx),a,dj,if_neg (by decide : ¬ false = true)]
  unfold J; grind

theorem gate_z : gate p.c m L.t * weight p.d m L.z = gate p.c m L.t * L.z := by
  have := p.dc
  unfold gate weight
  split <;> split <;> first | omega | rfl | grind
end LF
