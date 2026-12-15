import Prod
namespace LF
variable (L : Law) (p : Cfg) (m : Nat)

theorem part_rm (s : W) (f : W → W → Rat) (z : Rat) :
    part s (fun x y => f x y * z * unit y) = z * f s [] := by
  rw [← part_r s f,← part_mul]
  apply part_congr; intros; grind

theorem block_step {s : W} (f g d : Nat) (hs : good s) (hm : small m s) :
    L.B f g d (m::s) =
    (part s fun x y => L.B f (max g (hi y)) (max d (hi y)) x * L.B g g d y)
    + weight d m L.z * L.B f g d s +
    gate f m L.t * (L.B g g d s + weight d m L.z * unit s) := by
  rw [L.step f g d m s hs hm]
  let F (x y : W) := L.B f (max g (hi y)) (max d (hi y)) x
  let G := L.B g g d
  let z := weight d m L.z
  let t := gate f m L.t
  have aux (x y : W) : (F x y + t * unit x) * (G y + z * unit y) =
      (F x y * G y + F x y * z * unit y) + t * (unit x * (G y + z * unit y)) := by grind
  change part s (fun x y => (F x y + t * unit x) * (G y + z * unit y)) = _
  simp only [aux,part_add,part_rm,part_mul,part_l]
  simp [F,hi,G,z,t]

def corr : Ser := fun s =>
  (weight p.d m L.z - 1 + gate p.c m L.t) * A L p s +
    (gate p.c m L.t * weight p.d m L.z) * unit s

theorem hold {s x y : W} (hs : good s) (hm : small m s) (h : Cut s x y)
    (v : Bool) : ker L p v x (m::y) = ker L p v x y := by
  have t := L.stable (if v then (p.extend y).c else p.c)
    (p.extend y).c (p.extend y).d m x (hs.sub h.sub.1) (hm.sub h.sub.1)
  have e : p.extend (m::y) =
      ⟨max (p.extend y).c m,max (p.extend y).d m,by have := (p.extend y).dc; omega⟩ := by
    unfold Cfg.extend; simp only [hi]; congr 1 <;> omega
  unfold ker; rw [e]
  cases v
  · exact t.2
  · exact t.1

theorem kernel_step {s x y : W} (hs : good s) (hm : small m s) (h : Cut s x y)
    (v : Bool) :
    ker L p v (m::x) y =
      conv (blk L p v y) (A L (p.extend y)) x + ker L p v x y +
      unit y * corr L p m x +
      (if v then 0 else gate p.c m L.t * (1-unit y) *
        (ker L p true x y + unit x)) := by
  unfold ker
  rw [block_step L m _ _ _ (hs.sub h.sub.1) (hm.sub h.sub.1)]
  unfold conv blk A corr
  by_cases e : y = []
  · subst y
    cases v <;> simp [Cfg.extend,hi,A,unit] <;> grind
  · have a := hm.sub h.sub.2 |>.lt e
    have b : weight (p.extend y).d m L.z = 1 := if_neg (by simp [Cfg.extend]; omega)
    have c : gate (p.extend y).c m L.t = 0 := if_neg (by simp [Cfg.extend]; omega)
    have d : unit y = 0 := by cases y <;> simp_all [unit]
    cases v <;> simp only [b,c,d,Bool.false_eq_true,if_false,if_true] <;> grind

def double (v : Bool) (F : Ser) : Ser := fun s =>
  part s (fun x y => conv (blk L p v y) (A L (p.extend y)) x * F y)

theorem deriv {s : W} (hs : good s) (hm : small m s) (v : Bool) (F : Ser) :
    D m (op L p v F) s =
    op L p v (D m F) s + op L p v F s + double L p v F s +
    corr L p m s * F [] +
    (if v then 0 else gate p.c m L.t * (T L p F s + F s -
      (A L p s + unit s) * F [])) := by
  have e (x y : W) (h : Cut s x y) :
      ker L p v (m::x) y * F y =
      conv (blk L p v y) (A L (p.extend y)) x * F y + ker L p v x y * F y +
      unit y * (corr L p m x * F y) +
      (if v then 0 else gate p.c m L.t) *
        (ker L p true x y * F y + unit x * F y +
          (-1) * (unit y * ((ker L p true x y + unit x) * F y))) := by
    rw [kernel_step L p m hs hm h v]; cases v <;> simp only [Bool.false_eq_true,if_false,if_true] <;> grind
  have f : part s (fun x y => ker L p v x (m::y) * F (m::y)) =
      op L p v (D m F) s := by
    apply part_congr; intro x y h; rw [hold L p m hs hm h]; rfl
  change part (m::s) (fun x y => ker L p v x y * F y) = _
  rw [part, f, part_congr e]
  have k : ker L p true s [] = A L p s := by simp [ker,A,Cfg.extend,hi]
  rw [part_add,part_add,part_add,part_r,part_mul,part_add,part_add,part_l,part_mul,part_r,k]
  unfold double T op
  cases v <;> simp only [Bool.false_eq_true,if_false,if_true] <;> grind
end LF
