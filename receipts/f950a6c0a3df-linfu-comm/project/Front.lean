import Tail
namespace LF
abbrev Mark := Nat → Rat
def reset (m n : Nat) (f : Mark) : Mark := fun i => if i = n then f m else f i

structure Head (L : Law) where
  x : Rat
  B : Mark → Nat → Nat → Ser
  nil : ∀ f g d, B f g d [] = 0
  stable : ∀ f g d m s, good s → small m s →
    B f (max g m) (max d m) s = B f g d s
  mark : ∀ f g d m n s, good s → small n s → B (reset m n f) g d s = B f g d s
  step : ∀ f g d m s, good s → small m s →
    B f g d (m::s) = x *
      part s (fun a b =>
        (B f (max g (hi b)) (max d (hi b)) a + f m * L.t * unit a) *
        (L.B g g d b + weight d m L.z * unit b))

variable {L : Law} (u : Head L) (p : Cfg) (f : Mark)
def pre (a b : W) := u.B f (p.extend b).c (p.extend b).d a
def put (m : Nat) (F : Ser) : Ser :=
  fun s => u.x * (conv (pre u p f) F s + f m * L.t * F s)

theorem put_formula (m : Nat) (F : Ser) (s : W) :
    put u p f m F s = u.x * part s (fun a b =>
      (pre u p f a b + f m * L.t * unit a) * F b) := by
  have t (a b : W) :
      (pre u p f a b + f m * L.t * unit a) * F b =
      pre u p f a b * F b + (f m * L.t) * (unit a * F b) := by grind
  simp only [t,part_add,part_mul,part_l,put,conv]

theorem put_eq {m : Nat} {s : W} {F G : Ser} (h : Local s F G) :
    put u p f m F s = put u p f m G s := by
  rw [put_formula,put_formula]
  congr 1; apply part_congr
  intro x y w; rw [h _ w.sub.2]

theorem put_add (m : Nat) (F G : Ser) (s : W) :
    put u p f m (fun x => F x + G x) s = put u p f m F s + put u p f m G s := by
  simp only [put,conv,Rat.mul_add,part_add]; grind
theorem put_scale (m : Nat) (F : Ser) (a : Rat) (s : W) :
    put u p f m (fun x => a * F x) s = a * put u p f m F s := by
  rw [put_formula,put_formula,show ∀ x : Rat, a * (u.x * x) = u.x * (a * x) from by intros; grind,← part_mul s a]
  congr 1; apply part_congr; intros; grind

variable {m n : Nat} {s : W}
theorem put_reset (hs : good s) (hn : small n s) (F : Ser) :
    put u p (reset m n f) n F s = put u p f m F s := by
  rw [put_formula,put_formula]
  congr 1; apply part_congr
  intro a b h
  unfold pre
  rw [u.mark f _ _ m n a (hs.sub h.sub.1) (hn.sub h.sub.1)]
  simp [reset]

theorem put_min (pd : p.d = 0) (hs : good s) (hn : small n s) (pn : 0 < n) :
    u.B f p.c p.d (n::s) = put u p f n (fun x => A L p x + L.z * unit x) s := by
  rw [u.step _ _ _ _ _ hs hn,put_formula,weight,if_pos (by omega)]
  rfl

theorem pre_prod (F : Ser) (s : W) :
    conv (pre u p f) (T L p F) s =
    part s (fun a b => conv (pre u (p.extend b) f) (A L (p.extend b)) a * F b) := by
  exact prod (pre u p f) (fun b => pre u (p.extend b) f)
    (ker L p true) F s (by intro a b c h x; unfold pre; rw [ext_cut p h])

theorem pre_step {x y : W} (hs : good s) (hn : small n s) (h : Cut s x y)
    (ne : y ≠ []) :
    pre u p f (n::x) y =
      u.x * (conv (pre u (p.extend y) f) (A L (p.extend y)) x + pre u p f x y +
        f n * L.t * (A L (p.extend y) x + unit x)) := by
  have v : weight (p.extend y).d n L.z = 1 :=
    if_neg (by have := (hn.sub h.sub.2).lt ne; simp [Cfg.extend]; omega)
  rw [pre,u.step _ _ _ _ _ (hs.sub h.sub.1) (hn.sub h.sub.1),v]
  let F := pre u (p.extend y) f
  let G := A L (p.extend y)
  have e (a b : W) : (F a b + f n * L.t * unit a) * (G b + 1 * unit b) =
      (F a b * G b + F a b * 1 * unit b) + (f n * L.t) * (unit a * (G b + unit b)) := by grind
  change u.x * part x (fun a b => (F a b + f n * L.t * unit a) * (G b + 1 * unit b)) = _
  simp only [e,part_add,part_rm,part_mul,part_l]
  simp [F,pre,conv,G,Cfg.extend,hi,Rat.one_mul]

theorem put_step (hs : good s) (hn : small n s) (m : Nat) (F : Ser) (nz : F [] = 0) :
    put u p f m F (n::s) =
      u.x * put u p f n (H L p F) s + put u p f m (D n F) s := by
  have a : part s (fun x y => pre u p f (n::x) y * F y) =
      u.x * (conv (pre u p f) (T L p F) s + conv (pre u p f) F s +
        f n * L.t * (T L p F s + F s)) := by
    rw [pre_prod,timesT,show F s = part s (fun x y => unit x * F y) from
        (part_l s (fun _ y => F y)).symm]
    unfold conv
    rw [← part_add,← part_add,← part_mul,← part_add,← part_mul]
    apply part_congr
    intro x y w
    by_cases e : y = []
    · subst y; simp [nz,Rat.mul_zero,Rat.add_zero]
    · rw [pre_step u p f hs hn w e]
      unfold conv; grind
  have b : part s (fun x y => pre u p f x (n::y) * F (n::y)) =
      conv (pre u p f) (D n F) s := by
    apply part_congr
    intro x y w
    have e : pre u p f x (n::y) = pre u p f x y := by
      unfold pre
      have l := u.stable f (p.extend y).c (p.extend y).d n x
        (hs.sub w.sub.1) (hn.sub w.sub.1)
      simp only [Cfg.extend,hi] at l ⊢
      rwa [show max p.c (max n (hi y)) = max (max p.c (hi y)) n by omega,
        show max p.d (max n (hi y)) = max (max p.d (hi y)) n by omega]
    rw [e]; rfl
  unfold H
  rw [put_add,put,put,put,put]
  have eq : conv (pre u p f) F (n::s) =
      part s (fun x y => pre u p f (n::x) y * F y) +
      part s (fun x y => pre u p f x (n::y) * F (n::y)) := rfl
  rw [eq,a,b,show F (n::s) = D n F s from rfl]
  grind only
end LF
