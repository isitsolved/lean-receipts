import Ops
namespace LF
def conv (K : W → W → Rat) (F : Ser) : Ser :=
  fun s => part s (fun x y => K x y * F y)
theorem prod (K : W → W → Rat) (M : W → W → W → Rat) (N : W → W → Rat) (F : Ser) (s : W)
    (h : ∀ a b c, Cut a b c → ∀ x, K x a = M c x b) :
    conv K (conv N F) s =
    part s (fun a c => part a (fun x b => M c x b * N b c) * F c) := by
  unfold conv
  simp only [← part_mul]
  have e : ∀ a c, part a (fun x b => M c x b * N b c) * F c =
      part a (fun x b => M c x b * (N b c * F c)) := by
    intro a c
    rw [Rat.mul_comm,← part_mul]
    apply part_congr; intros; grind
  simp only [e]
  rw [part_assoc]
  apply part_congr
  intro x a _
  apply part_congr
  intro b c w
  rw [h _ _ _ w]

variable (L : Law) (p : Cfg)
def blk (v : Bool) (z : W) (x y : W) :=
  L.B (if v then (p.extend z).c else p.c)
    (max (p.extend z).c (hi y)) (max (p.extend z).d (hi y)) x

theorem ext_cut {a b c : W} (h : Cut a b c) :
    p.extend a = (p.extend c).extend b := by
  unfold Cfg.extend
  simp only [h.high]; congr 1 <;> omega

theorem timesT (F : Ser) (s : W) :
    T L p F s = part s (fun a c => A L (p.extend c) a * F c) := rfl

theorem timesTT (F : Ser) (s : W) :
    T L p (T L p F) s =
    part s (fun a c => T L (p.extend c) (A L (p.extend c)) a * F c) := by
  exact prod (ker L p true) (fun c => ker L (p.extend c) true) (ker L p true) F s
    (by intro a b c h x; unfold ker; rw [ext_cut p h]; rfl)

theorem timesTTT (F : Ser) (s : W) :
    T L p (T L p (T L p F)) s =
    part s (fun a c => T L (p.extend c) (T L (p.extend c) (A L (p.extend c))) a * F c) := by
  have t : T L p (T L p F) = conv
      (fun a c => T L (p.extend c) (A L (p.extend c)) a) F := funext (timesTT L p F)
  rw [t]
  exact prod (ker L p true) (fun c => ker L (p.extend c) true)
    (fun a c => T L (p.extend c) (A L (p.extend c)) a) F s
    (by intro a b c h x; unfold ker; rw [ext_cut p h]; rfl)

theorem timesJT (F : Ser) (s : W) :
    J L p (T L p F) s =
    part s (fun a c => conv (blk L p false c) (A L (p.extend c)) a * F c) := by
  exact prod (ker L p false) (blk L p false) (ker L p true) F s
    (by intro a b c h x; unfold ker; rw [ext_cut p h]; rfl)
end LF
