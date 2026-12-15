import Comm
namespace LF
def H (L : Law) (p : Cfg) (F : Ser) : Ser := fun s => F s + T L p F s
def K (L : Law) (p : Cfg) (F : Ser) : Ser := fun s => J L p F s - T L p F s
def inc (L : Law) (p : Cfg) (F : Ser) : Ser := fun s => L.z * F s + T L p F s

structure Tail (L : Law) (p : Cfg) where
  R : Nat → Ser
  zero : R 0 = fun x => L.z * unit x
  nil : ∀ k, R (k+1) [] = 0
  next : ∀ m s, good s → small m s → 0 < m → ∀ k,
    R (k+1) (m::s) = J L p (R k) s + gate p.c m L.t * R k s

def pos (s : W) : Prop := small 0 s

variable {L : Law} {p : Cfg} (r : Tail L p)
def Laws (s : W) := ∀ k,
    Local s (T L p (r.R k)) (inc L p (r.R (k+1))) ∧
    Local s (K L p (r.R k)) (fun y => (k:Rat) * H L p (r.R (k+1)) y)

theorem Laws.sub {s t : W} (a : Laws r s) (h : t.Sublist s) : Laws r t :=
  fun k => ⟨fun _ z => (a k).1 _ (z.trans h),fun _ z => (a k).2 _ (z.trans h)⟩

def rhs (k m : Nat) : Ser := fun s =>
    inc L p (r.R (k+1)) s + (k:Rat) * H L p (r.R (k+1)) s +
      gate p.c m L.t * r.R k s

variable {s : W} {m : Nat}
theorem tail_d (h : Laws r s) (hs : good s) (hm : small m s) (pm : 0 < m) (k : Nat) :
    Local s (D m (r.R (k+1))) (rhs r k m) := by
  intro y u
  have a := (h k).1 _ u
  have b := (h k).2 _ u
  rw [D,r.next _ _ (hs.sub u) (hm.sub u) pm,rhs]
  unfold K at b
  grind only

theorem relN (X Y : Ser) (a : Local s (T L p X) (inc L p Y)) :
    N L p X s = flow L p Y s := by
  have b := (a.map (L:=L) (p:=p) true).atS
  have d := ((a.map (L:=L) (p:=p) true).map (L:=L) (p:=p) true).atS
  unfold inc at b d
  simp only [T,addF,mulF] at b d
  unfold flow N T
  rw [b,d]
  have z := L.zw
  grind only

theorem base_step (h : Laws r s) (hs : good s) (hm : small m s) (pm : 0 < m)
    (pd : p.d = 0) :
    T L p (r.R 0) (m::s) = inc L p (r.R 1) (m::s) ∧
    K L p (r.R 0) (m::s) = ((0:Nat):Rat) * H L p (r.R 1) (m::s) := by
  have e (v : Bool) : op L p v unit = A L p := funext (op_unit L p v)
  have f := relN _ _ (h 0).1
  have w : weight p.d m L.z = L.z := if_pos (by omega)
  have d : Local s (D m (r.R 1)) (fun x =>
      L.z * A L p x + gate p.c m L.t * (L.z * unit x)) := by
    intro x hx
    rw [D,r.next m x (hs.sub hx) (hm.sub hx) pm 0,r.zero]
    simp only [J,mulF,e]
  have d0 : D m (r.R 0) = fun _ => 0 := by
    funext x; simp [D,r.zero,unit,Rat.mul_zero]
  have a := dT L p m (comm L s hs) hs hm
  constructor
  · change D m (T L p (r.R 0)) s = L.z * D m (r.R 1) s + D m (T L p (r.R 1)) s
    rw [(a _).atS,d.atS,(a _).atS,dt,dt,d0,← f,r.nil,corr,w]
    unfold T
    rw [(d.map (L:=L) (p:=p) true).atS,
      r.zero]
    have zero : op L p true (fun _ => 0) s = 0 := by simp [op,Rat.mul_zero,part_zero]
    rw [zero]
    unfold flow N
    simp only [T,mulF,addF,e,show unit [] = 1 from rfl]
    have z := L.zw
    clear a d f h
    grind only
  · rw [K,r.zero]
    simp only [J,T,mulF,e]; grind only

theorem pair_step (h : Laws r s) (hs : good s) (hm : small m s) (pm : 0 < m)
    (k : Nat) :
    T L p (r.R (k+1)) (m::s) = inc L p (r.R (k+1+1)) (m::s) ∧
    K L p (r.R (k+1)) (m::s) =
    ((k+1:Nat):Rat) * H L p (r.R (k+1+1)) (m::s) := by
  let X := r.R (k+1)
  let Y := r.R (k+1+1)
  have ih := comm L s hs
  have a := (dT L p m ih hs hm X).atS
  have b := (dT L p m ih hs hm Y).atS
  have c := (dJ L p m hs hm X).atS
  have dx := tail_d r h hs hm pm k
  have dy := tail_d r h hs hm pm (k+1)
  have x := (h k).1.atS
  have x' := (h k).2.atS
  have y := (h (k+1)).1.atS
  have y' := (h (k+1)).2.atS
  have my := ((h (k+1)).1.map (L:=L) (p:=p) true).atS
  have my' := ((h (k+1)).2.map (L:=L) (p:=p) true).atS
  have rel := relN _ _ (h (k+1)).1
  have commX := (ih p X).atS
  change D m (T L p X) s = L.z * D m Y s + D m (T L p Y) s ∧
    D m (J L p X) s - D m (T L p X) s =
    ((k+1:Nat):Rat) * (D m Y s + D m (T L p Y) s)
  rw [a,b,c]
  unfold dt dj
  unfold X at commX ⊢
  unfold Y
  rw [r.nil,r.nil,dy.atS,flow,← rel]
  simp only [T,J]
  rw [(dx.map (L:=L) (p:=p) false).atS,(dx.map (L:=L) (p:=p) true).atS,
      (dy.map (L:=L) (p:=p) true).atS]
  unfold rhs
  unfold K at x' y' my'
  unfold H at x' y' my' ⊢
  unfold inc
  unfold inc at x y my
  simp only [T,J,addF,subF,mulF] at x' y' my' x y my commX ⊢
  have cast : ((k+1 : Nat):Rat) = (k:Rat)+1 := by simp
  have plus (a b c : Rat) (h : a-b=c) : a=b+c := by grind
  simp only [commX,plus _ _ _ my',plus _ _ _ x',plus _ _ _ y',x,y,my,cast]
  clear h ih a b c dx dy x x' y y' my my' commX cast rel
  grind only

theorem identities (hs : good s) (ps : pos s) (pd : p.d = 0) : Laws r s := by
  induction s with
  | nil =>
    intro k
    constructor <;> intro y hy <;> have e : y = [] := by simpa using hy
    all_goals subst y; simp [inc,K,H,J,T,r.nil,Rat.mul_zero,Rat.add_zero,Rat.sub_self]
  | cons m s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    simp only [pos,small,List.forall_mem_cons] at ps
    have old := ih h ps.2
    intro k
    constructor <;> intro y hy <;> cases hy with
    | cons _ sub => first | exact (old k).1 _ sub | exact (old k).2 _ sub
    | cons_cons _ sub =>
      have t := Laws.sub r old sub
      have g := good.sub h sub
      have u := small.sub hm sub
      cases k with
      | zero => first | exact (base_step r t g u ps.1 pd).1 | exact (base_step r t g u ps.1 pd).2
      | succ k => first | exact (pair_step r t g u ps.1 k).1 | exact (pair_step r t g u ps.1 k).2
end LF
