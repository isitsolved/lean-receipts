import Front
namespace LF
structure Table where
  q : Mark → Nat → Rat
  v : Mark → Nat → Rat

def Step (x _z b : Rat) (m n : Nat) (P Q : Table) :=
  ∀ f, Q.q f 0 = x * P.v f 0 ∧
  ∀ k, let g := reset m n f
       Q.q f (k+1) =
         x * (P.q f (k+1) + P.v f (k+2)) +
         P.v g (k+1) + (k:Rat) * (P.q g (k+1) + P.v g (k+2)) + b * P.q g k

def Rows (z : Rat) (k : Nat) (P : Table) :=
  (∀ f i, P.v f i = z * P.q f i + P.v f (i+1)) ∧
  ∀ f i, k ≤ i → P.v f i = 0

theorem rows_eq {z : Rat} {k : Nat} {P Q : Table} (a : Rows z k P) (b : Rows z k Q)
    (e : ∀ f i, P.q f i = Q.q f i) : P = Q := by
  have v (f : Mark) (i : Nat) : P.v f i = Q.v f i := by
    induction d : k-i generalizing i with
    | zero => rw [a.2 f i (by omega),b.2 f i (by omega)]
    | succ d ih =>
      rw [a.1,b.1,e,ih (i+1) (by omega)]
  have l := funext (fun f => funext (e f))
  have r := funext (fun f => funext (v f))
  cases P; cases Q; simp_all

variable {L : Law} {p : Cfg} (u : Head L) (r : Tail L p)
def tab (m : Nat) (s : W) : Table where
  q f k := put u p f m (r.R k) s
  v f k := match k with
    | 0 => L.z * u.B f p.c p.d (m::s)
    | i+1 => put u p f m (T L p (r.R i)) s

variable {s : W} {m n : Nat}

theorem put_unit (f : Mark) (m : Nat) (s : W) :
    put u p f m unit s =
    u.x * (u.B f p.c p.d s + f m * L.t * unit s) := by
  rw [put,conv]
  simp only [Rat.mul_comm (pre u p f _ _),part_r]
  simp [pre,Cfg.extend,hi]

theorem tab_row (hs : good s) (hm : small m s) (pm : 0 < m) (pd : p.d = 0)
    (f : Mark) (i : Nat) :
    (tab u r m s).v f i = L.z * (tab u r m s).q f i + (tab u r m s).v f (i+1) := by
  have ps : pos s := fun x hx => Nat.lt_trans pm (hm x hx)
  cases i with
  | zero =>
    simp only [tab,r.zero,put_min u p f pd hs hm pm]
    have e : T L p unit = A L p := funext (op_unit L p true)
    simp only [T,mulF,put_add,put_scale]
    unfold T at e; rw [e]; grind
  | succ i =>
    have a := put_eq u p f (m:=m) ((identities r hs ps pd i).1)
    unfold inc at a
    rw [put_add,put_scale] at a
    exact a

theorem tab_step (hs : good s) (hn : small n s) (pn : 0 < n) (pd : p.d = 0)
    (m : Nat) : Step u.x L.z (gate p.c n L.t) m n (tab u r n s) (tab u r m (n::s)) := by
  have ps : pos s := fun x hx => Nat.lt_trans pn (hn x hx)
  intro f
  constructor
  · simp only [tab,r.zero,put_scale,put_unit,show unit (n::s) = 0 from rfl]
    grind
  intro k
  have e : Local s (J L p (r.R k)) (fun y =>
      T L p (r.R k) y + (k:Rat) * (r.R (k+1) y + T L p (r.R (k+1)) y)) := by
    intro y h
    have l := (identities r hs ps pd k).2 y h
    unfold K H at l; grind only
  have d : Local s (D n (r.R (k+1))) (fun y =>
      T L p (r.R k) y + (k:Rat) * (r.R (k+1) y + T L p (r.R (k+1)) y) +
      gate p.c n L.t * r.R k y) := by
    intro y h
    rw [D,r.next _ _ (hs.sub h) (hn.sub h) pn,e _ h]
  simp only [tab,put_step u p f hs hn m _ (r.nil k),put_eq u p f (m:=m) d,
    put_reset u p f hs hn]
  unfold H
  simp only [put_add,put_scale]
  grind only
end LF
