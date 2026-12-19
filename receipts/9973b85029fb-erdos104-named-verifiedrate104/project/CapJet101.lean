import CapWindow101

/-!
# Common-role first-order limits from normalized two-role data

No differentiability of line measures or control of their total variation
is an input. The pair error is centered by one scalar per pair and divided
by a common vanishing scale. Purely scalar convergence then supplies the
partner-independent first-order functional on the shared coordinate.
-/
namespace CapJet101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {x y r : R}
  {f g t b : Nat → R}

def Tends (f : Nat → R) (x : R) := ∀ ε : R, 0 < ε →
  ∃ N : Nat, ∀ n : Nat, N ≤ n → Box ε (f n-x)

theorem tend_const (x : R) : Tends (fun _ => x) x :=
  fun _ he => ⟨0,fun _ _ => by unfold Box; grind⟩

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Tends.congr (h : Tends f x) (he : ∀ n, f n=g n) : Tends g x := by
  rw [← funext he]
  exact h

theorem Tends.unique (hx : Tends f x) (hy : Tends f y) : x=y := by
  suffices hh : x-y=0 by grind
  apply zero_box
  intro ε he
  have := halve ε
  obtain ⟨n,hn⟩ := hx (ε/2) (by grind)
  obtain ⟨m,hm⟩ := hy (ε/2) (by grind)
  have h₁ := hn (n+m) (by omega)
  have h₂ := hm (n+m) (by omega)
  unfold Box at *
  grind

theorem Tends.add (hf : Tends f x) (hg : Tends g y) :
    Tends (fun n => f n+g n) (x+y) := by
  intro ε he
  have := halve ε
  obtain ⟨n,hn⟩ := hf (ε/2) (by grind)
  obtain ⟨m,hm⟩ := hg (ε/2) (by grind)
  refine ⟨n+m,?_⟩
  intro k hk
  have h₁ := hn k (by omega)
  have h₂ := hm k (by omega)
  unfold Box at *
  grind

theorem Tends.sub (hf : Tends f x) (hg : Tends g y) :
    Tends (fun n => f n-g n) (x-y) := by
  intro ε he
  have := halve ε
  obtain ⟨n,hn⟩ := hf (ε/2) (by grind)
  obtain ⟨m,hm⟩ := hg (ε/2) (by grind)
  refine ⟨n+m,?_⟩
  intro k hk
  have h₁ := hn k (by omega)
  have h₂ := hm k (by omega)
  unfold Box at *
  grind

theorem scalar_box (x : R) : Box (1+x*x) x := by
  have := sq_nonneg (x+1)
  have := sq_nonneg (x-1)
  have := sq_nonneg x
  unfold Box
  grind

theorem Tends.mul (hf : Tends f x) (hg : Tends g y) :
    Tends (fun n => f n*g n) (x*y) := by
  intro ε he
  obtain ⟨δ,hd,hd',hp⟩ := arbitrarily_small (by grind : (0:R)<1) ε he (3+x*x+y*y)
  obtain ⟨n,hn⟩ := hf δ hd
  obtain ⟨m,hm⟩ := hg δ hd
  refine ⟨n+m,?_⟩
  intro k hk
  have h₁ := hn k (by omega)
  have h₂ := hm k (by omega)
  have h₃ := box_mul h₁ h₂
  have h₄ := box_mul h₁ (scalar_box y)
  have h₅ := box_mul (scalar_box x) h₂
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left hd' (by grind : 0 ≤ δ)
  unfold Box at *
  grind

abbrev Probe (R : Type) := Option (R×R)

def integral : Probe R → R
  | none => 1
  | some p => p.2*p.2

def fits (r : R) : Probe R → Prop
  | none => True
  | some p => Box (2*r) p.1 ∧ 0 < p.2 ∧ p.2 ≤ 5*r

abbrev Responses (R : Type) := Probe R → Nat → R

def residual (t : Nat → R) (F : Responses R) (u : Probe R) (n : Nat) :=
  (F u n-integral u)/t n

def jet (t b : Nat → R) (F G : Responses R) (u v : Probe R) (n : Nat) :=
  (F u n*G v n-b n*integral u*integral v)/t n

variable {F G H : Responses R} {P Q : Probe R → Probe R → R}
  {u v : Probe R} {c : Nat → R}

def Normal (F : Responses R) := ∀ n, F none n=1

def LimitPair (r : R) (t b : Nat → R) (F G : Responses R) (P : Probe R → Probe R → R) :=
  ∀ u v, fits r u → fits r v → Tends (jet t b F G u v) (P u v)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem jet_left (hF : Normal F) (hG : Normal G) (b t : Nat → R) (u : Probe R) (n : Nat) :
    jet t b F G u none n-jet t b F G none none n*integral u=residual t F u n := by
  unfold jet residual
  rw [hF n,hG n,integral]
  simp only [Field.div_eq_mul_inv]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem jet_right (hF : Normal F) (hG : Normal G) (b t : Nat → R) (v : Probe R) (n : Nat) :
    jet t b F G none v n-jet t b F G none none n*integral v=residual t G v n := by
  unfold jet residual
  rw [hF n,hG n,integral]
  simp only [Field.div_eq_mul_inv]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem jet_id (hF : Normal F) (hG : Normal G) (b t : Nat → R)
    (u v : Probe R) (n : Nat) (ht : t n≠0) :
    residual t F u n*integral v+integral u*residual t G v n+
      jet t b F G none none n*integral u*integral v+
      t n*residual t F u n*residual t G v n=jet t b F G u v n := by
  unfold jet residual
  rw [hF n,hG n,integral]
  simp only [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel ht
  grind

def left (P : Probe R → Probe R → R) (u : Probe R) := P u none-P none none*integral u
def right (P : Probe R → Probe R → R) (u : Probe R) := P none u-P none none*integral u

theorem LimitPair.left (hp : LimitPair r t b F G P) (hF : Normal F) (hG : Normal G)
    (hu : fits r u) : Tends (residual t F u) (CapJet101.left P u) :=
  ((hp u none hu True.intro).sub
    ((hp none none True.intro True.intro).mul (tend_const (integral u)))).congr (jet_left hF hG b t u)

theorem LimitPair.right (hp : LimitPair r t b F G P) (hF : Normal F) (hG : Normal G)
    (hv : fits r v) : Tends (residual t G v) (CapJet101.right P v) :=
  ((hp none v True.intro hv).sub
    ((hp none none True.intro True.intro).mul (tend_const (integral v)))).congr (jet_right hF hG b t v)

theorem LimitPair.expand (hp : LimitPair r t b F G P)
    (ht : Tends t 0) (hn : ∀ n, t n≠0) (hF : Normal F) (hG : Normal G)
    (hu : fits r u) (hv : fits r v) :
    P u v = CapJet101.left P u*integral v+integral u*CapJet101.right P v+P none none*integral u*integral v := by
  have hx := hp.left hF hG hu
  have hy := hp.right hF hG hv
  have h₀ := hp none none True.intro True.intro
  have hl := (((hx.mul (tend_const (integral v))).add ((tend_const (integral u)).mul hy)).add
    ((h₀.mul (tend_const (integral u))).mul (tend_const (integral v)))).add
    ((ht.mul hx).mul hy)
  have he := Tends.unique (hp u v hu hv)
    (hl.congr (fun n => jet_id hF hG b t u v n (hn n)))
  grind

def tentValue (F : Probe R → R) (a w : R) := F (some (a,w))

def Identifies (r : R) (D : (R → R → R) → R) (P Q : Probe R → Probe R → R) :=
  ∀ a w s h, Box (2*r) a → 0<w → w≤5*r → Box (2*r) s → 0<h → h≤5*r →
    D (xy a w s h)=P (some (a,w)) (some (s,h)) ∧
    D (zy a w s h)=Q (some (a,w)) (some (s,h))

def Sub (D : (R → R → R) → R) :=
  ∀ a w s h, D (fun x y => zy a w s h x y-xy (a-s) w s h x y)=
    D (zy a w s h)-D (xy (a-s) w s h)

variable {D : (R → R → R) → R}

theorem tangent (hp : LimitPair r t b F G P) (hq : LimitPair r t c H G Q)
    (ht : Tends t 0) (hn : ∀ n, t n≠0) (hF : Normal F) (hG : Normal G)
    (hH : Normal H) (hi : Identifies r D P Q) (hs : Sub D) :
    Tangent r D (tentValue (left P)) (tentValue (right P)) (tentValue (left Q))
      (P none none) (Q none none) := by
  refine ⟨hs,?_,?_⟩
  · intro a w s h ha hw hw' h₀ hh hh'
    have h₁ : Box (2*r) s := by unfold Box at *; grind
    rw [(hi a w s h ha hw (by grind) h₁ hh (by grind)).1]
    exact hp.expand ht hn hF hG (u := some (a,w)) (v := some (s,h))
      ⟨ha,hw,by grind⟩ ⟨h₁,hh,by grind⟩
  · intro a w s h ha hw hw' h₀ hh hh'
    have h₁ : Box (2*r) s := by unfold Box at *; grind
    have h₂ : Box (2*r) a := by unfold Box at *; grind
    have hv : fits r (some (s,h)) := ⟨h₁,hh,by grind⟩
    have he := (hq.right hH hG hv).unique (hp.right hF hG hv)
    rw [(hi a w s h h₂ hw (by grind) h₁ hh (by grind)).2]
    rw [hq.expand ht hn hH hG (u := some (a,w)) (v := some (s,h)) ⟨h₂,hw,by grind⟩ hv,he]
    rfl

def PositivePair (r : R) (F G : Responses R) (P : Probe R → Probe R → R) :=
  ∀ u v, fits r u → fits r v → Tends (fun n => F u n*G v n) (P u v)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem PositivePair.left (hp : PositivePair r F G P) (hG : Normal G)
    (hu : fits r u) : Tends (F u) (P u none) :=
  (hp u none hu True.intro).congr (fun n => by rw [hG n]; grind)

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem PositivePair.right (hp : PositivePair r F G P) (hF : Normal F)
    (hv : fits r v) : Tends (G v) (P none v) :=
  (hp none v True.intro hv).congr (fun n => by rw [hF n]; grind)

theorem PositivePair.expand (hp : PositivePair r F G P)
    (hF : Normal F) (hG : Normal G) (hu : fits r u) (hv : fits r v) :
    P u v=P u none*P none v :=
  (hp u v hu hv).unique ((hp.left hG hu).mul (hp.right hF hv))

def Dom (r : R) (D : (R → R → R) → R) :=
  ∀ a w s h, (∀ x y, Box (h*xy 0 (5*r) s h x y) (r*error a w s h x y)) →
    Box (h*D (xy 0 (5*r) s h)) (r*D (error a w s h))

theorem product {L M : R} (hp : PositivePair r F G P) (hq : PositivePair r H G Q)
    (hF : Normal F) (hG : Normal G) (hH : Normal H)
    (hi : Identifies r D (fun u v => L*P u v) (fun u v => M*Q u v))
    (hl : 0 < L) (hs : Sub D) (hd : Dom r D) :
    CapSlide101.Product r D (tentValue (fun u => P u none)) (tentValue (P none))
      (tentValue (fun u => Q u none)) L M := by
  refine ⟨hl,hs,hd,?_,?_⟩
  · intro a w s h ha hw hw' h₀ hh hh'
    have h₁ : Box (2*r) s := by unfold Box at *; grind
    rw [(hi a w s h ha hw hw' h₁ hh (by grind)).1]
    dsimp only
    rw [hp.expand hF hG (u := some (a,w)) (v := some (s,h))
      ⟨ha,hw,hw'⟩ ⟨h₁,hh,by grind⟩]
    unfold tentValue
    grind
  · intro a w s h ha hw hw' h₀ hh hh'
    have h₁ : Box (2*r) s := by unfold Box at *; grind
    have h₂ : Box (2*r) a := by unfold Box at *; grind
    have hv : fits r (some (s,h)) := ⟨h₁,hh,by grind⟩
    have he := (hq.right hH hv).unique (hp.right hF hv)
    rw [(hi a w s h h₂ hw (by grind) h₁ hh (by grind)).2]
    dsimp only
    rw [hq.expand hH hG (u := some (a,w)) (v := some (s,h)) ⟨h₂,hw,by grind⟩ hv,he]
    unfold tentValue
    grind

end CapJet101

#print axioms CapJet101.Tends.unique
#print axioms CapJet101.Tends.mul
#print axioms CapJet101.jet_id
#print axioms CapJet101.LimitPair.expand
#print axioms CapJet101.tangent
#print axioms CapJet101.PositivePair.expand
#print axioms CapJet101.product
