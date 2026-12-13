import CapWeb101

namespace CapShapes101
open CapImplicit101 CapFlex101 CapWeb101
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
variable {α β : Type} {d : ℕ} {u : Ultrafilter β} {a : β→α}

structure Curves (d:ℕ) where
  l : Poly
  m : Poly
  r : Poly
  dl : l.totalDegree≤d
  dm : m.totalDegree≤d
  dr : r.totalDegree≤d

structure Mark (d:ℕ) where
  C : Curves d
  x : Jet ℝ
  z : Jet ℝ
  p : Jet ℝ
  m : ℝ
  b : ℝ
  hx : Regular C.l x
  hz : Regular C.m z
  hp : Regular C.r p
  tri : Triple m b x z p


namespace Mark
def ratio (w:Mark d) := R w.m w.x w.z w.p
def test (w:Mark d) := H w.m w.x w.z w.p
def sum (w:Mark d) := S w.m w.x w.z w.p

def X (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).x)
def Z (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).z)
def P (u:Ultrafilter β) (w:β→Mark d) := liftJet u (fun b=>(w b).p)
def M (u:Ultrafilter β) (w:β→Mark d) := g u (fun b=>(w b).m)
def B (u:Ultrafilter β) (w:β→Mark d) := g u (fun b=>(w b).b)

theorem limit_hit (m c:β→ℝ) (r:β→Jet ℝ) (h:∀b,Hit (m b) (c b) (r b)) :
    Hit (g u m) (g u c) (liftJet u r) :=
  ⟨same (u:=u) (fun b=>(h b).point),diff (u:=u) (fun b=>(h b).trans)⟩

theorem triple (w:β→Mark d) :
    Triple (M u w) (B u w) (X u w) (Z u w) (P u w) :=
  ⟨limit_hit _ _ _ (fun b=>(w b).tri.left),limit_hit _ _ _ (fun b=>(w b).tri.middle),
    limit_hit _ _ _ (fun b=>(w b).tri.right),diff (u:=u) (fun b=>(w b).tri.zx),
    diff (u:=u) (fun b=>(w b).tri.px),diff (u:=u) (fun b=>(w b).tri.zp)⟩

theorem motion (δ:Motion u a) (w:β→Mark d) (f:α→Curves d)
    (hf:∀b,(w b).C=f (a b)) :
    Travels δ (X u w) ∧ Travels δ (Z u w) ∧ Travels δ (P u w) := by
  refine ⟨travels δ _ (fun i=>(f i).l) (fun i=>(f i).dl) ?_,
    travels δ _ (fun i=>(f i).m) (fun i=>(f i).dm) ?_,
    travels δ _ (fun i=>(f i).r) (fun i=>(f i).dr) ?_⟩
  · intro b
    rw [←hf]
    exact (w b).hx
  · intro b
    rw [←hf]
    exact (w b).hz
  · intro b
    rw [←hf]
    exact (w b).hp

theorem r_eq (w:β→Mark d) :
    R (M u w) (X u w) (Z u w) (P u w) = g u (fun b=>(w b).ratio) := rfl
theorem h_eq (w:β→Mark d) :
    H (M u w) (X u w) (Z u w) (P u w) = g u (fun b=>(w b).test) := rfl
theorem s_eq (w:β→Mark d) :
    S (M u w) (X u w) (Z u w) (P u w) = g u (fun b=>(w b).sum) := rfl
end Mark

open Mark
def Bad (d:ℕ) := {w:Mark d // w.sum ≠ 0}
def observation (w:Bad d) := (w.val.C,w.val.z.x,w.val.test)

theorem tangent_limit (d:ℕ) : Bounded (@observation d) (fun w=>w.val.p.x) := by
  apply bound
  intro U δ dp
  let w := fun b:Bad d=>b.val
  have h := triple (u:=U) w
  obtain ⟨a,c,e⟩:=motion δ w Prod.fst (fun _=>rfl)
  have dz : δ (Z U w).x=0 :=
    fixed U observation δ (fun y=>y.2.1)
  have dh : δ (H (M U w) (X U w) (Z U w) (P U w))=0 := by
    rw [h_eq]
    exact fixed U observation δ (fun y=>y.2.2)
  have nz : S (M U w) (X U w) (Z U w) (P U w) ≠ 0 := by
    rw [s_eq]
    exact diff (u:=U) (s:=fun _=>0) (fun b:Bad d=>b.property)
  rw [h.web a c e dz] at dh
  have dm := (mul_eq_zero.mp dh).resolve_left (div_ne_zero nz h.middle.nz)
  change δ (P U w).x=1 at dp
  rw [h.right.axis e h.middle c dz,dm,mul_zero] at dp
  exact zero_ne_one dp

structure Pair (d:ℕ) where
  left : Mark d
  right : Mark d
  eq : left.C=right.C
  same : left.z.x=right.z.x

namespace Pair
def rate (w:Pair d) := w.left.ratio/w.right.ratio
def ends (w:Pair d) := (w.left.x.x,w.right.x.x)
def cost (w:Pair d) := (w.left.C,w.left.p.x,w.right.p.x,w.rate)

theorem fixed_z (w:β→Pair d) :
    (Z u (fun b=>(w b).left)).x=(Z u (fun b=>(w b).right)).x :=
  CapImplicit101.same (u:=u) (fun b=>(w b).same)

theorem moved (δ:Motion u a) (w:β→Pair d) (f:α→Curves d)
    (hf:∀b,(w b).left.C=f (a b))
    (hx:δ (g u (fun b=>(w b).left.x.x))=0)
    (hy:δ (g u (fun b=>(w b).right.x.x))=0)
    (hp:δ (g u (fun b=>(w b).left.p.x))=1) :
    δ (g u (fun b=>(w b).right.p.x)) = g u (fun b=>(w b).rate) := by
  let l := fun b=>(w b).left
  let r := fun b=>(w b).right
  obtain ⟨x,z,p⟩ := motion δ l f hf
  obtain ⟨y,t,q⟩ := motion δ r f (fun b=>(w b).eq.symm.trans (hf b))
  have e:=congrArg δ (fixed_z (u:=u) w)
  change δ (Z u l).x=δ (Z u r).x at e
  rw [(triple l).ratio x z p hx,(triple r).ratio y t q hy] at e
  change δ (P u l).x=1 at hp
  rw [hp,mul_one,mul_comm] at e
  change δ (P u r).x = R (M u l) (X u l) (Z u l) (P u l) /
    R (M u r) (X u r) (Z u r) (P u r)
  exact (eq_div_iff (triple r).nz).mpr e.symm
end Pair

def Off (d:ℕ) := {w:Pair d // w.left.test≠w.right.test}

theorem position_limit (d:ℕ) :
    Bounded (fun b:Off d=>b.val.cost) (fun b=>b.val.left.z.x) := by
  apply bound
  intro U δ dz
  let w := fun b:Off d=>b.val
  let a := fun b:Off d=>(w b).cost
  let l := fun b:Off d=>(w b).left
  let r := fun b:Off d=>(w b).right
  obtain ⟨x,z,p⟩ := motion δ l Prod.fst (fun _=>rfl)
  obtain ⟨y,t,q⟩ := motion δ r Prod.fst (fun b=>(w b).eq.symm)
  have dl : δ (P U l).x=0 := fixed U a δ (fun v=>v.2.1)
  have dr : δ (P U r).x=0 := fixed U a δ (fun v=>v.2.2.1)
  have de : δ (R (M U l) (X U l) (Z U l) (P U l) /
      R (M U r) (X U r) (Z U r) (P U r))=0 :=
    fixed U a δ (fun v=>v.2.2.2)
  have hl:=triple (u:=U) l
  have hr:=triple (u:=U) r
  have e:=ld_div (δ:=δ) hl.nz hr.nz
  rw [ld,de,zero_div,hl.logratio x z p dl,hr.logratio y t q dr] at e
  have ez : (Z U l).x=(Z U r).x := Pair.fixed_z w
  change δ (Z U l).x=1 at dz
  rw [←ez,dz,mul_one,mul_one] at e
  have ne : H (M U l) (X U l) (Z U l) (P U l) ≠ H (M U r) (X U r) (Z U r) (P U r) := by
    rw [h_eq,h_eq]
    exact diff (u:=U) (fun b:Off d=>b.property)
  exact ne (sub_eq_zero.mp e.symm)

structure Unequal (d:ℕ) where
  t : Pair d
  r : Pair d
  eq : t.left.C=r.left.C
  sameP : t.left.p.x=r.left.p.x
  sameQ : t.right.p.x=r.right.p.x
  ne : t.rate≠r.rate

def data (w:Unequal d) := (w.t.left.C,w.t.ends,w.r.ends)

theorem row_limit (d:ℕ) : Bounded (@data d) (fun w=>w.t.left.p.x) := by
  apply bound
  intro U δ dp
  have left := Pair.moved δ Unequal.t Prod.fst (fun _=>rfl)
    (fixed U data δ (fun w=>w.2.1.1)) (fixed U data δ (fun w=>w.2.1.2)) dp
  have e : g U (fun w:Unequal d=>w.t.left.p.x)=g U (fun w=>w.r.left.p.x) :=
    same (fun w=>w.sameP)
  rw [e] at dp
  have right := Pair.moved δ Unequal.r Prod.fst (fun w=>w.eq.symm)
    (fixed U data δ (fun w=>w.2.2.1)) (fixed U data δ (fun w=>w.2.2.2)) dp
  have eq : g U (fun w:Unequal d=>w.t.right.p.x)=g U (fun w=>w.r.right.p.x) :=
    same (fun w=>w.sameQ)
  exact diff (u:=U) (fun w:Unequal d=>w.ne) (left.symm.trans ((congrArg δ eq).trans right))
end
end CapShapes101
#print axioms CapShapes101.tangent_limit
#print axioms CapShapes101.position_limit
#print axioms CapShapes101.row_limit
