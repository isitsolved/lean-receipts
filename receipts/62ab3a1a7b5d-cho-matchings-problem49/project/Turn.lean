import Bridge
namespace Cho
open Sum H
structure Turn (α : Type) where
  go : α → α
  twice : ∀ x, go (go x) = x
attribute [simp] Turn.twice
variable {α β : Type}
def Turn.ident (α : Type) : Turn α := ⟨id,by simp⟩
def Turn.sum (s : Turn α) (t : Turn β) : Turn (α ⊕ β) :=
  ⟨Sum.map s.go t.go,by intro x; cases x <;> simp⟩
def Turn.back (t : Turn β) (e : Iso α β) : Turn α :=
  ⟨fun x => e.g (t.go (e.f x)),by simp⟩
def Turn.wire (t : Turn (α ⊕ β)) (s : Turn β) : Iso (α ⊕ β) (α ⊕ β) :=
  (Iso.inv (Sum.map id s.go) (by intro x; cases x <;> simp)).thenI (Iso.inv t.go t.twice)

theorem return_wire (t : Turn (α ⊕ β)) (s : Turn β) (p : Pool β) (x : α) :
    out (t.wire s) p (out (t.wire s) p x) = x := by
  let e := t.wire s
  let f := Sum.map (id : α → α) s.go
  have inv (u) : f (f u)=u := by cases u <;> simp [f]
  have aux {a b} (r : Run e.rev a b) : Run e (f a) b := by
    induction r with
    | @stop u y h =>
      change f (t.go _) = inl _ at h
      apply Run.stop
      change t.go (f (f _)) = _
      rw [inv]; change t.go u = f (inl y); rw [← h,inv]
    | @more u z y h _ ih =>
      change f (t.go u) = inr z at h
      apply Run.more (z:=s.go z) _ ih
      change t.go (f (f u)) = f (inr z)
      rw [inv,← h,inv]
  exact (out_run e p _).unique (aux ((out_run e p x).reverse (fun _ h => .stop h)))

def Turn.hide (t : Turn (α ⊕ β)) (s : Turn β) (p : Pool β) : Turn α :=
  ⟨out (t.wire s) p,return_wire t s p⟩

variable {n h k : Nat}
def changeBit (t : Tile k) (b : Bool) : Tile k :=
  ⟨b,if t.a=b then t.i else k-t.i,by have := t.bd; split <;> omega⟩
def lastSwap (s : ∀ k, Turn (H n k)) : Turn (H (n+1) k) := by
  refine ⟨fun | up p => up ((s _).go p)
              | dn p t b => dn ((s _).go p) (changeBit t b) t.a,?_⟩
  intro x
  cases x with
  | up p => simp
  | dn p t b =>
    rcases t with ⟨a,i,bd⟩; cases a <;> cases b <;> simp [changeBit] <;> omega
def Good (s : Turn (H n k)) := ∀ p, val (s.go p) = (val p).sw
theorem lastVal (s : ∀ k, Turn (H n k)) (v : ∀ k, Good (s k)) (p : H (n+1) (h+1)) :
    bal ((lastSwap s).go p) = (bal p).sw ∧ extra ((lastSwap s).go p) = (extra p).sw := by
  cases p with
  | up p =>
    have e := lengthH p
    have d := lengthH ((s _).go p)
    have : downs ((s _).go p) = downs p := by omega
    simp [lastSwap,bal,extra,v _ _,this,W.z,W.sw]
  | dn p t b =>
    rcases t with ⟨a,i,bd⟩
    cases a <;> cases b <;>
      simp [changeBit,lastSwap,bal,extra,v _ _,val,Tile.cost,Tile.rank,W.z,W.raise,W.sw] <;> omega

def mass (x : W) := x.a+x.c
def stage (s : ∀ k, Turn (H n k)) (h : Nat) (r : Turn (H (n+1) (h+1))) :=
  (((lastSwap s).sum r).back (bridge n h)).hide (lastSwap s) (pool (n+1) (h+1))

theorem stage_law (s : ∀ k, Turn (H n k)) (v : ∀ k, Good (s k)) (h d : Nat)
    (r : Turn (H (n+1) (h+1)))
    (ih : ∀ p, mass (val p)<d → val (r.go p) = (val p).sw)
    (x : H (n+1) (h+1)) (bd : mass (val x)<d+1) :
    val ((stage s h r).go x) = (val x).sw := by
  let e := bridge n h
  let t : Turn (H (n+1) (h+1)) := lastSwap s
  let j := (t.sum r).back e
  have act (a : sides n h) (g : mass (sourceW a)<d+1) :
      sourceW (j.go a) = (sourceW a).sw := by
    change sourceW (e.g ((t.sum r).go (e.f a))) = _
    have inv (y) : sourceW (e.g y) = targetW y := by
      have m := (bridge_law (e.g y)).symm
      change _ = targetW (e.f (e.g y)) at m
      rwa [e.fg] at m
    have link : targetW (e.f a)=sourceW a := bridge_law _
    rw [inv,← link]; rw [← link] at g
    cases eq : e.f a with
    | inl p => exact (lastVal s v p).1
    | inr p =>
      rw [eq] at g
      have a : mass (val p)<d := by unfold mass; simp [targetW,mass,W.z] at g; omega
      change (val (r.go p)).z _ = ((val p).z _).sw
      rw [ih _ a]; rfl
  refine cut_law (e:=j.wire t) (pool (n+1) (h+1)) (fun p => (val p).sw) val extra
    (fun z => mass z<d+1) ?_ x (by simpa [mass,W.sw,Nat.add_comm] using bd)
  rintro (p|p) g
  · exact act (inl p) (by simpa [mass,W.sw,Nat.add_comm,sourceW] using g)
  · change mass (extra p)<d+1 at g
    have u : extra (t.go p) = (extra p).sw := (lastVal s v p).2
    have a := act (inr (t.go p)) (by simpa [sourceW,u,mass,W.sw,Nat.add_comm] using g)
    rw [show sourceW (inr (t.go p)) = _ from u,swsw] at a
    exact a

def iterate (s : ∀ k, Turn (H n k)) (h : Nat) : Nat → Turn (H (n+1) (h+1))
 | 0 => Turn.ident _
 | d+1 => stage s h (iterate s h d)
theorem iterate_law (s : ∀ k, Turn (H n k)) (v : ∀ k, Good (s k)) (h d : Nat) :
    ∀ x : H (n+1) (h+1), mass (val x)<d →
      val ((iterate s h d).go x) = (val x).sw := by
  induction d with
  | zero => intro _ h; omega
  | succ d ih => exact stage_law s v h d _ ih

def mirror : (n k : Nat) → Turn (H n k)
 | 0,_ => Turn.ident _
 | n+1,0 => lastSwap (mirror n)
 | n+1,h+1 => iterate (mirror n) h (n+2)
theorem mirror_law (n k : Nat) : Good (mirror n k) := by
  induction n generalizing k with
  | zero => intro p; cases p; rfl
  | succ n ih =>
    cases k with
    | zero =>
      intro p
      cases p with
      | dn p t b =>
        rcases t with ⟨a,i,bd⟩
        cases a <;> cases b <;>
          simp [mirror,lastSwap,val,ih _ _,changeBit,Tile.cost,Tile.rank,W.sw] <;> omega
    | succ h =>
      intro p
      apply iterate_law _ ih
      have := lengthH p
      have := reciprocity p
      unfold mass; omega
end Cho
