import Paths
namespace Cho
open H
variable {n h : Nat}
abbrev X (n h : Nat) := H n h × Bool
def len (x : X n h) : Nat := if x.2 then 2*(downs x.1-(val x.1).c) else 2*(val x.1).c
def base (x : X n h) := if x.2 then (val x.1).z (2*h+1+2*(val x.1).c) else val x.1
abbrev Dot (n h : Nat) := Cell (@len n h)
abbrev Pack (n h : Nat) := Tile h × Tile (h+1) × H n (h+2)
def price (x : Pack n h) : W :=
  let (t,u,p) := x
  ⟨(val p).a+bit t.a+bit u.a,(val p).c+1,(val p).w+t.cost+u.cost⟩
def dotUp (x : Dot n h) : Dot (n+1) (h+1) :=
  ⟨(up x.row.1,x.row.2),x.i,x.lt⟩
def dotDn (t : Tile h) (b : Bool) (x : Dot n (h+1)) : Dot (n+1) h :=
  ⟨(dn x.row.1 t b,x.row.2),x.i+(if x.row.2 && !b then 2 else 0),by
    rcases x with ⟨⟨p,_|_⟩,i,v⟩ <;> cases b <;> unfold len at v ⊢ <;> simp [val,downs] at v ⊢ <;> omega⟩
def dotNew (p : H n (h+1)) (t : Tile h) (a : Bool) (i : Nat) (v : i<2) : Dot (n+1) h :=
  ⟨(dn p t (!a),a),if a then 1-i else 2*(val p).c+i,by
    have := dc p
    cases a <;> simp [len,val,downs] <;> omega⟩
def add2 (t : Tile h) : Tile (h+2) := ⟨t.a,t.i+2,by have := t.bd; omega⟩
def packUp (x : Pack n h) : Pack (n+1) (h+1) :=
  (x.2.1,add2 x.1,up x.2.2)
def packDn (t : Tile h) (b : Bool) (x : Pack n (h+1)) : Pack (n+1) h :=
  (t,x.1,dn x.2.2 x.2.1 b)
def packNew (p : H n (h+1)) (t : Tile h) (a : Bool) (i : Nat) (v : i<2) : Pack (n+1) h :=
  (t,⟨a,i,by omega⟩,up p)

def push : {n h : Nat} → Pack n h → Dot n h
 | 0,_,(_,_,p) => nomatch p
 | _+1,_,(t,u,dn p w b) => dotDn t b (push (u,w,p))
 | _+1,h,(t,u,up p) =>
    if v : u.i < 2 then dotNew p t u.a u.i v
    else match h with
    | 0 => by have := u.bd; omega
    | l+1 => dotUp (push (⟨u.a,u.i-2,by have := u.bd; omega⟩,t,p))

def pull : {n h : Nat} → Dot n h → Pack n h
 | 0,_,⟨(nil,b),i,v⟩ => by cases b <;> simp [len,val,downs] at v
 | _+1,_+1,⟨(up p,a),i,v⟩ => packUp (pull ⟨(p,a),i,v⟩)
 | _+1,_,⟨(dn p t false,false),i,v⟩ => packDn t false (pull ⟨(p,false),i,by
      simp [len,val] at v ⊢; exact v⟩)
 | _+1,_,⟨(dn p t true,true),i,v⟩ => packDn t true (pull ⟨(p,true),i,by
      simpa [len,val,downs] using v⟩)
 | _+1,_,⟨(dn p t false,true),i,v⟩ =>
    if g : i < 2 then packNew p t true (1-i) (by omega)
    else packDn t false (pull ⟨(p,true),i-2,by simp [len,val,downs] at v ⊢; omega⟩)
 | _+1,_,⟨(dn p t true,false),i,v⟩ =>
    if g : i < 2*(val p).c then packDn t true (pull ⟨(p,false),i,g⟩)
    else packNew p t false (i-2*(val p).c) (by simp [len,val] at v; omega)

@[simp] theorem pullUp (x : Dot n h) : pull (dotUp x) = packUp (pull x) := by
  rcases x with ⟨⟨p,a⟩,i,v⟩; simp only [dotUp]; rw [pull.eq_def]; rfl
@[simp] theorem pullDn (t : Tile h) (b : Bool) (x : Dot n (h+1)) :
    pull (dotDn t b x) = packDn t b (pull x) := by
  rcases x with ⟨⟨p,_|_⟩,i,v⟩ <;> cases b <;> simp [dotDn,pull]
  all_goals split <;> first | rfl | exact False.elim (by unfold len at v; simp at v; omega)
@[simp] theorem pullNew (p : H n (h+1)) (t : Tile h) (a : Bool) (i : Nat) (v : i<2) :
    pull (dotNew p t a i v) = packNew p t a i v := by
  cases a <;> simp [dotNew,pull] <;> split <;> simp [packNew] <;> omega
@[simp] theorem pushUp (x : Pack n h) : push (packUp x) = dotUp (push x) := by
  rcases x with ⟨t,u,p⟩
  simp [packUp,add2,push,show ¬t.i+2<2 by omega]
@[simp] theorem pushDn (t : Tile h) (b : Bool) (x : Pack n (h+1)) :
    push (packDn t b x) = dotDn t b (push x) := by
  rcases x with ⟨u,v,p⟩; rw [packDn,push]
@[simp] theorem pushNew (p : H n (h+1)) (t : Tile h) (a : Bool) (i : Nat) (v : i<2) :
    push (packNew p t a i v) = dotNew p t a i v := by
  simp [packNew,push,v]

theorem pull_push (x : Pack n h) : pull (push x) = x := by
  induction n generalizing h with
  | zero => rcases x with ⟨_,_,p⟩; cases p
  | succ n ih =>
    rcases x with ⟨t,⟨a,i,v⟩,p⟩
    cases p with
    | dn p w b =>
      rw [push,pullDn,ih]; rfl
    | up p =>
      rw [push]
      split
      · rw [pullNew]; rfl
      · rename_i g; change ¬i<2 at g; cases h with
        | zero => omega
        | succ h =>
          simp only [pullUp,ih,packUp,add2]
          simp; omega

theorem push_pull (x : Dot n h) : push (pull x) = x := by
  induction n generalizing h with
  | zero =>
    rcases x with ⟨⟨p,b⟩,i,v⟩; cases p; cases b <;> simp [len,val,downs] at v
  | succ n ih =>
    rcases x with ⟨⟨p,b⟩,i,v⟩
    cases p with
    | up p => simp [pull,ih,dotUp]
    | dn p t c =>
      cases b <;> cases c <;> rw [pull] <;> (try split) <;>
        simp [ih,dotDn,dotNew] <;> omega
def pointing (n h : Nat) : Iso (Dot n h) (Pack n h) :=
  ⟨pull,push,push_pull,pull_push⟩

theorem priceUp (x : Dot n h) (e : price (pull x) = lowCell base x) :
    price (pull (dotUp x)) = lowCell base (dotUp x) := by
  rw [pullUp]
  generalize pull x = u at *
  rcases u with ⟨⟨a,j,bd⟩,⟨b,r,hb⟩,p⟩
  rcases x with ⟨⟨y,_|_⟩,i,v⟩ <;> cases a <;> cases b <;>
    simp [price,packUp,add2,lowCell,base,dotUp,val,W.raise,W.z,Tile.cost,Tile.rank] at e ⊢ <;> omega
theorem priceDn (t : Tile h) (b : Bool) (x : Dot n (h+1))
    (e : price (pull x) = lowCell base x) :
    price (pull (dotDn t b x)) = lowCell base (dotDn t b x) := by
  rw [pullDn]
  generalize pull x = u at *
  rcases u with ⟨r,s,p⟩
  rcases x with ⟨⟨y,_|_⟩,i,v⟩ <;> cases b <;>
    simp [price,packDn,lowCell,base,dotDn,val,W.raise,W.z] at e ⊢ <;> omega
theorem priceNew (p : H n (h+1)) (t : Tile h) (a : Bool) (i : Nat) (v : i<2) :
    price (pull (dotNew p t a i v)) = lowCell base (dotNew p t a i v) := by
  rw [pullNew]
  rcases t with ⟨_|_,r,hb⟩ <;> cases a <;> simp [price,packNew,lowCell,base,dotNew,val,W.raise,W.z,Tile.cost,Tile.rank] <;> omega
theorem point_weight (x : Dot n h) : price (pull x) = lowCell base x := by
  suffices aux : ∀ u : Pack n h, price (pull (push u)) = lowCell base (push u) by
    simpa only [push_pull] using aux (pull x)
  clear x
  induction n generalizing h with
  | zero => rintro ⟨_,_,p⟩; cases p
  | succ n ih =>
    rintro ⟨t,u,p⟩
    cases p with
    | dn p w b => rw [push]; exact priceDn _ _ _ (ih _)
    | up p =>
      rw [push]; split
      · apply priceNew
      · cases h with
        | zero => have := u.bd; omega
        | succ h => exact priceUp _ (ih _)
end Cho
