import Point
namespace Cho
open H Sum
variable {n h k : Nat}
abbrev Y (n h : Nat) := H n (h+2) × Tile (h+1) × Bool × Bool
def spanY (x : Y n h) := if x.2.2.1=x.2.2.2 then 0 else h+1
def botY (x : Y n h) : W :=
  let (p,t,b,z) := x
  if z then (val (dn p t b)).z (h+if b then h+1 else 0) else val (dn p t b)
def seat (x : Pack n h) : Cell (@spanY n h) :=
  let (u,t,p) := x
  ⟨(p,t,!u.a,u.a),u.rank,by
    rcases u with ⟨_|_,i,bd⟩ <;> simp [spanY,Tile.rank] <;> omega⟩
def unseat (x : Cell (@spanY n h)) : Pack n h :=
  match x with
  | ⟨(p,t,b,z),i,v⟩ => (⟨z,if z then h-i else i,by
      cases z <;> cases b <;> simp [spanY] at v ⊢ <;> omega⟩,t,p)
def seats (n h : Nat) : Iso (Pack n h) (Cell (@spanY n h)) := by
  refine ⟨seat,unseat,?_,?_⟩
  · rintro ⟨⟨_|_,i,bd⟩,t,p⟩ <;> simp [seat,unseat,Tile.rank] <;> omega
  · rintro ⟨⟨p,t,_|_,_|_⟩,i,v⟩ <;> simp [spanY,seat,unseat,Tile.rank] at v ⊢ <;> omega
theorem seat_law (x : Pack n h) : lowCell botY (seat x)=price x := by
  rcases x with ⟨⟨_|_,i,bd⟩,t,p⟩ <;>
    simp [lowCell,seat,botY,price,W.z,W.raise,val,Tile.cost,Tile.rank] <;> omega
def strands (n h : Nat) : Iso (X n h ⊕ Y n h) (X n h ⊕ Y n h) :=
  rails len spanY ((pointing n h).thenI (seats n h)) ((pool n h).prod bits)
    ((pool n (h+2)).prod ((tiles (h+1)).prod (bits.prod bits)))
theorem strands_law (x : X n h ⊕ Y n h) :
    Sum.elim base (top spanY botY) ((strands n h).f x) = Sum.elim (top len base) botY x :=
  rails_law _ _ _ _ _ _ _ (fun i => (seat_law (pull i)).trans (point_weight i)) x

-- Normal and balanced weights. The latter is symmetric by a last-step swap.
def bal : H (n+1) (h+1) → W
 | up p => val p
 | dn p t b => (val (dn p t b)).raise (if b then h+1 else 0)
def extra : H (n+1) (h+1) → W
 | up p => (val p).z (2*h+1+2*downs p)
 | dn p t b => (bal (dn p t b)).z h
abbrev sides (n h : Nat) := H (n+1) (h+1) ⊕ H (n+1) (h+1)
def ports (n h : Nat) : Iso (sides n h) (X n h ⊕ Y n h) := by
  refine ⟨fun | .inl (.up p) => .inl (p,false)
              | .inr (.up p) => .inl (p,true)
              | .inl (.dn p t b) => .inr (p,t,b,false)
              | .inr (.dn p t b) => .inr (p,t,b,true),
          fun | .inl (p,false) => .inl (.up p)
              | .inl (p,true) => .inr (.up p)
              | .inr (p,t,b,false) => .inl (.dn p t b)
              | .inr (p,t,b,true) => .inr (.dn p t b),?_,?_⟩
  · intro x; unfold sides at x; cases x with
    | inl p | inr p => cases p <;> rfl
  · rintro (⟨p,_|_⟩|⟨p,t,b,_|_⟩) <;> rfl

def sourceW : sides n h → W := Sum.elim val extra
def targetW : sides n h → W := Sum.elim bal (fun p => (val p).z (2*h+1))
def bridge (n h : Nat) := ((ports n h).thenI (strands n h)).thenI (ports n h).rev
theorem bridge_law (x : sides n h) :
    targetW ((bridge n h).f x) = sourceW x := by
  have a (v : X n h ⊕ Y n h) :
      targetW ((ports n h).g v) = Sum.elim base (top spanY botY) v := by
    rcases v with ⟨p,_|_⟩|⟨p,t,_|_,_|_⟩ <;>
      simp [targetW,ports,base,top,botY,spanY,val,bal,W.raise,W.z] <;> omega
  unfold bridge
  simp only [Iso.thenI,Iso.rev,a,strands_law]
  unfold sides at x
  cases x with
  | inl p | inr p =>
    cases p with
    | up p => have := dc p; simp [ports,sourceW,top,base,extra,len,W.z,W.raise,val] <;> omega
    | dn p t b => cases b <;> simp [ports,sourceW,botY,extra,bal,W.z,W.raise,val] <;> omega
end Cho
