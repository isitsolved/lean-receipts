import Trail
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
open Classical
variable {a b : Arc} {s t : Board} {x y z u v n m : Nat}
def Mirror (a : Arc) (x y : Nat) :=
  ∃ l r k j, EndAt (rev a) l ∧ EndAt a r ∧ Walk a k l x ∧ Walk a j x r ∧
    Walk a j l y ∧ Walk a k y r
theorem Mirror.symm (p : Mirror a x y) : Mirror a y x := by
  obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p; exact ⟨l,r,j,k,f,g,e,u,c,d⟩
theorem Mirror.flip (p : Mirror a x y) : Mirror (rev a) x y := by
  obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p; exact ⟨r,l,j,k,g,f,d.flip,c.flip,u.flip,e.flip⟩
theorem Mirror.unique (h : Linear s a) (p : Mirror a x y) (q : Mirror a x z) : y=z := by
  obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p
  obtain ⟨l',r',k',j',f',g',c',d',e',u'⟩ := q
  have t : k=k' := Dist.unique h.flip ⟨_,c.flip,f⟩ ⟨_,c'.flip,f'⟩
  have b : j=j' := Dist.unique h ⟨_,d,g⟩ ⟨_,d',g'⟩
  subst k' j'
  cases c.flip.unique h.flip c'.flip
  exact e.unique h e'
theorem Mirror.move (h : Linear s a) (p : Mirror a x y) (b : a x z) :
    ∃ v, Mirror a z v ∧ a v y := by
  obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p
  cases d with
  | nil => exact False.elim (g _ b)
  | @cons _ w _ j b' d =>
    cases h.out b b'
    obtain ⟨v,e1,e2⟩ := e.split (n:=j) (m:=1)
    cases e2 with
    | cons t t' =>
      cases t'
      exact ⟨v,⟨l,r,k+1,j,f,g,c.add (.cons b (.nil _)),d,e1,.cons t u⟩,t⟩
theorem Walk.last (h : Linear s a) (p : Walk a n x y) (hi : x ∈ s) : y ∈ s := by
  induction p with
  | nil => assumption
  | cons v _ ih => exact ih (h.mem v).2
theorem Mirror.mem (h : Linear s a) (p : Mirror a x y) (hi : x ∈ s) : y ∈ s := by
  obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p
  exact e.last h (c.flip.last h.flip hi)
def mirror (a : Arc) (x : Nat) :=
  if h : ∃ y, Mirror a x y then h.choose else x
theorem Mirror.eq (h : Linear s a) (p : Mirror a x y) : mirror a x=y := by
  unfold mirror; split
  · exact Mirror.unique h (Exists.choose_spec (by assumption)) p
  · exact False.elim (by rename_i w; exact w ⟨_,p⟩)
theorem mirCases (a : Arc) (x : Nat) :
    Mirror a x (mirror a x) ∨ (mirror a x=x ∧ ¬∃ y, Mirror a x y) := by
  unfold mirror; split
  · rename_i h; exact .inl h.choose_spec
  · exact .inr ⟨rfl,by assumption⟩
theorem twice (h : Linear s a) (x : Nat) : mirror a (mirror a x)=x := by
  rcases mirCases a x with u|⟨u,_⟩
  · exact u.symm.eq h
  · rw [u,u]
theorem mirMem (h : Linear s a) (hx : x ∈ s) : mirror a x ∈ s := by
  rcases mirCases a x with u|⟨u,_⟩
  · exact u.mem h hx
  · rwa [u]
theorem mirPerm (h : Linear s a) : (s.l.map (mirror a)).Perm s.l :=
  bijPerm (fun _ hx => mirMem h hx)
    (fun i _ j _ eq => by simpa only [twice h] using congrArg (mirror a) eq)
    (fun i hi => ⟨_,mirMem h hi,twice h i⟩)

theorem Walk.mono {w : Nat → Nat} (h : ∀ i j, a i j → w i ≤ w j) (p : Walk a n x y) :
    w x ≤ w y := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons t _ ih => exact Nat.le_trans (h _ _ t) ih

theorem mirOrder (h : Linear s a) {w : Nat → Nat} (m : ∀ i j, a i j → w i ≤ w j)
    (u : a x y) : w (mirror a y) ≤ w (mirror a x) := by
  rcases mirCases a x with p|⟨eq,np⟩
  · obtain ⟨v,q,b⟩ := p.move h u
    rw [q.eq h]; exact m _ _ b
  rcases mirCases a y with q|⟨eq',_⟩
  · obtain ⟨v,p,_⟩ := q.flip.move h.flip u
    exact False.elim (np ⟨_,p.flip⟩)
  rw [eq,eq']
  by_cases cyc : ∃ k, Walk a (k+1) x x
  · obtain ⟨k,v⟩ := cyc
    cases v with
    | cons t r => cases h.out u t; exact r.mono m
  have ne : ∀ k, ¬Walk a (k+1) x x := fun k b => cyc ⟨k,b⟩
  obtain ⟨j,r,d,g⟩ := finish h (h.mem u).1 ne
  obtain ⟨k,l,c,f⟩ := finish h.flip (h.mem u).1 (fun k v => ne k v.flip)
  have path : Walk a (j+k) l r := by rw [Nat.add_comm]; exact c.flip.add d
  obtain ⟨v,b,t⟩ := path.split
  exact False.elim (np ⟨v,l,r,k,j,f,g,c.flip,d,b,t⟩)
end
end Orbit
