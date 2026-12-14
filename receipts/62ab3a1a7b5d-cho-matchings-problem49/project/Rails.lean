import Wire
namespace Cho
open Sum
structure W where
  a : Nat
  c : Nat
  w : Nat
  deriving DecidableEq, Repr
def W.raise (x : W) (i : Nat) : W := ⟨x.a,x.c,x.w+i⟩
def W.z (x : W) (i : Nat) : W := ⟨x.a+1,x.c+1,x.w+i⟩
def W.sw (x : W) : W := ⟨x.c,x.a,x.w⟩
@[simp] theorem swsw (x : W) : x.sw.sw=x := rfl
@[simp] theorem bump (x : W) (i : Nat) : (x.raise i).raise 1=x.raise (i+1) := by
  simp [W.raise,Nat.add_assoc]

variable {X Y Z : Type}
structure Cell (s : X → Nat) where
  row : X
  i : Nat
  lt : i < s row
def cellPool (p : Pool X) (s : X → Nat) : Pool (Cell s) :=
  ⟨p.items.flatMap (fun x => (List.finRange (s x)).map fun i => ⟨x,i.val,i.isLt⟩),
   by
     rintro ⟨x,i,h⟩
     apply List.mem_flatMap.mpr
     refine ⟨x,p.full x,?_⟩
     exact List.mem_map.mpr ⟨⟨i,h⟩,List.mem_finRange _,rfl⟩⟩
variable (s : X → Nat)
def tick (x : X) (i : Nat) (_h : i ≤ s x) : X ⊕ Cell s :=
  if h : i=0 then inl x else inr ⟨x,i-1,by omega⟩
def untick (x : X) (i : Nat) (_h : i ≤ s x) : X ⊕ Cell s :=
  if t : i<s x then inr ⟨x,i,t⟩ else inl x
def decRow : X ⊕ Cell s → X ⊕ Cell s
 | inl x => tick s x (s x) (by omega)
 | inr ⟨x,i,h⟩ => tick s x i (by omega)
def incRow : X ⊕ Cell s → X ⊕ Cell s
 | inl x => untick s x 0 (by omega)
 | inr ⟨x,i,h⟩ => untick s x (i+1) (by omega)
def stepRow : Iso (X ⊕ Cell s) (X ⊕ Cell s) := by
  refine ⟨decRow s,incRow s,?_,?_⟩
  · rintro (x|⟨x,i,h⟩) <;> simp only [decRow,tick] <;> split <;>
      simp only [incRow,untick] <;> split <;> simp <;> try omega
  · rintro (x|⟨x,i,h⟩) <;> simp only [incRow,untick] <;> split <;>
      simp only [decRow,tick] <;> split <;> simp <;> first | contradiction | omega
def lowCell {s : X → Nat} (l : X → W) (c : Cell s) := (l c.row).raise c.i
def highCell {s : X → Nat} (l : X → W) (c : Cell s) := (lowCell l c).raise 1
def top (l : X → W) (x : X) := (l x).raise (s x)
theorem dec_law (l : X → W) (x : X ⊕ Cell s) :
    Sum.elim l (highCell l) ((stepRow s).f x)=Sum.elim (top s l) (lowCell l) x := by
  rcases x with x|⟨x,i,h⟩ <;> simp only [stepRow,decRow,tick] <;> split <;>
    simp [highCell,lowCell,top,W.raise, *] <;> omega
theorem inc_law (l : X → W) (x : X ⊕ Cell s) :
    Sum.elim (top s l) (lowCell l) ((stepRow s).g x)=Sum.elim l (highCell l) x := by
  simpa using (dec_law s l ((stepRow s).g x)).symm

def shuffle : Iso ((X ⊕ Y) ⊕ (Z ⊕ W')) ((X ⊕ Z) ⊕ (Y ⊕ W')) :=
  ⟨fun | .inl (.inl x) => .inl (.inl x) | .inl (.inr y) => .inr (.inl y)
       | .inr (.inl z) => .inl (.inr z) | .inr (.inr t) => .inr (.inr t),
   fun | .inl (.inl x) => .inl (.inl x) | .inl (.inr z) => .inr (.inl z)
       | .inr (.inl y) => .inl (.inr y) | .inr (.inr t) => .inr (.inr t),
    by rintro ((_|_)|(_|_)) <;> rfl,by rintro ((_|_)|(_|_)) <;> rfl⟩
def exchange (e : Iso X Y) : Iso (X ⊕ Y) (X ⊕ Y) :=
  Iso.inv (Sum.elim (inr ∘ e.f) (inl ∘ e.g)) (by intro x; cases x <;> simp)
variable (t : Y → Nat) (e : Iso (Cell s) (Cell t))
include e in
def junction : Iso ((X ⊕ Y) ⊕ (Cell s ⊕ Cell t)) ((X ⊕ Y) ⊕ (Cell s ⊕ Cell t)) :=
  ((shuffle.thenI ((stepRow s).both (stepRow t).rev)).thenI shuffle.rev).thenI
    ((Iso.same _).both (exchange e))
include e in
def rails (p : Pool X) (q : Pool Y) : Iso (X ⊕ Y) (X ⊕ Y) :=
  cut (junction s t e) ((cellPool p s).sum (cellPool q t))

theorem rails_law (p : Pool X) (q : Pool Y) (l : X → W) (r : Y → W)
    (link : ∀ i, lowCell r (e.f i) = lowCell l i) (x : X ⊕ Y) :
    Sum.elim l (top t r) ((rails s t e p q).f x) = Sum.elim (top s l) r x := by
  refine cut_law (e:=junction s t e) _ _ _ (Sum.elim (lowCell l) (highCell r))
    (fun _ => True) ?_ x trivial
  have inv (i : Cell t) : lowCell l (e.g i) = lowCell r i := by
    simpa using (link (e.g i)).symm
  have left (i : X ⊕ Cell s) :
      Sum.elim l (fun a => highCell r (e.f a)) ((stepRow s).f i) =
      Sum.elim (top s l) (lowCell l) i := by
    rw [← dec_law]
    cases (stepRow s).f i <;> simp [highCell,link]
  have right (i : Y ⊕ Cell t) :
      Sum.elim (top t r) (fun a => lowCell l (e.g a)) ((stepRow t).g i) =
      Sum.elim r (highCell r) i := by
    rw [← inc_law]
    cases (stepRow t).g i <;> simp [inv]
  rintro ((a|a)|(a|a)) _
  · generalize h : (stepRow s).f (inl a) = v at *
    have u := left (inl a)
    rw [h] at u
    cases v <;> simpa [junction,Iso.thenI,Iso.both,Iso.same,shuffle,Iso.rev,
      exchange,Iso.inv,h] using u
  · have u := right (inl a)
    cases h : (stepRow t).g (inl a) <;> rw [h] at u <;>
      simpa [junction,Iso.thenI,Iso.both,Iso.same,shuffle,Iso.rev,exchange,Iso.inv,h] using u
  · have u := left (inr a)
    cases h : (stepRow s).f (inr a) <;> rw [h] at u <;>
      simpa [junction,Iso.thenI,Iso.both,Iso.same,shuffle,Iso.rev,exchange,Iso.inv,h] using u
  · have u := right (inr a)
    cases h : (stepRow t).g (inr a) <;> rw [h] at u <;>
      simpa [junction,Iso.thenI,Iso.both,Iso.same,shuffle,Iso.rev,exchange,Iso.inv,h] using u
end Cho
