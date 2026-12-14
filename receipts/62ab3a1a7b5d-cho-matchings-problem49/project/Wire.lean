import Std
namespace Cho
universe u
variable {X Y Z T : Type}
structure Iso (X Y : Type) where
  f : X → Y
  g : Y → X
  gf : ∀ x, g (f x) = x
  fg : ∀ y, f (g y) = y
attribute [simp] Iso.gf Iso.fg

def Iso.rev (e : Iso X Y) : Iso Y X := ⟨e.g,e.f,e.fg,e.gf⟩
def Iso.thenI (e : Iso X Y) (d : Iso Y Z) : Iso X Z :=
  ⟨fun x => d.f (e.f x),fun z => e.g (d.g z),by simp,by simp⟩
def Iso.both (e : Iso X Y) (d : Iso Z T) : Iso (X ⊕ Z) (Y ⊕ T) :=
  ⟨Sum.map e.f d.f,Sum.map e.g d.g,by intro x; cases x <;> simp,by intro x; cases x <;> simp⟩
def Iso.same (X : Type) : Iso X X := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def Iso.inv (s : X → X) (p : ∀ x, s (s x)=x) : Iso X X := ⟨s,s,p,p⟩
structure Pool (X : Type) where
  items : List X
  full : ∀ x, x ∈ items
def Pool.via (p : Pool X) (f : X → Y) (s : ∀ y, ∃ x, f x=y) : Pool Y :=
  ⟨p.items.map f,fun y => by obtain ⟨x,rfl⟩ := s y; exact List.mem_map.mpr ⟨x,p.full x,rfl⟩⟩
def Pool.prod (p : Pool X) (q : Pool Y) : Pool (X × Y) :=
  ⟨p.items.flatMap fun x => q.items.map (x,·),fun (x,y) =>
    List.mem_flatMap.mpr ⟨x,p.full x,List.mem_map.mpr ⟨y,q.full y,rfl⟩⟩⟩
def Pool.sum (p : Pool X) (q : Pool Y) : Pool (X ⊕ Y) :=
  ⟨p.items.map Sum.inl ++ q.items.map Sum.inr, by
    intro x; cases x <;> simp [p.full,q.full]⟩
def bits : Pool Bool := ⟨[false,true],by intro x; cases x <;> simp⟩
def small (n : Nat) : Pool (Fin n) := ⟨List.finRange n,by simp⟩

open Sum
-- A route starts on the external left or on an internal wire.
inductive Run (e : Iso (X ⊕ Z) (Y ⊕ Z)) : X ⊕ Z → Y → Prop
 | stop {x y} : e.f x = inl y → Run e x y
 | more {x z y} : e.f x = inr z → Run e (inr z) y → Run e x y

theorem Run.unique {e : Iso (X ⊕ Z) (Y ⊕ Z)} {x y y'} (a : Run e x y)
    (b : Run e x y') : y=y' := by
  induction a with
  | stop h => cases b <;> grind
  | more h _ ih => cases b <;> grind

theorem Run.reverse {e : Iso (X ⊕ Z) (Y ⊕ Z)} {x y b} (r : Run e x y)
    (p : ∀ a, e.g a=x → Run e.rev a b) : Run e.rev (inl y) b := by
  induction r with
  | stop h => exact p _ (by rw [← h,e.gf])
  | @more x z y h _ ih =>
    apply ih
    intro a u
    exact Run.more (z:=z) u (p _ (by rw [← h,e.gf]))

def follow (e : Iso (X ⊕ Z) (Y ⊕ Z)) : Nat → X ⊕ Z → Option Y
 | 0,_ => none
 | n+1,x => match e.f x with
   | inl y => some y
   | inr z => follow e n (inr z)

theorem found (e : Iso (X ⊕ Z) (Y ⊕ Z)) (x : X ⊕ Z) (n : Nat) (y : Y)
    (a : follow e n x=some y) : Run e x y := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [follow] at a
    split at a
    · cases a; exact Run.stop (by assumption)
    · exact Run.more (by assumption) (ih _ a)


theorem enough (e : Iso (X ⊕ Z) (Y ⊕ Z)) (p : Pool Z) (x : X) :
    follow e (p.items.length+1) (inl x) ≠ none := by
  suffices aux : ∀ n (l : List Z) (u : X ⊕ Z), l.Nodup →
      (∀ z ∈ l, ∃ t, (t=inl x ∨ ∃ w ∈ l, t=inr w) ∧ e.f t=inr z ∧ t≠u) →
      (u=inl x ∨ ∃ w ∈ l, u=inr w) →
      follow e n u = none → n+l.length ≤ p.items.length by
    intro h
    have := aux _ [] _ (by simp) (by simp) (.inl rfl) h
    omega
  intro n
  induction n with
  | zero =>
    intro l u h _ _ _
    simpa using h.length_le_of_subset (l₂:=p.items) (fun {x} _ => p.full x)
  | succ n ih =>
    intro l u h a b c
    rw [follow] at c
    split at c
    · contradiction
    · rename_i z hz
      have fresh : z ∉ l := by
        intro v
        obtain ⟨t,_,e',ne⟩ := a _ v
        exact ne (by rw [← e.gf t,e',← hz,e.gf])
      have step : ∀ t : X ⊕ Z, (t=inl x ∨ ∃ w ∈ l, t=inr w) →
          (t=inl x ∨ ∃ w ∈ z::l, t=inr w) ∧ t≠inr z := by
        rintro t (rfl|⟨w,hw,rfl⟩)
        · simp
        · exact ⟨.inr ⟨w,by simp [hw],rfl⟩,by grind⟩
      have key := ih (z::l) (inr z) (List.nodup_cons.mpr ⟨fresh,h⟩) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact ⟨u,(step _ b).1,hz,(step _ b).2⟩
        · obtain ⟨t,v,w,_⟩ := a _ m
          exact ⟨t,(step _ v).1,w,(step _ v).2⟩)
        (.inr ⟨z,List.mem_cons_self,rfl⟩) c
      simp only [List.length_cons] at key; omega

def out (e : Iso (X ⊕ Z) (Y ⊕ Z)) (p : Pool Z) (x : X) :=
  (follow e (p.items.length+1) (inl x)).get (Option.isSome_iff_ne_none.mpr (enough e p x))
theorem out_run (e : Iso (X ⊕ Z) (Y ⊕ Z)) (p : Pool Z) (x : X) :
    Run e (inl x) (out e p x) :=
  found e _ (p.items.length+1) _ (Option.some_get _).symm

def cut (e : Iso (X ⊕ Z) (Y ⊕ Z)) (p : Pool Z) : Iso X Y :=
  ⟨out e p,out e.rev p,fun x => (out_run e.rev p _).unique
    ((out_run e p x).reverse (fun _ h => .stop h)),
    fun y => (out_run e p _).unique
    ((out_run e.rev p y).reverse (fun _ h => .stop h))⟩
theorem cut_law {e : Iso (X ⊕ Z) (Y ⊕ Z)} (p : Pool Z)
    (a : X → T) (b : Y → T) (c : Z → T) (ok : T → Prop)
    (h : ∀ x, ok (Sum.elim a c x) → Sum.elim b c (e.f x)=Sum.elim a c x)
    (x : X) (v : ok (a x)) : b ((cut e p).f x)=a x := by
  suffices aux : ∀ u y, Run e u y → ok (Sum.elim a c u) → b y = Sum.elim a c u from
    aux _ _ (out_run e p x) v
  intro u y r
  induction r with
  | stop s => intro t; simpa [s] using h _ t
  | more s _ ih =>
    intro t; have k := h _ t; rw [s] at k
    exact (ih (by rwa [← k] at t)).trans k
end Cho
