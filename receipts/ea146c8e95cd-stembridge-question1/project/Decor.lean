import Gaps
namespace Orbit
noncomputable section
open Cho
set_option linter.unusedVariables false
variable {n m i j : Nat}

def Decor (n m : Nat) := Perm (board n) × Gaps n m
def Extended (n m : Nat) := Paint (board n) × Gaps n m
def letters (p : Perm (board n)) := (List.range n).map (fun i => bar p i+1)
def digits (c : Paint (board n)) := (List.range n).map (fun i => c.w i+1)
theorem letter_nd (p : Perm (board n)) : (letters p).Nodup := by
  rw [letters,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=n))
  intro i j hi hj ne eq
  exact ne (bar_inj p (List.mem_range.mp hi) (List.mem_range.mp hj) (Nat.succ.inj eq))
def scatter (p : Perm (board n)) (m : Nat) := sweep (letters p) m n (n+1) n
def decoIso (n m : Nat) : Iso (Decor n m) (Extended n m) where
  f x := (encode x.1,(scatter x.1 m).f x.2)
  g x := (decode x.1,(scatter (decode x.1) m).g x.2)
  gf x := by simp [recover]; rfl
  fg x := by simp [onto]; rfl

def decoratedDEX (x : Decor n m) := profile (n+1) 0 (2*n+2) (letters x.1) x.2.val
def extendedDES (x : Extended n m) :=
  profile (x.1.f.length+2) 0 (x.1.f.length+3) (digits x.1) x.2.val
def special (n : Nat) (x : Int) := if n=0 then (-1:Int) else x
def decExc (x : Decor n m) := special n (x.1.wt false)
def extInd (x : Extended n m) := special n x.1.wt

theorem upperBlock {p q r u a b : Nat} (x : Nat) (ha : p < a) (hb : r < b)
    (h : e q p=e u r) (v : q < a ↔ u < b) : blockD a p q x=blockD b r u x := by
  cases x with
  | zero => simp [blockD,h]
  | succ x => simp [blockD,ha,hb,e,v]

theorem upperEnd {p r a b : Nat} (g : Ns) (ha : p < a) (hb : r < b) :
    profile a p (a+1) [] g = profile b r (b+1) [] g := by
  match g with
  | [x] => exact upperBlock x ha hb (by unfold e; grind) (by omega)
  | [] | _::_::_ => rfl

theorem topProfile (p : Perm (board n)) (g : Ns) :
    profile (n+1+n) 0 (2*n+2) (letters p) g =
    profile ((encode p).f.length+2) 0 ((encode p).f.length+3) (digits (encode p)) g := by
  let c := encode p
  let A := n+1+n
  let B := c.f.length+2
  let f := fun i => bar p i + 1
  let w := fun i => c.w i + 1
  have ha (i : Nat) (h : i<n) : f i<A := by have := bar_lt p h; unfold f A; omega
  have hb (i : Nat) (h : i<n) : w i<B := by have := c.bound i (site.mpr h); unfold w B; omega
  have aux (k i u v : Nat) (l : Ns) (len : i+k=n)
      (hu : u<A) (hv : v<B) (d : i<n → e (f i) u=e (w i) v) :
      profile A u (A+1) ((List.range' i k).map f) l =
      profile B v (B+1) ((List.range' i k).map w) l := by
    induction k generalizing i u v l with
    | zero => exact upperEnd _ hu hv
    | succ k ih =>
      have h : i<n := by omega
      cases l with
      | nil => rfl
      | cons a l =>
        simp only [List.range'_succ,List.map_cons,profile]
        rw [upperBlock a hu hv (d h) (iff_of_true (ha i h) (hb i h))]
        apply congrArg (List.append _)
        apply ih _ _ _ l (by omega) (ha i h) (hb i h)
        intro b
        have eq := (question1 p).2.2.2 i b
        unfold f w c e; grind
  rw [show 2*n+2=A+1 by unfold A; omega]
  unfold letters digits
  rw [List.range_eq_range']
  exact aux n 0 0 0 g (by omega) (by unfold A; omega) (by unfold B; omega) (by simp [e])
theorem decorated_profile (x : Decor n m) :
    decoratedDEX x=extendedDES ((decoIso n m).f x) := by
  unfold decoratedDEX
  rw [sweep_prof _ (letter_nd _) m n _ n _ (by simp [letters]) (by omega) (by omega),topProfile]
  rfl
theorem extended_stats (x : Decor n m) :
    extInd ((decoIso n m).f x)=decExc x ∧
    freq (board n) ((decoIso n m).f x).1.w 0=(moving x.1).gaps :=
  ⟨congrArg (special n) (statistics x.1).1,(statistics x.1).2.1⟩
end
end Orbit
