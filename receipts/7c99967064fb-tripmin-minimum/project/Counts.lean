import Masks
import Minimal
set_option autoImplicit false
set_option maxHeartbeats 6000000
open GF
namespace Trip.Low

def index (u : Mask) : Nat := u.1.toNat + 2*u.2.1.toNat + 4*u.2.2.toNat
def num (ns : List P) (u : Mask) : P := ns[index u]?.getD []
def masks : List Mask := [ (false,false,false),(true,false,false),(false,true,false),
 (true,true,false),(false,false,true),(true,false,true),(false,true,true),start ]
theorem mem (u : Mask) : u ∈ masks := by
  rcases u with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide
def checks (f : Rule) (h : Bool) (d : P) (ns : List P) := masks.all fun u =>
  eqP (num ns u) (GF.plus (d.map (wt h u * ·))
    (0 :: GF.plus (num ns (δ f false u)) (num ns (δ f true u))))
theorem stateGF (f : Rule) (h : Bool) (d : P) (ns : List P)
    (ok : checks f h d ns = true) (u : Mask) :
    act d (seq f h u) = cf (num ns u) := by
  have eq (s : Mask) := eqProof _ _ (List.all_eq_true.mp ok s (mem s))
  simp only [cfPlus,cfScale,cfZ] at eq
  have decomp (s : Mask) : seq f h s =
      add (sm (wt h s) one) (z (add (seq f h (δ f false s)) (seq f h (δ f true s)))) := by
    funext j
    cases j with
    | zero => simp [seq,sumWords,run,add,sm,z,one]
    | succ j =>
      simp only [add,sm,one,Int.mul_zero,Int.zero_add,z]
      rfl
  funext n
  induction n generalizing u with
  | zero =>
    rw [eq u,decomp u,actAdd,actSm,actOne,actZ]
    rfl
  | succ n ih =>
    rw [eq u,decomp u,actAdd,actSm,actOne,actZ,actAdd]
    simp only [add,z,ih]
def checkGF (f : Rule) (h : Bool) (t : P) (ns : List P) (p q : P) :=
  checks f h (1::t) ns && eqP (times (1::t) p) (times q (num ns start))
theorem rational (f : Rule) (h : Bool) (t : P) (ns : List P) (p q : P)
    (hc : checkGF f h t ns p q = true) : act q (seq f h start) = cf p := by
  obtain ⟨hs,he⟩ := Bool.and_eq_true _ _ |>.mp hc
  apply transport p q _ 1 t (num ns start) rfl (stateGF f h _ ns hs start)
  simpa only [cfTimes] using eqProof _ _ he
theorem bezout (p q a b v : P)
    (hb : eqP (GF.plus (times a p) (times b q)) (GF.plus [1] (v.map (17*·))) = true) :
    Bez p q a b v := by
  have h1 : cf [1] = one := by funext n; cases n <;> rfl
  simpa only [Bez,cfPlus,cfTimes,cfScale,h1] using eqProof _ _ hb
def Sharp (p q : P) (f : S) := act q f = cf p ∧ Minimal f (q.length-1) ∧
  (∀ b, Ends (act q f) b ↔ p.length ≤ b)
theorem sharpOf (p q : P) (f : S) (he : act q f = cf p)
    (hm : Minimal f (q.length-1)) (hn : cf p (p.length-1) ≠ 0) : Sharp p q f := by
  refine ⟨he,hm,?_⟩
  intro b
  rw [he]
  constructor
  · intro l; apply Classical.byContradiction; intro g
    exact hn (l _ (by omega))
  · exact fun hb n h => ends p n (by omega)
#print axioms stateGF
end Trip.Low
