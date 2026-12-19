/-!
# Computable Hilbert-function rules

A Hilbert function is a finite list of natural numbers `a = [a₀, a₁, …]` (entries beyond the list
are `0`).  In the manuscript it is the Hilbert function of a standard graded Artinian algebra
`A = k[x₁,…,x_m]/J` (`k` algebraically closed, any characteristic) whose degree-`d` component
`J_d` has no common zero in `ℙ^{m-1}`.  Every function below is computable; the certificates are
evaluated by the Lean kernel (`decide +kernel`).

Rules, all proved in the manuscript in every characteristic:
* `growthOK`  — Macaulay's bound (M) and Gotzmann persistence with base-point-freeness (G);
* `lemma2OK`  — Lemma 2 of the earlier draft (L2), for `d ≥ 3`;
* `ciTypes`   — complete intersections contained in `J` (CI, ML);
* `allLinks`  — Gorenstein linkage in them, also for the truncations `A/𝔪^t` (L, T);
* `vsplit2`   — the Veronese splitting (V), used for `d = 2`;
* `mcPossible`— necessary conditions on a counterexample of least length (MC).
-/
namespace LS

/-- Binomial coefficient by the exact multiplicative recursion (fast in the kernel). -/
def choose (n k : Nat) : Nat :=
  go k 0 1
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | f+1, i, acc => go f (i+1) (acc * (n - i) / (i+1))

/-- Largest `n ≥ k` with `choose n k ≤ v` (searching upward from `k`). -/
def topIndex (v k : Nat) : Nat :=
  go k (v + 1)
where
  go (n fuel : Nat) : Nat :=
    match fuel with
    | 0 => n
    | f+1 => if choose (n+1) k ≤ v then go (n+1) f else n

/-- Macaulay's maximal growth `v^⟨i⟩`. -/
def macUp (v i : Nat) : Nat :=
  go v i (i+1)
where
  go (v k fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f+1 =>
      if v = 0 ∨ k = 0 then 0
      else
        let n := topIndex v k
        choose (n+1) (k+1) + go (v - choose n k) (k-1) f

/-- Coefficients of `∏ₑ (1 + t + ⋯ + t^{e-1})`: the Hilbert function of a complete intersection
of type `es`. -/
def ciHF : List Nat → List Nat
  | [] => [1]
  | e :: es =>
    let p := ciHF es
    (List.range (p.length + e - 1)).map fun i =>
      ((List.range e).filter (fun j => j ≤ i)).foldl (fun s j => s + p.getD (i - j) 0) 0

/-- `a_i`, with value `0` beyond the list. -/
def get (a : List Nat) (i : Nat) : Nat := a.getD i 0

/-- `a₀ + ⋯ + a_d`. -/
def sumTo (a : List Nat) (d : Nat) : Nat := ((List.range (d+1)).map (get a)).sum

/-- `dim A`. -/
def total (a : List Nat) : Nat := a.sum

/-- Base-`d` digit sum. -/
def digitSum (d n : Nat) : Nat :=
  go n n
where
  go (n fuel : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | f+1 => if n = 0 ∨ d ≤ 1 then 0 else n % d + go (n / d) f

/-- `c(L) = #{0 ≤ n < L : base-d digit sum ≤ d}`, and `N - m` once `L ≥ d^m`. -/
def cOf (m d L : Nat) : Nat :=
  if d ^ m ≤ L then choose (m+d) d - m
  else ((List.range L).filter (fun n => digitSum d n ≤ d)).length

/-- The Artinian form of the Lin–Singhal bound: `c(dim A) ≤ a₀ + ⋯ + a_d`. -/
def boundB (m d : Nat) (a : List Nat) : Bool := cOf m d (total a) ≤ sumTo a d

/-- Remove trailing zeros. -/
def strip : List Nat → List Nat
  | [] => []
  | x :: xs => if strip xs = [] ∧ x = 0 then [] else x :: strip xs

/-- Pad with zeros to length `n`. -/
def pad (a : List Nat) (n : Nat) : List Nat := a ++ List.replicate (n - a.length) 0

/-- The growth rules at index `i` (for `i ≥ 1`): Macaulay (M) and strict growth from `d-1` on (G). -/
def growthAt (d : Nat) (a : List Nat) (i : Nat) : Bool :=
  get a (i+1) ≤ macUp (get a i) i &&
    (i + 1 < d || get a i == 0 || get a (i+1) < macUp (get a i) i)

/-- Rules M and G along the whole list. -/
def growthOK (d : Nat) (a : List Nat) : Bool :=
  (List.range a.length).all fun i => i == 0 || a.length ≤ i + 1 || growthAt d a i

/-- Rule L2 (Lemma 2 of the earlier draft), for `d ≥ 3`. -/
def lemma2OK (d : Nat) (a : List Nat) : Bool :=
  d < 3 || get a (d+1) + 1 < d || choose (d+2) 2 - 2 + 2*d - 1 ≤ sumTo a d

/-- Types of complete intersections that `J` contains (rules CI and ML).

Mixed types `(e,d,…,d)` and `(e,e,d,…,d)` need a nonzero form of degree `e ≥ 2` in `J`, which
requires `m ≥ 1`: for `m = 0` every positive-degree component of `R` is zero.  Version 1 had no
`m = 0` guard, and natural subtraction turned `choose (e+m-1) (m-1)` (the dimension of `R_e`) into
`1` there, producing fictitious types `[e]`.  Their links made the original hypothesis package
`Facts` contradictory (audit iis:2612.01656).  For `m ≥ 1` the formula is the dimension of `R_e`. -/
def ciTypes (m d : Nat) (a : List Nat) : List (List Nat) :=
  List.replicate m d ::
    if m = 0 then [] else
    ((List.range d).filter (fun e => 2 ≤ e)).flatMap fun e =>
      if get a e < choose (e+m-1) (m-1) then
        (e :: List.replicate (m-1) d) ::
          (if 2 ≤ m && choose (e+m-2) (m-1) < choose (e+m-1) (m-1) - get a e
           then [e :: e :: List.replicate (m-2) d] else [])
      else []

/-- Hilbert function of the link in a complete intersection with Hilbert function `D`. -/
def link (D a : List Nat) : List Nat :=
  (List.range D.length).map fun j => get D j - get a (D.length - 1 - j)

/-- Links of `A` and of its truncations `A/𝔪^t` (rules L and T). -/
def allLinks (m d : Nat) (a : List Nat) : List (List Nat) :=
  (ciTypes m d a).flatMap fun T =>
    let D := ciHF T
    let aa := pad a D.length
    if aa == D then []
    else
      link D aa :: (List.range D.length).filterMap fun t =>
        let tr := pad (aa.take (t+1)) D.length
        if tr == aa then none else some (link D tr)

/-- Rule CI: bounded by every contained complete intersection. -/
def ciBoundOK (m d : Nat) (a : List Nat) : Bool :=
  (ciTypes m d a).all fun T =>
    let D := ciHF T
    a.length ≤ D.length && (List.range a.length).all fun i => get a i ≤ get D i

/-- The local rules M, G, L2, CI for an algebra with exactly `m` effective variables. -/
def localOK (m d : Nat) (a : List Nat) : Bool :=
  growthOK d a && lemma2OK d a && ciBoundOK m d a

/-- Necessary conditions for `a` to be the Hilbert function of an algebra of the class with at most
`m` variables.  `extra m a` is an additional local rule (rule V for `d = 2`).  With `full = true`
all links are checked too (rules L, T); links themselves are checked with `full = false`.  Rule E
sends an algebra with `e < m` effective variables to a full check in `e` variables.  `fuel` only
bounds the recursion. -/
def chk (extra : Nat → List Nat → Bool) (d : Nat) : Nat → Bool → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | fuel+1, full, m, a0 =>
    let a := strip a0
    if a.isEmpty then true
    else if get a 0 != 1 then false
    else if a.length == 1 then true
    else if m < get a 1 then false
    else if get a 1 < m then chk extra d fuel true (get a 1) a
    else
      localOK m d a && extra m a &&
        (!full || (allLinks m d a).all fun ap => chk extra d fuel false m ap)

/-- No extra rule. -/
def noExtra : Nat → List Nat → Bool := fun _ _ => true

/-- All lists of the same length as `bs` with entries bounded by `bs`. -/
def box : List Nat → List (List Nat)
  | [] => [[]]
  | b :: bs => (List.range (b+1)).flatMap fun v => (box bs).map (v :: ·)

/-- The shifted second piece: `(q1)_{t-1}` for `t ≥ 1`, and `0` for `t = 0`. -/
def sh (q1 : List Nat) (t : Nat) : Nat := if t = 0 then 0 else get q1 (t-1)

/-- The conditions on a Veronese split `a_t = q0_t + q1_{t-1}` (case `d = 2`). -/
def splitOK (pieceOK : List Nat → Bool) (m : Nat) (a q0 q1 : List Nat) : Bool :=
  (List.range a.length).all (fun t => get a t == get q0 t + sh q1 t) &&
  get q0 0 == 1 && get q0 1 == m - 1 &&
  (List.range a.length).all (fun u => get q1 u ≤ get q0 u) &&
  pieceOK q0 && pieceOK q1

/-- Rule V for `d = 2`, numerical side: some `q1` in the box gives a valid split. -/
def vsplit2 (pieceOK : List Nat → Bool) (m : Nat) (a : List Nat) : Bool :=
  (box ((List.range (a.length - 1)).map fun u => get a (u+1))).any fun q1 =>
    splitOK pieceOK m a ((List.range a.length).map fun t => get a t - sh q1 t) q1

/-- Rule MC: necessary conditions on a counterexample of least length: it is tight, and every
shorter link obeys the bound. -/
def mcPossible (m d : Nat) (a0 : List Nat) : Bool :=
  let a := strip a0
  let L := total a
  sumTo a d + 1 == cOf m d L &&
  (d ^ m ≤ L - 1 || digitSum d (L - 1) ≤ d) &&
  (allLinks m d a).all fun ap0 =>
    let ap := strip ap0
    ap.length < 2 || L ≤ total ap || boundB m d ap

/-- Decrease the last nonzero entry: the Hilbert function of `A` modulo a socle element of top
degree. -/
def decTop (a : List Nat) : List Nat :=
  let s := strip a
  s.set (s.length - 1) (get s (s.length - 1) - 1)

end LS
