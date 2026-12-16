import Distribution
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
-- Fundamental quasisymmetric coefficients. The monomial is given by its
-- weakly decreasing index sequence u, of the prescribed degree.
def fundamental (n start : Nat) (u : Word) (d : List Int) : Int :=
  if (List.range (n-1)).all (fun i =>
    decide (u (i+1) ≤ u i) && (d[i+start]?.getD 0 == 0 || decide (u (i+1) < u i))) then 1 else 0
def term (a b : Int) := if a=b then (1:Int) else 0
theorem qsym (n : Nat) (u : Word) (j : Int) (f : Nat) :
    sumOver (poolP (board n)) (fun p =>
      fundamental n 0 u (descent n (bar p)) * term (p.wt false) j * term (moving p).gaps f) =
    sumOver (poolC (board n)) (fun c =>
      fundamental n 0 u (descent n c.w) * term c.wt j * term (freq (board n) c.w 0) f) :=
  eulerian n (fun d _ k r => fundamental n 0 u d * term k j * term r f)

theorem extended_qsym (n m : Nat) (u : Word) (j : Int) (f : Nat) :
    sumOver (poolD n m) (fun x =>
      fundamental (n+m) 1 u (decoratedDEX x) * term (decExc x + 1) j * term (moving x.1).gaps f) =
    sumOver (poolE n m) (fun x =>
      fundamental (n+m) 1 u (extendedDES x) * term (extInd x + 1) j *
      term (freq (board n) x.1.w 0) f) :=
  binomial n m (fun d _ k r => fundamental (n+m) 1 u d * term (k+1) j * term r f)
theorem q_eulerian (n : Nat) (a b : Int) :
    sumOver (poolP (board n)) (fun p =>
      term (maj n p.f - p.wt false) a * term (p.wt false) b) =
    sumOver (poolC (board n)) (fun c => term (maj n c.w) a * term c.wt b) :=
  eulerian n (fun _ x y _ => term x a * term y b)
theorem q_binomial (n m : Nat) (a b : Int) :
    sumOver (poolD n m) (fun x => term (decMaj x - decExc x) a * term (decExc x+1) b) =
    sumOver (poolE n m) (fun x => term (extMaj x) a * term (extInd x+1) b) :=
  binomial n m (fun _ x y _ => term x a * term (y+1) b)

theorem leftConvention {s : Board} (p : Perm s) :
    let q := transport (turn s) p
    (encode q).f=(encode p).f ∧
    ∀ i ∈ s, q.f i=back s (p.f (forth s i)) ∧ (encode q).w i=(encode p).w (forth s i) := by
  have a := transport_eq (turn s) p
  have b := naturality a
  refine ⟨b.1.symm,?_⟩
  intro i hi
  have h := a _ (forth_ok hi).2.1
  have d := b.2 _ (forth_ok hi).2.1
  simp only [turn,bf] at h d
  exact ⟨h,d⟩

theorem smallSize {n : Nat} (h : n≤2) (p : Perm (board n)) (i : Nat) (hi : i<n) :
    (encode (transport (cyc (board n)) p)).w i=(encode p).w (forth (board n) i) := by
  have e : forth (board n) (forth (board n) i)=i := by
    match n with
    | 0 => omega
    | 1 =>
      have : i=0 := by omega
      subst i; rw [nextSeam,nextSeam]
    | 2 =>
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [nextAdj (by decide : 0+1<2),nextSeam]
      · rw [nextSeam,nextAdj (by decide : 0+1<2)]
    | _+3 => omega
  have v := ((equivariant p).2 _ (forth_ok (site.mpr hi)).2.1).2
  rwa [e] at v

theorem extended_inverse {n m : Nat} (y : Extended n m) :
    (decoIso n m).f ((decoIso n m).g y)=y := Cho.Iso.fg _ _
end
end Orbit
