import Fourier
set_option autoImplicit false
namespace Selector
open Trace47 Lean.Grind
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [IsCharP K 2]
theorem commutes {H : Type}
    (z : K) (d : Nat) (hd : Allowed d) (prim : Primitive47 z)
    (conj : Nat → H → H) (zero : ∀ h, conj 0 h = h)
    (pair : H → H → K)
    (faith : ∀ x y, (∀ t, pair x t = pair y t) → x = y)
    (inL : ∀ x t, (pair x t)^(2^(6*d)) = pair x t)
    (form : ∀ x t, ∃ a b c : K, ∀ i : Nat,
      pair (conj i x) t = a+b*(z^2)^i+c*(z^45)^i)
    (x : H) (i : Nat) : conj i x = x := by
  apply faith
  intro t
  obtain ⟨a,b,c,h⟩ := form x t
  have hL : ∀ j : Nat, j < 47 →
      (a+b*(z^2)^j+c*(z^45)^j)^(2^(6*d)) = a+b*(z^2)^j+c*(z^45)^j := by
    intro j _
    rw [← h]
    exact inL _ _
  obtain ⟨hb,hc⟩ := subfield z a b c d hd prim (fun v => v^(2^(6*d))=v)
    (fun _ hv => hv) hL
  have k := h 0
  rw [zero] at k
  rw [h i,k,hb,hc]
  grind

theorem residues47 (d : Nat) (hd : Allowed d) (j : Fin 47) (hj : j.val ≠ 0) :
    (2*j.val*(2^(6*d)))%47 ≠ (2*j.val)%47 := by
  revert hj j
  rcases hd with h|h|h|h|h <;> subst d <;> decide +kernel

omit [IsCharP K 2] in
theorem noSquare (z : K) (d : Nat) (hd : Allowed d)
    (prim : Primitive47 z) (j : Fin 47) (hj : j.val ≠ 0) :
    ((z^j.val)^2)^(2^(6*d)) ≠ (z^j.val)^2 := by
  rw [← powers z j.val 2, Nat.mul_comm j.val 2, ← powers]
  intro e
  exact residues47 d hd j hj ((prim _ _).mp e)

theorem splitFilter [DecidableEq K] (t u : K) (tu : t*u=1) (q : Nat)
    (bad : (t^2)^q ≠ t^2) (l r : List K)
    (L : ∀ x ∈ l, x^q=x) (R : ∀ x ∈ r, x^q=x ∧ x≠0) :
    (((l.map (u*·) ++ r.map (t*·)).map (t*·)).filter (fun x => decide (x^q=x))) = l := by
  have pos : ∀ s : List K, (∀ x ∈ s, x^q=x) →
      ((s.map (u*·)).map (t*·)).filter (fun x => decide (x^q=x)) = s := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons x s ih =>
      intro h
      have e : t*(u*x)=x := by grind
      rw [List.map_cons,List.map_cons,List.filter_cons,e,ih (fun y hy => h y (by simp [hy]))]
      simp [h x (by simp)]
  have neg : ∀ s : List K, (∀ x ∈ s, x^q=x ∧ x≠0) →
      ((s.map (t*·)).map (t*·)).filter (fun x => decide (x^q=x)) = [] := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons x s ih =>
      intro h
      obtain ⟨hx,nx⟩ := h x (by simp)
      have e : (t*(t*x))^q ≠ t*(t*x) := by
        rw [show t*(t*x)=t^2*x by grind, CommSemiring.mul_pow, hx]
        have inv := Field.mul_inv_cancel (a:=x) nx
        grind
      rw [List.map_cons,List.map_cons,List.filter_cons,ih (fun y hy => h y (by simp [hy]))]
      simp [e]
  rw [List.map_append,List.filter_append,pos l L,neg r R,List.append_nil]

theorem select [DecidableEq K] (t u : K) (tu : t*u=1) (q : Nat)
    (bad : (t^2)^q ≠ t^2) (l r a b : List K)
    (L : ∀ x ∈ l, x^q=x) (R : ∀ x ∈ r, x^q=x ∧ x≠0)
    (A : ∀ x ∈ a, x^q=x) (B : ∀ x ∈ b, x^q=x ∧ x≠0)
    (same : List.Perm (l.map (u*·) ++ r.map (t*·)) (a.map (u*·) ++ b.map (t*·))) :
    List.Perm l a := by
  have h := (same.map (t*·)).filter (fun x => decide (x^q=x))
  rwa [splitFilter t u tu q bad l r L R,splitFilter t u tu q bad a b A B] at h

#print axioms commutes
#print axioms residues47
#print axioms noSquare
#print axioms splitFilter
#print axioms select
end Selector
