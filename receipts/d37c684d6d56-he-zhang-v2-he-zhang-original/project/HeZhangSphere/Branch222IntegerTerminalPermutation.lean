import HeZhangSphere.Branch411NineStartCycle
import Mathlib.Data.Fintype.EquivFin

namespace HeZhang.FacialMap.Sphere.Branch222

/-- A balanced finite set of directed arcs admits a successor permutation.
Two specified, distinct incoming-to-outgoing pairings can be imposed
simultaneously while preserving the endpoints of every transition. -/
theorem successor_extension_two {E V : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (balance : ∀ v, Fintype.card {e : E // head e = v} = Fintype.card {e : E // tail e = v})
    {i₁ i₂ o₁ o₂ : E} (ni : i₁ ≠ i₂) (no : o₁ ≠ o₂)
    (e₁ : head i₁ = tail o₁) (e₂ : head i₂ = tail o₂) :
    ∃ next : E ≃ E, (∀ e, tail (next e) = head e) ∧ next i₁ = o₁ ∧ next i₂ = o₂ := by
  classical
  let localAt (v : V) : {e : E // head e = v} ≃ {e : E // tail e = v} :=
    Fintype.equivOfCardEq (balance v)
  let move (e : E) : E := (localAt (head e) ⟨e,rfl⟩).val
  have ht (e : E) : tail (move e) = head e := (localAt (head e) ⟨e,rfl⟩).property
  have imp {a b : E} (h : head a = head b) (eq : move a = move b) : a = b := by
    let as : {e : E // head e = head a} := ⟨a,rfl⟩
    let bs : {e : E // head e = head a} := ⟨b,h.symm⟩
    have eqB : (localAt (head a) bs).val = move b := by
      unfold move
      have same (v : V) (hv : head b = v) : (localAt v ⟨b,hv⟩).val =
          (localAt (head b) ⟨b,rfl⟩).val := by subst v; rfl
      exact same (head a) h.symm
    have same : localAt (head a) as = localAt (head a) bs := by
      apply Subtype.ext
      change move a = _
      rw [eqB]
      exact eq
    exact congrArg Subtype.val ((localAt (head a)).injective same)
  have inj : Function.Injective move := fun a b eq =>
    imp ((ht a).symm.trans ((congrArg tail eq).trans (ht b))) eq
  let first := Equiv.ofBijective move ⟨inj,Finite.surjective_of_injective inj⟩
  have order (e : E) : tail (first e) = head e := ht e
  have swapTail {a b : E} (same : tail a = tail b) (e : E) :
      tail (Equiv.swap a b e) = tail e := by
    by_cases ea : e = a
    · simp [ea,same]
    by_cases eb : e = b
    · simp [eb,same]
    · simp [Equiv.swap_apply_of_ne_of_ne ea eb]
  let next₁ := first.trans (Equiv.swap (first i₁) o₁)
  have step₁ (e : E) : tail (next₁ e) = head e :=
    (swapTail ((order i₁).trans e₁) (first e)).trans (order e)
  have firstPin : next₁ i₁ = o₁ := by simp [next₁]
  let next := next₁.trans (Equiv.swap (next₁ i₂) o₂)
  have step (e : E) : tail (next e) = head e :=
    (swapTail ((step₁ i₂).trans e₂) (next₁ e)).trans (step₁ e)
  have fst : next i₁ = o₁ := by
    have h : o₁ ≠ next₁ i₂ := fun e => ni (next₁.injective (firstPin.trans e))
    change Equiv.swap (next₁ i₂) o₂ (next₁ i₁) = o₁
    rw [firstPin,Equiv.swap_apply_of_ne_of_ne h no]
  exact ⟨next,step,fst,by simp [next]⟩

#print axioms successor_extension_two

end HeZhang.FacialMap.Sphere.Branch222
