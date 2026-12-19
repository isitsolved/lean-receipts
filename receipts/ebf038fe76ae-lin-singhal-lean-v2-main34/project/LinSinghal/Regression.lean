import LinSinghal.Model
/-!
# Regression tests for the vacuity found in version 1

The audit of version 1 (iis:2612.01656, §2) derived `False` from `Facts 4 P` and any instance
`P m a`: socle quotients and rule E lead to `P 0 [1]`; the fictitious type `[3]` at `m = 0` then
gave the link `[1,1,0]`, and the unguarded `links` field put it in `P 0`, contradicting `vars`.
Each step of that derivation is now blocked, and the corrected package has instances.
-/
namespace LS

-- No mixed complete-intersection types at `m = 0` (the root cause), hence no links of `[1]` there.
example : ciTypes 0 4 [1] = [[]] := by decide
example : ciTypes 0 3 [1] = [[]] := by decide
example : ciTypes 0 2 [1] = [[]] := by decide
example : allLinks 0 4 [1] = [] := by decide
example : allLinks 0 3 [1] = [] := by decide

-- For `m ≥ 1` the mixed types are as before: here `J = 𝔪` in one variable.
example : ciTypes 1 4 [1] = [[4], [2], [3]] := by decide

-- The links of `[1]` that remain for `m ≥ 1` are genuine algebras of the class.
example : (allLinks 1 4 [1]).map strip = [[1,1,1], [1], [1,1]] := by decide

-- `links` is now required only for stripped lists with at least two entries, and the corrected
-- package admits the extremal quartic instance, so it does not refute its instances.
example : ¬ ∀ P : Nat → List Nat → Prop, Facts 4 P → ∀ {k a}, P k a → False := not_vacuous34

-- The same holds for the other three packages.
example : ¬ ∀ P : Nat → List Nat → Prop, Facts 3 P → ∀ {k a}, P k a → False :=
  fun h => let ⟨_, F, hP⟩ := satisfiable.2.1; h _ F hP
example : ¬ ∀ P : Nat → List Nat → Prop, Facts 2 P → ∀ {k a}, P k a → False :=
  fun h => let ⟨_, F, hP⟩ := satisfiable.2.2.1; h _ F hP
example : ¬ ∀ P : Nat → List Nat → Prop, Facts 2 P → VFacts P → ∀ {k a}, P k a → False :=
  fun h => let ⟨_, F, V, hP⟩ := satisfiable.2.2.2; h _ F V hP

end LS
