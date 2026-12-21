module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cbfae747d149; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PortField.uniform :
    ∀ (d : ℕ),
      Even d →
        4 ≤ d →
          ∀ (ε : ℝ),
            0 < ε →
              ∃ N,
                ∀ (n : ℕ),
                  N ≤ n →
                    ∀ (V : Type) [inst : Fintype V],
                      Fintype.card V = n →
                        ∀ (e : CircuitPorts.Pairing (CircuitPorts.Port V (d / 2))),
                          (1 - ε) * Real.exp (-Real.eulerMascheroniConstant / 2) *
                              √(Real.pi * ↑d * ↑n / (4 * (Real.log ↑n / Real.log (↑d - 1)))) ≤
                            ↑(Nat.card { u // CircuitPorts.Eulerian e u }) / (↑(d.choose (d / 2)) / 2 ^ (d / 2)) ^ n := by
  sorry

end