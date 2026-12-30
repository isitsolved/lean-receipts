import HLaws
namespace Han.Cert
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
theorem Laws.output {v : Tab} (h : Laws v) :
    8 ∣ 2 * v.pp 1 - 4 * v.pp 2 + 2 * v.pp 3 + 4 * v.pq 1 - 8 * v.pq 2 + 4 * v.pq 3 + 2 * v.qq 1 - 4 * v.qq 2 + 2 * v.qq 3 - 4 ∧
    8 ∣ 4 * v.p 2 - 4 * v.p 3 + v.pp 3 - 2 * v.pp 4 + v.pp 5 ∧
    8 ∣ 6 * v.p 2 - 8 * v.p 3 + 2 * v.p 4 - 4 ∧
    8 ∣ -v.pp 3 + 3 * v.pp 4 - 3 * v.pp 5 + v.pp 6 ∧
    8 ∣ -4 * v.p 2 + 8 * v.p 3 - 4 * v.p 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x3, hx3⟩ := h.l3
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x10, hx10⟩ := h.l10
    refine ⟨2 * x1 + 2 * x3 + 4 * x5 + 2 * x6 + x9 + x10 + (-2 * v.q 2 - 2 * v.q 3 - v.pp 2 - v.pp 5 - 3 * v.pp 6 - v.pq 2 + v.pq 3 - 2 * v.qq 2 - 3 * v.qq 5 - 2 * v.qq 6 - 2), ?_⟩
    omega
  · -- 2
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x2, hx2⟩ := h.l2
    obtain ⟨x7, hx7⟩ := h.l7
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x13, hx13⟩ := h.l13
    refine ⟨x1 + -2 * x2 + 2 * x7 + x9 + x13 + (-v.p 3 - 2), ?_⟩
    omega
  · -- 3
    obtain ⟨x7, hx7⟩ := h.l7
    refine ⟨3 * x7 + (-v.p 3 + v.p 4 - 2), ?_⟩
    omega
  · -- 4
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x2, hx2⟩ := h.l2
    refine ⟨-1 * x1 + 3 * x2 + (-v.q 2 - v.q 3 - v.pp 5 - v.qq 5), ?_⟩
    omega
  · -- 5
    obtain ⟨x7, hx7⟩ := h.l7
    refine ⟨2 * x7 + (-v.p 2 + v.p 3 - 1), ?_⟩
    omega

end
end Han.Cert
