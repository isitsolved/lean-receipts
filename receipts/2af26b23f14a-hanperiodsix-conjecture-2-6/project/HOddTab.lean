import HLaws
namespace Han.Cert
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
theorem Laws.oddTab_laws {v : Tab} (h : Laws v) : Laws (oddTab v) := by
  constructor
  · -- 1
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x2, hx2⟩ := h.l2
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x7, hx7⟩ := h.l7
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x10, hx10⟩ := h.l10
    obtain ⟨x11, hx11⟩ := h.l11
    refine ⟨3 * x1 + 3 * x2 + 4 * x5 + 4 * x6 + 2 * x7 + 2 * x8 + x9 + x10 + x11 + (-2 * v.p 1 - 2 * v.q 1 - 3 * v.q 2 - 3 * v.q 3 - v.pp 2 - v.pp 4 - 3 * v.pp 5 - 3 * v.pp 6 - v.pq 2 + v.pq 3 - 2 * v.qq 2 - v.qq 4 - 6 * v.qq 5 - 3 * v.qq 6 - 2), ?_⟩
    omega
  · -- 2
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x2, hx2⟩ := h.l2
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x7, hx7⟩ := h.l7
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x10, hx10⟩ := h.l10
    obtain ⟨x11, hx11⟩ := h.l11
    refine ⟨4 * x1 + 2 * x2 + 4 * x5 + 4 * x6 + 2 * x7 + 2 * x8 + x9 + x10 + x11 + (-2 * v.p 1 - 2 * v.q 1 - 3 * v.q 2 - 3 * v.q 3 - v.pp 2 - v.pp 4 - 3 * v.pp 5 - 3 * v.pp 6 - v.pq 2 + v.pq 3 - 2 * v.qq 2 - v.qq 4 - 6 * v.qq 5 - 3 * v.qq 6 - 2), ?_⟩
    omega
  · -- 3
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x3, hx3⟩ := h.l3
    obtain ⟨x4, hx4⟩ := h.l4
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x7, hx7⟩ := h.l7
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x10, hx10⟩ := h.l10
    obtain ⟨x11, hx11⟩ := h.l11
    obtain ⟨x14, hx14⟩ := h.l14
    refine ⟨-1 * x1 + -1 * x3 + -1 * x4 + -2 * x5 + x6 + 2 * x7 + 3 * x8 + x10 + x11 + x14 + (-2 * v.p 1 - 2 * v.q 1 + v.q 2 + v.q 3 - v.pp 5 + v.pp 6 - v.qq 4 - v.qq 5 - 2 * v.qq 6), ?_⟩
    omega
  · -- 4
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x2, hx2⟩ := h.l2
    obtain ⟨x3, hx3⟩ := h.l3
    obtain ⟨x4, hx4⟩ := h.l4
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x9, hx9⟩ := h.l9
    refine ⟨-2 * x2 + 4 * x3 + 4 * x4 + 2 * x8 + x9 + (-v.q 2 - v.q 3 - v.pp 0 - v.pp 1 - 2 * v.pp 2 + v.pp 3 - 3 * v.pp 5 - v.pp 6 - 2 * v.pq 0 - 2 * v.pq 1 - 3 * v.pq 2 + 2 * v.pq 3 - v.qq 0 - v.qq 1 + v.qq 3 - 4 * v.qq 5 - 4), ?_⟩
    omega
  · -- 5
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x3, hx3⟩ := h.l3
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x8, hx8⟩ := h.l8
    refine ⟨2 * x1 + 2 * x3 + -2 * x6 + 2 * x8 + (-2 * v.q 2 - 2 * v.q 3 - v.pp 1 - v.pp 3 - 2 * v.pp 5 - v.pp 6 - 2 * v.pq 1 - v.qq 1 - 2 * v.qq 5 - 1), ?_⟩
    omega
  · -- 6
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x3, hx3⟩ := h.l3
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x10, hx10⟩ := h.l10
    refine ⟨-3 * x1 + -1 * x3 + 4 * x5 + -3 * x6 + x8 + x9 + x10 + (2 * v.q 2 + 2 * v.q 3 - v.pp 2 - v.pp 6 - v.pq 2 - v.pq 3 - 2 * v.qq 2 + 2 * v.qq 5), ?_⟩
    omega
  · -- 7
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x7, hx7⟩ := h.l7
    refine ⟨x7 + (-v.p 2 + v.p 3), ?_⟩
    omega
  · -- 8
    norm_num [oddTab, tr, dec, Pi.add_apply]

    refine ⟨(-v.pp 2 - 2 * v.pq 2 - v.qq 2), ?_⟩
    omega
  · -- 9
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x1, hx1⟩ := h.l1
    obtain ⟨x2, hx2⟩ := h.l2
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x9, hx9⟩ := h.l9
    obtain ⟨x10, hx10⟩ := h.l10
    refine ⟨4 * x1 + 4 * x2 + 4 * x5 + 4 * x6 + 2 * x8 + x9 + x10 + (-4 * v.q 2 - 4 * v.q 3 - v.pp 2 - v.pp 4 - 4 * v.pp 5 - 3 * v.pp 6 - v.pq 2 + v.pq 3 - 2 * v.qq 2 - v.qq 4 - 7 * v.qq 5 - 3 * v.qq 6), ?_⟩
    omega
  · -- 10
    norm_num [oddTab, tr, dec, Pi.add_apply]

    refine ⟨(-v.pp 3 - 2 * v.pp 5 - 2 * v.pq 3 - v.qq 3), ?_⟩
    omega
  · -- 11
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x7, hx7⟩ := h.l7
    obtain ⟨x12, hx12⟩ := h.l12
    obtain ⟨x13, hx13⟩ := h.l13
    refine ⟨2 * x7 + x12 + x13 + (-v.p 0 - v.p 1 - v.p 2 - 2 * v.p 3 - v.q 0 - v.q 1 - v.q 2 - v.q 3 - 1), ?_⟩
    omega
  · -- 12
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x11, hx11⟩ := h.l11
    obtain ⟨x12, hx12⟩ := h.l12
    obtain ⟨x13, hx13⟩ := h.l13
    refine ⟨x11 + x12 + x13 + (-2 * v.p 0 - 3 * v.p 1 + v.p 2 - 2 * v.p 3 - v.p 4 - 2 * v.q 0 - 2 * v.q 1 - v.q 2 - v.q 3 - 1), ?_⟩
    omega
  · -- 13
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x11, hx11⟩ := h.l11
    refine ⟨x11 + (-2 * v.p 1 - 2 * v.p 3 - 2 * v.q 1), ?_⟩
    omega
  · -- 14
    norm_num [oddTab, tr, dec, Pi.add_apply]
    obtain ⟨x4, hx4⟩ := h.l4
    obtain ⟨x5, hx5⟩ := h.l5
    obtain ⟨x6, hx6⟩ := h.l6
    obtain ⟨x8, hx8⟩ := h.l8
    obtain ⟨x14, hx14⟩ := h.l14
    refine ⟨4 * x4 + 4 * x5 + 4 * x6 + 2 * x8 + x14 + (-v.pp 0 - v.pp 1 - 2 * v.pp 2 - v.pp 3 - v.pp 5 - 2 * v.pp 6 - 2 * v.pq 0 - 3 * v.pq 1 - 3 * v.pq 2 - 3 * v.pq 3 - v.qq 0 - 2 * v.qq 1 - 2 * v.qq 2 - v.qq 3 - v.qq 4 - 5 * v.qq 5 - 2 * v.qq 6 - 2), ?_⟩
    omega

end
end Han.Cert
