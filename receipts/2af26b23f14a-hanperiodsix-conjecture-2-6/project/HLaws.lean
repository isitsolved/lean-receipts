import HTable

/-! A finite linear certificate over the integers, checked by exact arithmetic.
The streams are indexed with offset one. Each row is a multiple of eight. -/
namespace Han.Cert
noncomputable section
set_option maxHeartbeats 1000000 in
structure Laws (v : Tab) : Prop where
  l1 : 8 ∣ 4 * v.q 2 + 4 * v.q 3 + v.pp 3 + v.pp 5 + 2 * v.pp 6 + 4 * v.qq 5
  l2 : 8 ∣ 4 * v.q 2 + 4 * v.q 3 + v.pp 4 + 2 * v.pp 5 + v.pp 6 + 4 * v.qq 5
  l3 : 8 ∣ 4 * v.q 2 + 4 * v.q 3 + v.pp 1 + v.pp 5 + 2 * v.pp 6 + 2 * v.pq 1 - 2 * v.pq 3 + v.qq 1 - v.qq 4 + 3 * v.qq 5 + v.qq 6 + 4
  l4 : 8 ∣ v.pp 0 + 2 * v.pp 5 + v.pp 6 + 2 * v.pq 0 + 2 * v.pq 1 + 2 * v.pq 2 + 2 * v.pq 3 + v.qq 0 + 2 * v.qq 1 - v.qq 2 + 4 * v.qq 5 - 2 * v.qq 6 + 4
  l5 : 8 ∣ v.pp 2 + 3 * v.pp 6 + 3 * v.qq 2 + v.qq 6
  l6 : 8 ∣ v.qq 3 + v.qq 4 + 3 * v.qq 5 + 3 * v.qq 6
  l7 : 8 ∣ 2 * v.p 2 - 2 * v.p 4 + 4
  l8 : 8 ∣ 2 * v.qq 4 + 4 * v.qq 5 + 2 * v.qq 6
  l9 : 8 ∣ 4 * v.pp 5 + 4 * v.qq 5 + 4
  l10 : 8 ∣ 4 * v.pp 6 + 4 * v.qq 6
  l11 : 8 ∣ 4 * v.p 1 + 4 * v.p 4 + 4 * v.q 1 + 4 * v.q 2 + 4
  l12 : 8 ∣ 4 * v.p 0 + 4 * v.p 4 + 4 * v.q 0 + 4 * v.q 1 + 4 * v.q 2 + 4 * v.q 3
  l13 : 8 ∣ 4 * v.p 3 + 4 * v.p 4 + 4 * v.q 2 + 4 * v.q 3 + 4
  l14 : 8 ∣ 4 * v.pq 1 + 4 * v.pq 3 + 4 * v.qq 1 + 4 * v.qq 2 + 4 * v.qq 5 + 4 * v.qq 6

end
end Han.Cert
