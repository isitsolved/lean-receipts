import Frankl78.PentQuadSquareV53
namespace Frankl78
set_option maxHeartbeats 4600000

private theorem pq_linear_v53 {x y L U : ℕ} (hx : L≤x) (hy : y≤U) :
    y*x+U*L≤U*x+L*y := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hx
  nlinarith [Nat.mul_le_mul_right z hy]

theorem fourteen_square_v53 (b P e S Q W : ℕ)
    (hb : b≤22) (he : e+4*S≤31+b) (he' : e+30+4*S≤P+2*b)
    (hq' : Q+104*S≤26*(31+b))
    (hq : ∀ i : ℕ,12*b+2*(2*i+1)*4*b+(20*i-40)*S≤2*14*(i*(i+1))+Q)
    (h6 : ∀ M : ℕ,18≤M → 3*b+5≤4*M → 40+27*min 2 S≤3*M → Q≤M*e)
    (hw : 3*W≤max (81+48*min 3 S) (4*P+5)*e)
    (hp : ∀ i : ℕ,2*(2*i+1)*(10*P+4*b)+12*b≤
      28*(i*(i+1))+4*((45+4*b)*P)+4*W+Q) : False := by
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have hW : 3*W≤(81+48*min 3 S)*e ∨ 3*W≤4*(e*P)+5*e := by
    rcases le_total (81+48*min 3 S) (4*P+5) with h|h
    · rw [max_eq_right h,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm P e] at hw
      exact Or.inr hw
    rw [max_eq_left h] at hw
    exact Or.inl hw
  have h32 := h6 32 (by omega) (by omega) (by omega)
  by_cases hs : S=0
  · have h18 := h6 18 (by omega) (by omega) (by omega)
    have hu : b≤16 := by omega
    have hl : 24≤P := by omega
    have hE : e≤47 := by omega
    have hB := pq_linear_v53 hl hu
    have hP := pq_linear_v53 hl hE
    have h := hp 25
    rw [Nat.add_mul 45,Nat.mul_assoc 4 b] at h
    rw [show 81+48*min 3 S=81 by omega] at hW
    omega
  by_cases hs1 : S=1
  · have h23 := h6 23 (by omega) (by omega) (by omega)
    have hu : b≤18 := by omega
    have hl : 28≤P := by omega
    have hE : e≤45 := by omega
    have hB := pq_linear_v53 hl hu
    have hP := pq_linear_v53 hl hE
    have h := hp 27
    rw [Nat.add_mul 45,Nat.mul_assoc 4 b] at h
    rw [show 81+48*min 3 S=129 by omega] at hW
    omega
  by_cases hs2 : S=2
  · have hu : b≤17 := by omega
    have hl : 30≤P := by omega
    have hE : e≤40 := by omega
    have hB := pq_linear_v53 hl hu
    have hP := pq_linear_v53 hl hE
    have h := hp 29
    rw [Nat.add_mul 45,Nat.mul_assoc 4 b] at h
    rw [show 81+48*min 3 S=177 by omega] at hW
    omega
  have hu : b≤15 := by omega
  have hl : 35≤P := by omega
  have hE : e≤34 := by omega
  have hB := pq_linear_v53 hl hu
  have hP := pq_linear_v53 hl hE
  have h := hp 32
  rw [Nat.add_mul 45,Nat.mul_assoc 4 b] at h
  rw [show 81+48*min 3 S=225 by omega] at hW
  omega
#print axioms fourteen_square_v53
end Frankl78
