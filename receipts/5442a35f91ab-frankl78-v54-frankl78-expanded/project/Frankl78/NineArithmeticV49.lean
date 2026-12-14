import Frankl78.NineBudgetV49
import Frankl78.QuadCostV49
import Frankl78.FourFCV49

namespace Frankl78
set_option maxHeartbeats 4000000
theorem integer_tangent_v49 (x i : Nat) : 2*i*x ≤ x^2+i^2 := by
  have h : 2*(i:ℤ)*(x:ℤ) ≤ (x:ℤ)^2+(i:ℤ)^2 := by nlinarith [sq_nonneg ((x:ℤ)-i)]
  exact_mod_cast h

theorem nine_final_v49 (k m a b N E : Nat)
    (h25 : 25≤k) (hk : k≤38) (hm : m≤9)
    (hs : a+b+N+10=2*k+m) (he : E+41≤a+k+m) (hn : N≤E)
    (ht : a^2≤a+2*b+15*N)
    (hq : b^2 ≤ 47*E + 70*(9-m) + b)
    (hp : b^2 + 50*N ≤ 70*E + 70*(9-m) + b) : False := by
  have ha := integer_tangent_v49 a 21
  have hb := integer_tangent_v49 b 26
  have ha' := integer_tangent_v49 a 19
  have hb' := integer_tangent_v49 b 30
  have ha'' := integer_tangent_v49 a 22
  have hb'' := integer_tangent_v49 b 24
  omega

end Frankl78
