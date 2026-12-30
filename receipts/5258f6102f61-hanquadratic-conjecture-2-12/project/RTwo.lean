import RAssemble
import RBridge
import RStates0
import RStates1
import RStates2
import RStates3

/-! Certification of the invariant and the local scalar identities at c = 2. -/
namespace BinaryHan
open Two Two.Cert

theorem two_certified : Certified := by
  apply assemble
  intro i h
  interval_cases i
  · exact state0
  · exact state1
  · exact state2
  · exact state3
  · exact state4
  · exact state5
  · exact state6
  · exact state7
  · exact state8
  · exact state9
  · exact state10
  · exact state11
  · exact state12
  · exact state13
  · exact state14
  · exact state15

theorem laws_two : ∃ w b, Laws 2 w b := supply two_certified

end BinaryHan
