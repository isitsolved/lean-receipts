import Cert.M02
import Cert.M10
import Cert.M16
import Cert.M20
import Cert.M23
import Cert.M26
import Cert.M28
import Cert.M30
import Cert.M32
import Cert.M34
import Cert.M35
import Cert.M36
import Cert.M37
import Cert.M38
import Cert.M39
import Cert.M40
import Cert.M41
import Cert.M42
import Cert.M43
import Cert.M44
import Cert.M45
import Cert.M46
import Cert.M47
import Cert.M48
import Cert.M49
import Cert.M50
namespace Pack
set_option maxHeartbeats 4000000
theorem valid (n : Nat) (hl : 2 ≤ n) (hr : n ≤ 50) : ∃ d, good (H n) d = true := by
  by_cases h2 : n = 2
  · subst n; exact ⟨_,checked2⟩
  by_cases h3 : n = 3
  · subst n; exact ⟨_,checked3⟩
  by_cases h4 : n = 4
  · subst n; exact ⟨_,checked4⟩
  by_cases h5 : n = 5
  · subst n; exact ⟨_,checked5⟩
  by_cases h6 : n = 6
  · subst n; exact ⟨_,checked6⟩
  by_cases h7 : n = 7
  · subst n; exact ⟨_,checked7⟩
  by_cases h8 : n = 8
  · subst n; exact ⟨_,checked8⟩
  by_cases h9 : n = 9
  · subst n; exact ⟨_,checked9⟩
  by_cases h10 : n = 10
  · subst n; exact ⟨_,checked10⟩
  by_cases h11 : n = 11
  · subst n; exact ⟨_,checked11⟩
  by_cases h12 : n = 12
  · subst n; exact ⟨_,checked12⟩
  by_cases h13 : n = 13
  · subst n; exact ⟨_,checked13⟩
  by_cases h14 : n = 14
  · subst n; exact ⟨_,checked14⟩
  by_cases h15 : n = 15
  · subst n; exact ⟨_,checked15⟩
  by_cases h16 : n = 16
  · subst n; exact ⟨_,checked16⟩
  by_cases h17 : n = 17
  · subst n; exact ⟨_,checked17⟩
  by_cases h18 : n = 18
  · subst n; exact ⟨_,checked18⟩
  by_cases h19 : n = 19
  · subst n; exact ⟨_,checked19⟩
  by_cases h20 : n = 20
  · subst n; exact ⟨_,checked20⟩
  by_cases h21 : n = 21
  · subst n; exact ⟨_,checked21⟩
  by_cases h22 : n = 22
  · subst n; exact ⟨_,checked22⟩
  by_cases h23 : n = 23
  · subst n; exact ⟨_,checked23⟩
  by_cases h24 : n = 24
  · subst n; exact ⟨_,checked24⟩
  by_cases h25 : n = 25
  · subst n; exact ⟨_,checked25⟩
  by_cases h26 : n = 26
  · subst n; exact ⟨_,checked26⟩
  by_cases h27 : n = 27
  · subst n; exact ⟨_,checked27⟩
  by_cases h28 : n = 28
  · subst n; exact ⟨_,checked28⟩
  by_cases h29 : n = 29
  · subst n; exact ⟨_,checked29⟩
  by_cases h30 : n = 30
  · subst n; exact ⟨_,checked30⟩
  by_cases h31 : n = 31
  · subst n; exact ⟨_,checked31⟩
  by_cases h32 : n = 32
  · subst n; exact ⟨_,checked32⟩
  by_cases h33 : n = 33
  · subst n; exact ⟨_,checked33⟩
  by_cases h34 : n = 34
  · subst n; exact ⟨_,checked34⟩
  by_cases h35 : n = 35
  · subst n; exact ⟨_,checked35⟩
  by_cases h36 : n = 36
  · subst n; exact ⟨_,checked36⟩
  by_cases h37 : n = 37
  · subst n; exact ⟨_,checked37⟩
  by_cases h38 : n = 38
  · subst n; exact ⟨_,checked38⟩
  by_cases h39 : n = 39
  · subst n; exact ⟨_,checked39⟩
  by_cases h40 : n = 40
  · subst n; exact ⟨_,checked40⟩
  by_cases h41 : n = 41
  · subst n; exact ⟨_,checked41⟩
  by_cases h42 : n = 42
  · subst n; exact ⟨_,checked42⟩
  by_cases h43 : n = 43
  · subst n; exact ⟨_,checked43⟩
  by_cases h44 : n = 44
  · subst n; exact ⟨_,checked44⟩
  by_cases h45 : n = 45
  · subst n; exact ⟨_,checked45⟩
  by_cases h46 : n = 46
  · subst n; exact ⟨_,checked46⟩
  by_cases h47 : n = 47
  · subst n; exact ⟨_,checked47⟩
  by_cases h48 : n = 48
  · subst n; exact ⟨_,checked48⟩
  by_cases h49 : n = 49
  · subst n; exact ⟨_,checked49⟩
  by_cases h50 : n = 50
  · subst n; exact ⟨_,checked50⟩
  omega
end Pack
#print axioms Pack.valid
