import LinSinghal.VDefs
import LinSinghal.Split
/-!
# The four certified cases
`fXY a` is the statement checked for each candidate Hilbert function `a`.
-/
namespace LS

def D42 : List Nat := ciHF (List.replicate 4 2)
def f42 (a : List Nat) : Bool := !chk noExtra 2 13 true 4 a || boundB 4 2 a

def D33 : List Nat := ciHF (List.replicate 3 3)
def f33 (a : List Nat) : Bool := !chk noExtra 3 13 true 3 a || boundB 3 3 a

def D52 : List Nat := ciHF (List.replicate 5 2)
def f52 (a : List Nat) : Bool := !chk extraV 2 13 true 5 a || boundB 5 2 a

def D34 : List Nat := ciHF (List.replicate 3 4)
def f34 (a : List Nat) : Bool := !chk noExtra 4 13 true 3 a || boundB 3 4 a || !mcPossible 3 4 a

end LS
