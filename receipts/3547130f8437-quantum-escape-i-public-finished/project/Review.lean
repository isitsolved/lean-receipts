import Localisation_II_Target_v001
import Localisation_II_S_v001

-- Check the target and both components in a separate Lean client.
theorem reviewD : AssemblyII.DerivativeIdentification := @FinishII.derivative
theorem reviewS : AssemblyII.ScalarExistence := @FinishII.scalar
theorem reviewClosed : TargetII.TheoremII := @FinishII.finished
theorem reviewChain : TargetII.lattice := reviewClosed.1
theorem reviewLine : TargetII.continuum := reviewClosed.2

#print FinishII.finished
#print axioms reviewD
#print axioms reviewS
#print axioms reviewClosed
#print axioms reviewChain
#print axioms reviewLine
