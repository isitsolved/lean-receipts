import LinSinghal.Cases
namespace LS

theorem c33_30 : (seqsAux 3 3 D33 3 [1,3,5,6]).all f33 = true := by
  decide +kernel
theorem c33_31 : (seqsAux 3 3 D33 3 [1,3,6,0]).all f33 = true := by
  decide +kernel
theorem c33_32 : (seqsAux 3 3 D33 3 [1,3,6,1]).all f33 = true := by
  decide +kernel
theorem c33_33 : (seqsAux 3 3 D33 3 [1,3,6,2]).all f33 = true := by
  decide +kernel
theorem c33_34 : (seqsAux 3 3 D33 3 [1,3,6,3]).all f33 = true := by
  decide +kernel
theorem c33_35 : (seqsAux 3 3 D33 3 [1,3,6,4]).all f33 = true := by
  decide +kernel
theorem c33_36 : (seqsAux 3 3 D33 3 [1,3,6,5]).all f33 = true := by
  decide +kernel
theorem c33_37 : (seqsAux 3 3 D33 3 [1,3,6,6]).all f33 = true := by
  decide +kernel
theorem c33_38 : (seqsAux 3 3 D33 3 [1,3,6,7]).all f33 = true := by
  decide +kernel

end LS
