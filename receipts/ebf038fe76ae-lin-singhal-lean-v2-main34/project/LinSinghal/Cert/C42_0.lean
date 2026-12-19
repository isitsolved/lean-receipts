import LinSinghal.Cases
namespace LS

theorem c42_0 : (seqsAux 2 4 D42 3 [1,0]).all f42 = true := by
  decide +kernel
theorem c42_1 : (seqsAux 2 4 D42 3 [1,1]).all f42 = true := by
  decide +kernel
theorem c42_2 : (seqsAux 2 4 D42 3 [1,2]).all f42 = true := by
  decide +kernel
theorem c42_3 : (seqsAux 2 4 D42 3 [1,3]).all f42 = true := by
  decide +kernel
theorem c42_4 : (seqsAux 2 4 D42 3 [1,4]).all f42 = true := by
  decide +kernel

end LS
