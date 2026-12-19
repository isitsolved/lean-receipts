import LinSinghal.Cert.C42_0
namespace LS

theorem pre42 : seqsAux 2 4 D42 1 [1] =
    [[1,0], [1,1], [1,2], [1,3], [1,4]] := by
  decide +kernel

/-- Certificate for (m,d) = (4,2), kernel-checked in 5 pieces. -/
theorem cert42 : (seqs 2 4 D42).all f42 = true := by
  rw [seqs_split 2 4 D42 f42 1 3 (by decide), pre42]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    c42_0, c42_1, c42_2, c42_3, c42_4]

end LS
