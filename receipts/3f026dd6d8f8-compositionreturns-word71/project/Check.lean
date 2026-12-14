import Returns

#check FL.word71
#print axioms FL.word71
#check FL.problem71
#print axioms FL.problem71
#check FL.classes
#print axioms FL.classes
#check FL.full_paths
#print axioms FL.full_paths
#check FL.ordinary_return
#print axioms FL.ordinary_return
#check FL.maximum
#print axioms FL.maximum
#check FL.realize
#print axioms FL.realize
#check FL.reflect_ok
#print axioms FL.reflect_ok
#check FL.distribution
#print axioms FL.distribution
#check FL.chain_iff
#print axioms FL.chain_iff
#check FL.run_exact
#print axioms FL.run_exact
#check FL.symmetry
#print axioms FL.symmetry
#check FL.fiber
#print axioms FL.fiber
#check FL.sample_iff
#print axioms FL.sample_iff
#check FL.encode
#print axioms FL.encode
#check FL.decode
#print axioms FL.decode
#check FL.split_expand
#print axioms FL.split_expand
#check FL.joint_iff
#print axioms FL.joint_iff
#check FL.ones
#print axioms FL.ones
#check FL.first_one
#print axioms FL.first_one

open FL in
#eval (([[1,1,1,3],[1,1,1,4]] : List Seq).map fun s =>
  let b := [1,1,1,4]
  let c := sums [1,2,1]
  (start c s, returns c b s, transform c b s))
